module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Strong Law of
   Large Numbers for Random Sets in Banach spaces", arXiv:2410.04832,
   https://arxiv.org/abs/2410.04832v1, DOI: https://doi.org/10.1007/s13398-025-01776-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04832.RandomSetDefs
import PaperLib.Probability.Independence.BanachStrongLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Full Form of the SLLN for Compact-Envelope and Finite-Dimensional Random Sets

This module formalizes Section 4 (*"The full form of SLLN in a finite-dimensional space"*) of
V. Kadets and O. Zavarzina, *"Strong Law of Large Numbers for Random Sets in Banach spaces"*,
`arXiv:2410.04832v1` (`arXiv:2410.04832`).

## Main declarations

- `tendsto_hausdorffDist_mean_of_hasBochnerIntegral_of_ae_subset_isCompact`,
  `tendsto_hausdorffDist_mean_of_ae_subset_isCompact` (in `Papers.arxiv_2410_04832`): compact
  convex envelope full SLLN in an arbitrary Banach space via Blaschke compactness of $BC(W)$,
  convexity of $R(BC(W))$, countable dual-sphere separation on $K = R(BC(W)) - R(BC(W))$,
  weak/norm topology coincidence on $K$, and the scalar SLLN.
- `Papers.arxiv_2410_04832.tendsto_hausdorffDist_mean_of_finiteDimensional_of_hasBochnerIntegral`,
  `Papers.arxiv_2410_04832.tendsto_hausdorffDist_mean_of_finiteDimensional`,
  `Papers.arxiv_2410_04832.enjoysSetFullSLLN_of_finiteDimensional`: finite-dimensional full
  form of the SLLN for uniformly bounded independent random sets.
- `Papers.arxiv_2410_04832.exists_indep_randomSet_nonconst_expectation_slln_euclideanFinTwo`:
  concrete intended-domain non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` with varying
  non-zero set expectations.

## Source correspondence

- `main.tex` (`\label{form1fd}`, `main.tex:346-389`):
  - `\label{thm-SLLN-form1-fd++}` / `\eqref{eq0f1-fd}` (`main.tex:350-379`):
    `tendsto_hausdorffDist_mean_of_hasBochnerIntegral_of_ae_subset_isCompact`,
    `tendsto_hausdorffDist_mean_of_ae_subset_isCompact`.
  - `\label{thm-SLLN-form1-fd}` (`main.tex:383-388`):
    `tendsto_hausdorffDist_mean_of_finiteDimensional_of_hasBochnerIntegral`,
    `tendsto_hausdorffDist_mean_of_finiteDimensional`, `enjoysSetFullSLLN_of_finiteDimensional`.

## Formalization Notes

None. Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_04832

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise

/-! ### 1. Compact Convex Envelope Geometry and Countable Dual-Sphere Separation -/

section CompactEnvelope

private lemma subset_of_convex_comb {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Set X} (hW_conv : Convex ℝ W) (hW_comp : IsCompact W) (hW_ne : W.Nonempty)
    {A B : ClosedBoundedConvex X} (hA : (A : Set X) ⊆ W) (hB : (B : Set X) ⊆ W)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • A + b • B : ClosedBoundedConvex X) : Set X) ⊆ W := by
  let W_cbc : ClosedBoundedConvex X :=
    ⟨W, hW_conv, hW_comp.isClosed, hW_comp.isBounded, hW_ne⟩
  change a • A + b • B ≤ W_cbc
  rw [ClosedBoundedConvex.le_iff_forall_supportFun_le]
  intro f
  rw [ClosedBoundedConvex.supportFun_add,
    ClosedBoundedConvex.supportFun_smul_eq_mul_of_nonneg ha,
    ClosedBoundedConvex.supportFun_smul_eq_mul_of_nonneg hb]
  have hAW : A ≤ W_cbc := hA
  have hBW : B ≤ W_cbc := hB
  calc
    a * A.supportFun f + b * B.supportFun f
      ≤ a * W_cbc.supportFun f + b * W_cbc.supportFun f :=
        add_le_add
          (mul_le_mul_of_nonneg_left (ClosedBoundedConvex.supportFun_mono hAW f) ha)
          (mul_le_mul_of_nonneg_left (ClosedBoundedConvex.supportFun_mono hBW f) hb)
    _ = (a + b) * W_cbc.supportFun f := by ring
    _ = W_cbc.supportFun f := by rw [hab, one_mul]

private lemma avg_subset_of_subset {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Set X} (hW_conv : Convex ℝ W) (hW_comp : IsCompact W) (hW_ne : W.Nonempty)
    {A : ℕ → ClosedBoundedConvex X} {n : ℕ} (hn : n ≠ 0)
    (hA : ∀ i ∈ Finset.range n, (A i : Set X) ⊆ W) :
    (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, A i : ClosedBoundedConvex X) : Set X) ⊆ W := by
  let W_cbc : ClosedBoundedConvex X :=
    ⟨W, hW_conv, hW_comp.isClosed, hW_comp.isBounded, hW_ne⟩
  change (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, A i ≤ W_cbc
  rw [ClosedBoundedConvex.le_iff_forall_supportFun_le]
  intro f
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [ClosedBoundedConvex.supportFun_smul_eq_mul_of_nonneg (inv_nonneg.mpr hn_pos.le),
    ClosedBoundedConvex.supportFun_finset_sum]
  calc
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (A i).supportFun f
      ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, W_cbc.supportFun f := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
        exact Finset.sum_le_sum fun i hi ↦
          ClosedBoundedConvex.supportFun_mono (hA i hi : A i ≤ W_cbc) f
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * W_cbc.supportFun f) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = W_cbc.supportFun f := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma convex_radstromEmb_image_subset {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Set X} (hW_conv : Convex ℝ W) (hW_comp : IsCompact W) (hW_ne : W.Nonempty) :
    Convex ℝ (radstromEmb '' {A : ClosedBoundedConvex X | (A : Set X) ⊆ W}) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ a b ha hb hab
  refine ⟨a • A + b • B, subset_of_convex_comb hW_conv hW_comp hW_ne hA hB ha hb hab, ?_⟩
  exact radstromEmb_linear_comb ha hb A B

private lemma bochnerIntegral_subset_of_ae_subset {X Ω : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ClosedBoundedConvex X} {U : ClosedBoundedConvex X}
    (hU : HasBochnerIntegral F U μ) {W : Set X} (hW_conv : Convex ℝ W) (hW_comp : IsCompact W)
    (hsub : ∀ᵐ ω ∂μ, (F ω : Set X) ⊆ W) :
    (U : Set X) ⊆ W := by
  obtain ⟨ω₀, hω₀⟩ := hsub.exists
  have hW_ne : W.Nonempty := let ⟨x, hx⟩ := (F ω₀).nonempty; ⟨x, hω₀ hx⟩
  let BC_W : Set (ClosedBoundedConvex X) := {A : ClosedBoundedConvex X | (A : Set X) ⊆ W}
  have hR_comp : IsCompact (radstromEmb '' BC_W) :=
    (ClosedBoundedConvex.isCompact_setOf_subset hW_comp).image isometry_radstromEmb.continuous
  have hR_conv : Convex ℝ (radstromEmb '' BC_W) :=
    convex_radstromEmb_image_subset hW_conv hW_comp hW_ne
  obtain ⟨hU_int, hU_eq⟩ := hasBochnerIntegral_iff.mp hU
  have hmem : (∫ ω, radstromEmb (F ω) ∂μ) ∈ radstromEmb '' BC_W :=
    Convex.integral_mem hR_conv hR_comp.isClosed
      (hsub.mono fun ω hω ↦ ⟨F ω, hω, rfl⟩) hU_int
  rw [hU_eq] at hmem
  obtain ⟨A, hAW, hAeq⟩ := hmem
  rw [← radstromEmb_injective hAeq]
  exact hAW

private lemma exists_countable_sphere_separating_compact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {K : Set (RadstromSpace X)} (hK : IsCompact K) :
    ∃ xStar : ℕ → Metric.sphere (0 : StrongDual ℝ X) 1,
      ∀ f ∈ K, ∀ g ∈ K, (∀ k : ℕ, f (xStar k) = g (xStar k)) → f = g := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T : Metric.sphere (0 : StrongDual ℝ X) 1 → C(K, ℝ) := fun x ↦
    ⟨fun f ↦ f.1 x, (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp continuous_subtype_val⟩
  obtain ⟨t, ht_cnt, ht_sub, ht_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Set.range T)
  obtain ⟨x₀, hx₀⟩ :=
    ClosedBoundedConvex.nonempty_sphere_dual_iff.mpr (inferInstance : Nontrivial X)
  have ht_ne : t.Nonempty := by
    rw [← closure_nonempty_iff]
    exact ⟨T ⟨x₀, hx₀⟩, ht_dense (Set.mem_range_self _)⟩
  obtain ⟨seq, hseq⟩ := ht_cnt.exists_eq_range ht_ne
  have hchoose : ∀ k : ℕ, ∃ x : Metric.sphere (0 : StrongDual ℝ X) 1, T x = seq k := fun k ↦
    ht_sub (hseq ▸ Set.mem_range_self k)
  choose xStar hxStar using hchoose
  refine ⟨xStar, fun f hf g hg hfg ↦ ?_⟩
  let f' : K := ⟨f, hf⟩
  let g' : K := ⟨g, hg⟩
  let S : Set C(K, ℝ) := {φ : C(K, ℝ) | φ f' = φ g'}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_eval_const f') (continuous_eval_const g')
  have ht_S : t ⊆ S := by
    rw [hseq]
    rintro _ ⟨k, rfl⟩
    change seq k f' = seq k g'
    rw [← hxStar k]
    exact hfg k
  have hrange_S : Set.range T ⊆ S := ht_dense.trans (closure_minimal ht_S hS_closed)
  ext x
  exact hrange_S (Set.mem_range_self x)

private lemma tendsto_zero_in_compact_of_forall_sphere_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : Set (RadstromSpace X)} (hK : IsCompact K)
    (h0K : (0 : RadstromSpace X) ∈ K) (xStar : ℕ → Metric.sphere (0 : StrongDual ℝ X) 1)
    (hsep : ∀ f ∈ K, ∀ g ∈ K, (∀ k : ℕ, f (xStar k) = g (xStar k)) → f = g)
    {u : ℕ → RadstromSpace X} (hu : ∀ n, u n ∈ K)
    (hcoord : ∀ k : ℕ, Tendsto (fun n ↦ u n (xStar k)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K → (ℕ → ℝ) := fun f k ↦ f.1 (xStar k)
  have he_cont : Continuous e :=
    continuous_pi fun k ↦
      (BoundedContinuousFunction.evalCLM ℝ (xStar k)).continuous.comp continuous_subtype_val
  have he_inj : Function.Injective e :=
    fun f g hfg ↦ Subtype.ext (hsep f.1 f.2 g.1 g.2 fun k ↦ congrFun hfg k)
  have he_emb : Topology.IsClosedEmbedding e := he_cont.isClosedEmbedding he_inj
  let uK : ℕ → K := fun n ↦ ⟨u n, hu n⟩
  have he_tend : Tendsto (fun n ↦ e (uK n)) atTop (𝓝 (e ⟨0, h0K⟩)) :=
    tendsto_pi_nhds.mpr fun k ↦ by simpa [e, uK] using hcoord k
  have huK_tend : Tendsto uK atTop (𝓝 ⟨0, h0K⟩) :=
    he_emb.isEmbedding.tendsto_nhds_iff.mpr he_tend
  have hu_tend : Tendsto u atTop (𝓝 0) :=
    (continuous_subtype_val.continuousAt.tendsto.comp huK_tend).congr fun _ ↦ rfl
  exact tendsto_zero_iff_norm_tendsto_zero.mp hu_tend

end CompactEnvelope

/-! ### 2. Compact Convex Envelope Full SLLN -/

section CompactEnvelopeSLLN

/-- **Compact convex envelope full form of the SLLN**: in a Banach space $X$, an independent
sequence of random sets $(\Psi_n)$ with expectations $E(\Psi_n) = U_n$ taking values a.e. inside
a common compact convex subset $W \subset X$ satisfies
$\rho_H(\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega), \frac{1}{n}\sum_{i=1}^n U_i) \to 0$ almost
surely. -/
theorem tendsto_hausdorffDist_mean_of_hasBochnerIntegral_of_ae_subset_isCompact {X Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ψ : ℕ → Ω → ClosedBoundedConvex X} {U : ℕ → ClosedBoundedConvex X}
    (hind : IndepRandomSets Ψ μ) (hmeas : ∀ n, IsRandomSet (Ψ n))
    (hU : ∀ n, HasBochnerIntegral (Ψ n) (U n) μ)
    {W : Set X} (hW_conv : Convex ℝ W) (hW_comp : IsCompact W)
    (hsub : ∀ n, ∀ᵐ ω ∂μ, (Ψ n ω : Set X) ⊆ W) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i)) atTop (𝓝 0) := by
  by_cases hX : Nontrivial X
  · obtain ⟨ω₀, hω₀⟩ := (hsub 0).exists
    have hW_ne : W.Nonempty := let ⟨x, hx⟩ := (Ψ 0 ω₀).nonempty; ⟨x, hω₀ hx⟩
    let BC_W : Set (ClosedBoundedConvex X) := {A : ClosedBoundedConvex X | (A : Set X) ⊆ W}
    have hBC_comp : IsCompact BC_W := ClosedBoundedConvex.isCompact_setOf_subset hW_comp
    have hR_comp : IsCompact (radstromEmb '' BC_W) :=
      hBC_comp.image isometry_radstromEmb.continuous
    let K : Set (RadstromSpace X) :=
      (fun p : RadstromSpace X × RadstromSpace X ↦ p.1 - p.2) ''
        ((radstromEmb '' BC_W) ×ˢ (radstromEmb '' BC_W))
    have hK_comp : IsCompact K := (hR_comp.prod hR_comp).image continuous_sub
    have h0K : (0 : RadstromSpace X) ∈ K :=
      ⟨(radstromEmb (Ψ 0 ω₀), radstromEmb (Ψ 0 ω₀)),
        ⟨⟨Ψ 0 ω₀, hω₀, rfl⟩, ⟨Ψ 0 ω₀, hω₀, rfl⟩⟩, sub_self _⟩
    have hU_mem : ∀ i, U i ∈ BC_W := fun i ↦
      bochnerIntegral_subset_of_ae_subset (hU i) hW_conv hW_comp (hsub i)
    obtain ⟨M, _, hM⟩ := hW_comp.isBounded.exists_pos_norm_le
    obtain ⟨xStar, hsep⟩ := exists_countable_sphere_separating_compact hK_comp
    have hslln_k : ∀ k : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (radstromEmb (Ψ i ω) (xStar k) -
            ∫ ω', radstromEmb (Ψ i ω') (xStar k) ∂μ)) atTop (𝓝 0) := by
      intro k
      refine PaperLib.ProbabilityTheory.strong_law_ae_sub_mean_of_isBConvex_of_uniform_bdd
        PaperLib.Infratype.isBConvex_real (hind.iIndepFun_radstromEmb_apply (xStar k))
        (fun i ↦ ((hmeas i).measurable_radstromEmb_apply (xStar k)).aestronglyMeasurable)
        (M := M) fun i ↦ ?_
      filter_upwards [hsub i] with ω hω
      have hnorm : ClosedBoundedConvex.normSet (Ψ i ω : Set X) ≤ M :=
        (ClosedBoundedConvex.normSet_le_iff (Ψ i ω).nonempty (Ψ i ω).isBounded).mpr
          fun x hx ↦ hM x (hω hx)
      calc
        ‖radstromEmb (Ψ i ω) (xStar k)‖
          ≤ ‖radstromEmb (Ψ i ω)‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
        _ = ClosedBoundedConvex.normSet (Ψ i ω : Set X) := norm_radstromEmb _
        _ ≤ M := hnorm
    have hae_sub : ∀ᵐ ω ∂μ, ∀ i, (Ψ i ω : Set X) ⊆ W := eventually_countable_forall.mpr hsub
    have hae_slln : ∀ᵐ ω ∂μ, ∀ k : ℕ, Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (radstromEmb (Ψ i ω) (xStar k) -
            ∫ ω', radstromEmb (Ψ i ω') (xStar k) ∂μ)) atTop (𝓝 0) :=
      eventually_countable_forall.mpr hslln_k
    filter_upwards [hae_sub, hae_slln] with ω hω_sub hω_slln
    let u : ℕ → RadstromSpace X := fun n ↦
      radstromEmb ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) -
        radstromEmb ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i)
    have hu_mem : ∀ n, u n ∈ K := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simpa only [u, Nat.cast_zero, inv_zero, Finset.range_zero, Finset.sum_empty,
          zero_smul_closedBoundedConvex, radstromEmb_zero, sub_zero] using h0K
      · refine ⟨(_, _), ⟨?_, ?_⟩, rfl⟩
        · exact ⟨_, avg_subset_of_subset hW_conv hW_comp hW_ne hn fun i _ ↦ hω_sub i, rfl⟩
        · exact ⟨_, avg_subset_of_subset hW_conv hW_comp hW_ne hn fun i _ ↦ hU_mem i, rfl⟩
    have hcoord : ∀ k : ℕ, Tendsto (fun n ↦ u n (xStar k)) atTop (𝓝 0) := by
      intro k
      refine (hω_slln k).congr fun n ↦ ?_
      have hmean : ∀ i, ∫ ω', radstromEmb (Ψ i ω') (xStar k) ∂μ = radstromEmb (U i) (xStar k) :=
        fun i ↦ by
          obtain ⟨hU_int, hU_eq⟩ := hasBochnerIntegral_iff.mp (hU i)
          simpa only [BoundedContinuousFunction.evalCLM_apply, hU_eq] using
            (BoundedContinuousFunction.evalCLM ℝ (xStar k)).integral_comp_comm hU_int
      have hlin : ∀ (F : ℕ → ClosedBoundedConvex X),
          radstromEmb ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, F i) (xStar k) =
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, radstromEmb (F i) (xStar k) := fun F ↦ by
        rw [radstromEmb_smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), radstromEmb_finset_sum]
        simp [smul_eq_mul]
      simp only [u, sub_apply, hlin, hmean, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]
    have hnorm_tend : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) :=
      tendsto_zero_in_compact_of_forall_sphere_apply hK_comp h0K xStar hsep hu_mem hcoord
    exact hnorm_tend.congr fun n ↦ norm_radstromEmb_sub _ _
  · rw [not_nontrivial_iff_subsingleton] at hX
    have hemp : IsEmpty (Metric.sphere (0 : StrongDual ℝ X) 1) := ⟨fun f ↦ by
      have h1 : ‖f.1‖ = 1 := mem_sphere_zero_iff_norm.mp f.2
      have hf0 : f.1 = 0 := ContinuousLinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero, zero_apply]
      simp [hf0] at h1⟩
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hzero : (fun n : ℕ ↦
        dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i)) = fun _ ↦ 0 := by
      ext n
      rw [← dist_radstromEmb]
      exact BoundedContinuousFunction.dist_zero_of_empty
    rw [hzero]
    exact tendsto_const_nhds

/-- Companion form of the compact convex envelope SLLN directly using `bochnerIntegral`, where
Bochner integrability follows automatically from the compact envelope. -/
theorem tendsto_hausdorffDist_mean_of_ae_subset_isCompact {X Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ψ : ℕ → Ω → ClosedBoundedConvex X}
    (hind : IndepRandomSets Ψ μ) (hmeas : ∀ n, IsRandomSet (Ψ n))
    {W : Set X} (hW_conv : Convex ℝ W) (hW_comp : IsCompact W)
    (hsub : ∀ n, ∀ᵐ ω ∂μ, (Ψ n ω : Set X) ⊆ W) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) μ)) atTop (𝓝 0) :=
  tendsto_hausdorffDist_mean_of_hasBochnerIntegral_of_ae_subset_isCompact hind hmeas
    (fun n ↦
      ((hmeas n).isBochnerIntegrable_of_ae_subset_isCompact hW_comp (hsub n)).hasBochnerIntegral)
    hW_conv hW_comp hsub

end CompactEnvelopeSLLN

/-! ### 3. Finite-Dimensional Full Form of the SLLN -/

section FiniteDimSLLN

universe w u

/-- **Full form of the SLLN for random sets in finite-dimensional normed spaces**
(`HasBochnerIntegral` form): every uniformly bounded independent sequence of random sets $(\Psi_n)$
in a finite-dimensional real normed space $X$ satisfies
$\rho_H(\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega), \frac{1}{n}\sum_{i=1}^n U_i) \to 0$ almost
surely. -/
theorem tendsto_hausdorffDist_mean_of_finiteDimensional_of_hasBochnerIntegral {X Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ψ : ℕ → Ω → ClosedBoundedConvex X} {U : ℕ → ClosedBoundedConvex X}
    (hind : IndepRandomSets Ψ μ) (hmeas : ∀ n, IsRandomSet (Ψ n))
    (hU : ∀ n, HasBochnerIntegral (Ψ n) (U n) μ)
    {M : ℝ} (hbdd : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i)) atTop (𝓝 0) := by
  refine tendsto_hausdorffDist_mean_of_hasBochnerIntegral_of_ae_subset_isCompact hind hmeas hU
    (convex_closedBall (0 : X) (max M 0)) (ProperSpace.isCompact_closedBall (0 : X) (max M 0))
    fun n ↦ ?_
  filter_upwards [hbdd n] with ω hω x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (ClosedBoundedConvex.norm_le_normSet (Ψ n ω).isBounded hx).trans
    (hω.trans (le_max_left M 0))

/-- **Full form of the SLLN for random sets in finite-dimensional normed spaces**
(`bochnerIntegral` form): Bochner integrability is deduced automatically from finite
dimensionality and uniform norm boundedness. -/
theorem tendsto_hausdorffDist_mean_of_finiteDimensional {X Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ψ : ℕ → Ω → ClosedBoundedConvex X}
    (hind : IndepRandomSets Ψ μ) (hmeas : ∀ n, IsRandomSet (Ψ n))
    {M : ℝ} (hbdd : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) μ)) atTop (𝓝 0) :=
  tendsto_hausdorffDist_mean_of_finiteDimensional_of_hasBochnerIntegral hind hmeas
    (fun n ↦
      ((hmeas n).isBochnerIntegrable_of_finiteDimensional_of_bound (hbdd n)).hasBochnerIntegral)
    hbdd

/-- Every finite-dimensional real normed space $X$ enjoys the full form of the SLLN for random
sets (`EnjoysSetFullSLLN.{w, u} X`). -/
theorem enjoysSetFullSLLN_of_finiteDimensional (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    EnjoysSetFullSLLN.{w, u} X := by
  rw [enjoysSetFullSLLN_def]
  intro Ω _ P _ Ψ M hind hmeas hint hbdd
  exact tendsto_hausdorffDist_mean_of_finiteDimensional_of_hasBochnerIntegral hind hmeas
    (fun n ↦ (hint n).hasBochnerIntegral) hbdd

end FiniteDimSLLN

/-! ### 4. Concrete Intended-Domain Witness in `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private noncomputable def rademacherWeight (t : ℝ) : ℝ :=
  (max (-1 : ℝ) (min 1 t) + 1) / 2

private lemma measurable_rademacherWeight : Measurable rademacherWeight := by
  unfold rademacherWeight
  fun_prop

private lemma rademacherWeight_mem_Icc (t : ℝ) :
    0 ≤ rademacherWeight t ∧ rademacherWeight t ≤ 1 := by
  have h1 : -1 ≤ max (-1 : ℝ) (min 1 t) := le_max_left _ _
  have h2 : max (-1 : ℝ) (min 1 t) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> simp only [rademacherWeight] <;> linarith

private lemma integral_rademacherWeight :
    ∫ t, rademacherWeight t ∂TauCeti.Probability.rademacherMeasure = 1 / 2 := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  simp [rademacherWeight]

/-- Concrete intended-domain non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`: on the infinite
Rademacher product space, independent randomly scaled disks with alternating centers form a
uniformly norm-bounded sequence of random sets taking values inside the unit ball, having distinct
non-zero expectations $E(\Psi_0) \neq E(\Psi_1)$, and satisfying the full form of the SLLN. -/
theorem exists_indep_randomSet_nonconst_expectation_slln_euclideanFinTwo :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ψ : ℕ → Ω → ClosedBoundedConvex (EuclideanSpace ℝ (Fin 2))),
      IndepRandomSets Ψ P ∧ (∀ n, IsRandomSet (Ψ n)) ∧ (∀ n, IsBochnerIntegrable (Ψ n) P) ∧
      (∀ n ω, (Ψ n ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1) ∧
      (∀ n ω, ClosedBoundedConvex.normSet (Ψ n ω : Set (EuclideanSpace ℝ (Fin 2))) ≤ 1) ∧
      bochnerIntegral (Ψ 0) P ≠ bochnerIntegral (Ψ 1) P ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P)) atTop (𝓝 0)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let μ : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let U₀ : ClosedBoundedConvex E := ClosedBoundedConvex.closedBall 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let c₁ : E := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
  let U₁ : ClosedBoundedConvex E :=
    ClosedBoundedConvex.closedBall c₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let V : ℕ → ClosedBoundedConvex E := fun n ↦ if Even n then U₀ else U₁
  let ψ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ rademacherWeight (ω n)
  let Ψ : ℕ → (ℕ → ℝ) → ClosedBoundedConvex E := fun n ω ↦ ψ n ω • V n
  have hψ_ind : iIndepFun ψ μ :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (t : ℝ) ↦ rademacherWeight t)
      fun _ ↦ measurable_rademacherWeight
  have hind : IndepRandomSets Ψ μ := IndepRandomSets.of_smul_const hψ_ind V
  have hmeas : ∀ n, IsRandomSet (Ψ n) := fun n ↦
    IsRandomSet.smul_const (measurable_rademacherWeight.comp (measurable_pi_apply n)) (V n)
  have hψ_int : ∀ n, Integrable (ψ n) μ := fun n ↦ by
    refine Integrable.of_mem_Icc 0 1
      (measurable_rademacherWeight.comp (measurable_pi_apply n)).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ rademacherWeight_mem_Icc (ω n))
  have hψ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ ψ n ω := fun n ↦
    Filter.Eventually.of_forall fun ω ↦ (rademacherWeight_mem_Icc (ω n)).1
  have hψ_mean : ∀ n, ∫ ω, ψ n ω ∂μ = 1 / 2 := fun n ↦ by
    dsimp only [μ, ψ]
    rw [← integral_map (measurable_pi_apply n).aemeasurable
      measurable_rademacherWeight.aestronglyMeasurable,
      Measure.infinitePi_map_eval, integral_rademacherWeight]
  have hint : ∀ n, IsBochnerIntegrable (Ψ n) μ := fun n ↦
    isBochnerIntegrable_iff.mpr
      ⟨_, hasBochnerIntegral_smul_const_of_nonneg (hψ_int n) (hψ_nn n) (V n)⟩
  have hE : ∀ n, bochnerIntegral (Ψ n) μ = (1 / 2 : ℝ) • V n := fun n ↦ by
    rw [bochnerIntegral_smul_const_of_nonneg (hψ_int n) (hψ_nn n) (V n), hψ_mean n]
  have hc₁_norm : ‖c₁‖ = 1 / 2 := by
    change ‖EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)‖ = 1 / 2
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hV_norm : ∀ n, ∀ x ∈ V n, ‖x‖ ≤ 1 := fun n x hx ↦ by
    dsimp only [V] at hx
    split_ifs at hx
    · change x ∈ (U₀ : Set E) at hx
      rw [ClosedBoundedConvex.coe_closedBall, Metric.mem_closedBall, dist_zero_right] at hx
      linarith
    · change x ∈ (U₁ : Set E) at hx
      rw [ClosedBoundedConvex.coe_closedBall, Metric.mem_closedBall, dist_eq_norm] at hx
      calc
        ‖x‖ = ‖(x - c₁) + c₁‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - c₁‖ + ‖c₁‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hx hc₁_norm.le
        _ = 1 := by norm_num
  have hsub : ∀ n ω, (Ψ n ω : Set E) ⊆ Metric.closedBall 0 1 := fun n ω x hx ↦ by
    change x ∈ ((ψ n ω • V n : ClosedBoundedConvex E) : Set E) at hx
    rw [ClosedBoundedConvex.coe_smul, Set.mem_smul_set] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (rademacherWeight_mem_Icc (ω n)).1]
    exact (mul_le_mul (rademacherWeight_mem_Icc (ω n)).2 (hV_norm n y hy) (norm_nonneg y)
      zero_le_one).trans_eq (one_mul 1)
  have hbdd : ∀ n ω, ClosedBoundedConvex.normSet (Ψ n ω : Set E) ≤ 1 := fun n ω ↦ by
    rw [ClosedBoundedConvex.normSet_le_iff (Ψ n ω).nonempty (Ψ n ω).isBounded]
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsub n ω hx
  have hne_exp : bochnerIntegral (Ψ 0) μ ≠ bochnerIntegral (Ψ 1) μ := by
    rw [hE 0, hE 1]
    simp only [V, Nat.even_iff, Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero]
    intro heq
    let p : E := (1 / 2 : ℝ) • (2 • c₁)
    have hp_mem1 : p ∈ ((1 / 2 : ℝ) • U₁ : ClosedBoundedConvex E) := by
      change p ∈ (((1 / 2 : ℝ) • U₁ : ClosedBoundedConvex E) : Set E)
      rw [ClosedBoundedConvex.coe_smul, ClosedBoundedConvex.coe_closedBall]
      refine ⟨2 • c₁, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm, two_smul, add_sub_cancel_right]
      exact hc₁_norm.le
    have hp_mem0 : p ∈ ((1 / 2 : ℝ) • U₀ : ClosedBoundedConvex E) := heq ▸ hp_mem1
    change p ∈ (((1 / 2 : ℝ) • U₀ : ClosedBoundedConvex E) : Set E) at hp_mem0
    rw [ClosedBoundedConvex.coe_smul, ClosedBoundedConvex.coe_closedBall] at hp_mem0
    obtain ⟨y, hy, hpy⟩ := hp_mem0
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hp_norm : ‖p‖ = 1 / 2 := by
      have hp_eq : p = c₁ := by dsimp [p]; module
      rw [hp_eq, hc₁_norm]
    have hy_norm : ‖p‖ ≤ 1 / 4 := by
      rw [← hpy, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    linarith
  have hslln_all := enjoysSetFullSLLN_of_finiteDimensional.{0, 0} E
  rw [enjoysSetFullSLLN_def] at hslln_all
  have hslln : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) μ)) atTop (𝓝 0) :=
    hslln_all (ℕ → ℝ) μ Ψ 1 hind hmeas hint (fun n ↦ Filter.Eventually.of_forall (hbdd n))
  exact ⟨ℕ → ℝ, inferInstance, μ, inferInstance, Ψ, hind, hmeas, hint, hsub, hbdd, hne_exp, hslln⟩

end Witness

end Papers.arxiv_2410_04832
