module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth Approximations, Gradient Outer Limits, and Gradient Consistency

Clarke-subdifferential Hilbert bridges, smooth approximation families (`IsSmoothApproxFamilyOn`),
sequential gradient outer limits (`gradOuterLimit`), pointwise and domain-level gradient consistency
(`IsGradientConsistentAt`, `IsGradientConsistentOn`), and automatic local gradient boundedness
near locally Lipschitz points (Section 2.2 of `smoothing_bilevel.tex`, `arXiv:2401.17852`).
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-! ### 1. Clarke Subdifferential and Open-Set `C¹` Gradient Bridges -/

section HilbertBridges
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, `NonsmoothOptimization.clarkeGradSet` coincides with
`VariationalAnalysis.clarkeGradSubdiff`. -/
@[scoped simp] theorem clarkeGradSet_eq_clarkeGradSubdiff (f : E → ℝ) (x : E) :
    NonsmoothOptimization.clarkeGradSet f x = VariationalAnalysis.clarkeGradSubdiff f x := by
  ext v
  rw [NonsmoothOptimization.mem_clarkeGradSet_iff, VariationalAnalysis.mem_clarkeGradSubdiff_iff]
  have h : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by ext w; rfl
  rw [h]

/-- On an open subset `O`, a `C¹` scalar function `φ` admits `gradient φ x` as its Fréchet gradient
at every `x ∈ O`. -/
theorem hasGradientAt_gradient_of_contDiffOn {O : Set E} {φ : E → ℝ} {x : E}
    (hO : IsOpen O) (hφ : ContDiffOn ℝ 1 φ O) (hx : x ∈ O) :
    HasGradientAt φ (gradient φ x) x :=
  ((hφ.contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero).hasGradientAt

/-- On an open subset `O`, the Hilbert gradient `gradient φ` of a `C¹` function is continuous. -/
theorem continuousOn_gradient_of_contDiffOn {O : Set E} {φ : E → ℝ}
    (hO : IsOpen O) (hφ : ContDiffOn ℝ 1 φ O) : ContinuousOn (gradient φ) O :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hφ.fderiv_of_isOpen hO (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn

/-- On an open subset `O`, if `φ` admits a continuous gradient field `g'` at every point of `O`,
then `φ` is `C¹` on `O` and `gradient φ` agrees with `g'` on `O`. -/
theorem contDiffOn_one_of_hasGradientAt {O : Set E} {φ : E → ℝ} {g' : E → E}
    (hO : IsOpen O) (hgrad : ∀ x ∈ O, HasGradientAt φ (g' x) x) (hcont : ContinuousOn g' O) :
    ContDiffOn ℝ 1 φ O ∧ ∀ x ∈ O, gradient φ x = g' x := by
  refine ⟨?_, fun x hx ↦ (hgrad x hx).gradient⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hO, contDiffOn_zero]
  exact ⟨fun x hx ↦ (hgrad x hx).differentiableAt.differentiableWithinAt, by simp,
    ((InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hcont).congr fun x hx ↦
      (hgrad x hx).hasFDerivAt.fderiv⟩

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔ HasFDerivAt f (innerSL ℝ g) x := by
  have h : InnerProductSpace.toDual ℝ E g = innerSL ℝ g := by ext w; rfl
  rw [hasGradientAt_iff_hasFDerivAt, h]

private lemma gradient_neg_apply (f : E → ℝ) (x : E) : gradient (-f) x = -gradient f x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (-f) x) = _; rw [fderiv_neg, map_neg]; rfl
end HilbertBridges

/-! ### 2. Smooth Approximation Families -/

section SmoothApproxFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A parameterized family `φμ : ℝ → E → ℝ` is a family of smooth approximations of `φ : E → ℝ` on
`O : Set E` if `φμ μ` is `C¹` on `O` for every `μ > 0` and `φμ μ z → φ z₀` as `(z, μ) → (z₀, 0⁺)`
for every `z₀ ∈ O`. -/
@[expose] def IsSmoothApproxFamilyOn (O : Set E) (φ : E → ℝ) (φμ : ℝ → E → ℝ) : Prop :=
  (∀ μ > 0, ContDiffOn ℝ 1 (φμ μ) O) ∧
    ∀ z₀ ∈ O, Tendsto (fun p : E × ℝ ↦ φμ p.2 p.1) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 (φ z₀))

/-- Logical characterization of `Papers.arxiv_2401_17852.IsSmoothApproxFamilyOn`. -/
theorem isSmoothApproxFamilyOn_iff {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ} :
    IsSmoothApproxFamilyOn O φ φμ ↔ (∀ μ > 0, ContDiffOn ℝ 1 (φμ μ) O) ∧
      ∀ z₀ ∈ O, Tendsto (fun p : E × ℝ ↦ φμ p.2 p.1) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 (φ z₀)) := Iff.rfl

/-- Each member `φμ μ` (`μ > 0`) of a smooth approximation family on `O` is `C¹` on `O`. -/
theorem IsSmoothApproxFamilyOn.contDiffOn {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (hsm : IsSmoothApproxFamilyOn O φ φμ) {μ : ℝ} (hμ : 0 < μ) : ContDiffOn ℝ 1 (φμ μ) O :=
  hsm.1 μ hμ

/-- Joint filter convergence `φμ μ z → φ z₀` along `𝓝 z₀ ×ˢ 𝓝[>] 0` at any `z₀ ∈ O`. -/
theorem IsSmoothApproxFamilyOn.tendsto_prod {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (hsm : IsSmoothApproxFamilyOn O φ φμ) {z₀ : E} (hz₀ : z₀ ∈ O) :
    Tendsto (fun p : E × ℝ ↦ φμ p.2 p.1) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 (φ z₀)) := hsm.2 z₀ hz₀

/-- Sequential convergence of a smooth approximation family along `z k → z₀ ∈ O` and
`0 < μ k → 0`. -/
theorem IsSmoothApproxFamilyOn.tendsto_seq {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (hsm : IsSmoothApproxFamilyOn O φ φμ) {z₀ : E} (hz₀ : z₀ ∈ O) {z : ℕ → E} {μ : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 z₀)) (hμ_pos : ∀ k, 0 < μ k) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun k ↦ φμ (μ k) (z k)) atTop (𝓝 (φ z₀)) :=
  (hsm.2 z₀ hz₀).comp (hz.prodMk (tendsto_nhdsWithin_iff.2 ⟨hμ, Eventually.of_forall hμ_pos⟩))

/-- Sequential criterion for `IsSmoothApproxFamilyOn`. -/
theorem isSmoothApproxFamilyOn_of_seq {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (hreg : ∀ μ > 0, ContDiffOn ℝ 1 (φμ μ) O)
    (hseq : ∀ z₀ ∈ O, ∀ (z : ℕ → E) (μ : ℕ → ℝ), Tendsto z atTop (𝓝 z₀) → (∀ k, 0 < μ k) →
      Tendsto μ atTop (𝓝 0) → Tendsto (fun k ↦ φμ (μ k) (z k)) atTop (𝓝 (φ z₀))) :
    IsSmoothApproxFamilyOn O φ φμ := by
  refine ⟨hreg, fun z₀ hz₀ ↦ Filter.tendsto_iff_seq_tendsto.2 fun p hp ↦ ?_⟩
  obtain ⟨hz, hμw⟩ := Filter.tendsto_prod_iff'.1 hp
  obtain ⟨hμ, hev⟩ := tendsto_nhdsWithin_iff.1 hμw
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact (tendsto_add_atTop_iff_nat N).1 <| hseq z₀ hz₀ (fun k ↦ (p (k + N)).1)
    (fun k ↦ (p (k + N)).2) (hz.comp (tendsto_add_atTop_nat N))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) (hμ.comp (tendsto_add_atTop_nat N))

/-- Equivalence between `IsSmoothApproxFamilyOn` and its sequential formulation. -/
theorem isSmoothApproxFamilyOn_iff_seq {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ} :
    IsSmoothApproxFamilyOn O φ φμ ↔ (∀ μ > 0, ContDiffOn ℝ 1 (φμ μ) O) ∧
      ∀ z₀ ∈ O, ∀ (z : ℕ → E) (μ : ℕ → ℝ), Tendsto z atTop (𝓝 z₀) → (∀ k, 0 < μ k) →
        Tendsto μ atTop (𝓝 0) → Tendsto (fun k ↦ φμ (μ k) (z k)) atTop (𝓝 (φ z₀)) :=
  ⟨fun h ↦ ⟨h.1, fun _ hz₀ _ _ hz hp hm ↦ h.tendsto_seq hz₀ hz hp hm⟩,
    fun ⟨h1, h2⟩ ↦ isSmoothApproxFamilyOn_of_seq h1 h2⟩

/-- Negating a smooth approximation family yields a smooth approximation family of `-φ`. -/
theorem IsSmoothApproxFamilyOn.neg {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (hsm : IsSmoothApproxFamilyOn O φ φμ) : IsSmoothApproxFamilyOn O (-φ) (fun μ z ↦ -φμ μ z) :=
  ⟨fun μ hμ ↦ (hsm.1 μ hμ).neg, fun z₀ hz₀ ↦ (hsm.2 z₀ hz₀).neg⟩

/-- Pointwise addition of smooth approximation families on `O`. -/
theorem IsSmoothApproxFamilyOn.add {O : Set E} {φ ψ : E → ℝ} {φμ ψμ : ℝ → E → ℝ}
    (hφ : IsSmoothApproxFamilyOn O φ φμ) (hψ : IsSmoothApproxFamilyOn O ψ ψμ) :
    IsSmoothApproxFamilyOn O (φ + ψ) (fun μ z ↦ φμ μ z + ψμ μ z) :=
  ⟨fun μ hμ ↦ (hφ.1 μ hμ).add (hψ.1 μ hμ), fun z₀ hz₀ ↦ (hφ.2 z₀ hz₀).add (hψ.2 z₀ hz₀)⟩

/-- Pointwise subtraction of smooth approximation families on `O`. -/
theorem IsSmoothApproxFamilyOn.sub {O : Set E} {φ ψ : E → ℝ} {φμ ψμ : ℝ → E → ℝ}
    (hφ : IsSmoothApproxFamilyOn O φ φμ) (hψ : IsSmoothApproxFamilyOn O ψ ψμ) :
    IsSmoothApproxFamilyOn O (φ - ψ) (fun μ z ↦ φμ μ z - ψμ μ z) :=
  ⟨fun μ hμ ↦ (hφ.1 μ hμ).sub (hψ.1 μ hμ), fun z₀ hz₀ ↦ (hφ.2 z₀ hz₀).sub (hψ.2 z₀ hz₀)⟩

/-- Scalar multiplication of a smooth approximation family on `O` by a real constant `c`. -/
theorem IsSmoothApproxFamilyOn.const_smul {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (hsm : IsSmoothApproxFamilyOn O φ φμ) (c : ℝ) :
    IsSmoothApproxFamilyOn O (c • φ) (fun μ z ↦ c * φμ μ z) :=
  ⟨fun μ hμ ↦ (hsm.1 μ hμ).const_smul c, fun z₀ hz₀ ↦ (hsm.2 z₀ hz₀).const_mul c⟩

/-- Restriction of a smooth approximation family to a subset `O' ⊆ O`. -/
theorem IsSmoothApproxFamilyOn.mono {O O' : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (hsm : IsSmoothApproxFamilyOn O φ φμ) (hsub : O' ⊆ O) : IsSmoothApproxFamilyOn O' φ φμ :=
  ⟨fun μ hμ ↦ (hsm.1 μ hμ).mono hsub, fun z₀ hz₀ ↦ hsm.2 z₀ (hsub hz₀)⟩

/-- Heine–Borel uniform convergence on compact subsets: if `O` is open, `φ` is continuous on `O`,
and `φμ` is a smooth approximation family of `φ` on `O`, then `φμ μ` converges to `φ` uniformly on
every compact subset `K ⊆ O` as `μ → 0⁺`. -/
theorem IsSmoothApproxFamilyOn.tendstoUniformlyOn_of_isCompact {O K : Set E} {φ : E → ℝ}
    {φμ : ℝ → E → ℝ} (hsm : IsSmoothApproxFamilyOn O φ φμ) (hO : IsOpen O)
    (hφ : ContinuousOn φ O) (hKO : K ⊆ O) (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ z ∈ K, |φμ μ z - φ z| < ε := by
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ _ _ hz ↦ False.elim hz⟩
  have hlocal : ∀ x ∈ K, ∃ r > 0, ∃ δx > 0,
      (∀ z ∈ ball x r, ∀ μ ∈ Ioo 0 δx, |φμ μ z - φ x| < ε / 2) ∧
      (∀ z ∈ ball x r, |φ z - φ x| < ε / 2) := fun x hx ↦ by
    have h1 : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, |φμ p.2 p.1 - φ x| < ε / 2 :=
      (hsm.2 x (hKO hx)).eventually <| Filter.mem_of_superset
        (Metric.ball_mem_nhds (φ x) (half_pos hε)) fun y hy ↦ by simpa [Real.dist_eq] using hy
    obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := eventually_prod_iff.1 h1
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU₁
    obtain ⟨δx, hδx, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV₁
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1
      ((hφ x (hKO hx)).continuousAt (hO.mem_nhds (hKO hx))) (ε / 2) (half_pos hε)
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, δx, hδx,
      fun z hz μ hμ ↦ hUV (hball₁ (ball_subset_ball (min_le_left _ _) hz)) (hIoo hμ),
      fun z hz ↦ by simpa [Real.dist_eq] using hball₂ (lt_of_lt_of_le hz (min_le_right _ _))⟩
  classical
  let rad : E → ℝ := fun x ↦ if hx : x ∈ K then (hlocal x hx).choose else 1
  let del : E → ℝ := fun x ↦ if hx : x ∈ K then (hlocal x hx).choose_spec.2.choose else 1
  have hrad_pos : ∀ x ∈ K, 0 < rad x := fun x hx ↦ by
    simp only [rad, hx, ↓reduceDIte]; exact (hlocal x hx).choose_spec.1
  have hdel_pos : ∀ x ∈ K, 0 < del x := fun x hx ↦ by
    simp only [del, hx, ↓reduceDIte]; exact (hlocal x hx).choose_spec.2.choose_spec.1
  obtain ⟨t, htK, ht_fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball (x := x) (ε := rad x)) fun x hx ↦
      mem_biUnion hx (mem_ball_self (hrad_pos x hx))
  let tf : Finset E := ht_fin.toFinset
  have htf_ne : tf.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    obtain ⟨x₀, hx₀⟩ := hKne; obtain ⟨x, hxt, _⟩ := mem_iUnion₂.1 (hcov hx₀)
    have : x ∈ tf := ht_fin.mem_toFinset.2 hxt; simp [hemp] at this
  refine ⟨tf.inf' htf_ne del,
    (Finset.lt_inf'_iff htf_ne).2 fun x hx ↦ hdel_pos x (htK (ht_fin.mem_toFinset.1 hx)),
    fun μ hμ z hz ↦ ?_⟩
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcov hz)
  have hxK : x ∈ K := htK hxt
  have hzx' : z ∈ ball x (hlocal x hxK).choose := by simpa [rad, hxK] using hzx
  have hμ' : μ ∈ Ioo 0 (hlocal x hxK).choose_spec.2.choose := ⟨hμ.1, hμ.2.trans_le
    ((Finset.inf'_le del (ht_fin.mem_toFinset.2 hxt)).trans_eq (by simp [del, hxK]))⟩
  have hb := (hlocal x hxK).choose_spec.2.choose_spec.2
  have htri : |φμ μ z - φ z| ≤ |φμ μ z - φ x| + |φ z - φ x| := by
    rw [abs_sub_comm (φ z) (φ x)]; exact abs_sub_le (φμ μ z) (φ x) (φ z)
  linarith [hb.1 z hzx' μ hμ', hb.2 z hzx']

/-- Positive witness for `IsSmoothApproxFamilyOn` on any nontrivial real inner product space. -/
theorem exists_nontrivial_isSmoothApproxFamilyOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (φ : H → ℝ) (φμ : ℝ → H → ℝ) (a b : H),
      a ≠ b ∧ φ a ≠ φ b ∧ IsSmoothApproxFamilyOn Set.univ φ φμ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let L := innerSL ℝ v₀
  refine ⟨L, fun μ z ↦ L z + μ, 0, v₀, hv₀.symm, ?_,
    fun _ _ ↦ L.contDiff.contDiffOn.add contDiffOn_const, fun z₀ _ ↦ ?_⟩
  · dsimp only [L]; rw [innerSL_apply_apply, innerSL_apply_apply, inner_zero_right,
      real_inner_self_eq_norm_sq]
    exact (sq_pos_of_pos (norm_pos_iff.2 hv₀)).ne
  · have hfst : Tendsto (fun p : H × ℝ ↦ L p.1) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 (L z₀)) :=
      (L.continuous.continuousAt (x := z₀)).tendsto.comp tendsto_fst
    have hsnd : Tendsto (fun p : H × ℝ ↦ p.2) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 0) :=
      (tendsto_snd (f := 𝓝 z₀) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds
    simpa using hfst.add hsnd

/-- Negative witness for `IsSmoothApproxFamilyOn` on any nontrivial real normed space. -/
theorem exists_nontrivial_not_isSmoothApproxFamilyOn [Nontrivial E] :
    ∃ (φ : E → ℝ) (φμ : ℝ → E → ℝ), ¬ IsSmoothApproxFamilyOn Set.univ φ φμ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ 0, fun _ _ ↦ ‖v₀‖, fun h ↦ hv₀ ?_⟩
  exact norm_eq_zero.1 <| tendsto_nhds_unique tendsto_const_nhds <|
    h.tendsto_seq (mem_univ (0 : E)) (z := fun _ ↦ 0) (μ := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      tendsto_const_nhds (fun k ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
end SmoothApproxFamily

/-! ### 3. Gradient Outer Limit and Gradient Consistency -/

section GradientConsistency
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sequential outer limit `limsup_{z → z₀, μ ↘ 0} ∇ φ_μ(z)` of the gradients of `φμ` at `z₀`. -/
@[expose] def gradOuterLimit (φμ : ℝ → E → ℝ) (z₀ : E) : Set E :=
  {ξ : E | ∃ (z : ℕ → E) (μ : ℕ → ℝ), Tendsto z atTop (𝓝 z₀) ∧ (∀ k, 0 < μ k) ∧
    Tendsto μ atTop (𝓝 0) ∧ Tendsto (fun k ↦ gradient (φμ (μ k)) (z k)) atTop (𝓝 ξ)}

/-- Membership characterization for `Papers.arxiv_2401_17852.gradOuterLimit`. -/
theorem mem_gradOuterLimit_iff {φμ : ℝ → E → ℝ} {z₀ ξ : E} :
    ξ ∈ gradOuterLimit φμ z₀ ↔ ∃ (z : ℕ → E) (μ : ℕ → ℝ), Tendsto z atTop (𝓝 z₀) ∧
      (∀ k, 0 < μ k) ∧ Tendsto μ atTop (𝓝 0) ∧
      Tendsto (fun k ↦ gradient (φμ (μ k)) (z k)) atTop (𝓝 ξ) := Iff.rfl

/-- Equivalence of `gradOuterLimit` with sequences having `StrictAnti μ`. -/
theorem mem_gradOuterLimit_iff_strictAnti {φμ : ℝ → E → ℝ} {z₀ ξ : E} :
    ξ ∈ gradOuterLimit φμ z₀ ↔
      ∃ (z : ℕ → E) (μ : ℕ → ℝ), StrictAnti μ ∧ Tendsto z atTop (𝓝 z₀) ∧ (∀ k, 0 < μ k) ∧
        Tendsto μ atTop (𝓝 0) ∧ Tendsto (fun k ↦ gradient (φμ (μ k)) (z k)) atTop (𝓝 ξ) := by
  refine ⟨fun ⟨z, μ, hz, hμ_pos, hμ, hg⟩ ↦ ?_,
    fun ⟨z, μ, _, hz, hp, hm, hg⟩ ↦ ⟨z, μ, hz, hp, hm, hg⟩⟩
  have hex : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ μ m < μ n := fun n ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hμ.eventually (Iio_mem_nhds (hμ_pos n)))
    exact ⟨max M (n + 1), lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _),
      hM _ (le_max_left _ _)⟩
  let ns : ℕ → ℕ := fun k ↦
    Nat.rec 0 (fun _ prev ↦ @Nat.find _ (Classical.decPred _) (hex prev)) k
  have hns_step : ∀ k, ns k < ns (k + 1) ∧ μ (ns (k + 1)) < μ (ns k) :=
    fun k ↦ @Nat.find_spec _ (Classical.decPred _) (hex (ns k))
  have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦ (hns_step k).1
  exact ⟨z ∘ ns, μ ∘ ns, strictAnti_nat_of_succ_lt fun k ↦ (hns_step k).2,
    hz.comp hns_mono.tendsto_atTop, fun k ↦ hμ_pos (ns k), hμ.comp hns_mono.tendsto_atTop,
    hg.comp hns_mono.tendsto_atTop⟩

/-- Negation symmetry: `gradOuterLimit (fun μ z ↦ -φμ μ z) z₀ = -gradOuterLimit φμ z₀`. -/
theorem gradOuterLimit_neg (φμ : ℝ → E → ℝ) (z₀ : E) :
    gradOuterLimit (fun μ z ↦ -φμ μ z) z₀ = -gradOuterLimit φμ z₀ := by
  ext ξ; rw [Set.mem_neg, mem_gradOuterLimit_iff, mem_gradOuterLimit_iff]
  refine ⟨fun ⟨z, μ, hz, hp, hm, hg⟩ ↦ ⟨z, μ, hz, hp, hm, ?_⟩,
    fun ⟨z, μ, hz, hp, hm, hg⟩ ↦ ⟨z, μ, hz, hp, hm, ?_⟩⟩
  · have h := hg.neg
    rwa [show (fun k ↦ -gradient (fun w ↦ -φμ (μ k) w) (z k)) =
      fun k ↦ gradient (φμ (μ k)) (z k) from funext fun k ↦ by
        change -gradient (-φμ (μ k)) (z k) = _; rw [gradient_neg_apply, neg_neg]] at h
  · have h := hg.neg
    rwa [neg_neg, show (fun k ↦ -gradient (φμ (μ k)) (z k)) =
      fun k ↦ gradient (fun w ↦ -φμ (μ k) w) (z k) from
        funext fun k ↦ (gradient_neg_apply (φμ (μ k)) (z k)).symm] at h

/-- Pointwise gradient consistency of `φμ` for `φ` at `z₀`: `gradOuterLimit φμ z₀` is nonempty and
contained in `VariationalAnalysis.clarkeGradSubdiff φ z₀`. -/
@[expose] def IsGradientConsistentAt (φ : E → ℝ) (φμ : ℝ → E → ℝ) (z₀ : E) : Prop :=
  (gradOuterLimit φμ z₀).Nonempty ∧
    gradOuterLimit φμ z₀ ⊆ VariationalAnalysis.clarkeGradSubdiff φ z₀

/-- Logical characterization of `Papers.arxiv_2401_17852.IsGradientConsistentAt`. -/
theorem isGradientConsistentAt_iff {φ : E → ℝ} {φμ : ℝ → E → ℝ} {z₀ : E} :
    IsGradientConsistentAt φ φμ z₀ ↔ (gradOuterLimit φμ z₀).Nonempty ∧
      gradOuterLimit φμ z₀ ⊆ VariationalAnalysis.clarkeGradSubdiff φ z₀ := Iff.rfl

/-- Negation preserves pointwise gradient consistency. -/
theorem IsGradientConsistentAt.neg {φ : E → ℝ} {φμ : ℝ → E → ℝ} {z₀ : E}
    (h : IsGradientConsistentAt φ φμ z₀) :
    IsGradientConsistentAt (-φ) (fun μ z ↦ -φμ μ z) z₀ := by
  rw [isGradientConsistentAt_iff, gradOuterLimit_neg, VariationalAnalysis.clarkeGradSubdiff_neg]
  exact ⟨h.1.neg, Set.neg_subset_neg.2 h.2⟩

/-- Every sequential cluster point of `k ↦ gradient (φμ (μ k)) (z k)` along `z k → z₀` and
`0 < μ k → 0` belongs to `VariationalAnalysis.clarkeGradSubdiff φ z₀`. -/
theorem clusterPt_mem_clarkeGradSubdiff_of_isGradientConsistentAt {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    {z₀ : E} (hgc : IsGradientConsistentAt φ φμ z₀) {z : ℕ → E} {μ : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 z₀)) (hμ_pos : ∀ k, 0 < μ k) (hμ : Tendsto μ atTop (𝓝 0))
    {ξ : E} (hξ : MapClusterPt ξ atTop (fun k ↦ gradient (φμ (μ k)) (z k))) :
    ξ ∈ VariationalAnalysis.clarkeGradSubdiff φ z₀ := by
  obtain ⟨ns, hns, hlim⟩ := hξ.tendsto_subseq
  exact hgc.2 ⟨z ∘ ns, μ ∘ ns, hz.comp hns.tendsto_atTop, fun k ↦ hμ_pos (ns k),
    hμ.comp hns.tendsto_atTop, hlim⟩

/-- Domain-level gradient consistency of a smooth approximation family `φμ` for `φ` on `O`. -/
@[expose] def IsGradientConsistentOn (O : Set E) (φ : E → ℝ) (φμ : ℝ → E → ℝ) : Prop :=
  IsOpen O ∧ ContinuousOn φ O ∧ IsSmoothApproxFamilyOn O φ φμ ∧
    ∀ z₀ ∈ O, IsGradientConsistentAt φ φμ z₀

/-- Logical characterization of `Papers.arxiv_2401_17852.IsGradientConsistentOn`. -/
theorem isGradientConsistentOn_iff {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ} :
    IsGradientConsistentOn O φ φμ ↔ IsOpen O ∧ ContinuousOn φ O ∧
      IsSmoothApproxFamilyOn O φ φμ ∧ ∀ z₀ ∈ O, IsGradientConsistentAt φ φμ z₀ := Iff.rfl

/-- Negation preserves domain-level gradient consistency on `O`. -/
theorem IsGradientConsistentOn.neg {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (h : IsGradientConsistentOn O φ φμ) :
    IsGradientConsistentOn O (-φ) (fun μ z ↦ -φμ μ z) :=
  ⟨h.1, h.2.1.neg, h.2.2.1.neg, fun z₀ hz₀ ↦ (h.2.2.2 z₀ hz₀).neg⟩

/-- Restriction of `IsGradientConsistentOn` to an open subset `O' ⊆ O`. -/
theorem IsGradientConsistentOn.mono {O O' : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ}
    (h : IsGradientConsistentOn O φ φμ) (hO' : IsOpen O') (hsub : O' ⊆ O) :
    IsGradientConsistentOn O' φ φμ :=
  ⟨hO', h.2.1.mono hsub, h.2.2.1.mono hsub, fun z₀ hz₀ ↦ h.2.2.2 z₀ (hsub hz₀)⟩

/-- On any nontrivial real Hilbert space `E`, there exists a non-constant target `φ` and a
`μ`-dependent smooth approximation family satisfying `IsGradientConsistentOn Set.univ`. -/
theorem exists_nontrivial_isGradientConsistentOn [Nontrivial E] :
    ∃ (φ : E → ℝ) (φμ : ℝ → E → ℝ) (a b : E),
      a ≠ b ∧ φ a ≠ φ b ∧ (∀ μ > 0, φμ μ ≠ φ) ∧ IsGradientConsistentOn Set.univ φ φμ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  refine ⟨fun z ↦ ⟪v₀, z⟫_ℝ, fun μ z ↦ ⟪v₀, z⟫_ℝ + μ, 0, v₀, hv₀.symm, ?_,
    fun μ hμ hEq ↦ ?_, isOpen_univ, (innerSL ℝ v₀).continuous.continuousOn, ?_, fun z₀ _ ↦ ?_⟩
  · dsimp only; rw [inner_zero_right, real_inner_self_eq_norm_sq]
    exact (sq_pos_of_pos (norm_pos_iff.2 hv₀)).ne
  · have h0 := congr_fun hEq 0; simp only [inner_zero_right, zero_add] at h0; linarith
  · have hgrad : ∀ (μ : ℝ) (z : E), HasGradientAt (fun w : E ↦ ⟪v₀, w⟫_ℝ + μ) v₀ z := fun μ z ↦ by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      simpa using ((innerSL ℝ v₀).hasFDerivAt (x := z)).add_const μ
    refine ⟨fun μ _ ↦ (contDiffOn_one_of_hasGradientAt isOpen_univ (fun z _ ↦ hgrad μ z)
      continuousOn_const).1, fun z₀ _ ↦ ?_⟩
    have hfst : Tendsto (fun p : E × ℝ ↦ ⟪v₀, p.1⟫_ℝ) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 ⟪v₀, z₀⟫_ℝ) :=
      ((innerSL ℝ v₀).continuous.continuousAt (x := z₀)).tendsto.comp tendsto_fst
    have hsnd : Tendsto (fun p : E × ℝ ↦ p.2) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 0) :=
      (tendsto_snd (f := 𝓝 z₀) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds
    simpa using hfst.add hsnd
  · have hgrad_eq : ∀ (μ : ℝ) (z : E), gradient (fun w : E ↦ ⟪v₀, w⟫_ℝ + μ) z = v₀ := fun μ z ↦
      (hasGradientAt_iff_hasFDerivAt_innerSL.2 <| by
        simpa using ((innerSL ℝ v₀).hasFDerivAt (x := z)).add_const μ).gradient
    have hcl : VariationalAnalysis.clarkeGradSubdiff (fun z : E ↦ ⟪v₀, z⟫_ℝ) z₀ = {v₀} :=
      ((innerSL ℝ v₀).hasStrictFDerivAt).clarkeGradSubdiff_eq_singleton
    refine ⟨⟨v₀, fun _ ↦ z₀, fun k : ℕ ↦ 1 / ((k : ℝ) + 1), tendsto_const_nhds,
      fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      by simp [hgrad_eq]⟩, fun ξ ⟨_, _, _, _, _, hg⟩ ↦ ?_⟩
    rw [hcl, mem_singleton_iff]; exact tendsto_nhds_unique hg (by simp [hgrad_eq])

/-- Positive witness for `IsGradientConsistentAt` on any nontrivial real Hilbert space. -/
theorem exists_nontrivial_isGradientConsistentAt [Nontrivial E] :
    ∃ (φ : E → ℝ) (φμ : ℝ → E → ℝ) (z₀ a b : E),
      a ≠ b ∧ φ a ≠ φ b ∧ IsGradientConsistentAt φ φμ z₀ :=
  let ⟨φ, φμ, a, b, hab, hφab, _, hgc⟩ := exists_nontrivial_isGradientConsistentOn (E := E)
  ⟨φ, φμ, 0, a, b, hab, hφab, hgc.2.2.2 0 (mem_univ 0)⟩

/-- Oscillating negative witness: `φμ μ z = μ * sin(⟪v₀, z⟫/μ)` satisfies `IsSmoothApproxFamilyOn`
for `0` on `Set.univ`, yet fails `IsGradientConsistentAt` at `0`. -/
theorem exists_nontrivial_not_isGradientConsistentAt [Nontrivial E] :
    ∃ (φ : E → ℝ) (φμ : ℝ → E → ℝ) (z₀ : E),
      IsSmoothApproxFamilyOn Set.univ φ φμ ∧ ¬ IsGradientConsistentAt φ φμ z₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let φμ : ℝ → E → ℝ := fun μ z ↦ μ * Real.sin (⟪v₀, z⟫_ℝ / μ)
  have hgrad : ∀ {μ : ℝ}, 0 < μ → ∀ z : E,
      HasGradientAt (φμ μ) (Real.cos (⟪v₀, z⟫_ℝ / μ) • v₀) z := fun {μ} hμ z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have h1 : HasFDerivAt (fun w : E ↦ ⟪v₀, w⟫_ℝ / μ) (((1 / μ) : ℝ) • innerSL ℝ v₀) z := by
      simpa [div_eq_inv_mul] using ((innerSL ℝ v₀).hasFDerivAt (x := z)).const_mul μ⁻¹
    refine (((Real.hasDerivAt_sin (⟪v₀, z⟫_ℝ / μ)).comp_hasFDerivAt z h1).const_mul
      μ).congr_fderiv ?_
    ext w; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    field_simp [hμ.ne']
  have hsm : IsSmoothApproxFamilyOn Set.univ (0 : E → ℝ) φμ := by
    refine ⟨fun μ hμ ↦ (contDiffOn_one_of_hasGradientAt isOpen_univ (fun z _ ↦ hgrad hμ z) ?_).1,
      fun z₀ _ ↦ ?_⟩
    · exact (Real.continuous_cos.comp
        (((innerSL ℝ v₀).continuous).div_const μ)).continuousOn.smul continuousOn_const
    · have habs : Tendsto (fun p : E × ℝ ↦ |p.2|) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
        have h := (continuous_abs.tendsto (0 : ℝ)).comp
          ((tendsto_snd (f := 𝓝 z₀) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds)
        rwa [abs_zero] at h
      refine squeeze_zero_norm (fun p ↦ ?_) habs
      simp only [φμ, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  refine ⟨0, φμ, 0, hsm, fun hgc ↦ hv₀ ?_⟩
  have hmem : v₀ ∈ gradOuterLimit φμ 0 := by
    refine ⟨fun _ ↦ 0, fun k : ℕ ↦ 1 / ((k : ℝ) + 1), tendsto_const_nhds,
      fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    have heq : (fun k : ℕ ↦ gradient (φμ (1 / ((k : ℝ) + 1))) 0) = fun _ ↦ v₀ := funext fun k ↦ by
      rw [(hgrad (by positivity : 0 < 1 / ((k : ℝ) + 1)) 0).gradient]; simp
    rw [heq]; exact tendsto_const_nhds
  simpa [VariationalAnalysis.clarkeGradSubdiff_zero] using hgc.2 hmem

/-- Negative witness for `IsGradientConsistentOn` among valid `IsSmoothApproxFamilyOn` families. -/
theorem exists_nontrivial_not_isGradientConsistentOn [Nontrivial E] :
    ∃ (φ : E → ℝ) (φμ : ℝ → E → ℝ),
      IsSmoothApproxFamilyOn Set.univ φ φμ ∧ ¬ IsGradientConsistentOn Set.univ φ φμ :=
  let ⟨φ, φμ, z₀, hsm, hnot⟩ := exists_nontrivial_not_isGradientConsistentAt (E := E)
  ⟨φ, φμ, hsm, fun hgc ↦ hnot (hgc.2.2.2 z₀ (mem_univ z₀))⟩
end GradientConsistency

/-! ### 4. Automatic Local Gradient Boundedness -/

section LocalGradientBoundedness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma hasGradientAt_mul_norm_sub_sq (c : ℝ) (z₀ w : E) :
    HasGradientAt (fun u : E ↦ c * ‖u - z₀‖ ^ 2) ((2 * c) • (w - z₀)) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun u : E ↦ u - z₀) (ContinuousLinearMap.id ℝ E) w :=
    (hasFDerivAt_id w).sub_const z₀
  refine (((hasStrictFDerivAt_norm_sq (w - z₀)).hasFDerivAt.comp w h1).const_mul c).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

/-- **Automatic local gradient boundedness**: if `φμ` is a gradient-consistent smooth approximation
family for `φ` on `O` and `φ` is locally Lipschitz at `z₀ ∈ O`, then `‖gradient (φμ μ) z‖` is
uniformly bounded for `(z, μ)` near `(z₀, 0⁺)`. -/
theorem exists_norm_gradient_le_of_isGradientConsistentOn {O : Set E} {φ : E → ℝ}
    {φμ : ℝ → E → ℝ} (hgc : IsGradientConsistentOn O φ φμ) {z₀ : E} (hz₀ : z₀ ∈ O)
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt φ z₀) :
    ∃ δ > 0, ∃ M ≥ 0, ball z₀ δ ⊆ O ∧
      ∀ z ∈ ball z₀ δ, ∀ μ ∈ Ioo 0 δ, ‖gradient (φμ μ) z‖ ≤ M := by
  obtain ⟨hO, hφ_cont, hsm, hcons⟩ := hgc
  obtain ⟨L, hL_at⟩ := hlip
  have ⟨hL_nn, U, hU, hL_lip⟩ := hL_at
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (hO.mem_nhds hz₀) hU)
  set K : Set E := closedBall z₀ (R / 2)
  have hKO : K ⊆ O := fun x hx ↦
    (hR_sub (closedBall_subset_closedBall (half_le_self hR_pos.le) hx)).1
  have hKU : K ⊆ U := fun x hx ↦
    (hR_sub (closedBall_subset_closedBall (half_le_self hR_pos.le) hx)).2
  set M₀ : ℝ := 2 * (L + 2) + 1
  have hM₀_nn : 0 ≤ M₀ := by positivity
  by_contra! hcontra
  let rk : ℕ → ℝ := fun k ↦ R / (2 * ((k : ℝ) + 1))
  have hrk_pos : ∀ k, 0 < rk k := fun k ↦ div_pos hR_pos (by positivity)
  have hrk_le : ∀ k, rk k ≤ R / 2 := fun k ↦
    div_le_div_of_nonneg_left hR_pos.le (by positivity) (by linarith [k.cast_nonneg (α := ℝ)])
  choose δu hδu_pos hδu_err using fun k : ℕ ↦
    hsm.tendstoUniformlyOn_of_isCompact hO hφ_cont hKO (isCompact_closedBall _ _)
      (rk k / 2) (half_pos (hrk_pos k))
  let δk : ℕ → ℝ := fun k ↦ min (rk k / 2) (min (δu k) (1 / ((k : ℝ) + 1)))
  have hδk_pos : ∀ k, 0 < δk k := fun k ↦
    lt_min (half_pos (hrk_pos k)) (lt_min (hδu_pos k) (by positivity))
  have hδk_ball_O : ∀ k, ball z₀ (δk k) ⊆ O := fun k x hx ↦
    hKO (ball_subset_closedBall (ball_subset_ball
      ((min_le_left _ _).trans ((half_le_self (hrk_pos k).le).trans (hrk_le k))) hx))
  choose zk hzk_mem μk hμk_mem hzk_gt using fun k : ℕ ↦
    hcontra (δk k) (hδk_pos k) M₀ hM₀_nn (hδk_ball_O k)
  have hμk_pos : ∀ k, 0 < μk k := fun k ↦ (hμk_mem k).1
  have hμk_lim : Tendsto μk atTop (𝓝 0) := squeeze_zero (fun k ↦ (hμk_pos k).le)
    (fun k ↦ (hμk_mem k).2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep : ∀ k : ℕ, ∃ uk ∈ ball z₀ (rk k), ‖gradient (φμ (μk k)) uk‖ = M₀ := fun k ↦ by
    set ψ : E → ℝ := fun w ↦ φμ (μk k) w + ((L + 2) / rk k) * ‖w - z₀‖ ^ 2
    have hcb_K : closedBall z₀ (rk k) ⊆ K := closedBall_subset_closedBall (hrk_le k)
    have hcb_O : closedBall z₀ (rk k) ⊆ O := hcb_K.trans hKO
    obtain ⟨wk, hwk_cb, hwk_min⟩ := (isCompact_closedBall z₀ (rk k)).exists_isMinOn
      ⟨z₀, mem_closedBall_self (hrk_pos k).le⟩ <|
      ((hsm.contDiffOn (hμk_pos k)).continuousOn.mono hcb_O).add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
    have hμk_u : μk k ∈ Ioo 0 (δu k) :=
      ⟨hμk_pos k, (hμk_mem k).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hwk_ball : wk ∈ ball z₀ (rk k) := by
      rw [mem_ball, dist_eq_norm]
      refine lt_of_le_of_ne (by simpa [dist_eq_norm] using mem_closedBall.1 hwk_cb) fun hEq ↦ ?_
      have herr_w := (abs_lt.1 (hδu_err k (μk k) hμk_u wk (hcb_K hwk_cb))).1
      have herr_z := (abs_lt.1 (hδu_err k (μk k) hμk_u z₀
        (mem_closedBall_self (half_pos hR_pos).le))).2
      have hlip_wz : -L * rk k ≤ φ wk - φ z₀ := by
        have hb := hL_lip wk (hKU (hcb_K hwk_cb)) z₀
          (hKU (mem_closedBall_self (half_pos hR_pos).le))
        rw [hEq] at hb; linarith [(abs_le.1 hb).1]
      have hmin_le : ψ wk ≤ ψ z₀ := hwk_min (mem_closedBall_self (hrk_pos k).le)
      have hpen : ((L + 2) / rk k) * ‖wk - z₀‖ ^ 2 = (L + 2) * rk k := by
        rw [hEq]; field_simp [(hrk_pos k).ne']
      have hψ_wk : ψ wk = φμ (μk k) wk + (L + 2) * rk k := by simp only [ψ, hpen]
      have hψ_z₀ : ψ z₀ = φμ (μk k) z₀ := by simp [ψ]
      rw [hψ_wk, hψ_z₀] at hmin_le; linarith [hrk_pos k]
    have hloc_min : IsLocalMin ψ wk := hwk_min.isLocalMin
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hwk_ball) ball_subset_closedBall)
    have hgrad_ψ : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E
        (gradient (φμ (μk k)) wk + (2 * ((L + 2) / rk k)) • (wk - z₀))) wk := by
      rw [map_add]
      exact (hasGradientAt_gradient_of_contDiffOn hO (hsm.contDiffOn (hμk_pos k))
        (hcb_O hwk_cb)).hasFDerivAt.add
          (hasGradientAt_mul_norm_sub_sq ((L + 2) / rk k) z₀ wk).hasFDerivAt
    have hzero : gradient (φμ (μk k)) wk + (2 * ((L + 2) / rk k)) • (wk - z₀) = 0 :=
      (InnerProductSpace.toDual ℝ E).injective <| by
        rw [map_zero, ← hgrad_ψ.fderiv, hloc_min.fderiv_eq_zero]
    have hwk_norm_le : ‖gradient (φμ (μk k)) wk‖ ≤ M₀ := by
      have hw_lt : ‖wk - z₀‖ < rk k := by simpa [dist_eq_norm] using mem_ball.1 hwk_ball
      have hpos_c : 0 ≤ 2 * ((L + 2) / rk k) := by have := hrk_pos k; positivity
      rw [eq_neg_of_add_eq_zero_left hzero, norm_neg, norm_smul, Real.norm_of_nonneg hpos_c]
      have hmul : 2 * ((L + 2) / rk k) * ‖wk - z₀‖ ≤ 2 * (L + 2) :=
        (mul_le_mul_of_nonneg_left hw_lt.le hpos_c).trans_eq (by field_simp [(hrk_pos k).ne'])
      linarith
    have hzk_ball : zk k ∈ ball z₀ (rk k) :=
      ball_subset_ball ((min_le_left _ _).trans (half_le_self (hrk_pos k).le)) (hzk_mem k)
    let γ : ℝ → E := fun t ↦ (1 - t) • wk + t • zk k
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ (rk k) := fun t ht ↦
      (convex_ball z₀ (rk k)) hwk_ball hzk_ball (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have hγ_cont : ContinuousOn (fun t ↦ ‖gradient (φμ (μk k)) (γ t)‖) (Icc (0 : ℝ) 1) :=
      continuous_norm.comp_continuousOn <|
        (continuousOn_gradient_of_contDiffOn hO (hsm.contDiffOn (hμk_pos k))).comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousOn
          fun t ht ↦ hcb_O (ball_subset_closedBall (hγ_ball t ht))
    obtain ⟨tk, htk, hutk⟩ := intermediate_value_Icc zero_le_one hγ_cont <| by
      simp only [γ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
      exact ⟨hwk_norm_le, (hzk_gt k).le⟩
    exact ⟨γ tk, hγ_ball tk htk, hutk⟩
  choose uk huk_ball huk_norm using hstep
  have huk_lim : Tendsto uk atTop (𝓝 z₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (mem_ball.1 (huk_ball k)).le) ?_
    have hrk_eq : rk = fun k : ℕ ↦ (R / 2) * (1 / ((k : ℝ) + 1)) := by
      ext k; simp only [rk]; field_simp
    rw [hrk_eq]
    simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨ξ, hξ_sph, ns, hns_mono, hξ_lim⟩ := (isCompact_sphere (0 : E) M₀).tendsto_subseq
    fun k ↦ (mem_sphere_zero_iff_norm.2 (huk_norm k))
  have hξ_outer : ξ ∈ gradOuterLimit φμ z₀ :=
    ⟨uk ∘ ns, μk ∘ ns, huk_lim.comp hns_mono.tendsto_atTop, fun j ↦ hμk_pos (ns j),
      hμk_lim.comp hns_mono.tendsto_atTop, hξ_lim⟩
  linarith [hL_at.norm_le_of_mem_clarkeGradSubdiff ((hcons z₀ hz₀).2 hξ_outer),
    mem_sphere_zero_iff_norm.1 hξ_sph]

/-- Sequential corollary of `exists_norm_gradient_le_of_isGradientConsistentOn`: along `z k → z₀`
and `0 < μ k → 0` at a locally Lipschitz point `z₀ ∈ O`, the gradient sequence is bounded and all
its cluster points belong to `VariationalAnalysis.clarkeGradSubdiff φ z₀`. -/
theorem isBounded_and_clusterPt_mem_clarkeGradSubdiff_of_isGradientConsistentOn
    {O : Set E} {φ : E → ℝ} {φμ : ℝ → E → ℝ} (hgc : IsGradientConsistentOn O φ φμ)
    {z₀ : E} (hz₀ : z₀ ∈ O) (hlip : VariationalAnalysis.IsLocallyLipschitzAt φ z₀)
    {z : ℕ → E} {μ : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 z₀)) (hμ_pos : ∀ k, 0 < μ k)
    (hμ : Tendsto μ atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range fun k ↦ gradient (φμ (μ k)) (z k)) ∧
      ∀ ξ, MapClusterPt ξ atTop (fun k ↦ gradient (φμ (μ k)) (z k)) →
        ξ ∈ VariationalAnalysis.clarkeGradSubdiff φ z₀ := by
  refine ⟨?_, fun ξ hξ ↦
    clusterPt_mem_clarkeGradSubdiff_of_isGradientConsistentAt (hgc.2.2.2 z₀ hz₀) hz hμ_pos hμ hξ⟩
  obtain ⟨δ, hδ_pos, M, _, _, hbd⟩ := exists_norm_gradient_le_of_isGradientConsistentOn hgc hz₀ hlip
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (hz.eventually (ball_mem_nhds z₀ hδ_pos)).and (hμ.eventually (Iio_mem_nhds hδ_pos)) |>.mono
      fun k ⟨hzk, hμk⟩ ↦ hbd (z k) hzk (μ k) ⟨hμ_pos k, hμk⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max M (∑ j ∈ Finset.range N, ‖gradient (φμ (μ j)) (z j)‖), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : N ≤ k
  · exact (hN k hk).trans (le_max_left _ _)
  · exact (Finset.single_le_sum (f := fun j ↦ ‖gradient (φμ (μ j)) (z j)‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_range.2 (not_le.1 hk))).trans (le_max_right _ _)
end LocalGradientBoundedness

end Papers.arxiv_2401_17852
