module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.LazyAlgorithm
public import Papers.arxiv_2411_00979.RandomizedSubsetCore
public import Papers.arxiv_2411_00979.StepSizeSchedules

import Papers.arxiv_2411_00979.UniformSubsetConvergence

/-!
# Randomized Subset Averaging Output and Lazy Bridge (`arXiv:2411.00979`)

Establishes the end-to-end bridge from `lazyRemSubsetAvg` (`LazyAlgorithm.lean`, `Algorithm 2`
lines 3 and 19–21 at `main.tex:949, 965–967`) to the Case 2 `unifSubsetMeasure K r` convergence
bounds (`sSup_integral_gmviGap_lazyRemSubset_unif_le`,
`integral_sup_integral_gmviGap_lazyRemSubset_unif_le`).

## Main declarations

- `lazyRemSubsetAvg_eq_remSubsetAvg_remX`, `sSup_integral_gmviGap_lazyRemSubset_unif_le`,
  `integral_sup_integral_gmviGap_lazyRemSubset_unif_le`: exact pathwise bridge and end-to-end
  outer-`sup` and `S_K`-marginalized inner-`sup` convergence for `lazyRemSubsetAvg`.

## Source correspondence (`arXiv:2411.00979v1`)

Read against `main.tex` (lines 558–566, 949, 965–967,
`arXiv:2411.00979v1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section LazySubsetBridge

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Exact bridge between the lazy Algorithm 2 output `lazyRemSubsetAvg` (`LazyAlgorithm.lean`) and
`remSubsetAvg` of the iterates `remXDet` when `S_K ⊆ Finset.Icc 1 K`. -/
theorem lazyRemSubsetAvg_eq_remSubsetAvg_remX {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {dep : Fin m → Finset (Fin m)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdep : ∀ j, DependsOnBlocks blocks (fun x ↦ blockProj blocks j (F x)) (dep j))
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom : ∀ u, u ∈ domG ↔ ∀ j, blockProj blocks j u ∈ domBlock j)
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {pNorm qNorm g ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ domG) (hclosed : IsClosed domG)
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (hψ_cont : ContinuousOn ψ domG)
    (hψ_diff : DifferentiableAt ℝ ψ x₀)
    (hg_conv : ConvexOn ℝ domG g) (hg_lsc : LowerSemicontinuousOn g domG)
    (hg_sep : IsBlockSeparable blocks g gBlock)
    (hD_sep : ∀ u, bregmanDivergence ψ u x₀ = ∑ j : Fin m, dBlock j (blockProj blocks j u))
    (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (jSeq j'Seq : ℕ → Fin m) {S_K : Finset ℕ} {K : ℕ} (hsub : S_K ⊆ Finset.Icc 1 K) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq S_K K =
      remSubsetAvg (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq) S_K K := by
  intro Fcomp
  rw [lazyRemSubsetAvg_eq_sum_remXDet hb hdep hdom hdom_proj hx₀ hclosed hd hψ_sc hψ_cont
      hψ_diff hg_conv hg_lsc hg_sep hD_sep p ha_nn jSeq j'Seq S_K K,
    remSubsetAvg_eq_of_subset _ hsub]
  have hf : (Finset.Icc 1 K).filter (· ∈ S_K) = S_K := by
    ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  rw [hf]

private lemma lazyRemSubsetAvg_unif_image_eq {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {dep : Fin m → Finset (Fin m)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdep : ∀ j, DependsOnBlocks blocks (fun x ↦ blockProj blocks j (F x)) (dep j))
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom : ∀ u, u ∈ domG ↔ ∀ j, blockProj blocks j u ∈ domBlock j)
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {pNorm qNorm g ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ domG) (hclosed : IsClosed domG)
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (hψ_cont : ContinuousOn ψ domG)
    (hψ_diff : DifferentiableAt ℝ ψ x₀)
    (hg_conv : ConvexOn ℝ domG g) (hg_lsc : LowerSemicontinuousOn g domG)
    (hg_sep : IsBlockSeparable blocks g gBlock)
    (hD_sep : ∀ u, bregmanDivergence ψ u x₀ = ∑ j : Fin m, dBlock j (blockProj blocks j u))
    (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) {μ : Measure Ω}
    (J J' : ℕ → Ω → Fin m) {K r : ℕ} (hrK : r ≤ K) :
    let μP := μ.prod (unifSubsetMeasure K r)
    ((fun x ↦ ∫ ωs : Ω × Finset ℕ, gmviGap F g (lazyRemSubsetAvg blocks dep domBlock F
        gBlock dBlock x₀ p a (fun t ↦ J t ωs.1) (fun t ↦ J' t ωs.1) ωs.2 K) x ∂μP) '' domG) =
      ((fun x ↦ ∫ ωs : Ω × Finset ℕ, gmviGap F g (remSubsetAvg (fun i ↦ remX domG (fun j x ↦
        blockProj blocks j (F x)) g ψ x₀ p a J J' i ωs.1) ωs.2 K) x ∂μP) '' domG) := by
  intro μP
  have := isProbabilityMeasure_unifSubsetMeasure hrK
  have hae : ∀ x : EuclideanSpace ℝ (Fin d),
      (fun ωs : Ω × Finset ℕ ↦ gmviGap F g (lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock
        x₀ p a (fun t ↦ J t ωs.1) (fun t ↦ J' t ωs.1) ωs.2 K) x) =ᵐ[μP]
      (fun ωs : Ω × Finset ℕ ↦ gmviGap F g (remSubsetAvg (fun i ↦ remX domG (fun j x ↦
        blockProj blocks j (F x)) g ψ x₀ p a J J' i ωs.1) ωs.2 K) x) := fun x ↦ by
    filter_upwards [ae_prod_snd_unifSubset (μ := μ) hrK] with ωs hs'
    have hsub := (Finset.mem_powersetCard.mp hs').1
    rw [lazyRemSubsetAvg_eq_remSubsetAvg_remX hb hdep hdom hdom_proj hx₀ hclosed hd hψ_sc
      hψ_cont hψ_diff hg_conv hg_lsc hg_sep hD_sep p ha_nn _ _ hsub]
    simp only [remX_apply]
  ext z; simp only [Set.mem_image]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [integral_congr_ae (hae x)]

/-- **End-to-end Case 2 outer-`sup` convergence of `Algorithm 2` (`lazyRemSubsetAvg`)** on
`μ.prod (unifSubsetMeasure K r)` under `remConstStep` for any `IsDualNormPair pNorm qNorm`
(`main.tex:949, 965–967`). -/
theorem sSup_integral_gmviGap_lazyRemSubset_unif_le {d m : ℕ} [NeZero m]
    {blocks : Fin m → Finset (Fin d)} (hb : IsBlockPartition blocks) {dep : Fin m → Finset (Fin m)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdep : ∀ j, DependsOnBlocks blocks (fun x ↦ blockProj blocks j (F x)) (dep j))
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom : ∀ u, u ∈ domG ↔ ∀ j, blockProj blocks j u ∈ domBlock j)
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {pNorm qNorm g ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {Lval : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) (hcomp : IsCompact domG)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ domG) (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (hψ_cont : ContinuousOn ψ domG)
    (hψ_diff : DifferentiableAt ℝ ψ x₀)
    (hg_conv : ConvexOn ℝ domG g) (hg_lsc : LowerSemicontinuousOn g domG)
    (hg_sep : IsBlockSeparable blocks g gBlock)
    (hD_sep : ∀ u, bregmanDivergence ψ u x₀ = ∑ j : Fin m, dBlock j (blockProj blocks j u))
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm (fun j x ↦ blockProj blocks j (F x)) p q Lval)
    (hL : 0 < Lval) {K : ℕ} (hK : 1 ≤ K) :
    let a := remConstStep Lval
    let r := min K (Nat.ceil ((K : ℝ) / m))
    let μP := μ.prod (unifSubsetMeasure K r)
    sSup ((fun x ↦ ∫ ωs : Ω × Finset ℕ, gmviGap F g (lazyRemSubsetAvg blocks dep domBlock F
        gBlock dBlock x₀ p a (fun t ↦ J t ωs.1) (fun t ↦ J' t ωs.1) ωs.2 K) x ∂μP) '' domG) ≤
      sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) / remA a K := by
  intro a r μP
  rw [lazyRemSubsetAvg_unif_image_eq hb hdep hdom hdom_proj hx₀ hcomp.isClosed hd hψ_sc hψ_cont
    hψ_diff hg_conv hg_lsc hg_sep hD_sep p (remConstStep_nonneg hL) J J' (min_le_left _ _)]
  exact sSup_integral_gmviGap_unifSubset_le hs (isFiniteSumDecomp_blockProj hb domG F)
    hmono hd hcomp hg_conv hg_lsc hψ_sc hψ_cont hx₀ hψ_diff hp_pos hq_pos hlpq hL hK

/-- **End-to-end Case 2 `S_K`-marginalized inner-`sup` convergence of `Algorithm 2`
(`lazyRemSubsetAvg`)** on `unifSubsetMeasure K r` under `remConstStep` for any
`IsDualNormPair pNorm qNorm` (`main.tex:949, 965–967`). -/
theorem integral_sup_integral_gmviGap_lazyRemSubset_unif_le {d m : ℕ} [NeZero m]
    {blocks : Fin m → Finset (Fin d)} (hb : IsBlockPartition blocks) {dep : Fin m → Finset (Fin m)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdep : ∀ j, DependsOnBlocks blocks (fun x ↦ blockProj blocks j (F x)) (dep j))
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom : ∀ u, u ∈ domG ↔ ∀ j, blockProj blocks j u ∈ domBlock j)
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {pNorm qNorm g ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {Lval : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) (hcomp : IsCompact domG)
    (hF_cont : ContinuousOn F domG) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ domG)
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (hψ_cont : ContinuousOn ψ domG)
    (hψ_diff : DifferentiableAt ℝ ψ x₀)
    (hdiff_prox : ∀ y ∈ domG, DifferentiableAt ℝ ψ y →
      ∀ v : EuclideanSpace ℝ (Fin d), ∀ w ∈ domG,
        IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG w →
          DifferentiableAt ℝ ψ w)
    (hg_conv : ConvexOn ℝ domG g) (hg_lsc : LowerSemicontinuousOn g domG)
    (hg_sep : IsBlockSeparable blocks g gBlock)
    (hD_sep : ∀ u, bregmanDivergence ψ u x₀ = ∑ j : Fin m, dBlock j (blockProj blocks j u))
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm (fun j x ↦ blockProj blocks j (F x)) p q Lval)
    (hL : 0 < Lval) {K : ℕ} (hK : 1 ≤ K) :
    let a := remConstStep Lval
    let r := min K (Nat.ceil ((K : ℝ) / m))
    ∫ ω, sSup ((fun x ↦ ∫ s, gmviGap F g (lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock
        x₀ p a (fun t ↦ J t ω) (fun t ↦ J' t ω) s K) x ∂(unifSubsetMeasure K r)) '' domG)
        ∂μ ≤
      2 * sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) / remA a K := by
  intro a r
  have hae (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      (fun s : Finset ℕ ↦ gmviGap F g (lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock
        x₀ p a (fun t ↦ J t ω) (fun t ↦ J' t ω) s K) x) =ᵐ[unifSubsetMeasure K r]
      (fun s : Finset ℕ ↦ gmviGap F g (remSubsetAvg (fun i ↦ remX domG (fun j y ↦
        blockProj blocks j (F y)) g ψ x₀ p a J J' i ω) s K) x) := by
    filter_upwards [ae_mem_powersetCard_unifSubset] with s hs'
    have hsub := (Finset.mem_powersetCard.mp hs').1
    rw [lazyRemSubsetAvg_eq_remSubsetAvg_remX hb hdep hdom hdom_proj hx₀ hcomp.isClosed hd hψ_sc
      hψ_cont hψ_diff hg_conv hg_lsc hg_sep hD_sep p (remConstStep_nonneg hL) _ _ hsub]
    simp only [remX_apply]
    rfl
  have heq :
      (fun ω ↦ sSup ((fun x ↦ ∫ s, gmviGap F g (lazyRemSubsetAvg blocks dep domBlock F gBlock
        dBlock x₀ p a (fun t ↦ J t ω) (fun t ↦ J' t ω) s K) x ∂(unifSubsetMeasure K r)) ''
        domG)) =
      (fun ω ↦ sSup ((fun x ↦ ∫ s, gmviGap F g (remSubsetAvg (fun i ↦ remX domG (fun j y ↦
        blockProj blocks j (F y)) g ψ x₀ p a J J' i ω) s K) x ∂(unifSubsetMeasure K r)) ''
        domG)) :=
    funext fun ω ↦ congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦ sSup (f '' domG))
      (funext fun x ↦ integral_congr_ae (hae ω x))
  rw [heq]
  exact integral_sup_integral_gmviGap_unifSubset_le hs (isFiniteSumDecomp_blockProj hb domG F)
    hmono hd hcomp hF_cont hg_conv hg_lsc hψ_sc hψ_cont hx₀ hψ_diff hdiff_prox hp_pos hq_pos
    hlpq hL hK

end LazySubsetBridge

end Papers.arxiv_2411_00979
