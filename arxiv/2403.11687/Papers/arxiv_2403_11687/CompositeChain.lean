module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Papers.arxiv_2403_11687.ParametricFixedPoint

/-!
# Composite Nonsmooth Contractions and Chain Rule

Formalizes the composite conservative derivative chain rule \eqref{eq:dphi}, Assumption
`ass:contlip`, the adjoint identity \eqref{eq:20240202a}--\eqref{eq:20240202b}, and the piecewise
Lipschitz excess bounds (`lm:lipgt`) for `arXiv:2403.11687v1` (Section 5 and Appendix D).

## Main declarations

- `Papers.arxiv_2403_11687.compChainLiftSet`,
  `Papers.arxiv_2403_11687.locallyBoundedOn_compChainLiftSet`,
  `Papers.arxiv_2403_11687.isConservativeDeriv_compChainLift`: conservative derivative chain rule
  \eqref{eq:dphi} for composite maps $(u, \lambda) \mapsto G(T(u, \lambda), \lambda)$.
- `Papers.arxiv_2403_11687.AssContlip`, `Papers.arxiv_2403_11687.AssContlip.fixedPointSol`,
  `Papers.arxiv_2403_11687.AssContlip.impConservativeDeriv`,
  `Papers.arxiv_2403_11687.AssContlip.fixConservativeDeriv`,
  `Papers.arxiv_2403_11687.AssContlip.dPhi₂Sel`,
  `Papers.arxiv_2403_11687.AssContlip.dPhi₂Sel_adjoint_apply_mem_impConservativeDeriv_adjoint`,
  `Papers.arxiv_2403_11687.AssContlip.lipgt_bound`: composite contraction assumptions,
  fixed-point conservative derivatives, adjoint system identity, and Lemma `lm:lipgt`.

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Assumption `ass:contlip` (lines 486–495): `Papers.arxiv_2403_11687.AssContlip`.
  - Equations \eqref{eq:20240202a}--\eqref{eq:20240202b} (lines 522–531):
    `Papers.arxiv_2403_11687.AssContlip.dPhi₂Sel_adjoint_apply_mem_impConservativeDeriv_adjoint`.
  - Equation \eqref{eq:dphi} (lines 1171–1186):
    `Papers.arxiv_2403_11687.compChainLiftSet` and
    `Papers.arxiv_2403_11687.isConservativeDeriv_compChainLift`.
  - Lemma `lm:lipgt` (lines 1201–1213): `Papers.arxiv_2403_11687.AssContlip.lipgt_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory TopologicalSpace Topology
open scoped RealInnerProductSpace

/-! ### Composite Conservative Derivative Chain Rule (`eq:dphi`) -/

/-- Set-valued composite chain-rule operator set \eqref{eq:dphi}:
$\D{G}(T(u, \lambda), \lambda) \begin{bmatrix} \D{T}(u, \lambda) \\ 0 \;\; I_m \end{bmatrix}$. -/
def compChainLiftSet {d m p : ℕ}
    (DG : EucSum d m → Set (EucSum d m →L[ℝ] Euc p))
    (T : EucSum d m → Euc d)
    (DT : EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (z : EucSum d m) : Set (EucSum d m →L[ℝ] Euc p) :=
  {M | ∃ B ∈ DG (pair2 (T z) (snd2 d m z)), ∃ C ∈ DT z, M = B.comp (blockLift C)}

lemma mem_compChainLiftSet_iff {d m p : ℕ}
    {DG : EucSum d m → Set (EucSum d m →L[ℝ] Euc p)}
    {T : EucSum d m → Euc d}
    {DT : EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    {z : EucSum d m} {M : EucSum d m →L[ℝ] Euc p} :
    M ∈ compChainLiftSet DG T DT z ↔
      ∃ B ∈ DG (pair2 (T z) (snd2 d m z)), ∃ C ∈ DT z, M = B.comp (blockLift C) :=
  Iff.rfl

private lemma continuous_comp_blockLift {d m p : ℕ} :
    Continuous (fun q : (EucSum d m →L[ℝ] Euc p) × (EucSum d m →L[ℝ] Euc d) ↦
      q.1.comp (blockLift q.2)) := by
  have hlift : Continuous (blockLift (d := d) (m := m)) := by
    refine Continuous.add ?_ continuous_const
    exact (ContinuousLinearMap.compL ℝ (EucSum d m) (Euc d) (EucSum d m)).continuous₂.comp
      (continuous_const.prodMk continuous_id)
  exact (ContinuousLinearMap.compL ℝ (EucSum d m) (EucSum d m) (Euc p)).continuous₂.comp
    (continuous_fst.prodMk (hlift.comp continuous_snd))

lemma nonempty_compChainLiftSet {d m p : ℕ}
    {DG : EucSum d m → Set (EucSum d m →L[ℝ] Euc p)}
    {T : EucSum d m → Euc d}
    {DT : EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    {z : EucSum d m}
    (hG : (DG (pair2 (T z) (snd2 d m z))).Nonempty) (hT : (DT z).Nonempty) :
    (compChainLiftSet DG T DT z).Nonempty := by
  obtain ⟨B, hB⟩ := hG
  obtain ⟨C, hC⟩ := hT
  exact ⟨B.comp (blockLift C), B, hB, C, hC, rfl⟩

lemma isCompact_compChainLiftSet {d m p : ℕ}
    {DG : EucSum d m → Set (EucSum d m →L[ℝ] Euc p)}
    {T : EucSum d m → Euc d}
    {DT : EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    {z : EucSum d m}
    (hG : IsCompact (DG (pair2 (T z) (snd2 d m z)))) (hT : IsCompact (DT z)) :
    IsCompact (compChainLiftSet DG T DT z) := by
  have himg : compChainLiftSet DG T DT z =
      (fun q : (EucSum d m →L[ℝ] Euc p) × (EucSum d m →L[ℝ] Euc d) ↦
        q.1.comp (blockLift q.2)) '' (DG (pair2 (T z) (snd2 d m z)) ×ˢ DT z) := by
    ext M
    simp only [compChainLiftSet, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨B, hB, C, hC, hEq⟩ ↦ ⟨B, C, ⟨hB, hC⟩, hEq.symm⟩,
      fun ⟨B, C, ⟨hB, hC⟩, hEq⟩ ↦ ⟨B, hB, C, hC, hEq.symm⟩⟩
  rw [himg]
  exact (hG.prod hT).image continuous_comp_blockLift

lemma isBounded_compChainLiftSet {d m p : ℕ}
    {DG : EucSum d m → Set (EucSum d m →L[ℝ] Euc p)}
    {T : EucSum d m → Euc d}
    {DT : EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    {z : EucSum d m}
    (hG : IsCompact (DG (pair2 (T z) (snd2 d m z)))) (hT : IsCompact (DT z)) :
    Bornology.IsBounded (compChainLiftSet DG T DT z) :=
  (isCompact_compChainLiftSet hG hT).isBounded

private lemma norm_blockLift_le {d m : ℕ} (C : EucSum d m →L[ℝ] Euc d) :
    ‖blockLift C‖ ≤ ‖C‖ + 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
    have happ : blockLift C z = inl2 d m (C z) + inr2 d m (snd2 d m z) := rfl
    rw [happ]
    calc ‖inl2 d m (C z) + inr2 d m (snd2 d m z)‖
        ≤ ‖inl2 d m (C z)‖ + ‖inr2 d m (snd2 d m z)‖ := norm_add_le _ _
      _ = ‖C z‖ + ‖snd2 d m z‖ := by rw [norm_inl2_eq, norm_inr2_eq]
      _ ≤ ‖C‖ * ‖z‖ + ‖z‖ := add_le_add (C.le_opNorm z) (norm_snd2_le d m z)
      _ = (‖C‖ + 1) * ‖z‖ := by ring

/-- Local boundedness of `compChainLiftSet DG T DT` on `snd2 d m ⁻¹' O`. -/
theorem locallyBoundedOn_compChainLiftSet {d m p : ℕ} {O : Set (Euc m)}
    {DG : EucSum d m → Set (EucSum d m →L[ℝ] Euc p)}
    {T : EucSum d m → Euc d}
    {DT : EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    (hT_cont : ContinuousOn T (snd2 d m ⁻¹' O))
    (hLB_G : LocallyBoundedOn (snd2 d m ⁻¹' O) DG)
    (hLB_T : LocallyBoundedOn (snd2 d m ⁻¹' O) DT) :
    LocallyBoundedOn (snd2 d m ⁻¹' O) (compChainLiftSet DG T DT) := by
  intro z₀ hz₀
  set U : Set (EucSum d m) := snd2 d m ⁻¹' O
  let ψ : EucSum d m → EucSum d m := fun z ↦ pair2 (T z) (snd2 d m z)
  have hψ_mem : ∀ z ∈ U, ψ z ∈ U := fun z hz ↦ by
    simpa [U, ψ] using hz
  obtain ⟨δG, hδG_pos, CG, hCG⟩ := hLB_G (ψ z₀) (hψ_mem z₀ hz₀)
  obtain ⟨δT, hδT_pos, CT, hCT⟩ := hLB_T z₀ hz₀
  have hψ_cont : ContinuousWithinAt ψ U z₀ :=
    (continuous_pair2.comp_continuousOn
      (hT_cont.prodMk (snd2 d m).continuous.continuousOn)) z₀ hz₀
  obtain ⟨δψ, hδψ_pos, hδψ⟩ := Metric.continuousWithinAt_iff.mp hψ_cont δG hδG_pos
  have hCG_nonneg : 0 ≤ max CG 0 := le_max_right CG 0
  have hCT_nonneg : 0 ≤ max CT 0 := le_max_right CT 0
  refine ⟨min δψ δT, lt_min hδψ_pos hδT_pos, (max CG 0) * (max CT 0 + 1), ?_⟩
  rintro z hz hdist _ ⟨B, hB, C, hC, rfl⟩
  have hB_norm : ‖B‖ ≤ max CG 0 :=
    (hCG (ψ z) (hψ_mem z hz) (hδψ hz (hdist.trans_le (min_le_left _ _))) B hB).trans
      (le_max_left CG 0)
  have hC_norm : ‖C‖ ≤ max CT 0 :=
    (hCT z hz (hdist.trans_le (min_le_right _ _)) C hC).trans (le_max_left CT 0)
  calc ‖B.comp (blockLift C)‖
      ≤ ‖B‖ * ‖blockLift C‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B‖ * (‖C‖ + 1) := mul_le_mul_of_nonneg_left (norm_blockLift_le C) (norm_nonneg B)
    _ ≤ max CG 0 * (max CT 0 + 1) :=
        mul_le_mul hB_norm (add_le_add hC_norm le_rfl) (by positivity) hCG_nonneg

private lemma locallyLipschitzOn_compChain_map {d m : ℕ} (U : Set (EucSum d m))
    {T : EucSum d m → Euc d} (hT : LocallyLipschitzOn U T) :
    LocallyLipschitzOn U (fun z ↦ pair2 (T z) (snd2 d m z)) := by
  intro z₀ hz₀
  obtain ⟨KT, WT, hWT, hLipT⟩ := hT hz₀
  refine ⟨KT + 1, WT, hWT, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : pair2 (T z₁) (snd2 d m z₁) - pair2 (T z₂) (snd2 d m z₂) =
      inl2 d m (T z₁ - T z₂) + inr2 d m (snd2 d m (z₁ - z₂)) := by
    rw [pair2_sub, pair2_eq_inl2_add_inr2, ← map_sub]
  have hT_norm : ‖T z₁ - T z₂‖ ≤ (KT : ℝ) * ‖z₁ - z₂‖ := by
    simpa [dist_eq_norm] using hLipT.dist_le_mul z₁ hz₁ z₂ hz₂
  have hsnd_norm : ‖snd2 d m (z₁ - z₂)‖ ≤ ‖z₁ - z₂‖ := norm_snd2_le d m (z₁ - z₂)
  calc ‖pair2 (T z₁) (snd2 d m z₁) - pair2 (T z₂) (snd2 d m z₂)‖
      ≤ ‖inl2 d m (T z₁ - T z₂)‖ + ‖inr2 d m (snd2 d m (z₁ - z₂))‖ := by
          rw [hsub]; exact norm_add_le _ _
    _ = ‖T z₁ - T z₂‖ + ‖snd2 d m (z₁ - z₂)‖ := by
          rw [norm_inl2_eq, norm_inr2_eq]
    _ ≤ (KT : ℝ) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := add_le_add hT_norm hsnd_norm
    _ = ((KT + 1 : NNReal) : ℝ) * ‖z₁ - z₂‖ := by
          push_cast; ring

private lemma locallyLipschitzOn_comp_self {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {U : Set E} {G : E → F} {ψ : E → E}
    (hG : LocallyLipschitzOn U G) (hψ : LocallyLipschitzOn U ψ)
    (hψ_mem : ∀ z ∈ U, ψ z ∈ U) :
    LocallyLipschitzOn U (G ∘ ψ) := by
  intro z₀ hz₀
  obtain ⟨KG, WG, hWG, hLipG⟩ := hG (hψ_mem z₀ hz₀)
  obtain ⟨Kψ, Wψ, hWψ, hLipψ⟩ := hψ hz₀
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hWG hWψ
  obtain ⟨W₁, hW₁, hW₁U⟩ := hWG
  obtain ⟨W₂, hW₂, hW₂U⟩ := hWψ
  have hpre : ψ ⁻¹' W₁ ∈ 𝓝[U] z₀ :=
    (hψ.continuousOn z₀ hz₀).preimage_mem_nhdsWithin hW₁
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre
  obtain ⟨W₃, hW₃, hW₃U⟩ := hpre
  refine ⟨KG * Kψ, U ∩ (W₂ ∩ W₃), inter_mem_nhdsWithin U (inter_mem hW₂ hW₃),
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have h1 : dist (G (ψ z₁)) (G (ψ z₂)) ≤ (KG : ℝ) * dist (ψ z₁) (ψ z₂) :=
    hLipG.dist_le_mul (ψ z₁) (hW₁U ⟨hW₃U ⟨hz₁.2.2, hz₁.1⟩, hψ_mem z₁ hz₁.1⟩)
      (ψ z₂) (hW₁U ⟨hW₃U ⟨hz₂.2.2, hz₂.1⟩, hψ_mem z₂ hz₂.1⟩)
  have h2 : dist (ψ z₁) (ψ z₂) ≤ (Kψ : ℝ) * dist z₁ z₂ :=
    hLipψ.dist_le_mul z₁ (hW₂U ⟨hz₁.2.1, hz₁.1⟩) z₂ (hW₂U ⟨hz₂.2.1, hz₂.1⟩)
  push_cast
  calc dist (G (ψ z₁)) (G (ψ z₂))
      ≤ (KG : ℝ) * dist (ψ z₁) (ψ z₂) := h1
    _ ≤ (KG : ℝ) * ((Kψ : ℝ) * dist z₁ z₂) := mul_le_mul_of_nonneg_left h2 KG.2
    _ = (KG : ℝ) * (Kψ : ℝ) * dist z₁ z₂ := (mul_assoc _ _ _).symm

private lemma hasClosedGraphOn_compChainLiftSet {d m p : ℕ} {O : Set (Euc m)}
    (DG : EucSum d m → Set (EucSum d m →L[ℝ] Euc p))
    (hDG : HasClosedGraphOn (snd2 d m ⁻¹' O) DG)
    (hLB_G : LocallyBoundedOn (snd2 d m ⁻¹' O) DG)
    (T : EucSum d m → Euc d) (DT : EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (hT_cont : ContinuousOn T (snd2 d m ⁻¹' O))
    (hDT : HasClosedGraphOn (snd2 d m ⁻¹' O) DT)
    (hLB_T : LocallyBoundedOn (snd2 d m ⁻¹' O) DT) :
    HasClosedGraphOn (snd2 d m ⁻¹' O) (compChainLiftSet DG T DT) := by
  set U : Set (EucSum d m) := snd2 d m ⁻¹' O
  let ψ : EucSum d m → EucSum d m := fun z ↦ pair2 (T z) (snd2 d m z)
  have hψ_mem : ∀ z ∈ U, ψ z ∈ U := fun z hz ↦ by simpa [U, ψ] using hz
  have hψ_cont : ContinuousOn ψ U :=
    continuous_pair2.comp_continuousOn (hT_cont.prodMk (snd2 d m).continuous.continuousOn)
  rw [hasClosedGraphOn_iff_seq]
  intro z M z₀ M₀ hzU hz₀U hz hM hMlim
  have hBC_ex : ∀ n, ∃ B ∈ DG (ψ (z n)), ∃ C ∈ DT (z n), M n = B.comp (blockLift C) :=
    fun n ↦ hM n
  choose B hB C hC hMeq using hBC_ex
  obtain ⟨δG, hδG_pos, CG, hCG⟩ := hLB_G (ψ z₀) (hψ_mem z₀ hz₀U)
  obtain ⟨δT, hδT_pos, CT, hCT⟩ := hLB_T z₀ hz₀U
  have hψ_lim : Tendsto (fun n ↦ ψ (z n)) atTop (𝓝 (ψ z₀)) :=
    (hψ_cont z₀ hz₀U).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz, Filter.Eventually.of_forall hzU⟩)
  obtain ⟨NG, hNG⟩ := Metric.tendsto_atTop.mp hψ_lim δG hδG_pos
  obtain ⟨NT, hNT⟩ := Metric.tendsto_atTop.mp hz δT hδT_pos
  set N : ℕ := max NG NT
  have hB_bdd : ∀ k, B (k + N) ∈ Metric.closedBall (0 : EucSum d m →L[ℝ] Euc p) CG :=
    fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hCG (ψ (z (k + N))) (hψ_mem _ (hzU _))
        (hNG _ ((le_max_left NG NT).trans (Nat.le_add_left N k))) _ (hB _)
  obtain ⟨B₀, _, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    (isCompact_closedBall (0 : EucSum d m →L[ℝ] Euc p) CG).tendsto_subseq hB_bdd
  have hC_bdd : ∀ k, C (φ₁ k + N) ∈ Metric.closedBall (0 : EucSum d m →L[ℝ] Euc d) CT :=
    fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hCT (z (φ₁ k + N)) (hzU _)
        (hNT _ ((le_max_right NG NT).trans (Nat.le_add_left N (φ₁ k)))) _ (hC _)
  obtain ⟨C₀, _, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    (isCompact_closedBall (0 : EucSum d m →L[ℝ] Euc d) CT).tendsto_subseq hC_bdd
  set φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hidx : Tendsto (fun k ↦ φ k + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
  have hB_sub : Tendsto (fun k ↦ B (φ k + N)) atTop (𝓝 B₀) :=
    hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hB₀_mem : B₀ ∈ DG (ψ z₀) :=
    (hasClosedGraphOn_iff_seq.mp hDG)
      (fun k ↦ ψ (z (φ k + N))) (fun k ↦ B (φ k + N)) (ψ z₀) B₀
      (fun k ↦ hψ_mem _ (hzU _)) (hψ_mem z₀ hz₀U)
      (hψ_lim.comp hidx) (fun k ↦ hB (φ k + N)) hB_sub
  have hC₀_mem : C₀ ∈ DT z₀ :=
    (hasClosedGraphOn_iff_seq.mp hDT)
      (fun k ↦ z (φ k + N)) (fun k ↦ C (φ k + N)) z₀ C₀
      (fun k ↦ hzU (φ k + N)) hz₀U
      (hz.comp hidx) (fun k ↦ hC (φ k + N)) hφ₂_lim
  have hM₀_eq : M₀ = B₀.comp (blockLift C₀) :=
    tendsto_nhds_unique (hMlim.comp hidx)
      ((continuous_comp_blockLift.continuousAt.tendsto.comp
        (hB_sub.prodMk_nhds hφ₂_lim)).congr fun k ↦ (hMeq (φ k + N)).symm)
  exact ⟨B₀, hB₀_mem, C₀, hC₀_mem, hM₀_eq⟩

/-- **Composite chain rule (`eq:dphi`)**: If `DG` is a locally bounded conservative derivative of
`G` on `snd2 d m ⁻¹' O` and `DT` is a locally bounded conservative derivative of `T` on
`snd2 d m ⁻¹' O`, then `compChainLiftSet DG T DT` is a conservative derivative of
`z ↦ G (pair2 (T z) (snd2 d m z))` on `snd2 d m ⁻¹' O`. -/
theorem isConservativeDeriv_compChainLift {d m p : ℕ} {O : Set (Euc m)} (hO : IsOpen O)
    {G : EucSum d m → Euc p} {DG : EucSum d m → Set (EucSum d m →L[ℝ] Euc p)}
    (hDG : IsConservativeDeriv (snd2 d m ⁻¹' O) G DG)
    (hLB_G : LocallyBoundedOn (snd2 d m ⁻¹' O) DG)
    {T : EucSum d m → Euc d} {DT : EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    (hDT : IsConservativeDeriv (snd2 d m ⁻¹' O) T DT)
    (hLB_T : LocallyBoundedOn (snd2 d m ⁻¹' O) DT) :
    IsConservativeDeriv (snd2 d m ⁻¹' O) (fun z ↦ G (pair2 (T z) (snd2 d m z)))
      (compChainLiftSet DG T DT) := by
  set U : Set (EucSum d m) := snd2 d m ⁻¹' O
  have hUo : IsOpen U := isOpen_snd2_preimage hO
  let ψ : EucSum d m → EucSum d m := fun z ↦ pair2 (T z) (snd2 d m z)
  have hψ_mem : ∀ z ∈ U, ψ z ∈ U := fun z hz ↦ by simpa [U, ψ] using hz
  have hψ_locLip : LocallyLipschitzOn U ψ :=
    locallyLipschitzOn_compChain_map U hDT.locallyLipschitzOn
  have hcomp_locLip : LocallyLipschitzOn U (G ∘ ψ) :=
    locallyLipschitzOn_comp_self hDG.locallyLipschitzOn hψ_locLip hψ_mem
  refine ⟨hUo, hcomp_locLip,
    hasClosedGraphOn_compChainLiftSet DG hDG.closedGraph hLB_G
      T DT hDT.locallyLipschitzOn.continuousOn hDT.closedGraph hLB_T,
    fun z hz ↦ ⟨nonempty_compChainLiftSet (hDG.nonempty (hψ_mem z hz)) (hDT.nonempty hz),
      isCompact_compChainLiftSet (hDG.isCompact (hψ_mem z hz)) (hDT.isCompact hz)⟩, ?_⟩
  intro γ hγ hγU
  let η : ℝ → EucSum d m := ψ ∘ γ
  have hγU' : MapsTo γ (uIcc (0 : ℝ) 1) U := by
    rw [uIcc_of_le zero_le_one]; exact hγU
  have hη : AbsolutelyContinuousOnInterval η 0 1 :=
    hψ_locLip.comp_absolutelyContinuousOnInterval hγU' hγ
  have hηU : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ U := fun t ht ↦ hψ_mem (γ t) (hγU t ht)
  filter_upwards [hDT.pathDeriv γ hγ hγU, hDG.pathDeriv η hη hηU] with t htT htG
  obtain ⟨v, hv, hTderiv⟩ := htT
  obtain ⟨w, hw, hGderiv⟩ := htG
  refine ⟨v, hv, ?_⟩
  rintro _ ⟨B, hB, C, hC, rfl⟩
  have hw_eq : w = blockLift C v := by
    have hlin : HasDerivAt η (blockLift C v) t := by
      have heq : η = (inl2 d m ∘ (T ∘ γ)) + (inr2 d m ∘ (snd2 d m ∘ γ)) := by
        ext s
        exact pair2_eq_inl2_add_inr2 (T (γ s)) (snd2 d m (γ s))
      have h1 : HasDerivAt (inl2 d m ∘ (T ∘ γ)) (inl2 d m (C v)) t :=
        (inl2 d m).hasFDerivAt.comp_hasDerivAt t (hTderiv C hC)
      have h2 : HasDerivAt (inr2 d m ∘ (snd2 d m ∘ γ)) (inr2 d m (snd2 d m v)) t :=
        ((inr2 d m).comp (snd2 d m)).hasFDerivAt.comp_hasDerivAt t hv
      rw [heq]
      exact h1.add h2
    exact hw.unique hlin
  have hderiv := hGderiv B hB
  rw [hw_eq] at hderiv
  exact hderiv

/-! ### Composite Contraction Assumptions (`ass:contlip`) and `lm:lipgt` -/

/-- Composite parametric fixed-point assumptions (`ass:contlip`):
$\Phi(u, \lambda) = G(T(u, \lambda), \lambda)$ where $T$ and $G$ are piecewise Lipschitz smooth
definable selections with fixed measurable selections $T'$ and $G'$ of $\D{T}$ and $\D{G}$, and
$\lVert \D{T,1} \rVert_{\sup} \le q_T \le 1$, $\lVert \D{G,1} \rVert_{\sup} \le q_G \le 1$ with
$q_T < 1$ or $q_G < 1$. -/
@[ext]
structure AssContlip (D : Real.OMinimalStructure) (d m rT rG : ℕ) where
  /-- Ambient open parameter domain $O_\Lambda \subset \mathbb{R}^m$. -/
  openLambda : Set (Euc m)
  /-- Parameter constraint set $\Lambda \subset O_\Lambda$. -/
  Λ : Set (Euc m)
  isOpen_O : IsOpen openLambda
  subset_O : Λ ⊆ openLambda
  nonempty_Λ : Λ.Nonempty
  isClosed_Λ : IsClosed Λ
  convex_Λ : Convex ℝ Λ
  /-- Finite family of smooth selection pieces $T_1, \dots, T_{r_T}$ for the inner map $T$. -/
  tSeq : Fin rT → EucSum d m → Euc d
  /-- Classical Fréchet derivatives $T'_1, \dots, T'_{r_T}$ of the inner pieces. -/
  tDerivSeq : Fin rT → EucSum d m → (EucSum d m →L[ℝ] Euc d)
  /-- Inner mapping $T(u, \lambda)$. -/
  tMap : EucSum d m → Euc d
  /-- Fixed measurable selection $T'(u, \lambda) \in \D{T}(u, \lambda)$. -/
  tDerivSel : EucSum d m → (EucSum d m →L[ℝ] Euc d)
  /-- Finite family of smooth selection pieces $G_1, \dots, G_{r_G}$ for the outer map $G$. -/
  gSeq : Fin rG → EucSum d m → Euc d
  /-- Classical Fréchet derivatives $G'_1, \dots, G'_{r_G}$ of the outer pieces. -/
  gDerivSeq : Fin rG → EucSum d m → (EucSum d m →L[ℝ] Euc d)
  /-- Outer mapping $G(v, \lambda)$. -/
  gMap : EucSum d m → Euc d
  /-- Fixed measurable selection $G'(v, \lambda) \in \D{G}(v, \lambda)$. -/
  gDerivSel : EucSum d m → (EucSum d m →L[ℝ] Euc d)
  /-- Common Lipschitz constant $L_T \ge 0$ of the inner piece derivatives $T'_i$. -/
  lipT : ℝ
  /-- Common Lipschitz constant $L_G \ge 0$ of the outer piece derivatives $G'_i$. -/
  lipG : ℝ
  /-- Uniform bound $q_T \in [0, 1]$ on $\lVert \D{T,1}(u, \lambda) \rVert_{\sup}$. -/
  contrT : ℝ
  /-- Uniform bound $q_G \in [0, 1]$ on $\lVert \D{G,1}(v, \lambda) \rVert_{\sup}$. -/
  contrG : ℝ
  lipT_nonneg : 0 ≤ lipT
  lipG_nonneg : 0 ≤ lipG
  contrT_nonneg : 0 ≤ contrT
  contrG_nonneg : 0 ≤ contrG
  contrT_le_one : contrT ≤ 1
  contrG_le_one : contrG ≤ 1
  contr_strict : contrT < 1 ∨ contrG < 1
  definable_T : IsDefinableEucSumMap D (snd2 d m ⁻¹' openLambda) tMap
  definable_tSeq : ∀ i : Fin rT, IsDefinableEucSumMap D (snd2 d m ⁻¹' openLambda) (tSeq i)
  isSelection_T : IsContinuousSelection (snd2 d m ⁻¹' openLambda) tSeq tMap
  hasFDerivAt_T : ∀ i : Fin rT, ∀ z ∈ snd2 d m ⁻¹' openLambda,
    HasFDerivAt (tSeq i) (tDerivSeq i z) z
  lip_deriv_T : ∀ i : Fin rT, ∀ z₁ ∈ snd2 d m ⁻¹' openLambda, ∀ z₂ ∈ snd2 d m ⁻¹' openLambda,
    ‖tDerivSeq i z₁ - tDerivSeq i z₂‖ ≤ lipT * ‖z₁ - z₂‖
  tDerivSel_mem : ∀ z ∈ snd2 d m ⁻¹' openLambda,
    tDerivSel z ∈ selectionDeriv tSeq tDerivSeq tMap z
  measurable_tDerivSel : Measurable (fun p : Euc d × Euc m ↦ tDerivSel (pair2 p.1 p.2))
  definable_G : IsDefinableEucSumMap D (snd2 d m ⁻¹' openLambda) gMap
  definable_gSeq : ∀ i : Fin rG, IsDefinableEucSumMap D (snd2 d m ⁻¹' openLambda) (gSeq i)
  isSelection_G : IsContinuousSelection (snd2 d m ⁻¹' openLambda) gSeq gMap
  hasFDerivAt_G : ∀ i : Fin rG, ∀ z ∈ snd2 d m ⁻¹' openLambda,
    HasFDerivAt (gSeq i) (gDerivSeq i z) z
  lip_deriv_G : ∀ i : Fin rG, ∀ z₁ ∈ snd2 d m ⁻¹' openLambda, ∀ z₂ ∈ snd2 d m ⁻¹' openLambda,
    ‖gDerivSeq i z₁ - gDerivSeq i z₂‖ ≤ lipG * ‖z₁ - z₂‖
  gDerivSel_mem : ∀ z ∈ snd2 d m ⁻¹' openLambda,
    gDerivSel z ∈ selectionDeriv gSeq gDerivSeq gMap z
  measurable_gDerivSel : Measurable (fun p : Euc d × Euc m ↦ gDerivSel (pair2 p.1 p.2))
  contractive_T : ∀ u : Euc d, ∀ l ∈ openLambda,
    setSupNorm (block₁ '' selectionDeriv tSeq tDerivSeq tMap (pair2 u l)) ≤ contrT
  contractive_G : ∀ u : Euc d, ∀ l ∈ openLambda,
    setSupNorm (block₁ '' selectionDeriv gSeq gDerivSeq gMap (pair2 u l)) ≤ contrG

namespace AssContlip

variable {D : Real.OMinimalStructure} {d m rT rG : ℕ} (C : AssContlip D d m rT rG)

/-- Open product domain $\mathbb{R}^d \times O_\Lambda$ inside `EucSum d m`. -/
def domain : Set (EucSum d m) := snd2 d m ⁻¹' C.openLambda

lemma domain_def : C.domain = snd2 d m ⁻¹' C.openLambda := rfl

@[simp] lemma mem_domain_iff {z : EucSum d m} : z ∈ C.domain ↔ snd2 d m z ∈ C.openLambda := Iff.rfl

lemma isOpen_domain : IsOpen C.domain := isOpen_snd2_preimage C.isOpen_O

lemma pair2_mem_domain {u : Euc d} {l : Euc m} (hl : l ∈ C.openLambda) :
    pair2 u l ∈ C.domain := by
  simpa [domain_def] using hl

/-- Composite fixed-point map $\Phi(u, \lambda) = G(T(u, \lambda), \lambda)$
of \eqref{eq:fixedpointstoch}. -/
def phi (z : EucSum d m) : Euc d := C.gMap (pair2 (C.tMap z) (snd2 d m z))

lemma phi_def (z : EucSum d m) : C.phi z = C.gMap (pair2 (C.tMap z) (snd2 d m z)) := rfl

/-- Selection conservative derivative $\D{T}(u, \lambda)$. -/
noncomputable def DT (u : Euc d) (l : Euc m) : Set (EucSum d m →L[ℝ] Euc d) :=
  selectionDeriv C.tSeq C.tDerivSeq C.tMap (pair2 u l)

lemma DT_def (u : Euc d) (l : Euc m) :
    C.DT u l = selectionDeriv C.tSeq C.tDerivSeq C.tMap (pair2 u l) := rfl

/-- First partial conservative derivative $\D{T,1}(u, \lambda)$. -/
noncomputable def DT₁ (u : Euc d) (l : Euc m) : Set (Euc d →L[ℝ] Euc d) :=
  block₁ '' C.DT u l

/-- Second partial conservative derivative $\D{T,2}(u, \lambda)$. -/
noncomputable def DT₂ (u : Euc d) (l : Euc m) : Set (Euc m →L[ℝ] Euc d) :=
  block₂ '' C.DT u l

/-- Selection conservative derivative $\D{G}(u, \lambda)$. -/
noncomputable def DG (u : Euc d) (l : Euc m) : Set (EucSum d m →L[ℝ] Euc d) :=
  selectionDeriv C.gSeq C.gDerivSeq C.gMap (pair2 u l)

lemma DG_def (u : Euc d) (l : Euc m) :
    C.DG u l = selectionDeriv C.gSeq C.gDerivSeq C.gMap (pair2 u l) := rfl

/-- First partial conservative derivative $\D{G,1}(u, \lambda)$. -/
noncomputable def DG₁ (u : Euc d) (l : Euc m) : Set (Euc d →L[ℝ] Euc d) :=
  block₁ '' C.DG u l

/-- Second partial conservative derivative $\D{G,2}(u, \lambda)$. -/
noncomputable def DG₂ (u : Euc d) (l : Euc m) : Set (Euc m →L[ℝ] Euc d) :=
  block₂ '' C.DG u l

/-- Composite conservative derivative $\D{\Phi}(u, \lambda)$ via chain rule \eqref{eq:dphi}. -/
noncomputable def DPhi (u : Euc d) (l : Euc m) : Set (EucSum d m →L[ℝ] Euc d) :=
  compChainLiftSet (selectionDeriv C.gSeq C.gDerivSeq C.gMap) C.tMap
    (selectionDeriv C.tSeq C.tDerivSeq C.tMap) (pair2 u l)

lemma DPhi_def (u : Euc d) (l : Euc m) :
    C.DPhi u l = compChainLiftSet (selectionDeriv C.gSeq C.gDerivSeq C.gMap) C.tMap
      (selectionDeriv C.tSeq C.tDerivSeq C.tMap) (pair2 u l) := rfl

/-- First partial conservative derivative $\D{\Phi,1}(u, \lambda)$. -/
noncomputable def DPhi₁ (u : Euc d) (l : Euc m) : Set (Euc d →L[ℝ] Euc d) :=
  block₁ '' C.DPhi u l

/-- Second partial conservative derivative $\D{\Phi,2}(u, \lambda)$. -/
noncomputable def DPhi₂ (u : Euc d) (l : Euc m) : Set (Euc m →L[ℝ] Euc d) :=
  block₂ '' C.DPhi u l

/-- Product contraction constant $q = q_T q_G \in [0, 1)$. -/
def q : ℝ := C.contrT * C.contrG

lemma q_def : C.q = C.contrT * C.contrG := rfl

lemma q_nonneg : 0 ≤ C.q := mul_nonneg C.contrT_nonneg C.contrG_nonneg

lemma q_lt_one : C.q < 1 := by
  rcases C.contr_strict with hT | hG
  · calc C.contrT * C.contrG
        ≤ C.contrT * 1 := mul_le_mul_of_nonneg_left C.contrG_le_one C.contrT_nonneg
      _ = C.contrT := mul_one _
      _ < 1 := hT
  · calc C.contrT * C.contrG
        ≤ 1 * C.contrG := mul_le_mul_of_nonneg_right C.contrT_le_one C.contrG_nonneg
      _ = C.contrG := one_mul _
      _ < 1 := hG

lemma nonempty_DT (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) : (C.DT u l).Nonempty :=
  nonempty_selectionDeriv C.tDerivSeq C.isSelection_T (C.pair2_mem_domain hl)

lemma isCompact_DT (u : Euc d) (l : Euc m) : IsCompact (C.DT u l) :=
  isCompact_selectionDeriv C.tSeq C.tDerivSeq C.tMap (pair2 u l)

lemma isBounded_DT (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DT u l) :=
  (C.isCompact_DT u l).isBounded

lemma nonempty_DG (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) : (C.DG u l).Nonempty :=
  nonempty_selectionDeriv C.gDerivSeq C.isSelection_G (C.pair2_mem_domain hl)

lemma isCompact_DG (u : Euc d) (l : Euc m) : IsCompact (C.DG u l) :=
  isCompact_selectionDeriv C.gSeq C.gDerivSeq C.gMap (pair2 u l)

lemma isBounded_DG (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DG u l) :=
  (C.isCompact_DG u l).isBounded

lemma nonempty_DPhi (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) : (C.DPhi u l).Nonempty := by
  rw [DPhi_def]
  exact nonempty_compChainLiftSet
    (nonempty_selectionDeriv C.gDerivSeq C.isSelection_G (C.pair2_mem_domain hl))
    (C.nonempty_DT u hl)

lemma isCompact_DPhi (u : Euc d) (l : Euc m) : IsCompact (C.DPhi u l) := by
  rw [DPhi_def]
  exact isCompact_compChainLiftSet
    (isCompact_selectionDeriv C.gSeq C.gDerivSeq C.gMap _) (C.isCompact_DT u l)

lemma isBounded_DPhi (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DPhi u l) :=
  (C.isCompact_DPhi u l).isBounded

lemma isBounded_DPhi₁ (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DPhi₁ u l) :=
  (C.isCompact_DPhi u l).image continuous_block₁ |>.isBounded

lemma isBounded_DPhi₂ (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DPhi₂ u l) :=
  (C.isCompact_DPhi u l).image continuous_block₂ |>.isBounded

lemma isBounded_DT₁ (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DT₁ u l) :=
  (C.isCompact_DT u l).image continuous_block₁ |>.isBounded

lemma isBounded_DT₂ (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DT₂ u l) :=
  (C.isCompact_DT u l).image continuous_block₂ |>.isBounded

lemma isBounded_DG₁ (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DG₁ u l) :=
  (C.isCompact_DG u l).image continuous_block₁ |>.isBounded

lemma isBounded_DG₂ (u : Euc d) (l : Euc m) : Bornology.IsBounded (C.DG₂ u l) :=
  (C.isCompact_DG u l).image continuous_block₂ |>.isBounded

lemma norm_block₁_tDerivSel_le (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    ‖block₁ (C.tDerivSel (pair2 u l))‖ ≤ C.contrT :=
  (norm_le_setSupNorm (C.isBounded_DT₁ u l)
    (mem_image_of_mem block₁ (C.tDerivSel_mem (pair2 u l) (C.pair2_mem_domain hl)))).trans
    (C.contractive_T u l hl)

lemma norm_block₁_gDerivSel_le (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    ‖block₁ (C.gDerivSel (pair2 u l))‖ ≤ C.contrG :=
  (norm_le_setSupNorm (C.isBounded_DG₁ u l)
    (mem_image_of_mem block₁ (C.gDerivSel_mem (pair2 u l) (C.pair2_mem_domain hl)))).trans
    (C.contractive_G u l hl)

lemma norm_block₁_tDerivSel_le_one (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    ‖block₁ (C.tDerivSel (pair2 u l))‖ ≤ 1 :=
  (C.norm_block₁_tDerivSel_le u hl).trans C.contrT_le_one

lemma norm_block₁_gDerivSel_le_one (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    ‖block₁ (C.gDerivSel (pair2 u l))‖ ≤ 1 :=
  (C.norm_block₁_gDerivSel_le u hl).trans C.contrG_le_one

private lemma continuousOn_tDerivSeq (i : Fin rT) : ContinuousOn (C.tDerivSeq i) C.domain :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨C.lipT, C.lipT_nonneg⟩) fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact C.lip_deriv_T i z₁ hz₁ z₂ hz₂).continuousOn

private lemma continuousOn_gDerivSeq (i : Fin rG) : ContinuousOn (C.gDerivSeq i) C.domain :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨C.lipG, C.lipG_nonneg⟩) fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact C.lip_deriv_G i z₁ hz₁ z₂ hz₂).continuousOn

/-- Conservative derivative property for `T` on `C.domain`. -/
theorem isConservativeDeriv_T :
    IsConservativeDeriv C.domain C.tMap (selectionDeriv C.tSeq C.tDerivSeq C.tMap) :=
  isConservativeDeriv_selectionDeriv C.isOpen_domain C.isSelection_T C.hasFDerivAt_T
    C.continuousOn_tDerivSeq

/-- Conservative derivative property for `G` on `C.domain`. -/
theorem isConservativeDeriv_G :
    IsConservativeDeriv C.domain C.gMap (selectionDeriv C.gSeq C.gDerivSeq C.gMap) :=
  isConservativeDeriv_selectionDeriv C.isOpen_domain C.isSelection_G C.hasFDerivAt_G
    C.continuousOn_gDerivSeq

/-- Conservative derivative property for $\Phi(u, \lambda) = G(T(u, \lambda), \lambda)$ via
\eqref{eq:dphi}. -/
theorem isConservativeDeriv_Phi :
    IsConservativeDeriv C.domain C.phi
      (compChainLiftSet (selectionDeriv C.gSeq C.gDerivSeq C.gMap) C.tMap
        (selectionDeriv C.tSeq C.tDerivSeq C.tMap)) :=
  isConservativeDeriv_compChainLift C.isOpen_O C.isConservativeDeriv_G
    (locallyBoundedOn_selectionDeriv C.isOpen_domain C.continuousOn_gDerivSeq)
    C.isConservativeDeriv_T
    (locallyBoundedOn_selectionDeriv C.isOpen_domain C.continuousOn_tDerivSeq)

lemma setSupNorm_DPhi₁_le (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    setSupNorm (C.DPhi₁ u l) ≤ C.q := by
  refine setSupNorm_le C.q_nonneg ?_
  rintro _ ⟨_, ⟨B, hB, C', hC', rfl⟩, rfl⟩
  rw [block₁_comp_blockLift]
  have hB1 : ‖block₁ B‖ ≤ C.contrG :=
    (norm_le_setSupNorm (C.isBounded_DG₁ (C.tMap (pair2 u l)) l)
      (mem_image_of_mem block₁ hB)).trans (C.contractive_G (C.tMap (pair2 u l)) l hl)
  have hC1 : ‖block₁ C'‖ ≤ C.contrT :=
    (norm_le_setSupNorm (C.isBounded_DT₁ u l) (mem_image_of_mem block₁ hC')).trans
      (C.contractive_T u l hl)
  calc ‖(block₁ B).comp (block₁ C')‖
      ≤ ‖block₁ B‖ * ‖block₁ C'‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C.contrG * C.contrT :=
        mul_le_mul hB1 hC1 (norm_nonneg _) C.contrG_nonneg
    _ = C.q := by rw [q_def, mul_comm]

/-- For each $\lambda \in O_\Lambda$, $u \mapsto T(u, \lambda)$ is $1$-Lipschitz on `Euc d`. -/
theorem lipschitzWith_tMap_slice {l : Euc m} (hl : l ∈ C.openLambda) :
    LipschitzWith 1 (fun u : Euc d ↦ C.tMap (pair2 u l)) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  have hslice := isConservativeDeriv_comp_slice C.isConservativeDeriv_T
    (locallyBoundedOn_selectionDeriv C.isOpen_domain C.continuousOn_tDerivSeq) l
  have huniv : {u : Euc d | pair2 u l ∈ C.domain} = Set.univ := by ext u; simp [hl]
  rw [huniv] at hslice
  have hbound : ∀ u ∈ (Set.univ : Set (Euc d)),
      setSupNorm (block₁ '' selectionDeriv C.tSeq C.tDerivSeq C.tMap (pair2 u l)) ≤ 1 :=
    fun u _ ↦ (C.contractive_T u l hl).trans C.contrT_le_one
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  simpa only [one_mul] using
    hslice.norm_sub_le convex_univ hbound (Set.mem_univ u₁) (Set.mem_univ u₂)

/-- For each $\lambda \in O_\Lambda$, $u \mapsto \Phi(u, \lambda) = G(T(u, \lambda), \lambda)$
is a $q$-contraction on `Euc d`. -/
theorem contractingWith_slice {l : Euc m} (hl : l ∈ C.openLambda) :
    ContractingWith ⟨C.q, C.q_nonneg⟩ (fun u : Euc d ↦ C.phi (pair2 u l)) := by
  refine ⟨Subtype.coe_lt_coe.mp C.q_lt_one, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  have hLB_Phi : LocallyBoundedOn C.domain
      (compChainLiftSet (selectionDeriv C.gSeq C.gDerivSeq C.gMap) C.tMap
        (selectionDeriv C.tSeq C.tDerivSeq C.tMap)) :=
    locallyBoundedOn_compChainLiftSet C.isConservativeDeriv_T.locallyLipschitzOn.continuousOn
      (locallyBoundedOn_selectionDeriv C.isOpen_domain C.continuousOn_gDerivSeq)
      (locallyBoundedOn_selectionDeriv C.isOpen_domain C.continuousOn_tDerivSeq)
  have hslice := isConservativeDeriv_comp_slice C.isConservativeDeriv_Phi hLB_Phi l
  have huniv : {u : Euc d | pair2 u l ∈ C.domain} = Set.univ := by ext u; simp [hl]
  rw [huniv] at hslice
  have hbound : ∀ u ∈ (Set.univ : Set (Euc d)),
      setSupNorm (block₁ '' compChainLiftSet (selectionDeriv C.gSeq C.gDerivSeq C.gMap) C.tMap
        (selectionDeriv C.tSeq C.tDerivSeq C.tMap) (pair2 u l)) ≤ C.q :=
    fun u _ ↦ C.setSupNorm_DPhi₁_le u hl
  rw [dist_eq_norm, dist_eq_norm]
  exact hslice.norm_sub_le convex_univ hbound (Set.mem_univ u₁) (Set.mem_univ u₂)

/-- Unique fixed-point solution $w(\lambda)$ of $\Phi(w(\lambda), \lambda) = w(\lambda)$ for
$\lambda \in O_\Lambda$ (defaulting to `0` outside $O_\Lambda$). -/
noncomputable def fixedPointSol (l : Euc m) : Euc d :=
  @dite (Euc d) (l ∈ C.openLambda) (Classical.dec _)
    (fun hl ↦ (C.contractingWith_slice hl).fixedPoint (fun u : Euc d ↦ C.phi (pair2 u l)))
    (fun _ ↦ 0)

lemma fixedPointSol_def (l : Euc m) :
    C.fixedPointSol l =
      @dite (Euc d) (l ∈ C.openLambda) (Classical.dec _)
        (fun hl ↦ (C.contractingWith_slice hl).fixedPoint (fun u : Euc d ↦ C.phi (pair2 u l)))
        (fun _ ↦ 0) := rfl

theorem fixedPointSol_eq {l : Euc m} (hl : l ∈ C.openLambda) :
    C.phi (pair2 (C.fixedPointSol l) l) = C.fixedPointSol l := by
  rw [fixedPointSol_def, dite_eq_left hl]
  exact (C.contractingWith_slice hl).fixedPoint_isFixedPt

theorem fixedPointSol_eq_of_eq {l : Euc m} (hl : l ∈ C.openLambda) {u : Euc d}
    (hu : C.phi (pair2 u l) = u) : C.fixedPointSol l = u := by
  rw [fixedPointSol_def, dite_eq_left hl]
  exact ((C.contractingWith_slice hl).fixedPoint_unique hu).symm

/-- Implicit conservative derivative $\D{w}^{\imp}(\lambda)$ of \eqref{eq:Jimp} for composite
$\Phi$. -/
noncomputable def impConservativeDeriv (l : Euc m) : Set (Euc m →L[ℝ] Euc d) :=
  {X | ∃ M ∈ C.DPhi (C.fixedPointSol l) l, X = (linv (1 - block₁ M)).comp (block₂ M)}

lemma mem_impConservativeDeriv_iff (l : Euc m) (X : Euc m →L[ℝ] Euc d) :
    X ∈ C.impConservativeDeriv l ↔
      ∃ M ∈ C.DPhi (C.fixedPointSol l) l, X = (linv (1 - block₁ M)).comp (block₂ M) :=
  Iff.rfl

/-- Compact-valued fixed-point conservative derivative $\D{w}^{\fix}(\lambda)$ of \eqref{eq:Jfix}
for composite $\Phi$. -/
noncomputable def fixConservativeDerivCompact (l : Euc m) :
    NonemptyCompacts (Euc m →L[ℝ] Euc d) :=
  @dite (NonemptyCompacts (Euc m →L[ℝ] Euc d)) (l ∈ C.openLambda) (Classical.dec _)
    (fun hl ↦
      let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
        ⟨⟨C.DPhi (C.fixedPointSol l) l, C.isCompact_DPhi (C.fixedPointSol l) l⟩,
          C.nonempty_DPhi (C.fixedPointSol l) hl⟩
      Classical.choose (existsUnique_fixedPoint_affineCompactMap A C.q_nonneg C.q_lt_one
        (C.setSupNorm_DPhi₁_le (C.fixedPointSol l) hl)))
    (fun _ ↦ ⟨⟨{0}, isCompact_singleton⟩, Set.singleton_nonempty 0⟩)

/-- Fixed-point conservative derivative $\D{w}^{\fix}(\lambda)$ of \eqref{eq:Jfix} for composite
$\Phi$. -/
noncomputable def fixConservativeDeriv (l : Euc m) : Set (Euc m →L[ℝ] Euc d) :=
  (C.fixConservativeDerivCompact l : Set (Euc m →L[ℝ] Euc d))

lemma nonempty_fixConservativeDeriv (l : Euc m) : (C.fixConservativeDeriv l).Nonempty :=
  (C.fixConservativeDerivCompact l).nonempty

lemma isCompact_fixConservativeDeriv (l : Euc m) : IsCompact (C.fixConservativeDeriv l) :=
  (C.fixConservativeDerivCompact l).isCompact

lemma isBounded_fixConservativeDeriv (l : Euc m) :
    Bornology.IsBounded (C.fixConservativeDeriv l) :=
  (C.isCompact_fixConservativeDeriv l).isBounded

theorem fixConservativeDeriv_eq_affineSetMap {l : Euc m} (hl : l ∈ C.openLambda) :
    affineSetMap (C.DPhi (C.fixedPointSol l) l) (C.fixConservativeDeriv l) =
      C.fixConservativeDeriv l := by
  let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
    ⟨⟨C.DPhi (C.fixedPointSol l) l, C.isCompact_DPhi (C.fixedPointSol l) l⟩,
      C.nonempty_DPhi (C.fixedPointSol l) hl⟩
  have hspec := (Classical.choose_spec (existsUnique_fixedPoint_affineCompactMap A C.q_nonneg
    C.q_lt_one (C.setSupNorm_DPhi₁_le (C.fixedPointSol l) hl))).1.1
  have hcomp : C.fixConservativeDerivCompact l =
      Classical.choose (existsUnique_fixedPoint_affineCompactMap A C.q_nonneg C.q_lt_one
        (C.setSupNorm_DPhi₁_le (C.fixedPointSol l) hl)) := by
    dsimp only [fixConservativeDerivCompact]
    rw [dite_eq_left hl]
  have hset := congrArg (fun K : NonemptyCompacts (Euc m →L[ℝ] Euc d) ↦
    (K : Set (Euc m →L[ℝ] Euc d))) (hcomp ▸ hspec)
  rw [coe_affineCompactMap] at hset
  exact hset

theorem impConservativeDeriv_subset_fixConservativeDeriv {l : Euc m} (hl : l ∈ C.openLambda) :
    C.impConservativeDeriv l ⊆ C.fixConservativeDeriv l := by
  intro X hX
  rw [mem_impConservativeDeriv_iff] at hX
  obtain ⟨M, hM, rfl⟩ := hX
  set B : Euc d →L[ℝ] Euc d := 1 - block₁ M
  have hM1 : ‖block₁ M‖ < 1 :=
    (norm_le_setSupNorm (C.isBounded_DPhi₁ _ _) (mem_image_of_mem block₁ hM)).trans
      (C.setSupNorm_DPhi₁_le _ hl) |>.trans_lt C.q_lt_one
  have hBunit : IsUnit B := isUnit_one_sub_of_norm_lt_one (block₁ M) hM1
  set X : Euc m →L[ℝ] Euc d := (linv B).comp (block₂ M)
  have hX_fix_pt : (block₁ M).comp X + block₂ M = X := by
    have h1 : B.comp X = block₂ M := by
      rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, linv_def,
        Ring.mul_inverse_cancel B hBunit]
      ext v; simp
    have h2 : B.comp X = X - (block₁ M).comp X := by ext v; simp [B]
    rw [h2] at h1
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h1).symm
  let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
    ⟨⟨C.DPhi (C.fixedPointSol l) l, C.isCompact_DPhi (C.fixedPointSol l) l⟩,
      C.nonempty_DPhi (C.fixedPointSol l) hl⟩
  let X₀ : NonemptyCompacts (Euc m →L[ℝ] Euc d) :=
    ⟨⟨{X}, isCompact_singleton⟩, Set.singleton_nonempty X⟩
  have hmem_iter : ∀ n : ℕ, X ∈ ((affineCompactMap A)^[n] X₀ : Set (Euc m →L[ℝ] Euc d)) := by
    intro n
    induction n with
    | zero => simp [X₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply', coe_affineCompactMap, mem_affineSetMap_iff]
      exact ⟨M, hM, X, ih, hX_fix_pt.symm⟩
  have hc : ContractingWith ⟨C.q, C.q_nonneg⟩ (affineCompactMap A) :=
    contractingWith_affineCompactMap A C.q_nonneg C.q_lt_one
      (C.setSupNorm_DPhi₁_le (C.fixedPointSol l) hl)
  have hfixK : affineCompactMap A (C.fixConservativeDerivCompact l) =
      C.fixConservativeDerivCompact l :=
    NonemptyCompacts.ext (C.fixConservativeDeriv_eq_affineSetMap hl)
  have htendsto : Tendsto (fun n ↦ (affineCompactMap A)^[n] X₀) atTop
      (𝓝 (C.fixConservativeDerivCompact l)) :=
    (hc.fixedPoint_unique hfixK) ▸ (hc.tendsto_iterate_fixedPoint X₀)
  have hdist_lim : Tendsto (fun n ↦
      Metric.hausdorffDist ((affineCompactMap A)^[n] X₀ : Set (Euc m →L[ℝ] Euc d))
        (C.fixConservativeDeriv l)) atTop (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.mp htendsto).congr fun n ↦ ?_
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, fixConservativeDeriv]
  have hinf_zero : Metric.infDist X (C.fixConservativeDeriv l) = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    refine ge_of_tendsto' hdist_lim fun n ↦ ?_
    have hfin : Metric.hausdorffEDist
        ((affineCompactMap A)^[n] X₀ : Set (Euc m →L[ℝ] Euc d))
        (C.fixConservativeDeriv l) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        ((affineCompactMap A)^[n] X₀).nonempty (C.nonempty_fixConservativeDeriv l)
        ((affineCompactMap A)^[n] X₀).isCompact.isBounded (C.isBounded_fixConservativeDeriv l)
    exact Metric.infDist_le_hausdorffDist_of_mem (hmem_iter n) hfin
  exact (C.isCompact_fixConservativeDeriv l).isClosed.mem_iff_infDist_zero
    (C.nonempty_fixConservativeDeriv l) |>.mpr hinf_zero

theorem setSupNorm_fixConservativeDeriv_le {l : Euc m} (hl : l ∈ C.openLambda) :
    setSupNorm (C.fixConservativeDeriv l) ≤
      setSupNorm (C.DPhi₂ (C.fixedPointSol l) l) / (1 - C.q) := by
  let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
    ⟨⟨C.DPhi (C.fixedPointSol l) l, C.isCompact_DPhi (C.fixedPointSol l) l⟩,
      C.nonempty_DPhi (C.fixedPointSol l) hl⟩
  have hspec := (Classical.choose_spec (existsUnique_fixedPoint_affineCompactMap A C.q_nonneg
    C.q_lt_one (C.setSupNorm_DPhi₁_le (C.fixedPointSol l) hl))).1.2
  have hcomp : C.fixConservativeDerivCompact l =
      Classical.choose (existsUnique_fixedPoint_affineCompactMap A C.q_nonneg C.q_lt_one
        (C.setSupNorm_DPhi₁_le (C.fixedPointSol l) hl)) := by
    dsimp only [fixConservativeDerivCompact]
    rw [dite_eq_left hl]
  rw [← hcomp] at hspec
  exact hspec

theorem setSupNorm_impConservativeDeriv_le_fix {l : Euc m} (hl : l ∈ C.openLambda) :
    setSupNorm (C.impConservativeDeriv l) ≤ setSupNorm (C.fixConservativeDeriv l) :=
  setSupNorm_le (setSupNorm_nonneg _) fun _ hX ↦
    norm_le_setSupNorm (C.isBounded_fixConservativeDeriv l)
      (C.impConservativeDeriv_subset_fixConservativeDeriv hl hX)

/-- Selected second partial derivative
$\partial_2 \Phi(u, \lambda) = \partial_1 G(T(u, \lambda), \lambda) \partial_2 T(u, \lambda) +
\partial_2 G(T(u, \lambda), \lambda)$ of line 522. -/
noncomputable def dPhi₂Sel (u : Euc d) (l : Euc m) : Euc m →L[ℝ] Euc d :=
  (block₁ (C.gDerivSel (pair2 (C.tMap (pair2 u l)) l))).comp
      (block₂ (C.tDerivSel (pair2 u l))) +
    block₂ (C.gDerivSel (pair2 (C.tMap (pair2 u l)) l))

lemma dPhi₂Sel_mem_DPhi₂ (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    C.dPhi₂Sel u l ∈ C.DPhi₂ u l := by
  let B := C.gDerivSel (pair2 (C.tMap (pair2 u l)) l)
  let C' := C.tDerivSel (pair2 u l)
  refine ⟨B.comp (blockLift C'), ⟨B, C.gDerivSel_mem _ (C.pair2_mem_domain hl),
    C', C.tDerivSel_mem _ (C.pair2_mem_domain hl), rfl⟩, ?_⟩
  exact block₂_comp_blockLift B C'

lemma norm_dPhi₂Sel_le (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    ‖C.dPhi₂Sel u l‖ ≤ setSupNorm (C.DPhi₂ u l) :=
  norm_le_setSupNorm (C.isBounded_DPhi₂ u l) (C.dPhi₂Sel_mem_DPhi₂ u hl)

/-- **Equations \eqref{eq:20240202a}--\eqref{eq:20240202b}**: If $v \in \mathbb{R}^d$ solves
$(I - \partial_1 T(w(\lambda), \lambda)^\top \partial_1 G(T(w(\lambda), \lambda), \lambda)^\top) v
= y$, then $\partial_2 \Phi(w(\lambda), \lambda)^\top v \in \D{w}^{\imp}(\lambda)^\top y$. -/
theorem dPhi₂Sel_adjoint_apply_mem_impConservativeDeriv_adjoint {l : Euc m} (hl : l ∈ C.openLambda)
    {v y : Euc d}
    (hv : (1 - (block₁ (C.tDerivSel (pair2 (C.fixedPointSol l) l))).adjoint.comp
      (block₁ (C.gDerivSel (pair2 (C.tMap (pair2 (C.fixedPointSol l) l)) l))).adjoint) v = y) :
    (C.dPhi₂Sel (C.fixedPointSol l) l).adjoint v ∈
      (fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint y) '' C.impConservativeDeriv l := by
  set wStar : Euc d := C.fixedPointSol l
  set B := C.gDerivSel (pair2 (C.tMap (pair2 wStar l)) l)
  set C' := C.tDerivSel (pair2 wStar l)
  set M := B.comp (blockLift C')
  have hM : M ∈ C.DPhi wStar l :=
    ⟨B, C.gDerivSel_mem _ (C.pair2_mem_domain hl),
      C', C.tDerivSel_mem _ (C.pair2_mem_domain hl), rfl⟩
  have hM1 : block₁ M = (block₁ B).comp (block₁ C') := block₁_comp_blockLift B C'
  have hM2 : block₂ M = C.dPhi₂Sel wStar l := block₂_comp_blockLift B C'
  set A₁ : Euc d →L[ℝ] Euc d := 1 - block₁ M
  have hM1_lt : ‖block₁ M‖ < 1 :=
    (norm_le_setSupNorm (C.isBounded_DPhi₁ wStar l) (mem_image_of_mem block₁ hM)).trans
      (C.setSupNorm_DPhi₁_le wStar hl) |>.trans_lt C.q_lt_one
  have hA₁_unit : IsUnit A₁ := isUnit_one_sub_of_norm_lt_one (block₁ M) hM1_lt
  set X : Euc m →L[ℝ] Euc d := (linv A₁).comp (block₂ M)
  have hX_mem : X ∈ C.impConservativeDeriv l := ⟨M, hM, rfl⟩
  refine ⟨X, hX_mem, ?_⟩
  have hA₁_adj : A₁.adjoint = 1 - (block₁ C').adjoint.comp (block₁ B).adjoint := by
    simp only [A₁, hM1, map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp]
  have hlinv_y : (linv A₁).adjoint y = v := by
    rw [← hv, adjoint_linv, ← hA₁_adj, linv_def, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def]
    obtain ⟨u, hu⟩ := hA₁_unit
    have hu_adj : IsUnit A₁.adjoint := by
      refine ⟨⟨A₁.adjoint, (↑u⁻¹ : Euc d →L[ℝ] Euc d).adjoint, ?_, ?_⟩, ?_⟩
      · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
          ← ContinuousLinearMap.mul_def, ← hu, u.inv_mul]
        exact ContinuousLinearMap.adjoint_one (E := Euc d)
      · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
          ← ContinuousLinearMap.mul_def, ← hu, u.mul_inv]
        exact ContinuousLinearMap.adjoint_one (E := Euc d)
      · rfl
    calc (Ring.inverse A₁.adjoint * A₁.adjoint) v
        = (1 : Euc d →L[ℝ] Euc d) v := by rw [Ring.inverse_mul_cancel _ hu_adj]
      _ = v := rfl
  dsimp only [X]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hlinv_y, hM2]

/-- **Lemma `lm:lipgt`**: For every $\lambda \in \Lambda$ (and in fact $\lambda \in O_\Lambda$),
there exist $R_{G, \lambda}, R_{T, \lambda} > 0$ such that for all $u \in \mathbb{R}^d$,
$$\gap(\D{G}(u, \lambda), \D{G}(T(w(\lambda), \lambda), \lambda)) \le
  \Big(L_G + \frac{M_{G, \lambda}}{R_{G, \lambda}}\Big)
  \lVert u - T(w(\lambda), \lambda) \rVert,$$
$$\gap(\D{T}(u, \lambda), \D{T}(w(\lambda), \lambda)) \le
  \Big(L_T + \frac{M_{T, \lambda}}{R_{T, \lambda}}\Big)
  \lVert u - w(\lambda) \rVert.$$ -/
theorem lipgt_bound {l : Euc m} (hl : l ∈ C.openLambda) :
    let wStar := C.fixedPointSol l
    let TwStar := C.tMap (pair2 wStar l)
    let M_Gl := localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l)
    let M_Tl := localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l)
    ∃ R_Gl > 0, ∃ R_Tl > 0,
      (∀ u : Euc d,
        excess (C.DG u l) (C.DG TwStar l) ≤ (C.lipG + M_Gl / R_Gl) * ‖u - TwStar‖) ∧
      (∀ u : Euc d,
        excess (C.DT u l) (C.DT wStar l) ≤ (C.lipT + M_Tl / R_Tl) * ‖u - wStar‖) := by
  dsimp only
  set wStar : Euc d := C.fixedPointSol l
  set TwStar : Euc d := C.tMap (pair2 wStar l)
  set M_Gl : ℝ := localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l)
  set M_Tl : ℝ := localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l)
  obtain ⟨R_Gl, hRG_pos, hRG⟩ := glolip_selectionDeriv C.lipG_nonneg C.isSelection_G
    C.hasFDerivAt_G C.lip_deriv_G (C.pair2_mem_domain hl)
  obtain ⟨R_Tl, hRT_pos, hRT⟩ := glolip_selectionDeriv C.lipT_nonneg C.isSelection_T
    C.hasFDerivAt_T C.lip_deriv_T (C.pair2_mem_domain hl)
  refine ⟨R_Gl, hRG_pos, R_Tl, hRT_pos, fun u ↦ ?_, fun u ↦ ?_⟩
  · have h1 := hRG (pair2 u l) (C.pair2_mem_domain hl)
    have hnorm : ‖pair2 TwStar l - pair2 u l‖ = ‖u - TwStar‖ := by
      rw [pair2_sub, sub_self, norm_pair2_left_zero, norm_sub_rev]
    rw [hnorm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    split_ifs
    · exact le_add_of_nonneg_right (div_nonneg (localJumpConstant_nonneg _ _ _ _) hRG_pos.le)
    · exact le_rfl
  · have h1 := hRT (pair2 u l) (C.pair2_mem_domain hl)
    have hnorm : ‖pair2 wStar l - pair2 u l‖ = ‖u - wStar‖ := by
      rw [pair2_sub, sub_self, norm_pair2_left_zero, norm_sub_rev]
    rw [hnorm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    split_ifs
    · exact le_add_of_nonneg_right (div_nonneg (localJumpConstant_nonneg _ _ _ _) hRT_pos.le)
    · exact le_rfl

end AssContlip

end Papers.arxiv_2403_11687
