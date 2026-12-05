module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Arabyani Neyshaburi, Ali Akbar
   Arefijamaal, Ghadir Sadeghi, "Topological structure of projective Hilbert spaces associated
   with phase retrieval vectors", arXiv:2408.05317, https://arxiv.org/abs/2408.05317. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05317.InitialTopology

/-!
# Topometric Structure and Bi-Lipschitz Embedding

This module formalizes Subsection 4.3 of Arabyani Neyshaburi, Arefijamaal, and Sadeghi
(`arXiv:2408.05317`, Definitions 4.14–4.15 `\label{20}`/`\label{211}`, Propositions 4.16–4.17):

- **Definitions 4.14–4.15** (`IsTopometricSpace`, `SeparatesPointsAndClosed`,
  `IsSufficientLipFamily`, `IsCompletelyRegularTopometric`): Hausdorff topometric spaces
  $(X, \tau, d)$, sufficient families of $\tau$-continuous $1$-Lipschitz functions, and
  completely regular topometric spaces.
- **Proposition 4.16** (`isTopometricSpace_tauPhi_frameQuotientDist`,
  `isCompletelyRegularTopometric_tauPhi_frameQuotientDist`): for any bounded phase retrieval
  family $\Phi$, $(\hat{\mathcal{H}}, \tau_\Phi, d_\Phi)$ is a completely regular topometric
  space.
- **Proposition 4.17** (`frameQuotientDist_le_norm_quotientPhaseMap`,
  `norm_quotientPhaseMap_le_sqrt_mul_frameQuotientDist`,
  `quotientPhaseMap_biLipschitz_frameQuotientDist`): for a finite frame
  $\Phi = \{\phi_j\}_{j \in I_m}$, the quotient phaseless map
  $\hat{\alpha}_\Phi : (\hat{\mathcal{H}}, d_\Phi) \to \ell^2(I_m)$ is bi-Lipschitz with
  lower Lipschitz bound $1$ and upper Lipschitz bound $\sqrt{m}$.

## Source correspondence

- Definitions , : `IsTopometricSpace`, `SeparatesPointsAndClosed`,
  `IsSufficientLipFamily`, `IsCompletelyRegularTopometric`.
- Proposition 4.16: `isTopometricSpace_tauPhi_frameQuotientDist`,
  `isCompletelyRegularTopometric_tauPhi_frameQuotientDist`.
- Proposition 4.17: `quotientPhaseMap_biLipschitz_frameQuotientDist`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2408_05317

open scoped Papers.arxiv_2408_05317

/-! ### Subsection 4.3: Topometric Spaces and Bi-Lipschitz Embedding -/

section TopometricSpaces

/-- Definition 4.14: A triple $(X, \tau, d)$ is a *(Hausdorff) topometric space*
if $d$ refines $\tau$ (every $\tau$-open set is $d$-open) and the distance function
$d : X \times X \to \mathbb{R}$ is lower semicontinuous in $\tau \times \tau$, i.e.,
$\{(x, y) \in X \times X : d(x, y) \le r\}$ is closed in $\tau \times \tau$ for all $r > 0$. -/
def IsTopometricSpace (X : Type*) (τ : TopologicalSpace X) (d : PseudoMetricSpace X) : Prop :=
  d.toUniformSpace.toTopologicalSpace ≤ τ ∧
  ∀ r : ℝ, 0 < r →
    @IsClosed (X × X) (@instTopologicalSpaceProd X X τ τ)
      {p : X × X | @dist X d.toDist p.1 p.2 ≤ r}

/-- A family $\mathcal{F}$ of functions $X \to \mathbb{R}$ *separates points from closed sets* in
$(X, \tau)$ if for every $\tau$-closed set $F \subseteq X$ and $x \notin F$, there exists
$f \in \mathcal{F}$ constant on $F$ with $f(x) \notin f(F)$. -/
def SeparatesPointsAndClosed (X : Type*) (τ : TopologicalSpace X)
    (ℱ : Set (X → ℝ)) : Prop :=
  ∀ (F : Set X), @IsClosed X τ F → ∀ x : X, x ∉ F →
    ∃ f ∈ ℱ, (∃ c : ℝ, ∀ y ∈ F, f y = c) ∧ (∀ y ∈ F, f x ≠ f y)

/-- Definition 4.15: A family $\mathcal{F}$ of $\tau$-continuous $1$-Lipschitz
functions on a topometric space $(X, \tau, d)$ is *sufficient* if $\mathcal{F}$ separates points
from $\tau$-closed sets and $d(x, y) = \sup \{|f(x) - f(y)| : f \in \mathcal{F}\}$ for all
$x, y \in X$. -/
def IsSufficientLipFamily (X : Type*) (τ : TopologicalSpace X) (d : PseudoMetricSpace X)
    (ℱ : Set (X → ℝ)) : Prop :=
  (∀ f ∈ ℱ, @Continuous X ℝ τ inferInstance f ∧ @LipschitzWith X ℝ d.toPseudoEMetricSpace
      inferInstance 1 f) ∧
  SeparatesPointsAndClosed X τ ℱ ∧
  ∀ x y : X, BddAbove (Set.range fun f : ℱ ↦ |f.1 x - f.1 y|) ∧
    @dist X d.toDist x y = ⨆ f : ℱ, |f.1 x - f.1 y|

/-- A topometric space $(X, \tau, d)$ is *completely regular* (Definition 4.15) if the family
$C_{L(1)}(X)$ of all $\tau$-continuous $1$-Lipschitz real-valued functions is sufficient. -/
def IsCompletelyRegularTopometric (X : Type*) (τ : TopologicalSpace X)
    (d : PseudoMetricSpace X) : Prop :=
  IsTopometricSpace X τ d ∧
  IsSufficientLipFamily X τ d
    {f : X → ℝ | @Continuous X ℝ τ inferInstance f ∧
      @LipschitzWith X ℝ d.toPseudoEMetricSpace inferInstance 1 f}

/-- Proposition 4.16 (part 1): For any bounded phase retrieval family $\Phi = \{\phi_j\}_{j \in I}$
in $\mathcal{H}$, $(\hat{\mathcal{H}}, \tau_\Phi, d_\Phi)$ is a topometric space. -/
theorem isTopometricSpace_tauPhi_frameQuotientDist {𝕜 : Type*} {H : Type*} {ι : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Nonempty ι]
    {Φ : ι → H} {M : ℝ} (hM : ∀ i : ι, ‖Φ i‖ ≤ M) (hPR : DoesPhaseRetrieval 𝕜 Φ) :
    IsTopometricSpace (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ)
      (frameQuotientMetricSpace hM hPR).toPseudoMetricSpace := by
  refine ⟨tauDPhi_le_tauPhi (𝕜 := 𝕜) hM, fun r _ ↦ ?_⟩
  let τ := tauPhi 𝕜 Φ
  let τprod := @instTopologicalSpaceProd (PhaseQuotient 𝕜 H) (PhaseQuotient 𝕜 H) τ τ
  change @IsClosed (PhaseQuotient 𝕜 H × PhaseQuotient 𝕜 H) τprod
    {p : PhaseQuotient 𝕜 H × PhaseQuotient 𝕜 H | frameQuotientDist Φ p.1 p.2 ≤ r}
  have heq : {p : PhaseQuotient 𝕜 H × PhaseQuotient 𝕜 H |
      frameQuotientDist Φ p.1 p.2 ≤ r} =
      ⋂ j : ι, {p : PhaseQuotient 𝕜 H × PhaseQuotient 𝕜 H |
        |phaseModulus (𝕜 := 𝕜) (Φ j) p.1 - phaseModulus (𝕜 := 𝕜) (Φ j) p.2| ≤ r} := by
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, frameQuotientDist_eq_iSup_phaseModulus]
    exact ciSup_le_iff (frameQuotientDist_bddAbove hM p q)
  rw [heq]
  refine @isClosed_iInter _ _ τprod _ fun j ↦ ?_
  have hcont_j : @Continuous (PhaseQuotient 𝕜 H) ℝ τ inferInstance
      (phaseModulus (𝕜 := 𝕜) (Φ j)) :=
    (@continuous_iff_le_induced _ _ (t₁ := τ) (t₂ := inferInstance) _).mpr (iInf_le _ j)
  have hcont_diff : @Continuous (PhaseQuotient 𝕜 H × PhaseQuotient 𝕜 H) ℝ τprod inferInstance
      (fun p ↦ |phaseModulus (𝕜 := 𝕜) (Φ j) p.1 - phaseModulus (𝕜 := 𝕜) (Φ j) p.2|) :=
    continuous_norm.comp
      ((hcont_j.comp (@continuous_fst _ _ τ τ)).sub (hcont_j.comp (@continuous_snd _ _ τ τ)))
  exact @IsClosed.preimage _ _ τprod inferInstance _ hcont_diff (Set.Iic r) isClosed_Iic

/-- Proposition 4.16 (part 2): For any bounded phase retrieval family $\Phi = \{\phi_j\}_{j \in I}$
in $\mathcal{H}$, $(\hat{\mathcal{H}}, \tau_\Phi, d_\Phi)$ is a completely regular topometric
space. -/
theorem isCompletelyRegularTopometric_tauPhi_frameQuotientDist {𝕜 : Type*} {H : Type*} {ι : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Nonempty ι]
    {Φ : ι → H} {M : ℝ} (hM : ∀ i : ι, ‖Φ i‖ ≤ M) (hPR : DoesPhaseRetrieval 𝕜 Φ) :
    IsCompletelyRegularTopometric (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ)
      (frameQuotientMetricSpace hM hPR).toPseudoMetricSpace := by
  let τ := tauPhi 𝕜 Φ
  let msp := frameQuotientMetricSpace hM hPR
  let CL1 := {f : PhaseQuotient 𝕜 H → ℝ |
    @Continuous (PhaseQuotient 𝕜 H) ℝ τ inferInstance f ∧
    @LipschitzWith (PhaseQuotient 𝕜 H) ℝ msp.toPseudoEMetricSpace inferInstance 1 f}
  have hρ_mem : ∀ j : ι, phaseModulus (𝕜 := 𝕜) (Φ j) ∈ CL1 := fun j ↦ by
    refine ⟨(@continuous_iff_le_induced _ _ (t₁ := τ) (t₂ := inferInstance) _).mpr
      (iInf_le _ j), ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_phaseModulus_sub_le_frameQuotientDist hM p q j
  have : Nonempty CL1 :=
    ⟨⟨phaseModulus (𝕜 := 𝕜) (Φ (Classical.arbitrary ι)), hρ_mem _⟩⟩
  refine ⟨isTopometricSpace_tauPhi_frameQuotientDist hM hPR, fun _ hf ↦ hf, ?_, ?_⟩
  · -- Separation of points and closed sets via `Filter.iInf_sets_induct`
    intro F hF p₀ hp₀
    have hopen : @IsOpen (PhaseQuotient 𝕜 H) τ Fᶜ := (@isOpen_compl_iff _ F τ).mpr hF
    have hnhds : Fᶜ ∈ @nhds (PhaseQuotient 𝕜 H) τ p₀ :=
      @IsOpen.mem_nhds _ τ p₀ Fᶜ hopen hp₀
    change Fᶜ ∈ @nhds (PhaseQuotient 𝕜 H)
      (⨅ j : ι, TopologicalSpace.induced (phaseModulus (𝕜 := 𝕜) (Φ j)) inferInstance) p₀ at hnhds
    rw [nhds_iInf] at hnhds
    simp_rw [nhds_induced] at hnhds
    suffices h_ind : ∀ S : Set (PhaseQuotient 𝕜 H),
        S ∈ ⨅ j : ι, Filter.comap (phaseModulus (𝕜 := 𝕜) (Φ j))
          (nhds (phaseModulus (𝕜 := 𝕜) (Φ j) p₀)) →
        ∃ g ∈ CL1, 0 < g p₀ ∧ (∀ q : PhaseQuotient 𝕜 H, 0 ≤ g q) ∧
          (∀ q ∉ S, g q = 0) by
      obtain ⟨g, hg_mem, hgp₀, _, hg_compl⟩ := h_ind Fᶜ hnhds
      have hg_F : ∀ q ∈ F, g q = 0 := fun q hqF ↦ hg_compl q (not_not.mpr hqF)
      exact ⟨g, hg_mem, ⟨0, hg_F⟩, fun q hqF ↦ by rw [hg_F q hqF]; exact hgp₀.ne'⟩
    intro S hS
    refine Filter.iInf_sets_induct hS ?_ ?_
    · refine ⟨fun _ ↦ 1, ⟨@continuous_const _ _ τ _ 1, (LipschitzWith.const 1).weaken zero_le_one⟩,
        zero_lt_one, fun _ ↦ zero_le_one, fun q hq ↦ absurd (Set.mem_univ q) hq⟩
    · rintro j s₁ S₂ hs₁ ⟨g₂, hg₂_mem, hg₂p₀, hg₂_nonneg, hg₂_compl⟩
      rw [Filter.mem_comap] at hs₁
      obtain ⟨V, hV, hV_sub⟩ := hs₁
      obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hV
      let a_fn : PhaseQuotient 𝕜 H → ℝ := fun q ↦
        |phaseModulus (𝕜 := 𝕜) (Φ j) q - phaseModulus (𝕜 := 𝕜) (Φ j) p₀|
      let g₁ : PhaseQuotient 𝕜 H → ℝ := fun q ↦ max 0 (ε - a_fn q)
      have hg₁_mem : g₁ ∈ CL1 := by
        refine ⟨continuous_const.max
          (continuous_const.sub (continuous_abs.comp ((hρ_mem j).1.sub continuous_const))), ?_⟩
        rw [lipschitzWith_iff_dist_le_mul]
        intro p q
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        dsimp only [g₁]
        have ha_diff : |a_fn p - a_fn q| ≤
            |phaseModulus (𝕜 := 𝕜) (Φ j) p - phaseModulus (𝕜 := 𝕜) (Φ j) q| := by
          have h1 := abs_abs_sub_abs_le_abs_sub
            (phaseModulus (𝕜 := 𝕜) (Φ j) p - phaseModulus (𝕜 := 𝕜) (Φ j) p₀)
            (phaseModulus (𝕜 := 𝕜) (Φ j) q - phaseModulus (𝕜 := 𝕜) (Φ j) p₀)
          rwa [sub_sub_sub_cancel_right] at h1
        have hmax : |max (0 : ℝ) (ε - a_fn p) - max (0 : ℝ) (ε - a_fn q)| ≤ |a_fn p - a_fn q| := by
          obtain ⟨hlo, hhi⟩ := abs_le.mp (le_rfl : |a_fn p - a_fn q| ≤ |a_fn p - a_fn q|)
          have habs0 : 0 ≤ |a_fn p - a_fn q| := abs_nonneg _
          rw [abs_le]
          rcases le_total (0 : ℝ) (ε - a_fn p) with hp | hp <;>
            rcases le_total (0 : ℝ) (ε - a_fn q) with hq | hq <;>
            simp only [max_eq_left, max_eq_right, hp, hq] <;>
            constructor <;> linarith
        exact hmax.trans (ha_diff.trans (abs_phaseModulus_sub_le_frameQuotientDist hM p q j))
      have hg₁p₀ : g₁ p₀ = ε := by simp [g₁, a_fn, hε_pos.le]
      have hg₁_nonneg : ∀ q, 0 ≤ g₁ q := fun _ ↦ le_max_left _ _
      have hg₁_compl : ∀ q ∉ s₁, g₁ q = 0 := by
        intro q hqs₁
        apply max_eq_left
        rw [sub_nonpos]
        by_contra! hlt
        apply hqs₁
        apply hV_sub
        apply hball_sub
        rw [Metric.mem_ball, Real.dist_eq]
        exact hlt
      let g : PhaseQuotient 𝕜 H → ℝ := fun q ↦ min (g₁ q) (g₂ q)
      have hg_mem : g ∈ CL1 := by
        refine ⟨hg₁_mem.1.min hg₂_mem.1, ?_⟩
        rw [lipschitzWith_iff_dist_le_mul]
        intro p q
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        dsimp only [g]
        have h1 := lipschitzWith_iff_dist_le_mul.mp hg₁_mem.2 p q
        have h2 := lipschitzWith_iff_dist_le_mul.mp hg₂_mem.2 p q
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
        rcases le_total (g₁ p) (g₂ p) with hp | hp <;>
          rcases le_total (g₁ q) (g₂ q) with hq | hq <;>
          simp only [min_eq_left, min_eq_right, hp, hq]
        · exact h1
        · rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        · rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        · exact h2
      refine ⟨g, hg_mem, lt_min (hg₁p₀ ▸ hε_pos) hg₂p₀,
        fun q ↦ le_min (hg₁_nonneg q) (hg₂_nonneg q), fun q hq ↦ ?_⟩
      dsimp only [g]
      rw [Set.mem_inter_iff, not_and_or] at hq
      rcases hq with hq1 | hq2
      · rw [hg₁_compl q hq1]
        exact min_eq_left (hg₂_nonneg q)
      · rw [hg₂_compl q hq2]
        exact min_eq_right (hg₁_nonneg q)
  · -- `d_Φ(p, q) = sup_{f ∈ C_{L(1)}} |f(p) - f(q)|`
    intro p q
    have hbdd : BddAbove (Set.range fun f : CL1 ↦ |f.1 p - f.1 q|) := by
      refine ⟨frameQuotientDist Φ p q, ?_⟩
      rintro _ ⟨f, rfl⟩
      have hlip := lipschitzWith_iff_dist_le_mul.mp f.2.2 p q
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      exact hlip
    refine ⟨hbdd, le_antisymm ?_ ?_⟩
    · change frameQuotientDist Φ p q ≤ ⨆ f : CL1, |f.1 p - f.1 q|
      rw [frameQuotientDist_eq_iSup_phaseModulus]
      refine ciSup_le fun j ↦ ?_
      exact le_ciSup hbdd ⟨phaseModulus (𝕜 := 𝕜) (Φ j), hρ_mem j⟩
    · refine ciSup_le fun f ↦ ?_
      have hlip := lipschitzWith_iff_dist_le_mul.mp f.2.2 p q
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      exact hlip

private theorem lp_fin_two_norm_sq {m : ℕ} (z : lp (fun _ : Fin m ↦ ℝ) 2) :
    ‖z‖ ^ 2 = ∑ j : Fin m, (z j) ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) z
  rw [h2, tsum_fintype] at hr
  simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using hr

/-- Proposition 4.17 (lower Lipschitz bound $1$): for any Bessel sequence
$\Phi = \{\phi_j\}_{j \in I_m}$ indexed by `Fin m`,
$d_\Phi(\hat{x}, \hat{y}) \le \|\hat{\alpha}_\Phi(\hat{x}) - \hat{\alpha}_\Phi(\hat{y})\|$. -/
theorem frameQuotientDist_le_norm_quotientPhaseMap {𝕜 : Type*} {H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {m : ℕ} {Φ : Fin m → H} {B : ℝ} (hB : IsBesselSequence 𝕜 Φ B)
    (p q : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p q ≤ ‖quotientPhaseMap hB p - quotientPhaseMap hB q‖ := by
  by_cases hm : m = 0
  · subst hm
    refine Quotient.inductionOn₂ p q fun x y ↦ ?_
    change frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y) ≤
      ‖quotientPhaseMap hB (phaseMk (𝕜 := 𝕜) x) - quotientPhaseMap hB (phaseMk (𝕜 := 𝕜) y)‖
    rw [frameQuotientDist_eq_iSup_abs_sub]
    exact le_trans (by simp) (norm_nonneg _)
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    refine Quotient.inductionOn₂ p q fun x y ↦ ?_
    change frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y) ≤
      ‖quotientPhaseMap hB (phaseMk (𝕜 := 𝕜) x) - quotientPhaseMap hB (phaseMk (𝕜 := 𝕜) y)‖
    rw [frameQuotientDist_eq_iSup_abs_sub]
    refine ciSup_le fun j ↦ ?_
    simp only [quotientPhaseMap_mk hB x, quotientPhaseMap_mk hB y]
    have hsq : |‖⟪x, Φ j⟫_𝕜‖ - ‖⟪y, Φ j⟫_𝕜‖| ^ 2 ≤
        ‖phaseMap hB x - phaseMap hB y‖ ^ 2 := by
      rw [lp_fin_two_norm_sq]
      have hterm : |‖⟪x, Φ j⟫_𝕜‖ - ‖⟪y, Φ j⟫_𝕜‖| ^ 2 =
          ((phaseMap hB x - phaseMap hB y) j) ^ 2 := by
        simp [phaseMap_apply]
      rw [hterm]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- Proposition 4.17 (upper Lipschitz bound $\sqrt{m}$): for any Bessel sequence
$\Phi = \{\phi_j\}_{j \in I_m}$ indexed by `Fin m`,
$\|\hat{\alpha}_\Phi(\hat{x}) - \hat{\alpha}_\Phi(\hat{y})\| \le
\sqrt{m} \, d_\Phi(\hat{x}, \hat{y})$. -/
theorem norm_quotientPhaseMap_le_sqrt_mul_frameQuotientDist {𝕜 : Type*} {H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {m : ℕ} {Φ : Fin m → H} {B : ℝ} (hB : IsBesselSequence 𝕜 Φ B)
    (p q : PhaseQuotient 𝕜 H) :
    ‖quotientPhaseMap hB p - quotientPhaseMap hB q‖ ≤ Real.sqrt m * frameQuotientDist Φ p q := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change ‖quotientPhaseMap hB (phaseMk (𝕜 := 𝕜) x) -
      quotientPhaseMap hB (phaseMk (𝕜 := 𝕜) y)‖ ≤
    Real.sqrt m * frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y)
  have hsq : ‖quotientPhaseMap hB (phaseMk (𝕜 := 𝕜) x) -
      quotientPhaseMap hB (phaseMk (𝕜 := 𝕜) y)‖ ^ 2 ≤
      (Real.sqrt m * frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
      quotientPhaseMap_mk hB x, quotientPhaseMap_mk hB y, lp_fin_two_norm_sq]
    have hterm : ∀ j : Fin m, ((phaseMap hB x - phaseMap hB y) j) ^ 2 ≤
        frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y) ^ 2 := fun j ↦ by
      have habs : |(phaseMap hB x - phaseMap hB y) j| ≤
          frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y) := by
        simpa [lp.coeFn_sub, phaseMap_apply, phaseModulus_mk] using
          abs_phaseModulus_sub_le_frameQuotientDist hB.norm_le_sqrt
            (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y) j
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _)
        (frameQuotientDist_nonneg Φ _ _)).mpr habs
    calc ∑ j : Fin m, ((phaseMap hB x - phaseMap hB y) j) ^ 2
        ≤ ∑ _ : Fin m, frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (m : ℝ) * frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk (𝕜 := 𝕜) y) ^ 2 := by
          simp
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (frameQuotientDist_nonneg Φ _ _))).mp hsq

/-- Proposition 4.17: For a finite frame $\Phi = \{\phi_j\}_{j \in I_m}$ on $\mathcal{H}$, the
phaseless quotient map $\hat{\alpha}_\Phi : (\hat{\mathcal{H}}, d_\Phi) \to \ell^2(I_m)$ is
bi-Lipschitz with lower and upper Lipschitz bounds $1$ and $\sqrt{m}$. -/
theorem quotientPhaseMap_biLipschitz_frameQuotientDist {𝕜 : Type*} {H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {m : ℕ} {Φ : Fin m → H} {A B : ℝ} (hframe : IsFrame 𝕜 Φ A B)
    (p q : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p q ≤
        ‖quotientPhaseMap hframe.toIsBesselSequence p -
          quotientPhaseMap hframe.toIsBesselSequence q‖ ∧
      ‖quotientPhaseMap hframe.toIsBesselSequence p -
          quotientPhaseMap hframe.toIsBesselSequence q‖ ≤
        Real.sqrt m * frameQuotientDist Φ p q :=
  ⟨frameQuotientDist_le_norm_quotientPhaseMap hframe.toIsBesselSequence p q,
   norm_quotientPhaseMap_le_sqrt_mul_frameQuotientDist hframe.toIsBesselSequence p q⟩

end TopometricSpaces

end Papers.arxiv_2408_05317
