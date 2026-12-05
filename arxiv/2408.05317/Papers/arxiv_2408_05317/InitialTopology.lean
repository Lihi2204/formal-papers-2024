module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Arabyani Neyshaburi, Ali Akbar
   Arefijamaal, Ghadir Sadeghi, "Topological structure of projective Hilbert spaces associated
   with phase retrieval vectors", arXiv:2408.05317, https://arxiv.org/abs/2408.05317. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05317.MetricCompleteness
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Initial Topologies on the Projective Phase Quotient

This module formalizes Section 4 (through Corollary 4.2) of Arabyani Neyshaburi, Arefijamaal,
and Sadeghi (`arXiv:2408.05317`):

- The initial topology $\tau_\Phi$ induced by $\{\rho_{\phi_i}\}_{i \in I}$, the weak-type
  initial topology $\tau_w$ induced by $\{\rho_y\}_{y \in \mathcal{H}}$, and the quotient norm
  topology $\tau_\pi$ on $\hat{\mathcal{H}}$, satisfying
  $\tau_\Phi \subseteq \tau_w \subseteq \tau_\pi$ (written `tauPi ≤ tauW ≤ tauPhi` in Lean's
  finer-is-smaller `TopologicalSpace` lattice order).
- Proposition 4.1: $\Phi$ does phase retrieval if and only if
  $(\hat{\mathcal{H}}, \tau_\Phi)$ is Hausdorff.
- Lemma 4.1: characterization of sequence convergence in $\tau_w$ and
  $\tau_\Phi$.
- Lemma 4.2, Eq. `(4.1)`, and Corollary 4.1: comparison
  $\tau_\Phi \subseteq \tau_{d_\Phi} \subseteq \tau_D = \tau_\pi$, with equality
  $\tau_\Phi = \tau_{d_\Phi}$ in finite dimensions.
- Proposition 4.2: $\tau_w$ coincides with the weak quotient topology induced
  by $\pi : (\mathcal{H}, w) \to \hat{\mathcal{H}}$.
- Non-compactness and non-discreteness of $(\hat{\mathcal{H}}, \tau_\Phi)$ on nontrivial Hilbert
  spaces.
- Example 4.3: $\Phi = \{e_i + e_j\}_{i < j}$ in $\ell^2(\mathbb{N}, \mathbb{R})$
  shows $\tau_\Phi$ can be strictly weaker than both $\tau_w$ and $\tau_{d_\Phi}$.
- Corollary 4.2: Urysohn metrizability of $(\hat{\mathcal{H}}, \tau_\Phi)$ for countable phase
  retrieval families $\Phi$.

## Main declarations

- `tauPhi`, `tauW`, `tauPi`, `tauW_le_tauPhi`, `tauPi_le_tauW`, `tauPi_le_tauPhi`.
- `t2Space_tauPhi_iff_doesPhaseRetrieval`, `t2Space_tauW` (Proposition 4.1).
- `tendsto_tauW_iff`, `tendsto_tauPhi_iff` (Lemma 4.1).
- `tauDPhi_le_tauPhi`, `tauD_le_tauDPhi`, `tauD_eq_tauPi` (Lemma 4.2 & Eq. `(4.1)`).
- `tauPhi_eq_tauDPhi_of_finiteDimensional` (Corollary 4.1).
- `weakQuotientTopology`, `tauW_eq_weakQuotientTopology` (Proposition 4.2).
- `not_compactSpace_tauPhi`, `not_discreteTopology_tauPi`, `not_discreteTopology_tauPhi`.
- `pairSumFamily`, `pairSumFamily_doesPhaseRetrieval`, `pairSumFamily_tendsto_tauPhi`,
  `pairSumFamily_not_tendsto_tauW`, `pairSumFamily_dist_tendsto_atTop` (Example 4.3).
- `metrizableSpace_tauPhi` (Corollary 4.2).

## Source correspondence

- Proposition 4.1: `t2Space_tauPhi_iff_doesPhaseRetrieval`.
- Lemma 4.1: `tendsto_tauW_iff`, `tendsto_tauPhi_iff`.
- Lemma 4.2 and Eq. `(4.1)`: `tauDPhi_le_tauPhi`, `tauD_eq_tauPi`.
- Corollary 4.1: `tauPhi_eq_tauDPhi_of_finiteDimensional`.
- Proposition 4.2: `tauW_eq_weakQuotientTopology`.
- Example 4.3: `pairSumFamily`, `pairSumFamily_doesPhaseRetrieval`,
  `pairSumFamily_tendsto_tauPhi`, `pairSumFamily_not_tendsto_tauW`,
  `pairSumFamily_dist_tendsto_atTop`.
- Corollary 4.2: `metrizableSpace_tauPhi`.
-/

@[expose] public section

open Filter Function Set Submodule Topology
open scoped ENNReal InnerProductSpace lp RealInnerProductSpace

namespace Papers.arxiv_2408_05317

open scoped Papers.arxiv_2408_05317

/-! ### Topologies $\tau_\Phi$, $\tau_w$, and $\tau_\pi$ on $\hat{\mathcal{H}}$ -/

section InitialTopologies

variable (𝕜 : Type*) {H : Type*} {ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- The initial topology $\tau_\Phi$ on $\hat{\mathcal{H}}$ induced by the family of modulus
maps $\{\rho_{\phi_i}\}_{i \in I}$, where $\rho_{\phi_i}(\hat{x}) = |\langle x, \phi_i \rangle|$.
-/
@[instance_reducible]
def tauPhi (Φ : ι → H) : TopologicalSpace (PhaseQuotient 𝕜 H) :=
  ⨅ i : ι, TopologicalSpace.induced (phaseModulus (Φ i)) inferInstance

variable (H)

/-- The weak-type initial topology $\tau_w$ on $\hat{\mathcal{H}}$ induced by
$\{\rho_y\}_{y \in H}$. -/
@[instance_reducible]
def tauW : TopologicalSpace (PhaseQuotient 𝕜 H) :=
  ⨅ y : H, TopologicalSpace.induced (phaseModulus y) inferInstance

/-- The quotient norm topology $\tau_\pi$ on $\hat{\mathcal{H}}$ induced by
$\pi : \mathcal{H} \to \hat{\mathcal{H}}$. -/
@[instance_reducible]
def tauPi : TopologicalSpace (PhaseQuotient 𝕜 H) :=
  instTopologicalSpaceQuotient

theorem tauW_def :
    tauW 𝕜 H = ⨅ y : H, TopologicalSpace.induced (phaseModulus y) inferInstance := rfl

theorem tauPi_def :
    tauPi 𝕜 H = instTopologicalSpaceQuotient := rfl

variable {𝕜 H}

theorem tauW_le_tauPhi (Φ : ι → H) : tauW 𝕜 H ≤ tauPhi 𝕜 Φ := by
  unfold tauW tauPhi
  exact le_iInf fun i ↦ @iInf_le (TopologicalSpace (PhaseQuotient 𝕜 H)) H _
    (fun y : H ↦ TopologicalSpace.induced (phaseModulus (𝕜 := 𝕜) y) inferInstance) (Φ i)

theorem continuous_phaseModulus_tauPi (y : H) :
    @Continuous (PhaseQuotient 𝕜 H) ℝ (tauPi 𝕜 H) inferInstance (phaseModulus y) := by
  unfold tauPi
  rw [continuous_coinduced_dom]
  change Continuous fun x : H ↦ ‖⟪x, y⟫_𝕜‖
  exact (continuous_id.inner continuous_const).norm

theorem tauPi_le_tauW : tauPi 𝕜 H ≤ tauW 𝕜 H := by
  unfold tauW
  exact le_iInf fun y ↦ (continuous_phaseModulus_tauPi (𝕜 := 𝕜) y).le_induced

theorem tauPi_le_tauPhi (Φ : ι → H) : tauPi 𝕜 H ≤ tauPhi 𝕜 Φ :=
  (tauPi_le_tauW (𝕜 := 𝕜) (H := H)).trans (tauW_le_tauPhi Φ)

/-! ### Proposition 4.1: Hausdorffness of $\tau_\Phi$ iff phase retrieval -/

/-- Proposition 4.1: $\Phi = \{\phi_i\}_{i \in I}$ does phase retrieval in
$\mathcal{H}$ if and only if $(\hat{\mathcal{H}}, \tau_\Phi)$ is Hausdorff. -/
theorem t2Space_tauPhi_iff_doesPhaseRetrieval (Φ : ι → H) :
    DoesPhaseRetrieval 𝕜 Φ ↔ @T2Space (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) := by
  constructor
  · intro hPR
    let : TopologicalSpace (PhaseQuotient 𝕜 H) := tauPhi 𝕜 Φ
    refine ⟨fun p q hpq ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : ι, phaseModulus (Φ i) p ≠ phaseModulus (Φ i) q := by
      by_contra! hall
      revert hpq hall
      refine Quotient.inductionOn₂ p q fun x y hpq hall ↦ ?_
      exact hpq ((doesPhaseRetrieval_iff_phaseMk_eq (𝕜 := 𝕜) Φ).mp hPR x y hall)
    have hcont : @Continuous (PhaseQuotient 𝕜 H) ℝ (tauPhi 𝕜 Φ) inferInstance
        (phaseModulus (Φ i)) :=
      continuous_iff_le_induced.mpr (iInf_le _ i)
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hi
    exact ⟨phaseModulus (Φ i) ⁻¹' U, phaseModulus (Φ i) ⁻¹' V,
      hcont.isOpen_preimage U hU, hcont.isOpen_preimage V hV, hpU, hqV,
      hUV.preimage (phaseModulus (Φ i))⟩
  · intro hT2
    rw [doesPhaseRetrieval_iff_phaseMk_eq]
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ :=
      @t2_separation _ (tauPhi 𝕜 Φ) hT2 (phaseMk (𝕜 := 𝕜) x) (phaseMk y) hne
    have htop_eq :
        @nhds (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) (phaseMk (𝕜 := 𝕜) x) =
          @nhds (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) (phaseMk y) := by
      rw [tauPhi, nhds_iInf, nhds_iInf]
      congr 1 with i
      rw [nhds_induced (phaseModulus (𝕜 := 𝕜) (Φ i)),
        nhds_induced (phaseModulus (𝕜 := 𝕜) (Φ i)), hxy i]
    have hpV : phaseMk (𝕜 := 𝕜) x ∈ V := by
      have hmem : V ∈ @nhds (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) (phaseMk y) :=
        @IsOpen.mem_nhds _ (tauPhi 𝕜 Φ) (phaseMk y) V hV hqV
      rw [← htop_eq] at hmem
      exact @mem_of_mem_nhds _ (tauPhi 𝕜 Φ) _ _ hmem
    exact Set.disjoint_left.mp hUV hpU hpV

theorem t2Space_tauW : @T2Space (PhaseQuotient 𝕜 H) (tauW 𝕜 H) := by
  refine (t2Space_tauPhi_iff_doesPhaseRetrieval (𝕜 := 𝕜) (id : H → H)).mp ?_
  intro x y hxy
  have hxx : ‖⟪x, x⟫_𝕜‖ = ‖⟪y, x⟫_𝕜‖ := hxy x
  have hyy : ‖⟪x, y⟫_𝕜‖ = ‖⟪y, y⟫_𝕜‖ := hxy y
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x)] at hxx
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg y)] at hyy
  have hnorm_eq : ‖x‖ = ‖y‖ := by
    have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [hxx, ← hyy, ← inner_conj_symm, RCLike.norm_conj]
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hD0 : buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) = 0 := by
    rw [buresWassersteinDist_eq_sqrt, hnorm_eq, hyy]
    have : ‖y‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖y‖ ^ 2 = 0 := by ring
    rw [this, Real.sqrt_zero]
  obtain ⟨c, hc1, hc2⟩ := phaseMk_eq_iff.mp (eq_of_buresWassersteinDist_eq_zero hD0)
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc1]; exact one_ne_zero)
  exact ⟨c⁻¹, by simp [hc1], by rw [← hc2, inv_smul_smul₀ hc_ne]⟩

/-! ### Lemma 4.1: Convergence in $\tau_w$ and $\tau_\Phi$ -/

/-- Lemma 4.1(i): $\hat{x}_n \to \hat{x}$ in $\tau_w$ if and only if
$|\langle x_n, y \rangle| \to |\langle x, y \rangle|$ for all $y \in \mathcal{H}$. -/
theorem tendsto_tauW_iff {α : Type*} {l : Filter α} (x : α → H) (x₀ : H) :
    @Tendsto α (PhaseQuotient 𝕜 H) (fun n ↦ phaseMk (𝕜 := 𝕜) (x n)) l
        (@nhds _ (tauW 𝕜 H) (phaseMk x₀)) ↔
      ∀ y : H, Tendsto (fun n ↦ ‖⟪x n, y⟫_𝕜‖) l (nhds ‖⟪x₀, y⟫_𝕜‖) := by
  rw [tauW, nhds_iInf, tendsto_iInf]
  refine forall_congr' fun y ↦ ?_
  rw [nhds_induced, tendsto_comap_iff]
  rfl

/-- Lemma 4.1(ii): $\hat{x}_n \to \hat{x}$ in $\tau_\Phi$ if and only if
$|\langle x_n, \phi_i \rangle| \to |\langle x, \phi_i \rangle|$ for all $i \in I$. -/
theorem tendsto_tauPhi_iff {α : Type*} {l : Filter α} (Φ : ι → H) (x : α → H) (x₀ : H) :
    @Tendsto α (PhaseQuotient 𝕜 H) (fun n ↦ phaseMk (𝕜 := 𝕜) (x n)) l
        (@nhds _ (tauPhi 𝕜 Φ) (phaseMk x₀)) ↔
      ∀ i : ι, Tendsto (fun n ↦ ‖⟪x n, Φ i⟫_𝕜‖) l (nhds ‖⟪x₀, Φ i⟫_𝕜‖) := by
  rw [tauPhi, nhds_iInf, tendsto_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [nhds_induced, tendsto_comap_iff]
  rfl

/-! ### Lemma 4.2, Eq. `(4.1)`, and Corollary 4.1 -/

/-- Lemma 4.2: For any bounded family $\Phi$, the topology induced by the
pseudometric $d_\Phi$ is finer than $\tau_\Phi$. -/
theorem tauDPhi_le_tauPhi {Φ : ι → H} {M : ℝ} (hM : ∀ i : ι, ‖Φ i‖ ≤ M) :
    (frameQuotientPseudoMetricSpace hM).toUniformSpace.toTopologicalSpace ≤ tauPhi 𝕜 Φ := by
  let pmsp := frameQuotientPseudoMetricSpace (𝕜 := 𝕜) hM
  unfold tauPhi
  refine le_iInf fun i ↦ @Continuous.le_induced _ _ pmsp.toUniformSpace.toTopologicalSpace
    inferInstance (phaseModulus (Φ i)) ?_
  refine (@Metric.continuous_iff _ _ pmsp _ _).mpr fun p ε hε ↦ ⟨ε, hε, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_phaseModulus_sub_le_frameQuotientDist hM q p i).trans_lt hq

/-- Eq. `(4.1)`: $\tau_{d_\Phi} \subseteq \tau_D$ for any Bessel sequence $\Phi$. -/
theorem tauD_le_tauDPhi {Φ : ι → H} {B : ℝ} (hB : IsBesselSequence 𝕜 Φ B) :
    (buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)).toUniformSpace.toTopologicalSpace ≤
      (frameQuotientPseudoMetricSpace hB.norm_le_sqrt).toUniformSpace.toTopologicalSpace := by
  let pmsp := frameQuotientPseudoMetricSpace (𝕜 := 𝕜) hB.norm_le_sqrt
  let mspD := buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)
  rw [← @continuous_id_iff_le _
    (buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)).toUniformSpace.toTopologicalSpace
    (frameQuotientPseudoMetricSpace hB.norm_le_sqrt).toUniformSpace.toTopologicalSpace]
  refine (@Metric.continuous_iff _ _ mspD.toPseudoMetricSpace pmsp id).mpr fun p ε hε ↦ ?_
  have hdenom_pos : 0 < Real.sqrt B + 1 := by positivity
  refine ⟨ε / (Real.sqrt B + 1), div_pos hε hdenom_pos, fun q hq ↦ ?_⟩
  change frameQuotientDist Φ q p < ε
  calc frameQuotientDist Φ q p
      ≤ Real.sqrt B * buresWassersteinDist q p :=
        frameQuotientDist_le_sqrt_mul_buresWassersteinDist hB q p
    _ ≤ (Real.sqrt B + 1) * buresWassersteinDist q p := by
        gcongr
        · exact buresWassersteinDist_nonneg q p
        · linarith
    _ < (Real.sqrt B + 1) * (ε / (Real.sqrt B + 1)) := mul_lt_mul_of_pos_left hq hdenom_pos
    _ = ε := mul_div_cancel₀ _ hdenom_pos.ne'

/-- Eq. `(4.1)`: The Bures–Wasserstein metric topology $\tau_D$ coincides with the
quotient norm topology $\tau_\pi$ on $\hat{\mathcal{H}}$. -/
theorem tauD_eq_tauPi :
    (buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)).toUniformSpace.toTopologicalSpace =
      tauPi 𝕜 H := by
  let mspD := buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)
  apply le_antisymm
  · unfold tauPi
    intro U hU
    rw [isOpen_coinduced] at hU
    refine (@isOpen_iff_mem_nhds _ mspD.toUniformSpace.toTopologicalSpace U).mpr fun p hx ↦ ?_
    revert hx
    refine Quotient.inductionOn p fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    refine (@Metric.mem_nhds_iff _ mspD.toPseudoMetricSpace _ _).mpr ⟨ε, hε, ?_⟩
    rintro q hq
    revert hq
    refine Quotient.inductionOn q fun y hy ↦ ?_
    change buresWassersteinDist (phaseMk (𝕜 := 𝕜) y) (phaseMk x) < ε at hy
    obtain ⟨c, hc⟩ := exists_unitScalar_norm_sub_eq_buresWassersteinDist (𝕜 := 𝕜) y x
    have hc_ne : (c : 𝕜) ≠ 0 := norm_ne_zero_iff.mp (by rw [unitScalar_norm]; exact one_ne_zero)
    have hnorm : ‖((c⁻¹ : UnitScalar 𝕜) : 𝕜) • y - x‖ < ε := by
      have heq : ‖((c⁻¹ : UnitScalar 𝕜) : 𝕜) • y - x‖ = ‖y - (c : 𝕜) • x‖ := by
        calc ‖((c⁻¹ : UnitScalar 𝕜) : 𝕜) • y - x‖
            = ‖(c : 𝕜) • (((c⁻¹ : UnitScalar 𝕜) : 𝕜) • y - x)‖ := by
              rw [norm_smul, unitScalar_norm, one_mul]
          _ = ‖y - (c : 𝕜) • x‖ := by
              rw [smul_sub, smul_smul, unitScalar_coe_inv, mul_inv_cancel₀ hc_ne, one_smul]
      rw [heq, hc]
      exact hy
    have hmem : ((c⁻¹ : UnitScalar 𝕜) : 𝕜) • y ∈ phaseMk (𝕜 := 𝕜) ⁻¹' U :=
      hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hnorm))
    rw [Set.mem_preimage, ← unitScalar_smul_def, phaseMk_smul] at hmem
    exact hmem
  · unfold tauPi
    rw [← @continuous_id_iff_le _
      (instTopologicalSpaceQuotient : TopologicalSpace (PhaseQuotient 𝕜 H))
      (buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)).toUniformSpace.toTopologicalSpace,
      continuous_coinduced_dom]
    refine (@Metric.continuous_iff _ _ inferInstance mspD.toPseudoMetricSpace _).mpr
      fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy
    change buresWassersteinDist (phaseMk (𝕜 := 𝕜) y) (phaseMk x) < ε
    exact (buresWassersteinDist_le_norm_sub y x).trans_lt hy

/-- Corollary 4.1: For a finite-dimensional Hilbert space $\mathcal{H}_n$ and a phase retrieval
frame $\Phi = \{\phi_i\}_{i \in I_m}$, the topology induced by $d_\Phi$ coincides with
$\tau_\Phi$. -/
theorem tauPhi_eq_tauDPhi_of_finiteDimensional
    {m : ℕ} {Φ : Fin m → H} {A B : ℝ}
    (hframe : IsFrame 𝕜 Φ A B) :
    tauPhi 𝕜 Φ =
      (frameQuotientPseudoMetricSpace
        hframe.toIsBesselSequence.norm_le_sqrt).toUniformSpace.toTopologicalSpace := by
  let pmsp := frameQuotientPseudoMetricSpace (𝕜 := 𝕜) hframe.toIsBesselSequence.norm_le_sqrt
  refine le_antisymm ?_ (tauDPhi_le_tauPhi hframe.toIsBesselSequence.norm_le_sqrt)
  unfold tauPhi
  intro U hU
  rw [@isOpen_iff_mem_nhds _
    (⨅ i : Fin m, TopologicalSpace.induced (phaseModulus (Φ i)) inferInstance)]
  intro p hx
  rw [nhds_iInf]
  simp_rw [nhds_induced]
  revert hx
  refine Quotient.inductionOn p fun x hx ↦ ?_
  obtain ⟨ε, hε, hball⟩ := (@Metric.mem_nhds_iff _ pmsp _ _).mp
    (@IsOpen.mem_nhds _ pmsp.toUniformSpace.toTopologicalSpace (phaseMk x) U hU hx)
  by_cases hm0 : m = 0
  · subst hm0
    refine Filter.mem_of_superset Filter.univ_mem fun q _ ↦ hball ?_
    refine Quotient.inductionOn q fun y ↦ ?_
    change frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) y) (phaseMk x) < ε
    rw [frameQuotientDist_eq_iSup_abs_sub, Real.iSup_of_isEmpty]
    exact hε
  · let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let V : Set (PhaseQuotient 𝕜 H) :=
      ⋂ j : Fin m, phaseModulus (𝕜 := 𝕜) (Φ j) ⁻¹'
        Metric.ball (phaseModulus (𝕜 := 𝕜) (Φ j) (phaseMk x)) δ
    have hV_mem : V ∈ ⨅ j : Fin m, Filter.comap (phaseModulus (𝕜 := 𝕜) (Φ j))
        (nhds (phaseModulus (𝕜 := 𝕜) (Φ j) (phaseMk x))) := by
      refine Filter.iInter_mem.mpr fun j ↦ Filter.mem_iInf_of_mem j ?_
      exact ⟨Metric.ball (phaseModulus (𝕜 := 𝕜) (Φ j) (phaseMk x)) δ,
        Metric.ball_mem_nhds _ hδ, Subset.rfl⟩
    refine Filter.mem_of_superset hV_mem fun q hq ↦ hball ?_
    revert hq
    refine Quotient.inductionOn q fun y hy ↦ ?_
    change frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) y) (phaseMk x) < ε
    rw [frameQuotientDist_eq_iSup_abs_sub]
    have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max
      (fun j : Fin m ↦ |‖⟪y, Φ j⟫_𝕜‖ - ‖⟪x, Φ j⟫_𝕜‖|)
    refine (ciSup_le hj₀).trans_lt ?_
    have hj₀_mem := Set.mem_iInter.mp hy j₀
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hj₀_mem
    change |‖⟪y, Φ j₀⟫_𝕜‖ - ‖⟪x, Φ j₀⟫_𝕜‖| < δ at hj₀_mem
    dsimp only [δ] at hj₀_mem
    linarith

/-! ### Proposition 4.2: Weak quotient topology characterization of $\tau_w$ -/

variable (𝕜) (H)

/-- The quotient topology on $\hat{\mathcal{H}}$ induced by
$\pi : (\mathcal{H}, w) \to \hat{\mathcal{H}}$, where $(\mathcal{H}, w)$ is `WeakSpace 𝕜 H`. -/
@[instance_reducible]
noncomputable def weakQuotientTopology : TopologicalSpace (PhaseQuotient 𝕜 H) :=
  TopologicalSpace.coinduced
    (fun x : WeakSpace 𝕜 H ↦ phaseMk (𝕜 := 𝕜) ((toWeakSpace 𝕜 H).symm x)) inferInstance

variable {𝕜 H}

theorem weakQuotientTopology_le_tauW [CompleteSpace H] :
    weakQuotientTopology 𝕜 H ≤ tauW 𝕜 H := by
  unfold tauW weakQuotientTopology
  refine le_iInf fun y ↦ ?_
  rw [← @continuous_id_iff_le _
    (TopologicalSpace.coinduced
      (fun x : WeakSpace 𝕜 H ↦ phaseMk (𝕜 := 𝕜) ((toWeakSpace 𝕜 H).symm x)) inferInstance)
    (TopologicalSpace.induced (phaseModulus y) inferInstance),
    continuous_coinduced_dom, continuous_induced_rng]
  dsimp only [Function.comp_def, id_eq]
  simp_rw [phaseModulus_mk]
  have heq : (fun x : WeakSpace 𝕜 H ↦ ‖⟪(toWeakSpace 𝕜 H).symm x, y⟫_𝕜‖) =
      fun x : WeakSpace 𝕜 H ↦
        ‖(topDualPairing 𝕜 H).flip ((toWeakSpace 𝕜 H).symm x) (InnerProductSpace.toDual 𝕜 H y)‖ :=
    funext fun x ↦ by
      simp only [LinearMap.flip_apply, topDualPairing_apply, InnerProductSpace.toDual_apply_apply]
      rw [← inner_conj_symm, RCLike.norm_conj]
  rw [heq]
  exact continuous_norm.comp
    (WeakBilin.eval_continuous (topDualPairing 𝕜 H).flip (InnerProductSpace.toDual 𝕜 H y))

private lemma re_polarization_aux {r R δ ε : ℝ} {α β : 𝕜}
    (hR_pos : 0 < R) (hδ_pos : 0 < δ)
    (hδ1 : δ ≤ R / 2)
    (hδ2 : 2 * δ * (2 * R + 2 * ‖β‖ + δ) + 4 * δ * (‖β‖ + δ) ≤ R * (ε / 2))
    (hr_sub_R : |r - R| < δ)
    (hα_sub_β : |‖α‖ - ‖β‖| < δ)
    (hsum : |‖(r : 𝕜) + α‖ - ‖(R : 𝕜) + β‖| < δ) :
    |RCLike.re α - RCLike.re β| < ε / 2 := by
  have hr_ge : R / 2 ≤ r := by
    rw [abs_sub_lt_iff] at hr_sub_R
    linarith
  have hr_pos : 0 < r := by linarith
  have hα_le : ‖α‖ ≤ ‖β‖ + δ := by
    rw [abs_sub_lt_iff] at hα_sub_β
    linarith
  have hr_le : r ≤ R + δ := by
    rw [abs_sub_lt_iff] at hr_sub_R
    linarith
  have hre_β_le : |RCLike.re β| ≤ ‖β‖ + δ :=
    (RCLike.abs_re_le_norm β).trans (by linarith [abs_nonneg (RCLike.re β)])
  have hsq_id1 : ‖(r : 𝕜) + α‖ ^ 2 = r ^ 2 + 2 * r * RCLike.re α + ‖α‖ ^ 2 := by
    rw [@norm_add_sq 𝕜 𝕜 _ _ _ (r : 𝕜) α, RCLike.norm_ofReal, abs_of_pos hr_pos]
    have hre_r : RCLike.re ⟪(r : 𝕜), α⟫_𝕜 = r * RCLike.re α := by
      rw [RCLike.inner_apply, RCLike.conj_ofReal, mul_comm α (r : 𝕜), RCLike.re_ofReal_mul]
    rw [hre_r]
    ring
  have hsq_id2 : ‖(R : 𝕜) + β‖ ^ 2 = R ^ 2 + 2 * R * RCLike.re β + ‖β‖ ^ 2 := by
    rw [@norm_add_sq 𝕜 𝕜 _ _ _ (R : 𝕜) β, RCLike.norm_ofReal, abs_of_pos hR_pos]
    have hre_R : RCLike.re ⟪(R : 𝕜), β⟫_𝕜 = R * RCLike.re β := by
      rw [RCLike.inner_apply, RCLike.conj_ofReal, mul_comm β (R : 𝕜), RCLike.re_ofReal_mul]
    rw [hre_R]
    ring
  have hnorm_sum_le : ‖(r : 𝕜) + α‖ + ‖(R : 𝕜) + β‖ ≤ 2 * R + 2 * ‖β‖ + 2 * δ := by
    calc ‖(r : 𝕜) + α‖ + ‖(R : 𝕜) + β‖
        ≤ (‖(r : 𝕜)‖ + ‖α‖) + (‖(R : 𝕜)‖ + ‖β‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = r + ‖α‖ + R + ‖β‖ := by
          rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hr_pos, abs_of_pos hR_pos]
          ring
      _ ≤ 2 * R + 2 * ‖β‖ + 2 * δ := by linarith
  have hdiff_sq : |‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2| <
      δ * (2 * R + 2 * ‖β‖ + 2 * δ) := by
    have hfac : ‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2 =
        (‖(r : 𝕜) + α‖ - ‖(R : 𝕜) + β‖) * (‖(r : 𝕜) + α‖ + ‖(R : 𝕜) + β‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖(r : 𝕜) + α‖ + ‖(R : 𝕜) + β‖)]
    calc |‖(r : 𝕜) + α‖ - ‖(R : 𝕜) + β‖| * (‖(r : 𝕜) + α‖ + ‖(R : 𝕜) + β‖)
        ≤ |‖(r : 𝕜) + α‖ - ‖(R : 𝕜) + β‖| * (2 * R + 2 * ‖β‖ + 2 * δ) :=
          mul_le_mul_of_nonneg_left hnorm_sum_le (abs_nonneg _)
      _ < δ * (2 * R + 2 * ‖β‖ + 2 * δ) :=
          mul_lt_mul_of_pos_right hsum (by positivity)
  have h2R_re : R * |RCLike.re α - RCLike.re β| ≤ 2 * r * |RCLike.re α - RCLike.re β| := by
    nlinarith [abs_nonneg (RCLike.re α - RCLike.re β)]
  have h2r_eq : 2 * r * (RCLike.re α - RCLike.re β) =
      (‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2) - (r - R) * (r + R) -
        (‖α‖ - ‖β‖) * (‖α‖ + ‖β‖) - 2 * (r - R) * RCLike.re β := by
    calc 2 * r * (RCLike.re α - RCLike.re β)
        = (r ^ 2 + 2 * r * RCLike.re α + ‖α‖ ^ 2) - (R ^ 2 + 2 * R * RCLike.re β + ‖β‖ ^ 2) -
            (r - R) * (r + R) - (‖α‖ - ‖β‖) * (‖α‖ + ‖β‖) -
            2 * (r - R) * RCLike.re β := by ring
      _ = (‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2) - (r - R) * (r + R) -
            (‖α‖ - ‖β‖) * (‖α‖ + ‖β‖) - 2 * (r - R) * RCLike.re β := by
          rw [hsq_id1, hsq_id2]
  have habs_2r : 2 * r * |RCLike.re α - RCLike.re β| <
      δ * (2 * R + 2 * ‖β‖ + 2 * δ) + δ * (2 * R + δ) + δ * (2 * ‖β‖ + δ) +
        2 * δ * (‖β‖ + δ) := by
    have h1 : |2 * r * (RCLike.re α - RCLike.re β)| = 2 * r * |RCLike.re α - RCLike.re β| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hr_pos]
    rw [← h1, h2r_eq]
    calc |(‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2) - (r - R) * (r + R) -
            (‖α‖ - ‖β‖) * (‖α‖ + ‖β‖) - 2 * (r - R) * RCLike.re β|
        ≤ |‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2| + |(r - R) * (r + R)| +
            |(‖α‖ - ‖β‖) * (‖α‖ + ‖β‖)| + |2 * (r - R) * RCLike.re β| := by
          linarith [abs_sub ((‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2) - (r - R) * (r + R) -
              (‖α‖ - ‖β‖) * (‖α‖ + ‖β‖)) (2 * (r - R) * RCLike.re β),
            abs_sub ((‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2) - (r - R) * (r + R))
              ((‖α‖ - ‖β‖) * (‖α‖ + ‖β‖)),
            abs_sub (‖(r : 𝕜) + α‖ ^ 2 - ‖(R : 𝕜) + β‖ ^ 2) ((r - R) * (r + R))]
      _ < δ * (2 * R + 2 * ‖β‖ + 2 * δ) + δ * (2 * R + δ) + δ * (2 * ‖β‖ + δ) +
            2 * δ * (‖β‖ + δ) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
          have hrR : |r + R| ≤ 2 * R + δ := by
            rw [abs_of_pos (by positivity)]
            linarith
          have hαβ : |‖α‖ + ‖β‖| ≤ 2 * ‖β‖ + δ := by
            rw [abs_of_nonneg (by positivity)]
            linarith
          have hterm2 : |r - R| * |r + R| ≤ δ * (2 * R + δ) :=
            mul_le_mul hr_sub_R.le hrR (abs_nonneg _) hδ_pos.le
          have hterm3 : |‖α‖ - ‖β‖| * |‖α‖ + ‖β‖| ≤ δ * (2 * ‖β‖ + δ) :=
            mul_le_mul hα_sub_β.le hαβ (abs_nonneg _) hδ_pos.le
          have hterm4 : 2 * |r - R| * |RCLike.re β| ≤ 2 * δ * (‖β‖ + δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_sub_R.le (by positivity)) hre_β_le
              (abs_nonneg _) (by positivity)
          linarith
  have hring : δ * (2 * R + 2 * ‖β‖ + 2 * δ) + δ * (2 * R + δ) + δ * (2 * ‖β‖ + δ) +
      2 * δ * (‖β‖ + δ) ≤
      2 * δ * (2 * R + 2 * ‖β‖ + δ) + 4 * δ * (‖β‖ + δ) := by
    nlinarith [norm_nonneg β]
  have hfinal : R * |RCLike.re α - RCLike.re β| < R * (ε / 2) := by linarith
  exact lt_of_mul_lt_mul_left hfinal hR_pos.le

private lemma inner_polarization_bound {x y z : H} {δ ε : ℝ}
    (hx_ne : x ≠ 0) (hδ_pos : 0 < δ)
    (hδ1 : δ ≤ ‖x‖ ^ 2 / 2)
    (hδ2 : 2 * δ * (2 * ‖x‖ ^ 2 + 2 * ‖⟪x, y⟫_𝕜‖ + δ) +
        4 * δ * (‖⟪x, y⟫_𝕜‖ + δ) ≤ ‖x‖ ^ 2 * (ε / 2))
    (hx_close : |‖⟪z, x⟫_𝕜‖ - ‖x‖ ^ 2| < δ)
    (hy_close : |‖⟪z, y⟫_𝕜‖ - ‖⟪x, y⟫_𝕜‖| < δ)
    (hxy_close : |‖⟪z, x + y⟫_𝕜‖ - ‖⟪x, x + y⟫_𝕜‖| < δ)
    (hxiy_close : |‖⟪z, x + (RCLike.I : 𝕜) • y⟫_𝕜‖ -
        ‖⟪x, x + (RCLike.I : 𝕜) • y⟫_𝕜‖| < δ) :
    let c₀ : 𝕜 := ⟪z, x⟫_𝕜 / (‖⟪z, x⟫_𝕜‖ : 𝕜)
    ‖⟪c₀ • z, y⟫_𝕜 - ⟪x, y⟫_𝕜‖ < ε := by
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hnx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx_pos
  have hzx_pos : 0 < ‖⟪z, x⟫_𝕜‖ := by
    rw [abs_sub_lt_iff] at hx_close
    linarith
  have hzx_ne : (‖⟪z, x⟫_𝕜‖ : 𝕜) ≠ 0 := (RCLike.ofReal_ne_zero).mpr hzx_pos.ne'
  let c₀ : 𝕜 := ⟪z, x⟫_𝕜 / (‖⟪z, x⟫_𝕜‖ : 𝕜)
  have hc₀ : ‖c₀‖ = 1 := by
    dsimp only [c₀]
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hzx_pos, div_self hzx_pos.ne']
  let r : ℝ := ‖⟪z, x⟫_𝕜‖
  let R : ℝ := ‖x‖ ^ 2
  let α : 𝕜 := ⟪c₀ • z, y⟫_𝕜
  let β : 𝕜 := ⟪x, y⟫_𝕜
  have hwx : ⟪c₀ • z, x⟫_𝕜 = (r : 𝕜) := by
    rw [inner_smul_left]
    dsimp only [c₀, r]
    rw [map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul, div_eq_iff hzx_ne]
    norm_cast
    ring
  have hα_norm : ‖α‖ = ‖⟪z, y⟫_𝕜‖ := by
    dsimp only [α]
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hc₀, one_mul]
  have hα_sub_β : |‖α‖ - ‖β‖| < δ := by simpa only [hα_norm] using hy_close
  have hwxy_norm : ‖(r : 𝕜) + α‖ = ‖⟪z, x + y⟫_𝕜‖ := by
    have h1 : ⟪c₀ • z, x + y⟫_𝕜 = (r : 𝕜) + α := by rw [inner_add_right, hwx]
    rw [← h1, inner_smul_left, norm_mul, RCLike.norm_conj, hc₀, one_mul]
  have hxxy_norm : ‖(R : 𝕜) + β‖ = ‖⟪x, x + y⟫_𝕜‖ := by
    have h1 : ⟪x, x + y⟫_𝕜 = (R : 𝕜) + β := by
      rw [inner_add_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    rw [h1]
  have hsum1 : |‖(r : 𝕜) + α‖ - ‖(R : 𝕜) + β‖| < δ := by
    rw [hwxy_norm, hxxy_norm]
    exact hxy_close
  have hre_bound : |RCLike.re α - RCLike.re β| < ε / 2 :=
    re_polarization_aux hnx2_pos hδ_pos hδ1 hδ2 hx_close hα_sub_β hsum1
  have him_bound : |RCLike.im α - RCLike.im β| < ε / 2 := by
    by_cases hI : (RCLike.I : 𝕜) = 0
    · have him0 : ∀ w : 𝕜, RCLike.im w = 0 := fun w ↦ by
        rw [← RCLike.I_im w, hI, map_zero, mul_zero]
      rw [him0 α, him0 β, sub_self, abs_zero]
      have hR_pos : 0 < R * (ε / 2) := by
        have hpos1 : 0 < 2 * δ * (2 * R + 2 * ‖β‖ + δ) + 4 * δ * (‖β‖ + δ) := by positivity
        exact hpos1.trans_le hδ2
      exact pos_of_mul_pos_right hR_pos hnx2_pos.le
    · let α' : 𝕜 := (RCLike.I : 𝕜) * α
      let β' : 𝕜 := (RCLike.I : 𝕜) * β
      have hα'_re : RCLike.re α' = -RCLike.im α := by
        dsimp only [α']
        simp [RCLike.mul_re, RCLike.I_re]
      have hβ'_re : RCLike.re β' = -RCLike.im β := by
        dsimp only [β']
        simp [RCLike.mul_re, RCLike.I_re]
      have hα'_norm : ‖α'‖ = ‖α‖ := by
        dsimp only [α']; rw [norm_mul, RCLike.norm_I_of_ne_zero hI, one_mul]
      have hβ'_norm : ‖β'‖ = ‖β‖ := by
        dsimp only [β']; rw [norm_mul, RCLike.norm_I_of_ne_zero hI, one_mul]
      have hw_eq : ‖(r : 𝕜) + α'‖ = ‖⟪z, x + (RCLike.I : 𝕜) • y⟫_𝕜‖ := by
        have h1 : ⟪c₀ • z, x + (RCLike.I : 𝕜) • y⟫_𝕜 = (r : 𝕜) + α' := by
          rw [inner_add_right, inner_smul_right, hwx]
        rw [← h1, inner_smul_left, norm_mul, RCLike.norm_conj, hc₀, one_mul]
      have hx_eq : ‖(R : 𝕜) + β'‖ = ‖⟪x, x + (RCLike.I : 𝕜) • y⟫_𝕜‖ := by
        have h1 : ⟪x, x + (RCLike.I : 𝕜) • y⟫_𝕜 = (R : 𝕜) + β' := by
          rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
        rw [h1]
      have habs_im : |RCLike.im α - RCLike.im β| = |RCLike.re α' - RCLike.re β'| := by
        rw [hα'_re, hβ'_re, ← abs_neg]
        congr 1; ring
      rw [habs_im]
      have hsum2 : |‖(r : 𝕜) + α'‖ - ‖(R : 𝕜) + β'‖| < δ := by
        rw [hw_eq, hx_eq]
        exact hxiy_close
      exact re_polarization_aux hnx2_pos hδ_pos hδ1 (by simpa only [hβ'_norm] using hδ2)
        hx_close (by simpa only [hα'_norm, hβ'_norm] using hα_sub_β) hsum2
  have hnorm_le : ‖α - β‖ ≤ |RCLike.re α - RCLike.re β| + |RCLike.im α - RCLike.im β| := by
    have hsq : ‖α - β‖ ^ 2 ≤ (|RCLike.re α - RCLike.re β| + |RCLike.im α - RCLike.im β|) ^ 2 := by
      rw [RCLike.norm_sq_eq_def, map_sub, map_sub]
      nlinarith [sq_abs (RCLike.re α - RCLike.re β), sq_abs (RCLike.im α - RCLike.im β),
        abs_nonneg (RCLike.re α - RCLike.re β), abs_nonneg (RCLike.im α - RCLike.im β)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ‖c₀ • z |> fun w ↦ ⟪w, y⟫_𝕜 - ⟪x, y⟫_𝕜‖
      = ‖α - β‖ := rfl
    _ ≤ |RCLike.re α - RCLike.re β| + |RCLike.im α - RCLike.im β| := hnorm_le
    _ < ε / 2 + ε / 2 := add_lt_add hre_bound him_bound
    _ = ε := add_halves ε

/-- Proposition 4.2: For any Hilbert space $\mathcal{H}$, the topology
$\tau_w$ on $\hat{\mathcal{H}}$ coincides with the weak quotient topology induced by
$\pi : (\mathcal{H}, w) \to \hat{\mathcal{H}}$. -/
theorem tauW_eq_weakQuotientTopology [CompleteSpace H] :
    tauW 𝕜 H = weakQuotientTopology 𝕜 H := by
  refine le_antisymm ?_ (weakQuotientTopology_le_tauW (𝕜 := 𝕜) (H := H))
  unfold weakQuotientTopology tauW
  intro U hU
  rw [isOpen_coinduced] at hU
  rw [@isOpen_iff_mem_nhds _ (⨅ y : H, TopologicalSpace.induced (phaseModulus y) inferInstance)]
  intro p hx
  rw [nhds_iInf]
  simp_rw [nhds_induced]
  revert hx
  refine Quotient.inductionOn p fun x hx ↦ ?_
  let xw : WeakBilin (topDualPairing 𝕜 H).flip := toWeakSpace 𝕜 H x
  have hmem_nhds : (fun z : WeakBilin (topDualPairing 𝕜 H).flip ↦
      phaseMk (𝕜 := 𝕜) ((toWeakSpace 𝕜 H).symm z)) ⁻¹' U ∈
      @nhds (WeakBilin (topDualPairing 𝕜 H).flip)
        (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 H).flip) xw := hU.mem_nhds hx
  rw [nhds_induced, nhds_pi, Filter.mem_comap] at hmem_nhds
  obtain ⟨t, ht_pre, ht_sub⟩ := hmem_nhds
  rw [Filter.mem_pi] at ht_pre
  obtain ⟨I, hI_fin, U_l, hU_nhds, hpi_sub⟩ := ht_pre
  classical
  let F : Finset (StrongDual 𝕜 H) := hI_fin.toFinset
  have hex_eps : ∀ l ∈ F, ∃ ε > 0, Metric.ball (l x) ε ⊆ U_l l := fun l hl ↦ by
    have hmem_l : U_l l ∈ nhds (l x) := hU_nhds l
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hmem_l
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (l x) hV_mem
    exact ⟨ε, hε, hball.trans hV_sub⟩
  choose eps_l heps_l_pos hball_l using hex_eps
  let ε : ℝ := if hF : F.Nonempty then
    F.attach.inf' (Finset.attach_nonempty_iff.mpr hF) (fun l ↦ eps_l l.1 l.2) else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hF
    · exact (Finset.lt_inf'_iff _).mpr fun l _ ↦ heps_l_pos l.1 l.2
    · exact zero_lt_one
  let y_of : StrongDual 𝕜 H → H := fun l ↦ (InnerProductSpace.toDual 𝕜 H).symm l
  have hy_of_apply : ∀ (l : StrongDual 𝕜 H) (z : H), ⟪y_of l, z⟫_𝕜 = l z := fun l z ↦ by
    have h1 := congrFun
      (congrArg DFunLike.coe ((InnerProductSpace.toDual 𝕜 H).apply_symm_apply l)) z
    simp only [InnerProductSpace.toDual_apply_apply] at h1
    exact h1
  have hF_suff : ∀ z : H, (∀ l ∈ F, ‖⟪z, y_of l⟫_𝕜 - ⟪x, y_of l⟫_𝕜‖ < ε) →
      phaseMk (𝕜 := 𝕜) z ∈ U := by
    intro z hz
    apply ht_sub
    apply hpi_sub
    intro l hl_I
    have hl : l ∈ F := hI_fin.mem_toFinset.mpr hl_I
    apply hball_l l hl
    simp only [LinearMap.flip_apply, topDualPairing_apply]
    rw [Metric.mem_ball, dist_eq_norm, ← hy_of_apply, ← hy_of_apply, ← inner_sub_right,
      ← inner_conj_symm, RCLike.norm_conj, inner_sub_left]
    have hε_le : ε ≤ eps_l l hl := by
      dsimp only [ε]
      split_ifs with hF
      · exact Finset.inf'_le (fun u : {u // u ∈ F} ↦ eps_l u.1 u.2) (Finset.mem_attach F ⟨l, hl⟩)
      · exact absurd ⟨l, hl⟩ hF
    exact (hz l hl).trans_le hε_le
  by_cases hx0 : x = 0
  · subst hx0
    let V : Set (PhaseQuotient 𝕜 H) :=
      ⋂ l ∈ F, phaseModulus (y_of l) ⁻¹' Metric.ball 0 ε
    have hV_mem : V ∈ ⨅ y : H, Filter.comap (phaseModulus (𝕜 := 𝕜) y)
        (nhds (phaseModulus (𝕜 := 𝕜) y (phaseMk 0))) := by
      refine (Filter.biInter_finset_mem F).mpr fun l _ ↦ Filter.mem_iInf_of_mem (y_of l) ?_
      have h0 : phaseModulus (y_of l) (phaseMk (𝕜 := 𝕜) 0) = 0 := by
        rw [phaseModulus_mk, inner_zero_left, norm_zero]
      exact ⟨Metric.ball 0 ε, by rw [h0]; exact Metric.ball_mem_nhds 0 hε_pos, Subset.rfl⟩
    refine Filter.mem_of_superset hV_mem fun q hq ↦ ?_
    revert hq
    refine Quotient.inductionOn q fun z hz ↦ ?_
    apply hF_suff z
    intro l hl
    have hl_mem := Set.mem_iInter₂.mp hz l hl
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hl_mem
    change |‖⟪z, y_of l⟫_𝕜‖| < ε at hl_mem
    simpa only [abs_norm, inner_zero_left, sub_zero] using hl_mem
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx_pos
    let M_l : StrongDual 𝕜 H → ℝ := fun l ↦ ‖⟪x, y_of l⟫_𝕜‖
    let B_max : ℝ := if hF : F.Nonempty then F.sup' hF M_l else 0
    have hB_nonneg : 0 ≤ B_max := by
      dsimp only [B_max]
      split_ifs with hF
      · obtain ⟨l₀, hl₀⟩ := hF
        exact (norm_nonneg _).trans (Finset.le_sup' M_l hl₀)
      · exact le_rfl
    let C_denom : ℝ := 2 * (2 * ‖x‖ ^ 2 + 2 * B_max + 1) + 4 * (B_max + 1)
    have hC_pos : 0 < C_denom := by positivity
    let δ : ℝ := min 1 (min (‖x‖ ^ 2 / 2) ((‖x‖ ^ 2 * (ε / 2)) / C_denom))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hδ1 : δ ≤ ‖x‖ ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_div : δ ≤ (‖x‖ ^ 2 * (ε / 2)) / C_denom :=
      (min_le_right _ _).trans (min_le_right _ _)
    let Y_fin : Finset H :=
      insert x (F.biUnion fun l ↦ {y_of l, x + y_of l, x + (RCLike.I : 𝕜) • y_of l})
    let V : Set (PhaseQuotient 𝕜 H) :=
      ⋂ y ∈ Y_fin, phaseModulus (𝕜 := 𝕜) y ⁻¹'
        Metric.ball (phaseModulus (𝕜 := 𝕜) y (phaseMk x)) δ
    have hV_mem : V ∈ ⨅ y : H, Filter.comap (phaseModulus (𝕜 := 𝕜) y)
        (nhds (phaseModulus (𝕜 := 𝕜) y (phaseMk x))) := by
      refine (Filter.biInter_finset_mem Y_fin).mpr fun y _ ↦ Filter.mem_iInf_of_mem y ?_
      exact ⟨Metric.ball (phaseModulus (𝕜 := 𝕜) y (phaseMk x)) δ,
        Metric.ball_mem_nhds _ hδ_pos, Subset.rfl⟩
    refine Filter.mem_of_superset hV_mem fun q hq ↦ ?_
    revert hq
    refine Quotient.inductionOn q fun z hz ↦ ?_
    have hz_close : ∀ y ∈ Y_fin, |‖⟪z, y⟫_𝕜‖ - ‖⟪x, y⟫_𝕜‖| < δ := fun y hy ↦ by
      have hm := Set.mem_iInter₂.mp hz y hy
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hm
      change |‖⟪z, y⟫_𝕜‖ - ‖⟪x, y⟫_𝕜‖| < δ at hm
      exact hm
    have hx_close : |‖⟪z, x⟫_𝕜‖ - ‖x‖ ^ 2| < δ := by
      have h1 := hz_close x (Finset.mem_insert_self x _)
      rwa [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg x)] at h1
    have hzx_pos : 0 < ‖⟪z, x⟫_𝕜‖ := by
      rw [abs_sub_lt_iff] at hx_close
      linarith
    have hzx_ne : (‖⟪z, x⟫_𝕜‖ : 𝕜) ≠ 0 := (RCLike.ofReal_ne_zero).mpr hzx_pos.ne'
    let c_canon : 𝕜 := ⟪z, x⟫_𝕜 / (‖⟪z, x⟫_𝕜‖ : 𝕜)
    have hc_canon : ‖c_canon‖ = 1 := by
      dsimp only [c_canon]
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos hzx_pos, div_self hzx_pos.ne']
    let u_canon : UnitScalar 𝕜 := ⟨c_canon, mem_sphere_zero_iff_norm.mpr hc_canon⟩
    have hmem_U : phaseMk (𝕜 := 𝕜) ((u_canon : 𝕜) • z) ∈ U := by
      apply hF_suff
      intro l hl
      have hMl_le : ‖⟪x, y_of l⟫_𝕜‖ ≤ B_max := by
        dsimp only [B_max]
        split_ifs with hF
        · exact Finset.le_sup' M_l hl
        · exact absurd ⟨l, hl⟩ hF
      have hδ2 : 2 * δ * (2 * ‖x‖ ^ 2 + 2 * ‖⟪x, y_of l⟫_𝕜‖ + δ) +
          4 * δ * (‖⟪x, y_of l⟫_𝕜‖ + δ) ≤ ‖x‖ ^ 2 * (ε / 2) := by
        calc 2 * δ * (2 * ‖x‖ ^ 2 + 2 * ‖⟪x, y_of l⟫_𝕜‖ + δ) +
                4 * δ * (‖⟪x, y_of l⟫_𝕜‖ + δ)
            ≤ 2 * δ * (2 * ‖x‖ ^ 2 + 2 * B_max + 1) + 4 * δ * (B_max + 1) := by
              gcongr
          _ = δ * C_denom := by dsimp only [C_denom]; ring
          _ ≤ ((‖x‖ ^ 2 * (ε / 2)) / C_denom) * C_denom :=
              mul_le_mul_of_nonneg_right hδ_div hC_pos.le
          _ = ‖x‖ ^ 2 * (ε / 2) := div_mul_cancel₀ _ hC_pos.ne'
      exact inner_polarization_bound hx0 hδ_pos hδ1 hδ2 hx_close
        (hz_close (y_of l) (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨l, hl, by simp⟩)))
        (hz_close (x + y_of l) (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨l, hl, by simp⟩)))
        (hz_close (x + (RCLike.I : 𝕜) • y_of l) (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨l, hl, by simp⟩)))
    rwa [← unitScalar_smul_def, phaseMk_smul] at hmem_U

/-! ### Non-compactness and non-discreteness of $(\hat{\mathcal{H}}, \tau_\Phi)$ -/

/-- On any nontrivial Hilbert space $\mathcal{H}$, $(\hat{\mathcal{H}}, \tau_\Phi)$ is never
compact (provided $\Phi$ separates some nonzero vector from $0$, e.g., when $\Phi$ does phase
retrieval). -/
theorem not_compactSpace_tauPhi [Nontrivial H] (Φ : ι → H)
    (hPR : DoesPhaseRetrieval 𝕜 Φ) :
    ¬ @CompactSpace (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) := by
  intro hcomp
  let : TopologicalSpace (PhaseQuotient 𝕜 H) := tauPhi 𝕜 Φ
  obtain ⟨x, hx0⟩ := exists_ne (0 : H)
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, ⟪x, Φ i⟫_𝕜 ≠ 0 := by
    by_contra! hall
    have hsame : ∀ i : ι, ‖⟪x, Φ i⟫_𝕜‖ = ‖⟪(0 : H), Φ i⟫_𝕜‖ := fun i ↦ by
      simp [hall i]
    obtain ⟨c, _, hc⟩ := hPR x 0 hsame
    exact hx0 (by simpa using hc)
  have hpos : 0 < ‖⟪x, Φ i₀⟫_𝕜‖ := norm_pos_iff.mpr hi₀
  let U : ℕ → Set (PhaseQuotient 𝕜 H) := fun k ↦
    phaseModulus (𝕜 := 𝕜) (Φ i₀) ⁻¹' Set.Iio (k : ℝ)
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦
    (continuous_iff_le_induced.mpr (iInf_le _ i₀)).isOpen_preimage _ isOpen_Iio
  have hU_cover : (⋃ k : ℕ, U k) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true, U]
    exact exists_nat_gt (phaseModulus (𝕜 := 𝕜) (Φ i₀) p)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover.symm.subset
  let K : ℕ := s.sup id
  let t : ℝ := ((K : ℝ) + 1) / ‖⟪x, Φ i₀⟫_𝕜‖
  have ht_pos : 0 < t := by positivity
  let p : PhaseQuotient 𝕜 H := phaseMk (𝕜 := 𝕜) ((t : 𝕜) • x)
  obtain ⟨k, hk_s, hp_k⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
  simp only [Set.mem_preimage, Set.mem_Iio, phaseModulus_mk, inner_smul_left, norm_mul,
    RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos ht_pos, U, p] at hp_k
  have hcalc : t * ‖⟪x, Φ i₀⟫_𝕜‖ = (K : ℝ) + 1 := div_mul_cancel₀ _ hpos.ne'
  have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hk_s)
  linarith

/-- On any nontrivial Hilbert space $\mathcal{H}$, $(\hat{\mathcal{H}}, \tau_\pi)$ is not
discrete, and consequently $(\hat{\mathcal{H}}, \tau_\Phi)$ is not discrete either. -/
theorem not_discreteTopology_tauPi [Nontrivial H] :
    ¬ @DiscreteTopology (PhaseQuotient 𝕜 H) (tauPi 𝕜 H) := by
  intro hdisc
  let : TopologicalSpace (PhaseQuotient 𝕜 H) := tauPi 𝕜 H
  have hopen_zero : IsOpen ({phaseMk (𝕜 := 𝕜) 0} : Set (PhaseQuotient 𝕜 H)) :=
    isOpen_discrete _
  rw [isOpen_coinduced] at hopen_zero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_zero 0 (Set.mem_singleton _)
  obtain ⟨x, hx0⟩ := exists_ne (0 : H)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let r : ℝ := ε / (2 * ‖x‖)
  have hr_pos : 0 < r := by positivity
  let y : H := (r : 𝕜) • x
  have hy_norm : dist y 0 < ε := by
    rw [dist_zero_right]
    dsimp only [y]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    calc r * ‖x‖ = (ε / (2 * ‖x‖)) * ‖x‖ := rfl
      _ = ε / 2 := by field_simp [hnx.ne']
      _ < ε := half_lt_self hε
  have hy_eq : phaseMk (𝕜 := 𝕜) y = phaseMk 0 := Set.mem_singleton_iff.mp (hball hy_norm)
  obtain ⟨c, hc1, hc⟩ := phaseMk_eq_iff.mp hy_eq
  have hy0 : y = 0 := by
    rcases smul_eq_zero.mp hc with rfl | h
    · simp at hc1
    · exact h
  have : y ≠ 0 := smul_ne_zero ((RCLike.ofReal_ne_zero).mpr hr_pos.ne') hx0
  exact this hy0

theorem not_discreteTopology_tauPhi [Nontrivial H] (Φ : ι → H) :
    ¬ @DiscreteTopology (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) := by
  intro hdisc
  apply not_discreteTopology_tauPi (𝕜 := 𝕜) (H := H)
  refine (@discreteTopology_iff_isOpen_singleton _ (tauPi 𝕜 H)).mpr fun p ↦ ?_
  have hp : @IsOpen (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) {p} :=
    @isOpen_discrete _ (tauPhi 𝕜 Φ) hdisc {p}
  exact tauPi_le_tauPhi (𝕜 := 𝕜) Φ {p} hp

/-! ### Example 4.3: $\tau_\Phi$ strictly weaker than $\tau_w$
and $\tau_{d_\Phi}$ -/

/-- Index set $\{(i, j) \in \mathbb{N}^2 : i < j\}$ for Example 4.3. -/
abbrev PairIndex : Type := {p : ℕ × ℕ // p.1 < p.2}

/-- The phase retrieval family $\Phi = \{e_i + e_j\}_{i < j}$ in $\ell^2(\mathbb{N}, \mathbb{R})$
from Example 4.3. -/
noncomputable def pairSumFamily (p : PairIndex) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  stdBasisL2 ℝ p.1.1 + stdBasisL2 ℝ p.1.2

@[simp]
theorem pairSumFamily_apply (p : PairIndex) :
    pairSumFamily p = stdBasisL2 ℝ p.1.1 + stdBasisL2 ℝ p.1.2 := rfl

theorem norm_pairSumFamily_le (p : PairIndex) : ‖pairSumFamily p‖ ≤ 2 := by
  calc ‖pairSumFamily p‖
      ≤ ‖stdBasisL2 ℝ p.1.1‖ + ‖stdBasisL2 ℝ p.1.2‖ := norm_add_le _ _
    _ = 1 + 1 := by rw [norm_stdBasisL2, norm_stdBasisL2]
    _ = 2 := by norm_num

/-- Example 4.3: $\Phi = \{e_i + e_j\}_{i < j}$ does phase retrieval in
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem pairSumFamily_doesPhaseRetrieval : DoesPhaseRetrieval ℝ pairSumFamily := by
  intro x y hxy
  have hsq_pair : ∀ i j : ℕ, i < j → (x i + x j) ^ 2 = (y i + y j) ^ 2 := by
    intro i j hij
    have h1 := hxy ⟨(i, j), hij⟩
    simp only [pairSumFamily, inner_add_right, inner_stdBasisL2, Real.norm_eq_abs] at h1
    have h2 : |x i + x j| ^ 2 = |y i + y j| ^ 2 := congrArg (fun t : ℝ ↦ t ^ 2) h1
    simpa only [sq_abs] using h2
  have hx_tend : Tendsto (fun j : ℕ ↦ x j) atTop (nhds 0) := by
    have hsum : Summable (fun j : ℕ ↦ ‖x j‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
    have h0 := hsum.tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp h0)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by simp)
  have hy_tend : Tendsto (fun j : ℕ ↦ y j) atTop (nhds 0) := by
    have hsum : Summable (fun j : ℕ ↦ ‖y j‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y)
    have h0 := hsum.tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp h0)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by simp)
  have hsq_coord : ∀ i : ℕ, x i ^ 2 = y i ^ 2 := by
    intro i
    have hlim_x : Tendsto (fun j : ℕ ↦ (x i + x j) ^ 2) atTop (nhds (x i ^ 2)) := by
      have h1 : Tendsto (fun j : ℕ ↦ x i + x j) atTop (nhds (x i + 0)) :=
        tendsto_const_nhds.add hx_tend
      simpa using h1.pow 2
    have hlim_y : Tendsto (fun j : ℕ ↦ (y i + y j) ^ 2) atTop (nhds (y i ^ 2)) := by
      have h1 : Tendsto (fun j : ℕ ↦ y i + y j) atTop (nhds (y i + 0)) :=
        tendsto_const_nhds.add hy_tend
      simpa using h1.pow 2
    have hevent : (fun j : ℕ ↦ (x i + x j) ^ 2) =ᶠ[atTop] (fun j : ℕ ↦ (y i + y j) ^ 2) := by
      rw [Filter.EventuallyEq, eventually_atTop]
      exact ⟨i + 1, fun j hj ↦ hsq_pair i j (Nat.lt_of_succ_le hj)⟩
    exact tendsto_nhds_unique (hlim_x.congr' hevent) hlim_y
  have hprod_coord : ∀ i j : ℕ, x i * x j = y i * y j := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 := hsq_pair i j hij
      have hi := hsq_coord i
      have hj := hsq_coord j
      linarith [show (x i + x j) ^ 2 = x i ^ 2 + 2 * (x i * x j) + x j ^ 2 by ring,
        show (y i + y j) ^ 2 = y i ^ 2 + 2 * (y i * y j) + y j ^ 2 by ring]
    · have hi := hsq_coord i
      rwa [sq, sq] at hi
    · have h1 := hsq_pair j i hji
      have hi := hsq_coord i
      have hj := hsq_coord j
      linarith [show (x j + x i) ^ 2 = x j ^ 2 + 2 * (x i * x j) + x i ^ 2 by ring,
        show (y j + y i) ^ 2 = y j ^ 2 + 2 * (y i * y j) + y i ^ 2 by ring]
  by_cases hy0 : y = 0
  · refine ⟨1, norm_one, ?_⟩
    ext j
    have hj0 : y j = 0 := by simp [hy0]
    have hxj2 : x j ^ 2 = 0 := by rw [hsq_coord j, hj0, sq, mul_zero]
    simp [hj0, sq_eq_zero_iff.mp hxj2]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, y i₀ ≠ 0 := by
      by_contra! hall
      exact hy0 (lp.ext (funext hall))
    have hxi0_sq : x i₀ ^ 2 = y i₀ ^ 2 := hsq_coord i₀
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxi0_sq with heq | hneg
    · refine ⟨1, norm_one, ?_⟩
      ext j
      simp only [one_smul]
      have h1 := hprod_coord i₀ j
      rw [heq] at h1
      exact mul_left_cancel₀ hi₀ h1
    · refine ⟨-1, by simp, ?_⟩
      ext j
      simp only [lp.coeFn_neg, Pi.neg_apply, neg_smul, one_smul]
      have h1 := hprod_coord i₀ j
      rw [hneg] at h1
      have hneg_ne : -y i₀ ≠ 0 := neg_ne_zero.mpr hi₀
      exact mul_left_cancel₀ hneg_ne (by linarith [show (-y i₀) * (-y j) = y i₀ * y j by ring])

/-- Example 4.3: For $x_n = (n + 1) e_n$ in $\ell^2(\mathbb{N}, \mathbb{R})$,
$\hat{x}_n \to \hat{0}$ in $\tau_\Phi$, yet $\hat{x}_n \not\to \hat{0}$ in $\tau_w$ and
$d_\Phi(\hat{x}_n, \hat{0}) \to \infty$. -/
theorem pairSumFamily_tendsto_tauPhi :
    @Tendsto ℕ (PhaseQuotient ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
        (fun n : ℕ ↦ phaseMk (𝕜 := ℝ) (((n : ℝ) + 1) • stdBasisL2 ℝ n)) atTop
        (@nhds _ (tauPhi ℝ pairSumFamily) (phaseMk 0)) := by
  rw [tendsto_tauPhi_iff]
  intro p
  have hevent : (fun n : ℕ ↦ ‖⟪((n : ℝ) + 1) • stdBasisL2 ℝ n, pairSumFamily p⟫_ℝ‖) =ᶠ[atTop]
      fun _ ↦ 0 := by
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨max p.1.1 p.1.2 + 1, fun n hn ↦ ?_⟩
    simp only [pairSumFamily, inner_add_right, inner_smul_left, inner_stdBasisL2,
      stdBasisL2_apply]
    have h1 : p.1.1 ≠ n := by omega
    have h2 : p.1.2 ≠ n := by omega
    simp [h1, h2]
  have hzero : ‖⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), pairSumFamily p⟫_ℝ‖ = 0 := by simp
  rw [hzero]
  exact (tendsto_const_nhds (x := (0 : ℝ))).congr' hevent.symm

theorem pairSumFamily_not_tendsto_tauW :
    ¬ @Tendsto ℕ (PhaseQuotient ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
        (fun n : ℕ ↦ phaseMk (𝕜 := ℝ) (((n : ℝ) + 1) • stdBasisL2 ℝ n)) atTop
        (@nhds _ (tauW ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (phaseMk 0)) := by
  intro htend
  rw [tendsto_tauW_iff] at htend
  have hmem : Memℓp (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hsum
    refine hshift.congr fun n ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1), hmem⟩
  have hy := htend y
  have hconst : ∀ n : ℕ, ‖⟪((n : ℝ) + 1) • stdBasisL2 ℝ n, y⟫_ℝ‖ = 1 := fun n ↦ by
    rw [inner_smul_left, ← inner_conj_symm, inner_stdBasisL2]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp [y, mul_inv_cancel₀ hpos.ne']
  simp_rw [hconst, inner_zero_left, norm_zero] at hy
  exact zero_ne_one (tendsto_nhds_unique hy tendsto_const_nhds)

theorem pairSumFamily_dist_tendsto_atTop :
    Tendsto
      (fun n : ℕ ↦ frameQuotientDist pairSumFamily
        (phaseMk (𝕜 := ℝ) (((n : ℝ) + 1) • stdBasisL2 ℝ n)) (phaseMk 0))
      atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ) + 1) (fun n : ℕ ↦ ?_)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  rw [frameQuotientDist_eq_iSup_abs_sub]
  let p_n : PairIndex := ⟨(n, n + 1), Nat.lt_succ_self n⟩
  have hbdd : BddAbove (Set.range fun p : PairIndex ↦
      |‖⟪((n : ℝ) + 1) • stdBasisL2 ℝ n, pairSumFamily p⟫_ℝ‖ -
        ‖⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), pairSumFamily p⟫_ℝ‖|) := by
    refine ⟨(((n : ℝ) + 1) * ‖stdBasisL2 ℝ n‖) * 2, ?_⟩
    rintro _ ⟨p, rfl⟩
    simp only [inner_zero_left, norm_zero, sub_zero, abs_norm]
    calc ‖⟪((n : ℝ) + 1) • stdBasisL2 ℝ n, pairSumFamily p⟫_ℝ‖
        ≤ ‖((n : ℝ) + 1) • stdBasisL2 ℝ n‖ * ‖pairSumFamily p‖ := norm_inner_le_norm _ _
      _ ≤ (((n : ℝ) + 1) * ‖stdBasisL2 ℝ n‖) * 2 := by
          refine mul_le_mul ?_ (norm_pairSumFamily_le p) (norm_nonneg _) (by positivity)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (n : ℝ) + 1
      = |‖⟪((n : ℝ) + 1) • stdBasisL2 ℝ n, pairSumFamily p_n⟫_ℝ‖ -
          ‖⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), pairSumFamily p_n⟫_ℝ‖| := by
        simp only [pairSumFamily, inner_add_right, inner_smul_left, inner_stdBasisL2,
          stdBasisL2_apply, inner_zero_left, p_n]
        simp [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    _ ≤ ⨆ p : PairIndex,
          |‖⟪((n : ℝ) + 1) • stdBasisL2 ℝ n, pairSumFamily p⟫_ℝ‖ -
            ‖⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), pairSumFamily p⟫_ℝ‖| :=
        le_ciSup hbdd p_n

/-! ### Corollary 4.2: Urysohn metrizability of $(\hat{\mathcal{H}}, \tau_\Phi)$ -/

theorem secondCountableTopology_tauPhi [Countable ι] (Φ : ι → H) :
    @SecondCountableTopology (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) := by
  rw [tauPhi]
  refine TopologicalSpace.secondCountableTopology_iInf fun i ↦ ?_
  let : TopologicalSpace (PhaseQuotient 𝕜 H) :=
    TopologicalSpace.induced (phaseModulus (𝕜 := 𝕜) (Φ i)) inferInstance
  have hind : Topology.IsInducing (phaseModulus (𝕜 := 𝕜) (Φ i)) := ⟨rfl⟩
  exact hind.secondCountableTopology

theorem regularSpace_tauPhi (Φ : ι → H) :
    @RegularSpace (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) := by
  rw [tauPhi]
  refine regularSpace_iInf fun i ↦ ?_
  let : TopologicalSpace (PhaseQuotient 𝕜 H) :=
    TopologicalSpace.induced (phaseModulus (𝕜 := 𝕜) (Φ i)) inferInstance
  have hind : Topology.IsInducing (phaseModulus (𝕜 := 𝕜) (Φ i)) := ⟨rfl⟩
  exact hind.regularSpace

/-- Corollary 4.2: If $\Phi = \{\phi_i\}_{i \in I}$ is a countable phase retrieval family in
$\mathcal{H}$, then $(\hat{\mathcal{H}}, \tau_\Phi)$ is metrizable (by Urysohn's metrization
theorem). -/
theorem metrizableSpace_tauPhi [Countable ι] (Φ : ι → H) (hPR : DoesPhaseRetrieval 𝕜 Φ) :
    @TopologicalSpace.MetrizableSpace (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) := by
  let : TopologicalSpace (PhaseQuotient 𝕜 H) := tauPhi 𝕜 Φ
  have : T2Space (PhaseQuotient 𝕜 H) := (t2Space_tauPhi_iff_doesPhaseRetrieval (𝕜 := 𝕜) Φ).mp hPR
  have : RegularSpace (PhaseQuotient 𝕜 H) := regularSpace_tauPhi (𝕜 := 𝕜) Φ
  have : SecondCountableTopology (PhaseQuotient 𝕜 H) := secondCountableTopology_tauPhi (𝕜 := 𝕜) Φ
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (PhaseQuotient 𝕜 H)

end InitialTopologies

end Papers.arxiv_2408_05317
