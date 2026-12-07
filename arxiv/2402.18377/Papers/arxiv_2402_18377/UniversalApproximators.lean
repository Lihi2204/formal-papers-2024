module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niclas Göring, Florian Hess, Manuel
   Brenner, Zahra Monfared, Daniel Durstewitz, "Out-of-Domain Generalization in Dynamical
   Systems Reconstruction", arXiv:2402.18377 (v2), https://arxiv.org/abs/2402.18377v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2402_18377.Basics

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-!
# Universal Approximators and Non-Learnability of Multistable Systems

Formalization of Section 4.2 and Appendix E.3
of Göring, Hess, Brenner, Monfared, and Durstewitz (*Out-of-Domain Generalization in Dynamical
Systems Reconstruction*, `arXiv:2402.18377v2`).

## Main declarations

- **Multistability and non-transitivity**: `not_isTopologicallyTransitiveFlowOn_of_multistable`,
  `exists_nonempty_open_compl_attractor`, `exists_ball_subset_compl_attractor`.
- **Global flow of compactly-supported $C^1$ perturbations**:
  `existsUnique_globalSolution_of_compactPerturb`, `flowOfCompactPerturb`,
  `hasDerivAt_flowOfCompactPerturb`, `flowOfCompactPerturb_eq_of_hasDerivAt`,
  `flowOfCompactPerturb_eqOn_Ici`.
- **Bump-perturbation family $g_{\alpha, c}$**: `perturbedVF`, `perturbedFlow`,
  `contDiffOneFlows`, `statisticalError_perturbedFlow_train_eq_zero`,
  `topologicalError_perturbedFlow_train_eq_zero`, `perturbedFlow_eq_exp_on_ball`,
  `omegaLimitPt_perturbedFlow_eq_singleton`, `lyapunovExponent_perturbedFlow_eq_neg`.
- **Theorem 4.2**: `exists_infinite_perturbedVF_stat_gap`,
  `not_isStrictlyLearnableStat_contDiffOne`,
  `not_isStrictlyLearnableTop_contDiffOne_of_smallDist`, `not_isStrictlyLearnableTop_contDiffOne`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff NNReal InnerProductSpace

namespace Papers.arxiv_2402_18377

/-! ### 1. Multistability and Failure of Topological Transitivity -/

section MultistabilityNonTransitivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma open_inter_eq_of_induced {M S : Set E} (hSM : S ⊆ M)
    (hopen : IsOpen ((Subtype.val : M → E) ⁻¹' S)) :
    ∃ U : Set E, IsOpen U ∧ U ∩ M = S := by
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen
  refine ⟨U, hU_open, Set.ext fun x ↦ ⟨fun ⟨hxU, hxM⟩ ↦ ?_, fun hxS ↦ ?_⟩⟩
  · exact (Set.ext_iff.mp hU_eq ⟨x, hxM⟩).mp hxU
  · exact ⟨(Set.ext_iff.mp hU_eq ⟨x, hSM hxS⟩).mpr hxS, hSM hxS⟩

/-- Any multistable decomposition with $k \ge 2$ disjoint forward-invariant open basins fails
topological transitivity on $M$ (Appendix B.1, ). -/
theorem not_isTopologicallyTransitiveFlowOn_of_multistable
    {k : ℕ} {φ : Flow ℝ E} {M : Set E} {A B : Fin k → Set E} {Mtilde : Set E}
    (h : IsMultistableDecomposition φ M A B Mtilde) :
    ¬ Dynamics.IsTopologicallyTransitiveFlowOn (fun t x ↦ φ t x) M := by
  intro ⟨_, htrans⟩
  let i₀ : Fin k := ⟨0, lt_of_lt_of_le (by decide) h.two_le⟩
  let i₁ : Fin k := ⟨1, lt_of_lt_of_le (by decide) h.two_le⟩
  have hne_idx : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨U₀, hU₀_open, hB₀_eq⟩ :=
    open_inter_eq_of_induced (h.isAttractor i₀).basin_subset (h.isAttractor i₀).isOpen_basin
  obtain ⟨U₁, hU₁_open, hB₁_eq⟩ :=
    open_inter_eq_of_induced (h.isAttractor i₁).basin_subset (h.isAttractor i₁).isOpen_basin
  have hB₀_ne : (U₀ ∩ M).Nonempty := hB₀_eq.symm ▸
    (h.isAttractor i₀).attractor_nonempty.mono (h.isAttractor i₀).attractor_subset_basin
  have hB₁_ne : (U₁ ∩ M).Nonempty := hB₁_eq.symm ▸
    (h.isAttractor i₁).attractor_nonempty.mono (h.isAttractor i₁).attractor_subset_basin
  obtain ⟨t, y, ⟨x, hxU₀, rfl⟩, hyU₁⟩ := htrans U₀ U₁ hU₀_open hU₁_open hB₀_ne hB₁_ne
  rw [hB₀_eq] at hxU₀; rw [hB₁_eq] at hyU₁
  rcases le_total 0 t with ht | ht
  · exact (h.pairwise_disjoint hne_idx).le_bot
      ⟨(h.isAttractor i₀).forward_invariant_basin t ht x hxU₀, hyU₁⟩
  · have hx₁ := (h.isAttractor i₁).forward_invariant_basin (-t) (neg_nonneg.mpr ht) _ hyU₁
    rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply] at hx₁
    exact (h.pairwise_disjoint hne_idx).le_bot ⟨hxU₀, hx₁⟩

/-- On a connected state space $M$ with $k \ge 2$ attractors, every basin complement
$B(A_i) \setminus A_i$ is nonempty and open in $M$. -/
theorem exists_nonempty_open_compl_attractor
    {k : ℕ} {φ : Flow ℝ E} {M : Set E} {A B : Fin k → Set E} {Mtilde : Set E}
    (hconn : IsConnected M) (h : IsMultistableDecomposition φ M A B Mtilde) (i : Fin k) :
    (B i \ A i).Nonempty ∧ IsOpen ((Subtype.val : M → E) ⁻¹' (B i \ A i)) := by
  have hopen : IsOpen ((Subtype.val : M → E) ⁻¹' (B i \ A i)) := by
    rw [preimage_sdiff]
    exact (h.isAttractor i).isOpen_basin.sdiff
      ((h.isAttractor i).isClosed_attractor.preimage continuous_subtype_val)
  refine ⟨?_, hopen⟩
  by_contra hempty
  have hsub : B i ⊆ A i := fun x hx ↦ by_contra fun hnx ↦ hempty ⟨x, hx, hnx⟩
  have hBA : B i = A i := Subset.antisymm hsub (h.isAttractor i).attractor_subset_basin
  let S : Set M := (Subtype.val : M → E) ⁻¹' B i
  have hS_closed : IsClosed S := by
    change IsClosed ((Subtype.val : M → E) ⁻¹' B i)
    rw [hBA]
    exact (h.isAttractor i).isClosed_attractor.preimage continuous_subtype_val
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha⟩ := (h.isAttractor i).attractor_nonempty
    exact ⟨⟨a, (h.isAttractor i).attractor_subset ha⟩,
      (h.isAttractor i).attractor_subset_basin ha⟩
  have hk2 : 2 ≤ k := h.two_le
  let j : Fin k := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hij : i ≠ j := fun heq ↦ by
    have h1 := congrArg Fin.val heq
    dsimp [j] at h1
    split_ifs at h1 with h0 <;> omega
  have hS_ne_univ : S ≠ univ := fun huniv ↦ by
    obtain ⟨b, hb⟩ := (h.isAttractor j).attractor_nonempty
    have hbB : b ∈ B j := (h.isAttractor j).attractor_subset_basin hb
    have hbS : (⟨b, (h.isAttractor j).basin_subset hbB⟩ : M) ∈ S := huniv.symm ▸ mem_univ _
    exact (h.pairwise_disjoint hij).le_bot ⟨hbS, hbB⟩
  have : ConnectedSpace M := isConnected_iff_connectedSpace.mp hconn
  rcases isClopen_iff.mp ⟨hS_closed, (h.isAttractor i).isOpen_basin⟩ with h0 | h1
  · exact hS_ne.ne_empty h0
  · exact hS_ne_univ h1

/-- When $M$ is open and connected, every basin complement $B(A_i) \setminus A_i$ contains an open
ball `ball xstar (2 * r)`. -/
theorem exists_ball_subset_compl_attractor
    {k : ℕ} {φ : Flow ℝ E} {M : Set E} {A B : Fin k → Set E} {Mtilde : Set E}
    (hopen : IsOpen M) (hconn : IsConnected M)
    (h : IsMultistableDecomposition φ M A B Mtilde) (i : Fin k) :
    ∃ xstar : E, ∃ r > 0, ball xstar (2 * r) ⊆ B i \ A i := by
  obtain ⟨⟨xstar, hxstar⟩, hsub_open⟩ := exists_nonempty_open_compl_attractor hconn h i
  obtain ⟨U, hU_open, hBA_eq⟩ := open_inter_eq_of_induced
    (sdiff_subset.trans (h.isAttractor i).basin_subset) hsub_open
  have hBA_open : IsOpen (B i \ A i) := hBA_eq ▸ hU_open.inter hopen
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hBA_open xstar hxstar
  exact ⟨xstar, ρ / 2, half_pos hρ_pos, by simpa [mul_div_cancel₀] using hball⟩

end MultistabilityNonTransitivity

/-! ### 2. Global Flow of Compactly-Supported $C^1$ Perturbations -/

section CompactPerturbFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ici_subset_of_maximalSolution
    {f : E → E} (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {g : E → E} {K : Set E} (hK : IsCompact K) (hg_eq : ∀ x ∉ K, g x = f x)
    {J : Set ℝ} {γ : ℝ → E} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hγ_sol : ∀ t ∈ J, γ t ∈ (univ : Set E) ∧ HasDerivAt γ (g (γ t)) t)
    (hescape : BddAbove J → ∀ K' : Set E, IsCompact K' → K' ⊆ univ →
      ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K') :
    Ici (0 : ℝ) ⊆ J := by
  have hunb : ¬ BddAbove J := by
    intro hbdd
    let b : ℝ := sSup J
    have hlub : IsLUB J b := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hb_pos : 0 < b :=
      lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
    obtain ⟨R, hK_sub⟩ := hK.isBounded.subset_closedBall (0 : E)
    have hesc₁ := hescape hbdd (closedBall (0 : E) R) (isCompact_closedBall 0 R) (subset_univ _)
    obtain ⟨a, _, ha_prop⟩ := (nhdsLT_basis b).eventually_iff.mp hesc₁
    let t₀ : ℝ := max (b / 2) ((a + b) / 2)
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (half_pos hb_pos) (le_max_left _ _)
    have ht₀_lt : t₀ < b := max_lt (half_lt_self hb_pos) (by linarith)
    have ha_lt_t₀ : a < t₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hIco_sub_J : Ico t₀ b ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hJ_ord.out h0J hs ⟨ht₀_pos.le.trans ht.1, hts.le⟩
    let δ : ℝ → E := fun s ↦ γ (t₀ + s)
    let ψ : ℝ → E := fun s ↦ φ s (γ t₀)
    have hδ_sol : ∀ s ∈ Ico 0 (b - t₀),
        δ s ∈ (univ : Set E) ∧ HasDerivWithinAt δ (f (δ s)) (Ici 0) s := fun s hs ↦ by
      have hts_mem : t₀ + s ∈ Ico t₀ b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hts_notK : γ (t₀ + s) ∉ K := fun hmem ↦
        ha_prop ⟨ha_lt_t₀.trans_le hts_mem.1, hts_mem.2⟩ (hK_sub hmem)
      have hcomp :=
        (hγ_sol (t₀ + s) (hIco_sub_J hts_mem)).2.scomp s ((hasDerivAt_id s).const_add t₀)
      simp only [Function.comp_def, one_smul] at hcomp
      rw [hg_eq _ hts_notK] at hcomp
      exact ⟨mem_univ _, hcomp.hasDerivWithinAt⟩
    have hψ_sol : ∀ s ∈ Ico 0 (b - t₀),
        ψ s ∈ (univ : Set E) ∧ HasDerivWithinAt ψ (f (ψ s)) (Ici 0) s := fun s _ ↦
      ⟨mem_univ _, (hφ (γ t₀) s).hasDerivWithinAt⟩
    obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
      ODE.exists_maximalSolutionOn_open isOpen_univ hf.contDiffOn (mem_univ (γ t₀))
    have hδ_eq := (huniq_Ico (b - t₀) δ (sub_pos.mpr ht₀_lt) (by simp [δ]) hδ_sol).2
    have hψ_eq := (huniq_Ico (b - t₀) ψ (sub_pos.mpr ht₀_lt) (by simp [ψ]) hψ_sol).2
    let K₂ : Set E := (fun t : ℝ ↦ φ (t - t₀) (γ t₀)) '' Icc t₀ b
    have hK₂_cpt : IsCompact K₂ :=
      isCompact_Icc.image (φ.continuous (continuous_id.sub continuous_const) continuous_const)
    obtain ⟨t, ht_Ioo, ht_notK₂⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht₀_lt)
      (hescape hbdd K₂ hK₂_cpt (subset_univ _))).exists
    have hs_mem : t - t₀ ∈ Ico 0 (b - t₀) :=
      ⟨sub_nonneg.mpr ht_Ioo.1.le, sub_lt_sub_right ht_Ioo.2 t₀⟩
    have hγt_eq : γ t = φ (t - t₀) (γ t₀) := by
      simpa only [δ, ψ, add_sub_cancel] using (hδ_eq hs_mem).trans (hψ_eq hs_mem).symm
    exact ht_notK₂ ⟨t, ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩, hγt_eq.symm⟩
  intro t ht
  obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
  exact hJ_ord.out h0J hs ⟨ht, hts.le⟩

/-- **Global existence and uniqueness** for a $C^1$ perturbation `g` differing from a global
flow's generator `f` only on a compact set `K`. -/
theorem existsUnique_globalSolution_of_compactPerturb
    {f : E → E} (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {g : E → E} (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K)
    (hg_eq : ∀ x ∉ K, g x = f x) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (g (γ t)) t := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hg.contDiffOn (mem_univ x₀)
  have hfwd : Ici (0 : ℝ) ⊆ J :=
    ici_subset_of_maximalSolution hf φ hφ hK hg_eq hJ_open hJ_ord h0J hγ_sol hescape
  have hφ_rev : ∀ x t, HasDerivAt (fun s ↦ φ.reverse s x) ((-f) (φ.reverse t x)) t := fun x t ↦ by
    have hcomp := (hφ x (-t)).scomp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, Flow.reverse_apply, neg_one_smul, Pi.neg_apply] using hcomp
  obtain ⟨J_rev, γ_rev, hJr_open, hJr_ord, h0Jr, hγr0, hγr_sol, -, -, hesc_rev⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hg.neg.contDiffOn (mem_univ x₀)
  have hrev_fwd : Ici (0 : ℝ) ⊆ J_rev :=
    ici_subset_of_maximalSolution hf.neg φ.reverse hφ_rev hK (g := -g)
      (fun x hx ↦ congrArg Neg.neg (hg_eq x hx)) hJr_open hJr_ord h0Jr hγr_sol hesc_rev
  let I : Set ℝ := (Homeomorph.neg ℝ) '' J_rev
  have hI_open : IsOpen I := (Homeomorph.neg ℝ).isOpen_image.mpr hJr_open
  have hI_ord : I.OrdConnected := ⟨fun _ ⟨x', hx', hxe⟩ _ ⟨y', hy', hye⟩ z hz ↦ by
    have hx'e : -x' = _ := hxe; have hy'e : -y' = _ := hye
    refine ⟨-z, hJr_ord.out hy' hx' ⟨by linarith [hz.2], by linarith [hz.1]⟩, neg_neg z⟩⟩
  let δ : ℝ → E := fun t ↦ γ_rev (-t)
  have hδ_sol : ∀ t ∈ I, δ t ∈ (univ : Set E) ∧ HasDerivAt δ (g (δ t)) t := by
    intro t ⟨s, hs, hst⟩
    have hnt : -t ∈ J_rev := (show s = -t by change -s = t at hst; linarith) ▸ hs
    have hcomp := (hγr_sol (-t) hnt).2.scomp t (hasDerivAt_neg t)
    simp only [Function.comp_def, neg_one_smul, neg_neg] at hcomp
    exact ⟨mem_univ _, hcomp⟩
  have hI_sub_J : I ⊆ J := (huniq_open I δ hI_open hI_ord ⟨0, h0Jr, neg_zero⟩
    (by simp [δ, hγr0]) hδ_sol).1
  have hJ_univ : J = univ := eq_univ_iff_forall.mpr fun t ↦
    (le_total 0 t).elim (fun ht ↦ hfwd ht)
      (fun ht ↦ hI_sub_J ⟨-t, hrev_fwd (neg_nonneg.mpr ht), neg_neg t⟩)
  refine ⟨γ, ⟨hγ0, fun t ↦ (hγ_sol t (hJ_univ ▸ mem_univ t)).2⟩, fun γ' ⟨hγ'0, hγ'd⟩ ↦ ?_⟩
  exact funext fun t ↦ (huniq_open univ γ' isOpen_univ ordConnected_univ (mem_univ 0) hγ'0
    (fun s _ ↦ ⟨mem_univ _, hγ'd s⟩)).2 (mem_univ t)

/-- Joint continuity of the global solution map generated by a compactly-supported $C^1$
perturbation `g` of `f`. -/
theorem continuous_flowOfCompactPerturb
    {f : E → E} (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {g : E → E} (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K)
    (hg_eq : ∀ x ∉ K, g x = f x) :
    Continuous (fun p : ℝ × E ↦
      (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq p.2).choose p.1) := by
  let Φ : ℝ → E → E := fun t x ↦
    (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq x).choose t
  have hΦ0 : ∀ x, Φ 0 x = x := fun x ↦
    (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq x).choose_spec.1.1
  have hΦd : ∀ x t, HasDerivAt (fun s ↦ Φ s x) (g (Φ t x)) t := fun x t ↦
    (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq x).choose_spec.1.2 t
  have hΦuniq : ∀ {x₀ : E} {I : Set ℝ} {δ : ℝ → E}, IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
      δ 0 = x₀ → (∀ s ∈ I, HasDerivAt δ (g (δ s)) s) → EqOn δ (fun s ↦ Φ s x₀) I := by
    intro x₀ I δ hI_open hI_ord h0I hδ0 hδd
    obtain ⟨_, _, -, -, -, -, -, huniq_open, -, -⟩ :=
      ODE.exists_maximalSolutionOn_open isOpen_univ hg.contDiffOn (mem_univ x₀)
    have h1 := (huniq_open I δ hI_open hI_ord h0I hδ0 (fun s hs ↦ ⟨mem_univ _, hδd s hs⟩)).2
    have h2 := (huniq_open univ (fun s ↦ Φ s x₀) isOpen_univ ordConnected_univ (mem_univ 0)
      (hΦ0 x₀) (fun s _ ↦ ⟨mem_univ _, hΦd x₀ s⟩)).2
    exact fun s hs ↦ (h1 hs).trans (h2 (mem_univ s)).symm
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  let T : ℝ := |t₀| + 1
  let T₁ : ℝ := |t₀| + 2
  have hK_cpt : IsCompact ((fun s ↦ Φ s x₀) '' Icc (-T₁) T₁) :=
    isCompact_Icc.image (continuous_iff_continuousAt.mpr fun s ↦ (hΦd x₀ s).continuousAt)
  obtain ⟨R₀, hR₀_sub⟩ := hK_cpt.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R₀ 0 + 1
  have hball_sub : (fun s ↦ Φ s x₀) '' Icc (-T₁) T₁ ⊆ ball (0 : E) R' := fun y hy ↦
    mem_ball.mpr (by have := mem_closedBall.mp (hR₀_sub hy); linarith [le_max_left R₀ 0])
  let χ : ContDiffBump (0 : E) := ⟨R', R' + 1, by positivity, by linarith⟩
  let g_cut : E → E := fun y ↦ χ y • g y
  have hg_cut : ContDiff ℝ 1 g_cut := χ.contDiff.smul hg
  have hlip : ∀ y : E, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g_cut (ball y r) := fun y ↦ by
    obtain ⟨My, hMy⟩ := (isCompact_closedBall y 1).exists_bound_of_continuousOn
      (hg_cut.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨1, zero_lt_one, ⟨max My 0, le_max_right _ _⟩,
      ((convex_closedBall y 1).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ hg_cut.differentiable_one z) fun z hz ↦ ?_).mono ball_subset_closedBall⟩
    exact_mod_cast (hMy z hz).trans (le_max_left My 0)
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, ‖g_cut y‖ ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (R' + 1)).exists_bound_of_continuousOn
      hg_cut.continuous.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
    by_cases hy : y ∈ closedBall (0 : E) (R' + 1)
    · exact (hM₀ y hy).trans (le_max_left M₀ 0)
    · have hle : χ.rOut ≤ dist y 0 := by
        simpa [χ, mem_closedBall] using (not_le.mp (by simpa [mem_closedBall] using hy)).le
      simp [g_cut, χ.zero_of_le_dist hle]
  let Ψ : E → ℝ → E := ODE.boundedLipschitzFlow g_cut hlip hbdd
  have hΨ_cont : Continuous (fun p : ℝ × E ↦ Ψ p.2 p.1) :=
    (ODE.continuous_boundedLipschitzFlow g_cut hlip hbdd).comp continuous_swap
  have hΨ_x₀ : ∀ s ∈ Ioo (-T₁) T₁, Φ s x₀ = Ψ x₀ s := by
    obtain ⟨_, _, -, -, -, -, -, huniq_c, -, -⟩ :=
      ODE.exists_maximalSolutionOn_open isOpen_univ hg_cut.contDiffOn (mem_univ x₀)
    have h1 := (huniq_c (Ioo (-T₁) T₁) (fun s ↦ Φ s x₀) isOpen_Ioo ordConnected_Ioo
      ⟨by dsimp [T₁]; linarith [abs_nonneg t₀], by dsimp [T₁]; linarith [abs_nonneg t₀]⟩
      (hΦ0 x₀) (fun s hs ↦ ⟨mem_univ _, by
        have hχ1 : χ (Φ s x₀) = 1 := χ.one_of_mem_closedBall
          (ball_subset_closedBall (hball_sub ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
        have hgd : g_cut (Φ s x₀) = g (Φ s x₀) := by simp [g_cut, hχ1]
        simpa [hgd] using hΦd x₀ s⟩)).2
    have h2 := (huniq_c univ (Ψ x₀) isOpen_univ ordConnected_univ (mem_univ 0)
      (ODE.boundedLipschitzFlow_zero g_cut hlip hbdd x₀)
      (fun s _ ↦ ⟨mem_univ _, ODE.hasDerivAt_boundedLipschitzFlow g_cut hlip hbdd x₀ s⟩)).2
    exact fun s hs ↦ (h1 hs).trans (h2 (mem_univ s)).symm
  have htube_sub : Icc (-T) T ×ˢ ({x₀} : Set E) ⊆
      (fun p : ℝ × E ↦ Ψ p.2 p.1) ⁻¹' ball (0 : E) R' := by
    rintro ⟨s, y⟩ ⟨hs, rfl⟩
    have hs_Ioo : s ∈ Ioo (-T₁) T₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [mem_preimage, ← hΨ_x₀ s hs_Ioo]
    exact hball_sub ⟨s, Ioo_subset_Icc_self hs_Ioo, rfl⟩
  obtain ⟨U, V, _, hV_open, hIcc_U, hx₀_V, hUV_sub⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton (isOpen_ball.preimage hΨ_cont) htube_sub
  have hIoo_mem : Ioo (-T) T ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds
    ⟨by dsimp [T]; linarith [neg_abs_le t₀], by dsimp [T]; linarith [le_abs_self t₀]⟩
  have hloc : (fun p : ℝ × E ↦ Ψ p.2 p.1) =ᶠ[𝓝 (t₀, x₀)] Function.uncurry Φ := by
    filter_upwards [prod_mem_nhds hIoo_mem (hV_open.mem_nhds (hx₀_V (mem_singleton x₀)))]
      with ⟨t, x⟩ ⟨ht, hx⟩
    exact hΦuniq isOpen_Ioo ordConnected_Ioo
      ⟨by dsimp [T]; linarith [abs_nonneg t₀], by dsimp [T]; linarith [abs_nonneg t₀]⟩
      (ODE.boundedLipschitzFlow_zero g_cut hlip hbdd x) (fun s hs ↦ by
        have hχ1 : χ (Ψ x s) = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall
          (hUV_sub (mk_mem_prod (hIcc_U (Ioo_subset_Icc_self hs)) hx)))
        have hd := ODE.hasDerivAt_boundedLipschitzFlow g_cut hlip hbdd x s
        have hgd : g_cut (Ψ x s) = g (Ψ x s) := by simp [g_cut, hχ1]
        change HasDerivAt (Ψ x) (g_cut (Ψ x s)) s at hd
        rwa [hgd] at hd) ht
  exact hΨ_cont.continuousAt.congr hloc

/-- Canonical continuous global flow generated by a compactly-supported $C^1$ perturbation `g`
of a $C^1$ vector field `f` generating `φ : Flow ℝ E`. -/
@[expose] def flowOfCompactPerturb
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    (g : E → E) (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K)
    (hg_eq : ∀ x ∉ K, g x = f x) : Flow ℝ E where
  toFun t x := (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq x).choose t
  cont' := continuous_flowOfCompactPerturb hf φ hφ hg hK hg_eq
  map_add' t₁ t₂ x := by
    let Φ : ℝ → E → E := fun t y ↦
      (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq y).choose t
    have hΦ_spec := fun y ↦
      (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq y).choose_spec
    let δ : ℝ → E := fun s ↦ Φ (s + t₂) x
    have hδd : ∀ s : ℝ, HasDerivAt δ (g (δ s)) s := fun s ↦ by
      have hcomp := ((hΦ_spec x).1.2 (s + t₂)).scomp s ((hasDerivAt_id s).add_const t₂)
      change HasDerivAt (fun u ↦ Φ (u + t₂) x) (g (Φ (s + t₂) x)) s
      simpa only [Function.comp_def, id_eq, one_smul] using hcomp
    exact congrFun ((hΦ_spec (Φ t₂ x)).2 δ ⟨by simp [δ], hδd⟩) t₁
  map_zero' x :=
    (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq x).choose_spec.1.1

/-- Definitional equality for `flowOfCompactPerturb`. -/
lemma flowOfCompactPerturb_def
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    (g : E → E) (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K)
    (hg_eq : ∀ x ∉ K, g x = f x) :
    (flowOfCompactPerturb f hf φ hφ g hg hK hg_eq : ℝ → E → E) =
      fun t x ↦ (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq x).choose t :=
  rfl

/-- At time `0`, `flowOfCompactPerturb` equals the identity. -/
@[simp, grind =]
lemma flowOfCompactPerturb_zero
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    (g : E → E) (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K)
    (hg_eq : ∀ x ∉ K, g x = f x) (x : E) :
    flowOfCompactPerturb f hf φ hφ g hg hK hg_eq 0 x = x :=
  (flowOfCompactPerturb f hf φ hφ g hg hK hg_eq).map_zero_apply x

/-- Every trajectory of `flowOfCompactPerturb` solves $\dot{\bm{x}} = g(\bm{x})$ globally on
$\mathbb{R}$. -/
theorem hasDerivAt_flowOfCompactPerturb
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    (g : E → E) (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K)
    (hg_eq : ∀ x ∉ K, g x = f x) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ flowOfCompactPerturb f hf φ hφ g hg hK hg_eq s x)
      (g (flowOfCompactPerturb f hf φ hφ g hg hK hg_eq t x)) t :=
  (existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq x).choose_spec.1.2 t

/-- Global uniqueness for `flowOfCompactPerturb`. -/
theorem flowOfCompactPerturb_eq_of_hasDerivAt
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    (g : E → E) (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K)
    (hg_eq : ∀ x ∉ K, g x = f x) {x₀ : E} {γ : ℝ → E}
    (hγ0 : γ 0 = x₀) (hγd : ∀ t : ℝ, HasDerivAt γ (g (γ t)) t) (t : ℝ) :
    flowOfCompactPerturb f hf φ hφ g hg hK hg_eq t x₀ = γ t :=
  congrFun ((existsUnique_globalSolution_of_compactPerturb hf φ hφ hg hK hg_eq x₀).choose_spec.2
    γ ⟨hγ0, hγd⟩) t |>.symm

/-- Forward uniqueness on `[0, ∞)` for `flowOfCompactPerturb`. -/
theorem flowOfCompactPerturb_eqOn_Ici
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    (g : E → E) (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K)
    (hg_eq : ∀ x ∉ K, g x = f x) {x₀ : E} {γ : ℝ → E}
    (hγ0 : γ 0 = x₀) (hγd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (g (γ t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    flowOfCompactPerturb f hf φ hφ g hg hK hg_eq t x₀ = γ t :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hg.contDiffOn
    (fun s _ ↦ ⟨mem_univ _, (hasDerivAt_flowOfCompactPerturb f hf φ hφ g hg hK hg_eq x₀
      s).hasDerivWithinAt⟩)
    (fun s hs ↦ ⟨mem_univ _, hγd s hs⟩) (by simp [hγ0]) ht

end CompactPerturbFlow

/-! ### 3. Bump-Perturbation Family and Local Exponential Contraction -/

section BumpPerturbationFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equations (99)–(100) of `arXiv:2402.18377v2`: smooth bump perturbation
$g_{\alpha, c}(\bm{x}) = f(\bm{x}) + \Lambda(\bm{x}) (-f(\bm{x}) - c (\bm{x} - \bm{\alpha}))$. -/
@[expose] def perturbedVF (f : E → E) {xstar : E} (b : ContDiffBump xstar) (c : ℝ)
    (α x : E) : E :=
  f x + b x • (-f x + (-c) • (x - α))

/-- Definitional equality for `perturbedVF`. -/
lemma perturbedVF_def (f : E → E) {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α : E) :
    perturbedVF f b c α = fun x ↦ f x + b x • (-f x + (-c) • (x - α)) :=
  rfl

/-- Evaluation of `perturbedVF`. -/
@[simp, grind =]
lemma perturbedVF_apply (f : E → E) {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α x : E) :
    perturbedVF f b c α x = f x + b x • (-f x + (-c) • (x - α)) :=
  rfl

/-- Each perturbed vector field `perturbedVF f b c α` is $C^1$. -/
theorem contDiff_perturbedVF {f : E → E} (hf : ContDiff ℝ 1 f) {xstar : E}
    (b : ContDiffBump xstar) (c : ℝ) (α : E) :
    ContDiff ℝ 1 (perturbedVF f b c α) :=
  hf.add (b.contDiff.smul (hf.neg.add (contDiff_const.smul (contDiff_id.sub contDiff_const))))

/-- Outside `ball xstar b.rOut`, `perturbedVF f b c α` agrees with `f`. -/
theorem perturbedVF_eq_on_compl (f : E → E) {xstar : E} (b : ContDiffBump xstar) (c : ℝ)
    (α : E) {x : E} (hx : x ∉ ball xstar b.rOut) :
    perturbedVF f b c α x = f x := by
  simp [perturbedVF_apply, b.zero_of_le_dist (by simpa [mem_ball] using hx)]

/-- Inside `closedBall xstar b.rIn`, `perturbedVF f b c α` equals $-c(\bm{x} - \bm{\alpha})$. -/
theorem perturbedVF_eq_on_closedBall (f : E → E) {xstar : E} (b : ContDiffBump xstar) (c : ℝ)
    (α : E) {x : E} (hx : x ∈ closedBall xstar b.rIn) :
    perturbedVF f b c α x = (-c) • (x - α) := by
  simp [perturbedVF_apply, b.one_of_mem_closedBall hx]

variable [FiniteDimensional ℝ E]

/-- Global continuous flow generated by `perturbedVF f b c α`. -/
@[expose] def perturbedFlow (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α : E) : Flow ℝ E :=
  flowOfCompactPerturb f hf φ hφ (perturbedVF f b c α) (contDiff_perturbedVF hf b c α)
    (isCompact_closedBall xstar b.rOut)
    (fun _ hx ↦ perturbedVF_eq_on_compl f b c α (fun hmem ↦ hx (ball_subset_closedBall hmem)))

/-- Definitional equality for `perturbedFlow`. -/
lemma perturbedFlow_def (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α : E) :
    perturbedFlow f hf φ hφ b c α =
      flowOfCompactPerturb f hf φ hφ (perturbedVF f b c α) (contDiff_perturbedVF hf b c α)
        (isCompact_closedBall xstar b.rOut)
        (fun _ hx ↦
          perturbedVF_eq_on_compl f b c α (fun hmem ↦ hx (ball_subset_closedBall hmem))) :=
  rfl

/-- At time `0`, `perturbedFlow` equals the identity. -/
@[simp, grind =]
lemma perturbedFlow_zero (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α x : E) :
    perturbedFlow f hf φ hφ b c α 0 x = x :=
  (perturbedFlow f hf φ hφ b c α).map_zero_apply x

/-- Every trajectory of `perturbedFlow` solves $\dot{\bm{x}} = g_{\alpha, c}(\bm{x})$ on
$\mathbb{R}$. -/
theorem hasDerivAt_perturbedFlow (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ perturbedFlow f hf φ hφ b c α s x)
      (perturbedVF f b c α (perturbedFlow f hf φ hφ b c α t x)) t :=
  hasDerivAt_flowOfCompactPerturb f hf φ hφ (perturbedVF f b c α)
    (contDiff_perturbedVF hf b c α) (isCompact_closedBall xstar b.rOut) _ x t

/-- On any forward-invariant set disjoint from `ball xstar b.rOut`, `perturbedFlow` agrees
identically with `φ` for all `t ≥ 0`. -/
theorem perturbedFlow_eq_on_forwardInvariant (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α : E) {M_train : Set E}
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M_train, φ t x ∈ M_train)
    (hdisj : Disjoint M_train (ball xstar b.rOut))
    {x : E} (hx : x ∈ M_train) {t : ℝ} (ht : 0 ≤ t) :
    perturbedFlow f hf φ hφ b c α t x = φ t x := by
  refine flowOfCompactPerturb_eqOn_Ici f hf φ hφ (perturbedVF f b c α)
    (contDiff_perturbedVF hf b c α) (isCompact_closedBall xstar b.rOut) _ (γ := fun s ↦ φ s x)
    (φ.map_zero_apply x) (fun s hs ↦ ?_) ht
  rw [perturbedVF_eq_on_compl f b c α (disjoint_left.mp hdisj (hinv s hs x hx))]
  exact (hφ x s).hasDerivWithinAt

/-- Statistical error on a forward-invariant training set disjoint from `ball xstar b.rOut`
vanishes for every `perturbedFlow`. -/
theorem statisticalError_perturbedFlow_train_eq_zero [MeasurableSpace E] [BorelSpace E]
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α : E) {M_train : Set E} {T : ℝ}
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M_train, φ t x ∈ M_train)
    (hdisj : Disjoint M_train (ball xstar b.rOut)) :
    statisticalError φ (perturbedFlow f hf φ hφ b c α) T M_train = 0 := by
  rw [statisticalError_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [occupationMeasure_congr_of_eqOn fun s hs ↦
      (perturbedFlow_eq_on_forwardInvariant f hf φ hφ b c α hinv hdisj hx hs.1).symm,
    slicedWassersteinOne_self]

/-- Inside `ball α (b.rIn / 2)` with `α ∈ closedBall xstar (b.rIn / 8)`, `perturbedFlow` evolves
as the linear contraction $\bm{x}(t) = \bm{\alpha} + e^{-c t}(\bm{x}_0 - \bm{\alpha})$. -/
theorem perturbedFlow_eq_exp_on_ball (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) {c : ℝ} (hc : 0 < c) {α : E}
    (hα : α ∈ closedBall xstar (b.rIn / 8)) {x : E} (hx : x ∈ ball α (b.rIn / 2))
    {t : ℝ} (ht : 0 ≤ t) :
    perturbedFlow f hf φ hφ b c α t x = α + Real.exp (-c * t) • (x - α) := by
  let γ : ℝ → E := fun s ↦ α + Real.exp (-c * s) • (x - α)
  have hγ_mem : ∀ s ∈ Ici (0 : ℝ), γ s ∈ closedBall xstar b.rIn := fun s hs ↦ by
    have hexp_le : Real.exp (-c * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hs)
    have hdist_α : dist (γ s) α < b.rIn / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-c * s) * ‖x - α‖ ≤ 1 * dist x α := by
            rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right hexp_le dist_nonneg
        _ < b.rIn / 2 := by simpa [mem_ball] using hx
    exact mem_closedBall.mpr (by
      linarith [dist_triangle (γ s) α xstar, mem_closedBall.mp hα, b.rIn_pos])
  refine flowOfCompactPerturb_eqOn_Ici f hf φ hφ (perturbedVF f b c α)
    (contDiff_perturbedVF hf b c α) (isCompact_closedBall xstar b.rOut) _ (γ := γ)
    (by simp [γ]) (fun s hs ↦ ?_) ht
  have hexp := ((hasDerivAt_id s).const_mul (-c)).exp
  have hsmul : HasDerivAt γ ((Real.exp (-c * s) * (-c)) • (x - α)) s := by
    simpa only [mul_one, id_eq] using (hexp.smul_const (x - α)).const_add α
  rw [perturbedVF_eq_on_closedBall f b c α (hγ_mem s hs)]
  simpa [γ, smul_smul, mul_comm] using hsmul.hasDerivWithinAt

/-- Every point `x ∈ ball α (b.rIn / 2)` has $\omega$-limit set $\{\alpha\}$ under
`perturbedFlow`. -/
theorem omegaLimitPt_perturbedFlow_eq_singleton (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) {c : ℝ} (hc : 0 < c) {α : E}
    (hα : α ∈ closedBall xstar (b.rIn / 8)) {x : E} (hx : x ∈ ball α (b.rIn / 2)) :
    (perturbedFlow f hf φ hφ b c α).omegaLimitPt x = {α} := by
  have hev : (fun t : ℝ ↦ perturbedFlow f hf φ hφ b c α t x) =ᶠ[atTop]
      (fun t : ℝ ↦ α + Real.exp (-c * t) • (x - α)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact perturbedFlow_eq_exp_on_ball f hf φ hφ b hc hα hx ht
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hc))
  have htend₀ : Tendsto (fun t : ℝ ↦ α + Real.exp (-c * t) • (x - α)) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).add (hexp.smul (tendsto_const_nhds (x := x - α)))
  have htend := htend₀.congr' hev.symm
  ext y
  rw [mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rw [Flow.mem_omegaLimitPt_iff_exists_seq] at hy
    obtain ⟨s, hs_top, hs_lim⟩ := hy
    exact tendsto_nhds_unique hs_lim (htend.comp hs_top)
  · intro hy_eq
    rw [hy_eq, Flow.mem_omegaLimitPt_iff_mapClusterPt]
    exact htend.mapClusterPt

/-- Every point `x ∈ ball α (b.rIn / 2)` has every Lyapunov exponent equal to `-c` under
`perturbedFlow`. -/
theorem lyapunovExponent_perturbedFlow_eq_neg (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) {c : ℝ} (hc : 0 < c) {α : E}
    (hα : α ∈ closedBall xstar (b.rIn / 8)) {x : E} (hx : x ∈ ball α (b.rIn / 2))
    (i : Fin (Module.finrank ℝ E)) :
    lyapunovExponent (perturbedFlow f hf φ hφ b c α) x i = -c := by
  let Φ := perturbedFlow f hf φ hφ b c α
  have hsing : ∀ t : ℝ, 0 < t → singularValuesAt Φ t x i = Real.exp (-c * t) := fun t ht ↦ by
    let L_t : E →L[ℝ] E := Real.exp (-c * t) • ContinuousLinearMap.id ℝ E
    have hev : (fun y : E ↦ Φ t y) =ᶠ[𝓝 x] (fun y : E ↦ α + Real.exp (-c * t) • (y - α)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact perturbedFlow_eq_exp_on_ball f hf φ hφ b hc hα hy ht.le
    have hfd_aff : HasFDerivAt (fun y : E ↦ α + Real.exp (-c * t) • (y - α)) L_t x := by
      have h1 : HasFDerivAt (fun y : E ↦ y - α) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).sub_const α
      exact (h1.const_smul (Real.exp (-c * t))).const_add α
    rw [singularValuesAt_def]
    dsimp only
    rw [(hfd_aff.congr_of_eventuallyEq hev).fderiv]
    have hT := isSymmetric_adjoint_comp_self L_t
    obtain ⟨v, hv_eig, hv_ne⟩ :=
      (hT.hasEigenvalue_eigenvalues rfl (Fin.rev i)).exists_hasEigenvector
    have hTv₁ : (L_t.adjoint.comp L_t).toLinearMap v =
        (hT.eigenvalues rfl (Fin.rev i)) • v :=
      Module.End.mem_eigenspace_iff.mp hv_eig
    have hTv₂ : (L_t.adjoint.comp L_t).toLinearMap v = (Real.exp (-c * t)) ^ 2 • v :=
      ext_inner_right ℝ fun w ↦ by
        change ⟪L_t.adjoint (L_t v), w⟫_ℝ = ⟪(Real.exp (-c * t)) ^ 2 • v, w⟫_ℝ
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp only [L_t, smul_apply, ContinuousLinearMap.coe_id', id_eq,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
    have hμ_eq : hT.eigenvalues rfl (Fin.rev i) = (Real.exp (-c * t)) ^ 2 := by
      have hsub : (hT.eigenvalues rfl (Fin.rev i) - (Real.exp (-c * t)) ^ 2) • v = 0 := by
        rw [sub_smul, ← hTv₁, ← hTv₂, sub_self]
      exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp fun hv0 ↦ False.elim (hv_ne hv0)
    exact (congrArg Real.sqrt hμ_eq).trans (Real.sqrt_sq (Real.exp_pos _).le)
  have hev_ratio : (fun t : ℝ ↦ t⁻¹ * Real.log (singularValuesAt Φ t x i)) =ᶠ[atTop]
      (fun _ : ℝ ↦ -c) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hsing t ht, Real.log_exp]
    field_simp [ht.ne']
  exact lyapunovExponent_eq_of_tendsto (tendsto_const_nhds.congr' hev_ratio.symm)

/-- On an open forward-invariant training set disjoint from `ball xstar b.rOut`, `perturbedFlow`
achieves zero topological error whenever the ground-truth maximal Lyapunov exponent is nonzero. -/
theorem topologicalError_perturbedFlow_train_eq_zero [MeasurableSpace E] [BorelSpace E]
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α : E) {M_train : Set E} {epsLam epsDist : ℝ}
    (hopen : IsOpen M_train) (hpos : 0 < volume.real M_train)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M_train, φ t x ∈ M_train)
    (hdisj : Disjoint M_train (ball xstar b.rOut))
    (hLam : 0 < epsLam) (hDist : 0 < epsDist)
    (hne : ∀ x ∈ M_train, ∀ hpos : 0 < Module.finrank ℝ E,
      lyapunovExponent φ x ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩ ≠ 0) :
    topologicalError φ (perturbedFlow f hf φ hφ b c α) epsLam epsDist M_train = 0 := by
  let Φ := perturbedFlow f hf φ hφ b c α
  have hcongr : EqOn (topologicalAgreeIndicator φ Φ epsLam epsDist) (fun _ ↦ 1) M_train := by
    intro x hx
    have hev_om : (fun t : ℝ ↦ Φ t x) =ᶠ[atTop] (fun t : ℝ ↦ φ t x) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact perturbedFlow_eq_on_forwardInvariant f hf φ hφ b c α hinv hdisj hx ht
    have hom_eq : Φ.omegaLimitPt x = φ.omegaLimitPt x := Set.ext fun y ↦ by
      simp only [Flow.mem_omegaLimitPt_iff_mapClusterPt, MapClusterPt,
        Filter.map_congr hev_om]
    have hlyap_eq : ∀ i, lyapunovExponent Φ x i = lyapunovExponent φ x i :=
      fun i ↦ limsup_congr <| by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hev_y : (fun y : E ↦ Φ t y) =ᶠ[𝓝 x] (fun y : E ↦ φ t y) := by
          filter_upwards [hopen.mem_nhds hx] with y hy
          exact perturbedFlow_eq_on_forwardInvariant f hf φ hφ b c α hinv hdisj hy ht
        simp [singularValuesAt_def, hev_y.fderiv_eq]
    have h1 := topologicalAgreeIndicator_self_eq_one φ hLam hDist x (hne x hx)
    rw [topologicalAgreeIndicator_eq_one_iff] at h1 ⊢
    rcases h1 with ⟨-, hrel, hhd⟩
    refine ⟨fun i ↦ by rw [hlyap_eq i], fun hrk ↦ ?_, by rw [hom_eq]; exact hhd⟩
    dsimp only; rw [hlyap_eq _]; exact hrel hrk
  rw [topologicalError_def, setIntegral_congr_fun hopen.measurableSet hcongr,
    setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne', sub_self]

end BumpPerturbationFamily

/-! ### 4. Theorem 4.2: Non-Learnability of Universal Approximators -/

section HypothesisClassAndMainTheorem

/-- Hypothesis class $\mathcal{X}^1$ of global continuous flows generated by $C^1$ vector fields
on $E$. -/
@[expose] def contDiffOneFlows (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (Flow ℝ E) :=
  {ψ : Flow ℝ E | ∃ g : E → E, ContDiff ℝ 1 g ∧ ∀ x t, HasDerivAt (fun s ↦ ψ s x) (g (ψ t x)) t}

/-- Definitional equality for `contDiffOneFlows`. -/
lemma contDiffOneFlows_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    contDiffOneFlows E =
      {ψ : Flow ℝ E | ∃ g : E → E, ContDiff ℝ 1 g ∧
        ∀ x t, HasDerivAt (fun s ↦ ψ s x) (g (ψ t x)) t} :=
  rfl

/-- Membership characterization for `contDiffOneFlows`. -/
@[simp, grind =]
lemma mem_contDiffOneFlows_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : Flow ℝ E} :
    ψ ∈ contDiffOneFlows E ↔
      ∃ g : E → E, ContDiff ℝ 1 g ∧ ∀ x t, HasDerivAt (fun s ↦ ψ s x) (g (ψ t x)) t :=
  Iff.rfl

/-- Every `perturbedFlow` lies in `contDiffOneFlows E`. -/
theorem perturbedFlow_mem_contDiffOneFlows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) (c : ℝ) (α : E) :
    perturbedFlow f hf φ hφ b c α ∈ contDiffOneFlows E :=
  ⟨perturbedVF f b c α, contDiff_perturbedVF hf b c α, hasDerivAt_perturbedFlow f hf φ hφ b c α⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma infinite_closedBall_of_pos [Nontrivial E] (c : E) {ρ : ℝ} (hρ : 0 < ρ) :
    (closedBall c ρ).Infinite := by
  obtain ⟨v, hv0⟩ := exists_ne (0 : E)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let ι : ℝ → E := fun t ↦ c + (t * ρ / ‖v‖) • v
  have hinj : InjOn ι (Icc (0 : ℝ) 1) := fun s _ t _ heq ↦ by
    have hsmul : ((s - t) * ρ / ‖v‖) • v = 0 := by
      have h1 : (s * ρ / ‖v‖) • v = (t * ρ / ‖v‖) • v := add_left_cancel heq
      rw [sub_mul, sub_div, sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp hsmul).elim
      (fun hsc ↦ sub_eq_zero.mp (by
        by_contra hne; exact div_ne_zero (mul_ne_zero hne hρ.ne') hnv.ne' hsc))
      fun hv ↦ False.elim (hv0 hv)
  have himg_sub : ι '' Icc (0 : ℝ) 1 ⊆ closedBall c ρ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (div_nonneg (mul_nonneg ht.1 hρ.le) hnv.le), div_mul_cancel₀ _ hnv.ne']
    nlinarith [ht.2]
  exact ((Set.Icc_infinite zero_lt_one).image hinj).mono himg_sub

private lemma pos_volume_ball {ρ : ℝ} (hρ : 0 < ρ) :
    0 < volume.real (ball (0 : E) ρ) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hρ⟩).ne'
    measure_ball_lt_top.ne

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma perturbedVF_injOn (f : E → E) {xstar : E} (b : ContDiffBump xstar) {c : ℝ}
    (hc : c ≠ 0) (r : ℝ) :
    InjOn (fun α ↦ perturbedVF f b c α) (closedBall xstar r) := by
  intro α₁ _ α₂ _ heq
  have hpt := congrFun heq xstar
  dsimp only at hpt
  rw [perturbedVF_eq_on_closedBall f b c α₁ (mem_closedBall_self b.rIn_pos.le),
    perturbedVF_eq_on_closedBall f b c α₂ (mem_closedBall_self b.rIn_pos.le)] at hpt
  exact sub_right_injective (smul_right_injective E (neg_ne_zero.mpr hc) hpt)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma perturbedFlow_injOn (f : E → E) (hf : ContDiff ℝ 1 f) (φ : Flow ℝ E)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {xstar : E} (b : ContDiffBump xstar) {c : ℝ} (hc : 0 < c) :
    InjOn (fun α ↦ perturbedFlow f hf φ hφ b c α) (closedBall xstar (b.rIn / 8)) := by
  intro α₁ hα₁ α₂ hα₂ heq
  have h1 : perturbedFlow f hf φ hφ b c α₁ 1 α₁ =
      perturbedFlow f hf φ hφ b c α₂ 1 α₁ := congrArg (fun ψ : Flow ℝ E ↦ ψ 1 α₁) heq
  have hx₁ : α₁ ∈ ball α₁ (b.rIn / 2) := mem_ball_self (by linarith [b.rIn_pos])
  have hx₂ : α₁ ∈ ball α₂ (b.rIn / 2) := mem_ball.mpr (by
    linarith [dist_triangle_right α₁ α₂ xstar, mem_closedBall.mp hα₁,
      mem_closedBall.mp hα₂, b.rIn_pos])
  rw [perturbedFlow_eq_exp_on_ball f hf φ hφ b hc hα₁ hx₁ zero_le_one,
    perturbedFlow_eq_exp_on_ball f hf φ hφ b hc hα₂ hx₂ zero_le_one] at h1
  simp only [sub_self, smul_zero, add_zero, mul_one] at h1
  have hdiff : (1 - Real.exp (-c)) • (α₁ - α₂) = 0 := by
    rw [sub_smul, one_smul, ← sub_eq_iff_eq_add'.mpr h1, sub_self]
  have hexp_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  exact (smul_eq_zero.mp hdiff).elim (fun hc0 ↦ by linarith) sub_eq_zero.mp

private lemma exists_uniform_stat_gap [Nontrivial E]
    {k : ℕ} {φ : Flow ℝ E} {M : Set E} {A B : Fin k → Set E} {Mtilde : Set E}
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde)
    (f : E → E) (hf : ContDiff ℝ 1 f)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {M_test : Set E} {idx : Fin k} {xstar : E} {r T c : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hc : 0 < c)
    (hball_sub : ball xstar (2 * r) ⊆ B idx \ A idx)
    (hball_test : ball xstar (2 * r) ⊆ M_test)
    (hMtest_bdd : Bornology.IsBounded M_test) :
    let b : ContDiffBump xstar := ⟨r, 2 * r, hr, by linarith⟩
    ∃ ε > 0, ∀ α ∈ closedBall xstar (r / 8),
      ε ≤ statisticalError φ (perturbedFlow f hf φ hφ b c α) T M_test := by
  intro b
  let ψ₀ : E → ℝ := fun α ↦
    slicedWassersteinOne (occupationMeasure φ α T) (occupationMeasure (Flow.id ℝ E) α T)
  obtain ⟨α_min, hα_min_mem, hα_min⟩ := (isCompact_closedBall xstar (r / 8)).exists_isMinOn
    ⟨xstar, mem_closedBall_self (by linarith)⟩
    (continuous_slicedWassersteinOne_occupationMeasure φ (Flow.id ℝ E) hT).continuousOn
  have hψ₀_pos : ∀ α ∈ closedBall xstar (r / 8), 0 < ψ₀ α := fun α hα ↦ by
    refine lt_of_le_of_ne (slicedWassersteinOne_nonneg _ _) (fun heq ↦ ?_)
    have hocc := (slicedWassersteinOne_occupationMeasure_eq_zero_iff φ (Flow.id ℝ E) α α hT).mp
      heq.symm
    have hcont_dist : Continuous (fun y : E ↦ dist y α) := continuous_id.dist continuous_const
    have hdist_int : ∫ y, dist y α ∂occupationMeasure φ α T =
        ∫ y, dist y α ∂occupationMeasure (Flow.id ℝ E) α T := by rw [hocc]
    rw [integral_occupationMeasure_eq φ α hT hcont_dist,
      integral_occupationMeasure_eq (Flow.id ℝ E) α hT hcont_dist] at hdist_int
    have hid_zero : (∫ s in (0 : ℝ)..T, dist (Flow.id ℝ E s α) α) = 0 := by simp
    rw [hid_zero, smul_zero, smul_eq_zero, inv_eq_zero] at hdist_int
    have hcont_d : Continuous (fun s : ℝ ↦ dist (φ s α) α) :=
      (φ.continuous continuous_id continuous_const).dist continuous_const
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hcont_d.intervalIntegrable 0 T)).mp (hdist_int.resolve_left hT.ne')
    have hhalf_eq : φ (T / 2) α = α := by
      by_contra hne
      have hpos_d : 0 < dist (φ (T / 2) α) α := dist_pos.mpr hne
      obtain ⟨δ₀, hδ₀, hball_d⟩ := Metric.continuousAt_iff.mp
        (hcont_d.continuousAt (x := T / 2)) (dist (φ (T / 2) α) α / 2) (half_pos hpos_d)
      let S : Set ℝ := Ioo 0 T ∩ ball (T / 2) δ₀
      have hS_pos : 0 < volume S := (isOpen_Ioo.inter isOpen_ball).measure_pos volume
        ⟨T / 2, ⟨half_pos hT, half_lt_self hT⟩, mem_ball_self hδ₀⟩
      have hsub_null : volume.restrict (Ioc 0 T ∪ Ioc T 0) {s | dist (φ s α) α ≠ 0} = 0 :=
        ae_iff.mp hae
      have hS_zero : volume.restrict (Ioc 0 T ∪ Ioc T 0) S = 0 :=
        measure_mono_null (t := {s | dist (φ s α) α ≠ 0}) (fun s hs h0 ↦ by
          have h1 := hball_d hs.2
          rw [Real.dist_eq, h0, zero_sub, abs_neg, abs_of_pos hpos_d] at h1; linarith) hsub_null
      rw [Measure.restrict_apply (isOpen_Ioo.inter isOpen_ball).measurableSet,
        inter_eq_left.mpr (fun s hs ↦ Or.inl ⟨hs.1.1, hs.1.2.le⟩)] at hS_zero
      exact hS_pos.ne' hS_zero
    have hiter : ∀ n : ℕ, φ ((n : ℝ) * (T / 2)) α = α := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, φ.map_add, hhalf_eq, ih]
    have hα_om : α ∈ φ.omegaLimitPt α := by
      rw [Flow.mem_omegaLimitPt_iff_exists_seq]
      exact ⟨fun n : ℕ ↦ (n : ℝ) * (T / 2),
        tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hT),
        by simpa only [hiter] using tendsto_const_nhds⟩
    have hα_ball : α ∈ ball xstar (2 * r) :=
      mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hα) (by linarith))
    have hα_mem := (hball_sub hα_ball).1
    rw [(hdecomp.isAttractor idx).basin_eq] at hα_mem
    exact (hball_sub hα_ball).2 (hα_mem.2 hα_om)
  let η₀ : ℝ := ψ₀ α_min
  have hη₀_pos : 0 < η₀ := hψ₀_pos α_min hα_min_mem
  have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall xstar (r / 4))).uniformContinuousOn_of_continuous φ.cont'.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (η₀ / 4) (by positivity)
  let δ : ℝ := min (r / 8) (min δ₁ (η₀ / 4))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min hδ₁_pos (by positivity))
  let ε : ℝ := (η₀ / 2) * volume.real (ball (0 : E) δ)
  refine ⟨ε, mul_pos (half_pos hη₀_pos) (pos_volume_ball hδ_pos), fun α hα ↦ ?_⟩
  let Φ := perturbedFlow f hf φ hφ b c α
  have hpt_lb : ∀ x ∈ ball α δ, η₀ / 2 ≤
      slicedWassersteinOne (occupationMeasure φ x T) (occupationMeasure Φ x T) := fun x hx ↦ by
    have hx_dist : dist x α < δ := mem_ball.mp hx
    have hx_cb : x ∈ closedBall xstar (r / 4) := mem_closedBall.mpr (by
      linarith [dist_triangle x α xstar, mem_closedBall.mp hα,
        hx_dist.trans_le (min_le_left _ _)])
    have hα_cb : α ∈ closedBall xstar (r / 4) :=
      mem_closedBall.mpr (by linarith [mem_closedBall.mp hα])
    have hx_half : x ∈ ball α (b.rIn / 2) := mem_ball.mpr (by
      change dist x α < r / 2; linarith [hx_dist.trans_le (min_le_left _ _)])
    have hsw_le {ψ₁ ψ₂ : Flow ℝ E} {u v : E} {C : ℝ} (hC : 0 ≤ C)
        (hd : ∀ s ∈ Icc 0 T, dist (ψ₁ s u) (ψ₂ s v) ≤ C) :
        slicedWassersteinOne (occupationMeasure ψ₁ u T) (occupationMeasure ψ₂ v T) ≤ C := by
      have := isProbabilityMeasure_occupationMeasure ψ₁ u hT
      have := isProbabilityMeasure_occupationMeasure ψ₂ v hT
      rw [slicedWassersteinOne_def]
      exact ENNReal.toReal_le_of_le_ofReal hC
        ((MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist 1 _ _).trans
          (wassersteinEDist_occupationMeasure_le_of_forall_dist_le hT hd))
    have hsw₁ := hsw_le (by positivity) fun s hs ↦ (hδ₁ (s, x) ⟨hs, hx_cb⟩ (s, α) ⟨hs, hα_cb⟩
      (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hsw₂ := hsw_le (ψ₁ := Φ) (ψ₂ := Flow.id ℝ E) (u := x) (v := α) (C := η₀ / 4)
        (by positivity) fun s hs ↦ by
      rw [Flow.id_apply, id_eq, perturbedFlow_eq_exp_on_ball f hf φ hφ b hc hα hx_half hs.1,
        dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-c * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hs.1)
      calc Real.exp (-c * s) * ‖x - α‖ ≤ 1 * dist x α := by
            rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right hexp_le dist_nonneg
        _ ≤ η₀ / 4 := (one_mul (dist x α)).symm ▸ hx_dist.le.trans
            ((min_le_right _ _).trans (min_le_right _ _))
    let img (ψ : Flow ℝ E) (y : E) : Set E := (fun s ↦ ψ s y) '' Icc 0 T
    have himg_cpt (ψ : Flow ℝ E) (y : E) : IsCompact (img ψ y) :=
      isCompact_Icc.image (ψ.continuous continuous_id continuous_const)
    obtain ⟨R, hR⟩ := (((himg_cpt φ α).union (himg_cpt φ x)).union
      ((himg_cpt Φ x).union (himg_cpt (Flow.id ℝ E) α))).isBounded.subset_closedBall (0 : E)
    have hsupp {ψ : Flow ℝ E} {y : E} (hsub : img ψ y ⊆ closedBall 0 R) :
        occupationMeasure ψ y T (closedBall 0 R)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsub)
        (occupationMeasure_compl_image_eq_zero ψ y T)
    have hR₁ := hsupp (subset_union_left.trans (subset_union_left.trans hR))
    have hR₂ := hsupp (subset_union_right.trans (subset_union_left.trans hR))
    have hR₃ := hsupp (subset_union_left.trans (subset_union_right.trans hR))
    have hR₄ := hsupp (subset_union_right.trans (subset_union_right.trans hR))
    have := isProbabilityMeasure_occupationMeasure φ α hT
    have := isProbabilityMeasure_occupationMeasure φ x hT
    have := isProbabilityMeasure_occupationMeasure Φ x hT
    have := isProbabilityMeasure_occupationMeasure (Flow.id ℝ E) α hT
    have ht1 := slicedWassersteinOne_triangle hR₁ hR₂ hR₄
    have ht2 := slicedWassersteinOne_triangle hR₂ hR₃ hR₄
    have hcomm := slicedWassersteinOne_comm (occupationMeasure φ α T) (occupationMeasure φ x T)
    have hψ_lb : η₀ ≤ ψ₀ α := hα_min hα
    dsimp only [ψ₀] at hψ_lb
    linarith
  have hball_sub_test : ball α δ ⊆ M_test := fun x hx ↦ hball_test (mem_ball.mpr (by
    linarith [dist_triangle x α xstar, (mem_ball.mp hx).trans_le (min_le_left _ _),
      mem_closedBall.mp hα]))
  have hint_Mtest : IntegrableOn (fun x ↦
      slicedWassersteinOne (occupationMeasure φ x T) (occupationMeasure Φ x T)) M_test := by
    obtain ⟨R, hR⟩ := hMtest_bdd.subset_closedBall (0 : E)
    have hcont := continuous_slicedWassersteinOne_occupationMeasure φ Φ hT
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hle_int := (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
    (hint_Mtest.mono_set hball_sub_test) measurableSet_ball hpt_lb).trans
    (setIntegral_mono_set hint_Mtest
      (Eventually.of_forall fun _ ↦ slicedWassersteinOne_nonneg _ _)
      (Eventually.of_forall fun _ hx ↦ hball_sub_test hx))
  have hconst_eq : ∫ _ in ball α δ, (η₀ / 2) = ε := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
      Measure.addHaar_ball_center volume α δ]; rfl
  change ε ≤ statisticalError φ Φ T M_test
  rw [statisticalError_def]; linarith

/-- Explicit infinite $C^1$ bump-perturbation family `G` achieving zero statistical error on
`M_train` and uniform statistical gap `ε > 0` on `M_test`. -/
theorem exists_infinite_perturbedVF_stat_gap [Nontrivial E]
    {k : ℕ} {φ : Flow ℝ E} {M : Set E} {A B : Fin k → Set E} {Mtilde : Set E}
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde)
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {M_train M_test : Set E} {idx : Fin k} {xstar : E} {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T)
    (hball_sub : ball xstar (2 * r) ⊆ B idx \ A idx)
    (hball_test : ball xstar (2 * r) ⊆ M_test)
    (hMtest_bdd : Bornology.IsBounded M_test)
    (hMtrain_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M_train, φ t x ∈ M_train)
    (hMtrain_disj : Disjoint M_train (ball xstar (2 * r))) :
    ∃ (G : Set (E → E)) (H₀ : Set (Flow ℝ E)) (ε : ℝ),
      0 < ε ∧ G.Infinite ∧ H₀.Infinite ∧ H₀ ⊆ contDiffOneFlows E ∧
      (∀ g ∈ G, ContDiff ℝ 1 g) ∧
      (∀ ψ ∈ H₀, statisticalError φ ψ T M_train = 0 ∧ ε ≤ statisticalError φ ψ T M_test) ∧
      (∀ g ∈ G, ∃ ψ ∈ H₀, ∀ x t, HasDerivAt (fun s ↦ ψ s x) (g (ψ t x)) t) := by
  let b : ContDiffBump xstar := ⟨r, 2 * r, hr, by linarith⟩
  obtain ⟨ε, hε_pos, hε⟩ :=
    exists_uniform_stat_gap hdecomp f hf hφ hr hT zero_lt_one hball_sub hball_test hMtest_bdd
  let K₀ : Set E := closedBall xstar (r / 8)
  have hK₀_inf : K₀.Infinite := infinite_closedBall_of_pos xstar (by positivity)
  refine ⟨(fun α ↦ perturbedVF f b 1 α) '' K₀,
    (fun α ↦ perturbedFlow f hf φ hφ b 1 α) '' K₀, ε, hε_pos,
    hK₀_inf.image (perturbedVF_injOn f b one_ne_zero (r / 8)),
    hK₀_inf.image (perturbedFlow_injOn f hf φ hφ b zero_lt_one), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨α, -, rfl⟩; exact perturbedFlow_mem_contDiffOneFlows f hf φ hφ b 1 α
  · rintro _ ⟨α, -, rfl⟩; exact contDiff_perturbedVF hf b 1 α
  · rintro _ ⟨α, hα, rfl⟩
    exact ⟨statisticalError_perturbedFlow_train_eq_zero f hf φ hφ b 1 α hMtrain_inv hMtrain_disj,
      hε α hα⟩
  · rintro _ ⟨α, hα, rfl⟩
    exact ⟨perturbedFlow f hf φ hφ b 1 α, ⟨α, hα, rfl⟩,
      hasDerivAt_perturbedFlow f hf φ hφ b 1 α⟩

/-- **Theorem 4.2, statistical non-learnability**: `contDiffOneFlows E` is
not strictly learnable with respect to $\mathcal{E}_{\mathrm{stat}}$. -/
theorem not_isStrictlyLearnableStat_contDiffOne [Nontrivial E]
    {k : ℕ} {φ : Flow ℝ E} {M : Set E} {A B : Fin k → Set E} {Mtilde : Set E}
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde)
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {M_train M_test : Set E} {idx : Fin k} {xstar : E} {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T)
    (hball_sub : ball xstar (2 * r) ⊆ B idx \ A idx)
    (hball_test : ball xstar (2 * r) ⊆ M_test)
    (hMtest_bdd : Bornology.IsBounded M_test)
    (hMtrain_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M_train, φ t x ∈ M_train)
    (hMtrain_disj : Disjoint M_train (ball xstar (2 * r))) :
    ¬ IsStrictlyLearnableStat φ (contDiffOneFlows E) M_train M_test T ∧
    ∃ (H₀ : Set (Flow ℝ E)) (ε : ℝ),
      0 < ε ∧ H₀.Infinite ∧ H₀ ⊆ contDiffOneFlows E ∧
      ∀ ψ ∈ H₀, statisticalError φ ψ T M_train = 0 ∧ ε ≤ statisticalError φ ψ T M_test := by
  obtain ⟨_, H₀, ε, hε_pos, _, hH₀_inf, hH₀_sub, _, hH₀_err, _⟩ :=
    exists_infinite_perturbedVF_stat_gap hdecomp hf hφ hr hT hball_sub hball_test hMtest_bdd
      hMtrain_inv hMtrain_disj
  refine ⟨fun hstrict ↦ ?_, H₀, ε, hε_pos, hH₀_inf, hH₀_sub, hH₀_err⟩
  obtain ⟨ψ, hψ⟩ := hH₀_inf.nonempty
  linarith [hstrict ψ (hH₀_sub hψ) (hH₀_err ψ hψ).1, (hH₀_err ψ hψ).2]

private lemma topologicalError_ge_of_agree_zero_on_ball
    (φ φR : Flow ℝ E) {M_test : Set E} (α : E) {ρ epsLam epsDist : ℝ}
    (hsub : ball α ρ ⊆ M_test) (hMtest_pos : 0 < volume.real M_test)
    (hzero : ∀ x ∈ ball α ρ, topologicalAgreeIndicator φ φR epsLam epsDist x = 0) :
    volume.real (ball (0 : E) ρ) / volume.real M_test ≤
      topologicalError φ φR epsLam epsDist M_test := by
  have hlt : volume M_test < ⊤ := (ENNReal.toReal_pos_iff.mp hMtest_pos).2
  have hvol_eq : volume.real (ball α ρ) = volume.real (ball (0 : E) ρ) := by
    simp only [Measure.real_def, Measure.addHaar_ball_center]
  have hratio_le : volume.real (ball (0 : E) ρ) / volume.real M_test ≤ 1 :=
    hvol_eq ▸ (div_le_one hMtest_pos).mpr (ENNReal.toReal_mono hlt.ne (measure_mono hsub))
  rw [topologicalError_def]
  by_cases hint : IntegrableOn (topologicalAgreeIndicator φ φR epsLam epsDist) M_test
  · have hsplit := integral_add_compl (μ := volume.restrict M_test)
      (measurableSet_ball (x := α) (ε := ρ)) hint
    have hzero_int : ∫ x in ball α ρ, topologicalAgreeIndicator φ φR epsLam epsDist x
        ∂volume.restrict M_test = 0 := by
      rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hsub]
      exact setIntegral_eq_zero_of_forall_eq_zero hzero
    have hlt_diff : volume (M_test \ ball α ρ) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono sdiff_subset) hlt).ne
    have hrest_le : ∫ x in (ball α ρ)ᶜ, topologicalAgreeIndicator φ φR epsLam epsDist x
        ∂volume.restrict M_test ≤ volume.real (M_test \ ball α ρ) := by
      rw [Measure.restrict_restrict measurableSet_ball.compl, inter_comm, ← sdiff_eq]
      calc ∫ x in M_test \ ball α ρ, topologicalAgreeIndicator φ φR epsLam epsDist x
          ≤ ∫ _ in M_test \ ball α ρ, (1 : ℝ) := setIntegral_mono (hint.mono_set sdiff_subset)
            (integrableOn_const (hs := hlt_diff))
            (fun x ↦ by rw [topologicalAgreeIndicator_def]; split_ifs <;> norm_num)
        _ = volume.real (M_test \ ball α ρ) := by simp [Measure.real_def]
    have hadd := measure_inter_add_sdiff M_test (measurableSet_ball (x := α) (ε := ρ))
      (μ := volume)
    rw [inter_eq_right.mpr hsub] at hadd
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add measure_ball_lt_top.ne hlt_diff] at hreal
    change volume.real (ball α ρ) + volume.real (M_test \ ball α ρ) =
      volume.real M_test at hreal
    have hint_le : ∫ x in M_test, topologicalAgreeIndicator φ φR epsLam epsDist x ≤
        volume.real M_test - volume.real (ball (0 : E) ρ) := by
      rw [← hsplit, hzero_int, zero_add, ← hvol_eq]; linarith
    have hmul_le : (volume.real M_test)⁻¹ *
        ∫ x in M_test, topologicalAgreeIndicator φ φR epsLam epsDist x ≤
        1 - volume.real (ball (0 : E) ρ) / volume.real M_test := by
      calc _ ≤ (volume.real M_test)⁻¹ * (volume.real M_test - volume.real (ball (0 : E) ρ)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hMtest_pos.le)
        _ = 1 - volume.real (ball (0 : E) ρ) / volume.real M_test := by
            field_simp [hMtest_pos.ne']
    linarith
  · rw [integral_undef hint, mul_zero, sub_zero]; exact hratio_le

private lemma not_isStrictlyLearnableTop_of_disagree_on_ball [Nontrivial E]
    {φ : Flow ℝ E} {f : E → E} (hf : ContDiff ℝ 1 f)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {M_train M_test : Set E} {xstar : E} {r epsLam epsDist c : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hLam : 0 < epsLam) (hDist : 0 < epsDist)
    (hball_test : ball xstar (2 * r) ⊆ M_test) (hMtest_pos : 0 < volume.real M_test)
    (hMtrain_open : IsOpen M_train) (hMtrain_pos : 0 < volume.real M_train)
    (hMtrain_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M_train, φ t x ∈ M_train)
    (hMtrain_disj : Disjoint M_train (ball xstar (2 * r)))
    (hne : ∀ x ∈ M_train, ∀ hpos : 0 < Module.finrank ℝ E,
      lyapunovExponent φ x ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩ ≠ 0)
    (hdis : let b : ContDiffBump xstar := ⟨r, 2 * r, hr, by linarith⟩
      ∀ α ∈ closedBall xstar (r / 8), ∀ x ∈ ball α (r / 2),
        topologicalAgreeIndicator φ (perturbedFlow f hf φ hφ b c α) epsLam epsDist x = 0) :
    ¬ IsStrictlyLearnableTop φ (contDiffOneFlows E) M_train M_test epsLam epsDist ∧
    ∃ H₀ : Set (Flow ℝ E), H₀.Infinite ∧ H₀ ⊆ contDiffOneFlows E ∧
      ∀ ψ ∈ H₀, topologicalError φ ψ epsLam epsDist M_train = 0 ∧
        volume.real (ball (0 : E) (r / 2)) / volume.real M_test ≤
          topologicalError φ ψ epsLam epsDist M_test := by
  let b : ContDiffBump xstar := ⟨r, 2 * r, hr, by linarith⟩
  let K₀ : Set E := closedBall xstar (r / 8)
  let H₀ : Set (Flow ℝ E) := (fun α ↦ perturbedFlow f hf φ hφ b c α) '' K₀
  have hH₀_inf : H₀.Infinite :=
    (infinite_closedBall_of_pos xstar (by positivity)).image (perturbedFlow_injOn f hf φ hφ b hc)
  have hH₀_sub : H₀ ⊆ contDiffOneFlows E := by
    rintro _ ⟨α, -, rfl⟩; exact perturbedFlow_mem_contDiffOneFlows f hf φ hφ b c α
  have hH₀_err : ∀ ψ ∈ H₀, topologicalError φ ψ epsLam epsDist M_train = 0 ∧
      volume.real (ball (0 : E) (r / 2)) / volume.real M_test ≤
        topologicalError φ ψ epsLam epsDist M_test := by
    rintro _ ⟨α, hα, rfl⟩
    refine ⟨topologicalError_perturbedFlow_train_eq_zero f hf φ hφ b c α hMtrain_open
      hMtrain_pos hMtrain_inv hMtrain_disj hLam hDist hne,
      topologicalError_ge_of_agree_zero_on_ball φ _ α (fun x hx ↦ hball_test (mem_ball.mpr (by
        linarith [dist_triangle x α xstar, mem_ball.mp hx, mem_closedBall.mp hα])))
      hMtest_pos (hdis α hα)⟩
  refine ⟨fun hstrict ↦ ?_, H₀, hH₀_inf, hH₀_sub, hH₀_err⟩
  obtain ⟨ψ, hψ⟩ := hH₀_inf.nonempty
  have hpos_gap : 0 < volume.real (ball (0 : E) (r / 2)) / volume.real M_test :=
    div_pos (pos_volume_ball (half_pos hr)) hMtest_pos
  linarith [hstrict ψ (hH₀_sub hψ) (hH₀_err ψ hψ).1, (hH₀_err ψ hψ).2]

/-- **Theorem 4.2, topological non-learnability (small Hausdorff
tolerance)**: for $0 < \varepsilon_{d_H} < r$, all perturbed flows in the infinite family agree
with $\varphi$ on $M_{\mathrm{train}}$ and incur uniform topological error
$\mathrm{vol}(B(0, r/2)) / \mathrm{vol}(M_{\mathrm{test}}) > 0$ on $M_{\mathrm{test}}$. -/
theorem not_isStrictlyLearnableTop_contDiffOne_of_smallDist [Nontrivial E]
    {k : ℕ} {φ : Flow ℝ E} {M : Set E} {A B : Fin k → Set E} {Mtilde : Set E}
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde)
    (hM_cpt : IsCompact M) (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M)
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {M_train M_test : Set E} {idx : Fin k} {xstar : E} {r epsLam epsDist : ℝ}
    (hr : 0 < r) (hLam : 0 < epsLam) (hDist_pos : 0 < epsDist) (hDist_lt : epsDist < r)
    (hball_sub : ball xstar (2 * r) ⊆ B idx \ A idx)
    (hball_test : ball xstar (2 * r) ⊆ M_test) (hMtest_pos : 0 < volume.real M_test)
    (hMtrain_open : IsOpen M_train) (hMtrain_pos : 0 < volume.real M_train)
    (hMtrain_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M_train, φ t x ∈ M_train)
    (hMtrain_disj : Disjoint M_train (ball xstar (2 * r)))
    (hne : ∀ x ∈ M_train, ∀ hpos : 0 < Module.finrank ℝ E,
      lyapunovExponent φ x ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩ ≠ 0) :
    ¬ IsStrictlyLearnableTop φ (contDiffOneFlows E) M_train M_test epsLam epsDist ∧
    ∃ H₀ : Set (Flow ℝ E), H₀.Infinite ∧ H₀ ⊆ contDiffOneFlows E ∧
      ∀ ψ ∈ H₀, topologicalError φ ψ epsLam epsDist M_train = 0 ∧
        volume.real (ball (0 : E) (r / 2)) / volume.real M_test ≤
          topologicalError φ ψ epsLam epsDist M_test := by
  refine not_isStrictlyLearnableTop_of_disagree_on_ball hf hφ hr zero_lt_one hLam hDist_pos
    hball_test hMtest_pos hMtrain_open hMtrain_pos hMtrain_inv hMtrain_disj hne ?_
  intro b α hα x hx
  rw [topologicalAgreeIndicator_eq_zero_iff]
  rintro ⟨-, -, hhd⟩
  have hx_2r : x ∈ ball xstar (2 * r) := mem_ball.mpr (by
    linarith [dist_triangle x α xstar, mem_ball.mp hx, mem_closedBall.mp hα])
  have hx_B : x ∈ B idx := (hball_sub hx_2r).1
  have hom_ne := omegaLimitPt_nonempty_of_isCompact hM_cpt hM_inv
    ((hdecomp.isAttractor idx).basin_subset hx_B)
  have hom_sub_A : φ.omegaLimitPt x ⊆ A idx := by
    have hbeq := (hdecomp.isAttractor idx).basin_eq; rw [hbeq] at hx_B; exact hx_B.2
  rw [omegaLimitPt_perturbedFlow_eq_singleton f hf φ hφ b zero_lt_one hα hx] at hhd
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (singleton_nonempty α) hom_ne
    Bornology.isBounded_singleton (hM_cpt.isBounded.subset
      (hom_sub_A.trans (hdecomp.isAttractor idx).attractor_subset))
  obtain ⟨y, hy_om, hy_dist⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt (mem_singleton α) hhd hfin
  rw [dist_comm] at hy_dist
  have hy_ge : 2 * r ≤ dist y xstar :=
    not_lt.mp (by simpa [mem_ball] using fun hmem ↦ (hball_sub hmem).2 (hom_sub_A hy_om))
  linarith [dist_triangle y α xstar, mem_closedBall.mp hα, hDist_lt]

/-- **Theorem 4.2, topological non-learnability (arbitrary tolerances)**:
for any $\varepsilon_\lambda > 0$, $\varepsilon_{d_H} > 0$, if $|\lambda_n| \le L$ on
`ball xstar r`, taking $c = (1 + \varepsilon_\lambda)\max(L, 0) + 1$ yields an infinite family
in `contDiffOneFlows E` with zero training topological error and uniform test topological error
$\ge \mathrm{vol}(B(0, r/2)) / \mathrm{vol}(M_{\mathrm{test}}) > 0$. -/
theorem not_isStrictlyLearnableTop_contDiffOne [Nontrivial E]
    {φ : Flow ℝ E} {f : E → E} (hf : ContDiff ℝ 1 f)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {M_train M_test : Set E} {xstar : E} {r epsLam epsDist L : ℝ}
    (hr : 0 < r) (hLam : 0 < epsLam) (hDist : 0 < epsDist)
    (hlyap_bdd : ∀ x ∈ ball xstar r,
      |lyapunovExponent φ x ⟨Module.finrank ℝ E - 1, Nat.sub_lt Module.finrank_pos one_pos⟩| ≤ L)
    (hball_test : ball xstar (2 * r) ⊆ M_test) (hMtest_pos : 0 < volume.real M_test)
    (hMtrain_open : IsOpen M_train) (hMtrain_pos : 0 < volume.real M_train)
    (hMtrain_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M_train, φ t x ∈ M_train)
    (hMtrain_disj : Disjoint M_train (ball xstar (2 * r)))
    (hne : ∀ x ∈ M_train, ∀ hpos : 0 < Module.finrank ℝ E,
      lyapunovExponent φ x ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩ ≠ 0) :
    ¬ IsStrictlyLearnableTop φ (contDiffOneFlows E) M_train M_test epsLam epsDist ∧
    ∃ H₀ : Set (Flow ℝ E), H₀.Infinite ∧ H₀ ⊆ contDiffOneFlows E ∧
      ∀ ψ ∈ H₀, topologicalError φ ψ epsLam epsDist M_train = 0 ∧
        volume.real (ball (0 : E) (r / 2)) / volume.real M_test ≤
          topologicalError φ ψ epsLam epsDist M_test := by
  let c : ℝ := (1 + epsLam) * max L 0 + 1
  have hc : 0 < c := by positivity
  refine not_isStrictlyLearnableTop_of_disagree_on_ball hf hφ hr hc hLam hDist
    hball_test hMtest_pos hMtrain_open hMtrain_pos hMtrain_inv hMtrain_disj hne ?_
  intro b α hα x hx
  rw [topologicalAgreeIndicator_eq_zero_iff]
  rintro ⟨-, hrel, -⟩
  let idx : Fin (Module.finrank ℝ E) :=
    ⟨Module.finrank ℝ E - 1, Nat.sub_lt Module.finrank_pos one_pos⟩
  have hrel_idx := hrel Module.finrank_pos
  dsimp only at hrel_idx
  have hx_r : x ∈ ball xstar r := mem_ball.mpr (by
    linarith [dist_triangle x α xstar, mem_ball.mp hx, mem_closedBall.mp hα])
  rw [lyapunovExponent_perturbedFlow_eq_neg f hf φ hφ b hc hα hx idx] at hrel_idx
  have hlow : c - |lyapunovExponent φ x idx| ≤ |lyapunovExponent φ x idx - (-c)| := by
    have h1 : c ≤ |lyapunovExponent φ x idx - (-c)| + |lyapunovExponent φ x idx| := by
      calc c = |c| := (abs_of_pos hc).symm
        _ = |lyapunovExponent φ x idx - (-c) - lyapunovExponent φ x idx| := by congr 1; ring
        _ ≤ |lyapunovExponent φ x idx - (-c)| + |lyapunovExponent φ x idx| := abs_sub _ _
    linarith
  have hlam_bdd := (hlyap_bdd x hx_r).trans (le_max_left L 0)
  have hmul : (1 + epsLam) * |lyapunovExponent φ x idx| ≤ (1 + epsLam) * max L 0 :=
    mul_le_mul_of_nonneg_left hlam_bdd (by linarith)
  dsimp [c] at hlow
  linarith

end HypothesisClassAndMainTheorem

end Papers.arxiv_2402_18377
