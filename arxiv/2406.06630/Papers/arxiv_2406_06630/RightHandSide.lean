module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Continuation
public import Papers.arxiv_2406_06630.Assumptions
public import Papers.arxiv_2406_06630.Characteristics
public import Papers.arxiv_2406_06630.MaturationDelay
public import Papers.arxiv_2406_06630.MaturationFactor

import Mathlib.Topology.CompactOpen

/-!
# Stem-Cell DDE Right-Hand Side, Slicewise Lipschitz Regularity, and Equivalence

Given `IsBasicAssumptions I J x₁ x₂ b ε K q β d g` with horizon $h = b / K$, this module defines
the history domains `matureCellDomain` and `stemCellDomain`, the regulated inflow rate
$\beta(z) = \gamma(z) / g(x_1, z)$, and the functional right-hand side $F = (F_1, F_2)$ on
`ODE.IntervalH1Vec (Fin 2) (-h) 0` (index `0` is stem cells $\varphi = w$, index `1` is mature
cells $\psi = v$). Under standard Lean axioms, it proves equivalence with `\label{fullPDE}`,
local $C^0$-ball Lipschitz continuity of $F_1$, $V_\alpha$-sliced $C^0$-ball Lipschitz continuity
of $F_2$, continuity of $F$ without $V_\alpha$, `ODE.IsLocallyAlmostUniformlyLipschitz`
regularity, and the weak $H^1$-solution predicate `IsStemCellSolutionOn`.

## Source correspondence

* Bernhard Aigner and Marcus Waurick, `arXiv:2406.06630`, `\label{fullPDE}` (lines 110–115),
  `\label{DefG}` & `\label{IVP}` (lines 186–223), Lemmas 3.11–3.12 & `\label{localExistence}`
  proof (lines 524–625). Source discrepancies: None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_06630

local instance instArxiv2406RightHandSideIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private abbrev H1Vec (b K : ℝ) := ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0
private abbrev HistIcc (b K : ℝ) := Icc (-maturationHorizon b K) 0

/-! ### 1. History Domains and Compact $C^0$-Ball Enclosures -/

section HistoryDomains
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

/-- History domain where coordinate `1` (mature cells) maps `[-h, 0]` into `I`. -/
def matureCellDomain (I : Set ℝ) {b K : ℝ} (hneg : -maturationHorizon b K < 0) :
    Set (ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :=
  {Φ | ∀ s : Icc (-maturationHorizon b K) 0, ODE.intervalH1VecRepL hneg Φ s 1 ∈ I}
theorem matureCellDomain_def (I : Set ℝ) {b K : ℝ} (hneg : -maturationHorizon b K < 0) :
    matureCellDomain I hneg =
      {Φ | ∀ s : Icc (-maturationHorizon b K) 0, ODE.intervalH1VecRepL hneg Φ s 1 ∈ I} := by rfl
@[simp, grind =] theorem mem_matureCellDomain_iff {hneg : -maturationHorizon b K < 0}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0} :
    Φ ∈ matureCellDomain I hneg ↔
      ∀ s : Icc (-maturationHorizon b K) 0, ODE.intervalH1VecRepL hneg Φ s 1 ∈ I := by rfl

/-- Range-inclusion characterization of `matureCellDomain` on coordinate `1`. -/
theorem mem_matureCellDomain_iff_range_subset {hneg : -maturationHorizon b K < 0}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0} :
    Φ ∈ matureCellDomain I hneg ↔
      Set.range (TauCeti.W1p.intervalRepresentativeL hneg (Φ 1)) ⊆ I := by
  simp only [mem_matureCellDomain_iff, ODE.intervalH1VecRepL_apply, Set.range_subset_iff]

/-- History domain where both coordinates `0` and `1` map `[-h, 0]` into `I`. -/
def stemCellDomain (I : Set ℝ) {b K : ℝ} (hneg : -maturationHorizon b K < 0) :
    Set (ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :=
  {Φ | ∀ s : Icc (-maturationHorizon b K) 0,
    ODE.intervalH1VecRepL hneg Φ s 0 ∈ I ∧ ODE.intervalH1VecRepL hneg Φ s 1 ∈ I}
theorem stemCellDomain_def (I : Set ℝ) {b K : ℝ} (hneg : -maturationHorizon b K < 0) :
    stemCellDomain I hneg = {Φ | ∀ s : Icc (-maturationHorizon b K) 0,
      ODE.intervalH1VecRepL hneg Φ s 0 ∈ I ∧ ODE.intervalH1VecRepL hneg Φ s 1 ∈ I} := by rfl
@[simp, grind =] theorem mem_stemCellDomain_iff {hneg : -maturationHorizon b K < 0}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0} :
    Φ ∈ stemCellDomain I hneg ↔ ∀ s : Icc (-maturationHorizon b K) 0,
      ODE.intervalH1VecRepL hneg Φ s 0 ∈ I ∧ ODE.intervalH1VecRepL hneg Φ s 1 ∈ I := by rfl

/-- Inclusion `stemCellDomain I hneg ⊆ matureCellDomain I hneg`. -/
theorem stemCellDomain_subset_matureCellDomain (I : Set ℝ) {b K : ℝ}
    (hneg : -maturationHorizon b K < 0) : stemCellDomain I hneg ⊆ matureCellDomain I hneg :=
  fun _ hΦ ↦ mem_matureCellDomain_iff.mpr fun s ↦ (mem_stemCellDomain_iff.mp hΦ s).2

@[simp] theorem matureCellDomain_univ {b K : ℝ} (hneg : -maturationHorizon b K < 0) :
    matureCellDomain univ hneg = univ :=
  eq_univ_iff_forall.mpr fun _ ↦ mem_matureCellDomain_iff.mpr fun _ ↦ mem_univ _

@[simp] theorem stemCellDomain_univ {b K : ℝ} (hneg : -maturationHorizon b K < 0) :
    stemCellDomain univ hneg = univ :=
  eq_univ_iff_forall.mpr fun _ ↦ mem_stemCellDomain_iff.mpr fun _ ↦ ⟨mem_univ _, mem_univ _⟩

private lemma isOpen_coord_mapsTo (hI : IsOpen I)
    (hneg : -maturationHorizon b K < 0) (i : Fin 2) :
    IsOpen {Φ : H1Vec b K | ∀ s : HistIcc b K, ODE.intervalH1VecRepL hneg Φ s i ∈ I} := by
  have hpre : {Φ : H1Vec b K | ∀ s : HistIcc b K, ODE.intervalH1VecRepL hneg Φ s i ∈ I} =
      (fun Φ ↦ TauCeti.W1p.intervalRepresentativeL hneg (Φ i)) ⁻¹'
        {φ : C(HistIcc b K, ℝ) | range φ ⊆ I} := by
    ext Φ; simp only [mem_ofPred_eq, mem_preimage, ODE.intervalH1VecRepL_apply, range_subset_iff]
  exact hpre ▸ (ContinuousMap.isOpen_setOfPred_range_subset hI).preimage
    ((TauCeti.W1p.intervalRepresentativeL hneg).continuous.comp (PiLp.continuous_apply 2 _ i))

/-- Whenever `I` is open, `matureCellDomain I hneg` is open in $H^1(-h, 0; \mathbb{R}^2)$. -/
theorem isOpen_matureCellDomain (hI : IsOpen I) (hneg : -maturationHorizon b K < 0) :
    IsOpen (matureCellDomain I hneg) := isOpen_coord_mapsTo hI hneg 1

/-- Whenever `I` is open, `stemCellDomain I hneg` is open in $H^1(-h, 0; \mathbb{R}^2)$. -/
theorem isOpen_stemCellDomain (hI : IsOpen I) (hneg : -maturationHorizon b K < 0) :
    IsOpen (stemCellDomain I hneg) := by
  have heq : stemCellDomain I hneg =
      {Φ | ∀ s : HistIcc b K, ODE.intervalH1VecRepL hneg Φ s 0 ∈ I} ∩
        {Φ | ∀ s : HistIcc b K, ODE.intervalH1VecRepL hneg Φ s 1 ∈ I} := by
    ext Φ; simp only [mem_stemCellDomain_iff, mem_inter_iff, mem_ofPred_eq, forall_and]
  exact heq ▸ (isOpen_coord_mapsTo hI hneg 0).inter (isOpen_coord_mapsTo hI hneg 1)

private lemma dist_rep_coord_le_dist_vecRep (hneg : -maturationHorizon b K < 0)
    (Ψ Φ : H1Vec b K) (i : Fin 2) :
    dist (TauCeti.W1p.intervalRepresentativeL hneg (Ψ i))
      (TauCeti.W1p.intervalRepresentativeL hneg (Φ i)) ≤
      dist (ODE.intervalH1VecRepL hneg Ψ) (ODE.intervalH1VecRepL hneg Φ) := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s ↦ ?_
  simpa only [ContinuousMap.sub_apply, Pi.sub_apply, ODE.intervalH1VecRepL_apply] using
    (norm_le_pi_norm ((ODE.intervalH1VecRepL hneg Ψ - ODE.intervalH1VecRepL hneg Φ) s) i).trans
      ((ODE.intervalH1VecRepL hneg Ψ - ODE.intervalH1VecRepL hneg Φ).norm_coe_le_norm s)

/-- Compact-interval enclosure on `ODE.c0Ball` around any `Φ ∈ matureCellDomain`. -/
theorem exists_c0Ball_Icc_subset_matureCellDomain
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) {hneg : -maturationHorizon b K < 0}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : Φ ∈ matureCellDomain I hneg) :
    ∃ δ c₁ c₂ : ℝ, 0 < δ ∧ c₁ ≤ c₂ ∧ Icc c₁ c₂ ⊆ I ∧
      ODE.c0Ball hneg Φ δ ⊆ matureCellDomain I hneg ∧
      ∀ Ψ ∈ ODE.c0Ball hneg Φ δ, ∀ s : Icc (-maturationHorizon b K) 0,
        ODE.intervalH1VecRepL hneg Ψ s 1 ∈ Icc c₁ c₂ := by
  obtain ⟨δ, c₁, c₂, hδ, hc, hIcc, hball⟩ := exists_delta_Icc_subset_of_range_subset h_basic
    (mem_matureCellDomain_iff_range_subset.mp hΦ)
  have hencl : ∀ Ψ ∈ ODE.c0Ball hneg Φ δ, ∀ s : HistIcc b K,
      ODE.intervalH1VecRepL hneg Ψ s 1 ∈ Icc c₁ c₂ := fun Ψ hΨ s ↦
    ODE.intervalH1VecRepL_apply hneg Ψ s 1 ▸ hball (Ψ 1)
      ((dist_rep_coord_le_dist_vecRep hneg Ψ Φ 1).trans (ODE.mem_c0Ball_iff.mp hΨ).le) s
  exact ⟨δ, c₁, c₂, hδ, hc, hIcc,
    fun Ψ hΨ ↦ mem_matureCellDomain_iff.mpr fun s ↦ hIcc (hencl Ψ hΨ s), hencl⟩

/-- Compact-interval enclosure on `ODE.c0Ball` around any `Φ ∈ stemCellDomain`. -/
theorem exists_c0Ball_Icc_subset_stemCellDomain
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) {hneg : -maturationHorizon b K < 0}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : Φ ∈ stemCellDomain I hneg) :
    ∃ δ c₁ c₂ : ℝ, 0 < δ ∧ c₁ ≤ c₂ ∧ Icc c₁ c₂ ⊆ I ∧
      ODE.c0Ball hneg Φ δ ⊆ stemCellDomain I hneg ∧
      ∀ Ψ ∈ ODE.c0Ball hneg Φ δ, ∀ s : Icc (-maturationHorizon b K) 0,
        ODE.intervalH1VecRepL hneg Ψ s 1 ∈ Icc c₁ c₂ := by
  have hr₀ : Set.range (TauCeti.W1p.intervalRepresentativeL hneg (Φ 0)) ⊆ I :=
    Set.range_subset_iff.mpr fun s ↦ by
      simpa only [ODE.intervalH1VecRepL_apply] using (mem_stemCellDomain_iff.mp hΦ s).1
  obtain ⟨δ₀, _, _, hδ₀, -, haI, hb₀⟩ := exists_delta_Icc_subset_of_range_subset h_basic hr₀
  obtain ⟨δ₁, c₁, c₂, hδ₁, hc, hIcc, -, hencl₁⟩ := exists_c0Ball_Icc_subset_matureCellDomain
    h_basic (stemCellDomain_subset_matureCellDomain I hneg hΦ)
  have hm : ∀ {Ψ}, Ψ ∈ ODE.c0Ball hneg Φ (min δ₀ δ₁) → Ψ ∈ ODE.c0Ball hneg Φ δ₁ := fun h ↦
    ODE.mem_c0Ball_iff.mpr ((ODE.mem_c0Ball_iff.mp h).trans_le (min_le_right _ _))
  refine ⟨min δ₀ δ₁, c₁, c₂, lt_min hδ₀ hδ₁, hc, hIcc, fun Ψ hΨ ↦ ?_, fun Ψ hΨ ↦ hencl₁ Ψ (hm hΨ)⟩
  refine mem_stemCellDomain_iff.mpr fun s ↦ ⟨?_, hIcc (hencl₁ Ψ (hm hΨ) s)⟩
  rw [ODE.intervalH1VecRepL_apply]
  exact haI (hb₀ (Ψ 0) ((dist_rep_coord_le_dist_vecRep hneg Ψ Φ 0).trans
    ((ODE.mem_c0Ball_iff.mp hΨ).le.trans (min_le_left _ _))) s)

end HistoryDomains

/-! ### 2. Regulated Inflow Rate, DDE Right-Hand Side, and Transport-Model Equivalence -/

section RightHandSideDefs
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β γ : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

/-- Regulated progenitor maturation inflow coefficient $\beta(z) = \gamma(z) / g(x_1, z)$. -/
def regulatedInflowRate (γ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (x₁ z : ℝ) : ℝ := γ z / g (x₁, z)
theorem regulatedInflowRate_def (γ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (x₁ : ℝ) :
    regulatedInflowRate γ g x₁ = fun z ↦ γ z / g (x₁, z) := by rfl
@[simp, grind =] theorem regulatedInflowRate_apply (γ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (x₁ z : ℝ) :
    regulatedInflowRate γ g x₁ z = γ z / g (x₁, z) := by rfl

/-- Under `IsBasicAssumptions`, any `γ` that is `LocallyLipschitzOn I` induces a locally
Lipschitz regulated inflow rate `z ↦ γ z / g (x₁, z)` on `I`. -/
theorem locallyLipschitzOn_regulatedInflowRate
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (hγ : LocallyLipschitzOn I γ) :
    LocallyLipschitzOn I (regulatedInflowRate γ g x₁) := by
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  have hx₁_cb := h_basic.Icc_subset_closedBall (left_mem_Icc.mpr h_basic.lt_x.le)
  have hx₁_J := h_basic.closedBall_subset_J hx₁_cb; have hK := h_basic.pos_K.le
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hball_I⟩ := Metric.isOpen_iff.mp h_basic.isOpen_I z₀ hz₀
  let t : Set ℝ := Metric.closedBall z₀ (r / 2)
  have ht_I : t ⊆ I := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball_I
  obtain ⟨L_γ, hL_γ⟩ :=
    (hγ.mono ht_I).exists_lipschitzOnWith_of_compact (isCompact_closedBall z₀ (r / 2))
  obtain ⟨z_m, -, hz_m⟩ := (isCompact_closedBall z₀ (r / 2)).exists_isMaxOn
    ⟨z₀, Metric.mem_closedBall_self (half_pos hr_pos).le⟩ hL_γ.continuousOn.abs
  let M_γ : ℝ := |γ z_m|; have hMγ : 0 ≤ M_γ := abs_nonneg _
  let Lval : ℝ := ((L_γ : ℝ) * K + M_γ * (L_g : ℝ)) / ε ^ 2
  refine ⟨⟨Lval, by positivity⟩, t,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z₀ (half_pos hr_pos)),
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hg1 := h_basic.g_bounds x₁ hx₁_cb z₁ (ht_I hz₁)
  have hg2 := h_basic.g_bounds x₁ hx₁_cb z₂ (ht_I hz₂)
  have hg1_pos := h_basic.pos_eps.trans_le hg1.1; have hg2_pos := h_basic.pos_eps.trans_le hg2.1
  have hγ_sub : |γ z₁ - γ z₂| ≤ (L_γ : ℝ) * |z₁ - z₂| := by
    simpa only [Real.dist_eq] using hL_γ.dist_le_mul z₁ hz₁ z₂ hz₂
  have hg_sub : |g (x₁, z₁) - g (x₁, z₂)| ≤ (L_g : ℝ) * |z₁ - z₂| := by
    simpa only [Real.dist_eq, dist_prod_same_left] using
      hg_lip.dist_le_mul (x₁, z₁) ⟨hx₁_J, ht_I hz₁⟩ (x₁, z₂) ⟨hx₁_J, ht_I hz₂⟩
  rw [Real.dist_eq, Real.dist_eq, regulatedInflowRate_apply, regulatedInflowRate_apply,
    show γ z₁ / g (x₁, z₁) - γ z₂ / g (x₁, z₂) =
      ((γ z₁ - γ z₂) * g (x₁, z₂) + γ z₂ * (g (x₁, z₂) - g (x₁, z₁))) /
        (g (x₁, z₁) * g (x₁, z₂)) by field_simp [hg1_pos.ne', hg2_pos.ne']; ring,
    abs_div, abs_of_pos (mul_pos hg1_pos hg2_pos)]
  have htri := abs_add_le ((γ z₁ - γ z₂) * g (x₁, z₂)) (γ z₂ * (g (x₁, z₂) - g (x₁, z₁)))
  rw [abs_mul, abs_mul, abs_of_pos hg2_pos, abs_sub_comm (g (x₁, z₂))] at htri
  have hnum : |(γ z₁ - γ z₂) * g (x₁, z₂) + γ z₂ * (g (x₁, z₂) - g (x₁, z₁))| ≤
      ((L_γ : ℝ) * K + M_γ * (L_g : ℝ)) * |z₁ - z₂| :=
    (htri.trans (add_le_add (mul_le_mul hγ_sub hg2.2 hg2_pos.le (by positivity))
      (mul_le_mul (isMaxOn_iff.mp hz_m z₂ hz₂) hg_sub (abs_nonneg _) hMγ))).trans_eq (by ring)
  have hden : ε ^ 2 ≤ g (x₁, z₁) * g (x₁, z₂) := by
    linarith [sq ε, mul_le_mul hg1.1 hg2.1 h_basic.pos_eps.le hg1_pos.le]
  have hdiv := div_le_div₀ (by positivity) hnum (sq_pos_of_pos h_basic.pos_eps) hden
  change _ ≤ Lval * |z₁ - z₂|; exact hdiv.trans_eq (by dsimp only [Lval]; ring)

/-- Substituting `regulatedInflowRate γ g x₁` for `β` preserves `IsBasicAssumptions`. -/
theorem IsBasicAssumptions.regulatedInflowRate
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (hγ : LocallyLipschitzOn I γ) :
    IsBasicAssumptions I J x₁ x₂ b ε K q (Papers.arxiv_2406_06630.regulatedInflowRate γ g x₁)
      d g :=
  let hb := isBasicAssumptions_iff.mp h_basic
  isBasicAssumptions_iff.mpr ⟨hb.1, hb.2.1, hb.2.2.1,
    ⟨hb.2.2.2.1.1, locallyLipschitzOn_regulatedInflowRate h_basic hγ⟩, hb.2.2.2.2⟩

/-- First component $F_1(\varphi, \psi) = q(\psi(0))\,\varphi(0)$ of the stem-cell DDE RHS. -/
def stemCellRHS₁ (q : ℝ → ℝ) {b K : ℝ} (hneg : -maturationHorizon b K < 0)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) : ℝ :=
  q (ODE.intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1) *
    ODE.intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 0
theorem stemCellRHS₁_def (q : ℝ → ℝ) {b K : ℝ} (hneg : -maturationHorizon b K < 0) :
    stemCellRHS₁ q hneg = fun Φ ↦
      q (ODE.intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1) *
        ODE.intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 0 := by rfl
@[simp, grind =] theorem stemCellRHS₁_apply (q : ℝ → ℝ) {b K : ℝ}
    (hneg : -maturationHorizon b K < 0)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :
    stemCellRHS₁ q hneg Φ =
      q (ODE.intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1) *
        ODE.intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 0 := by rfl

/-- Second component $F_2(\varphi, \psi)$ of the stem-cell DDE right-hand side. -/
def stemCellRHS₂ (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) : ℝ :=
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon; let τ := maturationDelayH1 h_basic (Φ 1)
  let sτ : Icc (-maturationHorizon b K) 0 := ⟨-τ, ⟨neg_le_neg
    (maturationDelayH1_mem_Icc h_basic (Φ 1)).2,
      neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic (Φ 1)).1⟩⟩
  let s0 : Icc (-maturationHorizon b K) 0 := ⟨0, right_mem_Icc.mpr hneg.le⟩
  β (evalMaturationDelay h_basic (Φ 1)) * ODE.intervalH1VecRepL hneg Φ sτ 0 *
    maturationFactor h_basic (Φ 1) - μ * ODE.intervalH1VecRepL hneg Φ s0 1
theorem stemCellRHS₂_def (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) :
    stemCellRHS₂ h_basic μ = fun Φ ↦
      let hneg := neg_lt_zero.mpr h_basic.pos_horizon; let τ := maturationDelayH1 h_basic (Φ 1)
      let sτ : Icc (-maturationHorizon b K) 0 := ⟨-τ, ⟨neg_le_neg
        (maturationDelayH1_mem_Icc h_basic (Φ 1)).2,
          neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic (Φ 1)).1⟩⟩
      let s0 : Icc (-maturationHorizon b K) 0 := ⟨0, right_mem_Icc.mpr hneg.le⟩
      β (evalMaturationDelay h_basic (Φ 1)) * ODE.intervalH1VecRepL hneg Φ sτ 0 *
        maturationFactor h_basic (Φ 1) - μ * ODE.intervalH1VecRepL hneg Φ s0 1 := by rfl
@[simp, grind =] theorem stemCellRHS₂_apply
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :
    stemCellRHS₂ h_basic μ Φ =
      let hneg := neg_lt_zero.mpr h_basic.pos_horizon; let τ := maturationDelayH1 h_basic (Φ 1)
      let sτ : Icc (-maturationHorizon b K) 0 := ⟨-τ, ⟨neg_le_neg
        (maturationDelayH1_mem_Icc h_basic (Φ 1)).2,
          neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic (Φ 1)).1⟩⟩
      let s0 : Icc (-maturationHorizon b K) 0 := ⟨0, right_mem_Icc.mpr hneg.le⟩
      β (evalMaturationDelay h_basic (Φ 1)) * ODE.intervalH1VecRepL hneg Φ sτ 0 *
        maturationFactor h_basic (Φ 1) - μ * ODE.intervalH1VecRepL hneg Φ s0 1 := by rfl

/-- Two-compartment right-hand side $F = (F_1, F_2)$ on $H^1(-h, 0; \mathbb{R}^2)$. -/
def stemCellRHS (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) : Fin 2 → ℝ :=
  Fin.cases (stemCellRHS₁ q (neg_lt_zero.mpr h_basic.pos_horizon) Φ)
    (fun _ ↦ stemCellRHS₂ h_basic μ Φ)
theorem stemCellRHS_def (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :
    stemCellRHS h_basic μ Φ = Fin.cases (stemCellRHS₁ q (neg_lt_zero.mpr h_basic.pos_horizon) Φ)
      (fun _ ↦ stemCellRHS₂ h_basic μ Φ) := by rfl
@[simp, grind =] theorem stemCellRHS_zero (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (μ : ℝ) (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :
    stemCellRHS h_basic μ Φ 0 = stemCellRHS₁ q (neg_lt_zero.mpr h_basic.pos_horizon) Φ := by rfl
@[simp, grind =] theorem stemCellRHS_one (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (μ : ℝ) (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :
    stemCellRHS h_basic μ Φ 1 = stemCellRHS₂ h_basic μ Φ := by rfl

private lemma mul_div_reassoc (a c z g₂ E μ v₀ : ℝ) :
    a / c * z * (g₂ * E) - μ * v₀ = (a * g₂ * z / c) * E - μ * v₀ := by ring

/-- When `β = regulatedInflowRate γ g x₁` and `Φ ∈ matureCellDomain`, `stemCellRHS₂` agrees
identically with the transport-reduced mature-cell equation. -/
theorem stemCellRHS₂_eq_fullPDE (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (hβ : β = regulatedInflowRate γ g x₁) (μ : ℝ)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : Φ ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    let hneg := neg_lt_zero.mpr h_basic.pos_horizon
    let φ := TauCeti.W1p.intervalRepresentativeL hneg (Φ 0)
    let ψ := TauCeti.W1p.intervalRepresentativeL hneg (Φ 1)
    let hψI := Set.range_subset_iff.mp (mem_matureCellDomain_iff_range_subset.mp hΦ)
    let τ := maturationDelay h_basic ψ hψI
    let sτ : Icc (-maturationHorizon b K) 0 := ⟨-τ,
      ⟨neg_le_neg (maturationDelay_mem_Icc h_basic ψ hψI).2,
        neg_nonpos.mpr (maturationDelay_mem_Icc h_basic ψ hψI).1⟩⟩
    let s0 : Icc (-maturationHorizon b K) 0 := ⟨0, right_mem_Icc.mpr hneg.le⟩
    stemCellRHS₂ h_basic μ Φ =
      (γ (ψ sτ) * g (x₂, ψ s0) * φ sτ / g (x₁, ψ sτ)) *
        Real.exp (∫ s in (0 : ℝ)..τ,
          (d (charFlow h_basic ψ hψI s, ψ (backTime h_basic.pos_horizon.le s)) -
            partialDerivFst g
              (charFlow h_basic ψ hψI s, ψ (backTime h_basic.pos_horizon.le s)))) -
        μ * ψ s0 := by
  intro hneg φ ψ hψI τ sτ s0
  have hrange : Set.range ψ ⊆ I := mem_matureCellDomain_iff_range_subset.mp hΦ
  let sτ' : HistIcc b K := ⟨-maturationDelayH1 h_basic (Φ 1),
    ⟨neg_le_neg (maturationDelayH1_mem_Icc h_basic (Φ 1)).2,
      neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic (Φ 1)).1⟩⟩
  have hsτ_eq : sτ' = sτ := Subtype.ext (congrArg Neg.neg (maturationDelayH1_eq h_basic hrange))
  have hev₁ : evalMaturationDelay h_basic (Φ 1) = ψ sτ :=
    (evalMaturationDelay_apply h_basic (Φ 1)).trans (congrArg ψ hsτ_eq)
  have hB : β (evalMaturationDelay h_basic (Φ 1)) = γ (ψ sτ) / g (x₁, ψ sτ) :=
    (congrArg β hev₁).trans ((congrFun hβ (ψ sτ)).trans (regulatedInflowRate_apply γ g x₁ (ψ sτ)))
  have hev₀ : ODE.intervalH1VecRepL hneg Φ sτ' 0 = φ sτ :=
    (ODE.intervalH1VecRepL_apply hneg Φ sτ' 0).trans (congrArg φ hsτ_eq)
  have hs₀ : ODE.intervalH1VecRepL hneg Φ s0 1 = ψ s0 := ODE.intervalH1VecRepL_apply hneg Φ s0 1
  have hG : maturationFactor h_basic (Φ 1) = g (x₂, ψ s0) * Real.exp (∫ s in (0 : ℝ)..τ,
      (d (charFlow h_basic ψ hψI s, ψ (backTime h_basic.pos_horizon.le s)) -
        partialDerivFst g
          (charFlow h_basic ψ hψI s, ψ (backTime h_basic.pos_horizon.le s)))) :=
    (maturationFactor_eq h_basic hrange).trans ((maturationFactorC0_def h_basic ψ hψI).trans
      (congrArg (fun x ↦ g (x₂, ψ s0) * Real.exp x) (maturationExponentC0_def h_basic ψ hψI)))
  exact (stemCellRHS₂_apply h_basic μ Φ).trans
    ((congrArg₂ (· - ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) hB hev₀) hG)
      (congrArg (μ * ·) hs₀)).trans (mul_div_reassoc _ _ _ _ _ _ _))

end RightHandSideDefs

/-! ### 3. Componentwise Lipschitz Estimates and Local Almost Uniform Lipschitz Regularity -/

section Regularity
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

private def delayPt (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (u : ODE.IntervalH1 (-maturationHorizon b K) 0) : HistIcc b K :=
  ⟨-maturationDelayH1 h_basic u, ⟨neg_le_neg (maturationDelayH1_mem_Icc h_basic u).2,
    neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic u).1⟩⟩

private lemma abs_vecRep_apply_le_of_mem_c0Ball {δ : ℝ} (hneg : -maturationHorizon b K < 0)
    (Φ : H1Vec b K) {Ψ : H1Vec b K} (hΨ : Ψ ∈ ODE.c0Ball hneg Φ δ) (s : HistIcc b K)
    (i : Fin 2) : |ODE.intervalH1VecRepL hneg Ψ s i| ≤ ‖ODE.intervalH1VecRepL hneg Φ‖ + δ := by
  have hdist : ‖ODE.intervalH1VecRepL hneg Ψ - ODE.intervalH1VecRepL hneg Φ‖ < δ := by
    simpa only [ODE.mem_c0Ball_iff, dist_eq_norm] using hΨ
  have hdiff : |ODE.intervalH1VecRepL hneg Ψ s i - ODE.intervalH1VecRepL hneg Φ s i| ≤
      ‖ODE.intervalH1VecRepL hneg Ψ - ODE.intervalH1VecRepL hneg Φ‖ := by
    simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply, Pi.sub_apply] using
      (norm_le_pi_norm ((ODE.intervalH1VecRepL hneg Ψ - ODE.intervalH1VecRepL hneg Φ) s) i).trans
        ((ODE.intervalH1VecRepL hneg Ψ - ODE.intervalH1VecRepL hneg Φ).norm_coe_le_norm s)
  have hΦ_le : |ODE.intervalH1VecRepL hneg Φ s i| ≤ ‖ODE.intervalH1VecRepL hneg Φ‖ := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (ODE.intervalH1VecRepL hneg Φ s) i).trans
      ((ODE.intervalH1VecRepL hneg Φ).norm_coe_le_norm s)
  have htri := abs_add_le (ODE.intervalH1VecRepL hneg Φ s i)
    (ODE.intervalH1VecRepL hneg Ψ s i - ODE.intervalH1VecRepL hneg Φ s i)
  rw [add_sub_cancel] at htri; linarith

private lemma abs_vecRep_sub_le_sobolev (hneg : -maturationHorizon b K < 0)
    (Ψ₁ Ψ₂ : H1Vec b K) (s : HistIcc b K) (i : Fin 2) :
    |ODE.intervalH1VecRepL hneg Ψ₁ s i - ODE.intervalH1VecRepL hneg Ψ₂ s i| ≤
      TauCeti.sobolevIntervalConst (maturationHorizon b K) * ‖Ψ₁ - Ψ₂‖ := by
  have h1 : |ODE.intervalH1VecRepL hneg Ψ₁ s i - ODE.intervalH1VecRepL hneg Ψ₂ s i| ≤
      ‖ODE.intervalH1VecRepL hneg (Ψ₁ - Ψ₂) s‖ := by
    simpa only [map_sub, ContinuousMap.sub_apply, Pi.sub_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (ODE.intervalH1VecRepL hneg (Ψ₁ - Ψ₂) s) i
  have h2 := ODE.norm_intervalH1VecRepL_apply_le hneg (Ψ₁ - Ψ₂) s
  rw [show (0 : ℝ) - (-maturationHorizon b K) = maturationHorizon b K by ring] at h2
  exact h1.trans h2

private lemma abs_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℝ) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  simpa only [abs_mul] using abs_add_le ((a₁ - a₂) * b₁) (a₂ * (b₁ - b₂))

/-- Lipschitz continuity of `stemCellRHS₁` on any `ODE.c0Ball` whose closure maps coordinate `1`
into a compact interval `[c₁, c₂] ⊆ I`. -/
theorem lipschitzOnWith_stemCellRHS₁_c0Ball_of_Icc (hq : LocallyLipschitzOn I q)
    (hneg : -maturationHorizon b K < 0)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0)
    {δ c₁ c₂ : ℝ} (hδ : 0 ≤ δ) (hc : c₁ ≤ c₂) (hIcc : Icc c₁ c₂ ⊆ I)
    (hball : ∀ Ψ ∈ ODE.c0ClosedBall hneg Φ δ, ∀ s : Icc (-maturationHorizon b K) 0,
      ODE.intervalH1VecRepL hneg Ψ s 1 ∈ Icc c₁ c₂) :
    ∃ L₁ : ℝ≥0, LipschitzOnWith L₁ (stemCellRHS₁ q hneg) (ODE.c0Ball hneg Φ δ) := by
  obtain ⟨L_q, hL_q⟩ := (hq.mono hIcc).exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨z_m, -, hz_m⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc) hL_q.continuousOn.abs
  let M_q : ℝ := |q z_m|; let M : ℝ := ‖ODE.intervalH1VecRepL hneg Φ‖ + δ
  have hM_nn : 0 ≤ M := by positivity
  let C_sob : ℝ := TauCeti.sobolevIntervalConst (maturationHorizon b K)
  have hCsob_nn : 0 ≤ C_sob := TauCeti.sobolevIntervalConst_nonneg _
  let Lval : ℝ := ((L_q : ℝ) * M + M_q) * C_sob
  let s0 : HistIcc b K := ⟨0, right_mem_Icc.mpr hneg.le⟩
  refine ⟨⟨Lval, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun Ψ₁ hΨ₁ Ψ₂ hΨ₂ ↦ ?_⟩
  have hφ₁ := hball Ψ₁ (ODE.mem_c0ClosedBall_iff.mpr (ODE.mem_c0Ball_iff.mp hΨ₁).le) s0
  have hφ₂ := hball Ψ₂ (ODE.mem_c0ClosedBall_iff.mpr (ODE.mem_c0Ball_iff.mp hΨ₂).le) s0
  have hq_sub : |q (ODE.intervalH1VecRepL hneg Ψ₁ s0 1) -
      q (ODE.intervalH1VecRepL hneg Ψ₂ s0 1)| ≤ (L_q : ℝ) * C_sob * ‖Ψ₁ - Ψ₂‖ := by
    have hq1 := hL_q.dist_le_mul _ hφ₁ _ hφ₂; rw [Real.dist_eq, Real.dist_eq] at hq1
    exact (hq1.trans (mul_le_mul_of_nonneg_left (abs_vecRep_sub_le_sobolev hneg Ψ₁ Ψ₂ s0 1)
      L_q.coe_nonneg)).trans_eq (by ring)
  rw [Real.dist_eq, dist_eq_norm, stemCellRHS₁_apply, stemCellRHS₁_apply]
  have htri := abs_mul_sub_mul_le (q (ODE.intervalH1VecRepL hneg Ψ₁ s0 1))
    (ODE.intervalH1VecRepL hneg Ψ₁ s0 0) (q (ODE.intervalH1VecRepL hneg Ψ₂ s0 1))
    (ODE.intervalH1VecRepL hneg Ψ₂ s0 0)
  have ht1 := mul_le_mul hq_sub (abs_vecRep_apply_le_of_mem_c0Ball hneg Φ hΨ₁ s0 0)
    (abs_nonneg _) (by positivity)
  have ht2 := mul_le_mul (isMaxOn_iff.mp hz_m _ hφ₂)
    (abs_vecRep_sub_le_sobolev hneg Ψ₁ Ψ₂ s0 0) (abs_nonneg _) (abs_nonneg _)
  change _ ≤ Lval * ‖Ψ₁ - Ψ₂‖
  exact (htri.trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [Lval, M]; ring)

private lemma exists_Icc_c0ClosedBall_vec_univ
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (hI : I = univ)
    (Φ : H1Vec b K) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ c₁ c₂ : ℝ, c₁ ≤ c₂ ∧ Icc c₁ c₂ ⊆ I ∧
      ∀ Ψ ∈ ODE.c0ClosedBall (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ, ∀ s : HistIcc b K,
        ODE.intervalH1VecRepL (neg_lt_zero.mpr h_basic.pos_horizon) Ψ s 1 ∈ Icc c₁ c₂ := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  obtain ⟨c₁, c₂, hc, hIcc, hball⟩ := exists_Icc_subset_of_c0ClosedBall_univ h_basic hI (Φ 1) hδ
  refine ⟨c₁, c₂, hc, hIcc, fun Ψ hΨ s ↦ ?_⟩; rw [ODE.intervalH1VecRepL_apply]
  exact hball (Ψ 1) ((dist_rep_coord_le_dist_vecRep hneg Ψ Φ 1).trans
    (ODE.mem_c0ClosedBall_iff.mp hΨ)) s

/-- Global-domain specialization (`I = univ`) of `lipschitzOnWith_stemCellRHS₁_c0Ball_of_Icc`. -/
theorem lipschitzOnWith_stemCellRHS₁_c0Ball_univ
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (hI : I = univ) {δ : ℝ} (hδ : 0 < δ)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :
    ∃ L₁ : ℝ≥0, LipschitzOnWith L₁ (stemCellRHS₁ q (neg_lt_zero.mpr h_basic.pos_horizon))
      (ODE.c0Ball (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ) := by
  obtain ⟨c₁, c₂, hc, hIcc, hball⟩ := exists_Icc_c0ClosedBall_vec_univ h_basic hI Φ hδ.le
  exact lipschitzOnWith_stemCellRHS₁_c0Ball_of_Icc h_basic.locallyLipschitzOn_q
    (neg_lt_zero.mpr h_basic.pos_horizon) Φ hδ.le hc hIcc hball

private lemma exists_bound_maturationFactor_on_Icc {c₁ c₂ : ℝ}
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (hIcc : Icc c₁ c₂ ⊆ I) :
    ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ u : ODE.IntervalH1 (-maturationHorizon b K) 0,
      (∀ s : HistIcc b K,
        TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u s ∈
          Icc c₁ c₂) → |maturationFactor h_basic u| ≤ M_G := by
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  obtain ⟨M_k, hMk_nn, hMk⟩ := exists_nonneg_abs_sub_partialDerivFst_le_of_isCompact
    h_basic.continuousOn_d h_basic.isOpen_J hg_lip (isCompact_closedBall x₂ b)
    h_basic.closedBall_subset_J isCompact_Icc hIcc
  refine ⟨K * Real.exp (maturationHorizon b K * M_k),
    mul_nonneg h_basic.pos_K.le (Real.exp_pos _).le, fun u hu ↦ ?_⟩
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  have huI : Set.range (TauCeti.W1p.intervalRepresentativeL hneg u) ⊆ I :=
    Set.range_subset_iff.mpr fun s ↦ hIcc (hu s)
  rw [abs_of_pos (maturationFactor_pos h_basic huI), maturationFactor_eq h_basic huI,
    maturationFactorC0_def]
  let φ := TauCeti.W1p.intervalRepresentativeL hneg u; let hφI := Set.range_subset_iff.mp huI
  have hg_le := h_basic.g_le_K (Metric.mem_closedBall_self h_basic.pos_b.le)
    (hφI ⟨0, right_mem_Icc.mpr hneg.le⟩)
  have hτ := maturationDelay_mem_Icc h_basic φ hφI
  have hexp_le : maturationExponentC0 h_basic φ hφI ≤ maturationHorizon b K * M_k := by
    rw [maturationExponentC0_def]
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ M_k)
      (maturationDelay_pos h_basic φ hφI).le
      (intervalIntegrable_maturationIntegrand h_basic φ hφI) intervalIntegrable_const fun s hs ↦
        (le_abs_self _).trans
          (hMk _ (charFlow_mem_closedBall h_basic φ hφI (Icc_subset_Icc_right hτ.2 hs)) _ (hu _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right hτ.2 hMk_nn)
  exact mul_le_mul hg_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le h_basic.pos_K.le

/-- Slicewise Lipschitz continuity of `stemCellRHS₂` on `ODE.c0Ball hneg Φ δ ∩ V_α` whenever
the closed $C^0$-ball maps coordinate `1` into a compact subinterval `[c₁, c₂] ⊆ I`. -/
theorem lipschitzOnWith_stemCellRHS₂_c0Ball_of_Icc
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0)
    {δ α c₁ c₂ : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α) (μ : ℝ) (hc : c₁ ≤ c₂) (hIcc : Icc c₁ c₂ ⊆ I)
    (hball : ∀ Ψ ∈ ODE.c0ClosedBall (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ,
      ∀ s : Icc (-maturationHorizon b K) 0,
        ODE.intervalH1VecRepL (neg_lt_zero.mpr h_basic.pos_horizon) Ψ s 1 ∈ Icc c₁ c₂) :
    ∃ L₂ : ℝ≥0, LipschitzOnWith L₂ (stemCellRHS₂ h_basic μ)
      (ODE.c0Ball (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ ∩
        {Ψ | ODE.HasBoundedWeakDerivVec α Ψ}) := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  obtain ⟨L_β, hL_β⟩ :=
    (h_basic.locallyLipschitzOn_beta.mono hIcc).exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨z_m, -, hz_m⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc) hL_β.continuousOn.abs
  let M_β : ℝ := |β z_m|; have hMβ_nn : 0 ≤ M_β := abs_nonneg _
  obtain ⟨L_G, hL_G⟩ := lipschitzOnWith_maturationFactor_on_Icc h_basic hc hIcc hα
  obtain ⟨M_G, hMG_nn, hG_bd⟩ := exists_bound_maturationFactor_on_Icc h_basic hIcc
  obtain ⟨L_τ, hL_τ⟩ := lipschitzOnWith_maturationDelayH1 h_basic
  obtain ⟨L_ev, hL_ev⟩ := evalMaturationDelay_lipschitzOn_hasBoundedWeakDeriv h_basic hα
  let M : ℝ := ‖ODE.intervalH1VecRepL hneg Φ‖ + δ; have hM_nn : 0 ≤ M := by positivity
  let C_sob : ℝ := TauCeti.sobolevIntervalConst (maturationHorizon b K)
  have hCsob_nn : 0 ≤ C_sob := TauCeti.sobolevIntervalConst_nonneg _
  let M_ev : ℝ := max α C_sob; have hMev_nn : 0 ≤ M_ev := hα.trans (le_max_left _ _)
  let Lval : ℝ := M_β * M * (L_G : ℝ) + M_G * M_β * M_ev * ((L_τ : ℝ) + 1) +
    M_G * M * (L_β : ℝ) * (L_ev : ℝ) + |μ| * C_sob
  let s0 : HistIcc b K := ⟨0, right_mem_Icc.mpr hneg.le⟩
  refine ⟨⟨Lval, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun Ψ₁ hΨ₁ Ψ₂ hΨ₂ ↦ ?_⟩
  have hφ_Icc {Ψ} (hΨ : Ψ ∈ ODE.c0Ball hneg Φ δ) (s) :
      TauCeti.W1p.intervalRepresentativeL hneg (Ψ 1) s ∈ Icc c₁ c₂ := by
    simpa only [ODE.intervalH1VecRepL_apply] using
      hball Ψ (ODE.mem_c0ClosedBall_iff.mpr (ODE.mem_c0Ball_iff.mp hΨ).le) s
  have hφ_I {Ψ} (hΨ : Ψ ∈ ODE.c0Ball hneg Φ δ) :
      Set.range (TauCeti.W1p.intervalRepresentativeL hneg (Ψ 1)) ⊆ I :=
    Set.range_subset_iff.mpr fun s ↦ hIcc (hφ_Icc hΨ s)
  let sτ₁ := delayPt h_basic (Ψ₁ 1); let sτ₂ := delayPt h_basic (Ψ₂ 1)
  have hnorm₀ := PiLp.norm_apply_le (Ψ₁ - Ψ₂) 0; have hnorm₁ := PiLp.norm_apply_le (Ψ₁ - Ψ₂) 1
  have hG_sub : |maturationFactor h_basic (Ψ₁ 1) - maturationFactor h_basic (Ψ₂ 1)| ≤
      (L_G : ℝ) * ‖Ψ₁ - Ψ₂‖ := by
    have hd := hL_G.dist_le_mul (Ψ₁ 1) ⟨hΨ₁.2 1, hφ_Icc hΨ₁.1⟩ (Ψ₂ 1) ⟨hΨ₂.2 1, hφ_Icc hΨ₂.1⟩
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hnorm₁ L_G.coe_nonneg)
  have hZ_sub : |ODE.intervalH1VecRepL hneg Ψ₁ sτ₁ 0 - ODE.intervalH1VecRepL hneg Ψ₂ sτ₂ 0| ≤
      M_ev * ((L_τ : ℝ) + 1) * ‖Ψ₁ - Ψ₂‖ := by
    have hev := ODE.eval_lipschitzOn_hasBoundedWeakDeriv (u₂ := Ψ₂ 0) hneg hα (hΨ₁.2 0) sτ₁ sτ₂
    rw [show (0 : ℝ) - (-maturationHorizon b K) = maturationHorizon b K by ring] at hev
    have hd_τ : dist sτ₁ sτ₂ ≤ (L_τ : ℝ) * ‖Ψ₁ - Ψ₂‖ := by
      rw [Subtype.dist_eq, Real.dist_eq]; dsimp only [sτ₁, sτ₂, delayPt]
      rw [neg_sub_neg, abs_sub_comm]
      have hτ := hL_τ.dist_le_mul (Ψ₁ 1) (hφ_I hΨ₁.1) (Ψ₂ 1) (hφ_I hΨ₂.1)
      rw [Real.dist_eq, dist_eq_norm] at hτ
      exact hτ.trans (mul_le_mul_of_nonneg_left hnorm₁ L_τ.coe_nonneg)
    rw [ODE.intervalH1VecRepL_apply, ODE.intervalH1VecRepL_apply]
    exact (hev.trans (mul_le_mul_of_nonneg_left (add_le_add hd_τ hnorm₀) hMev_nn)).trans_eq
      (by ring)
  have hev₁_mem : evalMaturationDelay h_basic (Ψ₁ 1) ∈ Icc c₁ c₂ :=
    evalMaturationDelay_apply h_basic (Ψ₁ 1) ▸ hφ_Icc hΨ₁.1 sτ₁
  have hev₂_mem : evalMaturationDelay h_basic (Ψ₂ 1) ∈ Icc c₁ c₂ :=
    evalMaturationDelay_apply h_basic (Ψ₂ 1) ▸ hφ_Icc hΨ₂.1 sτ₂
  have hB_sub : |β (evalMaturationDelay h_basic (Ψ₁ 1)) -
      β (evalMaturationDelay h_basic (Ψ₂ 1))| ≤ (L_β : ℝ) * (L_ev : ℝ) * ‖Ψ₁ - Ψ₂‖ := by
    have hb := hL_β.dist_le_mul _ hev₁_mem _ hev₂_mem
    have hev := hL_ev.dist_le_mul (Ψ₁ 1) ⟨hΨ₁.2 1, hφ_I hΨ₁.1⟩ (Ψ₂ 1) ⟨hΨ₂.2 1, hφ_I hΨ₂.1⟩
    rw [Real.dist_eq, Real.dist_eq] at hb; rw [Real.dist_eq, dist_eq_norm] at hev
    exact (hb.trans (mul_le_mul_of_nonneg_left (hev.trans
      (mul_le_mul_of_nonneg_left hnorm₁ L_ev.coe_nonneg)) L_β.coe_nonneg)).trans_eq (by ring)
  have hV_sub : |μ * ODE.intervalH1VecRepL hneg Ψ₁ s0 1 -
      μ * ODE.intervalH1VecRepL hneg Ψ₂ s0 1| ≤ |μ| * C_sob * ‖Ψ₁ - Ψ₂‖ := by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_vecRep_sub_le_sobolev hneg Ψ₁ Ψ₂ s0 1) (abs_nonneg μ)
  have hB₁_bd := isMaxOn_iff.mp hz_m _ hev₁_mem; have hG₂_bd := hG_bd (Ψ₂ 1) (hφ_Icc hΨ₂.1)
  have hZ₁_bd := abs_vecRep_apply_le_of_mem_c0Ball hneg Φ hΨ₁.1 sτ₁ 0
  have hZ₂_bd := abs_vecRep_apply_le_of_mem_c0Ball hneg Φ hΨ₂.1 sτ₂ 0
  rw [Real.dist_eq, dist_eq_norm, stemCellRHS₂_apply, stemCellRHS₂_apply]
  let B₁ := β (evalMaturationDelay h_basic (Ψ₁ 1))
  let B₂ := β (evalMaturationDelay h_basic (Ψ₂ 1))
  let Z₁ := ODE.intervalH1VecRepL hneg Ψ₁ sτ₁ 0; let Z₂ := ODE.intervalH1VecRepL hneg Ψ₂ sτ₂ 0
  let G₁ := maturationFactor h_basic (Ψ₁ 1); let G₂ := maturationFactor h_basic (Ψ₂ 1)
  let V₁ := ODE.intervalH1VecRepL hneg Ψ₁ s0 1; let V₂ := ODE.intervalH1VecRepL hneg Ψ₂ s0 1
  change |(B₁ * Z₁ * G₁ - μ * V₁) - (B₂ * Z₂ * G₂ - μ * V₂)| ≤ Lval * ‖Ψ₁ - Ψ₂‖
  rw [show (B₁ * Z₁ * G₁ - μ * V₁) - (B₂ * Z₂ * G₂ - μ * V₂) =
      (B₁ * Z₁ * (G₁ - G₂) + G₂ * B₁ * (Z₁ - Z₂)) +
        (G₂ * Z₂ * (B₁ - B₂) - (μ * V₁ - μ * V₂)) by ring]
  have ha1 := abs_add_le (B₁ * Z₁ * (G₁ - G₂) + G₂ * B₁ * (Z₁ - Z₂))
    (G₂ * Z₂ * (B₁ - B₂) - (μ * V₁ - μ * V₂))
  have ha2 := abs_add_le (B₁ * Z₁ * (G₁ - G₂)) (G₂ * B₁ * (Z₁ - Z₂))
  have ha3 := abs_sub (G₂ * Z₂ * (B₁ - B₂)) (μ * V₁ - μ * V₂); simp only [abs_mul] at ha2 ha3
  have ht1 := mul_le_mul (mul_le_mul hB₁_bd hZ₁_bd (abs_nonneg _) hMβ_nn) hG_sub (abs_nonneg _)
    (by positivity)
  have ht2 := mul_le_mul (mul_le_mul hG₂_bd hB₁_bd (abs_nonneg _) hMG_nn) hZ_sub (abs_nonneg _)
    (by positivity)
  have ht3 := mul_le_mul (mul_le_mul hG₂_bd hZ₂_bd (abs_nonneg _) hMG_nn) hB_sub (abs_nonneg _)
    (by positivity)
  have heq : M_β * M * ((L_G : ℝ) * ‖Ψ₁ - Ψ₂‖) +
      M_G * M_β * (M_ev * ((L_τ : ℝ) + 1) * ‖Ψ₁ - Ψ₂‖) +
      M_G * M * ((L_β : ℝ) * (L_ev : ℝ) * ‖Ψ₁ - Ψ₂‖) + |μ| * C_sob * ‖Ψ₁ - Ψ₂‖ =
      Lval * ‖Ψ₁ - Ψ₂‖ := by dsimp only [Lval, M]; ring
  linarith

/-- Global-domain specialization (`I = univ`) of `lipschitzOnWith_stemCellRHS₂_c0Ball_of_Icc`. -/
theorem lipschitzOnWith_stemCellRHS₂_c0Ball_univ
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (hI : I = univ) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (μ : ℝ)
    (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0) :
    ∃ L₂ : ℝ≥0, LipschitzOnWith L₂ (stemCellRHS₂ h_basic μ)
      (ODE.c0Ball (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ ∩
        {Ψ | ODE.HasBoundedWeakDerivVec α Ψ}) := by
  obtain ⟨c₁, c₂, hc, hIcc, hball⟩ := exists_Icc_c0ClosedBall_vec_univ h_basic hI Φ hδ.le
  exact lipschitzOnWith_stemCellRHS₂_c0Ball_of_Icc h_basic Φ hδ.le hα.le μ hc hIcc hball

private lemma lipschitzOnWith_stemCellRHS_c0Ball_of_Icc
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (Φ : H1Vec b K)
    {δ α c₁ c₂ : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α) (μ : ℝ) (hc : c₁ ≤ c₂) (hIcc : Icc c₁ c₂ ⊆ I)
    (hball : ∀ Ψ ∈ ODE.c0ClosedBall (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ,
      ∀ s : HistIcc b K, ODE.intervalH1VecRepL (neg_lt_zero.mpr h_basic.pos_horizon) Ψ s 1 ∈
        Icc c₁ c₂) :
    ∃ L : ℝ≥0, LipschitzOnWith L (stemCellRHS h_basic μ)
      (ODE.c0Ball (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ ∩
        {Ψ | ODE.HasBoundedWeakDerivVec α Ψ}) := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  obtain ⟨L₁, hL₁⟩ := lipschitzOnWith_stemCellRHS₁_c0Ball_of_Icc h_basic.locallyLipschitzOn_q
    hneg Φ hδ hc hIcc hball
  obtain ⟨L₂, hL₂⟩ := lipschitzOnWith_stemCellRHS₂_c0Ball_of_Icc h_basic Φ hδ hα μ hc hIcc hball
  refine ⟨max L₁ L₂, LipschitzOnWith.of_dist_le_mul fun Ψ₁ hΨ₁ Ψ₂ hΨ₂ ↦
    (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr ?_⟩
  rw [Fin.forall_fin_two, stemCellRHS_zero, stemCellRHS_zero, stemCellRHS_one, stemCellRHS_one]
  exact ⟨(hL₁.dist_le_mul Ψ₁ hΨ₁.1 Ψ₂ hΨ₂.1).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left L₁ L₂)) dist_nonneg),
    (hL₂.dist_le_mul Ψ₁ hΨ₁ Ψ₂ hΨ₂).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right L₁ L₂)) dist_nonneg)⟩

/-- Continuity of `stemCellRHS` on `matureCellDomain` without requiring $V_\alpha$. -/
theorem continuousOn_stemCellRHS (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) :
    ContinuousOn (stemCellRHS h_basic μ)
      (matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon; let U := matureCellDomain I hneg
  let U₁ := {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
    Set.range (TauCeti.W1p.intervalRepresentativeL hneg u) ⊆ I}
  let s0 : HistIcc b K := ⟨0, right_mem_Icc.mpr hneg.le⟩
  have hmap₁ : MapsTo (fun Φ : H1Vec b K ↦ Φ 1) U U₁ :=
    fun _ hΦ ↦ mem_matureCellDomain_iff_range_subset.mp hΦ
  have hcont_proj (i : Fin 2) :
      Continuous (fun Φ : H1Vec b K ↦ TauCeti.W1p.intervalRepresentativeL hneg (Φ i)) :=
    (TauCeti.W1p.intervalRepresentativeL hneg).continuous.comp (PiLp.continuous_apply 2 _ i)
  have hcont_ev (i : Fin 2) :
      Continuous (fun Φ : H1Vec b K ↦ ODE.intervalH1VecRepL hneg Φ s0 i) :=
    (funext fun Φ ↦ (ODE.intervalH1VecRepL_apply hneg Φ s0 i).symm) ▸
      continuous_eval.comp ((hcont_proj i).prodMk continuous_const)
  have hcont_F₁ : ContinuousOn (stemCellRHS₁ q hneg) U := stemCellRHS₁_def q hneg ▸
    (h_basic.locallyLipschitzOn_q.continuousOn.comp (hcont_ev 1).continuousOn
      fun Φ hΦ ↦ mem_matureCellDomain_iff.mp hΦ s0).mul (hcont_ev 0).continuousOn
  obtain ⟨L_τ, hL_τ⟩ := lipschitzOnWith_maturationDelayH1 h_basic
  have hcont_τ : ContinuousOn (fun Φ ↦ maturationDelayH1 h_basic (Φ 1)) U :=
    hL_τ.continuousOn.comp (PiLp.continuous_apply 2 _ 1).continuousOn hmap₁
  have hcont_sτ : ContinuousOn (fun Φ ↦ delayPt h_basic (Φ 1)) U :=
    continuousOn_iff_continuous_domRestrict.mpr (Continuous.subtype_mk
      (continuous_neg.comp (continuousOn_iff_continuous_domRestrict.mp hcont_τ)) _)
  have hcont_ev_delay₁ : ContinuousOn (fun Φ ↦ evalMaturationDelay h_basic (Φ 1)) U :=
    (continuous_eval.comp_continuousOn ((hcont_proj 1).continuousOn.prodMk hcont_sτ)).congr
      fun Φ _ ↦ by rw [evalMaturationDelay_apply]; rfl
  have hcont_β : ContinuousOn (fun Φ ↦ β (evalMaturationDelay h_basic (Φ 1))) U :=
    h_basic.locallyLipschitzOn_beta.continuousOn.comp hcont_ev_delay₁
      fun Φ hΦ ↦ evalMaturationDelay_mem_I h_basic (hmap₁ hΦ)
  have hcont_ev_delay₀ :
      ContinuousOn (fun Φ ↦ ODE.intervalH1VecRepL hneg Φ (delayPt h_basic (Φ 1)) 0) U :=
    (continuous_eval.comp_continuousOn ((hcont_proj 0).continuousOn.prodMk hcont_sτ)).congr
      fun Φ _ ↦ by rw [ODE.intervalH1VecRepL_apply]; rfl
  have hcont_G : ContinuousOn (fun Φ ↦ maturationFactor h_basic (Φ 1)) U :=
    (continuousOn_maturationFactor h_basic).comp (PiLp.continuous_apply 2 _ 1).continuousOn hmap₁
  have hcont_F₂ : ContinuousOn (stemCellRHS₂ h_basic μ) U := stemCellRHS₂_def h_basic μ ▸
    ((hcont_β.mul hcont_ev_delay₀).mul hcont_G).sub
      (continuousOn_const.mul (hcont_ev 1).continuousOn)
  rw [continuousOn_pi, Fin.forall_fin_two]
  exact ⟨by simpa only [stemCellRHS_zero] using hcont_F₁,
    by simpa only [stemCellRHS_one] using hcont_F₂⟩

private lemma isLocallyAlmostUniformlyLipschitz_of_encl
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ T : ℝ) {U : Set (H1Vec b K)}
    (hU : U ⊆ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    (hencl : ∀ {Φ}, Φ ∈ U → ∃ δ c₁ c₂ : ℝ, 0 < δ ∧ c₁ ≤ c₂ ∧ Icc c₁ c₂ ⊆ I ∧
      ODE.c0Ball (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ ⊆ U ∧
      ∀ Ψ ∈ ODE.c0Ball (neg_lt_zero.mpr h_basic.pos_horizon) Φ δ, ∀ s : HistIcc b K,
        ODE.intervalH1VecRepL (neg_lt_zero.mpr h_basic.pos_horizon) Ψ s 1 ∈ Icc c₁ c₂) :
    ODE.IsLocallyAlmostUniformlyLipschitz (neg_lt_zero.mpr h_basic.pos_horizon) T U
      (fun _ ↦ stemCellRHS h_basic μ) := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  have hcont := (continuousOn_stemCellRHS h_basic μ).mono hU
  refine ⟨hcont.comp continuousOn_snd fun _ hp ↦ hp.2, fun Φ hΦ ↦ ?_⟩
  obtain ⟨δ, c₁, c₂, hδ, hc, hIcc, hsub, hball⟩ := hencl hΦ
  have hsub2 : ODE.c0Ball hneg Φ (δ / 2) ⊆ U := fun _ h ↦
    hsub (ODE.mem_c0Ball_iff.mpr ((ODE.mem_c0Ball_iff.mp h).trans (half_lt_self hδ)))
  refine ⟨δ / 2, half_pos hδ, hsub2,
    ODE.IsAlmostUniformlyLipschitzOn.to_isAlmostUniformlyLipschitzOnTime ⟨hcont.mono hsub2,
      fun α hα ↦ lipschitzOnWith_stemCellRHS_c0Ball_of_Icc h_basic Φ (half_pos hδ).le hα.le μ hc
        hIcc fun Ψ hΨ ↦ hball Ψ (ODE.mem_c0Ball_iff.mpr
          ((ODE.mem_c0ClosedBall_iff.mp hΨ).trans_lt (half_lt_self hδ)))⟩ T⟩

/-- Local almost uniform Lipschitz regularity of `stemCellRHS` on `matureCellDomain`. -/
theorem isLocallyAlmostUniformlyLipschitz_stemCellRHS_mature
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ T : ℝ) :
    ODE.IsLocallyAlmostUniformlyLipschitz (neg_lt_zero.mpr h_basic.pos_horizon) T
      (matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
      (fun _ ↦ stemCellRHS h_basic μ) :=
  isLocallyAlmostUniformlyLipschitz_of_encl h_basic μ T Subset.rfl
    (exists_c0Ball_Icc_subset_matureCellDomain h_basic)

/-- Local almost uniform Lipschitz regularity of `stemCellRHS` on `stemCellDomain`. -/
theorem isLocallyAlmostUniformlyLipschitz_stemCellRHS_stem
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ T : ℝ) :
    ODE.IsLocallyAlmostUniformlyLipschitz (neg_lt_zero.mpr h_basic.pos_horizon) T
      (stemCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
      (fun _ ↦ stemCellRHS h_basic μ) :=
  isLocallyAlmostUniformlyLipschitz_of_encl h_basic μ T
    (stemCellDomain_subset_matureCellDomain I _)
    (exists_c0Ball_Icc_subset_stemCellDomain h_basic)

/-- Global-domain (`I = univ`) local almost uniform Lipschitz regularity of `stemCellRHS`. -/
theorem isLocallyAlmostUniformlyLipschitz_stemCellRHS_univ
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (hI : I = univ) (μ T : ℝ) :
    ODE.IsLocallyAlmostUniformlyLipschitz (neg_lt_zero.mpr h_basic.pos_horizon) T univ
      (fun _ ↦ stemCellRHS h_basic μ) := by
  simpa only [hI, matureCellDomain_univ] using
    isLocallyAlmostUniformlyLipschitz_stemCellRHS_mature h_basic μ T

end Regularity

/-! ### 4. Weak $H^1$ Solution Predicate and Biological Model Witness -/

section SolutionPredicate
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

/-- Weak $H^1$-solution predicate on `[-h, T]` (`0 ≤ T`) for $x'(t) = F(x_t)$, $x_0 = \Phi$. -/
def IsStemCellSolutionOn (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0)
    (x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T) : Prop :=
  ODE.IsH1FDESolutionOn hT (fun _ ↦ stemCellRHS h_basic μ) Φ x
theorem isStemCellSolutionOn_def (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0)
    (x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T) :
    IsStemCellSolutionOn h_basic μ hT Φ x =
      ODE.IsH1FDESolutionOn hT (fun _ ↦ stemCellRHS h_basic μ) Φ x := by rfl
@[simp, grind =] theorem isStemCellSolutionOn_iff
    {h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g} {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T} :
    IsStemCellSolutionOn h_basic μ hT Φ x ↔
      ODE.IsH1FDESolutionOn hT (fun _ ↦ stemCellRHS h_basic μ) Φ x := by rfl

/-- Initial-history condition $x_0 = \Phi$ of `IsStemCellSolutionOn`. -/
theorem IsStemCellSolutionOn.initial {h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g}
    {μ T : ℝ} {hT : 0 ≤ T} {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) :
    ODE.historyH1VecSegment x (left_mem_Icc.mpr hT) = Φ :=
  (isStemCellSolutionOn_iff.mp hx).initial

/-- Restriction of a stem-cell $H^1$-solution on `[-h, T₁]` to `[-h, T₂]` for `0 ≤ T₂ ≤ T₁`. -/
theorem IsStemCellSolutionOn.restrict {h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g}
    {μ T₁ T₂ : ℝ} {hT₁ : 0 ≤ T₁} (hT₂ : 0 ≤ T₂) (hT₂₁ : T₂ ≤ T₁)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T₁}
    (hx : IsStemCellSolutionOn h_basic μ hT₁ Φ x) :
    IsStemCellSolutionOn h_basic μ hT₂ Φ (ODE.restrictIntervalH1Vec hT₂₁ x) :=
  isStemCellSolutionOn_iff.mpr (ODE.IsH1FDESolutionOn.restrict
    (neg_nonpos.mpr h_basic.pos_horizon.le) hT₂ hT₂₁ (isStemCellSolutionOn_iff.mp hx))

/-- Concrete Hill-type biological witness: `stemCellRHS` vanishes at `Φ = 0` and takes strictly
positive values on both compartments at unit stem-cell history `(1, 0)`. -/
theorem stemCellRHS_bio_zero_ne_unitStem :
    stemCellRHS isGlobalBasicAssumptions_bio.isBasicAssumptions 0 0 = 0 ∧
      stemCellRHS isGlobalBasicAssumptions_bio.isBasicAssumptions 0
        (WithLp.toLp 2 (Fin.cases (TauCeti.W1p.const 1) (fun _ ↦ 0))) 0 = 1 ∧
      2 ≤ stemCellRHS isGlobalBasicAssumptions_bio.isBasicAssumptions 0
        (WithLp.toLp 2 (Fin.cases (TauCeti.W1p.const 1) (fun _ ↦ 0))) 1 := by
  let hb0 := isGlobalBasicAssumptions_bio.isBasicAssumptions
  let hneg := neg_lt_zero.mpr hb0.pos_horizon
  let Φ₁ : H1Vec 4 2 := WithLp.toLp 2 (Fin.cases (TauCeti.W1p.const 1) (fun _ ↦ 0))
  have hΦ₁0 : Φ₁ 0 = TauCeti.W1p.const 1 := rfl; have hΦ₁1 : Φ₁ 1 = 0 := rfl
  have hrep0 : ODE.intervalH1VecRepL hneg (0 : H1Vec 4 2) = 0 := map_zero _
  have h0_rep : TauCeti.W1p.intervalRepresentativeL hneg
      (0 : ODE.IntervalH1 (-maturationHorizon 4 2) 0) = 0 := map_zero _
  have h1_rep : TauCeti.W1p.intervalRepresentativeL hneg
      (TauCeti.W1p.const 1 : ODE.IntervalH1 (-maturationHorizon 4 2) 0) = 1 :=
    (TauCeti.W1p.intervalRepresentativeL_const hneg 1).trans ContinuousMap.const_one
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [stemCellRHS_zero, stemCellRHS₁_apply, hrep0]
    · simp [stemCellRHS_one, stemCellRHS₂_apply, hrep0]
  · change stemCellRHS hb0 0 Φ₁ 0 = 1
    rw [stemCellRHS_zero, stemCellRHS₁_apply, ODE.intervalH1VecRepL_apply,
      ODE.intervalH1VecRepL_apply, hΦ₁1, hΦ₁0, h0_rep, h1_rep, bioGrowthRate_apply]; norm_num
  · change 2 ≤ stemCellRHS hb0 0 Φ₁ 1
    rw [stemCellRHS_one, stemCellRHS₂_apply]; dsimp only
    rw [ODE.intervalH1VecRepL_apply, ODE.intervalH1VecRepL_apply, hΦ₁0, hΦ₁1, h1_rep, h0_rep,
      maturationDelay_bio_zero_ne_one.2.2.2.1, bioMaturationInflow_apply]
    simpa using maturationFactor_bio_zero_bounds.1

end SolutionPredicate

end Papers.arxiv_2406_06630
