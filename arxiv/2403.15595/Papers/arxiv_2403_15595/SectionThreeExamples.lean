module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.HyperspaceRelations
public import Papers.arxiv_2403_15595.ContinuousMaps
public import PaperLib.Topology.Connected.PseudoArcCircle

import PaperLib.Topology.Connected.ArcCharacterization
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Section 3 Examples: Incomparable Degrees, Two-Sided Sine Curve, and Fiber Counterexamples

Formalizes the separation and counterexample constructions from Sections 2 and 3 of
`arXiv:2403.15595v1` under standard Lean axioms (the `CircleOfPseudoArcs` theorems in Part 3
invoke the Bing–Jones pillar `TopologicalSpace.exists_circleOfPseudoArcs`, while the
`OneSidedSine` companion and all other results hold strictly under standard Lean axioms):

- **Independence and proper inclusions (`\label{diagramarelacion}`, Note L384–386)**:
  `exists_isDegQo_not_isDegQ3_one`, `singleton_mem_nbHyperspace_one_dyadicSolenoid`,
  `exists_isDegQ3_not_isDegQo_one`, and all four proper inclusions (`CC₁ ⊂ NBO₁`, `NB₁ ⊂ NB₁*`,
  `NBO₁ ⊂ NB₁*`, `⋃_{n ≥ 1} NWC_n ⊂ NB₁`).
- **Two-sided topologist's sine curve (`\label{dosenos}`, L509)**:
  `Dosenos`, `dosenosBotLimit`, `dosenos_limitBar_subset_of_isContinuum`,
  `dosenosBotLimit_remark_counterexample`, separation of `CC_n(Dosenos)` from `NWC_n`, `NB_n`
  (`n ≥ 3`) and `NB_n*`, `S_n`, `NSC_n` (`n ≥ 2`), and `dosenos_degree_one_equalities`.
- **Non-inheritance beyond `NBO_n`**:
  `singleton_mem_ccHyperspace_one_circle`, `circleOfPseudoArcsFiber_mem_ccHyperspace_one`,
  `notMem_nbHyperspace_one_of_ssubset_fiber_circleOfPseudoArcs`, and the unconditional
  `OneSidedSine` companion `oneSidedSine_intaba_counterexample_cc_nwc_nb`.

## Source correspondence & errata

- `arXiv:2403.15595v1`: Figure `\label{diagramarelacion}` (L276), Note L384–386, Example
  `\label{dosenos}` (L445–448), Remark L509, and Example `\label{ultimoejemplo}` (L568–570).
- Source discrepancies: Remark L509 writes `(-1, 0)` instead of `(0, -1)` (documented in
  `Errata.lean`); this module uses the repaired endpoint `dosenosBotLimit = (0, -1)`.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

private lemma isContinuum_Icc_graph {X : Type*} [TopologicalSpace X] (g : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) : IsContinuum (g '' Icc a b) :=
  ⟨⟨g a, a, left_mem_Icc.mpr hab, rfl⟩, isCompact_Icc.image_of_continuousOn hg,
    (isConnected_Icc hab).image g hg⟩
private lemma singleton_coe_ne_univ {X : Type*} [TopologicalSpace X] [Nontrivial X] (x : X) :
    (({x} : NonemptyCompacts X) : Set X) ≠ univ := fun h ↦
  let ⟨y, hy⟩ := exists_ne x
  hy (mem_singleton_iff.mp ((NonemptyCompacts.coe_singleton x ▸ h) ▸ mem_univ y))
private lemma singleton_ne_top_of_nontrivial {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nontrivial X] (x : X) : ({x} : NonemptyCompacts X) ≠ ⊤ := fun h ↦
  singleton_coe_ne_univ x ((congrArg SetLike.coe h).trans NonemptyCompacts.coe_top)

/-! ### Part 1: Independence of $n$-$Qo$ and $n$-$Q3$ -/
section DegreeIndependenceAndInclusions
open Dynamics
/-- There exists a topological space that is `1`-$Qo$ (`IsDegQo`) without being `1`-$Q3$
(`IsDegQ3`), witnessed by the complement of `(1 / 2, 0)` in `HarmonicFan`. -/
theorem exists_isDegQo_not_isDegQ3_one :
    ∃ (Y : Type) (_ : TopologicalSpace Y), IsDegQo Y 1 ∧ ¬ IsDegQ3 Y 1 :=
  ⟨↥({harmonicFanMidLimit}ᶜ : Set HarmonicFan), inferInstance,
    isDegQo_compl_harmonicFanMidLimit, not_isDegQ3_compl_harmonicFanMidLimit⟩
/-- For every point `x` of `dyadicSolenoid`, its complement has connectivity degree `1`-$Q3$. -/
theorem isDegQ3_compl_singleton_dyadicSolenoid (x : dyadicSolenoid) :
    IsDegQ3 ↥({x}ᶜ : Set dyadicSolenoid) 1 := by
  rw [isDegQ3_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl]
  obtain ⟨z₀, hz₀⟩ := exists_ne x
  refine ⟨⟨z₀, hz₀⟩, fun y hy ↦ ⟨{y}, singleton_nonempty y, finite_singleton y,
    singleton_subset_iff.mpr hy, (ncard_singleton y).le, rfl, fun U hUo hUne _ ↦ ?_⟩⟩
  have hnot : x ∉ (fun t : ℝ ↦ y + solenoidRealHom t) '' Ici (0 : ℝ) ∨
      x ∉ (fun t : ℝ ↦ y + solenoidRealHom t) '' Iic (0 : ℝ) := by
    by_contra! h; obtain ⟨⟨t₁, ht₁, hx₁⟩, ⟨t₂, ht₂, hx₂⟩⟩ := h
    obtain rfl : t₁ = t₂ := injective_solenoidRealHom (add_left_cancel (hx₁.trans hx₂.symm))
    rw [le_antisymm ht₂ ht₁] at hx₁; dsimp at hx₁; rw [map_zero, add_zero] at hx₁
    exact hy (mem_singleton_iff.mp hx₁)
  have hstep : ∀ {S : Set ℝ}, Dense (solenoidRealHom '' S) →
      x ∉ (fun t : ℝ ↦ y + solenoidRealHom t) '' S →
      (∀ t ∈ S, Icc (min 0 t) (max 0 t) ⊆ S) → ∃ D, IsContinuum D ∧
        D ⊆ ({x}ᶜ : Set dyadicSolenoid) ∧ ({y} ∩ D).Nonempty ∧ (D ∩ U).Nonempty := by
    intro S hS hxS hIcc
    obtain ⟨w, hw, t, ht, h⟩ := hS.inter_open_nonempty ((Homeomorph.addLeft y) ⁻¹' U)
      (hUo.preimage (Homeomorph.addLeft y).continuous)
      (let ⟨u, hu⟩ := hUne; ⟨-y + u, by simpa using hu⟩)
    exact ⟨_, isContinuum_Icc_graph (fun r : ℝ ↦ y + solenoidRealHom r)
        ((min_le_left _ _).trans (le_max_left _ _))
        (continuous_const.add continuous_solenoidRealHom).continuousOn,
      fun _ ⟨s, hs, h⟩ hxs ↦ hxS ⟨s, hIcc t ht hs, h.trans hxs⟩,
      ⟨y, rfl, 0, ⟨min_le_left _ _, le_max_left _ _⟩, by simp⟩,
      ⟨_, ⟨t, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩,
        by change y + solenoidRealHom t ∈ U; rw [h]; exact hw⟩⟩
  exact hnot.elim
    (fun h ↦ hstep dense_solenoidRealHom_Ici h fun _ ht _ hs ↦ (le_min le_rfl ht).trans hs.1)
    (fun h ↦ hstep dense_solenoidRealHom_Iic h fun _ ht _ hs ↦ hs.2.trans (max_le le_rfl ht))
/-- Every singleton `{x}` in `dyadicSolenoid` belongs to `nbHyperspace dyadicSolenoid 1`. -/
theorem singleton_mem_nbHyperspace_one_dyadicSolenoid (x : dyadicSolenoid) :
    ({x} : NonemptyCompacts dyadicSolenoid) ∈ nbHyperspace dyadicSolenoid 1 :=
  mem_nbHyperspace_iff.mpr (Or.inr (isDegQ3_compl_singleton_dyadicSolenoid x))
/-- The complement of `0` in `dyadicSolenoid` has connectivity degree `1`-$Q3$. -/
theorem isDegQ3_compl_zero_dyadicSolenoid :
    IsDegQ3 ↥({(0 : dyadicSolenoid)}ᶜ : Set dyadicSolenoid) 1 :=
  isDegQ3_compl_singleton_dyadicSolenoid 0
/-- The complement of `0` in `dyadicSolenoid` fails connectivity degree `1`-$Qo$. -/
theorem not_isDegQo_compl_zero_dyadicSolenoid :
    ¬ IsDegQo ↥({(0 : dyadicSolenoid)}ᶜ : Set dyadicSolenoid) 1 := fun hQo ↦ by
  have hmem : ({(0 : dyadicSolenoid)} : NonemptyCompacts dyadicSolenoid) ∈
      nboHyperspace dyadicSolenoid 1 := mem_nboHyperspace_iff.mpr (Or.inr hQo)
  rw [nboHyperspace_eq_singleton_top_of_isIndecomposableSpace
    isIndecomposableSpace_dyadicSolenoid 1, mem_singleton_iff] at hmem
  exact singleton_ne_top_of_nontrivial 0 hmem
/-- There exists a topological space that is `1`-$Q3$ (`IsDegQ3`) without being `1`-$Qo$
(`IsDegQo`), witnessed by the complement of `0` in `dyadicSolenoid`. -/
theorem exists_isDegQ3_not_isDegQo_one :
    ∃ (Y : Type) (_ : TopologicalSpace Y), IsDegQ3 Y 1 ∧ ¬ IsDegQo Y 1 :=
  ⟨↥({(0 : dyadicSolenoid)}ᶜ : Set dyadicSolenoid), inferInstance,
    isDegQ3_compl_zero_dyadicSolenoid, not_isDegQo_compl_zero_dyadicSolenoid⟩
/-- Strict inclusion `CC₁(HarmonicFan) ⊂ NBO₁(HarmonicFan)`. -/
theorem ccHyperspace_one_ssubset_nboHyperspace_one_harmonicFan :
    ccHyperspace HarmonicFan 1 ⊂ nboHyperspace HarmonicFan 1 :=
  ⟨ccHyperspace_subset_nboHyperspace, not_subset.mpr ⟨{harmonicFanMidLimit},
    harmonicFanMidLimit_mem_nboHyperspace_one, harmonicFanMidLimit_notMem_ccHyperspace_one⟩⟩
/-- Strict inclusion `NB₁(HarmonicFan) ⊂ NB₁*(HarmonicFan)`. -/
theorem nbHyperspace_one_ssubset_nbStarHyperspace_one_harmonicFan :
    nbHyperspace HarmonicFan 1 ⊂ nbStarHyperspace HarmonicFan 1 :=
  ⟨nbHyperspace_subset_nbStarHyperspace, not_subset.mpr ⟨{harmonicFanMidLimit},
    nboHyperspace_subset_nbStarHyperspace harmonicFanMidLimit_mem_nboHyperspace_one,
    harmonicFanMidLimit_notMem_nbHyperspace_one⟩⟩
/-- Strict inclusion `NBO₁(dyadicSolenoid) ⊂ NB₁*(dyadicSolenoid)`. -/
theorem nboHyperspace_one_ssubset_nbStarHyperspace_one_dyadicSolenoid :
    nboHyperspace dyadicSolenoid 1 ⊂ nbStarHyperspace dyadicSolenoid 1 :=
  ⟨nboHyperspace_subset_nbStarHyperspace, not_subset.mpr ⟨{(0 : dyadicSolenoid)},
    nbHyperspace_subset_nbStarHyperspace (singleton_mem_nbHyperspace_one_dyadicSolenoid 0), by
      rw [nboHyperspace_eq_singleton_top_of_isIndecomposableSpace
        isIndecomposableSpace_dyadicSolenoid 1, mem_singleton_iff]
      exact singleton_ne_top_of_nontrivial 0⟩⟩
/-- Strict inclusion `⋃_{n ≥ 1} NWC_n(dyadicSolenoid) ⊂ NB₁(dyadicSolenoid)`. -/
theorem iUnion_nwcHyperspace_ssubset_nbHyperspace_one_dyadicSolenoid :
    (⋃ (n : ℕ) (_ : 1 ≤ n), nwcHyperspace dyadicSolenoid n) ⊂ nbHyperspace dyadicSolenoid 1 :=
  ⟨iUnion₂_subset fun n _ ↦ by
    rw [nwcHyperspace_eq_singleton_top_of_isIndecomposableSpace
      isIndecomposableSpace_dyadicSolenoid n, singleton_subset_iff]; exact top_mem_nbHyperspace,
  not_subset.mpr ⟨{(0 : dyadicSolenoid)}, singleton_mem_nbHyperspace_one_dyadicSolenoid 0, by
    simp only [mem_iUnion, exists_prop, not_exists, not_and]; intro n _ hn
    rw [nwcHyperspace_eq_singleton_top_of_isIndecomposableSpace
      isIndecomposableSpace_dyadicSolenoid n, mem_singleton_iff] at hn
    exact singleton_ne_top_of_nontrivial 0 hn⟩⟩
end DegreeIndependenceAndInclusions

/-! ### Part 2: Two-Sided Topologist's Sine Curve -/
private lemma inv_sin_mem_ball {r ε : ℝ} (y : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∃ x : ℝ, 0 < x ∧ x ≤ r ∧ x ≤ 1 ∧ Real.sin (1 / x) = y ∧ dist (x, y) (0, y) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / ε) (1 / r))
  let m : ℝ := ((k + 1 : ℕ) : ℝ); let d : ℝ := Real.arcsin y + m * (2 * Real.pi)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.le_add_left 1 k
  have hm_gt : max (1 / ε) (1 / r) < m := hk.trans (by dsimp [m]; push_cast; linarith)
  have hd_gt : m < d := by
    have := Real.neg_pi_div_two_le_arcsin y; have := Real.two_le_pi; dsimp [d]; nlinarith
  have hd0 : 0 < d := by linarith
  have hmr : 1 < m * r := mul_comm r m ▸ (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hm_gt)
  have hme : 1 < m * ε := mul_comm ε m ▸ (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hm_gt)
  refine ⟨1 / d, div_pos zero_lt_one hd0, (div_le_iff₀ hd0).mpr (by nlinarith),
    div_le_one_of_le₀ (hm1.trans_lt hd_gt).le hd0.le, ?_, ?_⟩
  · dsimp [d]; rw [one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hy.1 hy.2]
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
      abs_of_pos (div_pos zero_lt_one hd0), max_eq_left (div_pos zero_lt_one hd0).le]
    exact (div_lt_iff₀ hd0).mpr (by nlinarith)

section DosenosExample
/-- The two-sided topologist's sine curve as a topological subspace of `ℝ × ℝ`. -/
abbrev Dosenos : Type := ↥dosenosSet
/-- The bottom endpoint `(0, -1)` of the limit bar of `Dosenos`. -/
def dosenosBotLimit : Dosenos := ⟨(0, -1), zero_neg_one_mem_dosenosSet⟩
/-- The top endpoint `(0, 1)` of the limit bar of `Dosenos`. -/
def dosenosTopLimit : Dosenos := ⟨(0, 1), mem_dosenosSet_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)⟩
/-- The left endpoint `(-1, sin (-1))` of `Dosenos`. -/
noncomputable def dosenosLeftEnd : Dosenos :=
  ⟨(-1, Real.sin (-1)), neg_one_sin_neg_one_mem_dosenosSet⟩
/-- The right endpoint `(1, sin 1)` of `Dosenos`. -/
noncomputable def dosenosRightEnd : Dosenos :=
  ⟨(1, Real.sin 1),
    mem_dosenosSet_iff.mpr (Or.inl ⟨⟨⟨by norm_num, le_rfl⟩, one_ne_zero⟩, by norm_num⟩)⟩
@[simp] lemma dosenosBotLimit_coe : (dosenosBotLimit : ℝ × ℝ) = (0, -1) := by rfl
@[simp] lemma dosenosTopLimit_coe : (dosenosTopLimit : ℝ × ℝ) = (0, 1) := by rfl
@[simp] lemma dosenosLeftEnd_coe : (dosenosLeftEnd : ℝ × ℝ) = (-1, Real.sin (-1)) := by rfl
@[simp] lemma dosenosRightEnd_coe : (dosenosRightEnd : ℝ × ℝ) = (1, Real.sin 1) := by rfl
private lemma dosenos_fst_mem_Icc (q : Dosenos) : q.1.1 ∈ Icc (-1 : ℝ) 1 :=
  (mem_dosenosSet_iff.mp q.2).elim (fun h ↦ h.1.1) fun h ↦ h.1.symm ▸ ⟨by norm_num, zero_le_one⟩
private lemma dosenos_snd_of_ne_zero {q : Dosenos} (hq : q.1.1 ≠ 0) :
    q.1.2 = Real.sin (1 / q.1.1) := ((mem_dosenosSet_iff.mp q.2).resolve_right fun h ↦ hq h.1).2
private lemma dosenos_snd_mem_of_zero {q : Dosenos} (hq : q.1.1 = 0) : q.1.2 ∈ Icc (-1 : ℝ) 1 :=
  ((mem_dosenosSet_iff.mp q.2).resolve_left fun h ↦ h.1.2 hq).2
private lemma dosenos_eq_of_fst_eq {p q : Dosenos} (hp : p.1.1 ≠ 0) (h : p.1.1 = q.1.1) : p = q :=
  Subtype.ext (Prod.ext h (by rw [dosenos_snd_of_ne_zero hp, dosenos_snd_of_ne_zero (h ▸ hp), h]))
private def dosenosLim (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : Dosenos :=
  ⟨(0, y), mem_dosenosSet_iff.mpr (Or.inr ⟨rfl, hy⟩)⟩
private lemma mem_closure_dosenos_pos_Ioc {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    dosenosLim y hy ∈ closure {q : Dosenos | q.1.1 ∈ Ioc 0 r} :=
  Metric.mem_closure_iff.mpr fun _ hε ↦
    let ⟨x, hx0, hxr, hx1, hsin, hdist⟩ := inv_sin_mem_ball y hr hε hy
    ⟨⟨(x, y), hsin ▸ mem_dosenosSet_iff.mpr (Or.inl ⟨⟨⟨by linarith, hx1⟩, hx0.ne'⟩, rfl⟩)⟩,
      ⟨hx0, hxr⟩, by rw [Subtype.dist_eq, dist_comm]; exact hdist⟩
private lemma mem_closure_dosenos_neg_Ico {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    dosenosLim y hy ∈ closure {q : Dosenos | q.1.1 ∈ Ico (-r) 0} :=
  Metric.mem_closure_iff.mpr fun _ hε ↦
    let ⟨x, hx0, hxr, hx1, hsin, hdist⟩ :=
      inv_sin_mem_ball (-y) hr hε ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨⟨(-x, y), mem_dosenosSet_iff.mpr (Or.inl ⟨⟨⟨by linarith, by linarith⟩,
        mem_singleton_iff.not.mpr (by linarith)⟩, by
        dsimp; rw [one_div, inv_neg, Real.sin_neg, ← one_div, hsin, neg_neg]⟩)⟩,
      ⟨by linarith, by linarith⟩, by
        simpa [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, dosenosLim] using hdist⟩
private lemma ordConnected_graph_sub {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsContinuum D) (φ : X → ℝ) (hφ : Continuous φ) {a b : X} (ha : a ∈ D) (hb : b ∈ D)
    {s : Set X} (hs_sub : ∀ x ∈ s, φ x ∈ Icc (φ a) (φ b))
    (huniq : ∀ x ∈ s, ∀ z ∈ D, φ z = φ x → z = x) : s ⊆ D := fun x hx ↦
  let ⟨z, hzD, hzx⟩ := (hD.isPreconnected.image φ hφ.continuousOn).ordConnected.out
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (hs_sub x hx)
  (huniq x hx z hzD hzx).symm ▸ hzD
/-- Every continuum `K` in `Dosenos` meeting both `{q | q.1.1 < 0}` and `{q | 0 < q.1.1}`
contains the entire limit bar `{q | q.1.1 = 0}`. -/
theorem dosenos_limitBar_subset_of_isContinuum {K : Set Dosenos} (hK : IsContinuum K)
    (hneg : ∃ q ∈ K, q.1.1 < 0) (hpos : ∃ q ∈ K, 0 < q.1.1) :
    {q : Dosenos | q.1.1 = 0} ⊆ K := by
  obtain ⟨q₁, hq₁K, hq₁_neg⟩ := hneg; obtain ⟨q₂, hq₂K, hq₂_pos⟩ := hpos
  have hIoc := ordConnected_graph_sub hK (fun q : Dosenos ↦ q.1.1)
    (continuous_fst.comp continuous_subtype_val) hq₁K hq₂K
    (s := {q : Dosenos | q.1.1 ∈ Ioc 0 q₂.1.1}) (fun _ hq ↦ ⟨hq₁_neg.le.trans hq.1.le, hq.2⟩)
    fun q hq _ _ h ↦ (dosenos_eq_of_fst_eq hq.1.ne' h.symm).symm
  intro q hq0; have hqm := dosenos_snd_mem_of_zero hq0
  exact (Subtype.ext (Prod.ext hq0 rfl) : q = dosenosLim q.1.2 hqm) ▸
    hK.isClosed.closure_subset_iff.mpr hIoc (mem_closure_dosenos_pos_Ioc hq₂_pos hqm)
private lemma isConnected_dosenos_wing_set {s : Set ℝ} (hs_sub : s ⊆ Icc (-1 : ℝ) 1 \ {0})
    (hs_conn : IsConnected s) : IsConnected {q : Dosenos | q.1.1 ∈ s} :=
  have : ConnectedSpace s := isConnected_iff_connectedSpace.mp hs_conn
  (Set.ext fun q ↦ ⟨fun hq ↦ ⟨⟨q.1.1, hq⟩, dosenos_eq_of_fst_eq (hs_sub hq).2 rfl⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩ : {q : Dosenos | q.1.1 ∈ s} = range fun x : s ↦ ⟨(x.1,
    Real.sin (1 / x.1)), mem_dosenosSet_iff.mpr (Or.inl ⟨hs_sub x.2, rfl⟩)⟩) ▸ isConnected_range
    (Continuous.subtype_mk (continuous_subtype_val.prodMk (Real.continuous_sin.comp
      (continuous_const.div continuous_subtype_val fun x ↦ (hs_sub x.2).2))) _)
private lemma isContinuum_dosenos_Icc {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h0 : 0 ∉ Icc a b) : IsContinuum {q : Dosenos | q.1.1 ∈ Icc a b} :=
  have hc := isConnected_dosenos_wing_set (fun _ (hx : _ ∈ Icc a b) ↦
    ⟨⟨ha.trans hx.1, hx.2.trans hb⟩, fun h ↦ h0 (h ▸ hx)⟩) (isConnected_Icc hab)
  ⟨hc.nonempty,
    (isClosed_Icc.preimage (continuous_fst.comp continuous_subtype_val)).isCompact, hc⟩
private lemma isConnected_dosenos_twoSided {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {s : Set ℝ} (hs_sub : s ⊆ Icc (-1 : ℝ) 1) (hs_conn : IsConnected s) {y₀ : ℝ} (hy₀ : y₀ ∈ s) :
    IsConnected ({q : Dosenos | q.1.1 ∈ Ioc 0 r} ∪ {q : Dosenos | q.1.1 ∈ Ico (-r) 0} ∪
      {q : Dosenos | q.1.1 = 0 ∧ q.1.2 ∈ s}) :=
  let p₀ := dosenosLim y₀ (hs_sub hy₀); let L := {q : Dosenos | q.1.1 = 0 ∧ q.1.2 ∈ s}
  have hRp := (isConnected_dosenos_wing_set (fun _ (hx : _ ∈ Ioc 0 r) ↦
    ⟨⟨by linarith [hx.1], hx.2.trans hr1⟩, hx.1.ne'⟩) (isConnected_Ioc hr0)).subset_closure
    subset_union_left (union_subset subset_closure (singleton_subset_iff.mpr
      (mem_closure_dosenos_pos_Ioc hr0 (hs_sub hy₀))))
  have hRn := (isConnected_dosenos_wing_set (fun _ (hx : _ ∈ Ico (-r) 0) ↦
    ⟨⟨by linarith [hx.1, hr1], by linarith [hx.2]⟩, hx.2.ne⟩)
    (isConnected_Ico (by linarith))).subset_closure subset_union_left (union_subset
      subset_closure (singleton_subset_iff.mpr (mem_closure_dosenos_neg_Ico hr0 (hs_sub hy₀))))
  have : ConnectedSpace s := isConnected_iff_connectedSpace.mp hs_conn
  have hL : IsConnected L := (Set.ext fun q ↦ ⟨fun ⟨h0, hy⟩ ↦ ⟨⟨q.1.2, hy⟩,
      Subtype.ext (Prod.ext h0.symm rfl)⟩, fun ⟨y, h⟩ ↦ h ▸ ⟨rfl, y.2⟩⟩ :
      L = range (fun y : s ↦ dosenosLim y.1 (hs_sub y.2))) ▸ isConnected_range
    (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _)
  (show ({q : Dosenos | q.1.1 ∈ Ioc 0 r} ∪ {p₀}) ∪ ({q : Dosenos | q.1.1 ∈ Ico (-r) 0} ∪ {p₀}) ∪
      L = {q : Dosenos | q.1.1 ∈ Ioc 0 r} ∪ {q : Dosenos | q.1.1 ∈ Ico (-r) 0} ∪ L from
    Set.ext fun q ↦ by
      simp only [mem_union, mem_singleton_iff, L]
      have : q = p₀ → q.1.1 = 0 ∧ q.1.2 ∈ s := fun h ↦ h ▸ ⟨rfl, hy₀⟩; tauto) ▸
    (hRp.union ⟨p₀, Or.inr rfl, Or.inr rfl⟩ hRn).union
      ⟨p₀, Or.inl (Or.inr rfl), rfl, hy₀⟩ hL
/-- The complement of `dosenosBotLimit` in `Dosenos` is connected. -/
theorem isConnected_compl_dosenosBotLimit : IsConnected (({dosenosBotLimit} : Set Dosenos)ᶜ) :=
  (Set.ext fun q ↦ ⟨fun hq ↦ by
    have hbox := dosenos_fst_mem_Icc q; rcases lt_trichotomy q.1.1 0 with hn | hz | hp
    · exact Or.inl (Or.inr ⟨hbox.1, hn⟩)
    · have hy := dosenos_snd_mem_of_zero hz
      exact Or.inr ⟨hz, lt_of_le_of_ne hy.1 (fun h ↦ hq (Subtype.ext (Prod.ext hz h.symm))), hy.2⟩
    · exact Or.inl (Or.inl ⟨hp, hbox.2⟩),
    fun hq hbot ↦ by
      rw [mem_singleton_iff.mp hbot] at hq; simp [dosenosBotLimit_coe] at hq⟩ :
    ({dosenosBotLimit} : Set Dosenos)ᶜ = {q : Dosenos | q.1.1 ∈ Ioc (0 : ℝ) 1} ∪
      {q : Dosenos | q.1.1 ∈ Ico (-1 : ℝ) 0} ∪
      {q : Dosenos | q.1.1 = 0 ∧ q.1.2 ∈ Ioc (-1 : ℝ) 1}) ▸
    isConnected_dosenos_twoSided zero_lt_one le_rfl Ioc_subset_Icc_self
      (isConnected_Ioc (by norm_num)) (by norm_num : (1 : ℝ) ∈ Ioc (-1) 1)
/-- `{dosenosBotLimit}` belongs to `NC₁(Dosenos)`. -/
theorem dosenosBotLimit_mem_ncHyperspace_one :
    ({dosenosBotLimit} : NonemptyCompacts Dosenos) ∈ ncHyperspace Dosenos 1 := by
  rw [mem_ncHyperspace_iff, NonemptyCompacts.coe_singleton, Nat.cast_one,
    enatCard_connectedComponents_eq_one_iff_isConnected.mpr isConnected_compl_dosenosBotLimit]
private lemma dosenos_fst_ne_zero_compl {q : Dosenos} (hq : q.1.1 ≠ 0) :
    q ∉ ({dosenosBotLimit} : Set Dosenos) := fun hb ↦
  hq (by rw [mem_singleton_iff.mp hb, dosenosBotLimit_coe])
/-- `{dosenosBotLimit}` fails to belong to `NSC₁(Dosenos)` (hence also `S₁`, `NB₁*`, `NB₁`,
`NWC₁`, and `CC₁`). -/
theorem dosenosBotLimit_notMem_nscHyperspace_one :
    ({dosenosBotLimit} : NonemptyCompacts Dosenos) ∉ nscHyperspace Dosenos 1 := fun hmem ↦ by
  have hQ6 := (isDegQ6_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl).mp
    ((mem_nscHyperspace_iff.mp hmem).resolve_left (singleton_coe_ne_univ dosenosBotLimit))
  obtain ⟨D, hDne, hDcpt, hDsub, hDcard, hDhit⟩ := hQ6.2 ![{q | q.1.1 < 0}, {q | 0 < q.1.1}]
    (Fin.forall_fin_two.mpr ⟨⟨isOpen_lt (continuous_fst.comp continuous_subtype_val)
        continuous_const, ⟨dosenosLeftEnd, by simp⟩, fun _ hq ↦ dosenos_fst_ne_zero_compl hq.ne⟩,
      ⟨isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val),
        ⟨dosenosRightEnd, by simp⟩, fun _ hq ↦ dosenos_fst_ne_zero_compl hq.ne'⟩⟩)
  have hsub := dosenos_limitBar_subset_of_isContinuum ⟨hDne, hDcpt, hDne,
    enatCard_connectedComponents_le_one_iff_isPreconnected.mp (by simpa using hDcard)⟩
    (let ⟨q, h1, h2⟩ := hDhit 0; ⟨q, h1, h2⟩) (let ⟨q, h1, h2⟩ := hDhit 1; ⟨q, h1, h2⟩)
  exact hDsub (hsub (show dosenosBotLimit.1.1 = 0 by simp)) rfl
private lemma dosenos_wing {B : Set Dosenos} (e : Dosenos) (heB : e ∈ B) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (h0 : 0 ∉ Icc a b) {v : Dosenos} (hv : v.1.1 ∈ Icc a b)
    (he : e.1.1 ∈ Icc a b) :
    ∃ D, IsContinuum D ∧ D ⊆ ({dosenosBotLimit} : Set Dosenos)ᶜ ∧ v ∈ D ∧ (B ∩ D).Nonempty :=
  ⟨{q : Dosenos | q.1.1 ∈ Icc a b}, isContinuum_dosenos_Icc ha hab hb h0,
    fun _ hq ↦ dosenos_fst_ne_zero_compl fun h ↦ h0 (h ▸ hq), hv, ⟨e, heB, he⟩⟩
/-- `{dosenosBotLimit}` belongs to `NB₂*(Dosenos)` (witnessed by
`{dosenosLeftEnd, dosenosRightEnd}`). -/
theorem dosenosBotLimit_mem_nbStarHyperspace_two :
    ({dosenosBotLimit} : NonemptyCompacts Dosenos) ∈ nbStarHyperspace Dosenos 2 := by
  refine mem_nbStarHyperspace_iff.mpr (Or.inr
    ((isDegQ4_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl).mpr
      ⟨{dosenosLeftEnd, dosenosRightEnd}, ⟨dosenosLeftEnd, mem_insert _ _⟩,
        (finite_singleton _).insert _, fun _ hq ↦ dosenos_fst_ne_zero_compl
          (by rcases hq with rfl | rfl <;> simp),
        (Set.ncard_insert_le _ _).trans (by simp), fun U hUo ⟨u, huU⟩ _ ↦ ?_⟩))
  obtain ⟨v, hvU, hvn | hvp⟩ : ∃ v ∈ U, v.1.1 < 0 ∨ 0 < v.1.1 := by
    rcases lt_trichotomy u.1.1 0 with h | h | h
    · exact ⟨u, huU, Or.inl h⟩
    · have hm := dosenos_snd_mem_of_zero h
      obtain ⟨v, hvU, hvR⟩ := mem_closure_iff.mp ((Subtype.ext (Prod.ext h rfl) :
        u = dosenosLim u.1.2 hm) ▸ mem_closure_dosenos_pos_Ioc zero_lt_one hm :
        u ∈ closure {q : Dosenos | q.1.1 ∈ Ioc (0 : ℝ) 1}) U hUo huU
      exact ⟨v, hvU, Or.inr (mem_ofPred_eq.mp hvR).1⟩
    · exact ⟨u, huU, Or.inr h⟩
  · have hm := dosenos_fst_mem_Icc v
    obtain ⟨D, hD, hDC, hvD, hBD⟩ := dosenos_wing dosenosLeftEnd (mem_insert _ _) le_rfl hm.1 hm.2
      (fun h ↦ hvn.not_ge h.2) ⟨hm.1, le_rfl⟩ (by simp [hm.1])
    exact ⟨D, hD, hDC, hBD, ⟨v, hvD, hvU⟩⟩
  · have hm := dosenos_fst_mem_Icc v
    obtain ⟨D, hD, hDC, hvD, hBD⟩ := dosenos_wing dosenosRightEnd
      (mem_insert_of_mem _ (mem_singleton _)) hm.1 hm.2 le_rfl
      (fun h ↦ hvp.not_ge h.1) ⟨le_rfl, hm.2⟩ (by simp [hm.2])
    exact ⟨D, hD, hDC, hBD, ⟨v, hvD, hvU⟩⟩
/-- `{dosenosBotLimit}` belongs to `NWC₃(Dosenos)` (witnessed by
`{dosenosLeftEnd, dosenosTopLimit, dosenosRightEnd}`). -/
theorem dosenosBotLimit_mem_nwcHyperspace_three :
    ({dosenosBotLimit} : NonemptyCompacts Dosenos) ∈ nwcHyperspace Dosenos 3 := by
  refine mem_nwcHyperspace_iff.mpr (Or.inr (isDegQ2_subtype_iff.mpr
    ⟨{dosenosLeftEnd, dosenosTopLimit, dosenosRightEnd}, ⟨dosenosLeftEnd, mem_insert _ _⟩,
      ((finite_singleton _).insert _).insert _, fun q hq hb ↦ by
        rcases hq with rfl | rfl | rfl <;> simp [Subtype.ext_iff] at hb; norm_num at hb,
      (Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp))), fun u hu ↦ ?_⟩))
  rcases lt_trichotomy u.1.1 0 with hu_neg | hu0 | hu_pos
  · have hm := dosenos_fst_mem_Icc u
    exact dosenos_wing dosenosLeftEnd (mem_insert _ _) le_rfl hm.1 hm.2
      (fun h ↦ hu_neg.not_ge h.2) ⟨hm.1, le_rfl⟩ (by simp [hm.1])
  · have hm := dosenos_snd_mem_of_zero hu0
    let g : ℝ → Dosenos := fun y ↦ dosenosLim (max (-1) (min 1 y))
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine ⟨g '' Icc u.1.2 1, isContinuum_Icc_graph g hm.2 (Continuous.subtype_mk
        (continuous_const.prodMk (continuous_const.max (continuous_const.min continuous_id)))
        _).continuousOn, ?_, ⟨u.1.2, ⟨le_rfl, hm.2⟩, Subtype.ext (Prod.ext hu0.symm
        (by dsimp [g, dosenosLim]; rw [min_eq_right hm.2, max_eq_right hm.1]))⟩,
      ⟨dosenosTopLimit, Or.inr (Or.inl rfl), ⟨1, ⟨hm.2, le_rfl⟩, Subtype.ext (Prod.ext rfl
        (by dsimp [g, dosenosLim]; norm_num))⟩⟩⟩
    rintro _ ⟨y, hy, rfl⟩ hbot
    have hy_eq : max (-1 : ℝ) (min 1 y) = -1 :=
      congrArg (fun z : Dosenos ↦ z.1.2) (mem_singleton_iff.mp hbot)
    rw [min_eq_right hy.2, max_eq_right (hm.1.trans hy.1)] at hy_eq
    exact hu (mem_singleton_iff.mpr
      (Subtype.ext (Prod.ext hu0 (le_antisymm (hy.1.trans hy_eq.le) hm.1))))
  · have hm := dosenos_fst_mem_Icc u
    exact dosenos_wing dosenosRightEnd (Or.inr (Or.inr rfl)) hm.1 hm.2 le_rfl
      (fun h ↦ hu_pos.not_ge h.1) ⟨le_rfl, hm.2⟩ (by simp [hm.2])
/-- For every `n : ℕ`, `{dosenosBotLimit}` does not belong to `CC_n(Dosenos)`. -/
theorem dosenosBotLimit_notMem_ccHyperspace (n : ℕ) :
    ({dosenosBotLimit} : NonemptyCompacts Dosenos) ∉ ccHyperspace Dosenos n := fun hcc ↦
  dosenosBotLimit_notMem_nscHyperspace_one <| nonCutHyperspace_nsc (X := Dosenos) ▸
    ccHyperspace_subset_nonCutHyperspace .nsc 1 (lemaCCn hcc isConnected_compl_dosenosBotLimit)
/-- In `Dosenos`, `{dosenosBotLimit}` has a `1`-component complement and lies in
`NWC₃`, `NB₃`, `NB₂*`, `S₂`, `NSC₂`, yet fails `NSC₁`, `S₁`, `NB₁*`, `NB₁`, `NWC₁`, and `CC_n`. -/
theorem dosenosBotLimit_remark_counterexample :
    let A₀ : NonemptyCompacts Dosenos := {dosenosBotLimit}
    ENat.card (ConnectedComponents ↥(A₀ : Set Dosenos)ᶜ) = 1 ∧
      A₀ ∈ nwcHyperspace Dosenos 3 ∧ A₀ ∈ nbHyperspace Dosenos 3 ∧
      A₀ ∈ nbStarHyperspace Dosenos 2 ∧ A₀ ∈ shoreHyperspace Dosenos 2 ∧
      A₀ ∈ nscHyperspace Dosenos 2 ∧ A₀ ∉ nscHyperspace Dosenos 1 ∧
      A₀ ∉ shoreHyperspace Dosenos 1 ∧ A₀ ∉ nbStarHyperspace Dosenos 1 ∧
      A₀ ∉ nbHyperspace Dosenos 1 ∧ A₀ ∉ nwcHyperspace Dosenos 1 ∧
      ∀ n : ℕ, A₀ ∉ ccHyperspace Dosenos n := by
  let h2 := dosenosBotLimit_mem_nbStarHyperspace_two
  let h3 := dosenosBotLimit_mem_nwcHyperspace_three
  let hnsc1 := dosenosBotLimit_notMem_nscHyperspace_one
  obtain ⟨-, h23, h34, h45, h56, -⟩ := contentions_chain (X := Dosenos) 1
  exact ⟨enatCard_connectedComponents_eq_one_iff_isConnected.mpr
      (by simpa using isConnected_compl_dosenosBotLimit),
    h3, nwcHyperspace_subset_nbHyperspace h3, h2, nbStarHyperspace_subset_shoreHyperspace h2,
    shoreHyperspace_subset_nscHyperspace (nbStarHyperspace_subset_shoreHyperspace h2), hnsc1,
    fun h ↦ hnsc1 (h56 h), fun h ↦ hnsc1 (h56 (h45 h)), fun h ↦ hnsc1 (h56 (h45 (h34 h))),
    fun h ↦ hnsc1 (h56 (h45 (h34 (h23 h)))), dosenosBotLimit_notMem_ccHyperspace⟩
/-- For all `n ≥ 2`, `CC_n(Dosenos)` differs from `NB_n*(Dosenos)`, `S_n(Dosenos)`, and
`NSC_n(Dosenos)`. -/
theorem dosenos_hyperspace_ne_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ccHyperspace Dosenos n ≠ nbStarHyperspace Dosenos n ∧
      ccHyperspace Dosenos n ≠ shoreHyperspace Dosenos n ∧
      ccHyperspace Dosenos n ≠ nscHyperspace Dosenos n :=
  have hnb4 : ({dosenosBotLimit} : NonemptyCompacts Dosenos) ∈ nbStarHyperspace Dosenos n :=
    nonCutHyperspace_nbStar (X := Dosenos) ▸ nonCutHyperspace_mono .nbStar hn
      (nonCutHyperspace_nbStar (X := Dosenos) ▸ dosenosBotLimit_mem_nbStarHyperspace_two)
  have hS := nbStarHyperspace_subset_shoreHyperspace hnb4
  ⟨fun h ↦ dosenosBotLimit_notMem_ccHyperspace n (h ▸ hnb4),
    fun h ↦ dosenosBotLimit_notMem_ccHyperspace n (h ▸ hS),
    fun h ↦ dosenosBotLimit_notMem_ccHyperspace n (h ▸ shoreHyperspace_subset_nscHyperspace hS)⟩
/-- For all `n ≥ 3`, `CC_n(Dosenos)` differs from `NWC_n(Dosenos)` and `NB_n(Dosenos)`. -/
theorem dosenos_hyperspace_ne_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ccHyperspace Dosenos n ≠ nwcHyperspace Dosenos n ∧
      ccHyperspace Dosenos n ≠ nbHyperspace Dosenos n :=
  have hnwc : ({dosenosBotLimit} : NonemptyCompacts Dosenos) ∈ nwcHyperspace Dosenos n :=
    nonCutHyperspace_nwc (X := Dosenos) ▸ nonCutHyperspace_mono .nwc hn
      (nonCutHyperspace_nwc (X := Dosenos) ▸ dosenosBotLimit_mem_nwcHyperspace_three)
  ⟨fun h ↦ dosenosBotLimit_notMem_ccHyperspace n (h ▸ hnwc),
    fun h ↦ dosenosBotLimit_notMem_ccHyperspace n (h ▸ nwcHyperspace_subset_nbHyperspace hnwc)⟩
private lemma dosenos_isAposyndeticAtWith_of_ne_zero {S : Set Dosenos} (hSo : IsOpen S)
    {q : Dosenos} (hqS : q ∈ S) (hq0 : q.1.1 ≠ 0) :
    ∃ D : Set Dosenos, IsContinuum D ∧ D ⊆ S ∧ q ∈ interior D := by
  obtain ⟨W, hWo, hSW⟩ := isOpen_induced_iff.mp hSo
  let φ : ℝ → ℝ × ℝ := fun x ↦ (x, Real.sin (1 / x))
  have hφ : ContinuousAt φ q.1.1 := continuousAt_id.prodMk
    (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hq0))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hφ.preimage_mem_nhds (hWo.mem_nhds <|
    (Prod.ext rfl (dosenos_snd_of_ne_zero hq0).symm : φ q.1.1 = q.1).symm ▸
      (hSW.symm.subset hqS)))
  let δ' := min (δ / 2) (|q.1.1| / 2)
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (by positivity)
  let a := max (-1) (q.1.1 - δ'); let b := min 1 (q.1.1 + δ')
  have h0_not : 0 ∉ Icc a b := fun h0 ↦ by
    have : |q.1.1 - 0| ≤ δ' := abs_le.mpr
      ⟨by linarith [h0.2, min_le_right 1 (q.1.1 + δ')],
       by linarith [h0.1, le_max_right (-1) (q.1.1 - δ')]⟩
    rw [sub_zero] at this; linarith [min_le_right (δ / 2) (|q.1.1| / 2), abs_pos.mpr hq0]
  refine ⟨{z : Dosenos | z.1.1 ∈ Icc a b}, isContinuum_dosenos_Icc (le_max_left _ _)
      (le_min (max_le (by norm_num) (by linarith [(dosenos_fst_mem_Icc q).2]))
        (max_le (by linarith [(dosenos_fst_mem_Icc q).1]) (by linarith)))
      (min_le_left _ _) h0_not, fun z hz ↦ ?_,
    mem_interior.mpr ⟨{z : Dosenos | q.1.1 - δ' < z.1.1 ∧ z.1.1 < q.1.1 + δ'},
      fun z hz ↦ ⟨max_le (dosenos_fst_mem_Icc z).1 hz.1.le,
        le_min (dosenos_fst_mem_Icc z).2 hz.2.le⟩,
      (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const),
      ⟨by linarith, by linarith⟩⟩⟩
  rw [← hSW, mem_preimage, ← (Prod.ext rfl (dosenos_snd_of_ne_zero
    fun hz0 ↦ h0_not (hz0 ▸ hz)).symm : φ z.1.1 = z.1)]
  exact hδ (Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]; have := min_le_left (δ / 2) (|q.1.1| / 2)
    exact ⟨by linarith [hz.1, le_max_right (-1) (q.1.1 - δ')],
      by linarith [hz.2, min_le_right 1 (q.1.1 + δ')]⟩)
private lemma isContinuum_abs_le_dosenos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsContinuum {z : Dosenos | |z.1.1| ≤ r} :=
  have hconn := (Set.ext fun z ↦ by
    rw [mem_ofPred_eq, abs_le]; refine ⟨fun hzr ↦ ?_, fun hzr ↦ ?_⟩
    · rcases lt_trichotomy z.1.1 0 with hn | hz0 | hp
      exacts [Or.inl (Or.inr ⟨hzr.1, hn⟩), Or.inr ⟨hz0, dosenos_snd_mem_of_zero hz0⟩,
        Or.inl (Or.inl ⟨hp, hzr.2⟩)]
    · rcases hzr with (⟨_, h2⟩ | ⟨h1, _⟩) | ⟨h0, -⟩
      exacts [⟨by linarith, h2⟩, ⟨h1, by linarith⟩, h0.symm ▸ ⟨by linarith, hr0.le⟩] :
    {z : Dosenos | |z.1.1| ≤ r} = {q : Dosenos | q.1.1 ∈ Ioc 0 r} ∪
      {q : Dosenos | q.1.1 ∈ Ico (-r) 0} ∪ {q : Dosenos | q.1.1 = 0 ∧ q.1.2 ∈ Icc (-1 : ℝ) 1}) ▸
    isConnected_dosenos_twoSided hr0 hr1 Subset.rfl (isConnected_Icc (by norm_num))
      (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
  ⟨hconn.nonempty, (isClosed_le (continuous_abs.comp
    (continuous_fst.comp continuous_subtype_val)) continuous_const).isCompact, hconn⟩
/-- In `Dosenos`, every hyperspace from `CC₁` through `NSC₁` coincides. -/
theorem dosenos_degree_one_equalities :
    ccHyperspace Dosenos 1 = nwcHyperspace Dosenos 1 ∧
      nwcHyperspace Dosenos 1 = nbHyperspace Dosenos 1 ∧
      nbHyperspace Dosenos 1 = nbStarHyperspace Dosenos 1 ∧
      nbStarHyperspace Dosenos 1 = shoreHyperspace Dosenos 1 ∧
      shoreHyperspace Dosenos 1 = nscHyperspace Dosenos 1 := by
  have hnsc_sub_cc : nscHyperspace Dosenos 1 ⊆ ccHyperspace Dosenos 1 := fun A hA ↦ by
    by_cases hAu : (A : Set Dosenos) = univ; · exact mem_ccHyperspace_iff.mpr (Or.inl hAu)
    have hSo : IsOpen (A : Set Dosenos)ᶜ := A.isCompact.isClosed.isOpen_compl
    refine ccnncnaposyndetic.mpr ⟨isAposyndeticWith_iff.mpr fun q hqS ↦
        isAposyndeticAtWith_iff.mpr ?_, nscHyperspace_subset_ncHyperspace hA⟩
    by_cases hq0 : q.1.1 = 0
    · have hqm := dosenos_snd_mem_of_zero hq0
      have hq_eq : q = dosenosLim q.1.2 hqm := Subtype.ext (Prod.ext hq0 rfl)
      obtain ⟨u₁, hu₁S, hu₁R⟩ := mem_closure_iff.mp (hq_eq ▸ mem_closure_dosenos_neg_Ico
        zero_lt_one hqm : q ∈ closure {z : Dosenos | z.1.1 ∈ Ico (-1 : ℝ) 0}) _ hSo hqS
      obtain ⟨u₂, hu₂S, hu₂R⟩ := mem_closure_iff.mp (hq_eq ▸ mem_closure_dosenos_pos_Ioc
        zero_lt_one hqm : q ∈ closure {z : Dosenos | z.1.1 ∈ Ioc (0 : ℝ) 1}) _ hSo hqS
      have hQ6 := (isDegQ6_subtype_iff_of_isOpen hSo).mp
        ((mem_nscHyperspace_iff.mp hA).resolve_left hAu)
      obtain ⟨K, hKne, hKcpt, hKS, hKcard, hKhit⟩ := hQ6.2
        ![(A : Set Dosenos)ᶜ ∩ {z | z.1.1 < 0}, (A : Set Dosenos)ᶜ ∩ {z | 0 < z.1.1}]
        (Fin.forall_fin_two.mpr ⟨⟨hSo.inter (isOpen_lt
            (continuous_fst.comp continuous_subtype_val) continuous_const),
            ⟨u₁, hu₁S, hu₁R.2⟩, inter_subset_left⟩,
          ⟨hSo.inter (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)),
            ⟨u₂, hu₂S, hu₂R.1⟩, inter_subset_left⟩⟩)
      have hL_sub : {z : Dosenos | z.1.1 = 0} ⊆ (A : Set Dosenos)ᶜ :=
        (dosenos_limitBar_subset_of_isContinuum ⟨hKne, hKcpt, hKne,
          enatCard_connectedComponents_le_one_iff_isPreconnected.mp (by simpa using hKcard)⟩
          (by obtain ⟨z, h1, -, h2⟩ := hKhit 0; exact ⟨z, h1, h2⟩)
          (by obtain ⟨z, h1, -, h2⟩ := hKhit 1; exact ⟨z, h1, h2⟩)).trans hKS
      obtain ⟨a₀, ha₀A, ha₀_min⟩ := A.isCompact.exists_isMinOn A.nonempty
        (continuous_abs.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
      have ha₀_pos : 0 < |a₀.1.1| := abs_pos.mpr fun h0 ↦ hL_sub h0 ha₀A
      let r := min (|a₀.1.1| / 2) 1; have hr0 : 0 < r := lt_min (by linarith) zero_lt_one
      refine ⟨{z : Dosenos | |z.1.1| ≤ r}, isContinuum_abs_le_dosenos hr0 (min_le_right _ _),
        fun z (hz : |z.1.1| ≤ r) hzA ↦ by
          have hle : |a₀.1.1| ≤ |z.1.1| := ha₀_min hzA
          linarith [hz.trans (min_le_left (|a₀.1.1| / 2) 1)],
        mem_interior.mpr ⟨{z : Dosenos | |z.1.1| < r}, fun z (hz : |z.1.1| < r) ↦ hz.le,
          isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_subtype_val))
            continuous_const, by change |q.1.1| < r; rw [hq0, abs_zero]; exact hr0⟩⟩
    · exact dosenos_isAposyndeticAtWith_of_ne_zero hSo hqS hq0
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := contentions_chain (X := Dosenos) 1
  exact ⟨Subset.antisymm h1 (h2.trans (h3.trans (h4.trans (h5.trans hnsc_sub_cc)))),
    Subset.antisymm h2 (h3.trans (h4.trans (h5.trans (hnsc_sub_cc.trans h1)))),
    Subset.antisymm h3 (h4.trans (h5.trans (hnsc_sub_cc.trans (h1.trans h2)))),
    Subset.antisymm h4 (h5.trans (hnsc_sub_cc.trans (h1.trans (h2.trans h3)))),
    Subset.antisymm h5 (hnsc_sub_cc.trans (h1.trans (h2.trans (h3.trans h4))))⟩
end DosenosExample

/-! ### Part 3: Failure of Interior-Subset Inheritance Beyond `NBO_n` -/
section UltimoejemploAndSineCompanion
/-- `Circle` is locally connected as an open quotient of `ℝ` under `Circle.exp`. -/
theorem locallyConnectedSpace_circle : LocallyConnectedSpace Circle :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap
    Circle.exp.continuous Circle.exp_surjective).isCoinducing.locallyConnectedSpace
/-- Every singleton `{z}` of `Circle` belongs to `CC₁(Circle)`. -/
theorem singleton_mem_ccHyperspace_one_circle (z : Circle) :
    ({z} : NonemptyCompacts Circle) ∈ ccHyperspace Circle 1 := by
  have : LocallyConnectedSpace Circle := locallyConnectedSpace_circle
  rw [← localyconnect, mem_ncHyperspace_iff, NonemptyCompacts.coe_singleton, Nat.cast_one]
  exact (enatCard_connectedComponents_eq_one_iff_isConnected.mpr (isConnected_compl_circle z)).le
/-- The point fiber `circleOfPseudoArcsProj ⁻¹' {z}` packaged as a `NonemptyCompacts` subset of
`CircleOfPseudoArcs`. -/
noncomputable def circleOfPseudoArcsFiber (z : Circle) : NonemptyCompacts CircleOfPseudoArcs :=
  let _ : CompactSpace CircleOfPseudoArcs := compactSpace_circleOfPseudoArcs
  preimageNonemptyCompacts isTerminalDecompositionMap_circleOfPseudoArcsProj.continuous
    isTerminalDecompositionMap_circleOfPseudoArcsProj.surjective {z}
@[simp] lemma coe_circleOfPseudoArcsFiber (z : Circle) :
    (circleOfPseudoArcsFiber z : Set CircleOfPseudoArcs) = circleOfPseudoArcsProj ⁻¹' {z} :=
  let _ : CompactSpace CircleOfPseudoArcs := compactSpace_circleOfPseudoArcs
  (coe_preimageNonemptyCompacts _ _ _).trans (by rw [NonemptyCompacts.coe_singleton])
/-- Every point fiber `circleOfPseudoArcsProj ⁻¹' {z}` belongs to `CC₁(CircleOfPseudoArcs)`. -/
theorem circleOfPseudoArcsFiber_mem_ccHyperspace_one (z : Circle) :
    circleOfPseudoArcsFiber z ∈ ccHyperspace CircleOfPseudoArcs 1 :=
  let _ : CompactSpace CircleOfPseudoArcs := compactSpace_circleOfPseudoArcs
  mono_cc isTerminalDecompositionMap_circleOfPseudoArcsProj.isMonotoneSurjection
    (singleton_mem_ccHyperspace_one_circle z)
private lemma notMem_nwc_cc_of_notMem_nb {X : Type*} [TopologicalSpace X]
    {C : NonemptyCompacts X} (h : C ∉ nbHyperspace X 1) :
    C ∉ nbHyperspace X 1 ∧ C ∉ nwcHyperspace X 1 ∧ C ∉ ccHyperspace X 1 :=
  ⟨h, fun hw ↦ h (nwcHyperspace_subset_nbHyperspace hw),
    fun hc ↦ h (nwcHyperspace_subset_nbHyperspace (ccHyperspace_subset_nwcHyperspace hc))⟩
private lemma exists_continuum_of_nb_one_singleton {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : NonemptyCompacts X} (hmem : C ∈ nbHyperspace X 1) {p : X} (hpC : p ∉ (C : Set X))
    {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) (hUC : U ⊆ (C : Set X)ᶜ) :
    ∃ D : Set X, IsContinuum D ∧ D ⊆ (C : Set X)ᶜ ∧ p ∈ D ∧ (D ∩ U).Nonempty := by
  have hQ3 := (isDegQ3_subtype_iff_of_isOpen C.isCompact.isClosed.isOpen_compl).mp
    ((mem_nbHyperspace_iff.mp hmem).resolve_left fun hu ↦ hpC (hu.symm ▸ mem_univ p))
  obtain ⟨B, -, hBfin, -, hBcard, hpB, hB⟩ := hQ3.2 p hpC
  have hBeq : B = {p} := (Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hpB)
    (hBcard.trans (ncard_singleton p).symm.le) hBfin).symm
  obtain ⟨D, hD, hDC, ⟨b, hbB, hbD⟩, hDU⟩ := hB U hUo hUne hUC
  exact ⟨D, hD, hDC, (mem_singleton_iff.mp (hBeq ▸ hbB)).symm ▸ hbD, hDU⟩
/-- Any proper nonempty compact subset `C ⊂ circleOfPseudoArcsProj ⁻¹' {z}` fails to belong to
`NB₁`, `NWC₁`, and `CC₁` of `CircleOfPseudoArcs`. -/
theorem notMem_nbHyperspace_one_of_ssubset_fiber_circleOfPseudoArcs {z : Circle}
    {C : NonemptyCompacts CircleOfPseudoArcs}
    (hC : (C : Set CircleOfPseudoArcs) ⊂ circleOfPseudoArcsProj ⁻¹' {z}) :
    C ∉ nbHyperspace CircleOfPseudoArcs 1 ∧ C ∉ nwcHyperspace CircleOfPseudoArcs 1 ∧
      C ∉ ccHyperspace CircleOfPseudoArcs 1 := notMem_nwc_cc_of_notMem_nb fun hmem ↦ by
  obtain ⟨p, hp_fib, hpC⟩ := not_subset.mp hC.2
  have : Nontrivial Circle := ⟨⟨1, -1, by norm_num [Circle.ext_iff]⟩⟩
  obtain ⟨w, hwz⟩ := exists_ne z
  obtain ⟨q₀, hq₀⟩ := isTerminalDecompositionMap_circleOfPseudoArcsProj.surjective w
  obtain ⟨D, hD, hDC, hpD, u, huD, huU⟩ := exists_continuum_of_nb_one_singleton hmem hpC
    (isClosed_singleton.preimage
      isTerminalDecompositionMap_circleOfPseudoArcsProj.continuous).isOpen_compl
    ⟨q₀, fun h ↦ hwz (hq₀.symm.trans h)⟩ (compl_subset_compl.mpr hC.1)
  obtain ⟨c, hcC⟩ := C.nonempty
  exact hDC (isTerminalDecompositionMap_circleOfPseudoArcsProj.fiber_subset_of_nontrivial_image
    hD ⟨p, hpD, hp_fib⟩ ⟨_, ⟨u, huD, rfl⟩, huU⟩ (hC.1 hcC)) hcC
/-- Concrete instance of `\label{ultimoejemplo}` on `CircleOfPseudoArcs`: for any `z : Circle`,
`circleOfPseudoArcsFiber z` has empty interior and lies in `CC₁`, yet its singleton subcompact
`{x} ⊂ circleOfPseudoArcsFiber z` fails `NB₁`, `NWC₁`, and `CC₁`. -/
theorem exists_ssubset_fiber_notMem_hyperspaces_circleOfPseudoArcs (z : Circle) :
    interior (circleOfPseudoArcsFiber z : Set CircleOfPseudoArcs) = ∅ ∧
      circleOfPseudoArcsFiber z ∈ ccHyperspace CircleOfPseudoArcs 1 ∧
      ∃ C : NonemptyCompacts CircleOfPseudoArcs,
        interior (circleOfPseudoArcsFiber z : Set CircleOfPseudoArcs) ⊆
          (C : Set CircleOfPseudoArcs) ∧
        (C : Set CircleOfPseudoArcs) ⊂ (circleOfPseudoArcsFiber z : Set CircleOfPseudoArcs) ∧
        C ∉ nbHyperspace CircleOfPseudoArcs 1 ∧ C ∉ nwcHyperspace CircleOfPseudoArcs 1 ∧
        C ∉ ccHyperspace CircleOfPseudoArcs 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := nontrivial_fiber_circleOfPseudoArcsProj z
  have hss : (({x} : NonemptyCompacts CircleOfPseudoArcs) : Set CircleOfPseudoArcs) ⊂
      circleOfPseudoArcsProj ⁻¹' {z} := by
    rw [NonemptyCompacts.coe_singleton]
    exact ⟨singleton_subset_iff.mpr hx, fun h ↦ hxy (mem_singleton_iff.mp (h hy)).symm⟩
  exact ⟨by rw [coe_circleOfPseudoArcsFiber, interior_fiber_circleOfPseudoArcsProj_eq_empty z],
    circleOfPseudoArcsFiber_mem_ccHyperspace_one z, {x},
    by simp [interior_fiber_circleOfPseudoArcsProj_eq_empty z],
    by rw [coe_circleOfPseudoArcsFiber]; exact hss,
    notMem_nbHyperspace_one_of_ssubset_fiber_circleOfPseudoArcs hss⟩
/-- The limit bar `{0} × [-1, 1]` of `OneSidedSine` packaged as a `NonemptyCompacts`. -/
def oneSidedSineLimitBar : NonemptyCompacts OneSidedSine where
  carrier := {q : OneSidedSine | q.1.1 = 0}
  isCompact' :=
    (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).isCompact
  nonempty' := ⟨oneSidedSineBotLimit, by simp [oneSidedSineBotLimit_coe]⟩
@[simp] lemma coe_oneSidedSineLimitBar :
    (oneSidedSineLimitBar : Set OneSidedSine) = {q : OneSidedSine | q.1.1 = 0} := by rfl
private lemma mem_closure_oneSidedSine_Ioc {r : ℝ} (hr : 0 < r) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    (⟨(0, y), mem_oneSidedSineSet_iff.mpr (Or.inr ⟨rfl, hy⟩)⟩ : OneSidedSine) ∈
      closure {q : OneSidedSine | q.1.1 ∈ Ioc 0 r} :=
  Metric.mem_closure_iff.mpr fun _ hε ↦
    let ⟨x, hx0, hxr, hx1, hsin, hdist⟩ := inv_sin_mem_ball y hr hε hy
    ⟨⟨(x, y), hsin ▸ mem_oneSidedSineSet_iff.mpr (Or.inl ⟨⟨hx0, hx1⟩, rfl⟩)⟩,
      ⟨hx0, hxr⟩, by rw [Subtype.dist_eq, dist_comm]; exact hdist⟩
/-- The limit bar of `OneSidedSine` has empty interior. -/
theorem interior_oneSidedSineLimitBar_eq_empty :
    interior (oneSidedSineLimitBar : Set OneSidedSine) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro q hq
  have hq0 : q.1.1 = 0 := by simpa [coe_oneSidedSineLimitBar] using interior_subset hq
  have hq_mem := ((mem_oneSidedSineSet_iff.mp q.2).resolve_left fun h ↦ h.1.1.ne' hq0).2
  have hcl : q ∈ closure {z : OneSidedSine | z.1.1 ∈ Ioc (0 : ℝ) 1} :=
    (Subtype.ext (Prod.ext hq0 rfl) : q = ⟨(0, q.1.2), _⟩) ▸
      mem_closure_oneSidedSine_Ioc zero_lt_one hq_mem
  obtain ⟨p, hp_int, hp_pos⟩ := mem_closure_iff.mp hcl _ isOpen_interior hq
  linarith [(mem_ofPred_eq.mp hp_pos).1,
    show p.1.1 = 0 by simpa [coe_oneSidedSineLimitBar] using interior_subset hp_int]
/-- Under standard Lean axioms, `oneSidedSineLimitBar ∈ CC₁(OneSidedSine)`. -/
theorem oneSidedSineLimitBar_mem_ccHyperspace_one :
    oneSidedSineLimitBar ∈ ccHyperspace OneSidedSine 1 := by
  refine mem_ccHyperspace_iff.mpr (Or.inr
    ((isDegQ1_subtype_iff_of_isOpen oneSidedSineLimitBar.isCompact.isClosed.isOpen_compl).mpr
      ⟨{oneSidedSineRightEnd}, singleton_nonempty _, finite_singleton _,
        singleton_subset_iff.mpr (by simp [coe_oneSidedSineLimitBar]), (ncard_singleton _).le,
        fun q hq ↦ ?_⟩))
  rw [coe_oneSidedSineLimitBar, mem_compl_iff, mem_ofPred_eq] at hq
  have hq' := (mem_oneSidedSineSet_iff.mp q.2).resolve_right fun h ↦ hq h.1
  let a := q.1.1 / 2; have ha0 : 0 < a := by dsimp [a]; linarith [hq'.1.1]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [hq'.1.2]
  let g : ℝ → OneSidedSine := fun x ↦ let u := max a (min 1 x)
    ⟨(u, Real.sin (1 / u)), mem_oneSidedSineSet_iff.mpr
      (Or.inl ⟨⟨ha0.trans_le (le_max_left _ _), max_le ha1 (min_le_left _ _)⟩, rfl⟩)⟩
  refine ⟨g '' Icc a 1, isContinuum_Icc_graph g ha1 (Continuous.subtype_mk
      ((continuous_const.max (continuous_const.min continuous_id)).prodMk
        (Real.continuous_sin.comp (continuous_const.div
          (continuous_const.max (continuous_const.min continuous_id))
          fun x ↦ (ha0.trans_le (le_max_left _ _)).ne'))) _).continuousOn,
    by rintro _ ⟨x, -, rfl⟩ hx0; rw [coe_oneSidedSineLimitBar, mem_ofPred_eq] at hx0
       exact (ha0.trans_le (le_max_left _ _)).ne' hx0,
    mem_interior.mpr ⟨{z : OneSidedSine | a < z.1.1}, fun z hz ↦ by
        have hz' := (mem_oneSidedSineSet_iff.mp z.2).resolve_right fun h ↦ (ha0.trans hz).ne' h.1
        refine ⟨z.1.1, ⟨hz.le, hz'.1.2⟩, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
          dsimp [g] <;> rw [min_eq_right hz'.1.2, max_eq_right hz.le]; exact hz'.2.symm,
      isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val),
      show a < q.1.1 by dsimp [a]; linarith [hq'.1.1]⟩,
    ⟨oneSidedSineRightEnd, rfl, 1, ⟨ha1, le_rfl⟩, Subtype.ext <| by
      dsimp [g]; rw [min_self, max_eq_right ha1, oneSidedSineRightEnd_coe, div_one]⟩⟩
/-- Unconditional companion to `\label{ultimoejemplo}` on `OneSidedSine` under standard Lean
axioms: `oneSidedSineLimitBar` has empty interior and belongs to `CC₁(OneSidedSine)`, yet
`{oneSidedSineBotLimit} ⊂ oneSidedSineLimitBar` fails `NB₁`, `NWC₁`, and `CC₁`. -/
theorem oneSidedSine_intaba_counterexample_cc_nwc_nb :
    interior (oneSidedSineLimitBar : Set OneSidedSine) = ∅ ∧
      oneSidedSineLimitBar ∈ ccHyperspace OneSidedSine 1 ∧
      interior (oneSidedSineLimitBar : Set OneSidedSine) ⊆
        ({oneSidedSineBotLimit} : Set OneSidedSine) ∧
      ({oneSidedSineBotLimit} : Set OneSidedSine) ⊂ (oneSidedSineLimitBar : Set OneSidedSine) ∧
      ({oneSidedSineBotLimit} : NonemptyCompacts OneSidedSine) ∉ nbHyperspace OneSidedSine 1 ∧
      ({oneSidedSineBotLimit} : NonemptyCompacts OneSidedSine) ∉ nwcHyperspace OneSidedSine 1 ∧
      ({oneSidedSineBotLimit} : NonemptyCompacts OneSidedSine) ∉ ccHyperspace OneSidedSine 1 := by
  let q₀ : OneSidedSine := ⟨(0, 0), mem_oneSidedSineSet_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)⟩
  have hq₀_ne : q₀ ≠ oneSidedSineBotLimit := fun h ↦ by simp [q₀, Subtype.ext_iff] at h
  have hss : ({oneSidedSineBotLimit} : Set OneSidedSine) ⊂
      (oneSidedSineLimitBar : Set OneSidedSine) := by
    rw [coe_oneSidedSineLimitBar]
    exact ⟨singleton_subset_iff.mpr (by simp), fun h ↦ hq₀_ne (mem_singleton_iff.mp (h rfl))⟩
  refine ⟨interior_oneSidedSineLimitBar_eq_empty, oneSidedSineLimitBar_mem_ccHyperspace_one,
    by rw [interior_oneSidedSineLimitBar_eq_empty]; exact empty_subset _, hss,
    notMem_nwc_cc_of_notMem_nb fun hmem ↦ ?_⟩
  obtain ⟨D, hD, hDbot, hq₀D, u, huD, huU⟩ := exists_continuum_of_nb_one_singleton hmem hq₀_ne
    (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val))
    ⟨oneSidedSineRightEnd, by simp⟩ fun z (hz : (0 : ℝ) < z.1.1) hbot ↦ by
      rw [mem_singleton_iff.mp hbot, oneSidedSineBotLimit_coe] at hz; norm_num at hz
  have hIoc_sub := ordConnected_graph_sub hD (fun z : OneSidedSine ↦ z.1.1)
    (continuous_fst.comp continuous_subtype_val) hq₀D huD
    (s := {z : OneSidedSine | z.1.1 ∈ Ioc 0 u.1.1}) (fun _ hz ↦ ⟨hz.1.le, hz.2⟩)
    fun z hz z' _ hEq ↦ (Subtype.ext (Prod.ext hEq.symm <| by
      have h1 := ((mem_oneSidedSineSet_iff.mp z.2).resolve_right fun h ↦ hz.1.ne' h.1).2
      have h2 := ((mem_oneSidedSineSet_iff.mp z'.2).resolve_right fun h ↦ hz.1.ne' (hEq ▸ h.1)).2
      rw [h1, h2, hEq])).symm
  exact hDbot (hD.isClosed.closure_subset_iff.mpr hIoc_sub <|
    (Subtype.ext (by rw [oneSidedSineBotLimit_coe]) : oneSidedSineBotLimit =
      (⟨(0, -1), mem_oneSidedSineSet_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)⟩ : OneSidedSine)) ▸
      mem_closure_oneSidedSine_Ioc (huU : 0 < u.1.1) (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)) rfl
end UltimoejemploAndSineCompanion

end Papers.arxiv_2403_15595
