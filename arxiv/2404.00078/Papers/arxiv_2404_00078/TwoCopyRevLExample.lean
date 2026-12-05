module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.ReversedLExamples

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4 Example 4.3: Non-Ergodic Glued Two-Copy Reversed L-Surface (`ex23`)

This module formalizes Example 4.3 (`\label{ex23}`, `paper-ids-bcy.tex:1550–1579`, Figure 16) of
Section 4 of `arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen,
Y. Yang):

- **`twoCopyRevLRegion`, `twoCopyEdgeTarget`, `twoCopyFlowDom`, `twoCopyTopology`,
  `twoCopyTransientSet`, `twoCopyRecurrentSet`**: two copies `{(0, 0), (1, 0), (1, 1)}` and
  `{(0, 2), (1, 2), (1, 3)}` of the horizontally reversed L-surface glued vertically along `x = 1`
  with identical one-sided barriers `B₁, B₂ = [1 - b, 1)` (`0 < α < b < 1`).
- **Example 4.3 (`ex23_two_invariant_components_and_non_ergodic`)**: for `0 < α < b < 1` and
  `Irrational α`, `twoCopyRecurrentSet b α` decomposes into two disjoint measurable subsets `R₁` and
  `R₂` (`R₁ ∪ R₂ = twoCopyRecurrentSet b α`), each of `twoCopyPhaseMeasure ≥ 1 > 0`, such that the
  semiflow `twoCopyFlowDom b α t ht` never carries any point of `R₁` into `R₂` or any point of `R₂`
  into `R₁` (`Disjoint (twoCopyFlowDom b α t ht '' R₁) R₂` and symmetrically), and consequently for
  every `t ≥ 0` the restricted flow on `twoCopyPhaseMeasure.restrict (twoCopyRecurrentSet b α)` is
  neither pre-ergodic nor ergodic.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section Example23

/-- Six-square connected region of Example 4.3 (`paper-ids-bcy.tex:1550–1579`, Figure 16): two
copies `{(0, 0), (1, 0), (1, 1)}` and `{(0, 2), (1, 2), (1, 3)}` of the horizontally reversed
L-surface glued vertically along the column `x = 1`. -/
def twoCopyRevLRegion : Dynamics.PolysquareRegion where
  squares := {(0, 0), (1, 0), (1, 1), (0, 2), (1, 2), (1, 3)}
  horizWalls := ∅
  vertWalls := ∅

theorem isConnected_twoCopyRevLRegion : twoCopyRevLRegion.IsConnected := by
  refine Dynamics.PolysquareRegion.isConnected_of_star (c₀ := (1, 1)) (by decide) fun c hc ↦ ?_
  simp only [twoCopyRevLRegion, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (b := (1, 0)) (by decide)) (by decide)
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (b := (1, 2)) (by decide)) (by decide)
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (b := (1, 2)) (by decide)) (by decide)

/-- Two-barrier horizontal edge target on `twoCopyRevLRegion`: identical barriers `B₁ = B₂ =
Ico (1 - b) 1` on the right edges of `(0, 0)` and `(0, 2)` jumping back to `(0, 0)` and `(0, 2)`
respectively. -/
noncomputable def twoCopyEdgeTarget (b : ℝ) (c : twoCopyRevLRegion.squares) (y : ℝ) :
    twoCopyRevLRegion.squares := by
  classical
  exact if (c.1 = (0, 0) ∨ c.1 = (0, 2)) ∧ y ∈ Ico (1 - b) 1 then c
  else twoCopyRevLRegion.toOrigami.σa c

lemma twoCopyEdgeTarget_def (b : ℝ) (c : twoCopyRevLRegion.squares) (y : ℝ) :
    twoCopyEdgeTarget b c y = by
      classical
      exact if (c.1 = (0, 0) ∨ c.1 = (0, 2)) ∧ y ∈ Ico (1 - b) 1 then c
      else twoCopyRevLRegion.toOrigami.σa c := by rfl

/-- Ambient phase space `twoCopyRevLRegion.squares × ℝ × ℝ` on the `6` squares of
`twoCopyRevLRegion`. -/
abbrev TwoCopyPhaseSpace : Type := twoCopyRevLRegion.squares × ℝ × ℝ

/-- Half-open unit-square domain `univ ×ˢ ([0, 1) ×ˢ [0, 1))` in `TwoCopyPhaseSpace`. -/
@[expose]
def twoCopyDomain : Set TwoCopyPhaseSpace := univ ×ˢ (Ico 0 1 ×ˢ Ico 0 1)

/-- Subtype of points in `TwoCopyPhaseSpace` belonging to `twoCopyDomain`. -/
abbrev TwoCopyDomain : Type := { p : TwoCopyPhaseSpace // p ∈ twoCopyDomain }

lemma mem_twoCopyDomain_iff {p : TwoCopyPhaseSpace} :
    p ∈ twoCopyDomain ↔ 0 ≤ p.2.1 ∧ p.2.1 < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 :=
  ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩,
    fun h ↦ ⟨trivial, ⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩⟩

/-- Product of counting measure and planar Lebesgue measure restricted to `TwoCopyDomain`. -/
noncomputable def twoCopyPhaseMeasure : Measure TwoCopyDomain :=
  (Measure.count.prod volume).comap Subtype.val

lemma twoCopyPhaseMeasure_apply (S : Set TwoCopyDomain) :
    twoCopyPhaseMeasure S = (Measure.count.prod volume) (Subtype.val '' S) := by
  have hm : MeasurableEmbedding (Subtype.val : TwoCopyDomain → TwoCopyPhaseSpace) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  rw [twoCopyPhaseMeasure, hm.comap_apply]

/-- Linear semiflow of slope `α` on `TwoCopyPhaseSpace` with the two Example 4.3 barriers of
length `b`. -/
noncomputable def twoCopyFlow (b α t : ℝ) (p : TwoCopyPhaseSpace) : TwoCopyPhaseSpace :=
  flowWithTime twoCopyRevLRegion.toOrigami (twoCopyEdgeTarget b) α t p

lemma twoCopyFlow_def (b α t : ℝ) (p : TwoCopyPhaseSpace) :
    twoCopyFlow b α t p =
      flowWithTime twoCopyRevLRegion.toOrigami (twoCopyEdgeTarget b) α t p := by rfl

lemma twoCopyFlow_mem_domain (b α : ℝ) {t : ℝ} (ht : 0 ≤ t) {p : TwoCopyPhaseSpace}
    (hp : p ∈ twoCopyDomain) : twoCopyFlow b α t p ∈ twoCopyDomain := by
  have hp' := mem_twoCopyDomain_iff.mp hp
  have hm := flowWithHoriz_mem_Ico twoCopyRevLRegion.toOrigami (twoCopyEdgeTarget b) α
    (div_nonneg ht (Real.sqrt_nonneg (1 + α ^ 2))) ⟨hp'.1, hp'.2.1⟩
  exact mem_twoCopyDomain_iff.mpr ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩

/-- Restriction of `twoCopyFlow b α t` (`t ≥ 0`) to `TwoCopyDomain`. -/
noncomputable def twoCopyFlowDom (b α t : ℝ) (ht : 0 ≤ t) (p : TwoCopyDomain) : TwoCopyDomain :=
  ⟨twoCopyFlow b α t p.1, twoCopyFlow_mem_domain b α ht p.2⟩

@[simp]
lemma coe_twoCopyFlowDom (b α t : ℝ) (ht : 0 ≤ t) (p : TwoCopyDomain) :
    (twoCopyFlowDom b α t ht p).1 = twoCopyFlow b α t p.1 := by rfl

lemma twoCopyFlowDom_add (b : ℝ) {α : ℝ} (hα : 0 ≤ α) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (p : TwoCopyDomain) :
    twoCopyFlowDom b α (t₁ + t₂) (add_nonneg ht₁ ht₂) p =
      twoCopyFlowDom b α t₂ ht₂ (twoCopyFlowDom b α t₁ ht₁ p) := by
  apply Subtype.ext
  have hp := mem_twoCopyDomain_iff.mp p.2
  simp only [coe_twoCopyFlowDom, twoCopyFlow_def, flowWithTime_def, add_div]
  exact (flowWithHoriz_add twoCopyRevLRegion.toOrigami (twoCopyEdgeTarget b) hα
    (div_nonneg ht₁ (Real.sqrt_nonneg (1 + α ^ 2)))
    (div_nonneg ht₂ (Real.sqrt_nonneg (1 + α ^ 2)))
    ⟨hp.1, hp.2.1⟩ ⟨hp.2.2.1, hp.2.2.2⟩).symm

/-- Flat-surface `r`-ball on `TwoCopyDomain` blocked across the two one-sided barriers `B₁, B₂` on
the left edges of `(1, 0)` and `(1, 2)`. -/
def twoCopySurfaceBall (b : ℝ) (p : TwoCopyDomain) (r : ℝ) : Set TwoCopyDomain :=
  { q |
    (q.1.1 = p.1.1 ∧ dist q.1.2 p.1.2 < r) ∨
    (0 < p.1.2.1 ∧ p.1.2.2 = 0 ∧ q.1.1 = twoCopyRevLRegion.toOrigami.σb⁻¹ p.1.1 ∧
      dist q.1.2 (p.1.2.1, 1) < r) ∨
    (p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧
      ¬ ((p.1.1.1 = (1, 0) ∨ p.1.1.1 = (1, 2)) ∧ p.1.2.2 ∈ closure (Ico (1 - b) 1)) ∧
      q.1.1 = twoCopyRevLRegion.toOrigami.σa⁻¹ p.1.1 ∧ dist q.1.2 (1, p.1.2.2) < r) }

/-- Flat-surface topology on `TwoCopyDomain` induced by `twoCopySurfaceBall b`. -/
@[instance_reducible]
def twoCopyTopology (b : ℝ) : TopologicalSpace TwoCopyDomain where
  IsOpen U := ∀ p ∈ U, ∃ r > 0, twoCopySurfaceBall b p r ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ mem_univ _⟩
  isOpen_inter := fun U V hU hV p hp ↦ by
    obtain ⟨r₁, hr₁, hs₁⟩ := hU p hp.1
    obtain ⟨r₂, hr₂, hs₂⟩ := hV p hp.2
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq ↦ ?_⟩
    have hm {r' r'' : ℝ} (hle : r' ≤ r'') :
        twoCopySurfaceBall b p r' ⊆ twoCopySurfaceBall b p r'' := by
      rintro z (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩)
      · exact Or.inl ⟨h1, h2.trans_le hle⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3, h4.trans_le hle⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5.trans_le hle⟩)
    exact ⟨hs₁ (hm (min_le_left _ _) hq), hs₂ (hm (min_le_right _ _) hq)⟩
  isOpen_sUnion := fun S hS p ⟨U, hUS, hpU⟩ ↦ by
    obtain ⟨r, hr, hs⟩ := hS U hUS p hpU
    exact ⟨r, hr, hs.trans (subset_sUnion_of_mem hUS)⟩

/-- Transient set of wandering points on `TwoCopyDomain` for Example 4.3. -/
def twoCopyTransientSet (b α : ℝ) : Set TwoCopyDomain :=
  { p | ∃ D : Set TwoCopyDomain, @IsOpen _ (twoCopyTopology b) D ∧ p ∈ D ∧
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t, t₀ < t →
        Disjoint D ((fun q ↦ twoCopyFlowDom b α t ht q) '' D) }

/-- Recurrent set `(twoCopyTransientSet b α)ᶜ` on `TwoCopyDomain` for Example 4.3. -/
def twoCopyRecurrentSet (b α : ℝ) : Set TwoCopyDomain :=
  (twoCopyTransientSet b α)ᶜ

private lemma twoCopyTransientSet_isOpen (b α : ℝ) :
    @IsOpen _ (twoCopyTopology b) (twoCopyTransientSet b α) := by
  intro p ⟨D, hDo, hpD, t₀, ht₀, hdisj⟩
  obtain ⟨r, hr, hsub⟩ := hDo p hpD
  exact ⟨r, hr, fun q hq ↦ ⟨D, hDo, hsub hq, t₀, ht₀, hdisj⟩⟩

private lemma measurableSet_of_isOpen_twoCopyTopology {b : ℝ} {U : Set TwoCopyDomain}
    (hU : @IsOpen _ (twoCopyTopology b) U) : MeasurableSet U := by
  have hm_dom : MeasurableSet twoCopyDomain :=
    MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico)
  have hme : MeasurableEmbedding (Subtype.val : TwoCopyDomain → TwoCopyPhaseSpace) :=
    MeasurableEmbedding.subtype_coe hm_dom
  rw [← hme.measurableSet_image]
  let Box : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ico 0 1
  let S (c : twoCopyRevLRegion.squares) : Set (ℝ × ℝ) :=
    { z : ℝ × ℝ | (c, z) ∈ Subtype.val '' U }
  let O (c : twoCopyRevLRegion.squares) : Set (ℝ × ℝ) :=
    ⋃ (z : ℝ × ℝ) (_ : z ∈ S c)
      (r : ℝ) (_ : 0 < r ∧ Metric.ball z r ∩ Box ⊆ S c), Metric.ball z r
  have hO_open (c : twoCopyRevLRegion.squares) : IsOpen (O c) :=
    isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hS_eq (c : twoCopyRevLRegion.squares) : S c = O c ∩ Box := by
    refine Subset.antisymm (fun z hz ↦ ?_) (fun w ⟨hwO, hwB⟩ ↦ ?_)
    · have ⟨p, hpU, hp_eq⟩ := hz
      have hdom := mem_twoCopyDomain_iff.mp p.2
      have hz_eq : z = p.1.2 := (congrArg Prod.snd hp_eq).symm
      have hzB : z ∈ Box := by
        rw [hz_eq]; exact ⟨⟨hdom.1, hdom.2.1⟩, ⟨hdom.2.2.1, hdom.2.2.2⟩⟩
      obtain ⟨r, hr, hsub⟩ := hU p hpU
      refine ⟨mem_iUnion₂.mpr ⟨z, hz, mem_iUnion₂.mpr ⟨r, ⟨hr, fun w ⟨hw_ball, hw_box⟩ ↦ ?_⟩,
        Metric.mem_ball_self hr⟩⟩, hzB⟩
      let q : TwoCopyDomain := ⟨(c, w), mem_twoCopyDomain_iff.mpr
        ⟨hw_box.1.1, hw_box.1.2, hw_box.2.1, hw_box.2.2⟩⟩
      have hq_ball : q ∈ twoCopySurfaceBall b p r := Or.inl
        ⟨(congrArg Prod.fst hp_eq).symm,
         by simpa [q, ← hz_eq] using Metric.mem_ball.mp hw_ball⟩
      exact ⟨q, hsub hq_ball, rfl⟩
    · simp only [O, mem_iUnion, exists_prop] at hwO
      obtain ⟨z, _, r, ⟨_, hsub⟩, hw_ball⟩ := hwO
      exact hsub ⟨hw_ball, hwB⟩
  have himg : Subtype.val '' U = ⋃ c : twoCopyRevLRegion.squares, {c} ×ˢ S c := by
    ext ⟨c, z⟩
    exact ⟨fun h ↦ mem_iUnion.mpr ⟨c, rfl, h⟩,
      fun h ↦ by obtain ⟨c', rfl, hm⟩ := mem_iUnion.mp h; exact hm⟩
  rw [himg]
  exact MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod
    (hS_eq c ▸ (hO_open c).measurableSet.inter (measurableSet_Ico.prod measurableSet_Ico))

private lemma twoCopy_σa_vals (c : twoCopyRevLRegion.squares) :
    (c.1 = (0, 0) → (twoCopyRevLRegion.toOrigami.σa c).1 = (1, 0)) ∧
    (c.1 = (1, 0) → (twoCopyRevLRegion.toOrigami.σa c).1 = (0, 0)) ∧
    (c.1 = (1, 1) → (twoCopyRevLRegion.toOrigami.σa c).1 = (1, 1)) ∧
    (c.1 = (0, 2) → (twoCopyRevLRegion.toOrigami.σa c).1 = (1, 2)) ∧
    (c.1 = (1, 2) → (twoCopyRevLRegion.toOrigami.σa c).1 = (0, 2)) ∧
    (c.1 = (1, 3) → (twoCopyRevLRegion.toOrigami.σa c).1 = (1, 3)) := by
  revert c; decide

private lemma twoCopy_σb_vals (c : twoCopyRevLRegion.squares) :
    (c.1 = (0, 0) → (twoCopyRevLRegion.toOrigami.σb c).1 = (0, 0)) ∧
    (c.1 = (1, 0) → (twoCopyRevLRegion.toOrigami.σb c).1 = (1, 1)) ∧
    (c.1 = (1, 1) → (twoCopyRevLRegion.toOrigami.σb c).1 = (1, 2)) ∧
    (c.1 = (0, 2) → (twoCopyRevLRegion.toOrigami.σb c).1 = (0, 2)) ∧
    (c.1 = (1, 2) → (twoCopyRevLRegion.toOrigami.σb c).1 = (1, 3)) ∧
    (c.1 = (1, 3) → (twoCopyRevLRegion.toOrigami.σb c).1 = (1, 0)) := by
  revert c; decide

private lemma twoCopy_σa_inv_vals (c : twoCopyRevLRegion.squares) :
    (c.1 = (0, 0) → (twoCopyRevLRegion.toOrigami.σa⁻¹ c).1 = (1, 0)) ∧
    (c.1 = (1, 0) → (twoCopyRevLRegion.toOrigami.σa⁻¹ c).1 = (0, 0)) ∧
    (c.1 = (1, 1) → (twoCopyRevLRegion.toOrigami.σa⁻¹ c).1 = (1, 1)) ∧
    (c.1 = (0, 2) → (twoCopyRevLRegion.toOrigami.σa⁻¹ c).1 = (1, 2)) ∧
    (c.1 = (1, 2) → (twoCopyRevLRegion.toOrigami.σa⁻¹ c).1 = (0, 2)) ∧
    (c.1 = (1, 3) → (twoCopyRevLRegion.toOrigami.σa⁻¹ c).1 = (1, 3)) := by
  revert c; decide

private lemma twoCopy_σb_inv_vals (c : twoCopyRevLRegion.squares) :
    (c.1 = (0, 0) → (twoCopyRevLRegion.toOrigami.σb⁻¹ c).1 = (0, 0)) ∧
    (c.1 = (1, 0) → (twoCopyRevLRegion.toOrigami.σb⁻¹ c).1 = (1, 3)) ∧
    (c.1 = (1, 1) → (twoCopyRevLRegion.toOrigami.σb⁻¹ c).1 = (1, 0)) ∧
    (c.1 = (0, 2) → (twoCopyRevLRegion.toOrigami.σb⁻¹ c).1 = (0, 2)) ∧
    (c.1 = (1, 2) → (twoCopyRevLRegion.toOrigami.σb⁻¹ c).1 = (1, 1)) ∧
    (c.1 = (1, 3) → (twoCopyRevLRegion.toOrigami.σb⁻¹ c).1 = (1, 2)) := by
  revert c; decide

/-- Vertical deck involution `(x_sq, y_sq) ↦ (x_sq, (y_sq + 2) % 4)` swapping the bottom and top
copies of the reversed L-surface. -/
private def twoCopySwapSq (c : twoCopyRevLRegion.squares) : twoCopyRevLRegion.squares :=
  ⟨(c.1.1, (c.1.2 + 2) % 4), by revert c; decide⟩

private lemma twoCopySwapSq_involutive : Function.Involutive twoCopySwapSq := by
  intro c; revert c; decide

private lemma twoCopySwapSq_comm_origami :
    (∀ c, twoCopySwapSq (twoCopyRevLRegion.toOrigami.σa c) =
      twoCopyRevLRegion.toOrigami.σa (twoCopySwapSq c)) ∧
    (∀ c, twoCopySwapSq (twoCopyRevLRegion.toOrigami.σb c) =
      twoCopyRevLRegion.toOrigami.σb (twoCopySwapSq c)) ∧
    (∀ c, twoCopySwapSq (twoCopyRevLRegion.toOrigami.σa⁻¹ c) =
      twoCopyRevLRegion.toOrigami.σa⁻¹ (twoCopySwapSq c)) ∧
    (∀ c, twoCopySwapSq (twoCopyRevLRegion.toOrigami.σb⁻¹ c) =
      twoCopyRevLRegion.toOrigami.σb⁻¹ (twoCopySwapSq c)) := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩ <;> (revert c; decide)

private lemma twoCopySwapSq_bar_iff (c : twoCopyRevLRegion.squares) :
    ((twoCopySwapSq c).1 = (0, 0) ∨ (twoCopySwapSq c).1 = (0, 2)) ↔
      (c.1 = (0, 0) ∨ c.1 = (0, 2)) := by
  revert c; decide

private lemma twoCopySwapSq_bar_right_iff (c : twoCopyRevLRegion.squares) :
    ((twoCopySwapSq c).1 = (1, 0) ∨ (twoCopySwapSq c).1 = (1, 2)) ↔
      (c.1 = (1, 0) ∨ c.1 = (1, 2)) := by
  revert c; decide

private lemma twoCopySwapSq_comm_σb_pow (k : ℕ) (c : twoCopyRevLRegion.squares) :
    twoCopySwapSq ((twoCopyRevLRegion.toOrigami.σb ^ k) c) =
      (twoCopyRevLRegion.toOrigami.σb ^ k) (twoCopySwapSq c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, twoCopySwapSq_comm_origami.2.1, ih,
      ← Equiv.Perm.mul_apply, ← pow_succ']

private lemma twoCopySwapSq_comm_edgeTarget (b : ℝ) (c : twoCopyRevLRegion.squares) (y : ℝ) :
    twoCopySwapSq (twoCopyEdgeTarget b c y) = twoCopyEdgeTarget b (twoCopySwapSq c) y := by
  classical
  simp only [twoCopyEdgeTarget_def, twoCopySwapSq_bar_iff]
  split_ifs with h
  · rfl
  · exact twoCopySwapSq_comm_origami.1 c

private lemma twoCopySwapSq_comm_edgeMap_iter (b α : ℝ) (k : ℕ)
    (q : twoCopyRevLRegion.squares × ℝ) :
    let f := edgeMapWith twoCopyRevLRegion.toOrigami (twoCopyEdgeTarget b) α
    (twoCopySwapSq (f^[k] q).1, (f^[k] q).2) = f^[k] (twoCopySwapSq q.1, q.2) := by
  intro f
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    dsimp only [f]
    rw [edgeMapWith_def, edgeMapWith_def]
    dsimp only
    rw [twoCopySwapSq_comm_edgeTarget, twoCopySwapSq_comm_σb_pow]

private def twoCopySwapDom (p : TwoCopyDomain) : TwoCopyDomain :=
  ⟨(twoCopySwapSq p.1.1, p.1.2), mem_twoCopyDomain_iff.mpr (mem_twoCopyDomain_iff.mp p.2)⟩

private lemma twoCopySwapDom_involutive : Function.Involutive twoCopySwapDom := fun p ↦
  Subtype.ext (Prod.ext (twoCopySwapSq_involutive p.1.1) rfl)

private lemma twoCopySwapDom_comm_flow (b α t : ℝ) (ht : 0 ≤ t) (p : TwoCopyDomain) :
    twoCopySwapDom (twoCopyFlowDom b α t ht p) =
      twoCopyFlowDom b α t ht (twoCopySwapDom p) := by
  apply Subtype.ext
  dsimp only [twoCopySwapDom]
  rw [coe_twoCopyFlowDom, coe_twoCopyFlowDom]
  change (twoCopySwapSq (twoCopyFlow b α t p.1).1, (twoCopyFlow b α t p.1).2) =
    twoCopyFlow b α t (twoCopySwapSq p.1.1, p.1.2)
  rw [twoCopyFlow_def, twoCopyFlow_def, flowWithTime_def, flowWithTime_def,
    flowWithHoriz_def, flowWithHoriz_def]
  dsimp only
  split_ifs with hlt
  · dsimp only
    rw [twoCopySwapSq_comm_σb_pow]
  · dsimp only
    let y₁ := Int.fract (p.1.2.2 + α * (1 - p.1.2.1))
    let s : twoCopyRevLRegion.squares × ℝ :=
      (twoCopyEdgeTarget b
        ((twoCopyRevLRegion.toOrigami.σb ^ ⌊p.1.2.2 + α * (1 - p.1.2.1)⌋.toNat) p.1.1) y₁, y₁)
    have hs_swap : (twoCopySwapSq s.1, s.2) =
        (twoCopyEdgeTarget b
          ((twoCopyRevLRegion.toOrigami.σb ^ ⌊p.1.2.2 + α * (1 - p.1.2.1)⌋.toNat)
            (twoCopySwapSq p.1.1)) y₁, y₁) := by
      dsimp only [s]
      rw [twoCopySwapSq_comm_edgeTarget, twoCopySwapSq_comm_σb_pow]
    have hit := twoCopySwapSq_comm_edgeMap_iter b α (⌊p.1.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1) s
    dsimp only at hit
    rw [hs_swap] at hit
    have hit1 := congrArg Prod.fst hit
    have hit2 := congrArg Prod.snd hit
    dsimp only [s, y₁] at hit1 hit2
    rw [twoCopySwapSq_comm_σb_pow, hit1, hit2]

private lemma twoCopySwapDom_mem_ball_iff (b : ℝ) (p q : TwoCopyDomain) (r : ℝ) :
    twoCopySwapDom q ∈ twoCopySurfaceBall b (twoCopySwapDom p) r ↔
      q ∈ twoCopySurfaceBall b p r := by
  have hinj : Function.Injective twoCopySwapSq := twoCopySwapSq_involutive.injective
  simp only [twoCopySurfaceBall, twoCopySwapDom, mem_ofPred_eq, hinj.eq_iff,
    twoCopySwapSq_bar_right_iff, ← twoCopySwapSq_comm_origami.2.2.2,
    ← twoCopySwapSq_comm_origami.2.2.1]

private lemma twoCopySwapDom_measurePreserving :
    MeasurePreserving twoCopySwapDom twoCopyPhaseMeasure twoCopyPhaseMeasure := by
  let σ : Equiv.Perm twoCopyRevLRegion.squares :=
    ⟨twoCopySwapSq, twoCopySwapSq, twoCopySwapSq_involutive, twoCopySwapSq_involutive⟩
  have hm : Measurable twoCopySwapDom :=
    (((measurable_of_countable σ).comp (measurable_fst.comp measurable_subtype_coe)).prodMk
      (measurable_snd.comp measurable_subtype_coe)).subtype_mk
  refine ⟨hm, Measure.ext fun S hSm ↦ ?_⟩
  rw [Measure.map_apply hm hSm, twoCopyPhaseMeasure_apply, twoCopyPhaseMeasure_apply]
  have himg : Subtype.val '' (twoCopySwapDom ⁻¹' S) =
      (fun x : TwoCopyPhaseSpace ↦ (σ x.1, x.2)) ⁻¹' (Subtype.val '' S) := by
    ext ⟨c, x, y⟩; constructor
    · rintro ⟨q, hqS, hqe⟩
      refine ⟨twoCopySwapDom q, hqS, ?_⟩
      change (σ q.1.1, q.1.2) = (σ c, x, y); rw [hqe]
    · rintro ⟨⟨⟨c', x', y'⟩, hdom'⟩, hqS, hpeq⟩
      have hxy : (x', y') = (x, y) := congrArg Prod.snd hpeq
      have hdom : (c, x, y) ∈ twoCopyDomain := by
        rw [mem_twoCopyDomain_iff, ← hxy]; exact mem_twoCopyDomain_iff.mp hdom'
      refine ⟨⟨(c, x, y), hdom⟩, ?_, rfl⟩
      have heq : twoCopySwapDom ⟨(c, x, y), hdom⟩ = ⟨(c', x', y'), hdom'⟩ :=
        Subtype.ext hpeq.symm
      rwa [mem_preimage, heq]
  have hme : MeasurableEmbedding (Subtype.val : TwoCopyDomain → TwoCopyPhaseSpace) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  have hSm_img : MeasurableSet (Subtype.val '' S) := hme.measurableSet_image.mpr hSm
  have hm_pre : MeasurableSet
      ((fun x : TwoCopyPhaseSpace ↦ (σ x.1, x.2)) ⁻¹' (Subtype.val '' S)) :=
    (((measurable_of_countable σ).comp measurable_fst).prodMk measurable_snd) hSm_img
  rw [himg, Measure.prod_apply hm_pre, Measure.prod_apply hSm_img, lintegral_count, lintegral_count]
  exact σ.tsum_eq fun c ↦ (volume : Measure (ℝ × ℝ)) (Prod.mk c ⁻¹' (Subtype.val '' S))

private lemma twoCopySwapDom_mem_transient_iff {b α : ℝ} {p : TwoCopyDomain} :
    twoCopySwapDom p ∈ twoCopyTransientSet b α ↔ p ∈ twoCopyTransientSet b α := by
  have hdir : ∀ q : TwoCopyDomain,
      q ∈ twoCopyTransientSet b α → twoCopySwapDom q ∈ twoCopyTransientSet b α := by
    rintro q ⟨D, hDo, hqD, t₀, ht₀, hdisj⟩
    refine ⟨twoCopySwapDom ⁻¹' D, fun z hz ↦ ?_, ?_, t₀, ht₀, fun t ht hgt ↦ ?_⟩
    · obtain ⟨r, hr, hsub⟩ := hDo (twoCopySwapDom z) hz
      refine ⟨r, hr, fun w hw ↦ ?_⟩
      rw [mem_preimage]
      exact hsub ((twoCopySwapDom_mem_ball_iff b z w r).mpr hw)
    · rw [mem_preimage, twoCopySwapDom_involutive]; exact hqD
    · refine disjoint_left.mpr fun z hzD ⟨w, hwD, hwz⟩ ↦ ?_
      have h1 : twoCopySwapDom z = twoCopyFlowDom b α t ht (twoCopySwapDom w) := by
        rw [← hwz, twoCopySwapDom_comm_flow]
      exact disjoint_left.mp (hdisj t ht hgt) hzD ⟨twoCopySwapDom w, hwD, h1.symm⟩
  exact ⟨fun h ↦ twoCopySwapDom_involutive p ▸ hdir _ h, hdir p⟩

private lemma measurable_twoCopyFlowDom (b α t : ℝ)
    (ht : 0 ≤ t) : Measurable (twoCopyFlowDom b α t ht) := by
  let O := twoCopyRevLRegion.toOrigami
  let et := twoCopyEdgeTarget b
  have hm_et : ∀ c : twoCopyRevLRegion.squares, Measurable (et c) := fun c ↦ by
    classical
    by_cases hc : c.1 = (0, 0) ∨ c.1 = (0, 2)
    · rw [show et c = fun y ↦ if y ∈ Ico (1 - b) 1 then c else O.σa c from funext fun y ↦ by
        dsimp only [et]; rw [twoCopyEdgeTarget_def]
        by_cases hy : y ∈ Ico (1 - b) 1
        · rw [ite_eq_left ⟨hc, hy⟩, ite_eq_left hy]
        · rw [ite_eq_right fun h ↦ hy h.2, ite_eq_right hy]]
      exact Measurable.ite measurableSet_Ico measurable_const measurable_const
    · rw [show et c = fun _ ↦ O.σa c from funext fun y ↦ by
        dsimp only [et]; rw [twoCopyEdgeTarget_def, ite_eq_right fun h ↦ hc h.1]]
      exact measurable_const
  have hm_edge : Measurable (edgeMapWith O et α) := by
    refine Measurable.prodMk ?_ (measurable_fract.comp (measurable_snd.add_const α))
    refine measurable_to_countable' fun d ↦ ?_
    have hpre : ((fun a : twoCopyRevLRegion.squares × ℝ ↦
        et ((O.σb ^ ⌊a.2 + α⌋.toNat) a.1) (Int.fract (a.2 + α))) ⁻¹' {d}) =
        ⋃ c : twoCopyRevLRegion.squares,
          {c} ×ˢ ((fun y ↦ et ((O.σb ^ ⌊y + α⌋.toNat) c) (Int.fract (y + α))) ⁻¹' {d}) := by
      ext ⟨c, y⟩
      exact ⟨fun h ↦ mem_iUnion.mpr ⟨c, rfl, h⟩,
        fun h ↦ by obtain ⟨c', rfl, hm⟩ := mem_iUnion.mp h; exact hm⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod ?_
    have hm_fn : Measurable (fun y : ℝ ↦ et ((O.σb ^ ⌊y + α⌋.toNat) c) (Int.fract (y + α))) := by
      have hm_pair : Measurable (fun y : ℝ ↦
          (((O.σb ^ ⌊y + α⌋.toNat) c), Int.fract (y + α))) :=
        ((measurable_of_countable (α := ℕ) fun m ↦ (O.σb ^ m) c).comp
          ((measurable_of_countable (α := ℤ) Int.toNat).comp
            (Int.measurable_floor.comp (measurable_id.add_const α)))).prodMk
          (measurable_fract.comp (measurable_id.add_const α))
      have hm_ev : Measurable (fun q : twoCopyRevLRegion.squares × ℝ ↦ et q.1 q.2) := by
        refine measurable_to_countable' fun d' ↦ ?_
        rw [show (fun q : twoCopyRevLRegion.squares × ℝ ↦ et q.1 q.2) ⁻¹' {d'} =
            ⋃ c' : twoCopyRevLRegion.squares, {c'} ×ˢ (et c' ⁻¹' {d'}) from by
          ext ⟨c', y'⟩
          exact ⟨fun h ↦ mem_iUnion.mpr ⟨c', rfl, h⟩,
            fun h ↦ by obtain ⟨c'', rfl, hm⟩ := mem_iUnion.mp h; exact hm⟩]
        exact MeasurableSet.iUnion fun c' ↦
          (measurableSet_singleton c').prod (hm_et c' (measurableSet_singleton d'))
      exact hm_ev.comp hm_pair
    exact hm_fn (measurableSet_singleton d)
  let h := t / √(1 + α ^ 2)
  have hm_amb : Measurable (twoCopyFlow b α t) := by
    rw [show twoCopyFlow b α t = flowWithHoriz O et α h from rfl]
    have hm_cond : MeasurableSet { p : TwoCopyPhaseSpace | p.2.1 + h < 1 } :=
      measurableSet_lt ((measurable_fst.comp measurable_snd).add_const h) measurable_const
    have hm_then : Measurable (fun p : TwoCopyPhaseSpace ↦
        ((O.σb ^ ⌊p.2.2 + α * h⌋.toNat) p.1, p.2.1 + h, Int.fract (p.2.2 + α * h))) :=
      ((measurable_of_countable (α := twoCopyRevLRegion.squares × ℕ)
          fun z ↦ (O.σb ^ z.2) z.1).comp
        (measurable_fst.prodMk ((measurable_of_countable (α := ℤ) Int.toNat).comp
          (Int.measurable_floor.comp ((measurable_snd.comp measurable_snd).add_const _))))).prodMk
        (((measurable_fst.comp measurable_snd).add_const h).prodMk
          (measurable_fract.comp ((measurable_snd.comp measurable_snd).add_const _)))
    have hm_y1tot : Measurable (fun p : TwoCopyPhaseSpace ↦ p.2.2 + α * (1 - p.2.1)) :=
      (measurable_snd.comp measurable_snd).add
        (measurable_const.mul (measurable_const.sub (measurable_fst.comp measurable_snd)))
    have hm_c1 : Measurable (fun p : TwoCopyPhaseSpace ↦
        (O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1) :=
      (measurable_of_countable (α := twoCopyRevLRegion.squares × ℕ)
        fun z ↦ (O.σb ^ z.2) z.1).comp
        (measurable_fst.prodMk ((measurable_of_countable (α := ℤ) Int.toNat).comp
          (Int.measurable_floor.comp hm_y1tot)))
    have hm_ev : Measurable (fun q : twoCopyRevLRegion.squares × ℝ ↦ et q.1 q.2) := by
      refine measurable_to_countable' fun d' ↦ ?_
      rw [show (fun q : twoCopyRevLRegion.squares × ℝ ↦ et q.1 q.2) ⁻¹' {d'} =
          ⋃ c' : twoCopyRevLRegion.squares, {c'} ×ˢ (et c' ⁻¹' {d'}) from by
        ext ⟨c', y'⟩
        exact ⟨fun h' ↦ mem_iUnion.mpr ⟨c', rfl, h'⟩,
          fun h' ↦ by obtain ⟨c'', rfl, hm⟩ := mem_iUnion.mp h'; exact hm⟩]
      exact MeasurableSet.iUnion fun c' ↦
        (measurableSet_singleton c').prod (hm_et c' (measurableSet_singleton d'))
    have hm_start : Measurable (fun p : TwoCopyPhaseSpace ↦
        (et ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1)
          (Int.fract (p.2.2 + α * (1 - p.2.1))),
          Int.fract (p.2.2 + α * (1 - p.2.1)))) :=
      (hm_ev.comp (hm_c1.prodMk (measurable_fract.comp hm_y1tot))).prodMk
        (measurable_fract.comp hm_y1tot)
    have hm_k : Measurable (fun p : TwoCopyPhaseSpace ↦ ⌊p.2.1 + h⌋.toNat) :=
      (measurable_of_countable (α := ℤ) Int.toNat).comp
        (Int.measurable_floor.comp ((measurable_fst.comp measurable_snd).add_const h))
    have hm_after : Measurable (fun p : TwoCopyPhaseSpace ↦
        (edgeMapWith O et α)^[⌊p.2.1 + h⌋.toNat - 1]
          (et ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1)
            (Int.fract (p.2.2 + α * (1 - p.2.1))),
            Int.fract (p.2.2 + α * (1 - p.2.1)))) := by
      have hm_it : ∀ m : ℕ, Measurable ((edgeMapWith O et α)^[m - 1]) :=
        fun m ↦ hm_edge.iterate (m - 1)
      exact measurable_from_prod_countable_right (f := fun z :
        ℕ × (twoCopyRevLRegion.squares × ℝ) ↦ (edgeMapWith O et α)^[z.1 - 1] z.2)
        (fun m ↦ hm_it m) |>.comp (hm_k.prodMk hm_start)
    have hm_x' : Measurable (fun p : TwoCopyPhaseSpace ↦ Int.fract (p.2.1 + h)) :=
      measurable_fract.comp ((measurable_fst.comp measurable_snd).add_const h)
    have hm_y' : Measurable (fun p : TwoCopyPhaseSpace ↦
        ((edgeMapWith O et α)^[⌊p.2.1 + h⌋.toNat - 1]
          (et ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1)
            (Int.fract (p.2.2 + α * (1 - p.2.1))),
            Int.fract (p.2.2 + α * (1 - p.2.1)))).2 + α * Int.fract (p.2.1 + h)) :=
      (measurable_snd.comp hm_after).add (measurable_const.mul hm_x')
    have hm_else : Measurable (fun p : TwoCopyPhaseSpace ↦
        ((O.σb ^ ⌊((edgeMapWith O et α)^[⌊p.2.1 + h⌋.toNat - 1]
          (et ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1)
            (Int.fract (p.2.2 + α * (1 - p.2.1))),
            Int.fract (p.2.2 + α * (1 - p.2.1)))).2 + α * Int.fract (p.2.1 + h)⌋.toNat)
          ((edgeMapWith O et α)^[⌊p.2.1 + h⌋.toNat - 1]
            (et ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1)
              (Int.fract (p.2.2 + α * (1 - p.2.1))),
              Int.fract (p.2.2 + α * (1 - p.2.1)))).1,
        Int.fract (p.2.1 + h),
        Int.fract (((edgeMapWith O et α)^[⌊p.2.1 + h⌋.toNat - 1]
          (et ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1)
            (Int.fract (p.2.2 + α * (1 - p.2.1))),
            Int.fract (p.2.2 + α * (1 - p.2.1)))).2 + α * Int.fract (p.2.1 + h)))) :=
      ((measurable_of_countable (α := twoCopyRevLRegion.squares × ℕ)
          fun z ↦ (O.σb ^ z.2) z.1).comp
        ((measurable_fst.comp hm_after).prodMk
          ((measurable_of_countable (α := ℤ) Int.toNat).comp
            (Int.measurable_floor.comp hm_y')))).prodMk
        (hm_x'.prodMk (measurable_fract.comp hm_y'))
    exact Measurable.ite hm_cond hm_then hm_else
  exact (hm_amb.comp measurable_subtype_coe).subtype_mk

private lemma twoCopy_σb_00_pow :
    ∀ r : ℕ, {c : twoCopyRevLRegion.squares} → c.1 = (0, 0) →
      ((twoCopyRevLRegion.toOrigami.σb ^ r) c).1 = (0, 0) := by
  intro r c hc; induction r with
  | zero => simpa using hc
  | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (twoCopy_σb_vals _).1 ih

private lemma one_le_twoCopyPhaseMeasure_R1 {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) (hα : Irrational α)
    {R₁ : Set TwoCopyDomain}
    (hR₁_def : R₁ = twoCopyRecurrentSet b α ∩
      { p | p.1.1.1 = (0, 0) ∨ (p.1.1.1 = (1, 0) ∧ p.1.2.2 - α * p.1.2.1 ≤ 1 - b) })
    (hR₁_m : MeasurableSet R₁) :
    1 ≤ twoCopyPhaseMeasure R₁ := by
  let O := twoCopyRevLRegion.toOrigami
  let et := twoCopyEdgeTarget b
  let P₀ := revHorizLTowerSystem 0 b hb0 hb1
  have hne₀ := revHorizLTowerSystem_openBarrierSet_nonempty 0 hb0 hb1
  obtain ⟨m₀, hm₀1, _, hm₀_eq⟩ := recurrentSet_phaseMeasure_card_bounds P₀ hα0 hα hne₀
  have hU₀_tr := (ex21_top_squares_subset_transientSet 0 hb0 hb1 hα0 hαb).1
  have hP₀_sq_cases (c : (revHorizLTowerRegion 0).squares) :
      c.1 = (0, 0) ∨ c.1 = (1, 0) ∨ c.1 = (1, 1) := by
    have hc := mem_revHorizLTowerRegion_iff.mp c.2
    rcases hc with h0 | ⟨hx1, hy1, hy2⟩
    · exact Or.inl h0
    · by_cases hy_eq : c.1.2 = 0
      · exact Or.inr (Or.inl (Prod.ext hx1 hy_eq))
      · exact Or.inr (Or.inr (Prod.ext hx1 (by omega)))
  let embSq (c : (revHorizLTowerRegion 0).squares) : twoCopyRevLRegion.squares :=
    ⟨c.1, by
      rcases hP₀_sq_cases c with h | h | h <;>
        simp [twoCopyRevLRegion, h]⟩
  have hembSq_inj : Function.Injective embSq :=
    fun c₁ c₂ h ↦ Subtype.ext (congrArg (Subtype.val : twoCopyRevLRegion.squares → ℤ × ℤ) h)
  have hP₀_bar_val : P₀.barrierSquare.1 = (0, 0) := rfl
  have h10_ne_00 : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0) := by decide
  have h10_ne_02 : ((1 : ℤ), (0 : ℤ)) ≠ (0, 2) := by decide
  let emb₁ (p₀ : P₀.SystemDomain) : TwoCopyDomain :=
    ⟨(embSq p₀.1.1, p₀.1.2), by
      have hd := DissipativeSystem.mem_systemDomain_iff.mp p₀.2
      exact mem_twoCopyDomain_iff.mpr ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩⟩
  have hP₀_vals :
      ∀ c : (revHorizLTowerRegion 0).squares,
        (c.1 = (0, 0) → ((revHorizLTowerRegion 0).toOrigami.σb c).1 = (0, 0)) ∧
        (c.1 = (0, 0) → ((revHorizLTowerRegion 0).toOrigami.σa c).1 = (1, 0)) ∧
        (c.1 = (1, 0) → ((revHorizLTowerRegion 0).toOrigami.σa c).1 = (0, 0)) := by
    intro c; revert c; decide
  have hP₀_σb_00 : ∀ r : ℕ, {c : (revHorizLTowerRegion 0).squares} → c.1 = (0, 0) →
      ((P₀.origami.σb ^ r) c).1 = (0, 0) := by
    intro r c hc; induction r with
    | zero => simpa using hc
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (hP₀_vals ((P₀.origami.σb ^ r) c)).1 ih
  have hP₀_σa_00 : ∀ {c : (revHorizLTowerRegion 0).squares}, c.1 = (0, 0) →
      (P₀.origami.σa c).1 = (1, 0) := fun {c} hc ↦
    (hP₀_vals c).2.1 hc
  have hP₀_σa_10 : ∀ {c : (revHorizLTowerRegion 0).squares}, c.1 = (1, 0) →
      (P₀.origami.σa c).1 = (0, 0) := fun {c} hc ↦
    (hP₀_vals c).2.2 hc
  have hcomm_edge : ∀ k : ℕ, ∀ {q₀ : (revHorizLTowerRegion 0).squares × ℝ},
      q₀.2 ∈ Ico 0 1 → (q₀.1.1 = (0, 0) ∨ (q₀.1.1 = (1, 0) ∧ q₀.2 ≤ 1 - b)) →
      let qk := (P₀.dissipativeEdgeMap α)^[k] q₀
      qk.2 ∈ Ico 0 1 ∧ (qk.1.1 = (0, 0) ∨ (qk.1.1 = (1, 0) ∧ qk.2 ≤ 1 - b)) ∧
        (embSq qk.1, qk.2) = (edgeMapWith O et α)^[k] (embSq q₀.1, q₀.2) := by
    intro k q₀ hqI hqS; induction k with
    | zero => exact ⟨hqI, hqS, rfl⟩
    | succ k ih =>
      obtain ⟨hkI, hkS, hk_eq⟩ := ih
      let qk := (P₀.dissipativeEdgeMap α)^[k] q₀
      have hstep1 : P₀.dissipativeEdgeMap α qk =
          (P₀.edgeTarget ((P₀.origami.σb ^ ⌊qk.2 + α⌋.toNat) qk.1) (Int.fract (qk.2 + α)),
            Int.fract (qk.2 + α)) := by
        rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def]
      have hstep2 : edgeMapWith O et α (embSq qk.1, qk.2) =
          (et ((O.σb ^ ⌊qk.2 + α⌋.toNat) (embSq qk.1)) (Int.fract (qk.2 + α)),
            Int.fract (qk.2 + α)) := by
        rw [edgeMapWith_def]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hk_eq]
      refine ⟨by rw [hstep1]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
      · rw [hstep1]; dsimp only
        rcases hkS with hc00 | ⟨hc10, hyle⟩
        · have hpow := hP₀_σb_00 ⌊qk.2 + α⌋.toNat hc00
          have hbar_eq : (P₀.origami.σb ^ ⌊qk.2 + α⌋.toNat) qk.1 = P₀.barrierSquare :=
            Subtype.ext hpow
          rw [P₀.edgeTarget_def]
          by_cases hyB : Int.fract (qk.2 + α) ∈ Ico (1 - b) 1
          · rw [ite_eq_left ⟨hbar_eq, hyB⟩]; exact Or.inl rfl
          · rw [ite_eq_right fun h ↦ hyB h.2]; refine Or.inr ⟨hP₀_σa_00 hpow, ?_⟩
            by_contra! hgt; exact hyB ⟨hgt.le, Int.fract_lt_one _⟩
        · have hfl0 : ⌊qk.2 + α⌋ = 0 :=
            Int.floor_eq_zero_iff.mpr ⟨by linarith [hkI.1], by linarith⟩
          rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, P₀.edgeTarget_def,
            ite_eq_right fun h ↦
              h10_ne_00 (hc10.symm.trans ((congrArg Subtype.val h.1).trans hP₀_bar_val))]
          exact Or.inl (hP₀_σa_10 hc10)
      · rw [hstep1, hstep2]
        refine Prod.ext (Subtype.ext ?_) rfl
        change (P₀.edgeTarget ((P₀.origami.σb ^ ⌊qk.2 + α⌋.toNat) qk.1)
          (Int.fract (qk.2 + α))).1 =
          (et ((O.σb ^ ⌊qk.2 + α⌋.toNat) (embSq qk.1)) (Int.fract (qk.2 + α))).1
        rcases hkS with hc00 | ⟨hc10, hyle⟩
        · have hpow1 := hP₀_σb_00 ⌊qk.2 + α⌋.toNat hc00
          have hpow2 := twoCopy_σb_00_pow ⌊qk.2 + α⌋.toNat
            (show (embSq qk.1).1 = (0, 0) from hc00)
          have hbar_eq : (P₀.origami.σb ^ ⌊qk.2 + α⌋.toNat) qk.1 = P₀.barrierSquare :=
            Subtype.ext hpow1
          rw [P₀.edgeTarget_def]; dsimp only [et]; rw [twoCopyEdgeTarget_def]
          by_cases hyB : Int.fract (qk.2 + α) ∈ Ico (1 - b) 1
          · rw [ite_eq_left ⟨hbar_eq, hyB⟩, ite_eq_left ⟨Or.inl hpow2, hyB⟩, hpow2]; rfl
          · rw [ite_eq_right fun h ↦ hyB h.2, ite_eq_right fun h ↦ hyB h.2,
              hP₀_σa_00 hpow1, (twoCopy_σa_vals _).1 hpow2]
        · have hfl0 : ⌊qk.2 + α⌋ = 0 :=
            Int.floor_eq_zero_iff.mpr ⟨by linarith [hkI.1], by linarith⟩
          rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, pow_zero,
            Equiv.Perm.one_apply, P₀.edgeTarget_def]
          dsimp only [et]; rw [twoCopyEdgeTarget_def]
          rw [ite_eq_right fun h ↦
              h10_ne_00 (hc10.symm.trans ((congrArg Subtype.val h.1).trans hP₀_bar_val)),
            ite_eq_right fun h ↦ by
              rcases h.1 with h0 | h2
              · exact h10_ne_00 (hc10.symm.trans h0)
              · exact h10_ne_02 (hc10.symm.trans h2),
            hP₀_σa_10 hc10, (twoCopy_σa_vals _).2.1 hc10]
  have hcomm_flow : ∀ (q₀ : P₀.SystemDomain),
      (q₀.1.1.1 = (0, 0) ∨ (q₀.1.1.1 = (1, 0) ∧ q₀.1.2.2 - α * q₀.1.2.1 ≤ 1 - b)) →
      ∀ t : ℝ, ∀ ht : 0 ≤ t,
        emb₁ (P₀.dissipativeFlowDom α t ht q₀) = twoCopyFlowDom b α t ht (emb₁ q₀) := by
    intro q₀ hqS t ht
    have hqd := DissipativeSystem.mem_systemDomain_iff.mp q₀.2
    let h := t / √(1 + α ^ 2)
    have hh0 : 0 ≤ h := div_nonneg ht (Real.sqrt_nonneg _)
    apply Subtype.ext
    dsimp only [emb₁]
    rw [P₀.coe_dissipativeFlowDom, coe_twoCopyFlowDom, P₀.dissipativeFlow_def,
      twoCopyFlow_def, flowWithTime_def, flowWithTime_def]
    change (embSq (flowWithHoriz P₀.origami P₀.edgeTarget α h q₀.1).1,
      (flowWithHoriz P₀.origami P₀.edgeTarget α h q₀.1).2) =
      flowWithHoriz O et α h (embSq q₀.1.1, q₀.1.2)
    rw [flowWithHoriz_def, flowWithHoriz_def]
    dsimp only
    split_ifs with hlt1
    · refine Prod.ext (Subtype.ext ?_) rfl
      change ((P₀.origami.σb ^ ⌊q₀.1.2.2 + α * h⌋.toNat) q₀.1.1).1 =
        ((O.σb ^ ⌊q₀.1.2.2 + α * h⌋.toNat) (embSq q₀.1.1)).1
      rcases hqS with hc00 | ⟨hc10, hyle⟩
      · rw [hP₀_σb_00 _ hc00, twoCopy_σb_00_pow _ hc00]
      · have hfl0 : ⌊q₀.1.2.2 + α * h⌋ = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨by nlinarith [hqd.2.2.1], by nlinarith⟩
        rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, pow_zero,
          Equiv.Perm.one_apply]
    · let y₁_tot := q₀.1.2.2 + α * (1 - q₀.1.2.1)
      let y₁ := Int.fract y₁_tot
      let s₀ : (revHorizLTowerRegion 0).squares × ℝ :=
        (P₀.edgeTarget ((P₀.origami.σb ^ ⌊y₁_tot⌋.toNat) q₀.1.1) y₁, y₁)
      let s₁ : twoCopyRevLRegion.squares × ℝ :=
        (et ((O.σb ^ ⌊y₁_tot⌋.toNat) (embSq q₀.1.1)) y₁, y₁)
      have hs_eq : (embSq s₀.1, s₀.2) = s₁ ∧
          (s₀.1.1 = (0, 0) ∨ (s₀.1.1 = (1, 0) ∧ s₀.2 ≤ 1 - b)) := by
        dsimp only [s₀, s₁, et]
        rw [P₀.edgeTarget_def, twoCopyEdgeTarget_def]
        rcases hqS with hc00 | ⟨hc10, hyle⟩
        · have hp1 := hP₀_σb_00 ⌊y₁_tot⌋.toNat hc00
          have hp2 := twoCopy_σb_00_pow ⌊y₁_tot⌋.toNat
            (show (embSq q₀.1.1).1 = (0, 0) from hc00)
          have hbar : (P₀.origami.σb ^ ⌊y₁_tot⌋.toNat) q₀.1.1 = P₀.barrierSquare :=
            Subtype.ext hp1
          by_cases hyB : y₁ ∈ Ico (1 - b) 1
          · rw [ite_eq_left ⟨hbar, hyB⟩, ite_eq_left ⟨Or.inl hp2, hyB⟩]
            exact ⟨Prod.ext (Subtype.ext hp2.symm) rfl, Or.inl rfl⟩
          · rw [ite_eq_right fun h' ↦ hyB h'.2, ite_eq_right fun h' ↦ hyB h'.2]
            refine ⟨Prod.ext (Subtype.ext ((hP₀_σa_00 hp1).trans
              ((twoCopy_σa_vals _).1 hp2).symm)) rfl, Or.inr ⟨hP₀_σa_00 hp1, ?_⟩⟩
            by_contra! hgt; exact hyB ⟨hgt.le, Int.fract_lt_one _⟩
        · have hfl0 : ⌊y₁_tot⌋ = 0 := Int.floor_eq_zero_iff.mpr
            ⟨by dsimp only [y₁_tot]; nlinarith [hqd.2.1, hqd.2.2.1],
             by dsimp only [y₁_tot]; nlinarith [hqd.1, hqd.2.1]⟩
          rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, pow_zero,
            Equiv.Perm.one_apply]
          rw [ite_eq_right fun h' ↦
              h10_ne_00 (hc10.symm.trans ((congrArg Subtype.val h'.1).trans hP₀_bar_val)),
            ite_eq_right fun h' ↦ by
              rcases h'.1 with h0 | h2
              · exact h10_ne_00 (hc10.symm.trans h0)
              · exact h10_ne_02 (hc10.symm.trans h2)]
          exact ⟨Prod.ext (Subtype.ext ((hP₀_σa_10 hc10).trans
            ((twoCopy_σa_vals _).2.1 hc10).symm)) rfl, Or.inl (hP₀_σa_10 hc10)⟩
      obtain ⟨haI, haS, ha_eq⟩ := hcomm_edge (⌊q₀.1.2.1 + h⌋.toNat - 1)
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hs_eq.2
      rw [hs_eq.1] at ha_eq
      let a₀ := (P₀.dissipativeEdgeMap α)^[⌊q₀.1.2.1 + h⌋.toNat - 1] s₀
      let a₁ := (edgeMapWith O et α)^[⌊q₀.1.2.1 + h⌋.toNat - 1] s₁
      change (embSq a₀.1, a₀.2) = a₁ at ha_eq
      have ha_snd : a₀.2 = a₁.2 := congrArg Prod.snd ha_eq
      have ha_fst : embSq a₀.1 = a₁.1 := congrArg Prod.fst ha_eq
      let x' := Int.fract (q₀.1.2.1 + h)
      have hx' : x' ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      change (embSq ((P₀.origami.σb ^ ⌊a₀.2 + α * x'⌋.toNat) a₀.1),
        x', Int.fract (a₀.2 + α * x')) =
        ((O.σb ^ ⌊a₁.2 + α * x'⌋.toNat) a₁.1, x', Int.fract (a₁.2 + α * x'))
      rw [← ha_snd, ← ha_fst]
      refine Prod.ext (Subtype.ext ?_) rfl
      change ((P₀.origami.σb ^ ⌊a₀.2 + α * x'⌋.toNat) a₀.1).1 =
        ((O.σb ^ ⌊a₀.2 + α * x'⌋.toNat) (embSq a₀.1)).1
      rcases haS with hc00 | ⟨hc10, hyle⟩
      · rw [hP₀_σb_00 _ hc00, twoCopy_σb_00_pow _ hc00]
      · have hfl0 : ⌊a₀.2 + α * x'⌋ = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨by nlinarith [haI.1, hx'.1], by nlinarith [hx'.1, hx'.2]⟩
        rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, pow_zero,
          Equiv.Perm.one_apply]
  let Clean₀ : Set P₀.SystemDomain :=
    { p₀ | p₀ ∈ P₀.recurrentSet α ∧ 0 < p₀.1.2.1 ∧ 0 < p₀.1.2.2 ∧
      (p₀.1.1.1 = (1, 0) → p₀.1.2.2 - α * p₀.1.2.1 < 1 - b) }
  have hClean_maps : ∀ p₀ ∈ Clean₀, emb₁ p₀ ∈ R₁ := by
    rintro p₀ ⟨hp₀_rec, hpx_pos, hpy_pos, hlt_line⟩
    have hp₀_S : p₀.1.1.1 = (0, 0) ∨ (p₀.1.1.1 = (1, 0) ∧ p₀.1.2.2 - α * p₀.1.2.1 ≤ 1 - b) := by
      rcases hP₀_sq_cases p₀.1.1 with h00 | h10 | h11
      · exact Or.inl h00
      · exact Or.inr ⟨h10, (hlt_line h10).le⟩
      · exfalso; exact hp₀_rec (hU₀_tr (Or.inl (by rw [h11])))
    rw [hR₁_def]
    refine ⟨fun htr ↦ hp₀_rec ?_, ?_⟩
    · obtain ⟨D, hDo, hpD, t₀, ht₀, hdisj⟩ := htr
      obtain ⟨r, hr, hball_D⟩ := hDo (emb₁ p₀) hpD
      let r_base := min r (min p₀.1.2.1 p₀.1.2.2 / 2)
      have hr_base : 0 < r_base := lt_min hr (half_pos (lt_min hpx_pos hpy_pos))
      let r' : ℝ := if p₀.1.1.1 = (1, 0) then
        min r_base (((1 - b) - (p₀.1.2.2 - α * p₀.1.2.1)) / (2 * (1 + α))) else r_base
      have hr' : 0 < r' := by
        dsimp only [r']
        split_ifs with hc10
        · exact lt_min hr_base (div_pos (sub_pos.mpr (hlt_line hc10)) (by positivity))
        · exact hr_base
      have hr'_le_base : r' ≤ r_base := by
        dsimp only [r']; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      let B₀ : Set P₀.SystemDomain := { q₀ | q₀.1.1 = p₀.1.1 ∧ dist q₀.1.2 p₀.1.2 < r' }
      have hB₀_open : IsOpen B₀ := by
        rw [isOpen_systemDomain_iff]
        intro q₀ ⟨hqc, hqdist⟩
        have hd_le : dist q₀.1.2 p₀.1.2 < min p₀.1.2.1 p₀.1.2.2 / 2 :=
          hqdist.trans_le (hr'_le_base.trans (min_le_right _ _))
        have hqx_pos : 0 < q₀.1.2.1 := by
          have := (le_max_left _ _).trans_lt hd_le
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).1, min_le_left p₀.1.2.1 p₀.1.2.2]
        have hqy_pos : 0 < q₀.1.2.2 := by
          have := (le_max_right _ _).trans_lt hd_le
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).1, min_le_right p₀.1.2.1 p₀.1.2.2]
        refine ⟨r' - dist q₀.1.2 p₀.1.2, sub_pos.mpr hqdist, fun z₀ hz₀ ↦ ?_⟩
        rcases hz₀ with ⟨hzc, hzdist⟩ | ⟨_, hy0, _⟩ | ⟨hx0, _⟩
        · exact ⟨hzc.trans hqc,
            (dist_triangle z₀.1.2 q₀.1.2 p₀.1.2).trans_lt (by linarith)⟩
        · linarith
        · linarith
      have hB₀_S : ∀ q₀ ∈ B₀,
          (q₀.1.1.1 = (0, 0) ∨ (q₀.1.1.1 = (1, 0) ∧ q₀.1.2.2 - α * q₀.1.2.1 ≤ 1 - b)) ∧
          emb₁ q₀ ∈ D := by
        intro q₀ ⟨hqc, hqdist⟩
        refine ⟨?_, hball_D (Or.inl ⟨congrArg embSq hqc,
          hqdist.trans_le (hr'_le_base.trans (min_le_left _ _))⟩)⟩
        rcases hp₀_S with h00 | ⟨h10, _⟩
        · exact Or.inl (by rw [hqc]; exact h00)
        · refine Or.inr ⟨by rw [hqc]; exact h10, ?_⟩
          have hr_line : r' ≤ ((1 - b) - (p₀.1.2.2 - α * p₀.1.2.1)) / (2 * (1 + α)) := by
            dsimp only [r']; rw [ite_eq_left h10]; exact min_le_right _ _
          have hdx : |q₀.1.2.1 - p₀.1.2.1| < r' := (le_max_left _ _).trans_lt hqdist
          have hdy : |q₀.1.2.2 - p₀.1.2.2| < r' := (le_max_right _ _).trans_lt hqdist
          have hmul : r' + α * r' ≤ ((1 - b) - (p₀.1.2.2 - α * p₀.1.2.1)) / 2 := by
            have h1 := mul_le_mul_of_nonneg_left hr_line (by positivity : (0 : ℝ) ≤ 1 + α)
            rw [show (1 + α) * (((1 - b) - (p₀.1.2.2 - α * p₀.1.2.1)) / (2 * (1 + α))) =
              ((1 - b) - (p₀.1.2.2 - α * p₀.1.2.1)) / 2 by
                field_simp [show (1 + α : ℝ) ≠ 0 by positivity],
              show (1 + α) * r' = r' + α * r' by ring] at h1
            exact h1
          have hdx_lo : p₀.1.2.1 - q₀.1.2.1 < r' := by
            have h := (abs_lt.mp hdx).1; linarith only [h]
          have hax : α * p₀.1.2.1 - α * q₀.1.2.1 < α * r' := by
            have h := mul_lt_mul_of_pos_left hdx_lo hα0
            have hrng : α * (p₀.1.2.1 - q₀.1.2.1) = α * p₀.1.2.1 - α * q₀.1.2.1 := by ring
            linarith only [h, hrng]
          have hdy_hi : q₀.1.2.2 - p₀.1.2.2 < r' := (abs_lt.mp hdy).2
          have hlt0 := hlt_line h10
          linarith only [hdy_hi, hax, hmul, hlt0]
      rw [DissipativeSystem.mem_transientSet_iff, DissipativeSystem.isWanderingPoint_def]
      refine ⟨B₀, hB₀_open, ⟨rfl, by simpa using hr'⟩, t₀, ht₀, fun t ht hgt ↦
        disjoint_left.mpr fun z₀ hz₀ ⟨w₀, hw₀, hwz⟩ ↦ ?_⟩
      have hemb_eq : emb₁ z₀ = twoCopyFlowDom b α t ht (emb₁ w₀) := by
        rw [← hwz, hcomm_flow w₀ (hB₀_S w₀ hw₀).1 t ht]
      exact disjoint_left.mp (hdisj t ht hgt) (hB₀_S z₀ hz₀).2
        ⟨emb₁ w₀, (hB₀_S w₀ hw₀).2, hemb_eq.symm⟩
    · rcases hp₀_S with h00 | ⟨h10, hle⟩
      · exact Or.inl h00
      · exact Or.inr ⟨h10, hle⟩
  have hdiff_null : P₀.phaseMeasure (P₀.recurrentSet α \ Clean₀) = 0 := by
    let Lines₂ : Set (ℝ × ℝ) :=
      ({(0 : ℝ)} ×ˢ univ) ∪ (univ ×ˢ {(0 : ℝ)}) ∪ { z : ℝ × ℝ | z.2 - α * z.1 = 1 - b }
    have hL_null : (volume : Measure (ℝ × ℝ)) Lines₂ = 0 := by
      refine measure_union_null (measure_union_null ?_ ?_) ?_
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      · have hmL : MeasurableSet { z : ℝ × ℝ | z.2 - α * z.1 = 1 - b } :=
          (isClosed_eq (continuous_snd.sub (continuous_const.mul continuous_fst))
            continuous_const).measurableSet
        rw [Measure.volume_eq_prod, Measure.prod_apply hmL]
        have hsl (x : ℝ) :
            (volume : Measure ℝ) (Prod.mk x ⁻¹' { z : ℝ × ℝ | z.2 - α * z.1 = 1 - b }) = 0 := by
          rw [show Prod.mk x ⁻¹' { z : ℝ × ℝ | z.2 - α * z.1 = 1 - b } = {α * x + (1 - b)} from by
            ext y; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
            constructor <;> intro h <;> linarith]
          exact Real.volume_singleton
        simp_rw [hsl, lintegral_zero]
    rw [P₀.phaseMeasure_apply]
    have hsub_null : Subtype.val '' (P₀.recurrentSet α \ Clean₀) ⊆
        (univ : Set (revHorizLTowerRegion 0).squares) ×ˢ Lines₂ := by
      rintro q ⟨p₀, ⟨hp₀_rec, hnot_cl⟩, hp_eq⟩
      refine ⟨trivial, ?_⟩
      have hqd := DissipativeSystem.mem_systemDomain_iff.mp p₀.2
      have hp_S : p₀.1.1.1 = (0, 0) ∨
          (p₀.1.1.1 = (1, 0) ∧ p₀.1.2.2 - α * p₀.1.2.1 ≤ 1 - b) := by
        rcases hP₀_sq_cases p₀.1.1 with h00 | h10 | h11
        · exact Or.inl h00
        · refine Or.inr ⟨h10, ?_⟩
          by_contra! hgt
          exact hp₀_rec (hU₀_tr (Or.inr ⟨h10, hgt⟩))
        · exfalso; exact hp₀_rec (hU₀_tr (Or.inl (by rw [h11])))
      have hxy : q.2 = p₀.1.2 := (congrArg Prod.snd hp_eq).symm
      rw [hxy]
      by_cases hx0 : p₀.1.2.1 = 0
      · exact Or.inl (Or.inl ⟨hx0, trivial⟩)
      · by_cases hy0 : p₀.1.2.2 = 0
        · exact Or.inl (Or.inr ⟨trivial, hy0⟩)
        · refine Or.inr ?_
          have hx_pos : 0 < p₀.1.2.1 := lt_of_le_of_ne hqd.1 (Ne.symm hx0)
          have hy_pos : 0 < p₀.1.2.2 := lt_of_le_of_ne hqd.2.2.1 (Ne.symm hy0)
          by_contra hne_l
          refine hnot_cl ⟨hp₀_rec, hx_pos, hy_pos, fun hc10 ↦ ?_⟩
          rcases hp_S with h00 | ⟨_, hle⟩
          · exact absurd (h00.symm.trans hc10) h10_ne_00.symm
          · exact lt_of_le_of_ne hle hne_l
    refine measure_mono_null hsub_null ?_
    rw [Measure.prod_prod, hL_null, mul_zero]
  have hClean_m : MeasurableSet Clean₀ := by
    have hm_rec₀ : MeasurableSet (P₀.recurrentSet α) := by
      rw [DissipativeSystem.recurrentSet_def]
      exact (measurableSet_of_isOpen_systemDomain (P₀.transientSet_isOpen α)).compl
    have hc : Measurable (fun p₀ : P₀.SystemDomain ↦ p₀.1.1.1) :=
      (measurable_of_countable Subtype.val).comp (measurable_fst.comp measurable_subtype_coe)
    have hx : Measurable (fun p₀ : P₀.SystemDomain ↦ p₀.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
    have hy : Measurable (fun p₀ : P₀.SystemDomain ↦ p₀.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
    have himp : { p₀ : P₀.SystemDomain |
        p₀.1.1.1 = (1, 0) → p₀.1.2.2 - α * p₀.1.2.1 < 1 - b } =
        { p₀ | p₀.1.1.1 = (1, 0) }ᶜ ∪ { p₀ | p₀.1.2.2 - α * p₀.1.2.1 < 1 - b } := by
      ext p₀; simp [imp_iff_not_or]
    have hClean_eq : Clean₀ =
        P₀.recurrentSet α ∩ ({ p₀ | 0 < p₀.1.2.1 } ∩
          ({ p₀ | 0 < p₀.1.2.2 } ∩
            { p₀ | p₀.1.1.1 = (1, 0) → p₀.1.2.2 - α * p₀.1.2.1 < 1 - b })) := by
      ext p₀; rfl
    rw [hClean_eq]
    refine hm_rec₀.inter ((measurableSet_lt measurable_const hx).inter
      ((measurableSet_lt measurable_const hy).inter ?_))
    rw [himp]
    exact (hc (measurableSet_singleton (1, 0))).compl.union
      (measurableSet_lt (hy.sub (measurable_const.mul hx)) measurable_const)
  have hClean_meas : P₀.phaseMeasure Clean₀ = P₀.phaseMeasure (P₀.recurrentSet α) := by
    have hsp := measure_inter_add_sdiff (μ := P₀.phaseMeasure) (P₀.recurrentSet α) hClean_m
    have hsub_rec : Clean₀ ⊆ P₀.recurrentSet α := fun _ h ↦ h.1
    rw [inter_eq_right.mpr hsub_rec, hdiff_null, add_zero] at hsp
    exact hsp
  have hle_R₁ : P₀.phaseMeasure Clean₀ ≤ twoCopyPhaseMeasure R₁ := by
    have hm0 : MeasurableEmbedding (Subtype.val : P₀.SystemDomain → P₀.PhaseSpace) :=
      MeasurableEmbedding.subtype_coe
        (by rw [P₀.systemDomain_def]
            exact MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
    have hm2 : MeasurableEmbedding (Subtype.val : TwoCopyDomain → TwoCopyPhaseSpace) :=
      MeasurableEmbedding.subtype_coe
        (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
    rw [P₀.phaseMeasure_apply, twoCopyPhaseMeasure_apply,
      Measure.prod_apply (hm0.measurableSet_image.mpr hClean_m),
      Measure.prod_apply (hm2.measurableSet_image.mpr hR₁_m),
      lintegral_count, lintegral_count, tsum_fintype, tsum_fintype]
    have hslice_le (c₀ : (revHorizLTowerRegion 0).squares) :
        (volume : Measure (ℝ × ℝ)) (Prod.mk c₀ ⁻¹' (Subtype.val '' Clean₀)) ≤
          (volume : Measure (ℝ × ℝ)) (Prod.mk (embSq c₀) ⁻¹' (Subtype.val '' R₁)) :=
      measure_mono fun z ⟨p₀, hp₀C, hp_eq⟩ ↦
        ⟨emb₁ p₀, hClean_maps p₀ hp₀C, by
          dsimp only [emb₁]
          rw [show p₀.1.1 = c₀ from congrArg Prod.fst hp_eq,
            show p₀.1.2 = z from congrArg Prod.snd hp_eq]⟩
    let f_vol (c : twoCopyRevLRegion.squares) : ℝ≥0∞ :=
      (volume : Measure (ℝ × ℝ)) (Prod.mk c ⁻¹' (Subtype.val '' R₁))
    calc ∑ c₀ : (revHorizLTowerRegion 0).squares,
            (volume : Measure (ℝ × ℝ)) (Prod.mk c₀ ⁻¹' (Subtype.val '' Clean₀))
        ≤ ∑ c₀ : (revHorizLTowerRegion 0).squares, f_vol (embSq c₀) :=
          Finset.sum_le_sum fun c₀ _ ↦ hslice_le c₀
      _ = ∑ c ∈ Finset.univ.image embSq, f_vol c :=
          (Finset.sum_image (f := f_vol) fun _ _ _ _ h ↦ hembSq_inj h).symm
      _ ≤ ∑ c : twoCopyRevLRegion.squares, f_vol c :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
  calc (1 : ℝ≥0∞) ≤ (m₀ : ℝ≥0∞) := by exact_mod_cast hm₀1
    _ = P₀.phaseMeasure Clean₀ := hm₀_eq.symm.trans hClean_meas.symm
    _ ≤ twoCopyPhaseMeasure R₁ := hle_R₁

/-- **Example 4.3 (`\label{ex23}`, `paper-ids-bcy.tex:1550–1579`)**: for `0 < α < b < 1` and
`Irrational α`, `twoCopyRecurrentSet b α` decomposes into two disjoint measurable subsets `R₁` and
`R₂` (`R₁ ∪ R₂ = twoCopyRecurrentSet b α`), each of `twoCopyPhaseMeasure ≥ 1 > 0`, such that the
semiflow `twoCopyFlowDom b α t ht` never maps any point of `R₁` into `R₂` or any point of `R₂` into
`R₁`, and consequently for every `t ≥ 0` the restricted flow on
`twoCopyPhaseMeasure.restrict (twoCopyRecurrentSet b α)` is neither pre-ergodic nor ergodic. -/
theorem ex23_two_invariant_components_and_non_ergodic {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) (hα : Irrational α) :
    ∃ R₁ R₂ : Set TwoCopyDomain,
      MeasurableSet R₁ ∧ MeasurableSet R₂ ∧ Disjoint R₁ R₂ ∧
      R₁ ∪ R₂ = twoCopyRecurrentSet b α ∧
      1 ≤ twoCopyPhaseMeasure R₁ ∧ 1 ≤ twoCopyPhaseMeasure R₂ ∧
      (∀ t : ℝ, ∀ ht : 0 ≤ t,
        Disjoint ((twoCopyFlowDom b α t ht) '' R₁) R₂ ∧
        Disjoint ((twoCopyFlowDom b α t ht) '' R₂) R₁) ∧
      (∀ t : ℝ, ∀ ht : 0 ≤ t,
        ¬ PreErgodic (twoCopyFlowDom b α t ht)
          (twoCopyPhaseMeasure.restrict (twoCopyRecurrentSet b α)) ∧
        ¬ Ergodic (twoCopyFlowDom b α t ht)
          (twoCopyPhaseMeasure.restrict (twoCopyRecurrentSet b α))) := by
  let O := twoCopyRevLRegion.toOrigami
  let et := twoCopyEdgeTarget b
  let S₁ : Set TwoCopyDomain :=
    { p | p.1.1.1 = (0, 0) ∨ (p.1.1.1 = (1, 0) ∧ p.1.2.2 - α * p.1.2.1 ≤ 1 - b) }
  let S₂ : Set TwoCopyDomain :=
    { p | p.1.1.1 = (0, 2) ∨ (p.1.1.1 = (1, 2) ∧ p.1.2.2 - α * p.1.2.1 ≤ 1 - b) }
  have hsq_cases (c : twoCopyRevLRegion.squares) :
      c.1 = (0, 0) ∨ c.1 = (1, 0) ∨ c.1 = (1, 1) ∨
        c.1 = (0, 2) ∨ c.1 = (1, 2) ∨ c.1 = (1, 3) := by
    have hc := c.2
    simp only [twoCopyRevLRegion, Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc
  have hS₁_swap : twoCopySwapDom ⁻¹' S₁ = S₂ := by
    ext p
    simp only [S₁, S₂, mem_preimage, mem_ofPred_eq, twoCopySwapDom]
    rcases hsq_cases p.1.1 with h | h | h | h | h | h
    · have hs : (twoCopySwapSq p.1.1).1 = (0, 2) := by
        change (p.1.1.1.1, (p.1.1.1.2 + 2) % 4) = (0, 2); rw [h]; decide
      rw [hs, h]; simp
    · have hs : (twoCopySwapSq p.1.1).1 = (1, 2) := by
        change (p.1.1.1.1, (p.1.1.1.2 + 2) % 4) = (1, 2); rw [h]; decide
      rw [hs, h]; simp
    · have hs : (twoCopySwapSq p.1.1).1 = (1, 3) := by
        change (p.1.1.1.1, (p.1.1.1.2 + 2) % 4) = (1, 3); rw [h]; decide
      rw [hs, h]; simp
    · have hs : (twoCopySwapSq p.1.1).1 = (0, 0) := by
        change (p.1.1.1.1, (p.1.1.1.2 + 2) % 4) = (0, 0); rw [h]; decide
      rw [hs, h]; simp
    · have hs : (twoCopySwapSq p.1.1).1 = (1, 0) := by
        change (p.1.1.1.1, (p.1.1.1.2 + 2) % 4) = (1, 0); rw [h]; decide
      rw [hs, h]; simp
    · have hs : (twoCopySwapSq p.1.1).1 = (1, 1) := by
        change (p.1.1.1.1, (p.1.1.1.2 + 2) % 4) = (1, 1); rw [h]; decide
      rw [hs, h]; simp
  have hS₁_m : MeasurableSet S₁ := by
    have hc : Measurable (fun p : TwoCopyDomain ↦ p.1.1.1) :=
      (measurable_of_countable Subtype.val).comp (measurable_fst.comp measurable_subtype_coe)
    have hx : Measurable (fun p : TwoCopyDomain ↦ p.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
    have hy : Measurable (fun p : TwoCopyDomain ↦ p.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
    exact (hc (measurableSet_singleton (0, 0))).union
      ((hc (measurableSet_singleton (1, 0))).inter
        (measurableSet_le (hy.sub (measurable_const.mul hx)) measurable_const))
  have hS₂_m : MeasurableSet S₂ :=
    hS₁_swap ▸ hS₁_m.preimage twoCopySwapDom_measurePreserving.measurable
  have hS_disj : Disjoint S₁ S₂ := disjoint_left.mpr fun p hp1 hp2 ↦ by
    rcases hp1 with h1 | ⟨h1, _⟩ <;> rcases hp2 with h2 | ⟨h2, _⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)
  have hσb_00_pow : ∀ r : ℕ, {c : twoCopyRevLRegion.squares} → c.1 = (0, 0) →
      ((O.σb ^ r) c).1 = (0, 0) := by
    intro r c hc; induction r with
    | zero => simpa using hc
    | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (twoCopy_σb_vals _).1 ih
  have hσb_02_pow : ∀ r : ℕ, {c : twoCopyRevLRegion.squares} → c.1 = (0, 2) →
      ((O.σb ^ r) c).1 = (0, 2) := by
    intro r c hc; induction r with
    | zero => simpa using hc
    | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (twoCopy_σb_vals _).2.2.2.1 ih
  let SE₁ : Set (twoCopyRevLRegion.squares × ℝ) :=
    { q | q.1.1 = (0, 0) ∨ (q.1.1 = (1, 0) ∧ q.2 ≤ 1 - b) }
  let SE₂ : Set (twoCopyRevLRegion.squares × ℝ) :=
    { q | q.1.1 = (0, 2) ∨ (q.1.1 = (1, 2) ∧ q.2 ≤ 1 - b) }
  have het_right {d : twoCopyRevLRegion.squares} (hd : d.1.1 = 1) (z : ℝ) :
      et d z = O.σa d := by
    dsimp only [et]
    rw [twoCopyEdgeTarget_def, ite_eq_right fun h ↦ by
      rcases h.1 with h0 | h2
      · have h1 : d.1.1 = 0 := congrArg Prod.fst h0; omega
      · have h1 : d.1.1 = 0 := congrArg Prod.fst h2; omega]
  have hedge_SE₁ : ∀ {q : twoCopyRevLRegion.squares × ℝ}, q.2 ∈ Ico 0 1 → q ∈ SE₁ →
      edgeMapWith O et α q ∈ SE₁ := by
    intro ⟨c, y⟩ hy hq
    dsimp only [et]
    rw [edgeMapWith_def, twoCopyEdgeTarget_def]
    dsimp only at hy hq ⊢
    rcases hq with hc00 | ⟨hc10, hyle⟩
    · have hpow := hσb_00_pow ⌊y + α⌋.toNat hc00
      by_cases hyB : Int.fract (y + α) ∈ Ico (1 - b) 1
      · rw [ite_eq_left ⟨Or.inl hpow, hyB⟩]; exact Or.inl hpow
      · rw [ite_eq_right fun h ↦ hyB h.2]
        have hlt : Int.fract (y + α) < 1 - b := by
          by_contra! hge; exact hyB ⟨hge, Int.fract_lt_one _⟩
        exact Or.inr ⟨(twoCopy_σa_vals _).1 hpow, hlt.le⟩
    · have hfl0 : ⌊y + α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hy.1], by linarith⟩
      rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply]
      rw [ite_eq_right fun h ↦ by
        rcases h.1 with h0 | h2
        · rw [hc10] at h0; exact absurd h0 (by decide)
        · rw [hc10] at h2; exact absurd h2 (by decide)]
      exact Or.inl ((twoCopy_σa_vals _).2.1 hc10)
  have hedge_SE₁_iter : ∀ k : ℕ, {q : twoCopyRevLRegion.squares × ℝ} →
      q.2 ∈ Ico 0 1 → q ∈ SE₁ →
      ((edgeMapWith O et α)^[k] q).2 ∈ Ico 0 1 ∧ (edgeMapWith O et α)^[k] q ∈ SE₁ := by
    intro k q hqI hqS; induction k with
    | zero => exact ⟨hqI, hqS⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨by rw [edgeMapWith_def]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        hedge_SE₁ ih.1 ih.2⟩
  have hMaps_S₁ : ∀ t : ℝ, ∀ ht : 0 ≤ t, MapsTo (twoCopyFlowDom b α t ht) S₁ S₁ := by
    intro t ht p hpS
    have hpd := mem_twoCopyDomain_iff.mp p.2
    let h := t / √(1 + α ^ 2)
    have hh0 : 0 ≤ h := div_nonneg ht (Real.sqrt_nonneg _)
    have hval : (twoCopyFlowDom b α t ht p).1 = flowWithHoriz O et α h p.1 := by
      rw [coe_twoCopyFlowDom, twoCopyFlow_def, flowWithTime_def]
    rw [flowWithHoriz_def] at hval
    by_cases hlt1 : p.1.2.1 + h < 1
    · rw [ite_eq_left hlt1] at hval
      rcases hpS with hc00 | ⟨hc10, hyle⟩
      · exact Or.inl (by rw [hval]; exact hσb_00_pow _ hc00)
      · have hsum_lt1 : p.1.2.2 + α * h < 1 := by nlinarith
        have hfl0 : ⌊p.1.2.2 + α * h⌋ = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨by nlinarith [hpd.2.2.1], hsum_lt1⟩
        have hfr0 : Int.fract (p.1.2.2 + α * h) = p.1.2.2 + α * h :=
          Int.fract_eq_self.mpr ⟨by nlinarith [hpd.2.2.1], hsum_lt1⟩
        rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hfr0] at hval
        exact Or.inr ⟨by rw [hval]; exact hc10, by rw [hval]; dsimp only; linarith⟩
    · rw [ite_eq_right hlt1] at hval
      let y₁_tot := p.1.2.2 + α * (1 - p.1.2.1)
      let c₁_edge := (O.σb ^ ⌊y₁_tot⌋.toNat) p.1.1
      let y₁ := Int.fract y₁_tot
      let startEdge : twoCopyRevLRegion.squares × ℝ := (et c₁_edge y₁, y₁)
      have hstart_SE₁ : startEdge ∈ SE₁ := by
        rcases hpS with hc00 | ⟨hc10, hyle⟩
        · dsimp only [startEdge, et]
          rw [twoCopyEdgeTarget_def]
          have hc1 : c₁_edge.1 = (0, 0) := hσb_00_pow _ hc00
          by_cases hyB : y₁ ∈ Ico (1 - b) 1
          · rw [ite_eq_left ⟨Or.inl hc1, hyB⟩]; exact Or.inl hc1
          · rw [ite_eq_right fun h' ↦ hyB h'.2]
            have hlt : y₁ < 1 - b := by
              by_contra! hge; exact hyB ⟨hge, Int.fract_lt_one _⟩
            exact Or.inr ⟨(twoCopy_σa_vals _).1 hc1, hlt.le⟩
        · have htot_lt1 : y₁_tot < 1 := by dsimp only [y₁_tot]; nlinarith [hpd.1, hpd.2.1]
          have hfl0 : ⌊y₁_tot⌋ = 0 :=
            Int.floor_eq_zero_iff.mpr ⟨by dsimp only [y₁_tot]; nlinarith [hpd.2.1, hpd.2.2.1],
              htot_lt1⟩
          have hc1 : c₁_edge.1 = (1, 0) := by
            dsimp only [c₁_edge]; rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply]
            exact hc10
          dsimp only [startEdge]
          rw [het_right (congrArg Prod.fst hc1)]
          exact Or.inl ((twoCopy_σa_vals _).2.1 hc1)
      obtain ⟨hafter_Ico, hafter_SE₁⟩ :=
        hedge_SE₁_iter (⌊p.1.2.1 + h⌋.toNat - 1) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          hstart_SE₁
      let after := (edgeMapWith O et α)^[⌊p.1.2.1 + h⌋.toNat - 1] startEdge
      let x' := Int.fract (p.1.2.1 + h)
      have hx' : x' ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      change (twoCopyFlowDom b α t ht p).1 =
        ((O.σb ^ ⌊after.2 + α * x'⌋.toNat) after.1, x', Int.fract (after.2 + α * x')) at hval
      rcases hafter_SE₁ with hc00 | ⟨hc10, hyle⟩
      · exact Or.inl (by rw [hval]; exact hσb_00_pow _ hc00)
      · have hsum_lt1 : after.2 + α * x' < 1 := by nlinarith [hx'.1, hx'.2]
        have hfl0 : ⌊after.2 + α * x'⌋ = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨by nlinarith [hafter_Ico.1, hx'.1], hsum_lt1⟩
        have hfr0 : Int.fract (after.2 + α * x') = after.2 + α * x' :=
          Int.fract_eq_self.mpr ⟨by nlinarith [hafter_Ico.1, hx'.1], hsum_lt1⟩
        rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hfr0] at hval
        exact Or.inr ⟨by rw [hval]; exact hc10, by rw [hval]; dsimp only; linarith⟩
  have hMaps_S₂ : ∀ t : ℝ, ∀ ht : 0 ≤ t, MapsTo (twoCopyFlowDom b α t ht) S₂ S₂ := by
    intro t ht p hpS₂
    have hpS₁ : twoCopySwapDom p ∈ S₁ := by rwa [← mem_preimage, hS₁_swap]
    have h1 := hMaps_S₁ t ht hpS₁
    rw [← twoCopySwapDom_comm_flow] at h1
    rwa [← hS₁_swap, mem_preimage]
  have hswap_00 (d : twoCopyRevLRegion.squares) (hd : (twoCopySwapSq d).1 = (0, 0)) :
      d.1 = (0, 2) := by
    revert d hd; decide
  have hswap_10 (d : twoCopyRevLRegion.squares) (hd : (twoCopySwapSq d).1 = (1, 0)) :
      d.1 = (1, 2) := by
    revert d hd; decide
  have hedge_SE₂_iter : ∀ k : ℕ, {q : twoCopyRevLRegion.squares × ℝ} →
      q.2 ∈ Ico 0 1 → q ∈ SE₂ → (edgeMapWith O et α)^[k] q ∈ SE₂ := by
    intro k q hqI hqS₂
    have hswap_S₁ : (twoCopySwapSq q.1, q.2) ∈ SE₁ := by
      rcases hqS₂ with h02 | ⟨h12, hle⟩
      · left; change (q.1.1.1, (q.1.1.2 + 2) % 4) = (0, 0); rw [h02]; decide
      · right; refine ⟨?_, hle⟩; change (q.1.1.1, (q.1.1.2 + 2) % 4) = (1, 0); rw [h12]; decide
    have h1 := (hedge_SE₁_iter k (q := (twoCopySwapSq q.1, q.2)) hqI hswap_S₁).2
    dsimp only [O, et] at h1
    rw [← twoCopySwapSq_comm_edgeMap_iter b α k q] at h1
    rcases h1 with h00 | ⟨h10, hle⟩
    · exact Or.inl (hswap_00 _ h00)
    · exact Or.inr ⟨hswap_10 _ h10, hle⟩
  let modHeight (q : twoCopyRevLRegion.squares × ℝ) : ℝ :=
    ((q.1.1.2 % 2 : ℤ) : ℝ) + q.2
  have hstep_modHeight : ∀ {q : twoCopyRevLRegion.squares × ℝ},
      q.2 ∈ Ico 0 1 → q ∉ SE₁ ∪ SE₂ → edgeMapWith O et α q ∉ SE₁ ∪ SE₂ →
      modHeight (edgeMapWith O et α q) = modHeight q + α := by
    intro ⟨c, y⟩ hy hnot1 hnot2
    have hnext_def : edgeMapWith O et α (c, y) =
        (et ((O.σb ^ ⌊y + α⌋.toNat) c) (Int.fract (y + α)), Int.fract (y + α)) := by
      rw [edgeMapWith_def]
    by_cases hlt1 : y + α < 1
    · have hfl0 : ⌊y + α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hy.1], hlt1⟩
      have hfr0 : Int.fract (y + α) = y + α := Int.fract_eq_self.mpr ⟨by linarith [hy.1], hlt1⟩
      rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hfr0] at hnext_def
      rcases hsq_cases c with hc | hc | hc | hc | hc | hc
      · exact False.elim (hnot1 (Or.inl (Or.inl hc)))
      · exfalso
        have het : (et c (y + α)).1 = (0, 0) := by
          rw [het_right (congrArg Prod.fst hc)]; exact (twoCopy_σa_vals c).2.1 hc
        exact hnot2 (Or.inl (Or.inl (by rw [hnext_def]; exact het)))
      · have het : (et c (y + α)).1 = (1, 1) := by
          rw [het_right (congrArg Prod.fst hc)]; exact (twoCopy_σa_vals c).2.2.1 hc
        dsimp only [modHeight]; rw [hnext_def]; dsimp only; rw [het, hc]; ring
      · exact False.elim (hnot1 (Or.inr (Or.inl hc)))
      · exfalso
        have het : (et c (y + α)).1 = (0, 2) := by
          rw [het_right (congrArg Prod.fst hc)]; exact (twoCopy_σa_vals c).2.2.2.2.1 hc
        exact hnot2 (Or.inr (Or.inl (by rw [hnext_def]; exact het)))
      · have het : (et c (y + α)).1 = (1, 3) := by
          rw [het_right (congrArg Prod.fst hc)]; exact (twoCopy_σa_vals c).2.2.2.2.2 hc
        dsimp only [modHeight]; rw [hnext_def]; dsimp only; rw [het, hc]; ring
    · have hfl1 : ⌊y + α⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hy.2, hb1]⟩
      have hfr1 : Int.fract (y + α) = y + α - 1 := by
        have h := Int.fract_add_floor (y + α)
        rw [hfl1] at h; push_cast at h; linarith
      rw [hfl1, show (1 : ℤ).toNat = 1 from rfl, pow_one, hfr1] at hnext_def
      rcases hsq_cases c with hc | hc | hc | hc | hc | hc
      · exact False.elim (hnot1 (Or.inl (Or.inl hc)))
      · have hsb : (O.σb c).1 = (1, 1) := (twoCopy_σb_vals c).2.1 hc
        have het : (et (O.σb c) (y + α - 1)).1 = (1, 1) := by
          rw [het_right (congrArg Prod.fst hsb)]; exact (twoCopy_σa_vals _).2.2.1 hsb
        dsimp only [modHeight]; rw [hnext_def]; dsimp only; rw [het, hc]
        rw [show ((1 : ℤ) % 2 : ℤ) = 1 by decide, show ((0 : ℤ) % 2 : ℤ) = 0 by decide]
        push_cast; ring
      · exfalso
        have hsb : (O.σb c).1 = (1, 2) := (twoCopy_σb_vals c).2.2.1 hc
        have het : (et (O.σb c) (y + α - 1)).1 = (0, 2) := by
          rw [het_right (congrArg Prod.fst hsb)]; exact (twoCopy_σa_vals _).2.2.2.2.1 hsb
        exact hnot2 (Or.inr (Or.inl (by rw [hnext_def]; exact het)))
      · exact False.elim (hnot1 (Or.inr (Or.inl hc)))
      · have hsb : (O.σb c).1 = (1, 3) := (twoCopy_σb_vals c).2.2.2.2.1 hc
        have het : (et (O.σb c) (y + α - 1)).1 = (1, 3) := by
          rw [het_right (congrArg Prod.fst hsb)]; exact (twoCopy_σa_vals _).2.2.2.2.2 hsb
        dsimp only [modHeight]; rw [hnext_def]; dsimp only; rw [het, hc]
        rw [show ((3 : ℤ) % 2 : ℤ) = 1 by decide, show ((2 : ℤ) % 2 : ℤ) = 0 by decide]
        push_cast; ring
      · exfalso
        have hsb : (O.σb c).1 = (1, 0) := (twoCopy_σb_vals c).2.2.2.2.2 hc
        have het : (et (O.σb c) (y + α - 1)).1 = (0, 0) := by
          rw [het_right (congrArg Prod.fst hsb)]; exact (twoCopy_σa_vals _).2.1 hsb
        exact hnot2 (Or.inl (Or.inl (by rw [hnext_def]; exact het)))
  let N_esc : ℕ := ⌈(2 : ℝ) / α⌉₊ + 1
  have hedge_enter : ∀ (q₀ : twoCopyRevLRegion.squares × ℝ), q₀.2 ∈ Ico 0 1 →
      ∀ k ≥ N_esc, (edgeMapWith O et α)^[k] q₀ ∈ SE₁ ∪ SE₂ := by
    intro q₀ hq₀ k hk
    have hIco_it : ∀ r : ℕ, ((edgeMapWith O et α)^[r] q₀).2 ∈ Ico 0 1 := fun r ↦ by
      cases r with
      | zero => exact hq₀
      | succ s => rw [Function.iterate_succ_apply', edgeMapWith_def]; exact
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hstay_SE : ∀ {r : ℕ}, (edgeMapWith O et α)^[r] q₀ ∈ SE₁ ∪ SE₂ →
        ∀ d : ℕ, (edgeMapWith O et α)^[d + r] q₀ ∈ SE₁ ∪ SE₂ := by
      intro r hmem d
      rw [Function.iterate_add_apply]
      rcases hmem with h1 | h2
      · exact Or.inl (hedge_SE₁_iter d (hIco_it r) h1).2
      · exact Or.inr (hedge_SE₂_iter d (hIco_it r) h2)
    have hat_N : (edgeMapWith O et α)^[N_esc] q₀ ∈ SE₁ ∪ SE₂ := by
      by_contra hnotN
      have hnot_all : ∀ r ≤ N_esc, (edgeMapWith O et α)^[r] q₀ ∉ SE₁ ∪ SE₂ :=
        fun r hr hm ↦ hnotN (Nat.sub_add_cancel hr ▸ hstay_SE hm (N_esc - r))
      have hmh_it : ∀ r ≤ N_esc,
          modHeight ((edgeMapWith O et α)^[r] q₀) = modHeight q₀ + (r : ℝ) * α := by
        intro r hr; induction r with
        | zero => simp
        | succ r ih =>
          have hn1 := hnot_all (r + 1) hr
          rw [Function.iterate_succ_apply'] at hn1 ⊢
          rw [hstep_modHeight (hIco_it r) (hnot_all r (by omega)) hn1,
            ih (by omega), Nat.cast_add, Nat.cast_one]
          ring
      have h0_nn : 0 ≤ modHeight q₀ := by
        have hmod : 0 ≤ q₀.1.1.2 % 2 := Int.emod_nonneg _ (by decide)
        have : (0 : ℝ) ≤ ((q₀.1.1.2 % 2 : ℤ) : ℝ) := by exact_mod_cast hmod
        dsimp only [modHeight]; linarith [hq₀.1]
      have hN_lt2 : modHeight ((edgeMapWith O et α)^[N_esc] q₀) < 2 := by
        have hmod : ((edgeMapWith O et α)^[N_esc] q₀).1.1.2 % 2 ≤ 1 := by
          have := Int.emod_lt_of_pos ((edgeMapWith O et α)^[N_esc] q₀).1.1.2
            (by decide : (0 : ℤ) < 2)
          omega
        have : ((((edgeMapWith O et α)^[N_esc] q₀).1.1.2 % 2 : ℤ) : ℝ) ≤ 1 := by
          exact_mod_cast hmod
        dsimp only [modHeight]; linarith [(hIco_it N_esc).2]
      have hN_gt2 : (2 : ℝ) < (N_esc : ℝ) * α := by
        have hceil := Nat.le_ceil ((2 : ℝ) / α)
        have hlt : (2 : ℝ) / α < (N_esc : ℝ) := by dsimp only [N_esc]; push_cast; linarith
        exact (div_lt_iff₀ hα0).mp hlt
      have heq := hmh_it N_esc le_rfl
      linarith
    exact Nat.sub_add_cancel hk ▸ hstay_SE hat_N (k - N_esc)
  let sq : ℝ := √(1 + α ^ 2)
  have hsq : 0 < sq := Real.sqrt_pos.mpr (by positivity)
  let T_max : ℝ := ((N_esc + 2 : ℕ) : ℝ) * sq
  have hT_max : 0 ≤ T_max := by positivity
  have hflow_enter : ∀ (p : TwoCopyDomain) (t : ℝ) (ht : 0 ≤ t), T_max ≤ t →
      twoCopyFlowDom b α t ht p ∈ S₁ ∪ S₂ := by
    intro p t ht hge
    have hpd := mem_twoCopyDomain_iff.mp p.2
    have hh_ge : ((N_esc + 2 : ℕ) : ℝ) ≤ t / sq := (le_div_iff₀ hsq).mpr hge
    have hnot_lt1 : ¬ (p.1.2.1 + t / sq < 1) := by push_cast at hh_ge; linarith [hpd.1]
    have hfl_ge : N_esc + 1 ≤ ⌊p.1.2.1 + t / sq⌋.toNat := by
      have h1 : ((N_esc + 2 : ℕ) : ℤ) ≤ ⌊p.1.2.1 + t / sq⌋ :=
        Int.le_floor.mpr (by push_cast at hh_ge ⊢; linarith [hpd.1])
      omega
    have hval : (twoCopyFlowDom b α t ht p).1 = flowWithHoriz O et α (t / sq) p.1 := by
      rw [coe_twoCopyFlowDom, twoCopyFlow_def, flowWithTime_def]
    rw [flowWithHoriz_def, ite_eq_right hnot_lt1] at hval
    let y₁_tot := p.1.2.2 + α * (1 - p.1.2.1)
    let startEdge : twoCopyRevLRegion.squares × ℝ :=
      (et ((O.σb ^ ⌊y₁_tot⌋.toNat) p.1.1) (Int.fract y₁_tot), Int.fract y₁_tot)
    let k_it := ⌊p.1.2.1 + t / sq⌋.toNat - 1
    have hk_ge : N_esc ≤ k_it := by dsimp only [k_it]; omega
    let after := (edgeMapWith O et α)^[k_it] startEdge
    have hafter_Ico : after.2 ∈ Ico 0 1 := by
      cases hk0 : k_it with
      | zero =>
        dsimp only [after]; rw [hk0, Function.iterate_zero_apply]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      | succ s =>
        dsimp only [after]; rw [hk0, Function.iterate_succ_apply', edgeMapWith_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    let x' := Int.fract (p.1.2.1 + t / sq)
    have hx' : x' ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    change (twoCopyFlowDom b α t ht p).1 =
      ((O.σb ^ ⌊after.2 + α * x'⌋.toNat) after.1, x', Int.fract (after.2 + α * x')) at hval
    rcases hedge_enter startEdge ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ k_it hk_ge with
      (hc00 | ⟨hc10, hyle⟩) | (hc02 | ⟨hc12, hyle⟩)
    · exact Or.inl (Or.inl (by rw [hval]; exact hσb_00_pow _ hc00))
    · have hsum_lt1 : after.2 + α * x' < 1 := by nlinarith [hx'.1, hx'.2]
      have hfl0 : ⌊after.2 + α * x'⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by nlinarith [hafter_Ico.1, hx'.1], hsum_lt1⟩
      have hfr0 : Int.fract (after.2 + α * x') = after.2 + α * x' :=
        Int.fract_eq_self.mpr ⟨by nlinarith [hafter_Ico.1, hx'.1], hsum_lt1⟩
      rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hfr0] at hval
      exact Or.inl (Or.inr ⟨by rw [hval]; exact hc10, by rw [hval]; dsimp only; linarith⟩)
    · exact Or.inr (Or.inl (by rw [hval]; exact hσb_02_pow _ hc02))
    · have hsum_lt1 : after.2 + α * x' < 1 := by nlinarith [hx'.1, hx'.2]
      have hfl0 : ⌊after.2 + α * x'⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by nlinarith [hafter_Ico.1, hx'.1], hsum_lt1⟩
      have hfr0 : Int.fract (after.2 + α * x') = after.2 + α * x' :=
        Int.fract_eq_self.mpr ⟨by nlinarith [hafter_Ico.1, hx'.1], hsum_lt1⟩
      rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hfr0] at hval
      exact Or.inr (Or.inr ⟨by rw [hval]; exact hc12, by rw [hval]; dsimp only; linarith⟩)
  have hUtr_eq : (S₁ ∪ S₂)ᶜ =
      { p : TwoCopyDomain | p.1.1.1 = (1, 1) ∨ p.1.1.1 = (1, 3) ∨
        ((p.1.1.1 = (1, 0) ∨ p.1.1.1 = (1, 2)) ∧ 1 - b < p.1.2.2 - α * p.1.2.1) } := by
    ext p
    dsimp only [S₁, S₂]
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_and, not_le]
    generalize (1 - b < p.1.2.2 - α * p.1.2.1) = P_lt
    rcases hsq_cases p.1.1 with h | h | h | h | h | h <;> rw [h] <;> simp
  have hUtr_open : @IsOpen _ (twoCopyTopology b) (S₁ ∪ S₂)ᶜ := by
    intro p hp
    rw [hUtr_eq] at hp
    rcases hp with hc11 | hc13 | ⟨hc102, hgt⟩
    · refine ⟨(b - α) / 2, by linarith, fun q hq ↦ ?_⟩
      rw [hUtr_eq]
      rcases hq with ⟨hqc, _⟩ | ⟨_, _, hqc, hdist⟩ | ⟨_, _, _, hqc, _⟩
      · exact Or.inl (by rw [hqc]; exact hc11)
      · have hdy : |q.1.2.2 - 1| < (b - α) / 2 := (le_max_right _ _).trans_lt hdist
        have hqx1 : q.1.2.1 < 1 := (mem_twoCopyDomain_iff.mp q.2).2.1
        exact Or.inr (Or.inr ⟨Or.inl (by rw [hqc]; exact (twoCopy_σb_inv_vals _).2.2.1 hc11),
          by nlinarith [(abs_lt.mp hdy).1]⟩)
      · exact Or.inl (by rw [hqc]; exact (twoCopy_σa_inv_vals _).2.2.1 hc11)
    · refine ⟨(b - α) / 2, by linarith, fun q hq ↦ ?_⟩
      rw [hUtr_eq]
      rcases hq with ⟨hqc, _⟩ | ⟨_, _, hqc, hdist⟩ | ⟨_, _, _, hqc, _⟩
      · exact Or.inr (Or.inl (by rw [hqc]; exact hc13))
      · have hdy : |q.1.2.2 - 1| < (b - α) / 2 := (le_max_right _ _).trans_lt hdist
        have hqx1 : q.1.2.1 < 1 := (mem_twoCopyDomain_iff.mp q.2).2.1
        exact Or.inr (Or.inr ⟨Or.inr (by rw [hqc]; exact (twoCopy_σb_inv_vals _).2.2.2.2.2 hc13),
          by nlinarith [(abs_lt.mp hdy).1]⟩)
      · exact Or.inr (Or.inl (by rw [hqc]; exact (twoCopy_σa_inv_vals _).2.2.2.2.2 hc13))
    · let δ := (p.1.2.2 - α * p.1.2.1) - (1 - b)
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let r := δ / (2 * (1 + α))
      have hr : 0 < r := div_pos hδ (by positivity)
      have hmul : r + α * r = δ / 2 := by
        dsimp only [r]; field_simp [show (1 + α : ℝ) ≠ 0 by positivity]
      refine ⟨r, hr, fun q hq ↦ ?_⟩
      rw [hUtr_eq]
      rcases hq with ⟨hqc, hdist⟩ | ⟨_, hy0, _⟩ | ⟨hx0, _, hnotB, _⟩
      · have hdx_hi : q.1.2.1 - p.1.2.1 < r := (abs_lt.mp ((le_max_left _ _).trans_lt hdist)).2
        have hdy_lo : -r < q.1.2.2 - p.1.2.2 := (abs_lt.mp ((le_max_right _ _).trans_lt hdist)).1
        have hax : α * q.1.2.1 - α * p.1.2.1 < α * r := by
          have h := mul_lt_mul_of_pos_left hdx_hi hα0
          have hrng : α * (q.1.2.1 - p.1.2.1) = α * q.1.2.1 - α * p.1.2.1 := by ring
          linarith only [h, hrng]
        have hδ_def : δ = (p.1.2.2 - α * p.1.2.1) - (1 - b) := rfl
        refine Or.inr (Or.inr ⟨by rwa [hqc], ?_⟩)
        linarith only [hdy_lo, hax, hmul, hδ_def, hδ]
      · exfalso
        have hpx0 : 0 ≤ p.1.2.1 := (mem_twoCopyDomain_iff.mp p.2).1
        rw [hy0] at hgt; nlinarith
      · exfalso
        refine hnotB ⟨hc102, ?_⟩
        rw [closure_Ico (by linarith : (1 - b : ℝ) ≠ 1)]
        rw [hx0, mul_zero, sub_zero] at hgt
        exact ⟨hgt.le, (mem_twoCopyDomain_iff.mp p.2).2.2.2.le⟩
  have hUtr_sub_tr : (S₁ ∪ S₂)ᶜ ⊆ twoCopyTransientSet b α := fun p hp ↦
    ⟨(S₁ ∪ S₂)ᶜ, hUtr_open, hp, T_max, hT_max, fun t ht hgt ↦
      disjoint_left.mpr fun q hq ⟨w, _, hwq⟩ ↦ hq (hwq ▸ hflow_enter w t ht hgt.le)⟩
  have hrec_sub : twoCopyRecurrentSet b α ⊆ S₁ ∪ S₂ :=
    fun p hp ↦ by_contra fun hnot ↦ hp (hUtr_sub_tr hnot)
  let R₁ : Set TwoCopyDomain := twoCopyRecurrentSet b α ∩ S₁
  let R₂ : Set TwoCopyDomain := twoCopyRecurrentSet b α ∩ S₂
  have hrec_m : MeasurableSet (twoCopyRecurrentSet b α) :=
    (measurableSet_of_isOpen_twoCopyTopology (twoCopyTransientSet_isOpen b α)).compl
  have hR₁_m : MeasurableSet R₁ := hrec_m.inter hS₁_m
  have hR₂_m : MeasurableSet R₂ := hrec_m.inter hS₂_m
  have hR_disj : Disjoint R₁ R₂ :=
    hS_disj.mono inter_subset_right inter_subset_right
  have hR_union : R₁ ∪ R₂ = twoCopyRecurrentSet b α := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hrec_sub]
  have hR_swap : twoCopySwapDom ⁻¹' R₁ = R₂ := by
    ext p
    simp only [R₁, R₂, twoCopyRecurrentSet, mem_preimage, mem_inter_iff, mem_compl_iff,
      twoCopySwapDom_mem_transient_iff]
    exact and_congr_right fun _ ↦ by rw [← hS₁_swap, mem_preimage]
  have h1_le_R₁ : 1 ≤ twoCopyPhaseMeasure R₁ :=
    one_le_twoCopyPhaseMeasure_R1 hb0 hb1 hα0 hαb hα rfl hR₁_m
  have h1_le_R₂ : 1 ≤ twoCopyPhaseMeasure R₂ := by
    rw [← hR_swap, twoCopySwapDom_measurePreserving.measure_preimage hR₁_m.nullMeasurableSet]
    exact h1_le_R₁
  refine ⟨R₁, R₂, hR₁_m, hR₂_m, hR_disj, hR_union, h1_le_R₁, h1_le_R₂,
    fun t ht ↦ ⟨disjoint_left.mpr fun _ ⟨p, hpR₁, hpeq⟩ hpR₂ ↦ by
        rw [← hpeq] at hpR₂
        exact disjoint_left.mp hS_disj (hMaps_S₁ t ht hpR₁.2) hpR₂.2,
      disjoint_left.mpr fun _ ⟨p, hpR₂, hpeq⟩ hpR₁ ↦ by
        rw [← hpeq] at hpR₁
        exact disjoint_left.mp hS_disj hpR₁.2 (hMaps_S₂ t ht hpR₂.2)⟩,
    fun t ht ↦ ?_⟩
  let Basin₁ : Set TwoCopyDomain := twoCopyFlowDom b α T_max hT_max ⁻¹' S₁
  have hBasin_m : MeasurableSet Basin₁ :=
    hS₁_m.preimage (measurable_twoCopyFlowDom b α T_max hT_max)
  have hBasin_inv : (twoCopyFlowDom b α t ht) ⁻¹' Basin₁ = Basin₁ := by
    ext p
    simp only [Basin₁, mem_preimage]
    have hcomm : twoCopyFlowDom b α T_max hT_max (twoCopyFlowDom b α t ht p) =
        twoCopyFlowDom b α t ht (twoCopyFlowDom b α T_max hT_max p) := by
      rw [← twoCopyFlowDom_add b hα0.le ht hT_max p]
      have hadd : t + T_max = T_max + t := add_comm t T_max
      have : twoCopyFlowDom b α (t + T_max) (add_nonneg ht hT_max) p =
          twoCopyFlowDom b α (T_max + t) (add_nonneg hT_max ht) p := by
        apply Subtype.ext; simp [hadd]
      rw [this, twoCopyFlowDom_add b hα0.le hT_max ht p]
    rw [hcomm]
    rcases hflow_enter p T_max hT_max le_rfl with h1 | h2
    · exact ⟨fun _ ↦ h1, fun _ ↦ hMaps_S₁ t ht h1⟩
    · exact ⟨fun hm1 ↦ False.elim (disjoint_left.mp hS_disj hm1 (hMaps_S₂ t ht h2)),
        fun hm1 ↦ False.elim (disjoint_left.mp hS_disj hm1 h2)⟩
  have hBasin_inter₁ : Basin₁ ∩ twoCopyRecurrentSet b α = R₁ := by
    ext p; simp only [Basin₁, R₁, mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨hB, hrec⟩ ↦ ⟨hrec, ?_⟩, fun ⟨hrec, hpS₁⟩ ↦ ⟨hMaps_S₁ T_max hT_max hpS₁, hrec⟩⟩
    rcases hrec_sub hrec with h1 | h2
    · exact h1
    · exact False.elim (disjoint_left.mp hS_disj hB (hMaps_S₂ T_max hT_max h2))
  have hBasin_inter₂ : Basin₁ᶜ ∩ twoCopyRecurrentSet b α = R₂ := by
    ext p; simp only [Basin₁, R₂, mem_inter_iff, mem_compl_iff, mem_preimage]
    refine ⟨fun ⟨hnotB, hrec⟩ ↦ ⟨hrec, ?_⟩,
      fun ⟨hrec, hpS₂⟩ ↦ ⟨fun hB ↦ disjoint_left.mp hS_disj hB (hMaps_S₂ T_max hT_max hpS₂), hrec⟩⟩
    rcases hrec_sub hrec with h1 | h2
    · exact False.elim (hnotB (hMaps_S₁ T_max hT_max h1))
    · exact h2
  have hnot_pre : ¬ PreErgodic (twoCopyFlowDom b α t ht)
      (twoCopyPhaseMeasure.restrict (twoCopyRecurrentSet b α)) := fun hpre ↦ by
    rcases hpre.ae_empty_or_univ hBasin_m.nullMeasurableSet (by rw [hBasin_inv]) with h0 | h0
    · rw [ae_eq_empty, Measure.restrict_apply hBasin_m, hBasin_inter₁] at h0
      exact (lt_of_lt_of_le zero_lt_one h1_le_R₁).ne' h0
    · have hc0 : (twoCopyPhaseMeasure.restrict (twoCopyRecurrentSet b α)) Basin₁ᶜ = 0 :=
        mem_ae_iff.mp (ae_eq_univ.mp h0)
      rw [Measure.restrict_apply hBasin_m.compl, hBasin_inter₂] at hc0
      exact (lt_of_lt_of_le zero_lt_one h1_le_R₂).ne' hc0
  exact ⟨hnot_pre, fun herg ↦ hnot_pre herg.toPreErgodic⟩

end Example23

end Papers.arxiv_2404_00078
