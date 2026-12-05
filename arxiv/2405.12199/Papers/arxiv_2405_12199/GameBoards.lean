module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12199.CylinderPCA
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Independence.InfinitePi

/-!
# Percolation Game Boards on $\mathbb{Z}^2$ and Product Measures

Lattice move directions, site/edge label alphabets, and i.i.d. infinite product board measures
`genBoardMeasure` and `bondBoardMeasure` via `MeasureTheory.Measure.infinitePi`
(`arXiv:2405.12199`).
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_12199

/-! ### 1. Square-Lattice Moves, Label Alphabets, and i.i.d. Random Boards -/

/-- Directed step along a lattice edge from $(x, y)$ to $(x+1, y)$ or $(x, y+1)$. -/
inductive MoveDir : Type | right | up deriving DecidableEq, Repr

namespace MoveDir
instance instFintype : Fintype MoveDir := ⟨{.right, .up}, fun d ↦ by cases d <;> simp⟩
instance instInhabited : Inhabited MoveDir := ⟨.right⟩
instance instTopologicalSpace : TopologicalSpace MoveDir := ⊥
instance instDiscreteTopology : DiscreteTopology MoveDir := ⟨rfl⟩
instance instMeasurableSpace : MeasurableSpace MoveDir := ⊤
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace MoveDir := inferInstance
instance instBorelSpace : BorelSpace MoveDir := DiscreteMeasurableSpace.toBorelSpace

/-- Lattice displacement vector corresponding to a move direction. -/
def stepVec : MoveDir → ℤ × ℤ | .right => (1, 0) | .up => (0, 1)

/-- Target vertex reached from `v` by moving one step in direction `d`. -/
def moveFrom (v : ℤ × ℤ) (d : MoveDir) : ℤ × ℤ := (v.1 + (stepVec d).1, v.2 + (stepVec d).2)

@[simp, grind =] lemma moveFrom_right (v : ℤ × ℤ) : moveFrom v .right = (v.1 + 1, v.2) := by
  simp [moveFrom, stepVec]
@[simp, grind =] lemma moveFrom_up (v : ℤ × ℤ) : moveFrom v .up = (v.1, v.2 + 1) := by
  simp [moveFrom, stepVec]
end MoveDir

lemma exists_moveDir_iff (P : MoveDir → Prop) :
    (∃ d : MoveDir, P d) ↔ P .right ∨ P .up :=
  ⟨fun ⟨d, hd⟩ ↦ by cases d <;> simp [hd],
   fun h ↦ h.elim (fun hr ↦ ⟨.right, hr⟩) (fun hu ↦ ⟨.up, hu⟩)⟩

lemma forall_moveDir_iff (P : MoveDir → Prop) :
    (∀ d : MoveDir, P d) ↔ P .right ∧ P .up :=
  ⟨fun h ↦ ⟨h .right, h .up⟩, fun ⟨hr, hu⟩ d ↦ by cases d <;> assumption⟩

/-- Three-way label for generalized vertices and bond edges: trap, target, or open. -/
inductive SiteLabel : Type | trap | target | openSite deriving DecidableEq, Repr

namespace SiteLabel
instance instFintype : Fintype SiteLabel :=
  ⟨{.trap, .target, .openSite}, fun s ↦ by cases s <;> simp⟩
instance instInhabited : Inhabited SiteLabel := ⟨.openSite⟩
instance instTopologicalSpace : TopologicalSpace SiteLabel := ⊥
instance instDiscreteTopology : DiscreteTopology SiteLabel := ⟨rfl⟩
instance instMeasurableSpace : MeasurableSpace SiteLabel := ⊤
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace SiteLabel := inferInstance
instance instBorelSpace : BorelSpace SiteLabel := DiscreteMeasurableSpace.toBorelSpace

lemma sum_univ {M : Type*} [AddCommMonoid M] (f : SiteLabel → M) :
    ∑ s : SiteLabel, f s = f .trap + f .target + f .openSite := by
  change (Finset.univ : Finset SiteLabel).sum f = f .trap + f .target + f .openSite
  rw [show (Finset.univ : Finset SiteLabel) = {.trap, .target, .openSite} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
end SiteLabel

/-- Two-way directed-edge label for generalized percolation games: trap or open. -/
inductive GenEdgeLabel : Type | trap | openEdge deriving DecidableEq, Repr

namespace GenEdgeLabel
instance instFintype : Fintype GenEdgeLabel := ⟨{.trap, .openEdge}, fun e ↦ by cases e <;> simp⟩
instance instInhabited : Inhabited GenEdgeLabel := ⟨.openEdge⟩
instance instTopologicalSpace : TopologicalSpace GenEdgeLabel := ⊥
instance instDiscreteTopology : DiscreteTopology GenEdgeLabel := ⟨rfl⟩
instance instMeasurableSpace : MeasurableSpace GenEdgeLabel := ⊤
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace GenEdgeLabel := inferInstance
instance instBorelSpace : BorelSpace GenEdgeLabel := DiscreteMeasurableSpace.toBorelSpace

lemma sum_univ {M : Type*} [AddCommMonoid M] (f : GenEdgeLabel → M) :
    ∑ e : GenEdgeLabel, f e = f .trap + f .openEdge := by
  change (Finset.univ : Finset GenEdgeLabel).sum f = f .trap + f .openEdge
  rw [show (Finset.univ : Finset GenEdgeLabel) = {.trap, .openEdge} by decide,
    Finset.sum_pair (by decide)]
end GenEdgeLabel

/-- Local label tuple `(vertexLabel, rightEdgeLabel, upEdgeLabel)` at a vertex in $\mathbb{Z}^2$. -/
abbrev GenLocalLabel := SiteLabel × GenEdgeLabel × GenEdgeLabel
/-- Generalized percolation game board on $\mathbb{Z}^2$. -/
abbrev GenBoard := (ℤ × ℤ) → GenLocalLabel
/-- Local label pair `(rightEdgeLabel, upEdgeLabel)` at a vertex in $\mathbb{Z}^2$ for bond games.
-/
abbrev BondLocalLabel := SiteLabel × SiteLabel
/-- Bond percolation game board assigning outgoing edge labels at each $(x, y) \in \mathbb{Z}^2$. -/
abbrev BondBoard := (ℤ × ℤ) → BondLocalLabel

/-- Probability weight on `SiteLabel` with parameters `(p, q, 1 - p - q)`. -/
def siteProb (p q : ℝ) : SiteLabel → ℝ | .trap => p | .target => q | .openSite => 1 - p - q

@[simp, grind =] lemma siteProb_trap (p q : ℝ) : siteProb p q .trap = p := rfl
@[simp, grind =] lemma siteProb_target (p q : ℝ) : siteProb p q .target = q := rfl
@[simp, grind =] lemma siteProb_openSite (p q : ℝ) : siteProb p q .openSite = 1 - p - q := rfl
lemma siteProb_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (s : SiteLabel) :
    0 ≤ siteProb p q s := by cases s <;> simp <;> linarith
lemma siteProb_sum_one (p q : ℝ) : ∑ s : SiteLabel, siteProb p q s = 1 := by
  rw [SiteLabel.sum_univ]; simp

/-- Probability weight on `GenEdgeLabel` with parameters `(r, 1 - r)`. -/
def genEdgeProb (r : ℝ) : GenEdgeLabel → ℝ | .trap => r | .openEdge => 1 - r

@[simp, grind =] lemma genEdgeProb_trap (r : ℝ) : genEdgeProb r .trap = r := rfl
@[simp, grind =] lemma genEdgeProb_openEdge (r : ℝ) : genEdgeProb r .openEdge = 1 - r := rfl
lemma genEdgeProb_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (e : GenEdgeLabel) :
    0 ≤ genEdgeProb r e := by cases e <;> simp <;> linarith
lemma genEdgeProb_sum_one (r : ℝ) : ∑ e : GenEdgeLabel, genEdgeProb r e = 1 := by
  rw [GenEdgeLabel.sum_univ]; simp

/-- Probability mass function on `SiteLabel` with weights `(p, q, 1 - p - q)`. -/
noncomputable def sitePMF (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    PMF SiteLabel :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (siteProb p q s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ siteProb_nonneg hp hq hpq s),
      siteProb_sum_one, ENNReal.ofReal_one])

@[simp, grind =] lemma sitePMF_apply (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (s : SiteLabel) : sitePMF p q hp hq hpq s = ENNReal.ofReal (siteProb p q s) := rfl

/-- Probability mass function on `GenEdgeLabel` with weights `(r, 1 - r)`. -/
noncomputable def genEdgePMF (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : PMF GenEdgeLabel :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (genEdgeProb r e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ genEdgeProb_nonneg hr₀ hr₁ e),
      genEdgeProb_sum_one, ENNReal.ofReal_one])

@[simp, grind =] lemma genEdgePMF_apply (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (e : GenEdgeLabel) :
    genEdgePMF r hr₀ hr₁ e = ENNReal.ofReal (genEdgeProb r e) := rfl

/-- Independent joint PMF at each lattice vertex for the generalized percolation board. -/
noncomputable def genLocalPMF (p q r : ℝ) (hpqr : GenProbBounds p q r) : PMF GenLocalLabel :=
  PMF.ofFintype
    (fun l ↦ ENNReal.ofReal (siteProb p q l.1 * genEdgeProb r l.2.1 * genEdgeProb r l.2.2))
    (by
      have hnn : ∀ l : GenLocalLabel,
          0 ≤ siteProb p q l.1 * genEdgeProb r l.2.1 * genEdgeProb r l.2.2 := fun l ↦
        mul_nonneg (mul_nonneg (siteProb_nonneg hpqr.p_nonneg hpqr.q_nonneg hpqr.add_le_one l.1)
          (genEdgeProb_nonneg hpqr.r_nonneg hpqr.r_le_one l.2.1))
          (genEdgeProb_nonneg hpqr.r_nonneg hpqr.r_le_one l.2.2)
      have hsum : ∑ l : GenLocalLabel,
          siteProb p q l.1 * genEdgeProb r l.2.1 * genEdgeProb r l.2.2 = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, genEdgeProb_sum_one, mul_one]
        simp [genEdgeProb_sum_one, siteProb_sum_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hnn l), hsum, ENNReal.ofReal_one])

@[simp, grind =] lemma genLocalPMF_apply (p q r : ℝ) (hpqr : GenProbBounds p q r)
    (l : GenLocalLabel) :
    genLocalPMF p q r hpqr l =
      ENNReal.ofReal (siteProb p q l.1 * genEdgeProb r l.2.1 * genEdgeProb r l.2.2) := rfl

/-- Independent joint PMF at each lattice vertex for the bond percolation board. -/
noncomputable def bondLocalPMF (r' s' : ℝ) (hrs : BondProbBounds r' s') : PMF BondLocalLabel :=
  PMF.ofFintype (fun l ↦ ENNReal.ofReal (siteProb r' s' l.1 * siteProb r' s' l.2)) (by
    have hnn : ∀ l : BondLocalLabel, 0 ≤ siteProb r' s' l.1 * siteProb r' s' l.2 := fun l ↦
      mul_nonneg (siteProb_nonneg hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one l.1)
        (siteProb_nonneg hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one l.2)
    have hsum : ∑ l : BondLocalLabel, siteProb r' s' l.1 * siteProb r' s' l.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, siteProb_sum_one, mul_one, siteProb_sum_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hnn l), hsum, ENNReal.ofReal_one])

@[simp, grind =] lemma bondLocalPMF_apply (r' s' : ℝ) (hrs : BondProbBounds r' s')
    (l : BondLocalLabel) :
    bondLocalPMF r' s' hrs l = ENNReal.ofReal (siteProb r' s' l.1 * siteProb r' s' l.2) := rfl

lemma measure_eq_of_singleton_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  ext s _
  rw [show s = ⋃ x ∈ s.toFinite.toFinset, ({x} : Set α) by ext x; simp,
    measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun x _ ↦ h x

lemma genLocalPMF_toMeasure_eq_prod (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genLocalPMF p q r hpqr).toMeasure =
      (sitePMF p q hpqr.p_nonneg hpqr.q_nonneg hpqr.add_le_one).toMeasure.prod
        ((genEdgePMF r hpqr.r_nonneg hpqr.r_le_one).toMeasure.prod
          (genEdgePMF r hpqr.r_nonneg hpqr.r_le_one).toMeasure) := by
  refine measure_eq_of_singleton_finite fun ⟨s, e₁, e₂⟩ ↦ ?_
  have hs : {(s, e₁, e₂)} = ({s} : Set SiteLabel) ×ˢ (({e₁} : Set GenEdgeLabel) ×ˢ {e₂}) := by
    ext ⟨a, b, c⟩; simp [Prod.ext_iff]
  rw [(genLocalPMF ..).toMeasure_apply_singleton _ (measurableSet_singleton _), genLocalPMF_apply,
    hs, Measure.prod_prod, Measure.prod_prod,
    (sitePMF ..).toMeasure_apply_singleton _ (measurableSet_singleton _),
    (genEdgePMF ..).toMeasure_apply_singleton _ (measurableSet_singleton _),
    (genEdgePMF ..).toMeasure_apply_singleton _ (measurableSet_singleton _), sitePMF_apply,
    genEdgePMF_apply, genEdgePMF_apply,
    ← ENNReal.ofReal_mul (genEdgeProb_nonneg hpqr.r_nonneg hpqr.r_le_one e₁),
    ← ENNReal.ofReal_mul (siteProb_nonneg hpqr.p_nonneg hpqr.q_nonneg hpqr.add_le_one s), mul_assoc]

lemma genLocalPMF_map_fst (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genLocalPMF p q r hpqr).map Prod.fst =
      sitePMF p q hpqr.p_nonneg hpqr.q_nonneg hpqr.add_le_one := by
  apply PMF.toMeasure_injective
  rw [← (genLocalPMF p q r hpqr).toMeasure_map (f := Prod.fst) measurable_fst,
    genLocalPMF_toMeasure_eq_prod, Measure.map_fst_prod, measure_univ, one_smul]

lemma genLocalPMF_map_right (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genLocalPMF p q r hpqr).map (fun l ↦ l.2.1) = genEdgePMF r hpqr.r_nonneg hpqr.r_le_one := by
  apply PMF.toMeasure_injective
  rw [← (genLocalPMF p q r hpqr).toMeasure_map (f := fun l ↦ l.2.1) measurable_snd.fst,
    genLocalPMF_toMeasure_eq_prod]
  change (((sitePMF _ _ _ _ _).toMeasure.prod _).map (Prod.fst ∘ Prod.snd)) = _
  rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

lemma genLocalPMF_map_up (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genLocalPMF p q r hpqr).map (fun l ↦ l.2.2) = genEdgePMF r hpqr.r_nonneg hpqr.r_le_one := by
  apply PMF.toMeasure_injective
  rw [← (genLocalPMF p q r hpqr).toMeasure_map (f := fun l ↦ l.2.2) measurable_snd.snd,
    genLocalPMF_toMeasure_eq_prod]
  change (((sitePMF _ _ _ _ _).toMeasure.prod _).map (Prod.snd ∘ Prod.snd)) = _
  rw [← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

lemma indepFun_genLocalPMF_site_edges (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    IndepFun (Prod.fst : GenLocalLabel → SiteLabel) Prod.snd
      (genLocalPMF p q r hpqr).toMeasure := by
  rw [genLocalPMF_toMeasure_eq_prod]
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

lemma indepFun_genLocalPMF_right_up (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    IndepFun (fun l : GenLocalLabel ↦ l.2.1) (fun l : GenLocalLabel ↦ l.2.2)
      (genLocalPMF p q r hpqr).toMeasure := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  have h1 : (fun l : GenLocalLabel ↦ l.2.1) ⁻¹' s ∩ (fun l : GenLocalLabel ↦ l.2.2) ⁻¹' t =
      (Set.univ : Set SiteLabel) ×ˢ (s ×ˢ t) := by ext ⟨a, b, c⟩; simp
  have h2 : (fun l : GenLocalLabel ↦ l.2.1) ⁻¹' s =
      (Set.univ : Set SiteLabel) ×ˢ (s ×ˢ Set.univ) := by ext ⟨a, b, c⟩; simp
  have h3 : (fun l : GenLocalLabel ↦ l.2.2) ⁻¹' t =
      (Set.univ : Set SiteLabel) ×ˢ (Set.univ ×ˢ t) := by ext ⟨a, b, c⟩; simp
  rw [h1, h2, h3, genLocalPMF_toMeasure_eq_prod]; simp [Measure.prod_prod]

lemma bondLocalPMF_toMeasure_eq_prod (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    (bondLocalPMF r' s' hrs).toMeasure =
      (sitePMF r' s' hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one).toMeasure.prod
        (sitePMF r' s' hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one).toMeasure := by
  refine measure_eq_of_singleton_finite fun ⟨e₁, e₂⟩ ↦ ?_
  have hs : {(e₁, e₂)} = ({e₁} : Set SiteLabel) ×ˢ {e₂} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
  have hnn := siteProb_nonneg hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one e₁
  rw [(bondLocalPMF ..).toMeasure_apply_singleton _ (measurableSet_singleton _), bondLocalPMF_apply,
    hs, Measure.prod_prod, (sitePMF ..).toMeasure_apply_singleton _ (measurableSet_singleton _),
    (sitePMF ..).toMeasure_apply_singleton _ (measurableSet_singleton _), sitePMF_apply,
    sitePMF_apply, ENNReal.ofReal_mul hnn]

lemma bondLocalPMF_map_fst (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    (bondLocalPMF r' s' hrs).map Prod.fst =
      sitePMF r' s' hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one := by
  apply PMF.toMeasure_injective
  rw [← (bondLocalPMF r' s' hrs).toMeasure_map (f := Prod.fst) measurable_fst,
    bondLocalPMF_toMeasure_eq_prod, Measure.map_fst_prod, measure_univ, one_smul]

lemma bondLocalPMF_map_snd (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    (bondLocalPMF r' s' hrs).map Prod.snd =
      sitePMF r' s' hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one := by
  apply PMF.toMeasure_injective
  rw [← (bondLocalPMF r' s' hrs).toMeasure_map (f := Prod.snd) measurable_snd,
    bondLocalPMF_toMeasure_eq_prod, Measure.map_snd_prod, measure_univ, one_smul]

lemma indepFun_bondLocalPMF (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    IndepFun (Prod.fst : BondLocalLabel → SiteLabel) Prod.snd
      (bondLocalPMF r' s' hrs).toMeasure := by
  rw [bondLocalPMF_toMeasure_eq_prod]
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- i.i.d. probability measure on `GenBoard` for the generalized percolation game. -/
noncomputable def genBoardMeasure (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    ProbabilityMeasure GenBoard :=
  ⟨Measure.infinitePi (fun _ : ℤ × ℤ ↦ (genLocalPMF p q r hpqr).toMeasure), inferInstance⟩

@[simp] lemma coe_genBoardMeasure (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    ((genBoardMeasure p q r hpqr : ProbabilityMeasure GenBoard) : Measure GenBoard) =
      Measure.infinitePi (fun _ : ℤ × ℤ ↦ (genLocalPMF p q r hpqr).toMeasure) := rfl

/-- i.i.d. probability measure on `BondBoard` for the bond percolation game. -/
noncomputable def bondBoardMeasure (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    ProbabilityMeasure BondBoard :=
  ⟨Measure.infinitePi (fun _ : ℤ × ℤ ↦ (bondLocalPMF r' s' hrs).toMeasure), inferInstance⟩

@[simp] lemma coe_bondBoardMeasure (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    ((bondBoardMeasure r' s' hrs : ProbabilityMeasure BondBoard) : Measure BondBoard) =
      Measure.infinitePi (fun _ : ℤ × ℤ ↦ (bondLocalPMF r' s' hrs).toMeasure) := rfl

lemma iIndepFun_genBoardMeasure (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    iIndepFun (fun (v : ℤ × ℤ) (ω : GenBoard) ↦ ω v)
      (genBoardMeasure p q r hpqr : Measure GenBoard) :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)

lemma genBoardMeasure_map_eval (p q r : ℝ) (hpqr : GenProbBounds p q r) (v : ℤ × ℤ) :
    (genBoardMeasure p q r hpqr : Measure GenBoard).map (fun ω ↦ ω v) =
      (genLocalPMF p q r hpqr).toMeasure := Measure.infinitePi_map_eval _ v

lemma iIndepFun_bondBoardMeasure (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    iIndepFun (fun (v : ℤ × ℤ) (ω : BondBoard) ↦ ω v)
      (bondBoardMeasure r' s' hrs : Measure BondBoard) :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)

lemma bondBoardMeasure_map_eval (r' s' : ℝ) (hrs : BondProbBounds r' s') (v : ℤ × ℤ) :
    (bondBoardMeasure r' s' hrs : Measure BondBoard).map (fun ω ↦ ω v) =
      (bondLocalPMF r' s' hrs).toMeasure := Measure.infinitePi_map_eval _ v

/-- Directed edge label at `(v, d)` on a generalized board. -/
def genEdgeAt (ω : GenBoard) (v : ℤ × ℤ) : MoveDir → GenEdgeLabel
  | .right => (ω v).2.1 | .up => (ω v).2.2

@[simp] lemma genEdgeAt_right (ω : GenBoard) (v : ℤ × ℤ) : genEdgeAt ω v .right = (ω v).2.1 := rfl
@[simp] lemma genEdgeAt_up (ω : GenBoard) (v : ℤ × ℤ) : genEdgeAt ω v .up = (ω v).2.2 := rfl

/-- Directed edge label at `(v, d)` on a bond board. -/
def bondEdgeAt (ω : BondBoard) (v : ℤ × ℤ) : MoveDir → SiteLabel
  | .right => (ω v).1 | .up => (ω v).2

@[simp] lemma bondEdgeAt_right (ω : BondBoard) (v : ℤ × ℤ) : bondEdgeAt ω v .right = (ω v).1 := rfl
@[simp] lemma bondEdgeAt_up (ω : BondBoard) (v : ℤ × ℤ) : bondEdgeAt ω v .up = (ω v).2 := rfl

lemma iIndepFun_genBoardMeasure_sites (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    iIndepFun (fun (v : ℤ × ℤ) (ω : GenBoard) ↦ (ω v).1)
      (genBoardMeasure p q r hpqr : Measure GenBoard) :=
  (iIndepFun_genBoardMeasure p q r hpqr).comp (fun _ l ↦ l.1) (fun _ ↦ measurable_fst)

private lemma iIndepFun_board_edges {L E : Type*} [MeasurableSpace L] [MeasurableSpace E]
    (lPMF : PMF L) (ePMF : PMF E) (edgeOf : L → MoveDir → E)
    (hm_edge : ∀ d, Measurable (fun l ↦ edgeOf l d))
    (hprod : ∀ tR tU : Set E, MeasurableSet tR → MeasurableSet tU →
      lPMF.toMeasure {l | edgeOf l .right ∈ tR ∧ edgeOf l .up ∈ tU} =
        ePMF.toMeasure tR * ePMF.toMeasure tU) :
    iIndepFun (fun (e : (ℤ × ℤ) × MoveDir) (ω : (ℤ × ℤ) → L) ↦ edgeOf (ω e.1) e.2)
      (Measure.infinitePi (fun _ : ℤ × ℤ ↦ lPMF.toMeasure)) := by
  classical
  have hm : ∀ e : (ℤ × ℤ) × MoveDir, Measurable (fun ω : (ℤ × ℤ) → L ↦ edgeOf (ω e.1) e.2) :=
    fun ⟨v, d⟩ ↦ (hm_edge d).comp (measurable_pi_apply v)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hmap_eval : ∀ e : (ℤ × ℤ) × MoveDir,
      (Measure.infinitePi (fun _ : ℤ × ℤ ↦ lPMF.toMeasure)).map
        (fun ω ↦ edgeOf (ω e.1) e.2) = ePMF.toMeasure := fun ⟨v, d⟩ ↦ by
    rw [show (fun ω : (ℤ × ℤ) → L ↦ edgeOf (ω v) d) = (fun l ↦ edgeOf l d) ∘ (fun ω ↦ ω v) from rfl,
      ← Measure.map_map (hm_edge d) (measurable_pi_apply v), Measure.infinitePi_map_eval]
    ext s hs; rw [Measure.map_apply (hm_edge d) hs]
    cases d
    · simpa [Set.preimage] using hprod s Set.univ hs MeasurableSet.univ
    · simpa [Set.preimage] using hprod Set.univ s MeasurableSet.univ hs
  simp_rw [hmap_eval]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.2 hm)
    (MeasurableSet.pi s.countable_toSet fun e _ ↦ ht e)]
  let vs : Finset (ℤ × ℤ) := s.image Prod.fst
  let tD (d : MoveDir) (v : ℤ × ℤ) := if (v, d) ∈ s then t (v, d) else Set.univ
  let u (v : ℤ × ℤ) : Set L := {l | edgeOf l .right ∈ tD .right v ∧ edgeOf l .up ∈ tD .up v}
  have hmD : ∀ d v, MeasurableSet (tD d v) := fun d v ↦ by
    by_cases h : (v, d) ∈ s <;> simp [tD, h, ht]
  have hpre : (fun (ω : (ℤ × ℤ) → L) (e : (ℤ × ℤ) × MoveDir) ↦ edgeOf (ω e.1) e.2) ⁻¹'
      ((s : Set ((ℤ × ℤ) × MoveDir)).pi t) = (vs : Set (ℤ × ℤ)).pi u := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, u, vs, Finset.mem_image]
    refine ⟨fun h v _ ↦ ⟨?_, ?_⟩, fun h ⟨v, d⟩ hd ↦ ?_⟩
    · by_cases hr : (v, .right) ∈ s
      · simp only [tD, hr, ↓reduceIte]; exact h _ hr
      · simp only [tD, hr, ↓reduceIte, Set.mem_univ]
    · by_cases hu : (v, .up) ∈ s
      · simp only [tD, hu, ↓reduceIte]; exact h _ hu
      · simp only [tD, hu, ↓reduceIte, Set.mem_univ]
    · have hv : ∃ e ∈ s, e.1 = v := ⟨(v, d), hd, rfl⟩
      cases d <;> [have := (h v hv).1; have := (h v hv).2] <;> simpa [tD, hd] using this
  rw [hpre, Measure.infinitePi_pi (t := u) _
    (fun v _ ↦ ((hm_edge .right) (hmD .right v)).inter ((hm_edge .up) (hmD .up v)))]
  have hloc : ∀ v : ℤ × ℤ, lPMF.toMeasure (u v) =
      (if (v, .right) ∈ s then ePMF.toMeasure (t (v, .right)) else 1) *
      (if (v, .up) ∈ s then ePMF.toMeasure (t (v, .up)) else 1) := fun v ↦ by
    rw [show u v = {l | edgeOf l .right ∈ tD .right v ∧ edgeOf l .up ∈ tD .up v} from rfl,
      hprod _ _ (hmD .right v) (hmD .up v)]
    simp only [tD]; split_ifs <;> simp [measure_univ]
  simp_rw [hloc, Finset.prod_mul_distrib]
  have hsplit : ∀ d : MoveDir,
      (∏ v ∈ vs, if (v, d) ∈ s then ePMF.toMeasure (t (v, d)) else 1) =
      ∏ e ∈ s with e.2 = d, ePMF.toMeasure (t e) := fun d ↦ by
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun v _ ↦ (v, d))
      (fun v hv ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).2, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).1) (fun ⟨v, d'⟩ he ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter] at he; obtain ⟨hes, rfl⟩ := he
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(v, d'), hes, rfl⟩, hes⟩, rfl⟩
  rw [hsplit .right, hsplit .up, ← Finset.prod_union]
  · congr 1; ext ⟨v, d⟩; cases d <;> simp
  · exact Finset.disjoint_left.2 fun ⟨v, d⟩ h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂; exact absurd (h₁.2.symm.trans h₂.2) (by decide)

lemma iIndepFun_genBoardMeasure_edges (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    iIndepFun (fun (e : (ℤ × ℤ) × MoveDir) (ω : GenBoard) ↦ genEdgeAt ω e.1 e.2)
      (genBoardMeasure p q r hpqr : Measure GenBoard) := by
  refine iIndepFun_board_edges (genLocalPMF p q r hpqr) (genEdgePMF r hpqr.r_nonneg hpqr.r_le_one)
    (fun l d ↦ match d with | .right => l.2.1 | .up => l.2.2)
    (fun d ↦ by cases d <;> [exact measurable_snd.fst; exact measurable_snd.snd]) ?_
  intro tR tU _ _
  have hset : {l : GenLocalLabel | l.2.1 ∈ tR ∧ l.2.2 ∈ tU} =
      (Set.univ : Set SiteLabel) ×ˢ (tR ×ˢ tU) := by ext ⟨a, b, c⟩; simp
  simp [hset, genLocalPMF_toMeasure_eq_prod, Measure.prod_prod]

lemma iIndepFun_bondBoardMeasure_edges (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    iIndepFun (fun (e : (ℤ × ℤ) × MoveDir) (ω : BondBoard) ↦ bondEdgeAt ω e.1 e.2)
      (bondBoardMeasure r' s' hrs : Measure BondBoard) := by
  refine iIndepFun_board_edges (bondLocalPMF r' s' hrs)
    (sitePMF r' s' hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one)
    (fun l d ↦ match d with | .right => l.1 | .up => l.2)
    (fun d ↦ by cases d <;> [exact measurable_fst; exact measurable_snd]) ?_
  intro tR tU _ _
  have hset : {l : BondLocalLabel | l.1 ∈ tR ∧ l.2 ∈ tU} = tR ×ˢ tU := by ext ⟨a, b⟩; simp
  rw [hset, bondLocalPMF_toMeasure_eq_prod, Measure.prod_prod]



lemma siteProb_def (p q : ℝ) (s : SiteLabel) :
    siteProb p q s = match s with | .trap => p | .target => q | .openSite => 1 - p - q := rfl
lemma genEdgeProb_def (r : ℝ) (e : GenEdgeLabel) :
    genEdgeProb r e = match e with | .trap => r | .openEdge => 1 - r := rfl
lemma genEdgeAt_def (ω : GenBoard) (v : ℤ × ℤ) (d : MoveDir) :
    genEdgeAt ω v d = match d with | .right => (ω v).2.1 | .up => (ω v).2.2 := rfl
lemma bondEdgeAt_def (ω : BondBoard) (v : ℤ × ℤ) (d : MoveDir) :
    bondEdgeAt ω v d = match d with | .right => (ω v).1 | .up => (ω v).2 := rfl

end Papers.arxiv_2405_12199
