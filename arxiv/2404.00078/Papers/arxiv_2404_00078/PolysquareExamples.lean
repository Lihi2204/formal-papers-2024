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

public import Papers.arxiv_2404_00078.NSquare
public import Papers.arxiv_2404_00078.ExtensionTheorem4
public import Papers.arxiv_2404_00078.TwoSquareTheorem

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cyclic `(n - 1)`-Barrier Torus Synchronization, Area Partition, and Polygonality

This module formalizes the phase-space, synchronization-core, transient-sheet partition,
slope-polygonality, and a.e. forward-invariance foundations for Section 3's cyclic `(n - 1)`-barrier
`n`-square torus from `arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck,
W. W. L. Chen, Y. Yang):

- **Phase space and topology** (`CyclicDomain`, `cyclicPhaseMeasure`, `cyclicTopology`,
  `cyclicRecurrentSet`, `cyclicTransientSet`).
- **Sheet synchronization and area partition** (`cyclicSyncSheet`, `cyclicOpenSyncCore`,
  `cyclicTransientPart`, `cyclicPhaseMeasure_cyclicRecurrentSet`,
  `cyclicPhaseMeasure_cyclicTransientSet`).
- **Polygonal structure and forward invariance** (`cyclicRecurrentSet_isCyclicSlopePolygonUnion`,
  `cyclicRecurrentSet_mapsTo_ae`).

The bundled Section 3 theorem (`cyclicBarrier_thm`, including transient polygonality, eventual
capture, and continuous-time uniform distribution) and Section 4's Examples 4.1–4.3 are formalized
in `Papers.arxiv_2404_00078.CyclicBarrierTheorem` and
`Papers.arxiv_2404_00078.ReversedLExamples`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter PaperLib
open scoped ENNReal Topology

/-! ### Part 1: Section 3 Cyclic `(n - 1)`-Barrier `n`-Square Torus -/

section CyclicBarrierTorus

/-- Phase space `(nSquareTorusRegion n).squares × ℝ × ℝ` of the cyclic `(n - 1)`-barrier torus. -/
abbrev cyclicPhaseSpace (n : ℕ) : Type := (nSquareTorusRegion n).squares × ℝ × ℝ

/-- Ambient domain `Sq × [0, 1) × [0, 1)` for the cyclic `(n - 1)`-barrier torus. -/
@[expose]
def cyclicDomain (n : ℕ) : Set (cyclicPhaseSpace n) := univ ×ˢ (Ico 0 1 ×ˢ Ico 0 1)

/-- Subtype of points in `cyclicDomain n`. -/
abbrev CyclicDomain (n : ℕ) : Type := { p : cyclicPhaseSpace n // p ∈ cyclicDomain n }

@[simp]
lemma mem_cyclicDomain_iff {n : ℕ} {p : cyclicPhaseSpace n} :
    p ∈ cyclicDomain n ↔ 0 ≤ p.2.1 ∧ p.2.1 < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 :=
  ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩,
    fun h ↦ ⟨trivial, ⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩⟩

/-- Canonical normalized Lebesgue phase measure on `CyclicDomain n`. -/
@[expose]
noncomputable def cyclicPhaseMeasure (n : ℕ) : Measure (CyclicDomain n) :=
  (Measure.count.prod volume).comap Subtype.val

lemma cyclicPhaseMeasure_apply (n : ℕ) (S : Set (CyclicDomain n)) :
    cyclicPhaseMeasure n S = (Measure.count.prod volume) (Subtype.val '' S) := by
  have hm : MeasurableEmbedding (Subtype.val : CyclicDomain n → cyclicPhaseSpace n) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  rw [cyclicPhaseMeasure, hm.comap_apply]

lemma cyclicBarrierFlow_mem_cyclicDomain (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {p : cyclicPhaseSpace n} (hp : p ∈ cyclicDomain n) :
    cyclicBarrierFlow n hn B α t p ∈ cyclicDomain n := by
  have hp' := mem_cyclicDomain_iff.mp hp
  have hm := flowWithHoriz_mem_Ico (nSquareTorusRegion n).toOrigami
    (cyclicBarrierEdgeTarget n hn B) α (div_nonneg ht (Real.sqrt_nonneg (1 + α ^ 2)))
    ⟨hp'.1, hp'.2.1⟩
  exact mem_cyclicDomain_iff.mpr ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩

/-- Continuous-time semiflow restricted to `CyclicDomain n`. -/
@[expose]
noncomputable def cyclicBarrierFlowDom (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α t : ℝ)
    (ht : 0 ≤ t) (p : CyclicDomain n) : CyclicDomain n :=
  ⟨cyclicBarrierFlow n hn B α t p.1, cyclicBarrierFlow_mem_cyclicDomain n hn B α ht p.2⟩

@[simp]
lemma coe_cyclicBarrierFlowDom (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α t : ℝ)
    (ht : 0 ≤ t) (p : CyclicDomain n) :
    (cyclicBarrierFlowDom n hn B α t ht p : cyclicPhaseSpace n) =
      cyclicBarrierFlow n hn B α t p.1 := rfl

/-- Flat-surface `r`-neighborhood on `CyclicDomain n`: crosses `y = 0 ↔ y = 1` freely and crosses
`x = 0 ↔ x = 1` away from the one-sided barriers `B` on the left edges of `c ≠ nSquareZero n hn`.
-/
@[expose]
def cyclicSurfaceBall (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (p : CyclicDomain n) (r : ℝ) :
    Set (CyclicDomain n) :=
  { q |
    (q.1.1 = p.1.1 ∧ dist q.1.2 p.1.2 < r) ∨
    (0 < p.1.2.1 ∧ p.1.2.2 = 0 ∧ q.1.1 = (nSquareTorusRegion n).toOrigami.σb⁻¹ p.1.1 ∧
      dist q.1.2 (p.1.2.1, 1) < r) ∨
    (p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ ¬ (p.1.1 ≠ nSquareZero n hn ∧ p.1.2.2 ∈ closure B) ∧
      q.1.1 = (nSquareTorusRegion n).toOrigami.σa⁻¹ p.1.1 ∧ dist q.1.2 (1, p.1.2.2) < r) }

private lemma cyclicSurfaceBall_mono (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (p : CyclicDomain n)
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    cyclicSurfaceBall n hn B p r₁ ⊆ cyclicSurfaceBall n hn B p r₂ := by
  rintro q (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩)
  · exact Or.inl ⟨h1, h2.trans_le h⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4.trans_le h⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5.trans_le h⟩)

/-- Flat-surface topology on `CyclicDomain n` generated by `cyclicSurfaceBall`. -/
@[instance_reducible]
def cyclicTopology (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) : TopologicalSpace (CyclicDomain n) where
  IsOpen U := ∀ p ∈ U, ∃ r > 0, cyclicSurfaceBall n hn B p r ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ mem_univ _⟩
  isOpen_inter := fun _ _ hU hV p hp ↦ by
    obtain ⟨r₁, hr₁, hsub₁⟩ := hU p hp.1; obtain ⟨r₂, hr₂, hsub₂⟩ := hV p hp.2
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun _ hq ↦
      ⟨hsub₁ (cyclicSurfaceBall_mono n hn B p (min_le_left _ _) hq),
       hsub₂ (cyclicSurfaceBall_mono n hn B p (min_le_right _ _) hq)⟩⟩
  isOpen_sUnion := fun _ hS p ⟨U, hUS, hpU⟩ ↦ by
    obtain ⟨r, hr, hsub⟩ := hS U hUS p hpU
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUS)⟩

lemma isOpen_cyclicTopology_iff {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ} {U : Set (CyclicDomain n)} :
    @IsOpen _ (cyclicTopology n hn B) U ↔
      ∀ p ∈ U, ∃ r > 0, cyclicSurfaceBall n hn B p r ⊆ U := Iff.rfl

/-- Birkhoff wandering-point predicate for `cyclicBarrierFlowDom n hn B α`. -/
def CyclicIsWanderingPoint (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) (p : CyclicDomain n) :
    Prop :=
  ∃ D : Set (CyclicDomain n), @IsOpen _ (cyclicTopology n hn B) D ∧ p ∈ D ∧
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t, t₀ < t →
      Disjoint D ((fun q ↦ cyclicBarrierFlowDom n hn B α t ht q) '' D)

/-- Transient set `W(P; α)` of the cyclic `(n - 1)`-barrier `n`-square torus. -/
def cyclicTransientSet (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) : Set (CyclicDomain n) :=
  { p | CyclicIsWanderingPoint n hn B α p }

/-- Recurrent set `R(P; α)` of the cyclic `(n - 1)`-barrier `n`-square torus. -/
def cyclicRecurrentSet (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) : Set (CyclicDomain n) :=
  (cyclicTransientSet n hn B α)ᶜ

@[simp]
lemma mem_cyclicTransientSet_iff {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ} {α : ℝ}
    {p : CyclicDomain n} :
    p ∈ cyclicTransientSet n hn B α ↔ CyclicIsWanderingPoint n hn B α p := Iff.rfl

@[simp]
lemma mem_cyclicRecurrentSet_iff {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ} {α : ℝ}
    {p : CyclicDomain n} :
    p ∈ cyclicRecurrentSet n hn B α ↔ ¬ CyclicIsWanderingPoint n hn B α p := Iff.rfl

lemma cyclicPhaseMeasure_pos_of_isOpen_nonempty {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ}
    {D : Set (CyclicDomain n)} (hD_open : @IsOpen _ (cyclicTopology n hn B) D)
    (hD_ne : D.Nonempty) : 0 < cyclicPhaseMeasure n D := by
  obtain ⟨p, hpD⟩ := hD_ne
  obtain ⟨r, hr, hsub⟩ := isOpen_cyclicTopology_iff.mp hD_open p hpD
  let r₀ := min r (1 / 4)
  have hr₀ : 0 < r₀ := lt_min hr (by norm_num)
  have hr₀_r : r₀ ≤ r := min_le_left _ _
  have hr₀_4 : r₀ ≤ 1 / 4 := min_le_right _ _
  have hp := mem_cyclicDomain_iff.mp p.2
  let x₁ : ℝ := if p.1.2.1 < 1 / 2 then p.1.2.1 else p.1.2.1 - r₀
  let y₁ : ℝ := if p.1.2.2 < 1 / 2 then p.1.2.2 else p.1.2.2 - r₀
  have hsub_dom : ({p.1.1} : Set (nSquareTorusRegion n).squares) ×ˢ
      (Ioo x₁ (x₁ + r₀) ×ˢ Ioo y₁ (y₁ + r₀)) ⊆ cyclicDomain n := by
    rintro ⟨c, u, v⟩ ⟨_, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    have hxI : u ∈ Ico 0 1 := by
      dsimp only [x₁] at hu1 hu2; split_ifs at hu1 hu2 <;> constructor <;> linarith [hp.1, hp.2.1]
    have hyI : v ∈ Ico 0 1 := by
      dsimp only [y₁] at hv1 hv2
      split_ifs at hv1 hv2 <;> constructor <;> linarith [hp.2.2.1, hp.2.2.2]
    exact mem_cyclicDomain_iff.mpr ⟨hxI.1, hxI.2, hyI.1, hyI.2⟩
  have hsub_D : ({p.1.1} : Set (nSquareTorusRegion n).squares) ×ˢ
      (Ioo x₁ (x₁ + r₀) ×ˢ Ioo y₁ (y₁ + r₀)) ⊆ Subtype.val '' D := by
    intro q hq
    refine ⟨⟨q, hsub_dom hq⟩, hsub (Or.inl ⟨hq.1, max_lt ?_ ?_⟩), rfl⟩
    · rcases hq.2.1 with ⟨hu1, hu2⟩; rw [Real.dist_eq, abs_lt]
      dsimp only [x₁] at hu1 hu2; split_ifs at hu1 hu2 <;> constructor <;> linarith
    · rcases hq.2.2 with ⟨hv1, hv2⟩; rw [Real.dist_eq, abs_lt]
      dsimp only [y₁] at hv1 hv2; split_ifs at hv1 hv2 <;> constructor <;> linarith
  rw [cyclicPhaseMeasure_apply]
  refine lt_of_lt_of_le ?_ (measure_mono hsub_D)
  rw [Measure.prod_prod, Measure.count_singleton, one_mul, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'

/-- Synchronization sheet selector on `[0, 1)²` for the cyclic `(n - 1)`-barrier torus. -/
@[expose]
noncomputable def cyclicSyncSheet (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α x y : ℝ) :
    (nSquareTorusRegion n).squares := by
  classical
  exact if h : ∃ k : ℕ, Int.fract (y - α * x - (k : ℝ) * α) ∈ interior B then
    ((nSquareTorusRegion n).toOrigami.σa ^ (Nat.find h)) (nSquareZero n hn)
  else nSquareZero n hn

lemma cyclicSyncSheet_def (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α x y : ℝ) :
    cyclicSyncSheet n hn B α x y = by
      classical
      exact if h : ∃ k : ℕ, Int.fract (y - α * x - (k : ℝ) * α) ∈ interior B then
        ((nSquareTorusRegion n).toOrigami.σa ^ (Nat.find h)) (nSquareZero n hn)
      else nSquareZero n hn := rfl

/-- Sheet-wise backward synchronization fiber: points `(c, x, y)` with `x > 0` whose first
backward hit into `interior B` occurs at square `target` without crossing `y = 0` or `closure B`
strictly earlier. -/
@[expose]
def cyclicSyncFiber (n : ℕ) (B : Set ℝ) (α : ℝ) (target : (nSquareTorusRegion n).squares) :
    Set (CyclicDomain n) :=
  { p | 0 < p.1.2.1 ∧ ∃ k : ℕ,
    (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) p.1.1 = target ∧
    Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ interior B ∧
    ∀ j : ℕ, j < k →
      0 < Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∧
      Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∉ closure B }

/-- Open synchronization core (`target = nSquareZero n hn`) inside `cyclicRecurrentSet`. -/
@[expose]
def cyclicOpenSyncCore (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) : Set (CyclicDomain n) :=
  cyclicSyncFiber n B α (nSquareZero n hn)

/-- Horizontal sheet shift `(c, x, y) ↦ (σ_a^j c, x, y)` on `CyclicDomain n`. -/
@[expose]
def cyclicSheetShift (n j : ℕ) (p : CyclicDomain n) : CyclicDomain n :=
  ⟨(((nSquareTorusRegion n).toOrigami.σa ^ j) p.1.1, p.1.2),
    mem_cyclicDomain_iff.mpr (mem_cyclicDomain_iff.mp p.2)⟩

/-- The `j`-th transient sheet part (`1 ≤ j < n`) obtained by shifting `cyclicOpenSyncCore` by `j`
squares. -/
@[expose]
def cyclicTransientPart (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) (j : ℕ) :
    Set (CyclicDomain n) :=
  cyclicSheetShift n j '' cyclicOpenSyncCore n hn B α

private lemma nSquare_σb_pow (n k : ℕ) (c : (nSquareTorusRegion n).squares) :
    ((nSquareTorusRegion n).toOrigami.σb ^ k) c = c := by
  rw [nSquareTorusRegion_toOrigami_σb_eq_one, one_pow, Equiv.Perm.one_apply]

private lemma nSquare_σb_pow_inv (n k : ℕ) (c : (nSquareTorusRegion n).squares) :
    ((nSquareTorusRegion n).toOrigami.σb ^ k)⁻¹ c = c := by
  rw [nSquareTorusRegion_toOrigami_σb_eq_one, one_pow, inv_one, Equiv.Perm.one_apply]

private lemma nSquare_zpow_comm (n k j : ℕ) (c : (nSquareTorusRegion n).squares) :
    (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k)
        (((nSquareTorusRegion n).toOrigami.σa ^ j) c) =
      ((nSquareTorusRegion n).toOrigami.σa ^ j)
        ((((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) c) := by
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
    (((Commute.refl _).inv_left.pow_left k).pow_right j).eq]

private lemma nSquare_inv_pow_eq_iff (n k : ℕ) (c d : (nSquareTorusRegion n).squares) :
    (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) c = d ↔
      c = ((nSquareTorusRegion n).toOrigami.σa ^ k) d := by
  rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, eq_comm]

private lemma perm_inv_pow_mul_pow {α : Type*} (σ : Equiv.Perm α) (k : ℕ) (x : α) :
    ((σ⁻¹ ^ k) ((σ ^ k) x)) = x := by
  rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

lemma cyclicTransientPart_eq_cyclicSyncFiber (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ)
    (j : ℕ) :
    cyclicTransientPart n hn B α j =
      cyclicSyncFiber n B α (((nSquareTorusRegion n).toOrigami.σa ^ j) (nSquareZero n hn)) := by
  let σ := (nSquareTorusRegion n).toOrigami.σa
  ext p
  simp only [cyclicTransientPart, mem_image, cyclicOpenSyncCore, cyclicSyncFiber, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨p₀, ⟨hx, k, hc, hy, hj⟩, rfl⟩
    refine ⟨hx, k, ?_, hy, hj⟩
    change ((σ⁻¹ ^ k) ((σ ^ j) p₀.1.1)) = (σ ^ j) (nSquareZero n hn)
    rw [nSquare_zpow_comm, hc]
  · rintro ⟨hx, k, hc, hy, hj⟩
    let c₀ := ((σ ^ j)⁻¹) p.1.1
    have hmul : (σ ^ j) c₀ = p.1.1 := by
      dsimp only [c₀]; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    refine ⟨⟨(c₀, p.1.2), mem_cyclicDomain_iff.mpr (mem_cyclicDomain_iff.mp p.2)⟩,
      ⟨hx, k, ?_, hy, hj⟩, Subtype.ext (Prod.ext hmul rfl)⟩
    have h1 : (σ ^ j) ((σ⁻¹ ^ k) c₀) = (σ ^ j) (nSquareZero n hn) := by
      rw [← nSquare_zpow_comm, hmul]; exact hc
    exact (σ ^ j).injective h1

private lemma fract_add_delta_eq {z δ y₀ : ℝ} (hy₀ : Int.fract z = y₀)
    (h1 : -y₀ < δ) (h2 : δ < 1 - y₀) : Int.fract (z + δ) = y₀ + δ := by
  rw [show z + δ = (y₀ + δ) + (⌊z⌋ : ℝ) by rw [← hy₀, Int.fract]; ring,
    Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private def cyclicSyncFiberLayer (n : ℕ) (B : Set ℝ) (α : ℝ)
    (target : (nSquareTorusRegion n).squares) (k : ℕ) : Set (CyclicDomain n) :=
  { p | 0 < p.1.2.1 ∧ (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) p.1.1 = target ∧
    Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ interior B ∧
    ∀ j : ℕ, j < k → 0 < Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∧
      Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∉ closure B }

private lemma cyclicSyncFiberLayer_isOpen {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ}
    (hB : B ⊆ Ico 0 1) {α : ℝ} (hα : 0 ≤ α) (target : (nSquareTorusRegion n).squares)
    (k : ℕ) : @IsOpen _ (cyclicTopology n hn B) (cyclicSyncFiberLayer n B α target k) := by
  rw [isOpen_cyclicTopology_iff]
  intro p ⟨hx_pos, hc, hy, hj⟩
  let y_fn (j : ℕ) : ℝ := Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α)
  have hy_Ioo : ∀ j ≤ k, y_fn j ∈ Ioo 0 1 := fun j hjle ↦
    (eq_or_lt_of_le hjle).elim
      (fun heq ↦ heq ▸ ((interior_mono hB).trans (by rw [interior_Ico])) hy)
      fun hlt ↦ ⟨(hj j hlt).1, Int.fract_lt_one _⟩
  have hε_ex : ∀ j : ℕ, ∃ ε > 0, j ≤ k → ∀ δ : ℝ, |δ| < ε →
      y_fn j + δ ∈ Ioo 0 1 ∧ (j = k → y_fn j + δ ∈ interior B) ∧
      (j < k → y_fn j + δ ∉ closure B) := fun j ↦ by
    by_cases hjk : j ≤ k
    · have hm := hy_Ioo j hjk
      let e₁ := min (y_fn j) (1 - y_fn j)
      have he₁ : 0 < e₁ := lt_min hm.1 (sub_pos.mpr hm.2)
      have h₁ : ∀ δ : ℝ, |δ| < e₁ → y_fn j + δ ∈ Ioo 0 1 := fun δ hδ ↦
        ⟨by linarith [(abs_lt.mp hδ).1, min_le_left (y_fn j) (1 - y_fn j)],
         by linarith [(abs_lt.mp hδ).2, min_le_right (y_fn j) (1 - y_fn j)]⟩
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · obtain ⟨e₂, he₂, h₂⟩ := Metric.isOpen_iff.mp isOpen_interior (y_fn j) hy
        refine ⟨min e₁ e₂, lt_min he₁ he₂, fun _ δ hδ ↦
          ⟨h₁ δ (hδ.trans_le (min_le_left _ _)), fun _ ↦ h₂ (Metric.mem_ball.mpr (by
            rw [Real.dist_eq, add_sub_cancel_left]; exact hδ.trans_le (min_le_right _ _))),
          fun h ↦ (lt_irrefl _ h).elim⟩⟩
      · obtain ⟨e₂, he₂, h₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl
          (y_fn j) (hj j hlt).2
        refine ⟨min e₁ e₂, lt_min he₁ he₂, fun _ δ hδ ↦
          ⟨h₁ δ (hδ.trans_le (min_le_left _ _)), fun h ↦ (hlt.ne h).elim,
          fun _ m ↦ h₂ (Metric.mem_ball.mpr (by
            rw [Real.dist_eq, add_sub_cancel_left]; exact hδ.trans_le (min_le_right _ _))) m⟩⟩
    · exact ⟨1, one_pos, fun h ↦ (hjk h).elim⟩
  choose ε_fn hε_pos hε_spec using hε_ex
  let S := Finset.range (k + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  let ε := S.inf' hS ε_fn
  have hε : 0 < ε := (Finset.lt_inf'_iff hS).mpr fun i _ ↦ hε_pos i
  have hε_le {j : ℕ} (hj : j ≤ k) : ε ≤ ε_fn j :=
    Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let r := min p.1.2.1 (ε / (2 * (1 + α)))
  have hr : 0 < r := lt_min hx_pos (div_pos hε (by positivity))
  have hr_mul : (1 + α) * r < ε := by
    have h1 : (1 + α) * r ≤ (1 + α) * (ε / (2 * (1 + α))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    rw [show (1 + α) * (ε / (2 * (1 + α))) = ε / 2 by
      field_simp [show (1 + α : ℝ) ≠ 0 by positivity]] at h1
    linarith
  refine ⟨r, hr, fun q hq ↦ ?_⟩
  rcases hq with ⟨hqc, hdist⟩ | ⟨_, hy_zero, hqc, hdist⟩ | ⟨hx_zero, _⟩
  · have hdx : |q.1.2.1 - p.1.2.1| < r := (le_max_left _ _).trans_lt hdist
    have hdy : |q.1.2.2 - p.1.2.2| < r := (le_max_right _ _).trans_lt hdist
    let δ := (q.1.2.2 - α * q.1.2.1) - (p.1.2.2 - α * p.1.2.1)
    have hδ : |δ| < ε := by
      have h1 : δ = (q.1.2.2 - p.1.2.2) - α * (q.1.2.1 - p.1.2.1) := by dsimp only [δ]; ring
      rw [h1]
      refine ((abs_sub _ _).trans_lt ?_).trans hr_mul
      rw [abs_mul, abs_of_nonneg hα]; nlinarith
    have hy_q (j : ℕ) (hjle : j ≤ k) :
        Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) = y_fn j + δ := by
      have hm := (hε_spec j hjle δ (hδ.trans_le (hε_le hjle))).1
      rw [show q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α =
        (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) + δ by dsimp only [δ]; ring]
      exact fract_add_delta_eq rfl (by linarith [hm.1]) (by linarith [hm.2])
    refine ⟨by linarith [min_le_left p.1.2.1 (ε / (2 * (1 + α))), (abs_lt.mp hdx).1],
      by rw [hqc]; exact hc, hy_q k le_rfl ▸
        (hε_spec k le_rfl δ (hδ.trans_le (hε_le le_rfl))).2.1 rfl, fun j hjk ↦ ?_⟩
    rw [hy_q j hjk.le]
    have hs := hε_spec j hjk.le δ (hδ.trans_le (hε_le hjk.le))
    exact ⟨hs.1.1, hs.2.2 hjk⟩
  · have hdx : |q.1.2.1 - p.1.2.1| < r := (le_max_left _ _).trans_lt hdist
    have hdy : |q.1.2.2 - 1| < r := (le_max_right _ _).trans_lt hdist
    let δ := (q.1.2.2 - α * q.1.2.1) - (1 - α * p.1.2.1)
    have hδ : |δ| < ε := by
      have h1 : δ = (q.1.2.2 - 1) - α * (q.1.2.1 - p.1.2.1) := by dsimp only [δ]; ring
      rw [h1]
      refine ((abs_sub _ _).trans_lt ?_).trans hr_mul
      rw [abs_mul, abs_of_nonneg hα]; nlinarith
    have hy_q (j : ℕ) (hjle : j ≤ k) :
        Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) = y_fn j + δ := by
      have hm := (hε_spec j hjle δ (hδ.trans_le (hε_le hjle))).1
      rw [show q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α =
          ((p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) + δ) + (1 : ℤ) by
        dsimp only [δ]; rw [hy_zero]; push_cast; ring, Int.fract_add_intCast]
      exact fract_add_delta_eq rfl (by linarith [hm.1]) (by linarith [hm.2])
    have hqc' : q.1.1 = p.1.1 := by
      rw [hqc, nSquareTorusRegion_toOrigami_σb_eq_one, inv_one, Equiv.Perm.one_apply]
    refine ⟨by linarith [min_le_left p.1.2.1 (ε / (2 * (1 + α))), (abs_lt.mp hdx).1],
      by rw [hqc']; exact hc, hy_q k le_rfl ▸
        (hε_spec k le_rfl δ (hδ.trans_le (hε_le le_rfl))).2.1 rfl, fun j hjk ↦ ?_⟩
    rw [hy_q j hjk.le]
    have hs := hε_spec j hjk.le δ (hδ.trans_le (hε_le hjk.le))
    exact ⟨hs.1.1, hs.2.2 hjk⟩
  · exact False.elim (hx_pos.ne' hx_zero)

lemma cyclicSyncFiber_isOpen {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ} (hB : B ⊆ Ico 0 1)
    {α : ℝ} (hα : 0 ≤ α) (target : (nSquareTorusRegion n).squares) :
    @IsOpen _ (cyclicTopology n hn B) (cyclicSyncFiber n B α target) := by
  rw [show cyclicSyncFiber n B α target = ⋃ k : ℕ, cyclicSyncFiberLayer n B α target k from by
    ext p; simp [cyclicSyncFiber, cyclicSyncFiberLayer]]
  exact @isOpen_iUnion _ _ (cyclicTopology n hn B) _ (cyclicSyncFiberLayer_isOpen hB hα target)

private lemma cyclicBarrier_iterate_edgeInv_cancel {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) :
    ∀ {k m : ℕ}, k ≤ m → ∀ {startEdge : (nSquareTorusRegion n).squares × ℝ},
      startEdge.2 ∈ Ico 0 1 →
      (∀ j < k, ((origamiEdgeInv (nSquareTorusRegion n).toOrigami α)^[j]
        ((cyclicBarrierEdgeMap n hn B α)^[m] startEdge)).2 ∉ B) →
      (origamiEdgeInv (nSquareTorusRegion n).toOrigami α)^[k]
        ((cyclicBarrierEdgeMap n hn B α)^[m] startEdge) =
      (cyclicBarrierEdgeMap n hn B α)^[m - k] startEdge
  | 0, _, _, _, _, _ => by simp
  | k + 1, m, hkm, startEdge, hstart_Ico, hnotB => by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
    let w := (cyclicBarrierEdgeMap n hn B α)^[r] startEdge
    have hw_Ico : w.2 ∈ Ico 0 1 := by
      cases r with
      | zero => exact hstart_Ico
      | succ s =>
        change ((cyclicBarrierEdgeMap n hn B α)^[s + 1] startEdge).2 ∈ Ico 0 1
        rw [Function.iterate_succ_apply', cyclicBarrierEdgeMap_def, edgeMapWith_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hnotB0 : Int.fract (w.2 + α) ∉ B := by
      have h0 := hnotB 0 (Nat.zero_lt_succ k)
      rwa [Function.iterate_zero_apply, Function.iterate_succ_apply', cyclicBarrierEdgeMap_def,
        edgeMapWith_def] at h0
    have heq_orig : cyclicBarrierEdgeMap n hn B α w =
        origamiEdgeMap (nSquareTorusRegion n).toOrigami α w := by
      classical
      rw [cyclicBarrierEdgeMap_def, edgeMapWith_def, origamiEdgeMap_def,
        cyclicBarrierEdgeTarget_def, nSquare_σb_pow]
      exact Prod.ext (ite_eq_right fun ⟨_, hm⟩ ↦ hnotB0 hm) rfl
    have hstep1 : origamiEdgeInv (nSquareTorusRegion n).toOrigami α
        ((cyclicBarrierEdgeMap n hn B α)^[r + 1] startEdge) = w := by
      rw [Function.iterate_succ_apply', heq_orig]
      exact origamiEdgeInv_origamiEdgeMap _ α hw_Ico
    rw [show r + 1 - (k + 1) = r - k by omega, Function.iterate_succ_apply _ k, hstep1]
    exact cyclicBarrier_iterate_edgeInv_cancel hn B α (Nat.le_of_succ_le_succ hkm) hstart_Ico
      fun j hj ↦ by
        have h := hnotB (j + 1) (Nat.succ_lt_succ hj)
        rwa [Function.iterate_succ_apply _ j, hstep1] at h

lemma cyclicSyncFiber_subset_cyclicTransientSet {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ}
    (hB : B ⊆ Ico 0 1) {α : ℝ} (hα0 : 0 < α) {target : (nSquareTorusRegion n).squares}
    (htarg : target ≠ nSquareZero n hn) :
    cyclicSyncFiber n B α target ⊆ cyclicTransientSet n hn B α := by
  intro p ⟨hx, k, hc, hy, hj⟩
  rw [mem_cyclicTransientSet_iff]
  refine ⟨cyclicSyncFiberLayer n B α target k, cyclicSyncFiberLayer_isOpen hB hα0.le target k,
    ⟨hx, hc, hy, hj⟩, ((k : ℝ) + 1) * √(1 + α ^ 2), by positivity, fun t ht ht_gt ↦ ?_⟩
  refine disjoint_left.mpr fun p' hp' ⟨q, _, hqp'⟩ ↦ ?_
  rcases hp' with ⟨_, hc', hy', hj'⟩
  have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hh_gt : (k : ℝ) + 1 < t / √(1 + α ^ 2) := (lt_div_iff₀ hden).mpr ht_gt
  have hq_dom := mem_cyclicDomain_iff.mp q.2
  have hnot_lt : ¬ (q.1.2.1 + t / √(1 + α ^ 2) < 1) := by linarith [hq_dom.1]
  have hp'_eq : p'.1 = flowWithHoriz (nSquareTorusRegion n).toOrigami
      (cyclicBarrierEdgeTarget n hn B) α (t / √(1 + α ^ 2)) q.1 := by
    rw [← hqp', coe_cyclicBarrierFlowDom, cyclicBarrierFlow_def, flowWithTime_def]
  let y₁ := Int.fract (q.1.2.2 + α * (1 - q.1.2.1))
  let startEdge : (nSquareTorusRegion n).squares × ℝ :=
    (cyclicBarrierEdgeTarget n hn B q.1.1 y₁, y₁)
  let M := ⌊q.1.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1
  have hkM : k ≤ M := by
    have hfl : ((k + 1 : ℕ) : ℤ) ≤ ⌊q.1.2.1 + t / √(1 + α ^ 2)⌋ :=
      Int.le_floor.mpr (by push_cast; linarith [hq_dom.1])
    dsimp only [M]; omega
  let after := (cyclicBarrierEdgeMap n hn B α)^[M] startEdge
  have hstart_Ico : startEdge.2 ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hafter_Ico : after.2 ∈ Ico 0 1 := by
    have h_it : ∀ r : ℕ, ((cyclicBarrierEdgeMap n hn B α)^[r] startEdge).2 ∈ Ico 0 1 := by
      intro r; induction r with
      | zero => exact hstart_Ico
      | succ s _ =>
        rw [Function.iterate_succ_apply', cyclicBarrierEdgeMap_def, edgeMapWith_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    exact h_it M
  have hp'_flow : p'.1 = (after.1, Int.fract (q.1.2.1 + t / √(1 + α ^ 2)),
      Int.fract (after.2 + α * Int.fract (q.1.2.1 + t / √(1 + α ^ 2)))) := by
    rw [hp'_eq, flowWithHoriz_def, ite_eq_right hnot_lt]
    dsimp only; rw [nSquare_σb_pow, nSquare_σb_pow]; rfl
  have hp'_c : p'.1.1 = after.1 := congrArg Prod.fst hp'_flow
  have hp'_sub : Int.fract (p'.1.2.2 - α * p'.1.2.1) = after.2 := by
    rw [hp'_flow]; dsimp only
    rw [show Int.fract (after.2 + α * Int.fract (q.1.2.1 + t / √(1 + α ^ 2))) -
        α * Int.fract (q.1.2.1 + t / √(1 + α ^ 2)) =
        after.2 + ((-⌊after.2 + α * Int.fract (q.1.2.1 + t / √(1 + α ^ 2))⌋ : ℤ) : ℝ) by
      rw [Int.fract]; push_cast; ring, Int.fract_add_intCast, Int.fract_eq_self.mpr hafter_Ico]
  have hinv_it (j : ℕ) : (origamiEdgeInv (nSquareTorusRegion n).toOrigami α)^[j] after =
      ((((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ j) p'.1.1,
        Int.fract (p'.1.2.2 - α * p'.1.2.1 - (j : ℝ) * α)) := by
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply, pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, zero_mul,
        sub_zero, hp'_c, hp'_sub, Prod.eta]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, origamiEdgeInv_def, nSquare_σb_pow_inv,
        pow_succ', Equiv.Perm.mul_apply, fract_fract_sub, Nat.cast_add, Nat.cast_one]
      exact Prod.ext rfl (congrArg Int.fract (by ring))
  have hcancel := cyclicBarrier_iterate_edgeInv_cancel hn B α hkM hstart_Ico fun j hjk ↦ by
    rw [hinv_it j]; exact fun hm ↦ (hj' j hjk).2 (subset_closure hm)
  rw [hinv_it k] at hcancel
  have hykB : ((cyclicBarrierEdgeMap n hn B α)^[M - k] startEdge).2 ∈ B := by
    rw [← hcancel]; exact interior_subset hy'
  have hck0 : ((cyclicBarrierEdgeMap n hn B α)^[M - k] startEdge).1 = nSquareZero n hn := by
    cases hMk : M - k with
    | zero =>
      rw [hMk, Function.iterate_zero_apply] at hykB
      rw [Function.iterate_zero_apply]
      exact cyclicBarrierEdgeTarget_eq_zero_of_mem hn _ hykB
    | succ r =>
      rw [hMk, Function.iterate_succ_apply', cyclicBarrierEdgeMap_def, edgeMapWith_def] at hykB
      rw [Function.iterate_succ_apply']
      exact congrArg Prod.fst (cyclicBarrierEdgeMap_sync_of_mem hn hykB _)
  exact htarg (hc'.symm.trans ((congrArg Prod.fst hcancel).trans hck0))

lemma cyclicTransientPart_subset_cyclicTransientSet {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ}
    (hB : B ⊆ Ico 0 1) {α : ℝ} (hα0 : 0 < α) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    cyclicTransientPart n hn B α j ⊆ cyclicTransientSet n hn B α := by
  rw [cyclicTransientPart_eq_cyclicSyncFiber]
  refine cyclicSyncFiber_subset_cyclicTransientSet hB hα0 fun h0 ↦ ?_
  rw [pow_σa_nSquareZero hn j hjn] at h0
  have hfst : (j : ℤ) = 0 := congrArg (fun s : (nSquareTorusRegion n).squares ↦ s.1.1) h0
  omega

lemma cyclicSheetShift_measurePreserving (n j : ℕ) :
    MeasurePreserving (cyclicSheetShift n j) (cyclicPhaseMeasure n) (cyclicPhaseMeasure n) := by
  let σ := (nSquareTorusRegion n).toOrigami.σa ^ j
  have hm : Measurable (cyclicSheetShift n j) :=
    ((measurable_of_countable σ).comp (measurable_fst.comp measurable_subtype_coe)).prodMk
      (measurable_snd.comp measurable_subtype_coe) |>.subtype_mk
  refine ⟨hm, ?_⟩
  ext S hSm
  rw [Measure.map_apply hm hSm, cyclicPhaseMeasure_apply, cyclicPhaseMeasure_apply]
  have himg : Subtype.val '' (cyclicSheetShift n j ⁻¹' S) =
      (fun x : cyclicPhaseSpace n ↦ (σ x.1, x.2)) ⁻¹' (Subtype.val '' S) := by
    ext ⟨c, x, y⟩; constructor
    · rintro ⟨q, hqS, hqe⟩
      refine ⟨cyclicSheetShift n j q, hqS, ?_⟩
      change (σ q.1.1, q.1.2) = (σ c, x, y)
      rw [hqe]
    · rintro ⟨⟨⟨c', x', y'⟩, hdom'⟩, hqS, hpeq⟩
      have hxy : (x', y') = (x, y) := congrArg Prod.snd hpeq
      have hdom : (c, x, y) ∈ cyclicDomain n := by
        rw [mem_cyclicDomain_iff, ← hxy]
        exact mem_cyclicDomain_iff.mp hdom'
      refine ⟨⟨(c, x, y), hdom⟩, ?_, rfl⟩
      have heq : cyclicSheetShift n j ⟨(c, x, y), hdom⟩ = ⟨(c', x', y'), hdom'⟩ :=
        Subtype.ext hpeq.symm
      rwa [mem_preimage, heq]
  have hme : MeasurableEmbedding (Subtype.val : CyclicDomain n → cyclicPhaseSpace n) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  have hSm_img : MeasurableSet (Subtype.val '' S) := hme.measurableSet_image.mpr hSm
  have hm_pre : MeasurableSet
      ((fun x : cyclicPhaseSpace n ↦ (σ x.1, x.2)) ⁻¹' (Subtype.val '' S)) :=
    ((measurable_of_countable _).comp measurable_fst |>.prodMk measurable_snd) hSm_img
  rw [himg, Measure.prod_apply hm_pre, Measure.prod_apply hSm_img, lintegral_count, lintegral_count]
  exact σ.tsum_eq fun c ↦ (volume : Measure (ℝ × ℝ)) (Prod.mk c ⁻¹' (Subtype.val '' S))

private lemma cyclicSyncFiber_sheet_unique {n : ℕ} {B : Set ℝ} {α : ℝ}
    {t₁ t₂ : (nSquareTorusRegion n).squares} {p : CyclicDomain n}
    (h₁ : p ∈ cyclicSyncFiber n B α t₁) (h₂ : p ∈ cyclicSyncFiber n B α t₂) : t₁ = t₂ := by
  rcases h₁ with ⟨_, k₁, hc₁, hy₁, hj₁⟩
  rcases h₂ with ⟨_, k₂, hc₂, hy₂, hj₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ((hj₂ k₁ hlt).2 (subset_closure (interior_subset hy₁))).elim
  · exact hc₁.symm.trans hc₂
  · exact ((hj₁ k₂ hgt).2 (subset_closure (interior_subset hy₂))).elim

lemma measurableSet_cyclicSyncFiber (n : ℕ) (B : Set ℝ) (α : ℝ)
    (target : (nSquareTorusRegion n).squares) :
    MeasurableSet (cyclicSyncFiber n B α target) := by
  have hx : Measurable fun p : CyclicDomain n ↦ p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
  have hc : Measurable fun p : CyclicDomain n ↦ p.1.1 :=
    measurable_fst.comp measurable_subtype_coe
  have hz (k : ℕ) : Measurable fun p : CyclicDomain n ↦
      Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) :=
    measurable_fract.comp (((measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)).sub
      (measurable_const.mul hx)).sub measurable_const)
  rw [show cyclicSyncFiber n B α target = { p : CyclicDomain n | 0 < p.1.2.1 } ∩
      ⋃ k : ℕ, ({ p | (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) p.1.1 = target } ∩
        { p | Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ interior B }) ∩
        ⋂ j : ℕ, ⋂ (_ : j < k), { p | 0 < Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) } ∩
          { p | Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∉ closure B } from by
    ext p; simp only [cyclicSyncFiber, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter,
      and_assoc]]
  refine (measurableSet_lt measurable_const hx).inter (MeasurableSet.iUnion fun k ↦ ?_)
  refine ((((measurable_of_countable _).comp hc) (measurableSet_singleton _)).inter
    ((hz k) isOpen_interior.measurableSet)).inter ?_
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_lt measurable_const (hz j)).inter
      ((hz j) isClosed_closure.measurableSet.compl)

lemma cyclic_proj_map_phaseMeasure (n : ℕ) :
    (cyclicPhaseMeasure n).map (fun p : CyclicDomain n ↦ p.1.2) =
      (n : ℝ≥0∞) • (volume.restrict (Ico 0 1 ×ˢ Ico 0 1)) := by
  let proj : CyclicDomain n → ℝ × ℝ := fun p ↦ p.1.2
  have hproj : Measurable proj := measurable_snd.comp measurable_subtype_coe
  ext S hSm
  rw [Measure.map_apply hproj hSm, cyclicPhaseMeasure_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply hSm]
  have himg : Subtype.val '' (proj ⁻¹' S) = univ ×ˢ (S ∩ (Ico 0 1 ×ˢ Ico 0 1)) := by
    ext ⟨c, x, y⟩
    simp only [proj, mem_image, mem_preimage, Subtype.exists, mem_cyclicDomain_iff, mem_prod,
      mem_univ, true_and, mem_inter_iff, mem_Ico]
    exact ⟨fun ⟨_, hdom, hxS, rfl⟩ ↦ ⟨hxS, ⟨hdom.1, hdom.2.1⟩, ⟨hdom.2.2.1, hdom.2.2.2⟩⟩,
      fun ⟨hxS, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦ ⟨(c, x, y), ⟨hx0, hx1, hy0, hy1⟩, hxS, rfl⟩⟩
  rw [himg, Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe, Fintype.card_coe, card_squares_nSquareTorusRegion]

lemma cyclic_phaseMeasure_clean (n : ℕ) (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    ∀ᵐ p : CyclicDomain n ∂(cyclicPhaseMeasure n),
      0 < p.1.2.1 ∧ ∀ j : ℕ, 0 < Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∧
        Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∉ frontier B := by
  let Good : Set (ℝ × ℝ) := { q | 0 < q.1 } ∩
    ⋂ j : ℕ, ({ q | 0 < Int.fract (q.2 - α * q.1 - (j : ℝ) * α) } ∩
      { q | Int.fract (q.2 - α * q.1 - (j : ℝ) * α) ∉ frontier B })
  have hm_set : MeasurableSet Good :=
    (measurableSet_lt measurable_const measurable_fst).inter (MeasurableSet.iInter fun j ↦
      (measurableSet_lt measurable_const (measurable_fract.comp
        ((measurable_snd.sub (measurable_const.mul measurable_fst)).sub measurable_const))).inter
        (hB.finite_frontier.countable.measurableSet.compl.preimage (measurable_fract.comp
          ((measurable_snd.sub (measurable_const.mul measurable_fst)).sub measurable_const))))
  have hclean_null : (volume.restrict (Ico 0 1 ×ˢ Ico 0 1)) Goodᶜ = 0 := by
    refine ae_iff.mp ?_
    filter_upwards [twoSquare_ae_clean B hB α] with q hq
    exact ⟨hq.1, mem_iInter.mpr hq.2⟩
  have hm_proj : Measurable (fun p : CyclicDomain n ↦ p.1.2) :=
    measurable_snd.comp measurable_subtype_coe
  have hpre : cyclicPhaseMeasure n ((fun p : CyclicDomain n ↦ p.1.2) ⁻¹' Goodᶜ) = 0 := by
    rw [← Measure.map_apply hm_proj hm_set.compl,
      cyclic_proj_map_phaseMeasure n, smul_apply, smul_eq_mul, hclean_null, mul_zero]
  have hae : ∀ᵐ p : CyclicDomain n ∂(cyclicPhaseMeasure n), p.1.2 ∈ Good := by
    rw [ae_iff]; exact hpre
  filter_upwards [hae] with p hp
  exact ⟨hp.1, fun j ↦ mem_iInter.mp hp.2 j⟩

private lemma cyclicOpenSyncCore_sheet_unique (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ)
    {p₁ p₂ : CyclicDomain n} (hp₁ : p₁ ∈ cyclicOpenSyncCore n hn B α)
    (hp₂ : p₂ ∈ cyclicOpenSyncCore n hn B α) (hxy : p₁.1.2 = p₂.1.2) : p₁ = p₂ := by
  rcases hp₁ with ⟨_, k₁, hc₁, hy₁, hj₁⟩; rcases hp₂ with ⟨_, k₂, hc₂, hy₂, hj₂⟩
  have hkk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · rw [hxy] at hy₁; exact False.elim ((hj₂ k₁ hlt).2 (subset_closure (interior_subset hy₁)))
    · rfl
    · rw [← hxy] at hy₂; exact False.elim ((hj₁ k₂ hgt).2 (subset_closure (interior_subset hy₂)))
  subst hkk
  exact Subtype.ext (Prod.ext
    ((((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k₁).injective (hc₁.trans hc₂.symm)) hxy)

private lemma cyclicBarrier_edgeMap_iterate_snd {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ)
    (y₁_tot : ℝ) (c₀ : (nSquareTorusRegion n).squares) :
    ∀ k : ℕ, ((cyclicBarrierEdgeMap n hn B α)^[k] (c₀, Int.fract y₁_tot)).2 =
      Int.fract (y₁_tot + (k : ℝ) * α)
  | 0 => by rw [Nat.cast_zero, zero_mul, add_zero]; rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rw [cyclicBarrierEdgeMap_def, edgeMapWith_def]
    dsimp only
    rw [← cyclicBarrierEdgeMap_def, cyclicBarrier_edgeMap_iterate_snd hn B α y₁_tot c₀ k,
      fract_fract_add', Nat.cast_add, Nat.cast_one,
      show y₁_tot + (↑k + 1) * α = y₁_tot + ↑k * α + α by ring]

private lemma cyclicBarrier_afterSteps_sync {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ) (α y₁_tot : ℝ)
    (c₀ : (nSquareTorusRegion n).squares)
    {M r₀ : ℕ} (hr₀ : r₀ ≤ M)
    (hy_hit : Int.fract (y₁_tot + ((M - r₀ : ℕ) : ℝ) * α) ∈ B)
    (hno_hit : ∀ j < r₀, Int.fract (y₁_tot + ((M - j : ℕ) : ℝ) * α) ∉ B) :
    ((cyclicBarrierEdgeMap n hn B α)^[M]
        (cyclicBarrierEdgeTarget n hn B c₀ (Int.fract y₁_tot), Int.fract y₁_tot)).1 =
      ((nSquareTorusRegion n).toOrigami.σa ^ r₀) (nSquareZero n hn) := by
  let startEdge : (nSquareTorusRegion n).squares × ℝ :=
    (cyclicBarrierEdgeTarget n hn B c₀ (Int.fract y₁_tot), Int.fract y₁_tot)
  have hy_edge := cyclicBarrier_edgeMap_iterate_snd hn B α y₁_tot
    (cyclicBarrierEdgeTarget n hn B c₀ (Int.fract y₁_tot))
  have h_sync_c : ((cyclicBarrierEdgeMap n hn B α)^[M - r₀] startEdge).1 = nSquareZero n hn := by
    cases hmr : M - r₀ with
    | zero =>
      rw [hmr, Nat.cast_zero, zero_mul, add_zero] at hy_hit
      exact cyclicBarrierEdgeTarget_eq_zero_of_mem hn _ hy_hit
    | succ r =>
      rw [Function.iterate_succ_apply']
      have hyB : Int.fract (((cyclicBarrierEdgeMap n hn B α)^[r] startEdge).2 + α) ∈ B := by
        rw [hy_edge r, fract_fract_add', show y₁_tot + (r : ℝ) * α + α =
            y₁_tot + ((M - r₀ : ℕ) : ℝ) * α by rw [hmr]; push_cast; ring]
        exact hy_hit
      exact congrArg Prod.fst (cyclicBarrierEdgeMap_sync_of_mem hn hyB _)
  have hrec : ∀ s ≤ r₀, ((cyclicBarrierEdgeMap n hn B α)^[M - r₀ + s] startEdge).1 =
      ((nSquareTorusRegion n).toOrigami.σa ^ s) (nSquareZero n hn) := fun s hs ↦ by
    induction s with
    | zero => rw [add_zero, pow_zero, Equiv.Perm.one_apply]; exact h_sync_c
    | succ s ih =>
      rw [show M - r₀ + (s + 1) = (M - r₀ + s) + 1 by omega, Function.iterate_succ_apply']
      rw [cyclicBarrierEdgeMap_def, edgeMapWith_def, cyclicBarrierEdgeTarget_def, nSquare_σb_pow]
      dsimp only
      have hnotB : Int.fract (((cyclicBarrierEdgeMap n hn B α)^[M - r₀ + s]
          startEdge).2 + α) ∉ B := by
        rw [hy_edge, fract_fract_add', show y₁_tot + ((M - r₀ + s : ℕ) : ℝ) * α + α =
            y₁_tot + ((M - (r₀ - (s + 1)) : ℕ) : ℝ) * α by
          have : M - r₀ + s + 1 = M - (r₀ - (s + 1)) := by omega
          rw [← this]; push_cast; ring]
        exact hno_hit (r₀ - (s + 1)) (by omega)
      classical
      rw [← cyclicBarrierEdgeMap_def, ite_eq_right (fun ⟨_, hm⟩ ↦ hnotB hm),
        ih (Nat.le_of_succ_le hs), pow_succ', Equiv.Perm.mul_apply]
  have h1 := hrec r₀ le_rfl
  rwa [Nat.sub_add_cancel hr₀] at h1

private lemma cyclicBarrier_afterSteps_miss {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ) (α y₁_tot : ℝ)
    (c₀ : (nSquareTorusRegion n).squares) (m : ℕ)
    (hmiss : ∀ r ≤ m, Int.fract (y₁_tot + ((m - r : ℕ) : ℝ) * α) ∉ B) :
    ((cyclicBarrierEdgeMap n hn B α)^[m]
        (cyclicBarrierEdgeTarget n hn B c₀ (Int.fract y₁_tot), Int.fract y₁_tot)).1 =
      ((nSquareTorusRegion n).toOrigami.σa ^ (m + 1)) c₀ := by
  let startEdge : (nSquareTorusRegion n).squares × ℝ :=
    (cyclicBarrierEdgeTarget n hn B c₀ (Int.fract y₁_tot), Int.fract y₁_tot)
  have hy_edge := cyclicBarrier_edgeMap_iterate_snd hn B α y₁_tot startEdge.1
  have h_all : ∀ s ≤ m, ((cyclicBarrierEdgeMap n hn B α)^[s] startEdge).1 =
      ((nSquareTorusRegion n).toOrigami.σa ^ (s + 1)) c₀ := fun s hs ↦ by
    induction s with
    | zero =>
      simp only [Function.iterate_zero_apply, zero_add, pow_one, startEdge]
      have h0 : Int.fract y₁_tot ∉ B := by simpa using hmiss m le_rfl
      classical
      rw [cyclicBarrierEdgeTarget_def, ite_eq_right (fun ⟨_, hm⟩ ↦ h0 hm)]
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      rw [cyclicBarrierEdgeMap_def, edgeMapWith_def, cyclicBarrierEdgeTarget_def, nSquare_σb_pow]
      dsimp only
      have hsB : Int.fract (((cyclicBarrierEdgeMap n hn B α)^[s] startEdge).2 + α) ∉ B := by
        rw [hy_edge, fract_fract_add', show y₁_tot + (s : ℝ) * α + α =
            y₁_tot + ((m - (m - (s + 1)) : ℕ) : ℝ) * α by
          rw [show m - (m - (s + 1)) = s + 1 by omega]; push_cast; ring]
        exact hmiss (m - (s + 1)) (Nat.sub_le _ _)
      classical
      rw [← cyclicBarrierEdgeMap_def, ite_eq_right (fun ⟨_, hm⟩ ↦ hsB hm),
        ih (Nat.le_of_succ_le hs), ← Equiv.Perm.mul_apply, ← pow_succ']
  exact h_all m le_rfl

private lemma cyclic_push_off_seam (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) {α : ℝ} (hα0 : 0 < α)
    (q : CyclicDomain n) (hqx : q.1.2.1 = 0) {r : ℝ} (hr : 0 < r) :
    ∃ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδy : α * δ < 1 - q.1.2.2),
      let q' : CyclicDomain n := ⟨(q.1.1, δ, q.1.2.2 + α * δ),
        mem_cyclicDomain_iff.mpr ⟨hδ0.le, hδ1,
          add_nonneg (mem_cyclicDomain_iff.mp q.2).2.2.1 (mul_nonneg hα0.le hδ0.le),
          lt_sub_iff_add_lt'.mp hδy⟩⟩
      q' ∈ cyclicSurfaceBall n hn B q r := by
  have hq_dom := mem_cyclicDomain_iff.mp q.2
  let δ := min (r / (2 * (1 + α))) (min (1 / 2 : ℝ) (1 - q.1.2.2) / (2 * (1 + α)))
  have hδ_pos : 0 < δ := lt_min (by positivity)
    (div_pos (lt_min (by norm_num) (sub_pos.mpr hq_dom.2.2.2)) (by positivity))
  have hα_div : α / (2 * (1 + α)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hδ_lt1 : δ < 1 := by
    have hle : δ ≤ (1 / 2 : ℝ) / (2 * (1 + α)) :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 ≤ 2 * (1 + α))]
  have hδ_y : α * δ < 1 - q.1.2.2 := by
    have hle : δ ≤ (1 - q.1.2.2) / (2 * (1 + α)) :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hle hα0.le
    rw [show α * ((1 - q.1.2.2) / (2 * (1 + α))) = (1 - q.1.2.2) * (α / (2 * (1 + α))) by ring]
      at h2
    nlinarith [sub_pos.mpr hq_dom.2.2.2]
  refine ⟨δ, hδ_pos, hδ_lt1, hδ_y, Or.inl ⟨rfl, max_lt ?_ ?_⟩⟩
  · dsimp only
    rw [Real.dist_eq, hqx, sub_zero, abs_of_pos hδ_pos]
    have h1 : δ ≤ r / (2 * (1 + α)) := min_le_left _ _
    have h2 : r / (2 * (1 + α)) < r := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · dsimp only
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos hα0 hδ_pos)]
    have h1 : α * δ ≤ α * (r / (2 * (1 + α))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hα0.le
    rw [show α * (r / (2 * (1 + α))) = r * (α / (2 * (1 + α))) by ring] at h1; nlinarith

lemma cyclicBarrierFlow_eventual_sync_core (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (p : CyclicDomain n) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ ht : 0 ≤ t,
      let q := cyclicBarrierFlowDom n hn B α t ht p
      (0 < q.1.2.1 →
        q ∈ cyclicOpenSyncCore n hn B α ∧
        q.1.1 = cyclicSyncSheet n hn B α q.1.2.1 q.1.2.2) ∧
      (q.1.2.1 = 0 → ∀ r > 0, ∃ q' ∈ cyclicSurfaceBall n hn B q r,
        q' ∈ cyclicOpenSyncCore n hn B α) := by
  classical
  let y₁_tot := p.1.2.2 + α * (1 - p.1.2.1)
  let badIdx : Set ℕ := { k : ℕ | Int.fract (y₁_tot + (k : ℝ) * α) ∈ insert (0 : ℝ) (frontier B) }
  have hbad_fin : badIdx.Finite := (hB.finite_frontier.insert 0).preimage fun k₁ _ k₂ _ heq ↦ by
    by_contra hne
    refine Dynamics.fract_intCast_mul_ne_of_ne hα (by omega : (k₁ : ℤ) ≠ k₂) ?_
    rw [show (((k₁ : ℤ) : ℝ) * α) = (y₁_tot + (k₁ : ℝ) * α) - y₁_tot by push_cast; ring,
      show (((k₂ : ℤ) : ℝ) * α) = (y₁_tot + (k₂ : ℝ) * α) - y₁_tot by push_cast; ring,
      ← fract_fract_sub (y₁_tot + (k₁ : ℝ) * α), ← fract_fract_sub (y₁_tot + (k₂ : ℝ) * α)]
    exact congrArg (fun u ↦ Int.fract (u - y₁_tot)) heq
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, ∀ k : ℕ, K₁ ≤ k → k ∉ badIdx := by
    by_cases hne : badIdx.Nonempty
    · obtain ⟨M, hM⟩ := hbad_fin.bddAbove; exact ⟨M + 1, fun k hk hm ↦ by linarith [hM hm]⟩
    · exact ⟨0, fun k _ hm ↦ hne ⟨k, hm⟩⟩
  obtain ⟨N₀, _, _, hN₀_fwd⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  obtain ⟨m, _, _, hm_int⟩ := hN₀_fwd (y₁_tot + (K₁ : ℝ) * α)
  have hm_hit : Int.fract (y₁_tot + ((K₁ + m : ℕ) : ℝ) * α) ∈ interior B := by
    rwa [Nat.cast_add, add_mul, ← add_assoc]
  let k₀ : ℕ := K₁ + m
  have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨((k₀ : ℝ) + 1) * √(1 + α ^ 2), by positivity, fun t ht_ge ht ↦ ?_⟩
  let q := cyclicBarrierFlowDom n hn B α t ht p
  have hp_dom := mem_cyclicDomain_iff.mp p.2
  have hh_ge : (k₀ : ℝ) + 1 ≤ t / √(1 + α ^ 2) := (le_div_iff₀ hden).mpr ht_ge
  have hnot_lt : ¬ (p.1.2.1 + t / √(1 + α ^ 2) < 1) := by linarith [hp_dom.1]
  have hfl_ge : k₀ + 1 ≤ ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋.toNat := by
    have h1 : ((k₀ + 1 : ℕ) : ℤ) ≤ ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋ :=
      Int.le_floor.mpr (by push_cast; linarith [hp_dom.1])
    omega
  let startEdge : (nSquareTorusRegion n).squares × ℝ :=
    (cyclicBarrierEdgeTarget n hn B p.1.1 (Int.fract y₁_tot), Int.fract y₁_tot)
  let M_step := ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1
  have hk₀_le_M : k₀ ≤ M_step := by dsimp only [M_step]; omega
  let after := (cyclicBarrierEdgeMap n hn B α)^[M_step] startEdge
  have hq_eq : q.1 =
      (after.1, Int.fract (p.1.2.1 + t / √(1 + α ^ 2)),
        Int.fract (after.2 + α * Int.fract (p.1.2.1 + t / √(1 + α ^ 2)))) := by
    change cyclicBarrierFlow n hn B α t p.1 = _
    rw [cyclicBarrierFlow_def, flowWithTime_def, flowWithHoriz_def, ite_eq_right hnot_lt]
    dsimp only; rw [nSquare_σb_pow, nSquare_σb_pow]; rfl
  have hy_edge := cyclicBarrier_edgeMap_iterate_snd hn B α y₁_tot startEdge.1
  have hafter_Ico : after.2 ∈ Ico 0 1 := by
    dsimp only [after]; rw [hy_edge]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  let n₀ := M_step - k₀
  let S : Set ℕ := { k : ℕ | k ≤ n₀ ∧
    Int.fract (y₁_tot + ((M_step - k : ℕ) : ℝ) * α) ∈ interior B }
  have hS_ne : S.Nonempty := ⟨n₀, le_rfl, by rwa [show M_step - n₀ = k₀ by dsimp only [n₀]; omega]⟩
  let k_min := Nat.find hS_ne
  have hk_spec := Nat.find_spec hS_ne
  have hk_min_prop : ∀ j < k_min,
      Int.fract (y₁_tot + ((M_step - j : ℕ) : ℝ) * α) ∉ insert (0 : ℝ) (frontier B) ∧
      Int.fract (y₁_tot + ((M_step - j : ℕ) : ℝ) * α) ∉ closure B := fun j hj ↦ by
    have hj_le : j ≤ n₀ := (Nat.le_of_lt hj).trans hk_spec.1
    have hnb := hK₁ (M_step - j) (by dsimp only [n₀] at hj_le; omega)
    exact ⟨hnb, fun hcl ↦ hnb (Or.inr ⟨hcl, fun hm ↦ Nat.find_min hS_ne hj ⟨hj_le, hm⟩⟩)⟩
  have hq_c : q.1.1 = ((nSquareTorusRegion n).toOrigami.σa ^ k_min) (nSquareZero n hn) := by
    rw [hq_eq]
    exact cyclicBarrier_afterSteps_sync hn B α y₁_tot p.1.1 (hk_spec.1.trans (Nat.sub_le _ _))
      (interior_subset hk_spec.2) fun j hj hm ↦ (hk_min_prop j hj).2 (subset_closure hm)
  have hq_fr (j : ℕ) (hjk : j ≤ k_min) :
      Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) =
        Int.fract (y₁_tot + ((M_step - j : ℕ) : ℝ) * α) := by
    rw [hq_eq]; dsimp only
    rw [sub_sub, fract_fract_sub,
      show after.2 + α * Int.fract (p.1.2.1 + t / √(1 + α ^ 2)) -
          (α * Int.fract (p.1.2.1 + t / √(1 + α ^ 2)) + (j : ℝ) * α) =
        after.2 - (j : ℝ) * α by ring]
    change Int.fract (((cyclicBarrierEdgeMap n hn B α)^[M_step] startEdge).2 - (j : ℝ) * α) = _
    rw [hy_edge M_step, fract_fract_sub,
      Nat.cast_sub (hjk.trans (hk_spec.1.trans (Nat.sub_le _ _)))]
    congr 1; ring
  refine ⟨fun hqx_pos ↦ ?_, fun hqx_zero r hr ↦ ?_⟩
  · have hhit_q : ∃ k : ℕ, Int.fract (q.1.2.2 - α * q.1.2.1 - (k : ℝ) * α) ∈ interior B :=
      ⟨k_min, (hq_fr k_min le_rfl).symm ▸ hk_spec.2⟩
    have hfind_eq : Nat.find hhit_q = k_min := le_antisymm
      (Nat.find_le ((hq_fr k_min le_rfl).symm ▸ hk_spec.2)) (by
        by_contra! hlt
        exact (hk_min_prop (Nat.find hhit_q) hlt).2 (subset_closure (interior_subset
          ((hq_fr (Nat.find hhit_q) hlt.le) ▸ Nat.find_spec hhit_q))))
    refine ⟨⟨hqx_pos, k_min, ?_, (hq_fr k_min le_rfl).symm ▸ hk_spec.2, fun j hjk ↦ ?_⟩, ?_⟩
    · rw [hq_c, nSquare_inv_pow_eq_iff]
    · rw [hq_fr j hjk.le]
      have hnb := (hk_min_prop j hjk).1; rw [mem_insert_iff, not_or] at hnb
      exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnb.1), (hk_min_prop j hjk).2⟩
    · rw [cyclicSyncSheet_def, dite_eq_left hhit_q, hfind_eq, hq_c]
  · obtain ⟨δ, hδ_pos, hδ_lt1, hδ_y, hball⟩ := cyclic_push_off_seam n hn B hα0 q hqx_zero hr
    let q' : CyclicDomain n := ⟨(q.1.1, δ, q.1.2.2 + α * δ),
      mem_cyclicDomain_iff.mpr ⟨hδ_pos.le, hδ_lt1,
        add_nonneg (mem_cyclicDomain_iff.mp q.2).2.2.1 (mul_nonneg hα0.le hδ_pos.le), by linarith⟩⟩
    have hq'2 : q'.1.2.2 - α * q'.1.2.1 = after.2 := by
      have h0 : q.1.2.2 = Int.fract (after.2 + α * q.1.2.1) := by rw [hq_eq]
      rw [hqx_zero, mul_zero, add_zero, Int.fract_eq_self.mpr hafter_Ico] at h0
      dsimp only [q']; rw [h0]; ring
    have hq'_fr (j : ℕ) (hjk : j ≤ k_min) :
        Int.fract (q'.1.2.2 - α * q'.1.2.1 - (j : ℝ) * α) =
          Int.fract (y₁_tot + ((M_step - j : ℕ) : ℝ) * α) := by
      rw [hq'2]; change Int.fract (((cyclicBarrierEdgeMap n hn B α)^[M_step] startEdge).2 -
        (j : ℝ) * α) = _
      rw [hy_edge M_step, fract_fract_sub,
        Nat.cast_sub (hjk.trans (hk_spec.1.trans (Nat.sub_le _ _)))]
      congr 1; ring
    refine ⟨q', hball, hδ_pos, k_min, ?_, (hq'_fr k_min le_rfl).symm ▸ hk_spec.2, fun j hjk ↦ ?_⟩
    · change (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k_min) q.1.1 = nSquareZero n hn
      rw [hq_c, nSquare_inv_pow_eq_iff]
    · rw [hq'_fr j hjk.le]
      have hnb := (hk_min_prop j hjk).1; rw [mem_insert_iff, not_or] at hnb
      exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnb.1), (hk_min_prop j hjk).2⟩

theorem cyclicOpenSyncCore_subset_cyclicRecurrentSet (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    cyclicOpenSyncCore n hn B α ⊆ cyclicRecurrentSet n hn B α := by
  intro p hp_sync hwand
  rw [mem_cyclicTransientSet_iff] at hwand
  obtain ⟨D, hD_open, hpD, t₀, ht₀, hdisj⟩ := hwand
  have hU_open : @IsOpen _ (cyclicTopology n hn B) (D ∩ cyclicOpenSyncCore n hn B α) :=
    @IsOpen.inter _ (cyclicTopology n hn B) _ _ hD_open
      (cyclicSyncFiber_isOpen hB.subset_Ico hα0.le _)
  have hU_pos : 0 < cyclicPhaseMeasure n (D ∩ cyclicOpenSyncCore n hn B α) :=
    cyclicPhaseMeasure_pos_of_isOpen_nonempty hU_open ⟨p, hpD, hp_sync⟩
  obtain ⟨q, ⟨hqD, hq_sync⟩, hq_clean⟩ :
      ∃ q ∈ D ∩ cyclicOpenSyncCore n hn B α,
        0 < q.1.2.1 ∧ ∀ j : ℕ, 0 < Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) ∧
          Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) ∉ frontier B := by
    by_contra! hno
    refine hU_pos.ne' (measure_mono_null
      (t := { q : CyclicDomain n | ¬ (0 < q.1.2.1 ∧
        ∀ j : ℕ, 0 < Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) ∧
          Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) ∉ frontier B) })
      (fun q hq hgood ↦ ?_) (ae_iff.mp (cyclic_phaseMeasure_clean n B hB α)))
    obtain ⟨j, hj⟩ := hno q hq hgood.1
    exact (hgood.2 j).2 (hj (hgood.2 j).1)
  obtain ⟨r, hr, hr_sub⟩ := isOpen_cyclicTopology_iff.mp hU_open q ⟨hqD, hq_sync⟩
  have hqd := mem_cyclicDomain_iff.mp q.2
  let ε := min (r / 2) (1 - q.1.2.2)
  have hε_pos : 0 < ε := lt_min (by positivity) (sub_pos.mpr hqd.2.2.2)
  obtain ⟨t₁, _, hsync⟩ := cyclicBarrierFlow_eventual_sync_core n hn B hB hB_ne hα0 hα q
  have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((t₀ + t₁) / √(1 + α ^ 2))
  obtain ⟨k, _, hk_mem⟩ := origamiEdgeMap_exists_iterate_mem Dynamics.Origami.trivial
    Dynamics.Origami.isConnected_trivial hα0 hα () ()
    (y₀ := Int.fract (q.1.2.2 + ((M₀ + 1 : ℕ) : ℝ) * α)) (u := q.1.2.2) (v := q.1.2.2 + ε)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hqd.2.2.1 (by linarith)
    (by linarith [min_le_right (r / 2) (1 - q.1.2.2)])
  have hid (s : ℕ) (y₀ : ℝ) (hy₀ : y₀ ∈ Ico 0 1) :
      ((origamiEdgeMap Dynamics.Origami.trivial α)^[s] ((), y₀)).2 =
        Int.fract (y₀ + (s : ℝ) * α) := by
    induction s with
    | zero => simp [Int.fract_eq_self.mpr hy₀]
    | succ s ih => rw [Function.iterate_succ_apply', origamiEdgeMap_def, ih, fract_fract_add',
        Nat.cast_add, Nat.cast_one, show y₀ + (↑s + 1) * α = y₀ + ↑s * α + α by ring]
  let m := M₀ + 1 + k
  have hm_y : Int.fract (q.1.2.2 + (m : ℝ) * α) ∈ Ioo q.1.2.2 (q.1.2.2 + ε) := by
    have htriv := hid k (Int.fract (q.1.2.2 + ((M₀ + 1 : ℕ) : ℝ) * α))
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [fract_fract_add', show q.1.2.2 + ((M₀ + 1 : ℕ) : ℝ) * α + (k : ℝ) * α =
      q.1.2.2 + (m : ℝ) * α by push_cast [m]; ring] at htriv
    exact htriv ▸ hk_mem.2
  have hm_gt : t₀ + t₁ < (m : ℝ) * √(1 + α ^ 2) := (div_lt_iff₀ hden).mp (by
    have : (M₀ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : M₀ < m)
    linarith)
  let t : ℝ := (m : ℝ) * √(1 + α ^ 2)
  have ht_nonneg : 0 ≤ t := by positivity
  let qt := cyclicBarrierFlowDom n hn B α t ht_nonneg q
  have htor := toUnitTorus_flowWithHoriz (nSquareTorusRegion n).toOrigami
    (cyclicBarrierEdgeTarget n hn B) (α := α) (p := q.1)
    (h := t / √(1 + α ^ 2)) (div_nonneg ht_nonneg hden.le) ⟨hqd.1, hqd.2.1⟩
  have hdiv : t / √(1 + α ^ 2) = (m : ℝ) := mul_div_cancel_right₀ _ hden.ne'
  have hqt_val : qt.1 = flowWithHoriz (nSquareTorusRegion n).toOrigami
      (cyclicBarrierEdgeTarget n hn B) α (m : ℝ) q.1 := by
    simp only [qt, coe_cyclicBarrierFlowDom, cyclicBarrierFlow_def, flowWithTime_def, hdiv]
  change (Int.fract (flowWithHoriz (nSquareTorusRegion n).toOrigami
      (cyclicBarrierEdgeTarget n hn B) α (t / √(1 + α ^ 2)) q.1).2.1,
      Int.fract (flowWithHoriz (nSquareTorusRegion n).toOrigami
      (cyclicBarrierEdgeTarget n hn B) α (t / √(1 + α ^ 2)) q.1).2.2) = _ at htor
  rw [hdiv, ← hqt_val] at htor
  have hqtd := mem_cyclicDomain_iff.mp qt.2
  have hqx_eq : qt.1.2.1 = q.1.2.1 := by
    have h1 := congrArg Prod.fst htor
    rwa [Int.fract_eq_self.mpr ⟨hqtd.1, hqtd.2.1⟩,
      show q.1.2.1 + (m : ℝ) = q.1.2.1 + ((m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hqd.1, hqd.2.1⟩] at h1
  have hqy_eq : qt.1.2.2 = Int.fract (q.1.2.2 + (m : ℝ) * α) := by
    have h1 := congrArg Prod.snd htor
    rwa [Int.fract_eq_self.mpr ⟨hqtd.2.2.1, hqtd.2.2.2⟩, mul_comm α (m : ℝ)] at h1
  have hqt_sync : qt ∈ cyclicOpenSyncCore n hn B α :=
    ((hsync t (by linarith) ht_nonneg).1 (hqx_eq ▸ hq_clean.1)).1
  let q_star : CyclicDomain n := ⟨(q.1.1, qt.1.2), mem_cyclicDomain_iff.mpr
    ⟨hqtd.1, hqtd.2.1, hqtd.2.2.1, hqtd.2.2.2⟩⟩
  have hqstar_ball : q_star ∈ cyclicSurfaceBall n hn B q r := by
    refine Or.inl ⟨rfl, max_lt ?_ ?_⟩
    · rw [Real.dist_eq, hqx_eq, sub_self, abs_zero]; exact hr
    · rw [Real.dist_eq, hqy_eq, abs_lt]
      have hε_r : ε ≤ r / 2 := min_le_left _ _
      constructor <;> linarith [hm_y.1, hm_y.2]
  have hqstar_mem := hr_sub hqstar_ball
  exact disjoint_left.mp (hdisj t ht_nonneg (by linarith)) hqstar_mem.1
    ⟨q, hqD, cyclicOpenSyncCore_sheet_unique n hn B α hqt_sync hqstar_mem.2 rfl⟩

lemma cyclicPhaseMeasure_univ (n : ℕ) : cyclicPhaseMeasure n univ = n := by
  rw [cyclicPhaseMeasure_apply, Subtype.coe_image_univ, cyclicDomain,
    Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    Fintype.card_coe, card_squares_nSquareTorusRegion, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]

lemma cyclicTransientPart_disjoint {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    Disjoint (cyclicTransientPart n hn B α i) (cyclicTransientPart n hn B α j) := by
  rw [cyclicTransientPart_eq_cyclicSyncFiber, cyclicTransientPart_eq_cyclicSyncFiber]
  refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  have h1 := cyclicSyncFiber_sheet_unique hp₁ hp₂
  rw [pow_σa_nSquareZero hn i hi, pow_σa_nSquareZero hn j hj] at h1
  have hfst : (i : ℤ) = (j : ℤ) := congrArg (fun s : (nSquareTorusRegion n).squares ↦ s.1.1) h1
  exact hij (by omega)

lemma cyclicTransientPart_union_ae_univ {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    (⋃ j ∈ Finset.range n, cyclicTransientPart n hn B α j) =ᵐ[cyclicPhaseMeasure n] univ := by
  classical
  obtain ⟨_, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  filter_upwards [cyclic_phaseMeasure_clean n B hB α] with p ⟨hx_pos, hclean⟩
  obtain ⟨k₀_w, _, hk₀_w⟩ := hN₀_back (p.1.2.2 - α * p.1.2.1)
  have hhit : ∃ k : ℕ, Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ interior B :=
    ⟨k₀_w, hk₀_w⟩
  let k := Nat.find hhit
  let c₀ := (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) p.1.1
  have hc₀_mem := mem_squares_nSquareTorusRegion_iff.mp c₀.2
  let j := c₀.1.1.toNat
  have hj_lt : j < n := by omega
  have hj_eq : ((nSquareTorusRegion n).toOrigami.σa ^ j) (nSquareZero n hn) = c₀ := by
    rw [pow_σa_nSquareZero hn j hj_lt]
    exact Subtype.ext (Prod.ext (by dsimp only [coe_nSquareCell, j]; omega) hc₀_mem.2.2.symm)
  refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩⟩
  rw [cyclicTransientPart_eq_cyclicSyncFiber, hj_eq]
  refine ⟨hx_pos, k, rfl, Nat.find_spec hhit, fun i hik ↦ ⟨(hclean i).1, fun hcl ↦ ?_⟩⟩
  exact (hclean i).2 ⟨hcl, Nat.find_min hhit hik⟩

private lemma cyclicPhaseMeasure_cyclicTransientPart_eq_core (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (α : ℝ) (j : ℕ) :
    cyclicPhaseMeasure n (cyclicTransientPart n hn B α j) =
      cyclicPhaseMeasure n (cyclicOpenSyncCore n hn B α) := by
  have hinj : Function.Injective (cyclicSheetShift n j) := fun a b hab ↦ by
    have h1 := ((nSquareTorusRegion n).toOrigami.σa ^ j).injective
      (congrArg (fun z : CyclicDomain n ↦ z.1.1) hab)
    have h2 : (cyclicSheetShift n j a).1.2 = (cyclicSheetShift n j b).1.2 :=
      congrArg (fun z : CyclicDomain n ↦ z.1.2) hab
    exact Subtype.ext (Prod.ext h1 h2)
  have hpre : cyclicSheetShift n j ⁻¹' cyclicTransientPart n hn B α j =
      cyclicOpenSyncCore n hn B α := Set.preimage_image_eq _ hinj
  have hm : MeasurableSet (cyclicTransientPart n hn B α j) := by
    rw [cyclicTransientPart_eq_cyclicSyncFiber]; exact measurableSet_cyclicSyncFiber n B α _
  rw [← hpre, (cyclicSheetShift_measurePreserving n j).measure_preimage hm.nullMeasurableSet]

lemma cyclicPhaseMeasure_cyclicOpenSyncCore {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    cyclicPhaseMeasure n (cyclicOpenSyncCore n hn B α) = 1 := by
  have hsum : (n : ℝ≥0∞) * cyclicPhaseMeasure n (cyclicOpenSyncCore n hn B α) = (n : ℝ≥0∞) := by
    have hun := measure_congr (cyclicTransientPart_union_ae_univ hn B hB hB_ne hα0 hα)
    rw [cyclicPhaseMeasure_univ, measure_biUnion_finset (fun i hi j hj hij ↦
        cyclicTransientPart_disjoint hn B α (Finset.mem_range.mp hi)
          (Finset.mem_range.mp hj) hij)
      (fun j _ ↦ by
        rw [cyclicTransientPart_eq_cyclicSyncFiber]
        exact measurableSet_cyclicSyncFiber n B α _)] at hun
    simp_rw [cyclicPhaseMeasure_cyclicTransientPart_eq_core] at hun
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hun
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (ENNReal.mul_right_inj hn0 (ENNReal.natCast_ne_top n)).mp (hsum.trans (mul_one _).symm)

lemma cyclicPhaseMeasure_cyclicTransientPart {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (j : ℕ) :
    cyclicPhaseMeasure n (cyclicTransientPart n hn B α j) = 1 :=
  (cyclicPhaseMeasure_cyclicTransientPart_eq_core n hn B α j).trans
    (cyclicPhaseMeasure_cyclicOpenSyncCore hn B hB hB_ne hα0 hα)

private lemma cyclicSheetShift_zero (n : ℕ) (q : CyclicDomain n) : cyclicSheetShift n 0 q = q :=
  Subtype.ext (Prod.ext (by
    change ((nSquareTorusRegion n).toOrigami.σa ^ 0) q.1.1 = q.1.1
    rw [pow_zero, Equiv.Perm.one_apply]) rfl)

lemma cyclicOpenSyncCore_ae_eq_cyclicRecurrentSet {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    cyclicOpenSyncCore n hn B α =ᵐ[cyclicPhaseMeasure n] cyclicRecurrentSet n hn B α := by
  filter_upwards [cyclicTransientPart_union_ae_univ hn B hB hB_ne hα0 hα] with p hp
  have hp' : ∃ j ∈ Finset.range n, p ∈ cyclicTransientPart n hn B α j := by
    simpa [mem_iUnion] using hp
  refine ⟨fun h ↦ cyclicOpenSyncCore_subset_cyclicRecurrentSet n hn B hB hB_ne hα0 hα h,
    fun hrec ↦ ?_⟩
  obtain ⟨j, hj, hpj⟩ := hp'
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · obtain ⟨q, hq, hqp⟩ := hpj
    exact ((cyclicSheetShift_zero n q).symm.trans hqp) ▸ hq
  · exact absurd (cyclicTransientPart_subset_cyclicTransientSet hB.subset_Ico hα0 hjpos
      (Finset.mem_range.mp hj) hpj) hrec

lemma cyclicTransientParts_ae_eq_cyclicTransientSet {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    (⋃ j ∈ Finset.Ico 1 n, cyclicTransientPart n hn B α j) =ᵐ[cyclicPhaseMeasure n]
      cyclicTransientSet n hn B α := by
  filter_upwards [cyclicTransientPart_union_ae_univ hn B hB hB_ne hα0 hα] with p hp
  have hp' : ∃ j ∈ Finset.range n, p ∈ cyclicTransientPart n hn B α j := by
    simpa [mem_iUnion] using hp
  refine ⟨fun hpU ↦ ?_, fun htr ↦ ?_⟩
  · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp hpU
    have hj' := Finset.mem_Ico.mp hj
    exact cyclicTransientPart_subset_cyclicTransientSet hB.subset_Ico hα0 hj'.1 hj'.2 hpj
  · obtain ⟨j, hj, hpj⟩ := hp'
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · obtain ⟨q, hq, hqp⟩ := hpj
      exact (cyclicOpenSyncCore_subset_cyclicRecurrentSet n hn B hB hB_ne hα0 hα
        (((cyclicSheetShift_zero n q).symm.trans hqp) ▸ hq) htr).elim
    · exact mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨hjpos, Finset.mem_range.mp hj⟩, hpj⟩

lemma cyclicPhaseMeasure_cyclicRecurrentSet {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    cyclicPhaseMeasure n (cyclicRecurrentSet n hn B α) = 1 :=
  (measure_congr (cyclicOpenSyncCore_ae_eq_cyclicRecurrentSet hn B hB hB_ne hα0 hα).symm).trans
    (cyclicPhaseMeasure_cyclicOpenSyncCore hn B hB hB_ne hα0 hα)

lemma cyclicPhaseMeasure_cyclicTransientSet {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    cyclicPhaseMeasure n (cyclicTransientSet n hn B α) = (n - 1 : ℕ) := by
  rw [← measure_congr (cyclicTransientParts_ae_eq_cyclicTransientSet hn B hB hB_ne hα0 hα),
    measure_biUnion_finset (fun i hi j hj hij ↦
        cyclicTransientPart_disjoint hn B α (Finset.mem_Ico.mp hi).2
          (Finset.mem_Ico.mp hj).2 hij)
      (fun j _ ↦ by
        rw [cyclicTransientPart_eq_cyclicSyncFiber]
        exact measurableSet_cyclicSyncFiber n B α _)]
  simp_rw [cyclicPhaseMeasure_cyclicTransientPart hn B hB hB_ne hα0 hα]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

/-- Horizontal-seam-glued slope-`α` strip piece on `CyclicDomain n` (via `origamiBackwardStep`). -/
@[expose]
def cyclicSlopeStrip (n : ℕ) (α : ℝ) (c : (nSquareTorusRegion n).squares) (Ix Iy : Set ℝ) :
    Set (CyclicDomain n) :=
  { p | p.1.2.1 ∈ Ix ∧
    (origamiBackwardStep (nSquareTorusRegion n).toOrigami α p.1).1 = c ∧
    (origamiBackwardStep (nSquareTorusRegion n).toOrigami α p.1).2 ∈ Iy }

/-- A set `S ⊆ CyclicDomain n` is (a.e.) a finite union of seam-glued slope-`α` polygons. -/
@[expose]
def IsCyclicSlopePolygonUnion (n : ℕ) (α : ℝ) (S : Set (CyclicDomain n)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → (nSquareTorusRegion n).squares) (Ix Iy : Fin m → Set ℝ),
    (∀ k, (Ix k).OrdConnected ∧ (Iy k).OrdConnected) ∧
    S =ᵐ[cyclicPhaseMeasure n] ⋃ k, cyclicSlopeStrip n α (c k) (Ix k) (Iy k)

private def IsCyclicFinOrdUnion (S : Set ℝ) : Prop :=
  ∃ F : Finset (Set ℝ), (∀ I ∈ F, I.OrdConnected) ∧ S = ⋃ I ∈ F, I

private lemma isCyclicFinOrdUnion_inter {S₁ S₂ : Set ℝ} (h₁ : IsCyclicFinOrdUnion S₁)
    (h₂ : IsCyclicFinOrdUnion S₂) : IsCyclicFinOrdUnion (S₁ ∩ S₂) := by
  classical
  obtain ⟨F₁, hF₁, rfl⟩ := h₁; obtain ⟨F₂, hF₂, rfl⟩ := h₂
  refine ⟨(F₁ ×ˢ F₂).image fun p ↦ p.1 ∩ p.2, fun K hK ↦ ?_, ?_⟩
  · obtain ⟨⟨I, J⟩, hp, rfl⟩ := Finset.mem_image.mp hK
    exact (hF₁ I (Finset.mem_product.mp hp).1).inter (hF₂ J (Finset.mem_product.mp hp).2)
  · ext z; simp only [mem_inter_iff, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    exact ⟨fun ⟨⟨I, hI, hzI⟩, ⟨J, hJ, hzJ⟩⟩ ↦ ⟨I ∩ J, ⟨I, J, ⟨hI, hJ⟩, rfl⟩, hzI, hzJ⟩,
      fun ⟨_, ⟨I, J, ⟨hI, hJ⟩, rfl⟩, hzI, hzJ⟩ ↦ ⟨⟨I, hI, hzI⟩, ⟨J, hJ, hzJ⟩⟩⟩

private lemma isCyclicFinOrdUnion_biInter (k : ℕ) {U : ℕ → Set ℝ}
    (hU : ∀ j, IsCyclicFinOrdUnion (U j)) :
    IsCyclicFinOrdUnion (⋂ j ∈ Finset.range k, U j) := by
  induction k with
  | zero => exact ⟨{univ}, fun _ h ↦ (Finset.mem_singleton.mp h) ▸ ordConnected_univ, by simp⟩
  | succ k ih =>
    have heq : (⋂ j ∈ Finset.range (k + 1), U j) = U k ∩ ⋂ j ∈ Finset.range k, U j := by
      ext z; simp only [mem_iInter, Finset.mem_range, mem_inter_iff]
      exact ⟨fun h ↦ ⟨h k (Nat.lt_succ_self k), fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩,
        fun ⟨hk, h⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h j) fun he ↦ he ▸ hk⟩
    rw [heq]; exact isCyclicFinOrdUnion_inter (hU k) ih

private lemma isCyclicFinOrdUnion_preimage_fract_sub {α : ℝ} (j : ℕ) {U : Set ℝ}
    (hU : IsFiniteIntervalUnion U) :
    IsCyclicFinOrdUnion { z ∈ Icc (-α) 1 | Int.fract (z - (j : ℝ) * α) ∈ U } := by
  classical
  rcases (isFiniteIntervalUnion_def U).mp hU with ⟨m, I, hI, rfl⟩
  let P : Finset (Fin m × ℤ) :=
    Finset.univ ×ˢ Finset.Icc (⌊-α - (j : ℝ) * α⌋ - 1) (⌈1 - (j : ℝ) * α⌉ + 1)
  refine ⟨P.image fun p ↦ Icc (-α) 1 ∩ ((· - ((j : ℝ) * α + (p.2 : ℝ))) ⁻¹' I p.1),
    fun K hK ↦ ?_, ?_⟩
  · obtain ⟨⟨i, k⟩, _, rfl⟩ := Finset.mem_image.mp hK
    exact ordConnected_Icc.inter (ordConnected_preimage_sub_const (hI i).1 _)
  · ext z
    simp only [P, mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, Finset.mem_Icc, true_and, Prod.exists]
    refine ⟨fun ⟨hz, i, hI_mem⟩ ↦ ⟨_, ⟨i, ⌊z - (j : ℝ) * α⌋, ⟨
        Int.le_floor.mpr (by push_cast; linarith [Int.floor_le (-α - (j : ℝ) * α), hz.1]),
        Int.floor_le_iff.mpr (by push_cast; linarith [Int.le_ceil (1 - (j : ℝ) * α), hz.2])⟩,
      rfl⟩, hz, ?_⟩, fun ⟨_, ⟨i, k, _, rfl⟩, hz, hzk⟩ ↦ ?_⟩
    · rwa [mem_preimage, show z - ((j : ℝ) * α + (⌊z - (j : ℝ) * α⌋ : ℝ)) =
        Int.fract (z - (j : ℝ) * α) by rw [Int.fract]; ring]
    · have hfl : ⌊z - (j : ℝ) * α⌋ = k := Int.floor_eq_iff.mpr
        ⟨by linarith [((hI i).2 hzk).1], by linarith [((hI i).2 hzk).2]⟩
      exact ⟨hz, i, (show Int.fract (z - (j : ℝ) * α) = z - ((j : ℝ) * α + (k : ℝ)) by
        rw [Int.fract, hfl]; ring) ▸ hzk⟩

theorem cyclicRecurrentSet_isCyclicSlopePolygonUnion (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    IsCyclicSlopePolygonUnion n α (cyclicRecurrentSet n hn B α) := by
  classical
  obtain ⟨N₀, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  let Bc := Ico (0 : ℝ) 1 \ B
  have hBc : IsFiniteIntervalUnion Bc := (IsFiniteIntervalUnion.single ordConnected_Ico
    Subset.rfl).sdiff hB
  let poly : Set (CyclicDomain n) :=
    ⋃ (k ∈ Finset.range (N₀ + 1)) (c ∈ (Finset.univ : Finset (nSquareTorusRegion n).squares)),
      if (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) c = nSquareZero n hn then
        { p | p.1.1 = c ∧ p.1.2.1 ∈ Ico 0 1 ∧
          Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ B ∧
          ∀ j < k, Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∈ Bc }
      else ∅
  have hcore_ae : cyclicOpenSyncCore n hn B α =ᵐ[cyclicPhaseMeasure n] poly := by
    filter_upwards [cyclic_phaseMeasure_clean n B hB α] with p ⟨hx_pos, hclean⟩
    have hmem (z : ℝ) (hz_fr : z ∉ frontier B) : (z ∈ interior B ↔ z ∈ B) ∧
        (z ∉ closure B ↔ z ∉ B) :=
      ⟨⟨fun h ↦ interior_subset h, fun h ↦ by_contra fun hni ↦ hz_fr ⟨subset_closure h, hni⟩⟩,
       ⟨fun h hb ↦ h (subset_closure hb), fun h hcl ↦ h (by_contra fun hni ↦
         hz_fr ⟨hcl, fun hi ↦ h (interior_subset hi)⟩)⟩⟩
    refine ⟨fun ⟨_, k, hc, hy, hj⟩ ↦ ?_, fun hp ↦ ?_⟩
    · have hk_le : k ≤ N₀ := by
        by_contra hgt
        obtain ⟨j₀, hj₀_le, hj₀_int⟩ := hN₀_back (p.1.2.2 - α * p.1.2.1)
        exact (hj j₀ (hj₀_le.trans_lt (Nat.lt_of_not_ge hgt))).2
          (subset_closure (interior_subset hj₀_int))
      refine mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
        (mem_biUnion (Finset.mem_univ p.1.1) ?_)
      rw [ite_eq_left hc]
      refine ⟨rfl, ⟨hx_pos.le, (mem_cyclicDomain_iff.mp p.2).2.1⟩,
        interior_subset hy, fun j hjk ↦ ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          fun hb ↦ (hj j hjk).2 (subset_closure hb)⟩⟩
    · obtain ⟨k, _, hc_mem⟩ := mem_iUnion₂.mp hp
      obtain ⟨c, _, hc_mem⟩ := mem_iUnion₂.mp hc_mem
      by_cases hc : (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) c = nSquareZero n hn
      · rw [ite_eq_left hc] at hc_mem; rcases hc_mem with ⟨rfl, _, hyB, hjBc⟩
        exact ⟨hx_pos, k, hc, (hmem _ (hclean k).2).1.mpr hyB, fun j hjk ↦
          ⟨(hclean j).1, (hmem _ (hclean j).2).2.mpr (hjBc j hjk).2⟩⟩
      · rw [ite_eq_right hc] at hc_mem; exact hc_mem.elim
  have h_layer_ord (k : ℕ) : IsCyclicFinOrdUnion
      { z ∈ Icc (-α) 1 | Int.fract (z - (k : ℝ) * α) ∈ B ∧
        ∀ j < k, Int.fract (z - (j : ℝ) * α) ∈ Bc } := by
    rw [show { z ∈ Icc (-α) 1 | Int.fract (z - (k : ℝ) * α) ∈ B ∧
        ∀ j < k, Int.fract (z - (j : ℝ) * α) ∈ Bc } =
        { z ∈ Icc (-α) 1 | Int.fract (z - (k : ℝ) * α) ∈ B } ∩
        ⋂ j ∈ Finset.range k, { z ∈ Icc (-α) 1 | Int.fract (z - (j : ℝ) * α) ∈ Bc } from by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range]
      exact ⟨fun ⟨hz, hk, hj⟩ ↦ ⟨⟨hz, hk⟩, fun j hjk ↦ ⟨hz, hj j hjk⟩⟩,
        fun ⟨⟨hz, hk⟩, hj⟩ ↦ ⟨hz, hk, fun j hjk ↦ (hj j hjk).2⟩⟩]
    exact isCyclicFinOrdUnion_inter (isCyclicFinOrdUnion_preimage_fract_sub k hB)
      (isCyclicFinOrdUnion_biInter k fun j ↦ isCyclicFinOrdUnion_preimage_fract_sub j hBc)
  let pieces (k : ℕ) (c₀ : (nSquareTorusRegion n).squares) : Set (CyclicDomain n) :=
    if (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k) c₀ = nSquareZero n hn then
      { p | p.1.1 = c₀ ∧ p.1.2.1 ∈ Ico 0 1 ∧
        Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ B ∧
        ∀ j < k, Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∈ Bc }
    else ∅
  have hpiece_strips (kc : ℕ × (nSquareTorusRegion n).squares) :
      ∃ L : Finset ((nSquareTorusRegion n).squares × Set ℝ × Set ℝ),
        (∀ t ∈ L, t.2.1.OrdConnected ∧ t.2.2.OrdConnected) ∧
        pieces kc.1 kc.2 = ⋃ t ∈ L, cyclicSlopeStrip n α t.1 t.2.1 t.2.2 := by
    by_cases hc : (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ kc.1) kc.2 = nSquareZero n hn
    · obtain ⟨F, hF_ord, hF_eq⟩ := h_layer_ord kc.1
      refine ⟨F.image fun K ↦ (kc.2, Ico 0 1, K), fun t ht ↦ ?_, ?_⟩
      · obtain ⟨K, hKF, rfl⟩ := Finset.mem_image.mp ht; exact ⟨ordConnected_Ico, hF_ord K hKF⟩
      · ext p; simp only [pieces, ite_eq_left hc, mem_ofPred_eq, mem_iUnion, exists_prop,
          Finset.mem_image, cyclicSlopeStrip]
        have hbw : origamiBackwardStep (nSquareTorusRegion n).toOrigami α p.1 =
            (p.1.1, Int.fract (p.1.2.2 - α * p.1.2.1)) := by
          rw [origamiBackwardStep_def, nSquare_σb_pow_inv]
        rw [hbw]
        refine ⟨fun ⟨hpc, hpx, hk_mem, hj_mem⟩ ↦ ?_, fun ⟨_, ⟨K, hKF, rfl⟩, hpx, hpc, hK⟩ ↦ ?_⟩
        · obtain ⟨K, hKF, hK⟩ := mem_iUnion₂.mp (by
            rw [← hF_eq]
            exact ⟨⟨by linarith [Int.fract_nonneg (p.1.2.2 - α * p.1.2.1)],
              (Int.fract_lt_one _).le⟩, by rwa [fract_fract_sub],
              fun j hj ↦ by rw [fract_fract_sub]; exact hj_mem j hj⟩)
          exact ⟨_, ⟨K, hKF, rfl⟩, hpx, hpc, hK⟩
        · have hz : Int.fract (p.1.2.2 - α * p.1.2.1) ∈ ⋃ K ∈ F, K := mem_biUnion hKF hK
          rw [← hF_eq] at hz
          exact ⟨hpc, hpx, by simpa only [fract_fract_sub] using hz.2.1,
            fun j hj ↦ by simpa only [fract_fract_sub] using hz.2.2 j hj⟩
    · refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
      dsimp only [pieces]; rw [ite_eq_right hc]; ext p
      simp only [mem_empty_iff_false, mem_iUnion, Finset.notMem_empty]
      exact ⟨False.elim, fun ⟨_, h, _⟩ ↦ h⟩
  choose L_fn hL_ord hL_eq using hpiece_strips
  let L_all : Finset ((nSquareTorusRegion n).squares × Set ℝ × Set ℝ) :=
    (Finset.range (N₀ + 1) ×ˢ (Finset.univ : Finset (nSquareTorusRegion n).squares)).biUnion L_fn
  let e := L_all.equivFin
  refine ⟨L_all.card, fun i ↦ (e.symm i).1.1, fun i ↦ (e.symm i).1.2.1,
    fun i ↦ (e.symm i).1.2.2, fun i ↦
      hL_ord _ _ (Finset.mem_biUnion.mp (e.symm i).2).choose_spec.2,
    (cyclicOpenSyncCore_ae_eq_cyclicRecurrentSet hn B hB hB_ne hα0 hα).symm.trans
      (hcore_ae.trans (Filter.EventuallyEqSet.of_eq ?_))⟩
  ext p; simp only [poly, mem_iUnion, exists_prop, Finset.mem_range, Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk, c₀, hp⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.mp (by rw [← hL_eq (k, c₀)]; exact hp)
    exact ⟨e ⟨t, Finset.mem_biUnion.mpr ⟨(k, c₀),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_univ _⟩, ht⟩⟩,
      by simpa only [Equiv.symm_apply_apply] using hpt⟩
  · obtain ⟨kc, hkc, ht⟩ := Finset.mem_biUnion.mp (e.symm i).2
    exact ⟨kc.1, Finset.mem_range.mp (Finset.mem_product.mp hkc).1, kc.2,
      by change p ∈ pieces kc.1 kc.2; rw [hL_eq kc]; exact mem_biUnion ht hi⟩

private lemma cyclic_phaseMeasure_fwdClean (n : ℕ) (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) :
    ∀ᵐ p : CyclicDomain n ∂(cyclicPhaseMeasure n),
      ∀ j : ℕ, Int.fract (p.1.2.2 + α * (1 - p.1.2.1) + (j : ℝ) * α) ∉
        insert (0 : ℝ) (frontier B) := by
  have hS_cnt : (insert (0 : ℝ) (frontier B)).Countable := (hB.finite_frontier.insert 0).countable
  have hfr_cnt : (Int.fract ⁻¹' insert (0 : ℝ) (frontier B)).Countable :=
    (hS_cnt.biUnion fun y _ ↦ Set.countable_iUnion fun k : ℤ ↦
      Set.countable_singleton (y + (k : ℝ))).mono fun x hx ↦
        show x ∈ ⋃ y ∈ insert (0 : ℝ) (frontier B), ⋃ k : ℤ, ({y + (k : ℝ)} : Set ℝ) from
          mem_iUnion₂.mpr ⟨Int.fract x, mem_preimage.mp hx,
            mem_iUnion.mpr ⟨⌊x⌋, mem_singleton_iff.mpr (Int.fract_add_floor x).symm⟩⟩
  let bad (j : ℕ) : Set (ℝ × ℝ) :=
    { q | Int.fract (q.2 + α * (1 - q.1) + (j : ℝ) * α) ∈ insert (0 : ℝ) (frontier B) }
  have hbad_m (j : ℕ) : MeasurableSet (bad j) := hS_cnt.measurableSet.preimage
    (measurable_fract.comp
      ((measurable_snd.add ((measurable_const.sub measurable_fst).const_mul α)).add
        measurable_const))
  have hbad_null (j : ℕ) : (volume : Measure (ℝ × ℝ)) (bad j) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (hbad_m j)]
    have hslice (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' bad j) = 0 := by
      rw [show Prod.mk x ⁻¹' bad j = (· + (α * (1 - x) + (j : ℝ) * α)) ⁻¹'
          (Int.fract ⁻¹' insert (0 : ℝ) (frontier B)) from by
        ext y; simp only [bad, mem_preimage, mem_ofPred_eq, add_assoc],
        measure_preimage_add_right, hfr_cnt.measure_zero]
    simp_rw [hslice, lintegral_zero]
  let Good : Set (ℝ × ℝ) := ⋂ j : ℕ, (bad j)ᶜ
  have hGood_m : MeasurableSet Good := MeasurableSet.iInter fun j ↦ (hbad_m j).compl
  have hvol_null : (volume.restrict (Ico 0 1 ×ˢ Ico 0 1)) Goodᶜ = 0 := by
    rw [Measure.restrict_apply hGood_m.compl]
    exact measure_mono_null inter_subset_left
      (by rw [show Goodᶜ = ⋃ j : ℕ, bad j from by simp [Good]]; exact measure_iUnion_null hbad_null)
  have hm_proj : Measurable (fun p : CyclicDomain n ↦ p.1.2) :=
    measurable_snd.comp measurable_subtype_coe
  have hpre : cyclicPhaseMeasure n ((fun p : CyclicDomain n ↦ p.1.2) ⁻¹' Goodᶜ) = 0 := by
    rw [← Measure.map_apply hm_proj hGood_m.compl, cyclic_proj_map_phaseMeasure n, smul_apply,
      smul_eq_mul, hvol_null, mul_zero]
  have hae : ∀ᵐ p : CyclicDomain n ∂(cyclicPhaseMeasure n), p.1.2 ∈ Good := by
    rw [ae_iff]; exact hpre
  filter_upwards [hae] with p hp j
  have hmem := (mem_iInter.mp hp j : p.1.2 ∈ (bad j)ᶜ)
  exact hmem

lemma mem_cyclicRecurrentSet_of_forall_ball {n : ℕ} {hn : 1 ≤ n} {B : Set ℝ}
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {q : CyclicDomain n}
    (hq : ∀ r > 0, ∃ q' ∈ cyclicSurfaceBall n hn B q r, q' ∈ cyclicOpenSyncCore n hn B α) :
    q ∈ cyclicRecurrentSet n hn B α := by
  by_contra hwand
  rw [mem_cyclicRecurrentSet_iff, not_not] at hwand
  obtain ⟨D, hD_open, hqD, t₀, ht₀, hdisj⟩ := hwand
  obtain ⟨r, hr, hball⟩ := isOpen_cyclicTopology_iff.mp hD_open q hqD
  obtain ⟨q', hq'_ball, hq'_sync⟩ := hq r hr
  exact cyclicOpenSyncCore_subset_cyclicRecurrentSet n hn B hB hB_ne hα0 hα hq'_sync
    ⟨D, hD_open, hball hq'_ball, t₀, ht₀, hdisj⟩

theorem cyclicRecurrentSet_mapsTo_ae (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    ∀ᵐ p : CyclicDomain n ∂(cyclicPhaseMeasure n),
      p ∈ cyclicRecurrentSet n hn B α →
        ∀ t : ℝ, ∀ ht : 0 ≤ t,
          cyclicBarrierFlowDom n hn B α t ht p ∈ cyclicRecurrentSet n hn B α := by
  classical
  filter_upwards [cyclicOpenSyncCore_ae_eq_cyclicRecurrentSet hn B hB hB_ne hα0 hα,
    cyclic_phaseMeasure_fwdClean n B hB α] with p hp_ae hp_clean hp_rec t ht
  have hp : p ∈ cyclicOpenSyncCore n hn B α := hp_ae.mpr hp_rec
  have hq_sync_of_pos : ∀ s : ℝ, ∀ hs : 0 ≤ s,
      0 < (cyclicBarrierFlowDom n hn B α s hs p).1.2.1 →
      cyclicBarrierFlowDom n hn B α s hs p ∈ cyclicOpenSyncCore n hn B α := by
    intro s hs hqx_pos
    let q := cyclicBarrierFlowDom n hn B α s hs p; let h := s / √(1 + α ^ 2)
    have hq_eq : q.1 = flowWithHoriz (nSquareTorusRegion n).toOrigami
        (cyclicBarrierEdgeTarget n hn B) α h p.1 := rfl
    by_cases hlt : p.1.2.1 + h < 1
    · have hq' : q.1 = (p.1.1, p.1.2.1 + h, Int.fract (p.1.2.2 + α * h)) := by
        rw [hq_eq, flowWithHoriz_def, ite_eq_left hlt, nSquare_σb_pow]
      rcases hp with ⟨_, kp, hck, hyk, hjk⟩
      have hsub (j : ℕ) : Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) =
          Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) := by
        rw [hq']; dsimp only; rw [sub_sub, fract_fract_sub]; congr 1; ring
      exact ⟨hqx_pos, kp, by rw [hq']; exact hck, by rw [hsub]; exact hyk, fun j hj ↦ by
        rw [hsub]; exact hjk j hj⟩
    · let y₁_tot := p.1.2.2 + α * (1 - p.1.2.1)
      let startEdge : (nSquareTorusRegion n).squares × ℝ :=
        (cyclicBarrierEdgeTarget n hn B p.1.1 (Int.fract y₁_tot), Int.fract y₁_tot)
      let m := ⌊p.1.2.1 + h⌋.toNat - 1
      let after := (cyclicBarrierEdgeMap n hn B α)^[m] startEdge
      have hq' : q.1 = (after.1, Int.fract (p.1.2.1 + h),
          Int.fract (after.2 + α * Int.fract (p.1.2.1 + h))) := by
        rw [hq_eq, flowWithHoriz_def, ite_eq_right hlt]; dsimp only
        rw [nSquare_σb_pow, nSquare_σb_pow]; rfl
      have hy_edge := cyclicBarrier_edgeMap_iterate_snd hn B α y₁_tot startEdge.1
      have hq_fr (j : ℕ) : Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) =
          Int.fract (y₁_tot + ((m : ℤ) - j : ℝ) * α) := by
        rw [hq']; dsimp only
        rw [sub_sub, fract_fract_sub, show after.2 + α * Int.fract (p.1.2.1 + h) -
            (α * Int.fract (p.1.2.1 + h) + (j : ℝ) * α) = after.2 - (j : ℝ) * α by ring]
        change Int.fract (((cyclicBarrierEdgeMap n hn B α)^[m] startEdge).2 - (j : ℝ) * α) = _
        rw [hy_edge m, fract_fract_sub]; congr 1; push_cast; ring
      have hq_fr_nat {j : ℕ} (hjm : j ≤ m) :
          Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) =
            Int.fract (y₁_tot + ((m - j : ℕ) : ℝ) * α) := by
        rw [hq_fr, Nat.cast_sub hjm, Int.cast_natCast]
      by_cases hhit : ∃ r ≤ m, Int.fract (y₁_tot + ((m - r : ℕ) : ℝ) * α) ∈ B
      · let r₀ := Nat.find hhit; have hr₀ := Nat.find_spec hhit
        have hnot_fr (j : ℕ) : Int.fract (y₁_tot + ((m - j : ℕ) : ℝ) * α) ∉
            insert (0 : ℝ) (frontier B) := hp_clean (m - j)
        have hr₀_int : Int.fract (y₁_tot + ((m - r₀ : ℕ) : ℝ) * α) ∈ interior B :=
          by_contra fun hni ↦ hnot_fr r₀ (Or.inr ⟨subset_closure hr₀.2, hni⟩)
        have hqc : q.1.1 = ((nSquareTorusRegion n).toOrigami.σa ^ r₀) (nSquareZero n hn) := by
          rw [hq']
          exact cyclicBarrier_afterSteps_sync hn B α y₁_tot p.1.1 hr₀.1 hr₀.2
            fun j hj hm ↦ Nat.find_min hhit hj ⟨(Nat.le_of_lt hj).trans hr₀.1, hm⟩
        refine ⟨hqx_pos, r₀, by rw [hqc, nSquare_inv_pow_eq_iff],
          (hq_fr_nat hr₀.1).symm ▸ hr₀_int, fun j hjr₀ ↦ ?_⟩
        rw [hq_fr_nat (hjr₀.le.trans hr₀.1)]
        have hnb := hnot_fr j; rw [mem_insert_iff, not_or] at hnb
        exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnb.1), fun hcl ↦ hnb.2
          ⟨hcl, fun hi ↦ Nat.find_min hhit hjr₀ ⟨hjr₀.le.trans hr₀.1, interior_subset hi⟩⟩⟩
      · push Not at hhit
        have hqc : q.1.1 = ((nSquareTorusRegion n).toOrigami.σa ^ (m + 1)) p.1.1 := by
          rw [hq']; exact cyclicBarrier_afterSteps_miss hn B α y₁_tot p.1.1 m hhit
        rcases hp with ⟨_, kp, hck, hyk, hjk⟩
        have hshift (r : ℕ) :
            Int.fract (q.1.2.2 - α * q.1.2.1 - ((m + 1 + r : ℕ) : ℝ) * α) =
              Int.fract (p.1.2.2 - α * p.1.2.1 - (r : ℝ) * α) := by
          rw [hq_fr]; congr 1; push_cast; dsimp only [y₁_tot]; ring
        refine ⟨hqx_pos, m + 1 + kp, ?_, by rw [hshift]; exact hyk, fun j hjl ↦ ?_⟩
        · rw [hqc, add_comm (m + 1) kp, pow_add, Equiv.Perm.mul_apply, perm_inv_pow_mul_pow, hck]
        · by_cases hjm : j ≤ m
          · rw [hq_fr_nat hjm]
            have hnb := hp_clean (m - j); rw [mem_insert_iff, not_or] at hnb
            exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnb.1),
              fun hcl ↦ hnb.2 ⟨hcl, fun hi ↦ hhit j hjm (interior_subset hi)⟩⟩
          · obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = m + 1 + r := ⟨j - (m + 1), by omega⟩
            rw [hshift]; exact hjk r (by omega)
  let q := cyclicBarrierFlowDom n hn B α t ht p
  by_cases hqx_pos : 0 < q.1.2.1
  · exact cyclicOpenSyncCore_subset_cyclicRecurrentSet n hn B hB hB_ne hα0 hα
      (hq_sync_of_pos t ht hqx_pos)
  · have hq_dom := mem_cyclicDomain_iff.mp q.2
    have hqx_zero : q.1.2.1 = 0 := le_antisymm (not_lt.mp hqx_pos) hq_dom.1
    refine mem_cyclicRecurrentSet_of_forall_ball hB hB_ne hα0 hα fun r hr ↦ ?_
    have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨δ, hδ_pos, hδ_lt1, hδ_y, hball⟩ := cyclic_push_off_seam n hn B hα0 q hqx_zero hr
    let dt := δ * √(1 + α ^ 2); have hdt_pos : 0 < dt := mul_pos hδ_pos hden
    let q' := cyclicBarrierFlowDom n hn B α (t + dt) (by positivity) p
    have hq'_eq : q'.1 = (q.1.1, δ, q.1.2.2 + α * δ) := by
      have hsem : cyclicBarrierFlow n hn B α (t + dt) p.1 =
          cyclicBarrierFlow n hn B α dt q.1 := by
        have hp_dom := mem_cyclicDomain_iff.mp p.2
        have hadd : t / √(1 + α ^ 2) + dt / √(1 + α ^ 2) = (t + dt) / √(1 + α ^ 2) := by ring
        change flowWithHoriz _ _ α ((t + dt) / √(1 + α ^ 2)) p.1 =
          flowWithHoriz _ _ α (dt / √(1 + α ^ 2))
            (flowWithHoriz _ _ α (t / √(1 + α ^ 2)) p.1)
        rw [← hadd, flowWithHoriz_add _ _ hα0.le (div_nonneg ht hden.le)
          (div_nonneg hdt_pos.le hden.le) ⟨hp_dom.1, hp_dom.2.1⟩ ⟨hp_dom.2.2.1, hp_dom.2.2.2⟩]
      rw [coe_cyclicBarrierFlowDom, hsem, cyclicBarrierFlow_def, flowWithTime_def,
        show dt / √(1 + α ^ 2) = δ by dsimp only [dt]; exact mul_div_cancel_right₀ _ hden.ne',
        flowWithHoriz_def, ite_eq_left (by linarith [hqx_zero, hδ_lt1]), nSquare_σb_pow,
        hqx_zero, zero_add,
        Int.fract_eq_self.mpr ⟨add_nonneg hq_dom.2.2.1 (mul_nonneg hα0.le hδ_pos.le), by linarith⟩]
    have hq'_ball : q' ∈ cyclicSurfaceBall n hn B q r := by
      have hsub : q' = ⟨(q.1.1, δ, q.1.2.2 + α * δ),
          mem_cyclicDomain_iff.mpr ⟨hδ_pos.le, hδ_lt1,
            add_nonneg hq_dom.2.2.1 (mul_nonneg hα0.le hδ_pos.le), by linarith⟩⟩ :=
        Subtype.ext hq'_eq
      rwa [hsub]
    exact ⟨q', hq'_ball, hq_sync_of_pos (t + dt) (by positivity) (by rw [hq'_eq]; exact hδ_pos)⟩

end CyclicBarrierTorus

end Papers.arxiv_2404_00078
