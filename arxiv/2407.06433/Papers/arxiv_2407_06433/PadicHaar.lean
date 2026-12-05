module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.Electrostatics
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.RingHoms
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Regular $q$-ary Recursions and $p$-adic Haar Measure Isomorphism

Formalizes the regular $q$-ary partition functions $Z_q(N, \beta)$ and $Z_q(t, \beta)$, subtree
invariance, the partition recursion (`randomtree.tex:173`), the $q$-power identity
(`randomtree.tex:179–180`), the Erratum 2 witness (`randomtree.tex:184`) together with the sharp
quadratic recursion (`randomtree.tex:357`), and the homeomorphic isometry and Haar measure
isomorphism $(\mathcal{T}, \delta, \mu) \cong (\mathbb{Z}_p, |\cdot|_p, d x)$
(`randomtree.tex:130, 278–283, 353`).

## Main declarations

- `Papers.arxiv_2407_06433.regCanonicalPartition`,
  `Papers.arxiv_2407_06433.regGrandCanonicalPartition`: regular $q$-ary canonical and grand
  canonical partition functions.
- `Papers.arxiv_2407_06433.regCanonicalPartition_rec`: regular $q$-ary partition recursion
  (`randomtree.tex:173`).
- `Papers.arxiv_2407_06433.regZSeries_eq_rescale_pow`,
  `Papers.arxiv_2407_06433.regGrandCanonicalPartition_eq_pow`: the $q$-power identity in
  `PowerSeries ℝ` and over `ℝ` (`randomtree.tex:179–180`).
- `Papers.arxiv_2407_06433.erratum2_regular_quadratic_rec_ne_zero`,
  `Papers.arxiv_2407_06433.regCanonicalPartition_quadratic_rec`: counterexample witness to the
  omitted $-n$ exponent at `randomtree.tex:184` and proof of the sharp quadratic recursion
  (`randomtree.tex:357`).
- `Papers.arxiv_2407_06433.padicChainEquiv`,
  `Papers.arxiv_2407_06433.treeDist_padicChainEquiv`: canonical homeomorphic isometry
  $(\mathbb{Z}_p, |\cdot|_p) \cong (\mathcal{T}, \delta)$.
- `Papers.arxiv_2407_06433.padicHaarMeasure`,
  `Papers.arxiv_2407_06433.inheritanceMeasure_map_padicChainEquiv`,
  `Papers.arxiv_2407_06433.regCanonicalPartition_eq_padic_integral`: identification of the
  inheritance measure with Haar probability measure on $\mathbb{Z}_p$ and the $p$-adic integral
  formula for $Z_p(N, \beta)$.

## Source correspondence

Corresponds to `randomtree.tex`, Section 2 (line 130),
Section 3.1 (lines 165–186), Section 4 Example (lines 278–283), and Section 5 Example
(lines 353, 357).

## Formalization Notes

At `randomtree.tex:184`, the displayed quadratic recursion omits `- n` in the exponent of `q`,
writing `q^{-\beta \binom{n}{2}}` instead of `q^{-\beta \binom{n}{2} - n}` (cf. line 357).
See `erratum2_regular_quadratic_rec_ne_zero` and `regCanonicalPartition_quadratic_rec`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal Nat PowerSeries

namespace Papers.arxiv_2407_06433

/-! ### 1. Regular $q$-ary partition functions and subtree invariance -/

section RegularPartition

/-- Canonical partition function $Z_q(N, \beta)$ on the infinite regular $q$-ary tree
(`randomtree.tex:169`). -/
def regCanonicalPartition (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (β : ℝ) : ℝ :=
  canonicalPartition (isTree_aliveTreeGraph (regularTreeConfig q))
    (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q hq) N β

theorem regCanonicalPartition_def (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (β : ℝ) :
    regCanonicalPartition q hq N β =
      canonicalPartition (isTree_aliveTreeGraph (regularTreeConfig q))
        (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q hq) N β := by rfl

@[simp] theorem regCanonicalPartition_zero (q : ℕ) (hq : 1 ≤ q) (β : ℝ) :
    regCanonicalPartition q hq 0 β = 1 := by
  rw [regCanonicalPartition_def, canonicalPartition_zero]

@[simp] theorem regCanonicalPartition_one (q : ℕ) (hq : 1 ≤ q) (β : ℝ) :
    regCanonicalPartition q hq 1 β = 1 := by
  rw [regCanonicalPartition_def, canonicalPartition_one]

@[simp] theorem regCanonicalPartition_beta_zero (q : ℕ) (hq : 1 ≤ q) (N : ℕ) :
    regCanonicalPartition q hq N 0 = (N ! : ℝ)⁻¹ := by
  rw [regCanonicalPartition_def, canonicalPartition_beta_zero]

theorem regCanonicalPartition_nonneg (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (β : ℝ) :
    0 ≤ regCanonicalPartition q hq N β := by
  rw [regCanonicalPartition_def]; exact canonicalPartition_nonneg _ _ _ N β

theorem regCanonicalPartition_le_inv_factorial (q : ℕ) (hq : 1 ≤ q) (N : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) : regCanonicalPartition q hq N β ≤ (N ! : ℝ)⁻¹ := by
  rw [regCanonicalPartition_def]; exact canonicalPartition_le_inv_factorial _ _ _ N hβ

theorem regCanonicalPartition_pos (q : ℕ) (hq : 1 ≤ q) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 < regCanonicalPartition q hq N β := by
  rw [regCanonicalPartition_def]; exact canonicalPartition_pos _ _ _ N hβ

/-- Grand canonical partition function $Z_q(t, \beta) = \sum_{N=0}^\infty Z_q(N, \beta) t^N$
on the infinite regular $q$-ary tree (`randomtree.tex:169`). -/
def regGrandCanonicalPartition (q : ℕ) (hq : 1 ≤ q) (t β : ℝ) : ℝ :=
  grandCanonicalPartition (isTree_aliveTreeGraph (regularTreeConfig q))
    (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q hq) t β

theorem regGrandCanonicalPartition_def (q : ℕ) (hq : 1 ≤ q) (t β : ℝ) :
    regGrandCanonicalPartition q hq t β =
      grandCanonicalPartition (isTree_aliveTreeGraph (regularTreeConfig q))
        (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q hq) t β := by rfl

theorem regGrandCanonicalPartition_eq_tsum (q : ℕ) (hq : 1 ≤ q) (t β : ℝ) :
    regGrandCanonicalPartition q hq t β = ∑' N : ℕ, regCanonicalPartition q hq N β * t ^ N := by
  rw [regGrandCanonicalPartition_def, grandCanonicalPartition_def]
  simp_rw [regCanonicalPartition_def]

theorem summable_regCanonicalPartition_mul_pow (q : ℕ) (hq : 1 ≤ q) (t : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) : Summable fun N : ℕ ↦ regCanonicalPartition q hq N β * t ^ N :=
  summable_canonicalPartition_mul_pow _ _ _ t hβ

@[simp] theorem regGrandCanonicalPartition_beta_zero (q : ℕ) (hq : 1 ≤ q) (t : ℝ) :
    regGrandCanonicalPartition q hq t 0 = Real.exp t := by
  rw [regGrandCanonicalPartition_def, grandCanonicalPartition_beta_zero]

section RootedIsoInvariance

private lemma iso_isChild_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (o₁ : V₁) (o₂ : V₂)
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) {u v : V₁} :
    hG₂.IsChild o₂ (e u) (e v) ↔ hG₁.IsChild o₁ u v := by
  rw [hG₂.isChild_iff_adj_and_dist_eq, hG₁.isChild_iff_adj_and_dist_eq, ← he,
    e.map_adj_iff, e.dist_eq, e.dist_eq]

private lemma iso_isAncestor_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (o₁ : V₁) (o₂ : V₂)
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) {u v : V₁} :
    hG₂.IsAncestor o₂ (e u) (e v) ↔ hG₁.IsAncestor o₁ u v := by
  rw [hG₂.isAncestor_iff_dist_add_dist_eq, hG₁.isAncestor_iff_dist_add_dist_eq, ← he,
    e.dist_eq, e.dist_eq, e.dist_eq]

private def chainIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {o₁ : V₁} {o₂ : V₂}
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) :
    DescendantChain hG₁ o₁ ≃ DescendantChain hG₂ o₂ where
  toFun c :=
    { vert := fun n ↦ e (c.vert n)
      vert_zero := by rw [c.vert_zero, he]
      isChild_succ := fun n ↦ (iso_isChild_iff hG₁ hG₂ o₁ o₂ e he).mpr (c.isChild_succ n) }
  invFun d :=
    { vert := fun n ↦ e.symm (d.vert n)
      vert_zero := by rw [d.vert_zero, ← he, e.symm_apply_apply]
      isChild_succ := fun n ↦ by
        have h : hG₂.IsChild o₂ (e (e.symm (d.vert n))) (e (e.symm (d.vert (n + 1)))) := by
          simpa using d.isChild_succ n
        exact (iso_isChild_iff hG₁ hG₂ o₁ o₂ e he).mp h }
  left_inv c := by ext n; simp
  right_inv d := by ext n; simp

private lemma mem_sectorCylinder_chainIso_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {o₁ : V₁} {o₂ : V₂}
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) (c : DescendantChain hG₁ o₁) (w : V₂) :
    chainIso hG₁ hG₂ e he c ∈ sectorCylinder hG₂ o₂ w ↔
      c ∈ sectorCylinder hG₁ o₁ (e.symm w) := by
  simp only [mem_sectorCylinder_iff, DescendantChain.appearsIn_def, chainIso, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← hn, e.symm_apply_apply]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn, e.apply_symm_apply]⟩

private lemma continuous_chainIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {o₁ : V₁} {o₂ : V₂}
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) : Continuous (chainIso hG₁ hG₂ e he) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro s ⟨w, rfl⟩
  rw [show chainIso hG₁ hG₂ e he ⁻¹' sectorCylinder hG₂ o₂ w =
      sectorCylinder hG₁ o₁ (e.symm w) from
    Set.ext fun c ↦ mem_sectorCylinder_chainIso_iff hG₁ hG₂ e he c w]
  exact isOpen_sectorCylinder hG₁ o₁ (e.symm w)

private lemma childrenFinset_card_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (o₁ : V₁) (o₂ : V₂)
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) (a : V₁) :
    (hG₁.childrenFinset o₁ a).card = (hG₂.childrenFinset o₂ (e a)).card := by
  classical
  refine Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ (IsTree.mem_childrenFinset_iff _).mpr <|
      (iso_isChild_iff hG₁ hG₂ o₁ o₂ e he).mpr ((IsTree.mem_childrenFinset_iff _).mp hx))
    (fun _ _ _ _ h ↦ e.injective h)
    fun y hy ↦ ⟨e.symm y, (IsTree.mem_childrenFinset_iff _).mpr <|
      (iso_isChild_iff hG₁ hG₂ o₁ o₂ e he).mp
        (by simpa using (IsTree.mem_childrenFinset_iff _).mp hy), e.apply_symm_apply y⟩

private lemma inheritanceMeasure_map_chainIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (o₁ : V₁) (o₂ : V₂)
    (hne₁ : ∀ v : V₁, (hG₁.children o₁ v).Nonempty)
    (hne₂ : ∀ v : V₂, (hG₂.children o₂ v).Nonempty)
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) :
    (inheritanceMeasure hG₁ o₁ hne₁).map (chainIso hG₁ hG₂ e he) =
      inheritanceMeasure hG₂ o₂ hne₂ := by
  classical
  have hmeas : Measurable (chainIso hG₁ hG₂ e he) :=
    (continuous_chainIso hG₁ hG₂ e he).measurable
  have : IsProbabilityMeasure
      ((inheritanceMeasure hG₁ o₁ hne₁).map (chainIso hG₁ hG₂ e he)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine inheritanceMeasure_eq_of_cylinder hG₂ o₂ hne₂ _ fun w ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_sectorCylinder hG₂ o₂ w),
    show chainIso hG₁ hG₂ e he ⁻¹' sectorCylinder hG₂ o₂ w =
        sectorCylinder hG₁ o₁ (e.symm w) from
      Set.ext fun c ↦ mem_sectorCylinder_chainIso_iff hG₁ hG₂ e he c w,
    inheritanceMeasure_sectorCylinder, inheritanceMeasure_sectorCylinder]
  refine Finset.prod_bij (fun a _ ↦ e a) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    fun a _ ↦ by rw [childrenFinset_card_iso hG₁ hG₂ o₁ o₂ e he a]
  · intro a ha
    rw [mem_strictAncestorFinset_iff] at ha ⊢
    exact ⟨e.apply_symm_apply w ▸ (iso_isAncestor_iff hG₁ hG₂ o₁ o₂ e he).mpr ha.1,
      fun heq ↦ ha.2 (e.injective (heq.trans (e.apply_symm_apply w).symm))⟩
  · intro b hb
    rw [mem_strictAncestorFinset_iff] at hb
    refine ⟨e.symm b, (mem_strictAncestorFinset_iff _ _).mpr ⟨?_, fun h ↦
        hb.2 (e.symm.injective h)⟩, e.apply_symm_apply b⟩
    refine (iso_isAncestor_iff hG₁ hG₂ o₁ o₂ e he).mp ?_
    rw [e.apply_symm_apply b, e.apply_symm_apply w]; exact hb.1

private lemma treeDist_chainIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (o₁ : V₁) (o₂ : V₂)
    (hne₁ : ∀ v : V₁, (hG₁.children o₁ v).Nonempty)
    (hne₂ : ∀ v : V₂, (hG₂.children o₂ v).Nonempty)
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) (c₁ c₂ : DescendantChain hG₁ o₁) :
    treeDist hG₂ o₂ hne₂ (chainIso hG₁ hG₂ e he c₁) (chainIso hG₁ hG₂ e he c₂) =
      treeDist hG₁ o₁ hne₁ c₁ c₂ := by
  have hmap := inheritanceMeasure_map_chainIso hG₁ hG₂ o₁ o₂ hne₁ hne₂ e he
  have hmeas : Measurable (chainIso hG₁ hG₂ e he) :=
    (continuous_chainIso hG₁ hG₂ e he).measurable
  have hpre (w : V₂) : chainIso hG₁ hG₂ e he ⁻¹' sectorCylinder hG₂ o₂ w =
      sectorCylinder hG₁ o₁ (e.symm w) :=
    Set.ext fun c ↦ mem_sectorCylinder_chainIso_iff _ _ _ _ c w
  have hr (w : V₂) : (inheritanceMeasure hG₂ o₂ hne₂).real (sectorCylinder hG₂ o₂ w) =
      (inheritanceMeasure hG₁ o₁ hne₁).real (sectorCylinder hG₁ o₁ (e.symm w)) := by
    rw [← hmap, Measure.real, Measure.real,
      Measure.map_apply hmeas (measurableSet_sectorCylinder hG₂ o₂ w), hpre]
  rw [treeDist_def, treeDist_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨w, h1, h2, h⟩ ↦ ⟨e.symm w, (mem_sectorCylinder_chainIso_iff _ _ _ _ _ _).mp h1,
      (mem_sectorCylinder_chainIso_iff _ _ _ _ _ _).mp h2, h.trans (hr w)⟩,
    fun ⟨v, h1, h2, h⟩ ↦ ⟨e v,
      (mem_sectorCylinder_chainIso_iff _ _ _ _ _ _).mpr (by simpa using h1),
      (mem_sectorCylinder_chainIso_iff _ _ _ _ _ _).mpr (by simpa using h2),
      h.trans (by rw [hr (e v), e.symm_apply_apply])⟩⟩

private lemma canonicalPartition_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (o₁ : V₁) (o₂ : V₂)
    (hne₁ : ∀ v : V₁, (hG₁.children o₁ v).Nonempty)
    (hne₂ : ∀ v : V₂, (hG₂.children o₂ v).Nonempty)
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) (N : ℕ) (β : ℝ) :
    canonicalPartition hG₂ o₂ hne₂ N β = canonicalPartition hG₁ o₁ hne₁ N β := by
  have hmeas : Measurable (chainIso hG₁ hG₂ e he) :=
    (continuous_chainIso hG₁ hG₂ e he).measurable
  have hmap_meas : Measurable (fun (f : Fin N → DescendantChain hG₁ o₁) i ↦
      chainIso hG₁ hG₂ e he (f i)) :=
    Measurable.of_eval fun i ↦ hmeas.comp (measurable_pi_apply i)
  have hmap : Measure.pi (fun _ : Fin N ↦ inheritanceMeasure hG₂ o₂ hne₂) =
      (Measure.pi (fun _ : Fin N ↦ inheritanceMeasure hG₁ o₁ hne₁)).map
        (fun f i ↦ chainIso hG₁ hG₂ e he (f i)) := by
    rw [Measure.pi_map_pi fun _ ↦ hmeas.aemeasurable,
      inheritanceMeasure_map_chainIso hG₁ hG₂ o₁ o₂ hne₁ hne₂ e he]
  rw [canonicalPartition_def, canonicalPartition_def, hmap, integral_map hmap_meas.aemeasurable
    (measurable_boltzmannKernel (measurable_treeDist hG₂ o₂ hne₂) β).aestronglyMeasurable]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun f ↦ Finset.prod_congr rfl fun p _ ↦ ?_)
  rw [treeDist_chainIso hG₁ hG₂ o₁ o₂ hne₁ hne₂ e he (f p.2) (f p.1)]

private lemma isAncestor_aliveTreeGraph_iff_prefix {ω : List ℕ → ℕ}
    {v w : ulamHarrisAliveSet ω} :
    (isTree_aliveTreeGraph ω).IsAncestor (aliveRoot ω) v w ↔ v.1 <+: w.1 := by
  constructor
  · intro hanc
    suffices ∀ n : ℕ, (aliveTreeGraph ω).dist v w = n → v.1 <+: w.1 from this _ rfl
    intro n; induction n generalizing w with
    | zero =>
      intro hn; obtain rfl := (isTree_aliveTreeGraph ω).connected.dist_eq_zero_iff.mp hn
      exact List.prefix_refl _
    | succ n ih =>
      intro hn
      have hne : w ≠ v := by rintro rfl; simp at hn
      have hw0 : w ≠ aliveRoot ω := fun h ↦ hne
        (((isTree_aliveTreeGraph ω).isAncestor_root_iff.mp (h ▸ hanc)).symm)
      let p := (isTree_aliveTreeGraph ω).treeParent (aliveRoot ω) w
      have hchild := (isTree_aliveTreeGraph ω).isChild_treeParent hw0
      have hp_anc : (isTree_aliveTreeGraph ω).IsAncestor (aliveRoot ω) v p :=
        ((isTree_aliveTreeGraph ω).isAncestor_iff_eq_or_isAncestor_treeParent hw0).mp hanc
          |>.resolve_left (fun h ↦ hne h.symm)
      have hvw := (isTree_aliveTreeGraph ω).isAncestor_iff_dist_add_dist_eq.mp hanc
      have hvp := (isTree_aliveTreeGraph ω).isAncestor_iff_dist_add_dist_eq.mp hp_anc
      have hpw : (aliveTreeGraph ω).dist (aliveRoot ω) p + 1 =
          (aliveTreeGraph ω).dist (aliveRoot ω) w := by
        simpa [vertexLength_def] using hchild.vertexLength_eq.symm
      obtain ⟨i, _, hi⟩ := (ulamHarris_isChild_iff ω p w).mp hchild
      exact (ih hp_anc (by omega)).trans ⟨[i], hi.symm⟩
  · rintro ⟨u, hu⟩
    have hu_alive := (mem_ulamHarrisAliveSet_append_iff.mp (hu ▸ w.2)).2
    let q : (aliveTreeGraph ω).Walk v w :=
      ((aliveRootWalk (ulamHarrisShift v.1 ω) ⟨u, hu_alive⟩).map
        (subtreeAliveEmb (ω := ω) v.2).toHom).copy
        (subtreeAliveEmb_root v.2) (Subtype.ext (by simp [hu]))
    have hwalk : (aliveTreeGraph ω).dist v w ≤ u.length :=
      (by simp [q] : q.length = u.length) ▸ SimpleGraph.dist_le q
    have htri := (isTree_aliveTreeGraph ω).connected.dist_triangle (u := aliveRoot ω)
      (v := v) (w := w)
    have hv_d := dist_aliveRoot ω v
    have hw_d : (aliveTreeGraph ω).dist (aliveRoot ω) w = v.1.length + u.length := by
      rw [dist_aliveRoot, ← hu, List.length_append]
    exact (isTree_aliveTreeGraph ω).isAncestor_iff_dist_add_dist_eq.mpr (by omega)

private lemma ulamHarrisShift_regularTreeConfig (q : ℕ) (v : List ℕ) :
    ulamHarrisShift v (regularTreeConfig q) = regularTreeConfig q := by
  rw [ulamHarrisShift_def]; rfl

private def regularSubtreeIso (q : ℕ) (v : ulamHarrisAliveSet (regularTreeConfig q)) :
    aliveTreeGraph (regularTreeConfig q) ≃g
      subtreeGraph (isTree_aliveTreeGraph (regularTreeConfig q))
        (aliveRoot (regularTreeConfig q)) v where
  toFun u :=
    ⟨⟨v.1 ++ u.1, mem_ulamHarrisAliveSet_append_iff.mpr
        ⟨v.2, by rw [ulamHarrisShift_regularTreeConfig]; exact u.2⟩⟩,
      (isTree_aliveTreeGraph (regularTreeConfig q)).mem_sector_iff.mpr
        (isAncestor_aliveTreeGraph_iff_prefix.mpr ⟨u.1, rfl⟩)⟩
  invFun w :=
    ⟨w.1.1.drop v.1.length, by
      obtain ⟨u, hu⟩ := isAncestor_aliveTreeGraph_iff_prefix.mp
        ((isTree_aliveTreeGraph (regularTreeConfig q)).mem_sector_iff.mp w.2)
      rw [show w.1.1.drop v.1.length = u from by rw [← hu, List.drop_left]]
      have h := (mem_ulamHarrisAliveSet_append_iff.mp (hu ▸ w.1.2)).2
      rwa [ulamHarrisShift_regularTreeConfig] at h⟩
  left_inv u := by ext; simp
  right_inv w := by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨u, hu⟩ := isAncestor_aliveTreeGraph_iff_prefix.mp
      ((isTree_aliveTreeGraph (regularTreeConfig q)).mem_sector_iff.mp w.2)
    change v.1 ++ w.1.1.drop v.1.length = w.1.1
    rw [← hu, List.drop_left]
  map_rel_iff' {a b} := by
    change (aliveTreeGraph (regularTreeConfig q)).Adj ⟨v.1 ++ a.1, _⟩ ⟨v.1 ++ b.1, _⟩ ↔ _
    simp only [aliveTreeGraph_adj, ulamHarrisGraph_adj_append_iff]

end RootedIsoInvariance

/-- Subtree invariance for the regular $q$-ary tree: the canonical partition function on the
subtree rooted at any alive vertex `v` equals `regCanonicalPartition q hq`. -/
theorem regularSubtree_canonicalPartition (q : ℕ) (hq : 1 ≤ q)
    (v : ulamHarrisAliveSet (regularTreeConfig q)) (N : ℕ) (β : ℝ) :
    canonicalPartition
        (isTree_subtreeGraph (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q)) v)
        (subtreeRoot (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q)) v)
        (subtreeChildren_nonempty (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q)) v (regularChildren_nonempty q hq)) N β =
      regCanonicalPartition q hq N β := by
  rw [regCanonicalPartition_def]
  refine canonicalPartition_iso _ _ _ _ _ _ (regularSubtreeIso q v) ?_ N β
  apply Subtype.ext; apply Subtype.ext; change v.1 ++ [] = v.1; simp

/-- Child subtree invariance for `regularTreeConfig q` at `[l]` (`l < q`). -/
theorem regularChild_canonicalPartition (q : ℕ) (hq : 1 ≤ q) {l : ℕ} (hl : l < q)
    (N : ℕ) (β : ℝ) :
    canonicalPartition
        (isTree_subtreeGraph (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q))
          ⟨[l], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet _, hl⟩⟩)
        (subtreeRoot (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q))
          ⟨[l], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet _, hl⟩⟩)
        (subtreeChildren_nonempty (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q))
          ⟨[l], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet _, hl⟩⟩
          (regularChildren_nonempty q hq)) N β =
      regCanonicalPartition q hq N β :=
  regularSubtree_canonicalPartition q hq _ N β

end RegularPartition

/-! ### 2. Regular $q$-ary recursion, $q$-power identity, and quadratic recursion -/

section RegularRecursions

private lemma mem_regularRootChildren_iff {q : ℕ}
    {w : ulamHarrisAliveSet (regularTreeConfig q)} :
    w ∈ (isTree_aliveTreeGraph (regularTreeConfig q)).childrenFinset
      (aliveRoot (regularTreeConfig q)) (aliveRoot (regularTreeConfig q)) ↔
      ∃ i < q, w.1 = [i] := by
  rw [IsTree.mem_childrenFinset_iff, ulamHarris_isChild_iff]; rfl

private def regularRootChildrenEquiv (q : ℕ) :
    Fin q ≃ ↥((isTree_aliveTreeGraph (regularTreeConfig q)).childrenFinset
      (aliveRoot (regularTreeConfig q)) (aliveRoot (regularTreeConfig q))) where
  toFun l := ⟨⟨[l.1], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet _, l.2⟩⟩,
    mem_regularRootChildren_iff.mpr ⟨l.1, l.2, rfl⟩⟩
  invFun w := ⟨w.1.1.head (by obtain ⟨i, _, hi⟩ := mem_regularRootChildren_iff.mp w.2; simp [hi]),
    by obtain ⟨i, hi, heq⟩ := mem_regularRootChildren_iff.mp w.2; simpa [heq] using hi⟩
  left_inv l := by ext; simp
  right_inv w := by
    obtain ⟨i, _, heq⟩ := mem_regularRootChildren_iff.mp w.2
    apply Subtype.ext; apply Subtype.ext; simp [heq]

/-- **Partition recursion (`randomtree.tex:173`)**: for `β ≥ 0` (the domain where all
canonical Boltzmann integrals converge without Bochner divergence totalization),
$Z_q(N, \beta) = \sum_{N_1 + \cdots + N_q = N} \prod_{\ell=1}^q
q^{-\beta \binom{N_\ell}{2} - N_\ell} Z_q(N_\ell, \beta)$. -/
theorem regCanonicalPartition_rec (q : ℕ) (hq : 1 ≤ q) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    regCanonicalPartition q hq N β =
      ∑ ν ∈ compositions (Fin q) N, ∏ l : Fin q,
        (q : ℝ) ^ (-β * ((ν l).choose 2 : ℝ) - (ν l : ℝ)) *
          regCanonicalPartition q hq (ν l) β := by
  let o := aliveRoot (regularTreeConfig q)
  let e := regularRootChildrenEquiv q
  rw [regCanonicalPartition_def, canonicalPartition_children_eq _ o
    (regularChildren_nonempty q hq) N hβ]
  refine Finset.sum_bij (fun μ _ l ↦ μ (e l))
    (fun μ hμ ↦ mem_compositions.mpr <|
      (Fintype.sum_equiv e (fun l ↦ μ (e l)) μ fun _ ↦ rfl).trans (mem_compositions.mp hμ))
    (fun μ₁ _ μ₂ _ h ↦ funext fun w ↦ by simpa using congr_fun h (e.symm w))
    (fun ν hν ↦ ⟨fun w ↦ ν (e.symm w), mem_compositions.mpr <|
      (Fintype.sum_equiv e.symm (fun w ↦ ν (e.symm w)) ν fun _ ↦ rfl).trans
        (mem_compositions.mp hν), by ext l; simp⟩)
    fun μ _ ↦ ?_
  refine (Fintype.prod_equiv e (fun l ↦ (q : ℝ) ^ (-β * ((μ (e l)).choose 2 : ℝ) -
      (μ (e l) : ℝ)) * regCanonicalPartition q hq (μ (e l)) β) _ fun l ↦ ?_).symm
  rw [regularChildrenFinset_card q o,
    regularSubtree_canonicalPartition q hq (e l).1 (μ (e l)) β]
  congr 2; ring

/-- Formal generating series
$F_q(X, \beta) = \sum_{n=0}^\infty Z_q(n, \beta) q^{-\beta \binom{n}{2}} X^n$ in `PowerSeries ℝ`
(`randomtree.tex:179`). -/
def regFqSeries (q : ℕ) (hq : 1 ≤ q) (β : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ regCanonicalPartition q hq n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ))

theorem regFqSeries_def (q : ℕ) (hq : 1 ≤ q) (β : ℝ) :
    regFqSeries q hq β = PowerSeries.mk fun n ↦
      regCanonicalPartition q hq n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) := by rfl

@[simp]
theorem coeff_regFqSeries (q : ℕ) (hq : 1 ≤ q) (β : ℝ) (n : ℕ) :
    PowerSeries.coeff n (regFqSeries q hq β) =
      regCanonicalPartition q hq n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) := by
  rw [regFqSeries_def, PowerSeries.coeff_mk]

/-- Formal grand canonical series $Z_q(X, \beta) = \sum_{n=0}^\infty Z_q(n, \beta) X^n$ in
`PowerSeries ℝ` (`randomtree.tex:160, 180`). -/
def regZSeries (q : ℕ) (hq : 1 ≤ q) (β : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ regCanonicalPartition q hq n β

theorem regZSeries_def (q : ℕ) (hq : 1 ≤ q) (β : ℝ) :
    regZSeries q hq β = PowerSeries.mk fun n ↦ regCanonicalPartition q hq n β := by rfl

@[simp]
theorem coeff_regZSeries (q : ℕ) (hq : 1 ≤ q) (β : ℝ) (n : ℕ) :
    PowerSeries.coeff n (regZSeries q hq β) = regCanonicalPartition q hq n β := by
  rw [regZSeries_def, PowerSeries.coeff_mk]

private lemma coeff_rescale_regFqSeries (q : ℕ) (hq : 1 ≤ q) (β : ℝ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.rescale ((q : ℝ)⁻¹) (regFqSeries q hq β)) =
      (q : ℝ) ^ (-β * (m.choose 2 : ℝ) - (m : ℝ)) * regCanonicalPartition q hq m β := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [PowerSeries.coeff_rescale, coeff_regFqSeries, inv_pow, ← Real.rpow_natCast (q : ℝ) m,
    ← Real.rpow_neg hq_pos.le, mul_left_comm, ← Real.rpow_add hq_pos, add_comm, ← sub_eq_add_neg,
    mul_comm]

/-- **$q$-power identity in `PowerSeries ℝ` (`randomtree.tex:180`)**: for `β ≥ 0`,
$Z_q(X, \beta) = F_q(X / q, \beta)^q$. -/
theorem regZSeries_eq_rescale_pow (q : ℕ) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 ≤ β) :
    regZSeries q hq β = (PowerSeries.rescale ((q : ℝ)⁻¹) (regFqSeries q hq β)) ^ q := by
  ext n
  rw [coeff_regZSeries, regCanonicalPartition_rec q hq n hβ]
  have hprod : (PowerSeries.rescale ((q : ℝ)⁻¹) (regFqSeries q hq β)) ^ q =
      ∏ _l : Fin q, PowerSeries.rescale ((q : ℝ)⁻¹) (regFqSeries q hq β) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun ν _ ↦ Finsupp.equivFunOnFinite.symm ν)
    (fun ν hν ↦ Finset.mem_finsuppAntidiag.mpr
      ⟨by simpa using mem_compositions.mp hν, Finset.subset_univ _⟩)
    (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)
    (fun l hl ↦ ⟨l, mem_compositions.mpr (by simpa using (Finset.mem_finsuppAntidiag.mp hl).1),
      by ext i; rfl⟩)
    fun ν _ ↦ Finset.prod_congr rfl fun l _ ↦ (coeff_rescale_regFqSeries q hq β (ν l)).symm

/-- Real-analytic generating function
$F_q(t, \beta) = \sum_{n=0}^\infty Z_q(n, \beta) q^{-\beta \binom{n}{2}} t^n$
(`randomtree.tex:179`). -/
def regFqReal (q : ℕ) (hq : 1 ≤ q) (β t : ℝ) : ℝ :=
  ∑' n : ℕ, regCanonicalPartition q hq n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) * t ^ n

theorem regFqReal_def (q : ℕ) (hq : 1 ≤ q) (β t : ℝ) :
    regFqReal q hq β t = ∑' n : ℕ,
      regCanonicalPartition q hq n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) * t ^ n := by rfl

private lemma summable_norm_regFqReal (q : ℕ) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    Summable fun n : ℕ ↦
      ‖regCanonicalPartition q hq n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) * t ^ n‖ := by
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial |t|)
  have hz := regCanonicalPartition_nonneg q hq n β
  have hq_le1 : (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    hq_ge1 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (Nat.cast_nonneg _))
  have hq_pos : 0 ≤ (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hz, Real.norm_of_nonneg hq_pos,
    Real.norm_eq_abs, div_eq_mul_inv, mul_comm (|t| ^ n)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg t) n)
  exact ((mul_le_mul_of_nonneg_left hq_le1 hz).trans_eq (mul_one _)).trans
    (regCanonicalPartition_le_inv_factorial q hq n hβ)

theorem summable_regFqReal (q : ℕ) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    Summable fun n : ℕ ↦
      regCanonicalPartition q hq n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) * t ^ n :=
  (summable_norm_regFqReal q hq hβ t).of_norm

private lemma tsum_coeff_pow_eq_tsum_pow (f : ℕ → ℝ) (hf : Summable fun n ↦ ‖f n‖) (k : ℕ) :
    (Summable fun n ↦ ‖PowerSeries.coeff n ((PowerSeries.mk f) ^ k)‖) ∧
      (∑' n : ℕ, PowerSeries.coeff n ((PowerSeries.mk f) ^ k)) = (∑' n : ℕ, f n) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn], ?_⟩
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [PowerSeries.coeff_one, hn])]; simp
  | succ k ih =>
    have hc (n : ℕ) : PowerSeries.coeff n ((PowerSeries.mk f) ^ (k + 1)) =
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 ((PowerSeries.mk f) ^ k) * f p.2 := by
      rw [pow_succ, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [PowerSeries.coeff_mk]
    simp_rw [hc]
    exact ⟨@summable_norm_sum_mul_antidiagonal_of_summable_norm ℝ _
        (fun n ↦ PowerSeries.coeff n ((PowerSeries.mk f) ^ k)) f ih.1 hf,
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (f := fun n ↦ PowerSeries.coeff n ((PowerSeries.mk f) ^ k)) (g := f)
        ih.1 hf).symm.trans (by rw [ih.2, pow_succ])⟩

/-- **Real $q$-power identity (`randomtree.tex:180`)**: for `β ≥ 0`,
$Z_q(t, \beta) = F_q(t / q, \beta)^q$. -/
theorem regGrandCanonicalPartition_eq_pow (q : ℕ) (hq : 1 ≤ q) (t : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    regGrandCanonicalPartition q hq t β = (regFqReal q hq β (t / q)) ^ q := by
  let f : ℕ → ℝ := fun n ↦
    regCanonicalPartition q hq n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) * (t / q) ^ n
  have hmk : PowerSeries.mk f =
      PowerSeries.rescale t (PowerSeries.rescale ((q : ℝ)⁻¹) (regFqSeries q hq β)) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      coeff_regFqSeries]
    dsimp only [f]; rw [div_eq_mul_inv, mul_pow]; ring
  have hpow : (PowerSeries.mk f) ^ q = PowerSeries.rescale t (regZSeries q hq β) := by
    rw [hmk, ← map_pow (PowerSeries.rescale t), ← regZSeries_eq_rescale_pow q hq hβ]
  have htsum := (tsum_coeff_pow_eq_tsum_pow f (summable_norm_regFqReal q hq hβ (t / q)) q).2
  simp_rw [hpow, PowerSeries.coeff_rescale, coeff_regZSeries, mul_comm (t ^ _)] at htsum
  rw [regGrandCanonicalPartition_eq_tsum, regFqReal_def]; exact htsum

/-- **Erratum 2 witness (`randomtree.tex:184`)**: the displayed quadratic recursion at
`randomtree.tex:184` omits `- n` in the exponent of `q`. Already at `q = 2, N = 2, β = 0`, the
sum equals `-2/3 ≠ 0`. -/
theorem erratum2_regular_quadratic_rec_ne_zero :
    ∑ n ∈ Finset.range 3,
      ((2 : ℝ) / 3 - n) * (2 : ℝ) ^ (-(0 : ℝ) * (n.choose 2 : ℝ)) *
        regCanonicalPartition 2 (by decide) n 0 *
        regCanonicalPartition 2 (by decide) (2 - n) 0 ≠ 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    regCanonicalPartition_beta_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
  norm_num [Nat.factorial]

private lemma coeff_X_mul_derivative (f : PowerSeries ℝ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * d⁄dX f) = (k : ℝ) * PowerSeries.coeff k f := by
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm, Nat.cast_add,
      Nat.cast_one]

/-- **Sharp quadratic recursion (`randomtree.tex:184, 357`)**: for `q ≥ 1`, `N : ℕ`, and
`β ≥ 0`, $\sum_{n=0}^N (\frac{N}{q+1} - n) q^{-\beta \binom{n}{2} - n}
Z_q(n, \beta) Z_q(N - n, \beta) = 0$. -/
theorem regCanonicalPartition_quadratic_rec (q : ℕ) (hq : 1 ≤ q) (N : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∑ n ∈ Finset.range (N + 1),
      ((N : ℝ) / ((q : ℝ) + 1) - (n : ℝ)) * (q : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        regCanonicalPartition q hq n β * regCanonicalPartition q hq (N - n) β = 0 := by
  let Z : PowerSeries ℝ := regZSeries q hq β
  let G : PowerSeries ℝ := PowerSeries.rescale ((q : ℝ)⁻¹) (regFqSeries q hq β)
  have hZG : Z = G ^ q := regZSeries_eq_rescale_pow q hq hβ
  have hlog :
      G * (PowerSeries.X * d⁄dX Z) = (q : PowerSeries ℝ) * (Z * (PowerSeries.X * d⁄dX G)) := by
    calc G * (PowerSeries.X * d⁄dX Z)
        = G * (PowerSeries.X * ((q : PowerSeries ℝ) * G ^ (q - 1) * d⁄dX G)) := by
            rw [hZG, PowerSeries.derivative_pow]
      _ = (q : PowerSeries ℝ) * ((G * G ^ (q - 1)) * (PowerSeries.X * d⁄dX G)) := by ring
      _ = (q : PowerSeries ℝ) * (Z * (PowerSeries.X * d⁄dX G)) := by
            rw [hZG, ← pow_succ', Nat.sub_add_cancel hq]
  have hcoeff := congrArg (PowerSeries.coeff N) hlog
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i G * PowerSeries.coeff j (PowerSeries.X * d⁄dX Z)) N,
    ← map_natCast PowerSeries.C q, PowerSeries.coeff_C_mul, mul_comm Z, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.X * d⁄dX G) * PowerSeries.coeff j Z) N,
    Finset.mul_sum] at hcoeff
  have hsub := sub_eq_zero.mpr hcoeff
  rw [← Finset.sum_sub_distrib] at hsub
  have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
  have hfactor : ((q : ℝ) + 1) * ∑ n ∈ Finset.range (N + 1),
      ((N : ℝ) / ((q : ℝ) + 1) - (n : ℝ)) * (q : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        regCanonicalPartition q hq n β * regCanonicalPartition q hq (N - n) β = 0 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans hsub
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [coeff_X_mul_derivative, coeff_X_mul_derivative, Nat.cast_sub hn_le]
    dsimp only [G, Z]; rw [coeff_rescale_regFqSeries q hq β n, coeff_regZSeries]
    field_simp; ring
  exact (mul_eq_zero.mp hfactor).resolve_left hq1_ne

end RegularRecursions

/-! ### 3. $p$-adic integers $\mathbb{Z}_p$: homeomorphism, isometry, and Haar measure -/

section PadicIsomorphism

/-- Borel measurable space on $\mathbb{Z}_p$. -/
scoped instance instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] :
    MeasurableSpace ℤ_[p] :=
  borel ℤ_[p]

/-- Borel space instance matching `instMeasurableSpacePadicInt`. -/
scoped instance instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] :
    BorelSpace ℤ_[p] :=
  ⟨rfl⟩

private def digitVal (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: w => d + p * digitVal p w

private lemma digitVal_append_singleton (p : ℕ) (w : List ℕ) (d : ℕ) :
    digitVal p (w ++ [d]) = digitVal p w + p ^ w.length * d := by
  induction w with
  | nil => simp [digitVal]
  | cons a w ih =>
    simp only [List.cons_append, digitVal, ih, List.length_cons, pow_succ']
    ring

private lemma digitVal_lt_pow (p : ℕ) (w : List ℕ)
    (hw : w ∈ ulamHarrisAliveSet (regularTreeConfig p)) :
    digitVal p w < p ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [digitVal]
  | append_singleton w d ih =>
    obtain ⟨hw', hd⟩ := mem_ulamHarrisAliveSet_snoc_iff.mp hw
    have hlt := ih hw'
    have hd_lt : d < p := hd
    rw [digitVal_append_singleton, List.length_append, List.length_singleton, pow_succ]
    calc
      digitVal p w + p ^ w.length * d < p ^ w.length + p ^ w.length * d := by omega
      _ = p ^ w.length * (d + 1) := by ring
      _ ≤ p ^ w.length * p := Nat.mul_le_mul_left _ hd_lt

private lemma digitVal_inj (p : ℕ) (w₁ w₂ : List ℕ)
    (hw₁ : w₁ ∈ ulamHarrisAliveSet (regularTreeConfig p))
    (hw₂ : w₂ ∈ ulamHarrisAliveSet (regularTreeConfig p))
    (hlen : w₁.length = w₂.length) (heq : digitVal p w₁ = digitVal p w₂) :
    w₁ = w₂ := by
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton w₁ d₁ ih =>
    induction w₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton w₂ d₂ _ =>
      obtain ⟨hw₁', hd₁⟩ := mem_ulamHarrisAliveSet_snoc_iff.mp hw₁
      obtain ⟨hw₂', _⟩ := mem_ulamHarrisAliveSet_snoc_iff.mp hw₂
      have hlen' : w₁.length = w₂.length := by simpa [List.length_append] using hlen
      rw [digitVal_append_singleton, digitVal_append_singleton, hlen'] at heq
      have hlt₁ : digitVal p w₁ < p ^ w₂.length := hlen' ▸ digitVal_lt_pow p w₁ hw₁'
      have hlt₂ : digitVal p w₂ < p ^ w₂.length := digitVal_lt_pow p w₂ hw₂'
      have hmod := congrArg (· % p ^ w₂.length) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
      have hp_pos : 0 < p ^ w₂.length := pow_pos (by have : d₁ < p := hd₁; omega) _
      have hdiv := congrArg (· / p ^ w₂.length) heq
      rw [Nat.add_mul_div_left _ _ hp_pos, Nat.add_mul_div_left _ _ hp_pos,
        Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂, zero_add, zero_add] at hdiv
      rw [ih w₂ hw₁' hw₂' hlen' hmod, hdiv]

private def padicWord (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℕ → List ℕ
  | 0 => []
  | n + 1 => padicWord p x n ++ [x.appr (n + 1) / p ^ n]

private lemma length_padicWord (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    (padicWord p x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [padicWord, ih]

private lemma padicWord_mem_alive (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    padicWord p x n ∈ ulamHarrisAliveSet (regularTreeConfig p) := by
  induction n with
  | zero => exact nil_mem_ulamHarrisAliveSet _
  | succ n ih =>
    refine mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨ih, ?_⟩
    change x.appr (n + 1) / p ^ n < p
    exact Nat.div_lt_of_lt_mul ((x.appr_lt (n + 1)).trans_eq (by rw [pow_succ]))

private lemma digitVal_padicWord (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    digitVal p (padicWord p x n) = x.appr n := by
  induction n with
  | zero => exact x.appr_zero_right.symm
  | succ n ih =>
    rw [padicWord, digitVal_append_singleton, length_padicWord, ih,
      ← x.appr_mod_pow (Nat.le_succ n), Nat.mod_add_div]

private def padicToChain (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
      (aliveRoot (regularTreeConfig p)) where
  vert n := ⟨padicWord p x n, padicWord_mem_alive p x n⟩
  vert_zero := rfl
  isChild_succ n := by
    refine (ulamHarris_isChild_iff (regularTreeConfig p) _ _).mpr
      ⟨x.appr (n + 1) / p ^ n, ?_, rfl⟩
    change x.appr (n + 1) / p ^ n < p
    exact Nat.div_lt_of_lt_mul ((x.appr_lt (n + 1)).trans_eq (by rw [pow_succ]))

private lemma chain_pow_dvd_sub (p : ℕ)
    (c : DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
      (aliveRoot (regularTreeConfig p))) (i : ℕ) :
    (p : ℤ) ^ i ∣ (digitVal p (c.vert (i + 1)).1 : ℤ) - (digitVal p (c.vert i).1 : ℤ) := by
  obtain ⟨d, _, hd⟩ := (ulamHarris_isChild_iff (regularTreeConfig p) _ _).mp (c.isChild_succ i)
  have hlen : (c.vert i).1.length = i := by
    rw [← dist_aliveRoot, ← vertexLength_def, c.vertexLength_vert]
  refine ⟨d, ?_⟩
  rw [hd, digitVal_append_singleton, hlen]
  push_cast; ring

private def chainToPadic (p : ℕ) [Fact p.Prime]
    (c : DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
      (aliveRoot (regularTreeConfig p))) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun n ↦ (digitVal p (c.vert n).1 : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (chain_pow_dvd_sub p c))

private lemma toZModPow_chainToPadic (p : ℕ) [Fact p.Prime]
    (c : DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
      (aliveRoot (regularTreeConfig p))) (n : ℕ) :
    PadicInt.toZModPow n (chainToPadic p c) = (digitVal p (c.vert n).1 : ZMod (p ^ n)) := by
  simpa [chainToPadic] using PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
    (fun k ↦ (digitVal p (c.vert k).1 : ℤ)) p (chain_pow_dvd_sub p c) n

private def padicEquiv (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃ DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
      (aliveRoot (regularTreeConfig p)) where
  toFun := padicToChain p
  invFun := chainToPadic p
  left_inv x := by
    refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
    rw [toZModPow_chainToPadic]
    change (digitVal p (padicWord p x n) : ZMod (p ^ n)) = PadicInt.toZModPow n x
    rw [digitVal_padicWord, PadicInt.toZModPow_eq_natCast_appr]
  right_inv c := by
    refine DescendantChain.ext (funext fun n ↦ Subtype.ext ?_)
    change padicWord p (chainToPadic p c) n = (c.vert n).1
    have hlen : (c.vert n).1.length = n := by
      rw [← dist_aliveRoot, ← vertexLength_def, c.vertexLength_vert]
    refine digitVal_inj p _ _ (padicWord_mem_alive p _ n) (c.vert n).2
      ((length_padicWord p _ n).trans hlen.symm) ?_
    rw [digitVal_padicWord]
    have hz : ((chainToPadic p c).appr n : ZMod (p ^ n)) =
        (digitVal p (c.vert n).1 : ZMod (p ^ n)) := by
      rw [← PadicInt.toZModPow_eq_natCast_appr, toZModPow_chainToPadic]
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((chainToPadic p c).appr_lt n),
      Nat.mod_eq_of_lt
        ((digitVal_lt_pow p (c.vert n).1 (c.vert n).2).trans_eq (congrArg (p ^ ·) hlen))] at hz

private lemma padicToChain_preimage_sectorCylinder (p : ℕ) [Fact p.Prime]
    (v : ulamHarrisAliveSet (regularTreeConfig p)) :
    padicToChain p ⁻¹' sectorCylinder (isTree_aliveTreeGraph (regularTreeConfig p))
        (aliveRoot (regularTreeConfig p)) v =
      (PadicInt.residueClopen v.1.length
        (digitVal p v.1 : ZMod (p ^ v.1.length)) : Set ℤ_[p]) := by
  ext x
  rw [Set.mem_preimage, mem_sectorCylinder_iff_vert, SetLike.mem_coe, PadicInt.mem_residueClopen,
    vertexLength_def, dist_aliveRoot, PadicInt.toZModPow_eq_natCast_appr,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (x.appr_lt v.1.length),
    Nat.mod_eq_of_lt (digitVal_lt_pow p v.1 v.2), ← digitVal_padicWord p x v.1.length]
  exact ⟨fun h ↦ congrArg (digitVal p) (congrArg Subtype.val h), fun h ↦ Subtype.ext
    (digitVal_inj p _ _ (padicWord_mem_alive p x v.1.length) v.2
      (length_padicWord p x v.1.length) h)⟩

/-- Canonical homeomorphism $\mathbb{Z}_p \simeq_t \mathcal{T}$ onto the boundary of the
infinite regular $p$-ary tree (`randomtree.tex:130`). -/
def padicChainEquiv (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃ₜ DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
      (aliveRoot (regularTreeConfig p)) :=
  Continuous.homeoOfEquivCompactToT2 (f := padicEquiv p) <| by
    refine continuous_generateFrom_iff.mpr ?_
    rintro s ⟨v, rfl⟩
    change IsOpen (padicToChain p ⁻¹' sectorCylinder _ _ v)
    rw [padicToChain_preimage_sectorCylinder]
    exact (PadicInt.residueClopen _ _).isOpen

private lemma padicChainEquiv_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    padicChainEquiv p x = padicToChain p x := rfl

/-- Exact isometry $(\mathcal{T}, \delta) \cong (\mathbb{Z}_p, |\cdot|_p)$
(`randomtree.tex:130`). -/
theorem treeDist_padicChainEquiv (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    treeDist (isTree_aliveTreeGraph (regularTreeConfig p)) (aliveRoot (regularTreeConfig p))
        (regularChildren_nonempty p (Fact.out : Nat.Prime p).one_le)
        (padicChainEquiv p x) (padicChainEquiv p y) = ‖x - y‖ := by
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_pos : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  by_cases hxy : x = y
  · subst hxy
    have : NullSingletonClass (inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig p))
        (aliveRoot (regularTreeConfig p)) (regularChildren_nonempty p hp_pos)) :=
      noAtoms_regularInheritanceMeasure p hp_ge2
    rw [sub_self, norm_zero, treeDist_self_of_noAtoms]
  · have hne : padicChainEquiv p x ≠ padicChainEquiv p y := (padicChainEquiv p).injective.ne hxy
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hiff : ∀ n : ℕ, (padicChainEquiv p x).vert n = (padicChainEquiv p y).vert n ↔
        n ≤ (x - y).valuation := by
      intro n
      have hv : (padicChainEquiv p x).vert n = (padicChainEquiv p y).vert n ↔
          PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
        change (⟨padicWord p x n, _⟩ : ulamHarrisAliveSet _) = ⟨padicWord p y n, _⟩ ↔ _
        rw [Subtype.ext_iff, PadicInt.toZModPow_eq_natCast_appr,
          PadicInt.toZModPow_eq_natCast_appr, ZMod.natCast_eq_natCast_iff',
          Nat.mod_eq_of_lt (x.appr_lt n), Nat.mod_eq_of_lt (y.appr_lt n)]
        exact ⟨fun h ↦ by have hd := congrArg (digitVal p) h; rwa [digitVal_padicWord,
            digitVal_padicWord] at hd,
          fun h ↦ digitVal_inj p _ _ (padicWord_mem_alive p x n) (padicWord_mem_alive p y n)
            ((length_padicWord p x n).trans (length_padicWord p y n).symm)
            (by rwa [digitVal_padicWord, digitVal_padicWord])⟩
      rw [hv, PadicInt.toZModPow_eq_iff_dvd_sub, ← Ideal.mem_span_singleton,
        ← PadicInt.norm_le_pow_iff_mem_span_pow, norm_sub_rev,
        PadicInt.norm_eq_zpow_neg_valuation hsub_ne]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      rw [zpow_le_zpow_iff_right₀ hp1, neg_le_neg_iff, Int.ofNat_le]
    have hlca : lcaDepth (isTree_aliveTreeGraph (regularTreeConfig p))
        (aliveRoot (regularTreeConfig p)) hne = (x - y).valuation := by
      have hle : lcaDepth _ _ hne ≤ (x - y).valuation :=
        (hiff _).mp ((lcaVert_vert_eq _ _ hne).1.trans (lcaVert_vert_eq _ _ hne).2.symm)
      have hgt : ¬ lcaDepth _ _ hne + 1 ≤ (x - y).valuation := by
        rw [← hiff]; exact lcaVert_succ_ne _ _ hne
      omega
    rw [regular_treeDist_eq_of_ne p hp_pos hne, hlca, PadicInt.norm_eq_zpow_neg_valuation hsub_ne,
      zpow_neg, zpow_natCast, inv_pow]

/-- Normalized Haar probability measure on $\mathbb{Z}_p$ (`randomtree.tex:130, 280`). -/
def padicHaarMeasure (p : ℕ) [Fact p.Prime] : Measure ℤ_[p] :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p])

theorem padicHaarMeasure_def (p : ℕ) [Fact p.Prime] :
    padicHaarMeasure p =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) := by rfl

/-- Pushforward of the regular $p$-ary inheritance measure along `(padicChainEquiv p).symm`
equals the normalized Haar probability measure on $\mathbb{Z}_p$ (`randomtree.tex:130`). -/
theorem inheritanceMeasure_map_padicChainEquiv (p : ℕ) [Fact p.Prime] :
    (inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig p))
        (aliveRoot (regularTreeConfig p))
        (regularChildren_nonempty p (Fact.out : Nat.Prime p).one_le)).map
      (padicChainEquiv p).symm = padicHaarMeasure p := by
  let hp_pos : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  let μ := inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig p))
    (aliveRoot (regularTreeConfig p)) (regularChildren_nonempty p hp_pos)
  let e := padicChainEquiv p
  let ν : Measure ℤ_[p] := μ.map e.symm
  have he_meas : Measurable (e : ℤ_[p] → DescendantChain _ _) := e.continuous.measurable
  have he_symm_meas : Measurable (e.symm : DescendantChain _ _ → ℤ_[p]) :=
    e.symm.continuous.measurable
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply he_symm_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hinv : ν.IsAddLeftInvariant := by
    refine Measure.IsAddLeftInvariant.mk fun a ↦ ?_
    have hadd_meas : Measurable (fun x : ℤ_[p] ↦ a + x) :=
      (continuous_const.add continuous_id : Continuous fun x : ℤ_[p] ↦ a + x).measurable
    let τ : DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
        (aliveRoot (regularTreeConfig p)) →
        DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
          (aliveRoot (regularTreeConfig p)) := fun c ↦ e (a + e.symm c)
    have hτ_meas : Measurable τ := he_meas.comp (hadd_meas.comp he_symm_meas)
    have : IsProbabilityMeasure (μ.map τ) :=
      ⟨by rw [Measure.map_apply hτ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hτ_eq : μ.map τ = μ := by
      refine inheritanceMeasure_eq_of_cylinder _ _ _ (μ.map τ) fun v ↦ ?_
      rw [Measure.map_apply hτ_meas (measurableSet_sectorCylinder _ _ v)]
      let n := v.1.length
      let k := ((digitVal p v.1 : ZMod (p ^ n)) - PadicInt.toZModPow n a).val
      let w : ulamHarrisAliveSet (regularTreeConfig p) :=
        ⟨padicWord p (k : ℤ_[p]) n, padicWord_mem_alive p (k : ℤ_[p]) n⟩
      have hlen_w : w.1.length = n := length_padicWord p (k : ℤ_[p]) n
      have hpre : τ ⁻¹' sectorCylinder _ _ v = sectorCylinder _ _ w := by
        ext c
        rw [Set.mem_preimage]
        have hmem_pre (z : ℤ_[p]) (u : ulamHarrisAliveSet (regularTreeConfig p)) :
            e z ∈ sectorCylinder _ _ u ↔
              PadicInt.toZModPow u.1.length z = (digitVal p u.1 : ZMod (p ^ u.1.length)) := by
          rw [show e z = padicToChain p z from padicChainEquiv_apply p z, ← Set.mem_preimage,
            padicToChain_preimage_sectorCylinder]
          exact PadicInt.mem_residueClopen _ _ _
        change e (a + e.symm c) ∈ sectorCylinder _ _ v ↔ c ∈ sectorCylinder _ _ w
        rw [hmem_pre (a + e.symm c) v]
        conv_rhs => rw [← e.apply_symm_apply c, hmem_pre (e.symm c) w]
        rw [hlen_w, map_add]
        have hkw : (digitVal p w.1 : ZMod (p ^ n)) =
            (digitVal p v.1 : ZMod (p ^ n)) - PadicInt.toZModPow n a := by
          change (digitVal p (padicWord p (k : ℤ_[p]) n) : ZMod (p ^ n)) = _
          rw [digitVal_padicWord, PadicInt.appr_natCast,
            Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val]
        rw [hkw]; exact ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [h]; ring⟩
      rw [hpre, regular_inheritanceMeasure_sectorCylinder p hp_pos w,
        regular_inheritanceMeasure_sectorCylinder p hp_pos v, hlen_w]
    have hmap_lhs : (Measure.map (fun x ↦ a + x) ν).map e = μ.map τ := by
      rw [Measure.map_map he_meas hadd_meas,
        Measure.map_map (he_meas.comp hadd_meas) he_symm_meas]; rfl
    have hpush := congrArg (Measure.map e.symm) hmap_lhs
    rw [hτ_eq, Measure.map_map he_symm_meas he_meas] at hpush
    simpa [show (e.symm ∘ e : ℤ_[p] → ℤ_[p]) = id from funext e.symm_apply_apply] using hpush
  have huniv : ν ↑(⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top, measure_univ]
  exact ((Measure.addHaarMeasure_eq_iff
    (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) ν).mpr huniv).symm

/-- **$p$-adic electrostatics integral identity (`randomtree.tex:130, 282, 353`)**: for every
prime `p`, `N : ℕ`, and `β : ℝ`, the regular $p$-ary canonical partition function equals the
$p$-adic Haar integral
$\frac{1}{N!} \int_{\mathbb{Z}_p^N} \prod_{m<n} |x_n - x_m|_p^\beta \, d\mathbf{x}$. -/
theorem regCanonicalPartition_eq_padic_integral (p : ℕ) [Fact p.Prime] (N : ℕ) (β : ℝ) :
    regCanonicalPartition p (Fact.out : Nat.Prime p).one_le N β =
      (N ! : ℝ)⁻¹ * ∫ x : Fin N → ℤ_[p],
        ∏ q ∈ finPairs N, ‖x q.2 - x q.1‖ ^ β ∂(Measure.pi fun _ ↦ padicHaarMeasure p) := by
  let hp_pos : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  let μ := inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig p))
    (aliveRoot (regularTreeConfig p)) (regularChildren_nonempty p hp_pos)
  let e := padicChainEquiv p
  have he_symm_meas : Measurable (e.symm : DescendantChain _ _ → ℤ_[p]) :=
    e.symm.continuous.measurable
  have : IsProbabilityMeasure (μ.map e.symm) :=
    ⟨by rw [Measure.map_apply he_symm_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpi : Measure.pi (fun _ : Fin N ↦ padicHaarMeasure p) =
      (Measure.pi fun _ : Fin N ↦ μ).map (fun c i ↦ e.symm (c i)) := by
    rw [Measure.pi_map_pi fun _ ↦ he_symm_meas.aemeasurable,
      inheritanceMeasure_map_padicChainEquiv p]
  have hmap_meas : Measurable
      (fun (c : Fin N → DescendantChain (isTree_aliveTreeGraph (regularTreeConfig p))
        (aliveRoot (regularTreeConfig p))) (i : Fin N) ↦ e.symm (c i)) :=
    Measurable.of_eval fun i ↦ he_symm_meas.comp (measurable_pi_apply i)
  have hkern_meas : Measurable
      (fun x : Fin N → ℤ_[p] ↦ ∏ q ∈ finPairs N, ‖x q.2 - x q.1‖ ^ β) :=
    Finset.measurable_prod _ fun q _ ↦ (continuous_norm.measurable.comp
      ((measurable_pi_apply q.2).sub (measurable_pi_apply q.1))).pow_const β
  rw [regCanonicalPartition_def, canonicalPartition_def, hpi,
    integral_map hmap_meas.aemeasurable hkern_meas.aestronglyMeasurable]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  conv_lhs => rw [← e.apply_symm_apply (c q.2), ← e.apply_symm_apply (c q.1)]
  rw [treeDist_padicChainEquiv p (e.symm (c q.2)) (e.symm (c q.1))]

end PadicIsomorphism

end Papers.arxiv_2407_06433
