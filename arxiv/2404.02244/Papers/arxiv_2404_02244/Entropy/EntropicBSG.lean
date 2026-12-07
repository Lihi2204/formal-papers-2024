module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Entropy.RuzsaCalculus

/-!
# Entropic Balog--Szemerédi--Gowers Inequality

Formalization of the entropic Balog--Szemerédi--Gowers inequality
(`Proposition \label{ruzsa-calculus}` `\ref{rc-iv}`) from `arXiv:2404.02244`:
$$\sum_z p_{X+Y}(z)\, \mathrm{d}[(X \mid X + Y = z); (Y \mid X + Y = z)]
  \le 3\,\mathbf{I}[X : Y] + 2\,\mathbf{H}[X + Y] - \mathbf{H}[X] - \mathbf{H}[Y].$$

## Main declarations
- `Papers.arxiv_2404_02244.sum_fiber_ruzsaDist_le`: entropic Balog--Szemerédi--Gowers
  inequality (`\label{ruzsa-calculus}` `\ref{rc-iv}`).

## Source correspondence
- `main.tex`: `\label{ruzsa-calculus}` `\ref{rc-iv}`
  (lines 1003–1005).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section EntropicBSG

variable {G Ω : Type*} [AddCommGroup G]

private noncomputable def condXYOnSum (P : PMF Ω) (X Y : Ω → G) (z : G) : PMF (G × G) :=
  @dite (PMF (G × G)) (∃ ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z}, ω ∈ P.support)
    (Classical.propDecidable _)
    (fun hz ↦ (P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map (fun ω ↦ (X ω, Y ω)))
    (fun _ ↦ PMF.pure (0, 0))

private noncomputable def bsgCoupling (P : PMF Ω) (X Y : Ω → G) : PMF (G × G × G × G) :=
  (P.map fun ω ↦ X ω + Y ω).bind fun z ↦
    (condXYOnSum P X Y z).bind fun xy₁ ↦
      (condXYOnSum P X Y z).map fun xy₂ ↦ (xy₁.1, xy₁.2, xy₂.1, xy₂.2)

private lemma isFinSupp_condXYOnSum {P : PMF Ω} (hP : IsFinSupp P) (X Y : Ω → G) (z : G) :
    IsFinSupp (condXYOnSum P X Y z) := by
  classical
  by_cases hz : ∃ ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z}, ω ∈ P.support
  · simp only [condXYOnSum, hz, ↓reduceDIte]
    exact (hP.filter _ hz).map _
  · simp only [condXYOnSum, hz, ↓reduceDIte]
    exact isFinSupp_pure _

private lemma isFinSupp_bsgCoupling {P : PMF Ω} (hP : IsFinSupp P) (X Y : Ω → G) :
    IsFinSupp (bsgCoupling P X Y) :=
  (hP.map _).bind fun z _ ↦
    (isFinSupp_condXYOnSum hP X Y z).bind fun _ _ ↦
      (isFinSupp_condXYOnSum hP X Y z).map _

omit [AddCommGroup G] in
private lemma indicator_preimage_eq_map_apply {α : Type*} (P : PMF α) (f : α → G) (z : G) :
    (∑' a : α, (f ⁻¹' {z}).indicator (⇑P) a) = (P.map f) z := by
  classical
  rw [PMF.map_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : f a = z
  · rw [Set.indicator_of_mem (show a ∈ f ⁻¹' {z} from ha)]; simp [ha.symm]
  · rw [Set.indicator_of_notMem (show a ∉ f ⁻¹' {z} from ha)]; simp [Ne.symm ha]

private lemma condXYOnSum_apply_of_add_eq (P : PMF Ω) (X Y : Ω → G) {z : G}
    (hz : ∃ ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z}, ω ∈ P.support) {x y : G} (hxy : x + y = z) :
    condXYOnSum P X Y z (x, y) =
      (P.map fun ω ↦ (X ω, Y ω)) (x, y) * ((P.map fun ω ↦ X ω + Y ω) z)⁻¹ := by
  classical
  simp only [condXYOnSum, hz, ↓reduceDIte, PMF.map_apply, PMF.filter_apply,
    indicator_preimage_eq_map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω ↦ ?_
  by_cases hω : (x, y) = (X ω, Y ω)
  · have hXω : X ω = x := (Prod.mk.inj hω).1.symm
    have hYω : Y ω = y := (Prod.mk.inj hω).2.symm
    have hmem : ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z} := by
      change X ω + Y ω = z
      rw [hXω, hYω, hxy]
    rw [Set.indicator_of_mem hmem]
    simp [hω]
  · simp [hω]

private lemma condXYOnSum_apply_of_add_ne (P : PMF Ω) (X Y : Ω → G) {z : G}
    (hz : ∃ ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z}, ω ∈ P.support) {x y : G} (hxy : x + y ≠ z) :
    condXYOnSum P X Y z (x, y) = 0 := by
  classical
  simp only [condXYOnSum, hz, ↓reduceDIte, PMF.map_apply, PMF.filter_apply]
  refine Eq.trans (tsum_congr fun ω ↦ ?_) tsum_zero
  by_cases hω : (x, y) = (X ω, Y ω)
  · have hXω : X ω = x := (Prod.mk.inj hω).1.symm
    have hYω : Y ω = y := (Prod.mk.inj hω).2.symm
    have hnmem : ω ∉ (fun ω ↦ X ω + Y ω) ⁻¹' {z} := by
      change X ω + Y ω ≠ z
      rw [hXω, hYω]
      exact hxy
    rw [Set.indicator_of_notMem hnmem]
    simp [hω]
  · simp [hω]

private lemma condXYOnSum_apply_eq_zero_of_support_add_ne (P : PMF Ω) (X Y : Ω → G) {z x y : G}
    (hz0 : (P.map fun ω ↦ X ω + Y ω) z ≠ 0) (hne : x + y ≠ z) :
    condXYOnSum P X Y z (x, y) = 0 := by
  obtain ⟨ω, hω, hZω⟩ := (PMF.mem_support_map_iff (fun ω ↦ X ω + Y ω) P z).1
    (((P.map fun ω ↦ X ω + Y ω).mem_support_iff z).2 hz0)
  exact condXYOnSum_apply_of_add_ne P X Y ⟨ω, hZω, hω⟩ hne

private lemma mem_support_condXYOnSum_add_eq (P : PMF Ω) (X Y : Ω → G) {z : G}
    (hz : ∃ ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z}, ω ∈ P.support) {xy : G × G}
    (hxy : xy ∈ (condXYOnSum P X Y z).support) :
    xy.1 + xy.2 = z := by
  by_contra hne
  exact ((condXYOnSum P X Y z).mem_support_iff xy).1 hxy
    (condXYOnSum_apply_of_add_ne P X Y hz hne)

private lemma bsgCoupling_apply_inner (P : PMF Ω) (X Y : Ω → G) (q : G × G × G × G) :
    bsgCoupling P X Y q =
      ∑' z : G, (P.map fun ω ↦ X ω + Y ω) z *
        (condXYOnSum P X Y z (q.1, q.2.1) * condXYOnSum P X Y z (q.2.2.1, q.2.2.2)) := by
  classical
  simp only [bsgCoupling, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun z ↦ ?_
  congr 1
  rw [tsum_eq_single (q.1, q.2.1)]
  · congr 1
    rw [tsum_eq_single (q.2.2.1, q.2.2.2)]
    · simp
    · intro xy₂ hne
      have hq : q ≠ (q.1, q.2.1, xy₂.1, xy₂.2) := fun h ↦ hne (Prod.ext
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm)
      simp [hq]
  · intro xy₁ hne
    have h2 : (∑' a : G × G,
        @ite ℝ≥0∞ (q = (xy₁.1, xy₁.2, a.1, a.2)) (Classical.propDecidable _)
          (condXYOnSum P X Y z a) 0) = 0 := by
      refine Eq.trans (tsum_congr fun a ↦ ?_) tsum_zero
      have hq : q ≠ (xy₁.1, xy₁.2, a.1, a.2) := fun h ↦ hne (Prod.ext
        (Prod.mk.inj h).1.symm (Prod.mk.inj (Prod.mk.inj h).2).1.symm)
      exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hq
    rw [h2, mul_zero]

private lemma bsgCoupling_apply_of_add_eq (P : PMF Ω) (X Y : Ω → G) {q : G × G × G × G}
    (hsum : q.1 + q.2.1 = q.2.2.1 + q.2.2.2) :
    bsgCoupling P X Y q =
      (P.map fun ω ↦ X ω + Y ω) (q.1 + q.2.1) *
        condXYOnSum P X Y (q.1 + q.2.1) (q.1, q.2.1) *
        condXYOnSum P X Y (q.2.2.1 + q.2.2.2) (q.2.2.1, q.2.2.2) := by
  rw [bsgCoupling_apply_inner, tsum_eq_single (q.1 + q.2.1), hsum]
  · ring
  · intro z hz
    by_cases hz0 : (P.map fun ω ↦ X ω + Y ω) z = 0
    · simp [hz0]
    · simp [condXYOnSum_apply_eq_zero_of_support_add_ne P X Y hz0 (Ne.symm hz)]

private lemma bsgCoupling_apply_of_add_ne (P : PMF Ω) (X Y : Ω → G) {q : G × G × G × G}
    (hsum : q.1 + q.2.1 ≠ q.2.2.1 + q.2.2.2) :
    bsgCoupling P X Y q = 0 := by
  rw [bsgCoupling_apply_inner]
  refine Eq.trans (tsum_congr fun z ↦ ?_) tsum_zero
  by_cases hz0 : (P.map fun ω ↦ X ω + Y ω) z = 0
  · simp [hz0]
  · by_cases h1 : q.1 + q.2.1 = z
    · have h2 : q.2.2.1 + q.2.2.2 ≠ z := fun h ↦ hsum (h1.trans h.symm)
      simp [condXYOnSum_apply_eq_zero_of_support_add_ne P X Y hz0 h2]
    · simp [condXYOnSum_apply_eq_zero_of_support_add_ne P X Y hz0 h1]

private lemma mem_support_bsgCoupling_add_eq (P : PMF Ω) (X Y : Ω → G) {q : G × G × G × G}
    (hq : q ∈ (bsgCoupling P X Y).support) :
    q.1 + q.2.1 = q.2.2.1 + q.2.2.2 := by
  by_contra hne
  exact ((bsgCoupling P X Y).mem_support_iff q).1 hq (bsgCoupling_apply_of_add_ne P X Y hne)

private lemma bind_condXYOnSum (P : PMF Ω) (X Y : Ω → G) :
    (P.map fun ω ↦ X ω + Y ω).bind (condXYOnSum P X Y) = P.map fun ω ↦ (X ω, Y ω) := by
  classical
  refine PMF.ext fun ⟨x, y⟩ ↦ ?_
  rw [PMF.bind_apply, tsum_eq_single (x + y)]
  · by_cases hz0 : (P.map fun ω ↦ X ω + Y ω) (x + y) = 0
    · rw [hz0, zero_mul]
      symm
      rw [(P.map fun ω ↦ (X ω, Y ω)).apply_eq_zero_iff]
      intro hmem
      obtain ⟨ω, hω, hωxy⟩ := (PMF.mem_support_map_iff (fun ω ↦ (X ω, Y ω)) P (x, y)).1 hmem
      have hZ : X ω + Y ω = x + y := by
        rw [(Prod.mk.inj hωxy).1, (Prod.mk.inj hωxy).2]
      have hmemZ : x + y ∈ (P.map fun ω ↦ X ω + Y ω).support :=
        (PMF.mem_support_map_iff (fun ω ↦ X ω + Y ω) P (x + y)).2 ⟨ω, hω, hZ⟩
      exact ((P.map fun ω ↦ X ω + Y ω).mem_support_iff (x + y)).1 hmemZ hz0
    · obtain ⟨ω, hω, hZω⟩ := (PMF.mem_support_map_iff (fun ω ↦ X ω + Y ω) P (x + y)).1
        (((P.map fun ω ↦ X ω + Y ω).mem_support_iff (x + y)).2 hz0)
      rw [condXYOnSum_apply_of_add_eq P X Y ⟨ω, hZω, hω⟩ rfl]
      calc (P.map fun ω ↦ X ω + Y ω) (x + y) *
              ((P.map fun ω ↦ (X ω, Y ω)) (x, y) * ((P.map fun ω ↦ X ω + Y ω) (x + y))⁻¹)
          = (P.map fun ω ↦ (X ω, Y ω)) (x, y) *
              ((P.map fun ω ↦ X ω + Y ω) (x + y) * ((P.map fun ω ↦ X ω + Y ω) (x + y))⁻¹) := by
            ring
        _ = (P.map fun ω ↦ (X ω, Y ω)) (x, y) * 1 := by
            rw [ENNReal.mul_inv_cancel hz0 (PMF.apply_ne_top _ _)]
        _ = (P.map fun ω ↦ (X ω, Y ω)) (x, y) := mul_one _
  · intro z hz
    by_cases hz0 : (P.map fun ω ↦ X ω + Y ω) z = 0
    · simp [hz0]
    · simp [condXYOnSum_apply_eq_zero_of_support_add_ne P X Y hz0 (Ne.symm hz)]

private lemma bsgCoupling_map_fst_pair (P : PMF Ω) (X Y : Ω → G) :
    (bsgCoupling P X Y).map (fun q ↦ (q.1, q.2.1)) = P.map fun ω ↦ (X ω, Y ω) := by
  rw [bsgCoupling, PMF.map_bind]
  have h1 : (fun z : G ↦ ((condXYOnSum P X Y z).bind fun xy₁ ↦
      (condXYOnSum P X Y z).map fun xy₂ ↦ (xy₁.1, xy₁.2, xy₂.1, xy₂.2)).map
        fun q ↦ (q.1, q.2.1)) = condXYOnSum P X Y := by
    ext z : 1
    rw [PMF.map_bind]
    have h2 : (fun xy₁ : G × G ↦ ((condXYOnSum P X Y z).map fun xy₂ ↦
        (xy₁.1, xy₁.2, xy₂.1, xy₂.2)).map fun q ↦ (q.1, q.2.1)) = PMF.pure := by
      ext ⟨a, b⟩ : 1
      rw [PMF.map_comp]
      exact PMF.map_const _ (a, b)
    rw [h2, PMF.bind_pure]
  rw [h1, bind_condXYOnSum]

private lemma bsgCoupling_map_snd_pair (P : PMF Ω) (X Y : Ω → G) :
    (bsgCoupling P X Y).map (fun q ↦ (q.2.2.1, q.2.2.2)) = P.map fun ω ↦ (X ω, Y ω) := by
  rw [bsgCoupling, PMF.map_bind]
  have h1 : (fun z : G ↦ ((condXYOnSum P X Y z).bind fun xy₁ ↦
      (condXYOnSum P X Y z).map fun xy₂ ↦ (xy₁.1, xy₁.2, xy₂.1, xy₂.2)).map
        fun q ↦ (q.2.2.1, q.2.2.2)) = condXYOnSum P X Y := by
    ext z : 1
    rw [PMF.map_bind]
    have h2 : (fun xy₁ : G × G ↦ ((condXYOnSum P X Y z).map fun xy₂ ↦
        (xy₁.1, xy₁.2, xy₂.1, xy₂.2)).map fun q ↦ (q.2.2.1, q.2.2.2)) =
        fun _ ↦ condXYOnSum P X Y z := by
      ext _ : 1
      rw [PMF.map_comp]
      exact PMF.map_id _
    rw [h2, PMF.bind_const]
  rw [h1, bind_condXYOnSum]

private lemma bsgCoupling_marginals (P : PMF Ω) (X Y : Ω → G) :
    (bsgCoupling P X Y).map (fun q ↦ q.1) = P.map X ∧
    (bsgCoupling P X Y).map (fun q ↦ q.2.2.1) = P.map X ∧
    (bsgCoupling P X Y).map (fun q ↦ q.2.1) = P.map Y ∧
    (bsgCoupling P X Y).map (fun q ↦ q.2.2.2) = P.map Y ∧
    (bsgCoupling P X Y).map (fun q ↦ q.1 + q.2.1) = P.map fun ω ↦ X ω + Y ω := by
  have h12 := bsgCoupling_map_fst_pair P X Y
  have h34 := bsgCoupling_map_snd_pair P X Y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) h12
  · simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) h34
  · simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.snd) h12
  · simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.snd) h34
  · simpa [PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun p : G × G ↦ p.1 + p.2) h12

private lemma bsgCoupling_filter_sum (P : PMF Ω) (X Y : Ω → G) {z : G}
    (hzQ : ∃ q ∈ (fun q : G × G × G × G ↦ q.1 + q.2.1) ⁻¹' {z}, q ∈ (bsgCoupling P X Y).support) :
    (bsgCoupling P X Y).filter ((fun q : G × G × G × G ↦ q.1 + q.2.1) ⁻¹' {z}) hzQ =
      ((condXYOnSum P X Y z).prod (condXYOnSum P X Y z)).map
        fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2) := by
  classical
  have hmS := (bsgCoupling_marginals P X Y).2.2.2.2
  obtain ⟨q₀, hq₀Z, hq₀S⟩ := hzQ
  have hzQ0 : ((bsgCoupling P X Y).map fun q ↦ q.1 + q.2.1) z ≠ 0 :=
    (((bsgCoupling P X Y).map fun q ↦ q.1 + q.2.1).mem_support_iff z).1
      ((PMF.mem_support_map_iff _ _ z).2 ⟨q₀, hq₀S, show q₀.1 + q₀.2.1 = z from hq₀Z⟩)
  have hzP0 : (P.map fun ω ↦ X ω + Y ω) z ≠ 0 := hmS ▸ hzQ0
  refine PMF.ext fun q ↦ ?_
  simp only [PMF.filter_apply, PMF.map_apply, PMF.prod_apply]
  have hrhs :
      (∑' a : (G × G) × (G × G),
        @ite ℝ≥0∞ (q = (a.1.1, a.1.2, a.2.1, a.2.2)) (Classical.propDecidable _)
          (condXYOnSum P X Y z a.1 * condXYOnSum P X Y z a.2) 0) =
      condXYOnSum P X Y z (q.1, q.2.1) *
        condXYOnSum P X Y z (q.2.2.1, q.2.2.2) := by
    rw [tsum_eq_single ((q.1, q.2.1), (q.2.2.1, q.2.2.2))]
    · simp
    · intro p hp
      have hne : q ≠ (p.1.1, p.1.2, p.2.1, p.2.2) := fun h ↦ hp (Prod.ext
        (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj (Prod.mk.inj h).2).1.symm)
        (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm))
      exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hne
  have hdenom :
      (∑' a : G × G × G × G,
        ((fun q : G × G × G × G ↦ q.1 + q.2.1) ⁻¹' {z}).indicator (⇑(bsgCoupling P X Y)) a) =
      (P.map fun ω ↦ X ω + Y ω) z := by
    rw [indicator_preimage_eq_map_apply, hmS]
  rw [hdenom]
  refine Eq.trans ?_ hrhs.symm
  by_cases hqz : q.1 + q.2.1 = z
  · have hmem : q ∈ (fun q : G × G × G × G ↦ q.1 + q.2.1) ⁻¹' {z} := hqz
    rw [Set.indicator_of_mem hmem]
    by_cases h12 : q.1 + q.2.1 = q.2.2.1 + q.2.2.2
    · rw [bsgCoupling_apply_of_add_eq P X Y h12, ← h12, hqz]
      calc ((P.map fun ω ↦ X ω + Y ω) z *
              condXYOnSum P X Y z (q.1, q.2.1) *
              condXYOnSum P X Y z (q.2.2.1, q.2.2.2)) *
              ((P.map fun ω ↦ X ω + Y ω) z)⁻¹
          = condXYOnSum P X Y z (q.1, q.2.1) *
              condXYOnSum P X Y z (q.2.2.1, q.2.2.2) *
              ((P.map fun ω ↦ X ω + Y ω) z * ((P.map fun ω ↦ X ω + Y ω) z)⁻¹) := by
            ring
        _ = condXYOnSum P X Y z (q.1, q.2.1) *
              condXYOnSum P X Y z (q.2.2.1, q.2.2.2) * 1 := by
            rw [ENNReal.mul_inv_cancel hzP0 (PMF.apply_ne_top _ _)]
        _ = condXYOnSum P X Y z (q.1, q.2.1) *
              condXYOnSum P X Y z (q.2.2.1, q.2.2.2) := mul_one _
    · have h2 : q.2.2.1 + q.2.2.2 ≠ z := fun h ↦ h12 (hqz.trans h.symm)
      rw [bsgCoupling_apply_of_add_ne P X Y h12,
        condXYOnSum_apply_eq_zero_of_support_add_ne P X Y hzP0 h2]
      simp
  · have hnmem : q ∉ (fun q : G × G × G × G ↦ q.1 + q.2.1) ⁻¹' {z} := hqz
    rw [Set.indicator_of_notMem hnmem,
      condXYOnSum_apply_eq_zero_of_support_add_ne P X Y hzP0 hqz]
    simp

private lemma fiber_diff_entropy_eq_ruzsaDist (P : PMF Ω) (hP : IsFinSupp P) (X Y : Ω → G)
    {z : G} (hz : ∃ ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z}, ω ∈ P.support)
    (hzQ : ∃ q ∈ (fun q : G × G × G × G ↦ q.1 + q.2.1) ⁻¹' {z}, q ∈ (bsgCoupling P X Y).support) :
    entropyPMF (((bsgCoupling P X Y).filter
        ((fun q : G × G × G × G ↦ q.1 + q.2.1) ⁻¹' {z}) hzQ).map
      fun q ↦ q.1 - q.2.2.1) =
      ruzsaDistPMF ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map X)
        ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map Y) +
        (1 / 2 : ℝ) * entropyPMF ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map X) +
        (1 / 2 : ℝ) * entropyPMF ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map Y) := by
  classical
  set c := condXYOnSum P X Y z
  have hc : IsFinSupp c := isFinSupp_condXYOnSum hP X Y z
  have hmapW :
      (((bsgCoupling P X Y).filter
          ((fun q : G × G × G × G ↦ q.1 + q.2.1) ⁻¹' {z}) hzQ).map
        fun q ↦ q.1 - q.2.2.1) =
      (c.prod c).map fun p : (G × G) × (G × G) ↦ p.1.1 - p.2.1 := by
    rw [bsgCoupling_filter_sum P X Y hzQ, PMF.map_comp]
    rfl
  have hshift :
      (c.prod c).map (fun p : (G × G) × (G × G) ↦ p.1.1 - p.2.1) =
      ((c.prod c).map (fun p : (G × G) × (G × G) ↦ p.1.1 + p.2.2)).map (fun g ↦ g - z) := by
    refine PMF.ext fun w ↦ ?_
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p ∈ (c.prod c).support
    · obtain ⟨hp1, hp2⟩ := (mem_support_prod_pmf c c p).1 hp
      have h2 : p.2.1 + p.2.2 = z := mem_support_condXYOnSum_add_eq P X Y hz hp2
      have heq : (p.1.1 + p.2.2) - z = p.1.1 - p.2.1 := by
        rw [← h2]
        abel
      simp [Function.comp_apply, heq]
    · simp [((c.prod c).apply_eq_zero_iff p).mpr hp]
  have hent_shift :
      entropyPMF ((c.prod c).map fun p : (G × G) × (G × G) ↦ p.1.1 - p.2.1) =
      entropyPMF ((c.prod c).map fun p : (G × G) × (G × G) ↦ p.1.1 + p.2.2) := by
    rw [hshift]
    exact entropyPMF_map_of_injOn ((hc.prod hc).map _) (sub_left_injective).injOn
  have hpX : (P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map X = c.map Prod.fst := by
    simp only [c, condXYOnSum, hz, ↓reduceDIte, PMF.map_comp]; rfl
  have hpY : (P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map Y = c.map Prod.snd := by
    simp only [c, condXYOnSum, hz, ↓reduceDIte, PMF.map_comp]; rfl
  have hprod_proj :
      (c.map Prod.fst).prod (c.map Prod.snd) =
      (c.prod c).map (Prod.map Prod.fst Prod.snd) := by
    refine PMF.ext fun ⟨a, b⟩ ↦ ?_
    simp only [PMF.prod_apply, PMF.map_apply]
    rw [← ENNReal.tsum_mul_right, tsum_prod (f := fun (u v : G × G) ↦
      @ite ℝ≥0∞ ((a, b) = Prod.map Prod.fst Prod.snd (u, v)) (Classical.propDecidable _)
        (c u * c v) 0)]
    refine tsum_congr fun u ↦ ?_
    rw [← ENNReal.tsum_mul_left
      (f := fun v : G × G ↦ @ite ℝ≥0∞ (b = v.2) (Classical.propDecidable _) (c v) 0)]
    congr 1
    funext v
    by_cases ha : a = u.1
    · by_cases hb : b = v.2
      · simp [ha, hb]
      · simp [hb]
    · simp [ha]
  have hsum_proj :
      ((c.prod c).map fun p : (G × G) × (G × G) ↦ p.1.1 + p.2.2) =
      (((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map X).prod
        ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map Y)).map fun u ↦ u.1 + u.2 := by
    rw [hpX, hpY, hprod_proj, PMF.map_comp]
    rfl
  have hrdef :
      ruzsaDistPMF ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map X)
        ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map Y) =
      entropyPMF ((((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map X).prod
        ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map Y)).map fun u ↦ u.1 + u.2) -
        (1 / 2 : ℝ) * entropyPMF ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map X) -
        (1 / 2 : ℝ) * entropyPMF ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map Y) := rfl
  rw [hmapW, hent_shift, hsum_proj, hrdef]
  ring

/-- **Entropic Balog--Szemerédi--Gowers inequality** (`Proposition \label{ruzsa-calculus}`
`\ref{rc-iv}`): for finitely supported $G$-valued random variables $X, Y$,
$$\sum_{z \in \mathrm{supp}(p_{X+Y})} p_{X+Y}(z)\,
  \mathrm{d}[(X \mid X + Y = z); (Y \mid X + Y = z)]
  \le 3\,\mathbf{I}[X : Y] + 2\,\mathbf{H}[X + Y] - \mathbf{H}[X] - \mathbf{H}[Y].$$ -/
theorem sum_fiber_ruzsaDist_le {P : PMF Ω} (hP : IsFinSupp P) (X Y : Ω → G) :
    ∑ z ∈ (hP.map fun ω ↦ X ω + Y ω).toFinset,
      @dite ℝ (∃ ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
        (fun hz ↦ ((P.map fun ω ↦ X ω + Y ω) z).toReal *
          ruzsaDistPMF ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map X)
            ((P.filter ((fun ω ↦ X ω + Y ω) ⁻¹' {z}) hz).map Y))
        (fun _ ↦ 0) ≤
      3 * mutualInfoRV P X Y + 2 * entropyRV P (fun ω ↦ X ω + Y ω) -
        entropyRV P X - entropyRV P Y := by
  classical
  let Z : Ω → G := fun ω ↦ X ω + Y ω
  let Q : PMF (G × G × G × G) := bsgCoupling P X Y
  have hQ : IsFinSupp Q := isFinSupp_bsgCoupling hP X Y
  obtain ⟨hmX1, hmX2, hmY1, hmY2, hmS'⟩ := bsgCoupling_marginals P X Y
  let U : G × G × G × G → G := fun q ↦ q.1
  let V : G × G × G × G → G := fun q ↦ q.2.2.2
  let W : G × G × G × G → G := fun q ↦ q.1 - q.2.2.1
  let S : G × G × G × G → G := fun q ↦ q.1 + q.2.1
  have hmS : Q.map S = P.map Z := hmS'
  have hcmi := condMutualInfoRV_nonneg_of_isFinSupp hQ U V W
  rw [condMutualInfoRV_eq_joint] at hcmi
  have hUW : entropyRV Q (fun q ↦ (U q, W q)) ≤ 2 * entropyRV P X := by
    have hbij : (fun q ↦ (U q, W q)) =
        (fun p : G × G ↦ (p.1, p.1 - p.2)) ∘ (fun q ↦ (q.1, q.2.2.1)) := rfl
    have hinj : Function.Injective (fun p : G × G ↦ (p.1, p.1 - p.2)) := by
      intro a b h
      have h1 : a.1 = b.1 := (Prod.mk.inj h).1
      have h2 : a.1 - a.2 = b.1 - b.2 := (Prod.mk.inj h).2
      rw [h1] at h2
      exact Prod.ext h1 (sub_right_inj.mp h2)
    have hmi := mutualInfoRV_nonneg_of_isFinSupp hQ (fun q ↦ q.1) (fun q ↦ q.2.2.1)
    have hmidef : mutualInfoRV Q (fun q ↦ q.1) (fun q ↦ q.2.2.1) =
        entropyRV Q (fun q ↦ q.1) + entropyRV Q (fun q ↦ q.2.2.1) -
          entropyRV Q (fun q ↦ (q.1, q.2.2.1)) := rfl
    rw [hmidef, entropyRV_eq_of_map_eq hmX1, entropyRV_eq_of_map_eq hmX2] at hmi
    rw [hbij, entropyRV_comp_of_injOn Q hQ hinj.injOn]
    linarith
  have hVW : entropyRV Q (fun q ↦ (V q, W q)) ≤ 2 * entropyRV P Y := by
    have hmap : Q.map (fun q ↦ (V q, W q)) =
        (Q.map fun q ↦ (q.2.1, q.2.2.2)).map (fun p : G × G ↦ (p.2, p.2 - p.1)) := by
      refine PMF.ext fun ab ↦ ?_
      rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun q ↦ ?_
      by_cases hq : q ∈ Q.support
      · have hadd : q.1 + q.2.1 = q.2.2.1 + q.2.2.2 := mem_support_bsgCoupling_add_eq P X Y hq
        have hW : q.1 - q.2.2.1 = q.2.2.2 - q.2.1 :=
          sub_eq_sub_iff_add_eq_add.mpr (by rw [hadd, add_comm])
        simp [V, W, Function.comp_apply, hW]
      · simp [(Q.apply_eq_zero_iff q).mpr hq]
    have hinj : Function.Injective (fun p : G × G ↦ (p.2, p.2 - p.1)) := by
      intro a b h
      have h2 : a.2 = b.2 := (Prod.mk.inj h).1
      have h1 : a.2 - a.1 = b.2 - b.1 := (Prod.mk.inj h).2
      rw [h2] at h1
      exact Prod.ext (sub_right_inj.mp h1) h2
    have hmi := mutualInfoRV_nonneg_of_isFinSupp hQ (fun q ↦ q.2.1) (fun q ↦ q.2.2.2)
    have hmidef : mutualInfoRV Q (fun q ↦ q.2.1) (fun q ↦ q.2.2.2) =
        entropyRV Q (fun q ↦ q.2.1) + entropyRV Q (fun q ↦ q.2.2.2) -
          entropyRV Q (fun q ↦ (q.2.1, q.2.2.2)) := rfl
    rw [hmidef, entropyRV_eq_of_map_eq hmY1, entropyRV_eq_of_map_eq hmY2] at hmi
    change entropyPMF (Q.map fun q ↦ (V q, W q)) ≤ 2 * entropyRV P Y
    rw [hmap, entropyPMF_map_of_injOn (hQ.map _) hinj.injOn]
    change entropyRV Q (fun q ↦ (q.2.1, q.2.2.2)) ≤ 2 * entropyRV P Y
    linarith
  have hUVW : entropyRV Q (fun q ↦ ((U q, V q), W q)) = entropyPMF Q := by
    change entropyPMF (Q.map fun q ↦ ((U q, V q), W q)) = entropyPMF Q
    refine entropyPMF_map_of_injOn hQ fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
    have h1 : q₁.1 = q₂.1 := (Prod.mk.inj (Prod.mk.inj heq).1).1
    have h4 : q₁.2.2.2 = q₂.2.2.2 := (Prod.mk.inj (Prod.mk.inj heq).1).2
    have hW : q₁.1 - q₁.2.2.1 = q₂.1 - q₂.2.2.1 := (Prod.mk.inj heq).2
    rw [h1] at hW
    have h3 : q₁.2.2.1 = q₂.2.2.1 := sub_right_inj.mp hW
    have ha1 := mem_support_bsgCoupling_add_eq P X Y hq₁
    have ha2 := mem_support_bsgCoupling_add_eq P X Y hq₂
    have h2 : q₁.2.1 = q₂.2.1 := add_left_cancel (a := q₁.1) (by
      rw [ha1, h1, ha2, h3, h4])
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  have hHQ : entropyPMF Q = 2 * entropyRV P (fun ω ↦ (X ω, Y ω)) - entropyRV P Z := by
    have hid : entropyPMF Q = entropyRV Q (fun q ↦ (id q, S q)) := by
      have hid0 : entropyRV Q id = entropyPMF Q := by
        change entropyPMF (Q.map id) = entropyPMF Q
        rw [PMF.map_id]
      rw [← hid0]
      exact (entropyRV_comp_of_injOn Q hQ fun _ _ _ _ h ↦ (Prod.mk.inj h).1).symm
    rw [hid, entropyRV_prod_eq_add_condEntropyRV Q id S, entropyRV_eq_of_map_eq hmS,
      condEntropyRV_eq_sum_fiber_of_isFinSupp hQ id S]
    have hfibXY := condEntropyRV_eq_sum_fiber_of_isFinSupp hP (fun ω ↦ (X ω, Y ω)) Z
    have hfinZ : (hQ.map S).toFinset = (hP.map Z).toFinset := by
      ext z; simp [hmS]
    rw [hfinZ]
    have hsum_eq :
        (∑ z ∈ (hP.map Z).toFinset,
          @dite ℝ (∃ q ∈ S ⁻¹' {z}, q ∈ Q.support) (Classical.propDecidable _)
            (fun hzQ ↦ ((Q.map S) z).toReal *
              entropyPMF ((Q.filter (S ⁻¹' {z}) hzQ).map id))
            (fun _ ↦ 0)) =
        2 * condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z := by
      rw [hfibXY, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz0 : (P.map Z) z ≠ 0 :=
        ((P.map Z).mem_support_iff z).mp ((hP.map Z).mem_toFinset.mp hz)
      obtain ⟨ω₀, hω₀, hZω₀⟩ := (PMF.mem_support_map_iff Z P z).1
        (((P.map Z).mem_support_iff z).2 hz0)
      have hzQ0 : (Q.map S) z ≠ 0 := hmS.symm ▸ hz0
      obtain ⟨q₀, hq₀, hSq₀⟩ := (PMF.mem_support_map_iff S Q z).1
        (((Q.map S).mem_support_iff z).2 hzQ0)
      have hneP : ∃ ω ∈ Z ⁻¹' {z}, ω ∈ P.support := ⟨ω₀, hZω₀, hω₀⟩
      have hneQ : ∃ q ∈ S ⁻¹' {z}, q ∈ Q.support := ⟨q₀, hSq₀, hq₀⟩
      simp only [hneP, hneQ, ↓reduceDIte, hmS]
      have hfilt : (Q.filter (S ⁻¹' {z}) hneQ).map id =
          ((condXYOnSum P X Y z).prod (condXYOnSum P X Y z)).map
            fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2) := by
        rw [PMF.map_id]
        exact bsgCoupling_filter_sum P X Y hneQ
      have hinj4 : Function.Injective
          (fun p : (G × G) × (G × G) ↦ (p.1.1, p.1.2, p.2.1, p.2.2)) := by
        intro a b h
        exact Prod.ext
          (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
          (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)
      have hneP' : ∃ ω ∈ (fun ω ↦ X ω + Y ω) ⁻¹' {z}, ω ∈ P.support := hneP
      have hc_eq : condXYOnSum P X Y z =
          (P.filter (Z ⁻¹' {z}) hneP).map (fun ω ↦ (X ω, Y ω)) := by
        simp only [condXYOnSum, hneP', ↓reduceDIte]
        rfl
      have hc_supp := isFinSupp_condXYOnSum hP X Y z
      rw [hfilt, entropyPMF_map_of_injOn (hc_supp.prod hc_supp) hinj4.injOn,
        entropyPMF_prod hc_supp hc_supp, hc_eq]
      ring
    have hcondXY : condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z =
        entropyRV P (fun ω ↦ (X ω, Y ω)) - entropyRV P Z := by
      have hce : condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z =
          entropyRV P (fun ω ↦ ((X ω, Y ω), Z ω)) - entropyRV P Z := rfl
      have hinjZ : Function.Injective (fun p : G × G ↦ (p, p.1 + p.2)) :=
        fun _ _ h ↦ (Prod.mk.inj h).1
      rw [hce, show (fun ω ↦ ((X ω, Y ω), Z ω)) =
        (fun p : G × G ↦ (p, p.1 + p.2)) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
        entropyRV_comp_of_injOn P hP hinjZ.injOn]
    rw [hsum_eq, hcondXY]
    ring
  have hW_ge :
      (∑ z ∈ (hP.map Z).toFinset,
        @dite ℝ (∃ ω ∈ Z ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hz ↦ ((P.map Z) z).toReal *
            ruzsaDistPMF ((P.filter (Z ⁻¹' {z}) hz).map X)
              ((P.filter (Z ⁻¹' {z}) hz).map Y))
          (fun _ ↦ 0)) +
      (1 / 2 : ℝ) * condEntropyRV P X Z + (1 / 2 : ℝ) * condEntropyRV P Y Z ≤
      entropyRV Q W := by
    have hle := condEntropyRV_le_entropyRV_of_isFinSupp hQ W S
    rw [condEntropyRV_eq_sum_fiber_of_isFinSupp hQ W S] at hle
    have hfinZ : (hQ.map S).toFinset = (hP.map Z).toFinset := by
      ext z; simp [hmS]
    rw [hfinZ] at hle
    have hfibX := condEntropyRV_eq_sum_fiber_of_isFinSupp hP X Z
    have hfibY := condEntropyRV_eq_sum_fiber_of_isFinSupp hP Y Z
    have hsumW :
        (∑ z ∈ (hP.map Z).toFinset,
          @dite ℝ (∃ q ∈ S ⁻¹' {z}, q ∈ Q.support) (Classical.propDecidable _)
            (fun hzQ ↦ ((Q.map S) z).toReal *
              entropyPMF ((Q.filter (S ⁻¹' {z}) hzQ).map W))
            (fun _ ↦ 0)) =
        (∑ z ∈ (hP.map Z).toFinset,
          @dite ℝ (∃ ω ∈ Z ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
            (fun hz ↦ ((P.map Z) z).toReal *
              ruzsaDistPMF ((P.filter (Z ⁻¹' {z}) hz).map X)
                ((P.filter (Z ⁻¹' {z}) hz).map Y))
            (fun _ ↦ 0)) +
        (1 / 2 : ℝ) * condEntropyRV P X Z + (1 / 2 : ℝ) * condEntropyRV P Y Z := by
      rw [hfibX, hfibY, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz0 : (P.map Z) z ≠ 0 :=
        ((P.map Z).mem_support_iff z).mp ((hP.map Z).mem_toFinset.mp hz)
      obtain ⟨ω₀, hω₀, hZω₀⟩ := (PMF.mem_support_map_iff Z P z).1
        (((P.map Z).mem_support_iff z).2 hz0)
      have hzQ0 : (Q.map S) z ≠ 0 := hmS.symm ▸ hz0
      obtain ⟨q₀, hq₀, hSq₀⟩ := (PMF.mem_support_map_iff S Q z).1
        (((Q.map S).mem_support_iff z).2 hzQ0)
      have hneP : ∃ ω ∈ Z ⁻¹' {z}, ω ∈ P.support := ⟨ω₀, hZω₀, hω₀⟩
      have hneQ : ∃ q ∈ S ⁻¹' {z}, q ∈ Q.support := ⟨q₀, hSq₀, hq₀⟩
      simp only [hneP, hneQ, ↓reduceDIte, hmS]
      rw [fiber_diff_entropy_eq_ruzsaDist P hP X Y hneP hneQ]
      ring
    linarith
  have hcondX : condEntropyRV P X Z = entropyRV P (fun ω ↦ (X ω, Y ω)) - entropyRV P Z := by
    have hce : condEntropyRV P X Z = entropyRV P (fun ω ↦ (X ω, Z ω)) - entropyRV P Z := rfl
    have hinj : Function.Injective (fun p : G × G ↦ (p.1, p.1 + p.2)) := by
      intro a b h
      have h1 : a.1 = b.1 := (Prod.mk.inj h).1
      have h2 : a.1 + a.2 = b.1 + b.2 := (Prod.mk.inj h).2
      exact Prod.ext h1 (add_left_cancel (a := a.1) (by rw [h2, h1]))
    rw [hce, show (fun ω ↦ (X ω, Z ω)) =
      (fun p : G × G ↦ (p.1, p.1 + p.2)) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
      entropyRV_comp_of_injOn P hP hinj.injOn]
  have hcondY : condEntropyRV P Y Z = entropyRV P (fun ω ↦ (X ω, Y ω)) - entropyRV P Z := by
    have hce : condEntropyRV P Y Z = entropyRV P (fun ω ↦ (Y ω, Z ω)) - entropyRV P Z := rfl
    have hinj : Function.Injective (fun p : G × G ↦ (p.2, p.1 + p.2)) := by
      intro a b h
      have h2 : a.2 = b.2 := (Prod.mk.inj h).1
      have h1 : a.1 + a.2 = b.1 + b.2 := (Prod.mk.inj h).2
      exact Prod.ext (add_right_cancel (b := a.2) (by rw [h1, h2])) h2
    rw [hce, show (fun ω ↦ (Y ω, Z ω)) =
      (fun p : G × G ↦ (p.2, p.1 + p.2)) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
      entropyRV_comp_of_injOn P hP hinj.injOn]
  have hmidef : mutualInfoRV P X Y =
      entropyRV P X + entropyRV P Y - entropyRV P (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hUVW, hHQ] at hcmi
  rw [hcondX, hcondY] at hW_ge
  rw [hmidef]
  change (∑ z ∈ (hP.map Z).toFinset,
      @dite ℝ (∃ ω ∈ Z ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
        (fun hz ↦ ((P.map Z) z).toReal *
          ruzsaDistPMF ((P.filter (Z ⁻¹' {z}) hz).map X)
            ((P.filter (Z ⁻¹' {z}) hz).map Y))
        (fun _ ↦ 0)) ≤
    3 * (entropyRV P X + entropyRV P Y - entropyRV P (fun ω ↦ (X ω, Y ω))) +
      2 * entropyRV P Z - entropyRV P X - entropyRV P Y
  linarith

end EntropicBSG

end Papers.arxiv_2404_02244

end
