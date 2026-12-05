module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2410_00214.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Joint Random Graph Measures, Cylinders, and Moment Inequalities

Probability helpers for independent Erdős–Rényi random graphs `G(U, p)` and `G(V, q)`:

1. `probUnit` and `pairGraphMeasure U V p q = (G(U, p)).prod (G(V, q))`.
2. Exact two-sided cylinder probability `pairGraphMeasure_real_cylinder` and swap symmetry
   `pairGraphMeasure_real_swap`.
3. Second-moment lower bound `second_moment_pos_le_prob`
   (via `ProbabilityTheory.paley_zygmund_pos`), Markov upper bound `prob_count_pos_le_integral`,
   and monotonicity `embeddable_prob_antitone`.

## Main declarations

- `probUnit`, `pairGraphMeasure`, `pairGraphMeasure_def`, `pairGraphMeasure_real_cylinder`,
  `pairGraphMeasure_real_swap`, `second_moment_pos_le_prob`, `prob_count_pos_le_integral`,
  `embeddable_prob_antitone`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{Wrem}` (vi): `embeddable_prob_antitone`.
- `isomphasetr_arxivV2.tex` `\label{CS}`: `second_moment_pos_le_prob`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped Finset ProbabilityTheory

/-- Convert `p ∈ Set.Ioo (0 : ℝ) 1` into `unitInterval`. -/
@[expose] def probUnit {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : unitInterval :=
  ⟨p, hp.1.le, hp.2.le⟩

@[simp]
theorem coe_probUnit {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((probUnit hp : unitInterval) : ℝ) = p := rfl

/-- The joint probability measure of two independent binomial random graphs `G(U, p)` and
`G(V, q)`. -/
@[expose] noncomputable def pairGraphMeasure (U V : Type*)
    (p q : unitInterval) : Measure (SimpleGraph U × SimpleGraph V) :=
  (G(U, p)).prod (G(V, q))

/-- Unfolding lemma for `pairGraphMeasure`. -/
theorem pairGraphMeasure_def (U V : Type*)
    (p q : unitInterval) :
    pairGraphMeasure U V p q = (G(U, p)).prod (G(V, q)) := rfl

instance instIsProbabilityMeasurePairGraphMeasure (U V : Type*) [Countable U] [Countable V]
    (p q : unitInterval) : IsProbabilityMeasure (pairGraphMeasure U V p q) := by
  rw [pairGraphMeasure_def]
  infer_instance

private theorem binomialRandom_real_cylinder {W : Type*} [Finite W] (r : unitInterval)
    {A B : Finset (EdgePair W)} (hdisj : Disjoint A B) :
    (G(W, r)).real {G | (∀ e ∈ A, e.1 ∈ G.edgeSet) ∧ (∀ e ∈ B, e.1 ∉ G.edgeSet)} =
      (r : ℝ) ^ A.card * (1 - (r : ℝ)) ^ B.card := by
  classical
  cases nonempty_fintype W
  rw [← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom W r]
  let A' : Finset (Sym2 W) := A.image Subtype.val
  let B' : Finset (Sym2 W) := B.image Subtype.val
  have hA' : ∀ e ∈ A', ¬ e.IsDiag := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; exact x.2
  have hB' : ∀ e ∈ B', ¬ e.IsDiag := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; exact x.2
  have hd' : Disjoint A' B' :=
    Finset.disjoint_iff_ne.mpr fun x hx y hy hxy ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact Finset.disjoint_left.mp hdisj ha (Subtype.ext hxy ▸ hb)
  have hset : {G : SimpleGraph W | (∀ e ∈ A, e.1 ∈ G.edgeSet) ∧ (∀ e ∈ B, e.1 ∉ G.edgeSet)} =
      {G : SimpleGraph W | (∀ e ∈ A', e ∈ G.edgeSet) ∧ (∀ e ∈ B', e ∉ G.edgeSet)} := by
    ext G
    simp [A', B']
  rw [hset, MeasureTheory.measureReal_def,
    SimpleGraph.inhomogeneousRandomMeasure_cylinder (fun _ ↦ r) hA' hB' hd',
    ENNReal.toReal_ofReal (mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ r.2.1)
      (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr r.2.2))]
  rw [Finset.prod_const, Finset.prod_const,
    Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective]

/-- Real two-sided cylinder probability for independent random graphs `(G(U, p), G(V, q))`. -/
theorem pairGraphMeasure_real_cylinder {U V : Type*} [Finite U] [Finite V]
    (p q : unitInterval) {A₁ B₁ : Finset (EdgePair U)} {A₂ B₂ : Finset (EdgePair V)}
    (hd₁ : Disjoint A₁ B₁) (hd₂ : Disjoint A₂ B₂) :
    (pairGraphMeasure U V p q).real
        {z : SimpleGraph U × SimpleGraph V |
          ((∀ e ∈ A₁, e.1 ∈ z.1.edgeSet) ∧ (∀ e ∈ B₁, e.1 ∉ z.1.edgeSet)) ∧
          ((∀ e ∈ A₂, e.1 ∈ z.2.edgeSet) ∧ (∀ e ∈ B₂, e.1 ∉ z.2.edgeSet))} =
      (p : ℝ) ^ A₁.card * (1 - (p : ℝ)) ^ B₁.card *
        ((q : ℝ) ^ A₂.card * (1 - (q : ℝ)) ^ B₂.card) := by
  classical
  cases nonempty_fintype U
  cases nonempty_fintype V
  let s₁ : Set (SimpleGraph U) :=
    {G | (∀ e ∈ A₁, e.1 ∈ G.edgeSet) ∧ (∀ e ∈ B₁, e.1 ∉ G.edgeSet)}
  let s₂ : Set (SimpleGraph V) :=
    {H | (∀ e ∈ A₂, e.1 ∈ H.edgeSet) ∧ (∀ e ∈ B₂, e.1 ∉ H.edgeSet)}
  have hprod :
      {z : SimpleGraph U × SimpleGraph V |
        ((∀ e ∈ A₁, e.1 ∈ z.1.edgeSet) ∧ (∀ e ∈ B₁, e.1 ∉ z.1.edgeSet)) ∧
        ((∀ e ∈ A₂, e.1 ∈ z.2.edgeSet) ∧ (∀ e ∈ B₂, e.1 ∉ z.2.edgeSet))} = s₁ ×ˢ s₂ := rfl
  rw [hprod, pairGraphMeasure_def, MeasureTheory.measureReal_prod_prod,
    binomialRandom_real_cylinder p hd₁, binomialRandom_real_cylinder q hd₂]

/-- Swapping the two components preserves `pairGraphMeasure` probabilities. -/
theorem pairGraphMeasure_real_swap {U V : Type*} [Finite U] [Finite V]
    (p q : unitInterval) (S : Set (SimpleGraph U × SimpleGraph V)) :
    (pairGraphMeasure U V p q).real S =
      (pairGraphMeasure V U q p).real (Prod.swap ⁻¹' S) := by
  classical
  have hswap : (pairGraphMeasure V U q p).map Prod.swap = pairGraphMeasure U V p q := by
    rw [pairGraphMeasure_def, pairGraphMeasure_def, Measure.prod_swap]
  have hmS : MeasurableSet S := (Set.toFinite S).measurableSet
  rw [← hswap, MeasureTheory.measureReal_def, Measure.map_apply measurable_swap hmS,
    MeasureTheory.measureReal_def]

/-- Second-moment lower bound (`Paley–Zygmund`) for nonnegative random variables on a finite
probability space. -/
theorem second_moment_pos_le_prob {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_nn : ∀ ω, 0 ≤ Z ω) (hpos : 0 < ∫ ω, Z ω ∂P) :
    (∫ ω, Z ω ∂P) ^ 2 / (∫ ω, Z ω ^ 2 ∂P) ≤ P.real {ω | 0 < Z ω} :=
  ProbabilityTheory.paley_zygmund_pos (MemLp.of_discrete)
    (Filter.Eventually.of_forall hZ_nn) hpos

/-- Markov upper bound for a natural-number random variable on a finite probability space. -/
theorem prob_count_pos_le_integral {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℕ) :
    P.real {ω | 0 < Z ω} ≤ ∫ ω, (Z ω : ℝ) ∂P := by
  classical
  have hind : ∀ ω : Ω, ({ω' : Ω | 0 < Z ω'}).indicator (1 : Ω → ℝ) ω ≤ (Z ω : ℝ) := by
    intro ω
    by_cases h : 0 < Z ω
    · simp only [Set.indicator_of_mem (show ω ∈ {ω' | 0 < Z ω'} from h), Pi.one_apply]
      exact_mod_cast h
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω' | 0 < Z ω'} from h)]
      exact Nat.cast_nonneg _
  have hm : MeasurableSet {ω : Ω | 0 < Z ω} := (Set.toFinite _).measurableSet
  calc
    P.real {ω | 0 < Z ω} = ∫ ω, ({ω' : Ω | 0 < Z ω'}).indicator (1 : Ω → ℝ) ω ∂P := by
      rw [integral_indicator_one hm]
    _ ≤ ∫ ω, (Z ω : ℝ) ∂P := by
      exact integral_mono (Integrable.of_finite) (Integrable.of_finite) hind

/-- Remark `Wrem` (vi): `P(X_m is embeddable in Y_n)` is antitone in `m`. -/
theorem embeddable_prob_antitone (m n : ℕ) (p q : unitInterval) :
    (pairGraphMeasure (Fin (m + 1)) (Fin n) p q).real {z | IsEmbeddable z.1 z.2} ≤
      (pairGraphMeasure (Fin m) (Fin n) p q).real {z | IsEmbeddable z.1 z.2} := by
  classical
  let ι : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
  let proj : SimpleGraph (Fin (m + 1)) → SimpleGraph (Fin m) := SimpleGraph.comap ι
  have hmp : MeasurePreserving proj G(Fin (m + 1), p) G(Fin m, p) := by
    have hmap : G(Fin (m + 1), p).map proj = G(Fin m, p) := by
      ext A hA
      have hfin : A.Finite := Set.toFinite A
      rw [Measure.map_apply (SimpleGraph.measurable_comap ι) hA]
      rw [← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom (Fin (m + 1)) p,
        ← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom (Fin m) p]
      have hsingle : ∀ G : SimpleGraph (Fin m),
          (SimpleGraph.inhomogeneousRandomMeasure (Fin (m + 1)) (fun _ ↦ p)) (proj ⁻¹' {G}) =
            (SimpleGraph.inhomogeneousRandomMeasure (Fin m) (fun _ ↦ p)) {G} := by
        intro G
        let A₀ : Finset (Sym2 (Fin (m + 1))) :=
          ((nonDiagSym2Finset (Fin m)).filter (· ∈ G.edgeSet)).map
            ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩
        let B₀ : Finset (Sym2 (Fin (m + 1))) :=
          ((nonDiagSym2Finset (Fin m)).filter (· ∉ G.edgeSet)).map
            ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩
        have hA₀ : ∀ e ∈ A₀, ¬ e.IsDiag := by
          intro e he
          rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
          have hxnd := mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp hx).1
          simpa [Sym2.isDiag_map ι.injective] using hxnd
        have hB₀ : ∀ e ∈ B₀, ¬ e.IsDiag := by
          intro e he
          rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
          have hxnd := mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp hx).1
          simpa [Sym2.isDiag_map ι.injective] using hxnd
        have hd₀ : Disjoint A₀ B₀ := by
          rw [Finset.disjoint_left]
          intro e heA heB
          rcases Finset.mem_map.mp heA with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp heB with ⟨b, hb, hba⟩
          have hab := Sym2.map.injective ι.injective hba
          subst hab
          exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
        have hpre : proj ⁻¹' {G} =
            {H : SimpleGraph (Fin (m + 1)) |
              (∀ e ∈ A₀, e ∈ H.edgeSet) ∧ (∀ e ∈ B₀, e ∉ H.edgeSet)} := by
          ext H
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            SimpleGraph.ext_iff, funext_iff, proj, SimpleGraph.comap_adj, eq_iff_iff]
          constructor
          · intro hH
            refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
            · rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
              induction x using Sym2.ind with | _ a b =>
              simp only [Finset.mem_filter, mem_edgeSet] at hx ⊢
              exact (hH a b).mpr hx.2
            · rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
              induction x using Sym2.ind with | _ a b =>
              simp only [Finset.mem_filter, mem_edgeSet] at hx ⊢
              exact mt (hH a b).mp hx.2
          · rintro ⟨h1, h2⟩ a b
            by_cases hab : a = b
            · subst hab; simp
            · have hsnd : ¬ (s(a, b) : Sym2 (Fin m)).IsDiag := by simpa using hab
              constructor
              · intro hadj
                by_contra hnot
                have hm : s(ι a, ι b) ∈ B₀ := by
                  refine Finset.mem_map.mpr ⟨s(a, b), Finset.mem_filter.mpr ?_, Sym2.map_mk _ _ _⟩
                  exact ⟨mem_nonDiagSym2Finset_iff.mpr hsnd, by simpa [mem_edgeSet] using hnot⟩
                exact h2 _ hm (by simpa [mem_edgeSet] using hadj)
              · intro hadj
                have hm : s(ι a, ι b) ∈ A₀ := by
                  refine Finset.mem_map.mpr ⟨s(a, b), Finset.mem_filter.mpr ?_, Sym2.map_mk _ _ _⟩
                  exact ⟨mem_nonDiagSym2Finset_iff.mpr hsnd, by simpa [mem_edgeSet] using hadj⟩
                simpa [mem_edgeSet] using h1 _ hm
        rw [hpre, SimpleGraph.inhomogeneousRandomMeasure_cylinder (fun _ ↦ p) hA₀ hB₀ hd₀,
          SimpleGraph.inhomogeneousRandomMeasure_singleton,
          SimpleGraph.inhomogeneousWeight_const, Finset.prod_const, Finset.prod_const]
        have hcardA : A₀.card = G.edgeSet.ncard := by
          rw [Finset.card_map, Set.ncard_eq_toFinset_card G.edgeSet (Set.toFinite _)]
          congr 1; ext e
          simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, Set.Finite.mem_toFinset]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩
        have hcardB : B₀.card = (Fintype.card (Fin m)).choose 2 - G.edgeSet.ncard := by
          rw [Finset.card_map]
          have hc := card_nonDiagSym2Finset (Fin m)
          have hpart := (nonDiagSym2Finset (Fin m)).card_filter_add_card_filter_not (· ∈ G.edgeSet)
          have hcard1 : ((nonDiagSym2Finset (Fin m)).filter (· ∈ G.edgeSet)).card =
              G.edgeSet.ncard := by
            rw [Set.ncard_eq_toFinset_card G.edgeSet (Set.toFinite _)]
            congr 1; ext e
            simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, Set.Finite.mem_toFinset]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩
          omega
        rw [hcardA, hcardB]
      have hpre_eq : proj ⁻¹' A = ⋃ G ∈ hfin.toFinset, proj ⁻¹' {G} := by
        ext H; simp
      rw [hpre_eq, measure_biUnion_finset]
      · simp_rw [hsingle]
        rw [← measure_biUnion_finset (fun G₁ _ G₂ _ hne ↦ by simp [hne])
          (fun _ _ ↦ (Set.toFinite _).measurableSet)]
        congr 1; ext G; simp
      · intro G₁ _ G₂ _ hne
        change Disjoint (proj ⁻¹' {G₁}) (proj ⁻¹' {G₂})
        rw [Set.disjoint_left]
        intro H h₁ h₂
        exact hne ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂))
      · intro _ _; exact (Set.toFinite _).measurableSet
    exact ⟨SimpleGraph.measurable_comap ι, hmap⟩
  have hprod_mp : MeasurePreserving (Prod.map proj id)
      (pairGraphMeasure (Fin (m + 1)) (Fin n) p q)
      (pairGraphMeasure (Fin m) (Fin n) p q) :=
    hmp.prod (MeasurePreserving.id _)
  have hsub : {z : SimpleGraph (Fin (m + 1)) × SimpleGraph (Fin n) | IsEmbeddable z.1 z.2} ⊆
      Prod.map proj id ⁻¹'
        {z : SimpleGraph (Fin m) × SimpleGraph (Fin n) | IsEmbeddable z.1 z.2} := by
    rintro ⟨X, Y⟩ hXY
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [Set.mem_ofPred_eq, isEmbeddable_iff] at hXY
    rcases hXY with ⟨φ⟩
    exact ⟨⟨ι.trans φ.toEmbedding, fun {a b} ↦ by
      simp [proj, SimpleGraph.comap_adj]⟩⟩
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  have hm := (Set.toFinite
    {z : SimpleGraph (Fin m) × SimpleGraph (Fin n) | IsEmbeddable z.1 z.2}).measurableSet
  calc
    (pairGraphMeasure (Fin (m + 1)) (Fin n) p q {z | IsEmbeddable z.1 z.2}).toReal
        ≤ (pairGraphMeasure (Fin (m + 1)) (Fin n) p q
            (Prod.map proj id ⁻¹' {z | IsEmbeddable z.1 z.2})).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = (pairGraphMeasure (Fin m) (Fin n) p q {z | IsEmbeddable z.1 z.2}).toReal := by
      rw [← hprod_mp.map_eq, Measure.map_apply hprod_mp.measurable hm]

end Papers.arxiv_2410_00214
