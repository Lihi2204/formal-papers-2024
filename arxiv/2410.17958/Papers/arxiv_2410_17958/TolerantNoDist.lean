module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.TolerantDist

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.McDiarmid.Independent

/-!
# Section 5 (Part 2): Proposition 22 (`prop:tolerant-no-distance`) and Parameter Separation

This module completes §5.2 (`sections/anindya-distance-to-convexity.tex:50-172`) of
`arXiv:2410.17958`:

* **Selected unique-flap concentration (`tolerantSelectedUnion`,
  `tolerantSelectedUnion_concentration`)**: shows $\sum_{i \in P} \mathrm{Vol}(U_i) \ge 0.45 \cdot
  \mathbb{E}[\mathrm{Vol}(\bigsqcup_{i=1}^N U_i)]$ with probability $1 - o(1)$ via McDiarmid's
  inequality on the independent pairs $(g_i, P_i)_{i \in [N]}$.
* **Proposition 22 (`prop:tolerant-no-distance`, `anindya-distance-to-convexity.tex:57-100`)**:
  `tolerantEps2`, `prop_tolerant_no_distance`, and `exists_measurable_goodNo_tolerant`.
* **Parameter setting (`eq:constants`, `eq:make-me-constant`)**: both the per-$n$ gap at
  $c_1 = 1/100$ (`tolerantEps_gap_paper_constants`) and uniform $n$-independent constants
  $0 < \varepsilon_1^\star < \varepsilon_2^\star < 1/2$ (`tolerantConstEps_bounds`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Concentration of $\sum_{i \in P} \mathrm{Vol}(U_i)$
(`anindya-distance-to-convexity.tex:95-99`) -/

/-- Disjoint union $\bigsqcup_{i \in P} U_i$ of unique flaps selected by $P : \mathrm{Fin}\ N \to
\mathrm{Bool}$. -/
@[expose]
noncomputable def tolerantSelectedUnion {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) (P : Fin N → Bool) :
    Set (Euc n) :=
  ⋃ (i : Fin N) (_ : P i = true), nazarovUniqueFlap r g i

theorem measurableSet_tolerantSelectedUnion {n N : ℕ} (r : ℝ) (g : Fin N → Euc n)
    (P : Fin N → Bool) : MeasurableSet (tolerantSelectedUnion r g P) :=
  MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_nazarovUniqueFlap r g i

theorem measurableSet_uncurry_tolerantSelectedUnion (n N : ℕ) (r : ℝ) :
    MeasurableSet
      {q : ((Fin N → Euc n) × (Fin N → Bool)) × Euc n |
        q.2 ∈ tolerantSelectedUnion r q.1.1 q.1.2} := by
  have hflap : ∀ j : Fin N, MeasurableSet
      {q : ((Fin N → Euc n) × (Fin N → Bool)) × Euc n | q.2 ∈ nazarovFlap r (q.1.1 j)} :=
    fun j ↦ by
      have heq_f : {q : ((Fin N → Euc n) × (Fin N → Bool)) × Euc n |
          q.2 ∈ nazarovFlap r (q.1.1 j)} =
          (Prod.snd ⁻¹' closedBall (0 : Euc n) √(n : ℝ)) \ {q | ⟪q.2, q.1.1 j⟫ ≤ r} := rfl
      rw [heq_f]
      exact (measurableSet_closedBall.preimage measurable_snd).diff
        (measurableSet_le ((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp
          (measurable_snd.prodMk ((measurable_pi_apply j).comp
            (measurable_fst.comp measurable_fst)))) measurable_const)
  have hU : ∀ i : Fin N, MeasurableSet
      {q : ((Fin N → Euc n) × (Fin N → Bool)) × Euc n | q.2 ∈ nazarovUniqueFlap r q.1.1 i} :=
    fun i ↦ by
      have heq : {q : ((Fin N → Euc n) × (Fin N → Bool)) × Euc n |
          q.2 ∈ nazarovUniqueFlap r q.1.1 i} =
          {q | q.2 ∈ nazarovFlap r (q.1.1 i)} \
            ⋃ j ∈ Finset.univ.erase i, {q | q.2 ∈ nazarovFlap r (q.1.1 j)} := by
        ext q; simp [mem_nazarovUniqueFlap_iff]
      rw [heq]
      exact (hflap i).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hflap j)
  have heq : {q : ((Fin N → Euc n) × (Fin N → Bool)) × Euc n |
      q.2 ∈ tolerantSelectedUnion r q.1.1 q.1.2} =
      ⋃ i : Fin N, ({q | q.1.2 i = true} ∩ {q | q.2 ∈ nazarovUniqueFlap r q.1.1 i}) := by
    ext q; simp [tolerantSelectedUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    ((measurableSet_singleton true).preimage
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).inter (hU i)

@[fun_prop]
theorem measurable_gaussianVol_tolerantSelectedUnion (n N : ℕ) (r : ℝ) :
    Measurable fun gp : (Fin N → Euc n) × (Fin N → Bool) ↦
      gaussianVol (tolerantSelectedUnion r gp.1 gp.2) :=
  ENNReal.measurable_toReal.comp
    (measurable_measure_prodMk_left (measurableSet_uncurry_tolerantSelectedUnion n N r))

/-- Exact expectation $\mathbb{E}_{(g, P)}[\mathrm{Vol}(\bigsqcup_{i \in P} U_i)] =
\frac{1}{2} \mathbb{E}_g[\mathrm{Vol}(\bigsqcup_{i=1}^N U_i)]$. -/
theorem integral_gaussianVol_tolerantSelectedUnion (n N : ℕ) (r : ℝ) :
    ∫ gp, gaussianVol (tolerantSelectedUnion r gp.1 gp.2)
        ∂(nazarovDraw n N).prod (fairCoinMeasure N) =
      (1 / 2 : ℝ) * ∫ g, gaussianVol (nazarovUniqueUnion r g) ∂nazarovDraw n N := by
  classical
  have hint : Integrable (fun gp : (Fin N → Euc n) × (Fin N → Bool) ↦
      gaussianVol (tolerantSelectedUnion r gp.1 gp.2))
      ((nazarovDraw n N).prod (fairCoinMeasure N)) :=
    Integrable.of_bound (measurable_gaussianVol_tolerantSelectedUnion n N r).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
  rw [integral_prod _ hint]
  have hinner : ∀ g : Fin N → Euc n,
      ∫ P, gaussianVol (tolerantSelectedUnion r g P) ∂fairCoinMeasure N =
        (1 / 2 : ℝ) * gaussianVol (nazarovUniqueUnion r g) := fun g ↦ by
    have hsum_P : ∀ P : Fin N → Bool,
        gaussianVol (tolerantSelectedUnion r g P) =
          ∑ i : Fin N, if P i = true then gaussianVol (nazarovUniqueFlap r g i) else 0 := by
      intro P
      let S : Finset (Fin N) := univ.filter fun i ↦ P i = true
      have heq : tolerantSelectedUnion r g P = ⋃ i ∈ S, nazarovUniqueFlap r g i := by
        ext x; simp [tolerantSelectedUnion, S]
      have hdisj : (S : Set (Fin N)).PairwiseDisjoint (nazarovUniqueFlap r g) :=
        fun i _ j _ hij ↦ pairwiseDisjoint_nazarovUniqueFlap r g (mem_univ i) (mem_univ j) hij
      rw [heq, gaussianVol_eq_measureReal, measureReal_biUnion_finset hdisj
        (fun i _ ↦ measurableSet_nazarovUniqueFlap r g i),
        ← Finset.sum_filter]
      simp_rw [gaussianVol_eq_measureReal]
      rfl
    simp_rw [hsum_P]
    have hi_int : ∀ i : Fin N, Integrable
        (fun P : Fin N → Bool ↦ if P i = true then gaussianVol (nazarovUniqueFlap r g i) else 0)
        (fairCoinMeasure N) := fun i ↦ by
      have hm : MeasurableSet {P : Fin N → Bool | P i = true} :=
        (measurableSet_singleton true).preimage (measurable_pi_apply i)
      exact (integrable_const (gaussianVol (nazarovUniqueFlap r g i))).indicator hm |>.congr
        (ae_of_all _ fun P ↦ by by_cases h : P i = true <;> simp [h])
    rw [integral_finsetSum _ fun i _ ↦ hi_int i]
    have hi_val : ∀ i : Fin N,
        ∫ P, (if P i = true then gaussianVol (nazarovUniqueFlap r g i) else 0)
          ∂fairCoinMeasure N = (1 / 2 : ℝ) * gaussianVol (nazarovUniqueFlap r g i) := fun i ↦ by
      have hm : MeasurableSet {P : Fin N → Bool | P i = true} :=
        (measurableSet_singleton true).preimage (measurable_pi_apply i)
      have heq_ind : (fun P : Fin N → Bool ↦
          if P i = true then gaussianVol (nazarovUniqueFlap r g i) else 0) =
          fun P ↦ gaussianVol (nazarovUniqueFlap r g i) *
            {Q : Fin N → Bool | Q i = true}.indicator (1 : (Fin N → Bool) → ℝ) P :=
        funext fun P ↦ by by_cases h : P i = true <;> simp [h]
      rw [heq_ind, integral_const_mul, integral_indicator_one hm]
      have hprob : (fairCoinMeasure N).real {Q : Fin N → Bool | Q i = true} = 1 / 2 := by
        have hpre : {Q : Fin N → Bool | Q i = true} = (fun Q ↦ Q i) ⁻¹' {true} := rfl
        rw [fairCoinMeasure_eq_pi, hpre,
          (measurePreserving_eval (fun _ : Fin N ↦ fairCoin1) i).measureReal_preimage
            (measurableSet_singleton true).nullMeasurableSet,
          fairCoin1_real_singleton true]
      rw [hprob]; ring
    simp_rw [hi_val]
    rw [← Finset.mul_sum]
    congr 1
    have hun : nazarovUniqueUnion r g =
        ⋃ i ∈ (univ : Finset (Fin N)), nazarovUniqueFlap r g i := by
      ext x; simp [mem_nazarovUniqueUnion_iff]
    rw [hun, gaussianVol_eq_measureReal, measureReal_biUnion_finset
      (by simpa using pairwiseDisjoint_nazarovUniqueFlap r g)
      (fun i _ ↦ measurableSet_nazarovUniqueFlap r g i)]
    simp_rw [gaussianVol_eq_measureReal]
  simp_rw [hinner]
  exact integral_const_mul (1 / 2) _

private theorem sum_prod_bool_eq {N : ℕ} (f : Fin N → Bool → ℝ≥0∞) :
    (∑ b : Fin N → Bool, ∏ i : Fin N, f i (b i)) =
      ∏ i : Fin N, (f i false + f i true) := by
  induction N with
  | zero => simp [Finset.univ_unique]
  | succ N ih =>
    let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun b ↦ (b 0, Fin.tail b)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
        right_inv := fun b ↦ Fin.cons_self_tail b }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hrow : ∀ x : Bool,
        (∑ y : Fin N → Bool, ∏ i : Fin (N + 1), f i (e (x, y) i)) =
          f 0 x * ∏ j : Fin N, (f j.succ false + f j.succ true) := fun x ↦ by
      have hp : ∀ y : Fin N → Bool,
          (∏ i : Fin (N + 1), f i (e (x, y) i)) =
            f 0 x * ∏ j : Fin N, f j.succ (y j) := fun y ↦ by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hp, ← Finset.mul_sum, ih]
    rw [Fintype.sum_bool, hrow true, hrow false, Fin.prod_univ_succ,
      add_comm (f 0 true * _), ← add_mul]

/-- Measure-preserving zipping of `(nazarovDraw n N).prod (fairCoinMeasure N)` onto
`Measure.pi (fun _ : Fin N ↦ (gaussianMeasure n).prod fairCoin1)`. -/
private theorem measurePreserving_zip_tolerant (n N : ℕ) :
    MeasurePreserving
      (fun gp : (Fin N → Euc n) × (Fin N → Bool) ↦ fun i : Fin N ↦ (gp.1 i, gp.2 i))
      ((nazarovDraw n N).prod (fairCoinMeasure N))
      (Measure.pi fun _ : Fin N ↦ (gaussianMeasure n).prod fairCoin1) := by
  let zip : (Fin N → Euc n) × (Fin N → Bool) → (Fin N → Euc n × Bool) :=
    fun gp i ↦ (gp.1 i, gp.2 i)
  have hm : Measurable zip :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hm, (Measure.pi_eq fun E hE ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
  let A : Fin N → Bool → Set (Euc n) := fun i b ↦ {v | (v, b) ∈ E i}
  have hA : ∀ i b, MeasurableSet (A i b) := fun i b ↦
    (hE i).preimage (measurable_id.prodMk measurable_const)
  have hEi : ∀ i : Fin N, ((gaussianMeasure n).prod fairCoin1) (E i) =
      gaussianMeasure n (A i false) * fairCoin1 {false} +
        gaussianMeasure n (A i true) * fairCoin1 {true} := fun i ↦ by
    have hsplit : E i = (A i false ×ˢ ({false} : Set Bool)) ∪
        (A i true ×ˢ ({true} : Set Bool)) := by
      ext ⟨v, b⟩; cases b <;> simp [A]
    have hdisj : Disjoint (A i false ×ˢ ({false} : Set Bool))
        (A i true ×ˢ ({true} : Set Bool)) :=
      Set.disjoint_left.2 fun p h1 h2 ↦ Bool.false_ne_true (h1.2.symm.trans h2.2)
    rw [hsplit, measure_union hdisj ((hA i true).prod (measurableSet_singleton true)),
      Measure.prod_prod, Measure.prod_prod]
  have hpre : zip ⁻¹' (Set.univ.pi E) =
      ⋃ b ∈ (Finset.univ : Finset (Fin N → Bool)),
        (Set.univ.pi fun i ↦ A i (b i)) ×ˢ ({b} : Set (Fin N → Bool)) := by
    ext ⟨g, P⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left, Set.mem_prod, Set.mem_singleton_iff, zip, A]
    exact ⟨fun h ↦ ⟨P, h, rfl⟩, fun ⟨b, hb, hPb⟩ ↦ hPb ▸ hb⟩
  have hdisj_b : ((Finset.univ : Finset (Fin N → Bool)) : Set (Fin N → Bool)).PairwiseDisjoint
      (fun b ↦ (Set.univ.pi fun i ↦ A i (b i)) ×ˢ ({b} : Set (Fin N → Bool))) :=
    fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.2 fun gp h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  rw [hpre, measure_biUnion_finset hdisj_b
    (fun b _ ↦ (MeasurableSet.univ_pi fun i ↦ hA i (b i)).prod (measurableSet_singleton b))]
  have hterm : ∀ b : Fin N → Bool,
      ((nazarovDraw n N).prod (fairCoinMeasure N))
        ((Set.univ.pi fun i ↦ A i (b i)) ×ˢ ({b} : Set (Fin N → Bool))) =
        ∏ i : Fin N, (gaussianMeasure n (A i (b i)) * fairCoin1 {b i}) := fun b ↦ by
    have hb_eq : ({b} : Set (Fin N → Bool)) = Set.univ.pi fun i ↦ ({b i} : Set Bool) := by
      ext Q; simp [funext_iff]
    rw [Measure.prod_prod, nazarovDraw_eq_pi, Measure.pi_pi, hb_eq, fairCoinMeasure_eq_pi,
      Measure.pi_pi, ← Finset.prod_mul_distrib]
  simp_rw [hterm, hEi]
  exact sum_prod_bool_eq fun i b ↦ gaussianMeasure n (A i b) * fairCoin1 {b}

private theorem abs_gaussianVol_tolerantSelectedUnion_sub_le {n N : ℕ} (r : ℝ) (i : Fin N)
    (h h' : Fin N → Euc n × Bool) (hagree : ∀ l, l ≠ i → h l = h' l) :
    |gaussianVol (tolerantSelectedUnion r (fun k ↦ (h k).1) (fun k ↦ (h k).2)) -
      gaussianVol (tolerantSelectedUnion r (fun k ↦ (h' k).1) (fun k ↦ (h' k).2))| ≤
      gaussianVol (nazarovFlap r (h i).1) + gaussianVol (nazarovFlap r (h' i).1) := by
  have hexAgree : ∀ x : Euc n, x ∉ nazarovFlap r (h i).1 → x ∉ nazarovFlap r (h' i).1 →
      (x ∈ tolerantSelectedUnion r (fun k ↦ (h k).1) (fun k ↦ (h k).2) ↔
        x ∈ tolerantSelectedUnion r (fun k ↦ (h' k).1) (fun k ↦ (h' k).2)) := by
    intro x hni hni'
    have haux : ∀ {a b : Fin N → Euc n × Bool}, (∀ l, l ≠ i → a l = b l) →
        x ∉ nazarovFlap r (a i).1 → x ∉ nazarovFlap r (b i).1 →
        x ∈ tolerantSelectedUnion r (fun k ↦ (a k).1) (fun k ↦ (a k).2) →
        x ∈ tolerantSelectedUnion r (fun k ↦ (b k).1) (fun k ↦ (b k).2) := by
      intro a b hab hna hnb hx
      obtain ⟨k, hkP, hkU⟩ := Set.mem_iUnion₂.1 hx
      have hki : k ≠ i := fun heq ↦ hna (heq ▸ hkU.1)
      refine Set.mem_iUnion₂.2 ⟨k, by simpa [hab k hki] using hkP, ?_, ?_⟩
      · simpa [hab k hki] using hkU.1
      · intro hx_other
        obtain ⟨j, hj_er, hjF⟩ := Set.mem_iUnion₂.1 hx_other
        have hji : j ≠ i := fun heq ↦ hnb (heq ▸ hjF)
        exact hkU.2 (Set.mem_iUnion₂.2 ⟨j, hj_er, by simpa [← hab j hji] using hjF⟩)
    exact ⟨haux hagree hni hni', haux (fun l hl ↦ (hagree l hl).symm) hni' hni⟩
  have hsub1 : tolerantSelectedUnion r (fun k ↦ (h k).1) (fun k ↦ (h k).2) ⊆
      tolerantSelectedUnion r (fun k ↦ (h' k).1) (fun k ↦ (h' k).2) ∪
        (nazarovFlap r (h i).1 ∪ nazarovFlap r (h' i).1) := fun x hx ↦ by
    by_cases hmem : x ∈ nazarovFlap r (h i).1 ∪ nazarovFlap r (h' i).1
    · exact Or.inr hmem
    · rw [Set.mem_union, not_or] at hmem
      exact Or.inl ((hexAgree x hmem.1 hmem.2).1 hx)
  have hsub2 : tolerantSelectedUnion r (fun k ↦ (h' k).1) (fun k ↦ (h' k).2) ⊆
      tolerantSelectedUnion r (fun k ↦ (h k).1) (fun k ↦ (h k).2) ∪
        (nazarovFlap r (h i).1 ∪ nazarovFlap r (h' i).1) := fun x hx ↦ by
    by_cases hmem : x ∈ nazarovFlap r (h i).1 ∪ nazarovFlap r (h' i).1
    · exact Or.inr hmem
    · rw [Set.mem_union, not_or] at hmem
      exact Or.inl ((hexAgree x hmem.1 hmem.2).2 hx)
  have hb1 := (gaussianVol_mono hsub1).trans
    ((measureReal_union_le (μ := gaussianMeasure n) _ _).trans
      (add_le_add le_rfl (measureReal_union_le (μ := gaussianMeasure n) _ _)))
  have hb2 := (gaussianVol_mono hsub2).trans
    ((measureReal_union_le (μ := gaussianMeasure n) _ _).trans
      (add_le_add le_rfl (measureReal_union_le (μ := gaussianMeasure n) _ _)))
  simp only [gaussianVol_eq_measureReal] at hb1 hb2 ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem tolerant_r_tail_eventually {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop,
      1 - stdPhi (nazarovRadius n (nazarovDefaultN n) c₁ /
        (√(n : ℝ) + 10 * √(√(n : ℝ)))) ≤ (2 : ℝ) ^ (-3 * √(n : ℝ) / 4) := by
  have htend_2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ √(n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_inv : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-√(n : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (-√(n : ℝ))) = fun n : ℕ ↦ ((2 : ℝ) ^ √(n : ℝ))⁻¹ :=
      funext fun n ↦ Real.rpow_neg two_pos.le _
    rw [heq]; exact tendsto_inv_atTop_zero.comp htend_2
  have hev_c1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-√(n : ℝ)) ≤ c₁ :=
    htend_inv.eventually (ge_mem_nhds hc₁)
  have hev_72 : ∀ᶠ n : ℕ in atTop, 72 * c₁ ≤ (2 : ℝ) ^ √(n : ℝ) :=
    htend_2.eventually (eventually_ge_atTop (72 * c₁))
  have hlogr : Tendsto (fun n : ℕ ↦
      Real.log (nazarovRadius n (nazarovDefaultN n) c₁) / √(n : ℝ)) atTop (𝓝 0) := by
    have hln_div_sn : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
      have hsn := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      refine squeeze_zero' ?_ ?_ (by
        simpa using
          (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hsn)).const_mul 4)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.sqrt_nonneg _)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
        have hsq1 := mul_self_le_mul_self (Real.sqrt_nonneg _)
          (by linarith [Real.add_one_le_exp √(√(n : ℝ))] :
            √(√(n : ℝ)) ≤ Real.exp √(√(n : ℝ)))
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), ← Real.exp_add, ← two_mul] at hsq1
        have hsq2 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq1
        rw [Real.mul_self_sqrt hn_pos.le, ← Real.exp_add,
          show 2 * √(√(n : ℝ)) + 2 * √(√(n : ℝ)) = 4 * √(√(n : ℝ)) by ring] at hsq2
        have hlog_le := Real.log_le_log hn_pos hsq2
        rw [Real.log_exp] at hlog_le
        calc Real.log (n : ℝ) / √(n : ℝ) ≤ (4 * √(√(n : ℝ))) / √(n : ℝ) :=
              div_le_div_of_nonneg_right hlog_le hsn_pos.le
          _ = 4 * (√(√(n : ℝ)))⁻¹ := by
              have h4 : √(√(n : ℝ)) * √(√(n : ℝ)) = √(n : ℝ) :=
                Real.mul_self_sqrt hsn_pos.le
              have h4_pos : 0 < √(√(n : ℝ)) := Real.sqrt_pos.2 hsn_pos
              rw [inv_eq_one_div, mul_one_div, div_eq_div_iff hsn_pos.ne' h4_pos.ne']
              nlinarith [h4]
    have hconst_sn : Tendsto (fun n : ℕ ↦ Real.log 6 / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' ?_ ?_ (by simpa using hconst_sn.add (hln_div_sn.const_mul 2))
    · filter_upwards [eventually_ge_atTop 90000, hev_c1, hev_72] with n hn _ h72
      have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (nazarovDefaultN n : ℝ) := Nat.le_ceil _
      have hz2 := two_lt_nazarovRadius_div_sqrt (n := n) (by omega) hc₁ (h72.trans hceil_lb)
      have hsn_ge1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ n by omega))
      have hr_gt1 : 1 ≤ nazarovRadius n (nazarovDefaultN n) c₁ := by
        have hsn_pos : 0 < √(n : ℝ) := by positivity
        have := mul_lt_mul_of_pos_right hz2 hsn_pos
        rw [div_mul_cancel₀ _ hsn_pos.ne'] at this; nlinarith
      exact div_nonneg (Real.log_nonneg hr_gt1) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop 90000, hev_c1, hev_72] with n hn hc1 h72
      set N := nazarovDefaultN n
      have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
      have h2_ge1 : 1 ≤ (2 : ℝ) ^ √(n : ℝ) :=
        Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
      have hceil_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := by
        have hlt : (N : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) + 1 := by
          dsimp [N]; rw [nazarovDefaultN_eq_ceil]
          exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ))).le
        linarith [h2_ge1]
      have hr_pos : 0 < nazarovRadius n N c₁ :=
        nazarovRadius_pos (n := n) (by omega) hc₁ (by linarith [h72.trans hceil_lb])
      have hr_sq := nazarovRadius_sq_le_six_mul_sqrt hn hc₁ hc1 hceil_ub (h72.trans hceil_lb)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hsn_le_n : √(n : ℝ) ≤ n := by
        rw [Real.sqrt_le_iff]
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        exact ⟨hn_pos.le, by nlinarith⟩
      have hr_le : nazarovRadius n N c₁ ≤ 6 * (n : ℝ) ^ 2 := by
        refine (sq_le_sq₀ hr_pos.le (by positivity)).1 ?_
        have h1 : 6 * (n : ℝ) * √(n : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hsn_le_n (by positivity)
        have h2 : 6 * (n : ℝ) ^ 2 ≤ (6 * (n : ℝ) ^ 2) ^ 2 := by
          have : (1 : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
            nlinarith
          nlinarith
        exact hr_sq.trans (h1.trans h2)
      have hlog_r := Real.log_le_log hr_pos hr_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_r
      have := div_le_div_of_nonneg_right hlog_r (Real.sqrt_nonneg (n : ℝ))
      linarith [show (Real.log 6 + ↑(2 : ℕ) * Real.log (n : ℝ)) / √(n : ℝ) =
        Real.log 6 / √(n : ℝ) + 2 * (Real.log (n : ℝ) / √(n : ℝ)) by push_cast; ring]
  have hconst_c1 : Tendsto (fun n : ℕ ↦ |Real.log ((3 / 4) / c₁)| / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1600000000, hev_c1, hev_72,
    hlogr.eventually (gt_mem_nhds (by positivity : 0 < (1 / 16) * Real.log 2)),
    hconst_c1.eventually (gt_mem_nhds (by positivity : 0 < (1 / 16) * Real.log 2))]
    with n hn hc1 h72 hlr hlc
  set N := nazarovDefaultN n
  set r := nazarovRadius n N c₁
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn_ge : (40000 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (1600000000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsn4_ge : (200 : ℝ) ≤ √(√(n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
  have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hlow := nazarovRadius_sq_lower (n := n) (by omega) hc₁ (h72.trans hceil_lb)
  change Real.log _ - Real.log r ≤ r ^ 2 / (2 * (n : ℝ)) at hlow
  have hsqrt_ge1 : 1 ≤ √((n : ℝ) / (2 * π)) := by
    rw [Real.one_le_sqrt, one_le_div (by positivity)]
    have : (1600000000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.pi_lt_d4]
  have harg_ge : ((3 / 4) / c₁) * (2 : ℝ) ^ √(n : ℝ) ≤
      (3 / 4) * ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π)) := by
    calc ((3 / 4) / c₁) * (2 : ℝ) ^ √(n : ℝ)
        ≤ ((3 / 4) / c₁) * (N : ℝ) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hceil_lb (by positivity)
      _ ≤ ((3 / 4) * ((N : ℝ) / c₁)) * √((n : ℝ) / (2 * π)) := by
          rw [show (3 / 4) / c₁ * (N : ℝ) = (3 / 4) * ((N : ℝ) / c₁) by ring]
          exact mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)
  have hlog_lb : Real.log ((3 / 4) / c₁) + √(n : ℝ) * Real.log 2 ≤
      Real.log ((3 / 4) * ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π))) := by
    have := Real.log_le_log (by positivity) harg_ge
    rwa [Real.log_mul (by positivity) (by positivity),
      Real.rpow_def_of_pos two_pos, Real.log_exp, mul_comm (Real.log 2)] at this
  have hr2_lb : (7 / 8) * √(n : ℝ) * Real.log 2 ≤ r ^ 2 / (2 * (n : ℝ)) := by
    have h1 : Real.log r < (1 / 16) * Real.log 2 * √(n : ℝ) :=
      (div_lt_iff₀ (by positivity)).1 hlr
    have h2 : |Real.log ((3 / 4) / c₁)| < (1 / 16) * Real.log 2 * √(n : ℝ) :=
      (div_lt_iff₀ (by positivity)).1 hlc
    linarith [neg_abs_le (Real.log ((3 / 4) / c₁))]
  set B : ℝ := √(n : ℝ) + 10 * √(√(n : ℝ))
  have hB_pos : 0 < B := by positivity
  have hB_sq : B ^ 2 ≤ (7 / 6) * (n : ℝ) := by
    have h10 : 10 * √(√(n : ℝ)) ≤ (1 / 20) * √(n : ℝ) := by
      have hsq4 : √(√(n : ℝ)) * √(√(n : ℝ)) = √(n : ℝ) := Real.mul_self_sqrt (by positivity)
      nlinarith
    have hB_le : B ≤ (21 / 20) * √(n : ℝ) := by dsimp [B]; linarith
    have hsq := mul_self_le_mul_self hB_pos.le hB_le
    have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc B ^ 2 = B * B := sq B
      _ ≤ (21 / 20 * √(n : ℝ)) * (21 / 20 * √(n : ℝ)) := hsq
      _ = (441 / 400) * (√(n : ℝ) * √(n : ℝ)) := by ring
      _ ≤ (7 / 6) * (n : ℝ) := by rw [hsn2]; nlinarith
  have hz_ge1 : 1 ≤ r / B := by
    rw [one_le_div hB_pos]
    have h1 : B ^ 2 ≤ r ^ 2 := by
      have hln2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le two_pos]
        have h := Real.exp_one_lt_d9
        have hsq := Real.exp_add (1 / 2) (1 / 2)
        by_contra hnot
        push Not at hnot
        have := mul_lt_mul'' hnot hnot two_pos.le two_pos.le
        rw [← hsq, add_halves] at this
        linarith
      have hr2_ge : (7 / 4) * √(n : ℝ) * Real.log 2 * (n : ℝ) ≤ r ^ 2 := by
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).1 hr2_lb
        linarith
      have hprod_ge : (7 / 6 : ℝ) ≤ (7 / 4) * √(n : ℝ) * Real.log 2 := by nlinarith
      nlinarith
    exact (sq_le_sq₀ hB_pos.le
      (nazarovRadius_pos (n := n) (by omega) hc₁ (by linarith [h72.trans hceil_lb])).le).1 h1
  have hmills := gaussian_tail_le_mills (r := r / B) (by linarith)
  have hcoef_le1 : (√(2 * π))⁻¹ * (1 / (r / B)) ≤ 1 := by
    have hpi : 1 ≤ √(2 * π) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_d2])
    calc (√(2 * π))⁻¹ * (1 / (r / B))
        ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hpi)
          (div_le_one_of_le₀ hz_ge1 (by positivity)) (by positivity) zero_le_one
      _ = 1 := mul_one 1
  have hexp_bound : -(r / B) ^ 2 / 2 ≤ -(3 / 4) * √(n : ℝ) * Real.log 2 := by
    have h3 : ((7 / 8) * √(n : ℝ) * Real.log 2) * (2 * (n : ℝ)) ≤ r ^ 2 :=
      (le_div_iff₀ (by positivity)).1 hr2_lb
    have h4 : ((3 / 4) * √(n : ℝ) * Real.log 2) * (2 * B ^ 2) ≤ r ^ 2 := by
      calc ((3 / 4) * √(n : ℝ) * Real.log 2) * (2 * B ^ 2)
          ≤ ((3 / 4) * √(n : ℝ) * Real.log 2) * (2 * ((7 / 6) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((7 / 8) * √(n : ℝ) * Real.log 2) * (2 * (n : ℝ)) := by ring
        _ ≤ r ^ 2 := h3
    have h5 : (3 / 4) * √(n : ℝ) * Real.log 2 ≤ (r / B) ^ 2 / 2 := by
      rw [div_pow, div_div, le_div_iff₀ (by positivity)]
      simpa [mul_comm (B ^ 2) 2] using h4
    linarith
  calc 1 - stdPhi (r / B)
      ≤ 1 * Real.exp (-(r / B) ^ 2 / 2) :=
        hmills.trans (mul_le_mul_of_nonneg_right hcoef_le1 (Real.exp_pos _).le)
    _ ≤ Real.exp (-(3 / 4) * √(n : ℝ) * Real.log 2) := by
        rw [one_mul]; exact Real.exp_le_exp.2 hexp_bound
    _ = (2 : ℝ) ^ (-3 * √(n : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos two_pos]; congr 1; ring

private theorem one_sub_probReal_lt_eq_ge {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) :
    1 - ν.real {ω | f ω < t} = ν.real {ω | t ≤ f ω} := by
  have hm : MeasurableSet {ω | t ≤ f ω} := measurableSet_le measurable_const hf
  have hc : {ω | f ω < t} = ({ω | t ≤ f ω})ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hc, probReal_compl_eq_one_sub hm]
  ring

/-- **Selected unique-flap concentration (`anindya-distance-to-convexity.tex:95-99`)**:
for $N = \lceil 2^{\sqrt{n}} \rceil$ and any constant $c_1 > 0$, with probability $1 - o(1)$ over
$(\boldsymbol{g}, \boldsymbol{P}) \sim \mathrm{Naz}(r, N) \times \mathrm{Unif}(2^{[N]})$ we have
$\mathrm{Vol}\!\left(\bigsqcup_{i \in \boldsymbol{P}} \boldsymbol{U}_i\right) \ge 0.45 \cdot
\mathbb{E}_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}\!\left[\mathrm{Vol}\!\left(\bigsqcup_{i \in [N]}
\boldsymbol{U}_i\right)\right]$. -/
theorem tolerantSelectedUnion_concentration {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun n : ℕ ↦
      ((nazarovDraw n (nazarovDefaultN n)).prod (fairCoinMeasure (nazarovDefaultN n))).real
        {gp | (9 / 20 : ℝ) *
          (∫ g', gaussianVol
            (nazarovUniqueUnion (nazarovRadius n (nazarovDefaultN n) c₁) g')
            ∂nazarovDraw n (nazarovDefaultN n)) ≤
          gaussianVol (tolerantSelectedUnion
            (nazarovRadius n (nazarovDefaultN n) c₁) gp.1 gp.2)})
      atTop (𝓝 1) := by
  suffices hfail : Tendsto (fun n : ℕ ↦
      ((nazarovDraw n (nazarovDefaultN n)).prod (fairCoinMeasure (nazarovDefaultN n))).real
        {gp | gaussianVol (tolerantSelectedUnion
            (nazarovRadius n (nazarovDefaultN n) c₁) gp.1 gp.2) <
          (9 / 20 : ℝ) *
            (∫ g', gaussianVol
              (nazarovUniqueUnion (nazarovRadius n (nazarovDefaultN n) c₁) g')
              ∂nazarovDraw n (nazarovDefaultN n))})
      atTop (𝓝 0) by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    exact one_sub_probReal_lt_eq_ge _
      (measurable_gaussianVol_tolerantSelectedUnion n (nazarovDefaultN n) _) _
  have htend_2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ √(n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_inv : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-√(n : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (-√(n : ℝ))) = fun n : ℕ ↦ ((2 : ℝ) ^ √(n : ℝ))⁻¹ :=
      funext fun n ↦ Real.rpow_neg two_pos.le _
    rw [heq]; exact tendsto_inv_atTop_zero.comp htend_2
  set μ_lb : ℝ := (1 / 40000 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-2 * c₁)
  have hμ_lb_pos : 0 < μ_lb := by positivity
  have hexp8_zero : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-8 * √(n : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
        (by norm_num : (-8 : ℝ) < 0))).const_mul 2
  have hexp_mcd_zero : Tendsto (fun n : ℕ ↦
      Real.exp (-((μ_lb / 40) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2))) atTop (𝓝 0) := by
    have ht_rpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (√(n : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
    exact Real.tendsto_exp_atBot.comp
      (ht_rpow.const_mul_atTop_of_neg (neg_lt_zero.2 (by positivity : 0 < (μ_lb / 40) ^ 2 / 8)))
  have hsum_zero : Tendsto (fun n : ℕ ↦
      2 * Real.exp (-8 * √(n : ℝ)) +
        Real.exp (-((μ_lb / 40) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2))) atTop (𝓝 0) := by
    rw [← add_zero (0 : ℝ)]
    exact hexp8_zero.add hexp_mcd_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  have hev_c1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-√(n : ℝ)) ≤ c₁ :=
    htend_inv.eventually (ge_mem_nhds hc₁)
  have hev_72 : ∀ᶠ n : ℕ in atTop, 72 * c₁ ≤ (2 : ℝ) ^ √(n : ℝ) :=
    htend_2.eventually (eventually_ge_atTop (72 * c₁))
  have hev_exp8 : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-8 * √(n : ℝ)) ≤ μ_lb / 40 :=
    hexp8_zero.eventually (ge_mem_nhds (by positivity : 0 < μ_lb / 40))
  filter_upwards [eventually_ge_atTop 90000, hev_c1, hev_72, hev_exp8,
    tolerant_r_tail_eventually hc₁] with n hn hc1 h72 hexp8 hrtail
  set N := nazarovDefaultN n
  set r := nazarovRadius n N c₁
  set B : ℝ := √(n : ℝ) + 10 * √(√(n : ℝ))
  set ν := (nazarovDraw n N).prod (fairCoinMeasure N)
  set π_meas := Measure.pi fun _ : Fin N ↦ (gaussianMeasure n).prod fairCoin1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have h2_ge1 : 1 ≤ (2 : ℝ) ^ √(n : ℝ) := Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
  have hceil_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := by
    have hlt : (N : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) + 1 := by
      dsimp [N]; rw [nazarovDefaultN_eq_ceil]
      exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ))).le
    linarith [h2_ge1]
  have hr_pos : 0 < r := nazarovRadius_pos hn1 hc₁ (by linarith [h72.trans hceil_lb])
  set μ := ∫ g', gaussianVol (nazarovUniqueUnion r g') ∂nazarovDraw n N
  have hμ_ge : μ_lb ≤ μ :=
    expected_vol_nazarovUniqueUnion_lb hn hc₁ hc1 hceil_ub (h72.trans hceil_lb)
  let BadG : Set (Fin N → Euc n) := ⋃ i ∈ (univ : Finset (Fin N)), {g | B < ‖g i‖}
  have hBadGm : MeasurableSet BadG :=
    Finset.measurableSet_biUnion _ fun i _ ↦
      measurableSet_lt measurable_const (measurable_norm.comp (measurable_pi_apply i))
  have hBadG_prob : (nazarovDraw n N).real BadG ≤ 2 * Real.exp (-8 * √(n : ℝ)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hi_prob : ∀ i : Fin N, (nazarovDraw n N).real {g | B < ‖g i‖} ≤
        Real.exp (-9 * √(n : ℝ)) := fun i ↦ by
      have hproj : (nazarovDraw n N).real {g | B < ‖g i‖} =
          (gaussianMeasure n).real {v : Euc n | B < ‖v‖} := by
        have hpre : {g : Fin N → Euc n | B < ‖g i‖} = (fun g ↦ g i) ⁻¹' {v | B < ‖v‖} := rfl
        rw [nazarovDraw_eq_pi, hpre,
          ← (measurePreserving_eval (fun _ : Fin N ↦ gaussianMeasure n) i).measureReal_preimage
            (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet]
      rw [hproj]
      set t : ℝ := 9 * √(n : ℝ)
      have ht_pos : 0 < t := by positivity
      have hsub : {v : Euc n | B < ‖v‖} ⊆
          {v : Euc n | 2 * √((n : ℝ) * t) + 2 * t ≤ ‖v‖ ^ 2 - (n : ℝ)} := fun v hv ↦ by
        have hB_pos : 0 < B := by positivity
        have hsq : B ^ 2 < ‖v‖ ^ 2 := pow_lt_pow_left₀ hv hB_pos.le two_ne_zero
        have hB2 : B ^ 2 = (n : ℝ) + 20 * √(n : ℝ) * √(√(n : ℝ)) + 100 * √(n : ℝ) := by
          dsimp [B]
          have h1 : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have h2 : √(√(n : ℝ)) ^ 2 = √(n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
          nlinarith
        have hnt : √((n : ℝ) * t) = 3 * √(n : ℝ) * √(√(n : ℝ)) := by
          dsimp [t]
          rw [show (n : ℝ) * (9 * √(n : ℝ)) = (3 * √(n : ℝ)) ^ 2 * √(n : ℝ) by
            rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        change 2 * √((n : ℝ) * t) + 2 * t ≤ ‖v‖ ^ 2 - (n : ℝ)
        rw [hnt]; dsimp [t]
        nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg √(n : ℝ)]
      refine (measureReal_mono hsub).trans ?_
      have hlaw : (gaussianMeasure n).map (fun v : Euc n ↦ ‖v‖ ^ 2) =
          TauCeti.Probability.chiSquaredMeasure n := by
        rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
          finrank_euclideanSpace_fin]
      have hpre2 : {v : Euc n | 2 * √((n : ℝ) * t) + 2 * t ≤ ‖v‖ ^ 2 - (n : ℝ)} =
          (fun v : Euc n ↦ ‖v‖ ^ 2) ⁻¹'
            {y : ℝ | 2 * √((n : ℝ) * t) + 2 * t ≤ y - (n : ℝ)} := rfl
      rw [hpre2, ← map_measureReal_apply (by fun_prop)
        (measurableSet_le measurable_const (by fun_prop)), hlaw]
      simpa [t] using chiSquared_upper_tail hn1 ht_pos
    have hsum_le : ∑ i ∈ (univ : Finset (Fin N)), (nazarovDraw n N).real {g | B < ‖g i‖} ≤
        (N : ℝ) * Real.exp (-9 * √(n : ℝ)) := by
      calc ∑ i ∈ (univ : Finset (Fin N)), (nazarovDraw n N).real {g | B < ‖g i‖}
          ≤ ∑ _ ∈ (univ : Finset (Fin N)), Real.exp (-9 * √(n : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hi_prob i
        _ = (N : ℝ) * Real.exp (-9 * √(n : ℝ)) := by simp [nsmul_eq_mul]
    have hN_exp : (N : ℝ) ≤ 2 * Real.exp √(n : ℝ) := by
      have hln2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp two_pos]
        linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
      have hrpow : (2 : ℝ) ^ √(n : ℝ) ≤ Real.exp √(n : ℝ) := by
        rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hln2.le
      linarith
    calc ∑ i ∈ (univ : Finset (Fin N)), (nazarovDraw n N).real {g | B < ‖g i‖}
        ≤ (2 * Real.exp √(n : ℝ)) * Real.exp (-9 * √(n : ℝ)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hN_exp (Real.exp_pos _).le)
      _ = 2 * Real.exp (-8 * √(n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let Bad : Set ((Fin N → Euc n) × (Fin N → Bool)) := BadG ×ˢ Set.univ
  have hBadm : MeasurableSet Bad := hBadGm.prod MeasurableSet.univ
  have hBad_prob : ν.real Bad = (nazarovDraw n N).real BadG := by
    dsimp [ν, Bad]; rw [measureReal_prod_prod, probReal_univ, mul_one]
  let zip : (Fin N → Euc n) × (Fin N → Bool) → (Fin N → Euc n × Bool) :=
    fun gp i ↦ (gp.1 i, gp.2 i)
  have hmp_zip := measurePreserving_zip_tolerant n N
  let G : (Fin N → Euc n × Bool) → ℝ := fun h ↦
    gaussianVol (tolerantSelectedUnion r (fun i ↦ clampShellVec n (h i).1) (fun i ↦ (h i).2))
  have hGm : Measurable G :=
    (measurable_gaussianVol_tolerantSelectedUnion n N r).comp
      ((Measurable.of_eval fun i ↦
        (measurable_clampShellVec n).comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
        (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)))
  set osc : ℝ := 2 * (1 - stdPhi (r / B))
  have hosc_nonneg : 0 ≤ osc := mul_nonneg two_pos.le (sub_nonneg.2 (cdf_le_one _ _))
  let c_vec : Fin N → ℝ≥0 := fun _ ↦ ⟨osc, hosc_nonneg⟩
  have hG_bd : ∀ (i : Fin N) (x x' : Fin N → Euc n × Bool),
      (∀ l, l ≠ i → x l = x' l) → |G x - G x'| ≤ c_vec i := by
    intro i x x' hagree
    change |gaussianVol (tolerantSelectedUnion r
        (fun k ↦ clampShellVec n (x k).1) (fun k ↦ (x k).2)) -
      gaussianVol (tolerantSelectedUnion r
        (fun k ↦ clampShellVec n (x' k).1) (fun k ↦ (x' k).2))| ≤ osc
    have h1 := abs_gaussianVol_tolerantSelectedUnion_sub_le r i
      (fun k ↦ (clampShellVec n (x k).1, (x k).2))
      (fun k ↦ (clampShellVec n (x' k).1, (x' k).2))
      (fun l hl ↦ by rw [hagree l hl])
    have hv1 := gaussianVol_nazarovFlap_le hr_pos (by positivity : 0 < B)
      (norm_clampShellVec_le n (x i).1)
    have hv2 := gaussianVol_nazarovFlap_le hr_pos (by positivity : 0 < B)
      (norm_clampShellVec_le n (x' i).1)
    dsimp [osc]
    linarith
  have hG_agree : ∀ gp ∉ Bad, G (zip gp) =
      gaussianVol (tolerantSelectedUnion r gp.1 gp.2) := by
    rintro ⟨g, P⟩ hgp
    have hclamp : (fun i ↦ clampShellVec n (g i)) = g := by
      funext i
      have hle : ‖g i‖ ≤ B := by
        by_contra hgt
        exact hgp ⟨Set.mem_biUnion (Finset.mem_univ i) (not_le.1 hgt), trivial⟩
      dsimp only [B] at hle
      exact clampShellVec_eq_self hle
    dsimp only [G, zip]
    rw [hclamp]
  have hmean_diff : (1 / 2) * μ - ν.real Bad ≤ ∫ h, G h ∂π_meas := by
    have hcomp_int : ∫ h, G h ∂π_meas = ∫ gp, G (zip gp) ∂ν := by
      dsimp only [π_meas, ν, zip]
      rw [← hmp_zip.map_eq, integral_map hmp_zip.measurable.aemeasurable hGm.aestronglyMeasurable]
    rw [hcomp_int]
    have hintG : Integrable (fun gp ↦ G (zip gp)) ν :=
      Integrable.of_bound (hGm.comp hmp_zip.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by
          change |gaussianVol (tolerantSelectedUnion r _ _)| ≤ 1
          rw [abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
    have hintS : Integrable (fun gp : (Fin N → Euc n) × (Fin N → Bool) ↦
        gaussianVol (tolerantSelectedUnion r gp.1 gp.2)) ν :=
      Integrable.of_bound (measurable_gaussianVol_tolerantSelectedUnion n N r).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          change |gaussianVol (tolerantSelectedUnion r _ _)| ≤ 1
          rw [abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
    have hpt : ∀ gp : (Fin N → Euc n) × (Fin N → Bool),
        gaussianVol (tolerantSelectedUnion r gp.1 gp.2) - Bad.indicator 1 gp ≤ G (zip gp) :=
      fun gp ↦ by
        by_cases hgp : gp ∈ Bad
        · rw [indicator_of_mem hgp, Pi.one_apply]
          linarith [gaussianVol_le_one (tolerantSelectedUnion r gp.1 gp.2),
            show 0 ≤ G (zip gp) from gaussianVol_nonneg _]
        · rw [indicator_of_notMem hgp, sub_zero, hG_agree gp hgp]
    have hmono := integral_mono
      (f := fun gp ↦ gaussianVol (tolerantSelectedUnion r gp.1 gp.2) -
        Bad.indicator (fun _ ↦ (1 : ℝ)) gp)
      (hintS.sub ((integrable_const 1).indicator hBadm)) hintG hpt
    have hsub_i := integral_sub
      (f := fun gp : (Fin N → Euc n) × (Fin N → Bool) ↦
        gaussianVol (tolerantSelectedUnion r gp.1 gp.2))
      (g := Bad.indicator (fun _ ↦ (1 : ℝ))) hintS ((integrable_const 1).indicator hBadm)
    have hind1 : Bad.indicator (fun _ : (Fin N → Euc n) × (Fin N → Bool) ↦ (1 : ℝ)) =
        Bad.indicator 1 := rfl
    rw [hsub_i, hind1, integral_indicator_one hBadm,
      integral_gaussianVol_tolerantSelectedUnion] at hmono
    exact hmono
  let τ_mcd : ℝ := μ_lb / 40
  have hτ_pos : 0 < τ_mcd := by positivity
  have hindep : iIndepFun (fun i (h : Fin N → Euc n × Bool) ↦ h i) π_meas :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmcd := mcdiarmid_lower_tail hindep (fun i ↦ (measurable_pi_apply i).aemeasurable)
    hGm c_vec hG_bd hτ_pos
  have hsub_fail : {gp : (Fin N → Euc n) × (Fin N → Bool) |
      gaussianVol (tolerantSelectedUnion r gp.1 gp.2) < (9 / 20 : ℝ) * μ} ⊆
      Bad ∪ (zip ⁻¹' {h | G h < (∫ h', G h' ∂π_meas) - τ_mcd}) := by
    intro gp hgp
    by_cases hB : gp ∈ Bad
    · exact Or.inl hB
    · right
      change G (zip gp) < (∫ h', G h' ∂π_meas) - τ_mcd
      have hBad_le : ν.real Bad ≤ μ_lb / 40 := by rw [hBad_prob]; exact hBadG_prob.trans hexp8
      have hlt_G : G (zip gp) < (9 / 20 : ℝ) * μ := by
        rw [hG_agree gp hB]; exact hgp
      have hstep_μ : (9 / 20 : ℝ) * μ ≤ (1 / 2) * μ - ν.real Bad - τ_mcd := by
        dsimp only [τ_mcd]; linarith
      exact hlt_G.trans_le (hstep_μ.trans (sub_le_sub_right hmean_diff τ_mcd))
  have hc_coe : ∀ i : Fin N, (c_vec i : ℝ) = osc := fun _ ↦ rfl
  have hsum_c_eq : ∑ i : Fin N, (c_vec i : ℝ) ^ 2 = (N : ℝ) * osc ^ 2 := by
    simp_rw [hc_coe]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_sq_le : ∑ i : Fin N, (c_vec i : ℝ) ^ 2 ≤ 8 * (2 : ℝ) ^ (-√(n : ℝ) / 2) := by
    have hosc_le : osc ≤ 2 * (2 : ℝ) ^ (-3 * √(n : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hrtail two_pos.le
    calc ∑ i : Fin N, (c_vec i : ℝ) ^ 2 = (N : ℝ) * osc ^ 2 := hsum_c_eq
      _ ≤ (2 * (2 : ℝ) ^ √(n : ℝ)) * (2 * (2 : ℝ) ^ (-3 * √(n : ℝ) / 4)) ^ 2 :=
          mul_le_mul hceil_ub (pow_le_pow_left₀ hosc_nonneg hosc_le 2) (sq_nonneg _) (by positivity)
      _ = 8 * ((2 : ℝ) ^ √(n : ℝ) * ((2 : ℝ) ^ (-3 * √(n : ℝ) / 4)) ^ 2) := by ring
      _ = 8 * (2 : ℝ) ^ (-√(n : ℝ) / 2) := by
          rw [sq, ← mul_assoc ((2 : ℝ) ^ √(n : ℝ)), ← Real.rpow_add two_pos,
            ← Real.rpow_add two_pos]
          congr 2; ring
  have hmcd_bound : π_meas.real {h | G h < (∫ h', G h' ∂π_meas) - τ_mcd} ≤
      Real.exp (-((μ_lb / 40) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2)) := by
    have hN1 : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hceil_lb
      linarith
    have hlt1 : stdPhi (r / B) < 1 :=
      cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (r / B)
    have hosc_pos : 0 < osc := by dsimp [osc]; linarith
    have hspos : 0 < ∑ i : Fin N, (c_vec i : ℝ) ^ 2 := by
      rw [hsum_c_eq]
      exact mul_pos (Nat.cast_pos.2 hN1) (sq_pos_of_pos hosc_pos)
    refine hmcd.le.trans (Real.exp_le_exp.2 ?_)
    have h1 : τ_mcd ^ 2 / (8 * (2 : ℝ) ^ (-√(n : ℝ) / 2)) ≤
        τ_mcd ^ 2 / ∑ i : Fin N, (c_vec i : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hspos hsum_sq_le
    have h2 : τ_mcd ^ 2 / (8 * (2 : ℝ) ^ (-√(n : ℝ) / 2)) =
        ((μ_lb / 40) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2) := by
      dsimp [τ_mcd]
      rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
      congr 2; ring
    rw [neg_div, neg_mul]
    linarith
  have hpre_eq : ν.real (zip ⁻¹' {h | G h < (∫ h', G h' ∂π_meas) - τ_mcd}) =
      π_meas.real {h | G h < (∫ h', G h' ∂π_meas) - τ_mcd} :=
    hmp_zip.measureReal_preimage
      (measurableSet_lt (f := G) (g := fun _ ↦ (∫ h', G h' ∂π_meas) - τ_mcd)
        hGm measurable_const).nullMeasurableSet
  calc ν.real {gp | gaussianVol (tolerantSelectedUnion r gp.1 gp.2) < (9 / 20 : ℝ) * μ}
      ≤ ν.real Bad + ν.real (zip ⁻¹' {h | G h < (∫ h', G h' ∂π_meas) - τ_mcd}) :=
        (measureReal_mono hsub_fail).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-8 * √(n : ℝ)) +
          Real.exp (-((μ_lb / 40) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2)) := by
        rw [hBad_prob, hpre_eq]
        exact add_le_add hBadG_prob hmcd_bound

/-! ### Proposition 22 (`prop:tolerant-no-distance`, `anindya-distance-to-convexity.tex:50-100`) -/

/-- Linear isometric embedding `(xC, t) ↦ tolEmbed U xC t` from $\mathbb{R}^n \times \mathbb{R}$
onto $\mathbb{R}^{n+1}$. -/
@[expose]
noncomputable def tolEmbedLinear {n : ℕ} (U : OrthogonalGroup (n + 1)) :
    (Euc n × ℝ) →ₗ[ℝ] Euc (n + 1) where
  toFun p := tolEmbed U p.1 p.2
  map_add' p q := by
    simp only [tolEmbed_eq_orthAct]
    rw [← map_add]
    congr 1
    ext k
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c p := by
    simp only [tolEmbed_eq_orthAct]
    rw [← map_smul]
    congr 1
    ext k
    simp only [WithLp.ofLp_smul, Pi.smul_apply]
    split_ifs <;> rfl

/-- Exact no-distance lower-bound parameter $\varepsilon_2 := \frac{1 - 2c_2}{6} \cdot 0.9 \cdot
\mathbb{E}_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}[\mathrm{Vol}(\bigsqcup_{i=1}^N
\boldsymbol{U}_i)]
- \tau$ (`anindya-distance-to-convexity.tex:53-55`). -/
@[expose]
noncomputable def tolerantEps2 (n N : ℕ) (c₁ c₂ τ : ℝ) : ℝ :=
  ((1 - 2 * c₂) / 6) * (9 / 10) *
    (∫ g, gaussianVol (nazarovUniqueUnion (nazarovRadius n N c₁) g) ∂nazarovDraw n N) - τ

/-- Deterministic fiber lower bound for **Proposition 22**: for every outcome `(U, g, P)`,
$\mathrm{dist}(f_{\mathrm{no}}, \mathcal{P}_{\mathrm{conv}}) \ge \frac{1 - 2c_2}{3}
\mathrm{Vol}(\bigsqcup_{i \in P} U_i) - \tau$. -/
theorem distToConvex_tolerantNoSet_ge {n N : ℕ} (r : ℝ) {c₂ τ : ℝ} (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hn : 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ)) (ω : TolerantSample n N) :
    ((1 - 2 * c₂) / 3) * gaussianVol (tolerantSelectedUnion r ω.2.1 ω.2.2) - τ ≤
      distToConvex (tolerantNoSet r c₂ τ ω) := by
  rcases ω with ⟨U, g, P⟩
  rw [le_distToConvex_iff]
  intro L hL_mem
  have hL_conv : Convex ℝ L := mem_Pconv_iff.1 hL_mem
  obtain ⟨M, hMm, hsubM, hvolM⟩ :=
    exists_measurable_superset_symmDiff (tolerantNoSet r c₂ τ (U, g, P)) L
  let D₀ : Set (Euc (n + 1)) := M ∪ (tolerantShell n τ)ᶜ
  have hD₀m : MeasurableSet D₀ := hMm.union (measurableSet_tolerantShell n τ).compl
  have hD₀_ub : gaussianVol D₀ ≤
      gaussianVol (symmDiff (tolerantNoSet r c₂ τ (U, g, P)) L) + τ := by
    calc gaussianVol D₀ ≤ gaussianVol M + gaussianVol (tolerantShell n τ)ᶜ :=
          measureReal_union_le _ _
      _ ≤ gaussianVol (symmDiff (tolerantNoSet r c₂ τ (U, g, P)) L) + τ := by
          rw [hvolM]
          exact add_le_add le_rfl (prob_compl_tolerantShell_le hτ0 hτ1 hn)
  -- Pull `D₀` back to `Euc n × ℝ` via `tolEmbedLinear U`
  let E : Set (Euc n × ℝ) := (tolEmbedLinear U) ⁻¹' D₀
  have hEm : MeasurableSet E :=
    hD₀m.preimage (tolEmbedLinear U).continuous_of_finiteDimensional.measurable
  have hvol_E : gaussianVol D₀ = ((gaussianMeasure n).prod (gaussianReal 0 1)).real E := by
    have hpre : D₀ = (fun x ↦ (tolControl U x, tolAction U x)) ⁻¹' E := by
      ext x
      simp [E, tolEmbedLinear, tolEmbed_tolControl_tolAction]
    rw [gaussianVol_eq_measureReal, hpre,
      (measurePreserving_tolControl_prod_tolAction U).measureReal_preimage hEm.nullMeasurableSet]
  have hfub : ((gaussianMeasure n).prod (gaussianReal 0 1)).real E =
      ∫ xC, (gaussianReal 0 1).real {t : ℝ | (xC, t) ∈ E} ∂gaussianMeasure n := by
    rw [measureReal_def, Measure.prod_apply hEm]
    have hfin : ∫⁻ xC, (gaussianReal 0 1) (Prod.mk xC ⁻¹' E) ∂gaussianMeasure n =
        ∫⁻ xC, ENNReal.ofReal ((gaussianReal 0 1).real {t : ℝ | (xC, t) ∈ E})
          ∂gaussianMeasure n :=
      lintegral_congr fun xC ↦ by
        change (gaussianReal 0 1) {t : ℝ | (xC, t) ∈ E} = _
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hint : Integrable (fun xC ↦ (gaussianReal 0 1).real {t : ℝ | (xC, t) ∈ E})
        (gaussianMeasure n) :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hEm)).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [hfin, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  -- Fiber lower bound on `xC ∈ tolerantSelectedUnion r g P`
  obtain ⟨hq12, hq20, hsym1, hsym2, _⟩ := tolerantQuantile_order hc₂0 hc₂1
  obtain ⟨hmTop, hmMid, hmBot, _⟩ := gaussianReal_tolerantRegions hc₂0 hc₂1
  have hfiber : ∀ xC ∈ tolerantSelectedUnion r g P,
      (1 - 2 * c₂) / 3 ≤ (gaussianReal 0 1).real {t : ℝ | (xC, t) ∈ E} := by
    intro xC hxC
    obtain ⟨i, hPi, hxi⟩ := mem_iUnion₂.1 hxC
    -- Helper: membership of `tolEmbed U xC t` in `tolerantNoSet`
    have hmem_TopBot : ∀ t : ℝ, (t ∈ tolerantTop c₂ ∨ t ∈ tolerantBottom c₂) →
        tolEmbed U xC t ∈ tolerantShell n τ →
        tolEmbed U xC t ∈ tolerantNoSet r c₂ τ (U, g, P) := by
      intro t ht hsh
      have hnot_curb : t ∉ tolerantCurb c₂ := by
        rw [tolerantRegions_partition hc₂0 hc₂1]
        rcases ht with hT | hB
        · exact not_not.2 (Or.inl hT)
        · exact not_not.2 (Or.inr (Or.inr hB))
      have hnot_mid : t ∉ tolerantMiddle c₂ := by
        simp only [mem_tolerantTop_iff, mem_tolerantMiddle_iff, mem_tolerantBottom_iff] at ht ⊢
        rw [hsym1]
        rw [hsym2] at ht
        rcases ht with hT | hB <;> intro ⟨hm1, hm2⟩ <;> linarith
      refine ⟨hsh, Or.inr ⟨i, ?_, ?_, Or.inl ⟨hPi, ?_⟩⟩⟩
      · simpa using hxi
      · simpa using hnot_curb
      · simpa using hnot_mid
    have hnotMem_Mid : ∀ t ∈ tolerantMiddle c₂,
        tolEmbed U xC t ∉ tolerantNoSet r c₂ τ (U, g, P) := by
      rintro t ht ⟨_, hBody | ⟨j, hxj, _, hbranch⟩⟩
      · rw [tolControl_tolEmbed] at hBody
        exact hxi.1.2 (Set.mem_iInter.1 hBody.2 i)
      · rw [tolControl_tolEmbed] at hxj
        rw [tolAction_tolEmbed] at hbranch
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.1
            (pairwiseDisjoint_nazarovUniqueFlap r g (Set.mem_univ j) (Set.mem_univ i) hne) hxj hxi
        subst hji
        rcases hbranch with ⟨_, hnmid⟩ | ⟨hPf, _⟩
        · exact hnmid ht
        · dsimp at hPf; rw [hPi] at hPf; exact Bool.noConfusion hPf
    by_cases hexTop : ∃ t₁ ∈ tolerantTop c₂, tolEmbed U xC t₁ ∈ L
    · by_cases hexBot : ∃ t₃ ∈ tolerantBottom c₂, tolEmbed U xC t₃ ∈ L
      · obtain ⟨t₁, ht₁, hL₁⟩ := hexTop
        obtain ⟨t₃, ht₃, hL₃⟩ := hexBot
        have hsub_mid : tolerantMiddle c₂ ⊆ {t : ℝ | (xC, t) ∈ E} := by
          intro t₂ ht₂
          have ht₁_lt : t₁ < t₂ := by
            simp only [mem_tolerantTop_iff, mem_tolerantMiddle_iff] at ht₁ ht₂
            linarith
          have ht₂_lt : t₂ < t₃ := by
            simp only [mem_tolerantMiddle_iff, mem_tolerantBottom_iff] at ht₂ ht₃
            rw [hsym1] at ht₂
            rw [hsym2] at ht₃
            linarith
          set α : ℝ := (t₂ - t₁) / (t₃ - t₁)
          have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
          have h1α0 : 0 ≤ 1 - α := by
            dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
          have hcomb_t : (1 - α) * t₁ + α * t₃ = t₂ := by
            have h31 : t₃ - t₁ ≠ 0 := by linarith
            dsimp [α]; field_simp [h31]; ring
          have hcomb_vec : (1 - α) • tolEmbed U xC t₁ + α • tolEmbed U xC t₃ =
              tolEmbed U xC t₂ := by
            change (1 - α) • tolEmbedLinear U (xC, t₁) + α • tolEmbedLinear U (xC, t₃) =
              tolEmbedLinear U (xC, t₂)
            rw [← map_smul, ← map_smul, ← map_add]
            congr 1
            ext1
            · change (1 - α) • xC + α • xC = xC
              rw [← add_smul, sub_add_cancel, one_smul]
            · exact hcomb_t
          have hL₂ : tolEmbed U xC t₂ ∈ L := hcomb_vec ▸ hL_conv hL₁ hL₃ h1α0 hα0 (by ring)
          change tolEmbed U xC t₂ ∈ M ∪ (tolerantShell n τ)ᶜ
          exact Or.inl (hsubM (Or.inr ⟨hL₂, hnotMem_Mid t₂ ht₂⟩))
        exact hmMid.symm.trans_le (measureReal_mono hsub_mid)
      · push Not at hexBot
        have hsub_bot : tolerantBottom c₂ ⊆ {t : ℝ | (xC, t) ∈ E} := by
          intro t₃ ht₃
          change tolEmbed U xC t₃ ∈ M ∪ (tolerantShell n τ)ᶜ
          by_cases hsh : tolEmbed U xC t₃ ∈ tolerantShell n τ
          · exact Or.inl (hsubM (Or.inl ⟨hmem_TopBot t₃ (Or.inr ht₃) hsh, hexBot t₃ ht₃⟩))
          · exact Or.inr hsh
        exact hmBot.symm.trans_le (measureReal_mono hsub_bot)
    · push Not at hexTop
      have hsub_top : tolerantTop c₂ ⊆ {t : ℝ | (xC, t) ∈ E} := by
        intro t₁ ht₁
        change tolEmbed U xC t₁ ∈ M ∪ (tolerantShell n τ)ᶜ
        by_cases hsh : tolEmbed U xC t₁ ∈ tolerantShell n τ
        · exact Or.inl (hsubM (Or.inl ⟨hmem_TopBot t₁ (Or.inl ht₁) hsh, hexTop t₁ ht₁⟩))
        · exact Or.inr hsh
      exact hmTop.symm.trans_le (measureReal_mono hsub_top)
  have hint_E : Integrable (fun xC ↦ (gaussianReal 0 1).real {t : ℝ | (xC, t) ∈ E})
      (gaussianMeasure n) :=
    Integrable.of_bound
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hEm)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hmono := integral_mono
    ((integrable_const ((1 - 2 * c₂) / 3)).indicator (measurableSet_tolerantSelectedUnion r g P))
    hint_E fun xC ↦ by
      by_cases hxC : xC ∈ tolerantSelectedUnion r g P
      · rw [indicator_of_mem hxC]; exact hfiber xC hxC
      · rw [indicator_of_notMem hxC]; exact measureReal_nonneg
  have hind_eq : ∫ xC, (tolerantSelectedUnion r g P).indicator
      (fun _ ↦ (1 - 2 * c₂) / 3) xC ∂gaussianMeasure n =
      ((1 - 2 * c₂) / 3) * gaussianVol (tolerantSelectedUnion r g P) := by
    have heq : (tolerantSelectedUnion r g P).indicator (fun _ ↦ (1 - 2 * c₂) / 3) =
        fun xC ↦ ((1 - 2 * c₂) / 3) * (tolerantSelectedUnion r g P).indicator 1 xC :=
      funext fun xC ↦ by by_cases hxC : xC ∈ tolerantSelectedUnion r g P <;> simp [hxC]
    rw [heq, integral_const_mul, integral_indicator_one (measurableSet_tolerantSelectedUnion r g P),
      gaussianVol_eq_measureReal]
  rw [hind_eq, ← hfub, ← hvol_E] at hmono
  linarith

/-- **Proposition 22 (`prop:tolerant-no-distance`, `anindya-distance-to-convexity.tex:57-100`)**:
for any constants $c_1 > 0$, $0 < c_2 < 1/2$, and $0 < \tau \le 1$, with probability $1 - o(1)$
over $\omega \sim \mathcal{D}_{\mathrm{no}}$ ($N = \lceil 2^{\sqrt{n}} \rceil$) we have
$\mathrm{dist}(f_{\mathrm{no}}, \mathcal{P}_{\mathrm{conv}}) \ge \varepsilon_2$. -/
theorem prop_tolerant_no_distance {c₁ c₂ τ : ℝ} (hc₁ : 0 < c₁) (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    Tendsto (fun n : ℕ ↦
      (tolerantMeasure n (nazarovDefaultN n)).real
        {ω | tolerantEps2 n (nazarovDefaultN n) c₁ c₂ τ ≤
          distToConvex (tolerantNoSet (nazarovRadius n (nazarovDefaultN n) c₁) c₂ τ ω)})
      atTop (𝓝 1) := by
  have hconc := tolerantSelectedUnion_concentration hc₁
  have hsn : ∀ᶠ n : ℕ in atTop, 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ) := by
    have ht : Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact ht.eventually (eventually_ge_atTop _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hsn] with n hn
  set N := nazarovDefaultN n
  set r := nazarovRadius n N c₁
  set μ := ∫ g', gaussianVol (nazarovUniqueUnion r g') ∂nazarovDraw n N
  let GoodGP : Set ((Fin N → Euc n) × (Fin N → Bool)) :=
    {gp | (9 / 20 : ℝ) * μ ≤ gaussianVol (tolerantSelectedUnion r gp.1 gp.2)}
  have hsub : (univ ×ˢ GoodGP : Set (TolerantSample n N)) ⊆
      {ω | tolerantEps2 n N c₁ c₂ τ ≤ distToConvex (tolerantNoSet r c₂ τ ω)} := by
    rintro ⟨U, g, P⟩ ⟨_, hgp⟩
    have hd := distToConvex_tolerantNoSet_ge r hc₂0 hc₂1 hτ0 hτ1 hn (U, g, P)
    change (9 / 20 : ℝ) * μ ≤ gaussianVol (tolerantSelectedUnion r g P) at hgp
    have hmul := mul_le_mul_of_nonneg_left hgp (show 0 ≤ (1 - 2 * c₂) / 3 by linarith)
    dsimp [tolerantEps2]
    linarith
  have hprob_eq : (tolerantMeasure n N).real (univ ×ˢ GoodGP) =
      ((nazarovDraw n N).prod (fairCoinMeasure N)).real GoodGP := by
    rw [tolerantMeasure_eq_prod]
    rw [measureReal_prod_prod, probReal_univ, one_mul]
  exact hprob_eq ▸ measureReal_mono hsub

/-- Measurable high-probability no-event version of **Proposition 22** for direct plugging into
`yao_two_distributions`. -/
theorem exists_measurable_goodNo_tolerant {c₁ c₂ τ : ℝ} (hc₁ : 0 < c₁) (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ Gno : Set (TolerantSample n (nazarovDefaultN n)),
        MeasurableSet Gno ∧
        (9 / 10 : ℝ) ≤ (tolerantMeasure n (nazarovDefaultN n)).real Gno ∧
        ∀ ω ∈ Gno, tolerantEps2 n (nazarovDefaultN n) c₁ c₂ τ ≤
          distToConvex (tolerantNoSet (nazarovRadius n (nazarovDefaultN n) c₁) c₂ τ ω) := by
  have hconc := tolerantSelectedUnion_concentration hc₁
  have hev1 := hconc.eventually (lt_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1))
  have hev2 : ∀ᶠ n : ℕ in atTop, 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
      (eventually_ge_atTop _)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev1.and hev2)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hprob, hshell⟩ := hn₀ n hn
  set N := nazarovDefaultN n
  set r := nazarovRadius n N c₁
  set μ := ∫ g', gaussianVol (nazarovUniqueUnion r g') ∂nazarovDraw n N
  let GoodGP : Set ((Fin N → Euc n) × (Fin N → Bool)) :=
    {gp | (9 / 20 : ℝ) * μ ≤ gaussianVol (tolerantSelectedUnion r gp.1 gp.2)}
  have hGm : MeasurableSet GoodGP :=
    measurableSet_le measurable_const (measurable_gaussianVol_tolerantSelectedUnion n N r)
  refine ⟨univ ×ˢ GoodGP, MeasurableSet.univ.prod hGm, ?_, ?_⟩
  · rw [tolerantMeasure_eq_prod]
    rw [measureReal_prod_prod, probReal_univ, one_mul]
    exact hprob.le
  · rintro ⟨U, g, P⟩ ⟨_, hgp⟩
    have hd := distToConvex_tolerantNoSet_ge r hc₂0 hc₂1 hτ0 hτ1 hshell (U, g, P)
    change (9 / 20 : ℝ) * μ ≤ gaussianVol (tolerantSelectedUnion r g P) at hgp
    have hmul := mul_le_mul_of_nonneg_left hgp (show 0 ≤ (1 - 2 * c₂) / 3 by linarith)
    dsimp [tolerantEps2]
    linarith

/-! ### Parameter Separation (`eq:constants`, `eq:make-me-constant`) -/

/-- **Equation (`eq:make-me-constant`, `anindya-distance-to-convexity.tex:105-172`)**:
at the paper's constant $c_1 = 1 / 100$ (using **Lemma 11** `flaps_vs_dog_ears`), choosing constant
$c_2 = \tau = 10^{-4} \cdot c_0 \cdot c_1$ gives $\varepsilon_2 - \varepsilon_1 \ge
\Omega(\mathbb{E}[\mathrm{Vol}(\bigsqcup_{i=1}^N \boldsymbol{U}_i)]) = \Omega(1)$ for all
sufficiently large $n$. -/
theorem tolerantEps_gap_paper_constants :
    ∃ c₂ τ γ : ℝ, 0 < c₂ ∧ c₂ < 1 / 2 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 < γ ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        γ ≤ tolerantEps1 n (nazarovDefaultN n) (1 / 100) c₂ τ ∧
        tolerantEps1 n (nazarovDefaultN n) (1 / 100) c₂ τ + γ ≤
          tolerantEps2 n (nazarovDefaultN n) (1 / 100) c₂ τ ∧
        tolerantEps2 n (nazarovDefaultN n) (1 / 100) c₂ τ < 1 / 2 := by
  obtain ⟨c₀, hc₀_pos, hc₀_spec⟩ := unique_expected_volume_lb_adaptive
  obtain ⟨n₁, hn₁⟩ := hc₀_spec (1 / 100) (by norm_num) (by norm_num)
  set c₂ : ℝ := min (1 / 100) ((1 / 10000) * c₀)
  have hc₂_pos : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hc₂_le1 : c₂ ≤ 1 / 100 := min_le_left _ _
  have hc₂_le2 : c₂ ≤ (1 / 10000) * c₀ := min_le_right _ _
  refine ⟨c₂, c₂, c₂, hc₂_pos, by linarith, hc₂_pos, by linarith, hc₂_pos,
    max 1 n₁, fun n hn ↦ ?_⟩
  have hn_1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_n1 : n₁ ≤ n := le_trans (le_max_right _ _) hn
  set N := nazarovDefaultN n
  set r := nazarovRadius n N (1 / 100)
  set μU := ∫ g, gaussianVol (nazarovUniqueUnion r g) ∂nazarovDraw n N
  set μD := ∫ g, gaussianVol (nazarovHighDegreeFlaps r g 2) ∂nazarovDraw n N
  have hμU_nn : 0 ≤ μU := integral_nonneg fun _ ↦ gaussianVol_nonneg _
  have hμU_lb : c₀ * (1 / 100) ≤ μU := hn₁ n hn_n1
  have hμU_ub : μU ≤ 1 := by
    have hint : Integrable (fun g ↦ gaussianVol (nazarovUniqueUnion r g)) (nazarovDraw n N) :=
      Integrable.of_bound (measurable_gaussianVol_nazarovUniqueUnion n N r).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
    exact (integral_mono hint (integrable_const 1) fun _ ↦ gaussianVol_le_one _).trans_eq (by simp)
  have hμD_nonneg : 0 ≤ μD := integral_nonneg fun _ ↦ gaussianVol_nonneg _
  have hN_gt : 2 * (1 / 100 : ℝ) < (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) := Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
    linarith [show (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) from Nat.le_ceil _]
  have hdog : 198 * μD ≤ μU := by
    have h := flaps_vs_dog_ears hn_1 (c₁ := 1 / 100) (by norm_num) hN_gt
    linarith [show (2 / (1 / 100 : ℝ) - 2) = 198 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · rw [tolerantEps1_eq]; change c₂ ≤ 2 * c₂ + c₂ + 2 * μD; linarith
  · rw [tolerantEps1_eq]; dsimp [tolerantEps2]
    change (2 * c₂ + c₂ + 2 * μD) + c₂ ≤ ((1 - 2 * c₂) / 6) * (9 / 10) * μU - c₂
    have hcoef : (14 / 100 : ℝ) * μU ≤ ((1 - 2 * c₂) / 6) * (9 / 10) * μU :=
      mul_le_mul_of_nonneg_right (by linarith) hμU_nn
    linarith
  · dsimp [tolerantEps2]
    change ((1 - 2 * c₂) / 6) * (9 / 10) * μU - c₂ < 1 / 2
    have hcoef : ((1 - 2 * c₂) / 6) * (9 / 10) * μU ≤ (3 / 20 : ℝ) * 1 :=
      mul_le_mul (by linarith) hμU_ub hμU_nn (by norm_num)
    linarith

/-- **Uniform $n$-independent constants $0 < \varepsilon_1^\star < \varepsilon_2^\star < 1 / 2$**
for **Theorem 2 (`thm:tolerant`, `intro.tex:69-71`)**: choosing $c_1 := \min(1/100, c_0 / 20)$ and
$c_2 = \tau := c_0 c_1 / 100$ bounds $\varepsilon_1(n) \le 0.08 c_0 c_1 < 0.09 c_0 c_1 \le
\varepsilon_2(n)$ simultaneously for all $n \ge n_0$. -/
theorem tolerantConstEps_bounds :
    ∃ c₁ c₂ τ ε₁ ε₂ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ c₂ < 1 / 2 ∧ 0 < τ ∧ τ ≤ 1 ∧
      0 < ε₁ ∧ ε₁ < ε₂ ∧ ε₂ < 1 / 2 ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        tolerantEps1 n (nazarovDefaultN n) c₁ c₂ τ ≤ ε₁ ∧
        ε₂ ≤ tolerantEps2 n (nazarovDefaultN n) c₁ c₂ τ := by
  obtain ⟨c₀, hc₀_pos, hc₀_spec⟩ := unique_expected_volume_lb_adaptive
  -- Note `c₀ ≤ 1` since at any large `n`, `c₀ * (1/2) ≤ E[Vol] ≤ 1`, or just clamp `c₀' := min c₀
  -- 1`!
  set c₀' : ℝ := min c₀ 1
  have hc₀'_pos : 0 < c₀' := lt_min hc₀_pos one_pos
  have hc₀'_le1 : c₀' ≤ 1 := min_le_right _ _
  have hc₀'_le : c₀' ≤ c₀ := min_le_left _ _
  set c₁ : ℝ := min (1 / 100) (c₀' / 20)
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (by positivity)
  have hc₁_le_100 : c₁ ≤ 1 / 100 := min_le_left _ _
  have hc₁_le_c0 : c₁ ≤ c₀' / 20 := min_le_right _ _
  set c₂ : ℝ := c₀' * c₁ / 100
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_lt : c₂ < 1 / 100 := by dsimp [c₂]; nlinarith
  set ε₁ : ℝ := (8 / 100) * c₀' * c₁
  set ε₂ : ℝ := (9 / 100) * c₀' * c₁
  obtain ⟨n₁, hn₁⟩ := hc₀_spec c₁ hc₁_pos (by linarith)
  refine ⟨c₁, c₂, c₂, ε₁, ε₂, hc₁_pos, hc₂_pos, by linarith, hc₂_pos, by linarith,
    by positivity, by dsimp [ε₁, ε₂]; nlinarith, by dsimp [ε₂]; nlinarith,
    max 1 n₁, fun n hn ↦ ?_⟩
  have hn_1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_n1 : n₁ ≤ n := le_trans (le_max_right _ _) hn
  set N := nazarovDefaultN n
  set r := nazarovRadius n N c₁
  have hN_gt : 2 * c₁ < (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) := Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
    linarith [show (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) from Nat.le_ceil _]
  have hdog_ub : ∫ g, gaussianVol (nazarovHighDegreeFlaps r g 2) ∂nazarovDraw n N ≤
      c₁ ^ 2 / 2 := by
    rw [integral_gaussianVol_eq (measurableSet_uncurry_nazarovHighDegreeFlaps n N r 2)]
    refine (integral_mono
      (integrable_prob_of_uncurry (measurableSet_uncurry_nazarovHighDegreeFlaps n N r 2))
      (integrable_const (c₁ ^ 2 / 2)) fun x ↦ ?_).trans_eq (by simp)
    by_cases hx : ‖x‖ ≤ √(n : ℝ)
    · simpa [Nat.factorial] using prob_mem_nazarovHighDegreeFlaps_le hn_1 hc₁_pos hN_gt hx 2
    · have hemp : {g : Fin N → Euc n | x ∈ nazarovHighDegreeFlaps r g 2} = ∅ := by
        ext g
        simp only [mem_ofPred_eq, mem_nazarovHighDegreeFlaps_iff, mem_nazarovFlapInter_iff,
          Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro T hT hmem
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
        exact hx (mem_nazarovFlap_iff.1 (hmem i hi)).1
      rw [hemp, measureReal_empty]
      positivity
  have hμU_lb : c₀' * c₁ ≤ ∫ g, gaussianVol (nazarovUniqueUnion r g) ∂nazarovDraw n N :=
    (mul_le_mul_of_nonneg_right hc₀'_le hc₁_pos.le).trans (hn₁ n hn_n1)
  refine ⟨?_, ?_⟩
  · rw [tolerantEps1_eq]; dsimp [ε₁, c₂]
    have hsq : c₁ ^ 2 ≤ (c₀' / 20) * c₁ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hc₁_le_c0 hc₁_pos.le
    linarith
  · dsimp [tolerantEps2, ε₂]
    change (9 / 100 : ℝ) * c₀' * c₁ ≤
      ((1 - 2 * c₂) / 6) * (9 / 10) *
        (∫ g, gaussianVol (nazarovUniqueUnion r g) ∂nazarovDraw n N) - c₂
    have hcoef : (14 / 100 : ℝ) * (c₀' * c₁) ≤
        ((1 - 2 * c₂) / 6) * (9 / 10) *
          (∫ g, gaussianVol (nazarovUniqueUnion r g) ∂nazarovDraw n N) :=
      mul_le_mul (by linarith) hμU_lb (by positivity) (by linarith)
    have hprod_pos : 0 < c₀' * c₁ := mul_pos hc₀'_pos hc₁_pos
    dsimp [c₂] at hcoef ⊢
    linarith

end Papers.arxiv_2410_17958
