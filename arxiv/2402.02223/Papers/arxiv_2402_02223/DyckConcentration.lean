module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Largest bipartite sub-matchings of a random ordered matching or a problem with
   socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02223.CatalanSubfamilies
import PaperLib.Probability.Concentration.UniformSubset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Dyck Measure, Conditional Pushforwards, and Height Concentration

Uniform probability distribution `uniformDyckMeasure n mDyck` on Dyck words of semilength `n`,
conditional distribution pushforwards from `IsCrossingFree` and `IsNestingFree` matchings under
`dyckTrace`, Chernoff-bound height concentration for uniform Dyck words, and conditional
sock-number concentration for Remark 3.1 of Andrzej Dudek, Jarosław Grytczuk, and
Andrzej Ruciński, *Largest bipartite sub-matchings of a random ordered matching or a problem with
socks* (`arXiv:2402.02223v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.uniformDyckMeasure`,
  `Papers.arxiv_2402_02223.OrderedMatching.uniformDyckMeasure_def`,
  `Papers.arxiv_2402_02223.OrderedMatching.isProbabilityMeasure_uniformDyckMeasure`,
  `Papers.arxiv_2402_02223.OrderedMatching.uniformDyckMeasure_real_setOf`: uniform probability
  measure on Dyck words of semilength `n` (parameterized explicitly over
  `mDyck : MeasurableSpace DyckWord`) and its event-mass formula.
- `Papers.arxiv_2402_02223.OrderedMatching.cond_uniformMeasure_eq_uniformOn`,
  `Papers.arxiv_2402_02223.OrderedMatching.map_dyckTrace_cond_isCrossingFree`,
  `Papers.arxiv_2402_02223.OrderedMatching.map_dyckTrace_cond_isNestingFree`: conditional
  matching distributions on crossing-free and nesting-free matchings and their pushforward
  equality to `uniformDyckMeasure n mDyck` along `dyckTrace`.
- `Papers.arxiv_2402_02223.OrderedMatching.uniformDyckMeasure_real_dyckPrefixHeight_ge`,
  `Papers.arxiv_2402_02223.OrderedMatching.uniformDyckMeasure_real_dyckHeight_ge`,
  `Papers.arxiv_2402_02223.OrderedMatching.dyckHeight_tendsto_aas`,
  `Papers.arxiv_2402_02223.OrderedMatching.dyckHeight_tendsto_aas_discrete`: finite-sample
  Chernoff bounds and asymptotic almost sure `O(√(n log n))` height concentration for uniform Dyck
  words (plus non-vacuous discrete instantiation on `⊤`).
- `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_cond_isCrossingFree_tendsto_aas`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_cond_isNestingFree_tendsto_aas`:
  conditional `O(√(n log n))` sock-number concentration on crossing-free and nesting-free ordered
  `2`-matchings.

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{enu}`, Remark 3.1): equivalence of the conditional distributions on
    crossing-free and nesting-free `2`-matchings with the uniform Dyck sequence law via `tr(M)`,
    and asymptotic almost sure `O(\sqrt{n \log n})` concentration of `h(tr(M))` and `y(M)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset MeasureTheory ProbabilityTheory Filter

namespace OrderedMatching

/-! ### 1. Uniform Dyck Measure and Conditional Pushforwards -/

section UniformDyckMeasure

private lemma catalan_pos (n : ℕ) : 0 < catalan n :=
  Nat.pos_of_mul_pos_left
    (by rw [succ_mul_catalan_eq_centralBinom]; exact Nat.centralBinom_pos n)

/-- The uniform probability measure on Dyck words of semilength `n` with respect to a measurable
space `mDyck : MeasurableSpace DyckWord`, defined as `ProbabilityTheory.uniformOn Set.univ`. -/
@[expose] noncomputable def uniformDyckMeasure (n : ℕ) (mDyck : MeasurableSpace DyckWord) :
    @Measure {p : DyckWord // p.semilength = n} (@Subtype.instMeasurableSpace _ _ mDyck) :=
  let _ : MeasurableSpace DyckWord := mDyck
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `uniformDyckMeasure`. -/
lemma uniformDyckMeasure_def (n : ℕ) (mDyck : MeasurableSpace DyckWord) :
    uniformDyckMeasure n mDyck =
      @ProbabilityTheory.uniformOn {p : DyckWord // p.semilength = n}
        (@Subtype.instMeasurableSpace _ _ mDyck) Set.univ :=
  rfl

/-- For every `n : ℕ`, `uniformDyckMeasure n mDyck` is a probability measure whenever singletons
are measurable in `mDyck`. -/
theorem isProbabilityMeasure_uniformDyckMeasure (n : ℕ) (mDyck : MeasurableSpace DyckWord)
    (hmDyck : @MeasurableSingletonClass DyckWord mDyck) :
    @IsProbabilityMeasure {p : DyckWord // p.semilength = n}
      (@Subtype.instMeasurableSpace _ _ mDyck) (uniformDyckMeasure n mDyck) := by
  let _ : MeasurableSpace DyckWord := mDyck
  let _ : MeasurableSingletonClass DyckWord := hmDyck
  have hne : (Set.univ : Set {p : DyckWord // p.semilength = n}).Nonempty := by
    rw [← Set.nonempty_iff_univ_nonempty, ← Fintype.card_pos_iff,
      DyckWord.card_dyckWord_semilength_eq_catalan]
    exact catalan_pos n
  rw [uniformDyckMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ hne

/-- Real measure of an event under `uniformDyckMeasure n mDyck`, equal to the fraction of Dyck
words of semilength `n` satisfying `P`. -/
theorem uniformDyckMeasure_real_setOf (n : ℕ) (mDyck : MeasurableSpace DyckWord)
    (hmDyck : @MeasurableSingletonClass DyckWord mDyck)
    (P : {p : DyckWord // p.semilength = n} → Prop) [DecidablePred P] :
    (uniformDyckMeasure n mDyck).real {p : {p : DyckWord // p.semilength = n} | P p} =
      (#(Finset.univ.filter P) : ℝ) / (catalan n : ℝ) := by
  let _ : MeasurableSpace DyckWord := mDyck
  let _ : MeasurableSingletonClass DyckWord := hmDyck
  have hcoe : {p : {p : DyckWord // p.semilength = n} | P p} =
      ((Finset.univ.filter P : Finset {p : DyckWord // p.semilength = n}) :
        Set {p : DyckWord // p.semilength = n}) := by
    ext p
    simp
  rw [uniformDyckMeasure_def, hcoe, measureReal_def, ← Finset.coe_univ,
    ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Conditioning `uniformMeasure 2 n` on any subset `S` yields `ProbabilityTheory.uniformOn S`. -/
theorem cond_uniformMeasure_eq_uniformOn (n : ℕ) (S : Set (OrderedMatching 2 n)) :
    ProbabilityTheory.cond (uniformMeasure 2 n) S = ProbabilityTheory.uniformOn S := by
  rw [uniformMeasure_def, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_cond_eq_cond_inter' MeasurableSet.univ
      (Set.toFinite S).measurableSet (Measure.count_apply_lt_top.2 Set.finite_univ).ne,
    Set.univ_inter]
  rfl

private lemma bijOn_map_uniformOn_eq_uniformDyckMeasure (n : ℕ)
    (mDyck : MeasurableSpace DyckWord) (hmDyck : @MeasurableSingletonClass DyckWord mDyck)
    (S : Set (OrderedMatching 2 n))
    (hbij : Set.BijOn (fun M : OrderedMatching 2 n ↦
      (⟨M.dyckTrace, M.semilength_dyckTrace⟩ : {p : DyckWord // p.semilength = n})) S Set.univ) :
    @Measure.map _ _ _ (@Subtype.instMeasurableSpace _ _ mDyck)
        (fun M ↦ (⟨M.dyckTrace, M.semilength_dyckTrace⟩ : {p : DyckWord // p.semilength = n}))
        (ProbabilityTheory.cond (uniformMeasure 2 n) S) =
      uniformDyckMeasure n mDyck := by
  let _ : MeasurableSpace DyckWord := mDyck
  let _ : MeasurableSingletonClass DyckWord := hmDyck
  let f : OrderedMatching 2 n → {p : DyckWord // p.semilength = n} :=
    fun M ↦ ⟨M.dyckTrace, M.semilength_dyckTrace⟩
  have hf : Measurable f := measurable_of_countable f
  rw [cond_uniformMeasure_eq_uniformOn, uniformDyckMeasure_def]
  ext T hT
  have hS_fin : S.Finite := Set.toFinite S
  have hT_fin : (Set.univ ∩ T).Finite := Set.toFinite _
  have hinter : Set.BijOn f (S ∩ f ⁻¹' T) (Set.univ ∩ T) :=
    hbij.inter_mapsTo (fun _ hx ↦ hx) Set.inter_subset_right
  rw [Measure.map_apply hf hT, ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply
      hS_fin.measurableSet, ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply
      MeasurableSet.univ, Measure.count_apply hS_fin.measurableSet, Measure.count_apply
      MeasurableSet.univ, Measure.count_apply (hS_fin.inter_of_left _).measurableSet,
    Measure.count_apply hT_fin.measurableSet, Set.encard_congr hbij.equiv,
    Set.encard_congr hinter.equiv]

/-- Pushing forward the conditional uniform law on crossing-free `2`-matchings along `dyckTrace`
recovers the uniform measure `uniformDyckMeasure n mDyck` on Dyck words of semilength `n`. -/
theorem map_dyckTrace_cond_isCrossingFree (n : ℕ) (mDyck : MeasurableSpace DyckWord)
    (hmDyck : @MeasurableSingletonClass DyckWord mDyck) :
    @Measure.map _ _ _ (@Subtype.instMeasurableSpace _ _ mDyck)
        (fun M ↦ (⟨M.dyckTrace, M.semilength_dyckTrace⟩ : {p : DyckWord // p.semilength = n}))
        (ProbabilityTheory.cond (uniformMeasure 2 n)
          {M : OrderedMatching 2 n | M.IsCrossingFree}) =
      uniformDyckMeasure n mDyck := by
  refine bijOn_map_uniformOn_eq_uniformDyckMeasure n mDyck hmDyck
    {M : OrderedMatching 2 n | M.IsCrossingFree} ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro M₁ hM₁ M₂ hM₂ heq
    have heqv : dyckTraceCrossingFreeEquiv n ⟨M₁, hM₁⟩ =
        dyckTraceCrossingFreeEquiv n ⟨M₂, hM₂⟩ := by
      ext1
      simpa using congrArg Subtype.val heq
    exact congrArg Subtype.val ((dyckTraceCrossingFreeEquiv n).injective heqv)
  · intro p _
    refine ⟨((dyckTraceCrossingFreeEquiv n).symm p).1,
      ((dyckTraceCrossingFreeEquiv n).symm p).2, ?_⟩
    exact Subtype.ext (dyckTrace_dyckTraceCrossingFreeEquiv_symm p)

/-- Pushing forward the conditional uniform law on nesting-free `2`-matchings along `dyckTrace`
recovers the uniform measure `uniformDyckMeasure n mDyck` on Dyck words of semilength `n`. -/
theorem map_dyckTrace_cond_isNestingFree (n : ℕ) (mDyck : MeasurableSpace DyckWord)
    (hmDyck : @MeasurableSingletonClass DyckWord mDyck) :
    @Measure.map _ _ _ (@Subtype.instMeasurableSpace _ _ mDyck)
        (fun M ↦ (⟨M.dyckTrace, M.semilength_dyckTrace⟩ : {p : DyckWord // p.semilength = n}))
        (ProbabilityTheory.cond (uniformMeasure 2 n)
          {M : OrderedMatching 2 n | M.IsNestingFree}) =
      uniformDyckMeasure n mDyck := by
  refine bijOn_map_uniformOn_eq_uniformDyckMeasure n mDyck hmDyck
    {M : OrderedMatching 2 n | M.IsNestingFree} ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro M₁ hM₁ M₂ hM₂ heq
    exact eq_of_isNestingFree_of_dyckTrace_eq hM₁ hM₂ (congrArg Subtype.val heq)
  · intro p _
    refine ⟨((dyckTraceNestingFreeEquiv n).symm p).1,
      ((dyckTraceNestingFreeEquiv n).symm p).2, ?_⟩
    exact Subtype.ext (dyckTrace_dyckTraceNestingFreeEquiv_symm p)

end UniformDyckMeasure

/-! ### 2. Chernoff Bound for Prefix Signed Sums -/

section ChernoffBound

private lemma exp_add_exp_neg_div_two_le (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmean : (∑ b ∈ (Finset.univ : Finset Bool), g b) /
      (#(Finset.univ : Finset Bool) : ℝ) = 0 := by
    simp [g]
  have hosc : ∀ x ∈ (Finset.univ : Finset Bool), ∀ y ∈ (Finset.univ : Finset Bool),
      |g x - g y| ≤ (2 : ℝ) := by
    intro x _ y _
    cases x <;> cases y <;> norm_num [g]
  have h := ProbabilityTheory.finset_exp_mul_sub_mean_le (T := (Finset.univ : Finset Bool))
    Finset.univ_nonempty (by norm_num : (0 : ℝ) ≤ 2) hosc t
  rw [hmean] at h
  simpa [g, sub_zero, mul_one, mul_neg] using h.trans_eq (by congr 1; ring)

private noncomputable def prefixSignedSum (n k : ℕ) (w : Fin (2 * n) → Bool) : ℝ :=
  ∑ i : Fin (2 * n), if i.1 < k then (if w i then (1 : ℝ) else -1) else 0

private lemma sum_exp_prefixSignedSum_le (n k : ℕ) (t : ℝ) :
    ∑ w : Fin (2 * n) → Bool, Real.exp (t * prefixSignedSum n k w) ≤
      (4 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2) := by
  let f : Fin (2 * n) → Bool → ℝ := fun i b ↦
    Real.exp (t * (if i.1 < k then (if b then (1 : ℝ) else -1) else 0))
  have hprod_sum : (∏ i : Fin (2 * n), ∑ b : Bool, f i b) =
      ∑ w : Fin (2 * n) → Bool, Real.exp (t * prefixSignedSum n k w) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [f, prefixSignedSum]
    rw [← Real.exp_sum, Finset.mul_sum]
  have hfactor : ∀ i : Fin (2 * n),
      0 ≤ ∑ b : Bool, f i b ∧ ∑ b : Bool, f i b ≤ 2 * Real.exp (t ^ 2 / 2) := by
    intro i
    refine ⟨Finset.sum_nonneg fun b _ ↦ (Real.exp_pos _).le, ?_⟩
    rw [Fintype.sum_bool]
    dsimp only [f]
    by_cases hik : i.1 < k
    · simp only [hik, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
      linarith [exp_add_exp_neg_div_two_le t]
    · simp only [hik, ↓reduceIte, mul_zero, Real.exp_zero]
      have h1 : (1 : ℝ) ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
      linarith
  rw [← hprod_sum]
  calc ∏ i : Fin (2 * n), ∑ b : Bool, f i b
      ≤ ∏ _i : Fin (2 * n), (2 * Real.exp (t ^ 2 / 2)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hfactor i).1) (fun i _ ↦ (hfactor i).2)
    _ = (2 * Real.exp (t ^ 2 / 2)) ^ (2 * n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (4 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2) := by
        rw [mul_pow, show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num,
          ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

private lemma card_filter_prefixSignedSum_ge {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {η : ℝ}
    (hη : 0 ≤ η) :
    (#(Finset.univ.filter fun w : Fin (2 * n) → Bool ↦ η ≤ prefixSignedSum n k w) : ℝ) ≤
      (4 : ℝ) ^ n * Real.exp (-η ^ 2 / (4 * (n : ℝ))) := by
  classical
  let S := Finset.univ.filter fun w : Fin (2 * n) → Bool ↦ η ≤ prefixSignedSum n k w
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let t : ℝ := η / (2 * (n : ℝ))
  have ht : 0 ≤ t := by positivity
  have hmarkov : (#S : ℝ) * Real.exp (t * η) ≤
      ∑ w : Fin (2 * n) → Bool, Real.exp (t * prefixSignedSum n k w) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 ht)).trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun w ↦ (Real.exp_pos _).le
  have hmgf := hmarkov.trans (sum_exp_prefixSignedSum_le n k t)
  have hdiv : (#S : ℝ) ≤
      ((4 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2)) / Real.exp (t * η) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr hmgf
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  dsimp [t]
  field_simp [hn_pos.ne']
  ring

end ChernoffBound

/-! ### 3. Dyck Word Height Concentration -/

section DyckHeightConcentration

private def boolAtOfDyck {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    (i : Fin (2 * n)) : Bool :=
  decide (p.1.toList[i.1]'(by rw [← p.1.two_mul_semilength_eq_length, p.2]; exact i.isLt) =
    DyckStep.U)

private lemma boolAtOfDyck_injective {n : ℕ} : Function.Injective (boolAtOfDyck (n := n)) := by
  intro p₁ p₂ h
  have hlen₁ : p₁.1.toList.length = 2 * n := by
    rw [← p₁.1.two_mul_semilength_eq_length, p₁.2]
  have hlen₂ : p₂.1.toList.length = 2 * n := by
    rw [← p₂.1.two_mul_semilength_eq_length, p₂.2]
  refine Subtype.ext (DyckWord.ext (List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_))
  have hdec := congrFun h ⟨i, by rw [← hlen₁]; exact hi₁⟩
  simp only [boolAtOfDyck, decide_eq_decide] at hdec
  cases ha : p₁.1.toList[i] <;> cases hb : p₂.1.toList[i]
  · rfl
  · rw [ha, hb] at hdec; simp at hdec
  · rw [ha, hb] at hdec; simp at hdec
  · rfl

private lemma sum_prefix_stepSign_eq (l : List DyckStep) (k : ℕ) :
    (∑ i : Fin l.length,
        if i.1 < k then (if l[i.1] = DyckStep.U then (1 : ℝ) else -1) else 0) =
      ((l.take k).count DyckStep.U : ℝ) - ((l.take k).count DyckStep.D : ℝ) := by
  induction l generalizing k with
  | nil => simp
  | cons s l ih =>
    rw [Fintype.sum_equiv (finCongr List.length_cons)
        (fun i : Fin (s :: l).length ↦
          if i.1 < k then (if (s :: l)[i.1] = DyckStep.U then (1 : ℝ) else -1) else 0)
        (fun i : Fin (l.length + 1) ↦
          if i.1 < k then (if (s :: l)[i.1] = DyckStep.U then (1 : ℝ) else -1) else 0)
        (fun _ ↦ rfl),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    cases k with
    | zero =>
      simp
    | succ k' =>
      have hidx : ∀ i : Fin l.length, (i.1 + 1 < k' + 1) ↔ (i.1 < k') := fun i ↦ by omega
      simp only [Nat.zero_lt_succ, ↓reduceIte, hidx, ih k']
      rw [List.take_succ_cons]
      cases s with
      | U => simp; ring
      | D => simp; ring

private lemma prefixSignedSum_boolAtOfDyck {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    (k : ℕ) :
    prefixSignedSum n k (boolAtOfDyck p) = (dyckPrefixHeight p.1.toList k : ℝ) := by
  have hlen : 2 * n = p.1.toList.length := by
    rw [← p.1.two_mul_semilength_eq_length, p.2]
  have hsum : prefixSignedSum n k (boolAtOfDyck p) =
      ∑ i : Fin p.1.toList.length,
        if i.1 < k then (if p.1.toList[i.1] = DyckStep.U then (1 : ℝ) else -1) else 0 := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
    simp only [boolAtOfDyck, decide_eq_true_eq]
    rfl
  rw [hsum, sum_prefix_stepSign_eq, dyckPrefixHeight_def,
    Nat.cast_sub (p.1.count_D_le_count_U k)]

private lemma four_pow_le_mul_catalan (n : ℕ) :
    4 ^ n ≤ (n + 1) * (2 * n + 1) * catalan n := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  rw [← succ_mul_catalan_eq_centralBinom] at h
  linarith [show (2 * n + 1) * ((n + 1) * catalan n) = (n + 1) * (2 * n + 1) * catalan n by ring]

/-- Finite-sample Chernoff tail bound for the `k`-th prefix height of a uniform Dyck word of
semilength `n ≥ 1`. -/
theorem uniformDyckMeasure_real_dyckPrefixHeight_ge {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {η : ℝ} (hη : 0 ≤ η) (mDyck : MeasurableSpace DyckWord)
    (hmDyck : @MeasurableSingletonClass DyckWord mDyck) :
    (uniformDyckMeasure n mDyck).real
        {p : {p : DyckWord // p.semilength = n} | η ≤ (dyckPrefixHeight p.1.toList k : ℝ)} ≤
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * Real.exp (-η ^ 2 / (4 * (n : ℝ))) := by
  classical
  rw [uniformDyckMeasure_real_setOf n mDyck hmDyck]
  have hcard_le :
      #(Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
          η ≤ (dyckPrefixHeight p.1.toList k : ℝ)) ≤
        #(Finset.univ.filter fun w : Fin (2 * n) → Bool ↦ η ≤ prefixSignedSum n k w) := by
    refine Finset.card_le_card_of_injOn boolAtOfDyck (fun p hp ↦ ?_)
      boolAtOfDyck_injective.injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    rwa [prefixSignedSum_boolAtOfDyck]
  have hnum_le :
      (#(Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
          η ≤ (dyckPrefixHeight p.1.toList k : ℝ)) : ℝ) ≤
        (4 : ℝ) ^ n * Real.exp (-η ^ 2 / (4 * (n : ℝ))) :=
    (Nat.cast_le.mpr hcard_le).trans (card_filter_prefixSignedSum_ge hn k hη)
  have hcat_pos : (0 : ℝ) < (catalan n : ℝ) := Nat.cast_pos.mpr (catalan_pos n)
  have hpow_le : (4 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
    exact_mod_cast four_pow_le_mul_catalan n
  have h4_div : (4 : ℝ) ^ n / (catalan n : ℝ) ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
    rwa [div_le_iff₀ hcat_pos]
  calc (#(Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
          η ≤ (dyckPrefixHeight p.1.toList k : ℝ)) : ℝ) / (catalan n : ℝ)
      ≤ ((4 : ℝ) ^ n * Real.exp (-η ^ 2 / (4 * (n : ℝ)))) / (catalan n : ℝ) :=
        div_le_div_of_nonneg_right hnum_le hcat_pos.le
    _ = ((4 : ℝ) ^ n / (catalan n : ℝ)) * Real.exp (-η ^ 2 / (4 * (n : ℝ))) := by ring
    _ ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * Real.exp (-η ^ 2 / (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right h4_div (Real.exp_pos _).le

/-- Finite-sample Chernoff and union-bound tail estimate for the height `dyckHeight` of a uniform
Dyck word of semilength `n ≥ 1`. -/
theorem uniformDyckMeasure_real_dyckHeight_ge {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (mDyck : MeasurableSpace DyckWord) (hmDyck : @MeasurableSingletonClass DyckWord mDyck) :
    (uniformDyckMeasure n mDyck).real
        {p : {p : DyckWord // p.semilength = n} | η ≤ (dyckHeight p.1 : ℝ)} ≤
      2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
        Real.exp (-η ^ 2 / (4 * (n : ℝ))) := by
  let _ : MeasurableSpace DyckWord := mDyck
  let _ : IsProbabilityMeasure (uniformDyckMeasure n mDyck) :=
    isProbabilityMeasure_uniformDyckMeasure n mDyck hmDyck
  let B (k : ℕ) : Set {p : DyckWord // p.semilength = n} :=
    {p | η ≤ (dyckPrefixHeight p.1.toList k : ℝ)}
  have hsub : {p : {p : DyckWord // p.semilength = n} | η ≤ (dyckHeight p.1 : ℝ)} ⊆
      ⋃ k ∈ Finset.Icc 1 (2 * n), B k := by
    intro p hp
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, B] at hp ⊢
    have hlen : p.1.toList.length = 2 * n := by
      rw [← p.1.two_mul_semilength_eq_length, p.2]
    have hne : (Finset.Icc 1 p.1.toList.length).Nonempty := ⟨1, Finset.mem_Icc.mpr (by omega)⟩
    obtain ⟨k, hk, hksup⟩ := Finset.exists_mem_eq_sup _ hne (dyckPrefixHeight p.1.toList)
    rw [Finset.mem_Icc, hlen] at hk
    refine ⟨k, hk, ?_⟩
    rwa [dyckHeight_def, hksup] at hp
  have hfin : (uniformDyckMeasure n mDyck).real (⋃ k ∈ Finset.Icc 1 (2 * n), B k) ≤
      ∑ k ∈ Finset.Icc 1 (2 * n), (uniformDyckMeasure n mDyck).real (B k) := by
    have hm : ∀ k ∈ Finset.Icc 1 (2 * n), uniformDyckMeasure n mDyck (B k) ≠ ⊤ := fun _ _ ↦
      measure_ne_top _ _
    have hmeas_union := MeasureTheory.measure_biUnion_finset_le (μ := uniformDyckMeasure n mDyck)
      (Finset.Icc 1 (2 * n)) B
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum hm]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hm) hmeas_union
  calc (uniformDyckMeasure n mDyck).real
        {p : {p : DyckWord // p.semilength = n} | η ≤ (dyckHeight p.1 : ℝ)}
      ≤ (uniformDyckMeasure n mDyck).real (⋃ k ∈ Finset.Icc 1 (2 * n), B k) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Icc 1 (2 * n), (uniformDyckMeasure n mDyck).real (B k) := hfin
    _ ≤ ∑ _k ∈ Finset.Icc 1 (2 * n),
          ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * Real.exp (-η ^ 2 / (4 * (n : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦
          uniformDyckMeasure_real_dyckPrefixHeight_ge hn k hη mDyck hmDyck
    _ = 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
          Real.exp (-η ^ 2 / (4 * (n : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

private lemma tendsto_uniformDyckMeasure_one_of_compl_le
    (mDyck : MeasurableSpace DyckWord) (hmDyck : @MeasurableSingletonClass DyckWord mDyck)
    (S : ∀ n, Set {p : DyckWord // p.semilength = n}) (g : ℕ → ℝ)
    (hle : ∀ᶠ n in Filter.atTop, (uniformDyckMeasure n mDyck).real (S n)ᶜ ≤ g n)
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ (uniformDyckMeasure n mDyck).real (S n)) Filter.atTop (nhds 1) := by
  let _ : MeasurableSpace DyckWord := mDyck
  have hcompl_tendsto :
      Filter.Tendsto (fun n ↦ (uniformDyckMeasure n mDyck).real (S n)ᶜ) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle
  have hsub : (fun n ↦ (uniformDyckMeasure n mDyck).real (S n)) =
      fun n ↦ 1 - (uniformDyckMeasure n mDyck).real (S n)ᶜ := by
    funext n
    let _ : IsProbabilityMeasure (uniformDyckMeasure n mDyck) :=
      isProbabilityMeasure_uniformDyckMeasure n mDyck hmDyck
    have hm : MeasurableSet (S n) := (Set.toFinite (S n)).measurableSet
    have hprob := MeasureTheory.measureReal_compl (μ := uniformDyckMeasure n mDyck) hm
    simp_rw [measureReal_def] at hprob ⊢
    rw [measure_univ, ENNReal.toReal_one] at hprob
    linarith
  rw [hsub]
  simpa using tendsto_const_nhds.sub hcompl_tendsto

/-- Asymptotic almost sure height concentration for a uniformly random Dyck word of semilength
`n`: there exists `C > 0` such that `P(h(p) ≤ C * √(n * log n)) → 1` as `n → ∞`. -/
theorem dyckHeight_tendsto_aas (mDyck : MeasurableSpace DyckWord)
    (hmDyck : @MeasurableSingletonClass DyckWord mDyck) :
    ∃ C > 0, Filter.Tendsto (fun n ↦ (uniformDyckMeasure n mDyck).real
        {p : {p : DyckWord // p.semilength = n} |
          (dyckHeight p.1 : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      Filter.atTop (nhds 1) := by
  let _ : MeasurableSpace DyckWord := mDyck
  refine ⟨4, by norm_num, ?_⟩
  let S (n : ℕ) : Set {p : DyckWord // p.semilength = n} :=
    {p | (dyckHeight p.1 : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))}
  let g (n : ℕ) : ℝ :=
    2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / (n : ℝ) ^ 4
  have hle : ∀ᶠ n in Filter.atTop, (uniformDyckMeasure n mDyck).real (S n)ᶜ ≤ g n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    let _ : IsProbabilityMeasure (uniformDyckMeasure n mDyck) :=
      isProbabilityMeasure_uniformDyckMeasure n mDyck hmDyck
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn)
    let η : ℝ := 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
    have hη : 0 ≤ η := by positivity
    have hsub : (S n)ᶜ ⊆ {p : {p : DyckWord // p.semilength = n} | η ≤ (dyckHeight p.1 : ℝ)} :=
      fun p hp ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, S] at hp
        exact hp.le
    have htail := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (uniformDyckMeasure_real_dyckHeight_ge hn hη mDyck hmDyck)
    have hsq : η ^ 2 = 16 * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hsr : (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 = (n : ℝ) * Real.log (n : ℝ) :=
        Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nonneg)
      dsimp [η]
      rw [mul_pow, hsr]
      ring
    have hexp_eq : -η ^ 2 / (4 * (n : ℝ)) = -((4 : ℕ) * Real.log (n : ℝ)) := by
      rw [hsq]
      push_cast
      field_simp [hn_pos.ne']
      ring
    have hexp_val : Real.exp (-η ^ 2 / (4 * (n : ℝ))) = ((n : ℝ) ^ 4)⁻¹ := by
      rw [hexp_eq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
    rw [hexp_val] at htail
    exact htail.trans_eq (by dsimp [g]; ring)
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrew : ∀ᶠ n : ℕ in Filter.atTop,
        g n = 4 * (n : ℝ)⁻¹ + 6 * ((n : ℝ)⁻¹) ^ 2 + 2 * ((n : ℝ)⁻¹) ^ 3 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      dsimp [g]
      field_simp [hn_ne]
      ring
    refine Filter.Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
    simpa using ((tendsto_const_nhds.mul hinv).add
      (tendsto_const_nhds.mul (hinv.pow 2))).add (tendsto_const_nhds.mul (hinv.pow 3))
  exact tendsto_uniformDyckMeasure_one_of_compl_le mDyck hmDyck S g hle hg_tendsto

/-- Non-vacuous instantiation of `dyckHeight_tendsto_aas` on the discrete measurable space `⊤`
over `DyckWord`. -/
theorem dyckHeight_tendsto_aas_discrete :
    ∃ C > 0, Filter.Tendsto (fun n ↦ (uniformDyckMeasure n ⊤).real
        {p : {p : DyckWord // p.semilength = n} |
          (dyckHeight p.1 : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      Filter.atTop (nhds 1) := by
  let _ : MeasurableSpace DyckWord := ⊤
  let _ : MeasurableSingletonClass DyckWord := ⟨fun _ ↦ trivial⟩
  exact dyckHeight_tendsto_aas ⊤ ⟨fun _ ↦ trivial⟩

end DyckHeightConcentration

/-! ### 4. Conditional Sock-Number Concentration (Remark 3.1) -/

section ConditionalSockNumberConcentration

private lemma measureReal_sockNumber_le_eq_uniformDyckMeasure {n : ℕ} (B : ℝ)
    (mDyck : MeasurableSpace DyckWord) (hmDyck : @MeasurableSingletonClass DyckWord mDyck)
    (μ : Measure (OrderedMatching 2 n))
    (hmap : @Measure.map _ _ _ (@Subtype.instMeasurableSpace _ _ mDyck)
      (fun M ↦ (⟨M.dyckTrace, M.semilength_dyckTrace⟩ : {p : DyckWord // p.semilength = n}))
      μ = uniformDyckMeasure n mDyck) :
    μ.real {M : OrderedMatching 2 n | (M.sockNumber : ℝ) ≤ B} =
      (uniformDyckMeasure n mDyck).real {p : {p : DyckWord // p.semilength = n} |
        (dyckHeight p.1 : ℝ) ≤ B} := by
  let _ : MeasurableSpace DyckWord := mDyck
  let _ : MeasurableSingletonClass DyckWord := hmDyck
  let f : OrderedMatching 2 n → {p : DyckWord // p.semilength = n} :=
    fun M ↦ ⟨M.dyckTrace, M.semilength_dyckTrace⟩
  let T : Set {p : DyckWord // p.semilength = n} :=
    {p : {p : DyckWord // p.semilength = n} | (dyckHeight p.1 : ℝ) ≤ B}
  have hmeas : Measurable f := measurable_of_countable f
  have hT_meas : MeasurableSet T := (Set.toFinite T).measurableSet
  have hpre : f ⁻¹' T = {M : OrderedMatching 2 n | (M.sockNumber : ℝ) ≤ B} := by
    ext M
    simp [f, T, M.sockNumber_eq_dyckHeight]
  rw [← hpre, measureReal_def, ← Measure.map_apply hmeas hT_meas, hmap, ← measureReal_def]

/-- Conditional asymptotic almost sure `O(√(n log n))` concentration of `sockNumber` on
crossing-free ordered `2`-matchings. -/
theorem sockNumber_cond_isCrossingFree_tendsto_aas :
    ∃ C > 0, Filter.Tendsto (fun n ↦
        (ProbabilityTheory.cond (uniformMeasure 2 n)
          {M : OrderedMatching 2 n | M.IsCrossingFree}).real
          {M : OrderedMatching 2 n |
            (M.sockNumber : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      Filter.atTop (nhds 1) := by
  let _ : MeasurableSpace DyckWord := ⊤
  let _ : MeasurableSingletonClass DyckWord := ⟨fun _ ↦ trivial⟩
  obtain ⟨C, hC, h⟩ := dyckHeight_tendsto_aas ⊤ ⟨fun _ ↦ trivial⟩
  refine ⟨C, hC, h.congr fun n ↦ ?_⟩
  exact (measureReal_sockNumber_le_eq_uniformDyckMeasure
    (C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ⊤ ⟨fun _ ↦ trivial⟩
    (ProbabilityTheory.cond (uniformMeasure 2 n)
      {M : OrderedMatching 2 n | M.IsCrossingFree})
    (map_dyckTrace_cond_isCrossingFree n ⊤ ⟨fun _ ↦ trivial⟩)).symm

/-- Conditional asymptotic almost sure `O(√(n log n))` concentration of `sockNumber` on
nesting-free ordered `2`-matchings. -/
theorem sockNumber_cond_isNestingFree_tendsto_aas :
    ∃ C > 0, Filter.Tendsto (fun n ↦
        (ProbabilityTheory.cond (uniformMeasure 2 n)
          {M : OrderedMatching 2 n | M.IsNestingFree}).real
          {M : OrderedMatching 2 n |
            (M.sockNumber : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      Filter.atTop (nhds 1) := by
  let _ : MeasurableSpace DyckWord := ⊤
  let _ : MeasurableSingletonClass DyckWord := ⟨fun _ ↦ trivial⟩
  obtain ⟨C, hC, h⟩ := dyckHeight_tendsto_aas ⊤ ⟨fun _ ↦ trivial⟩
  refine ⟨C, hC, h.congr fun n ↦ ?_⟩
  exact (measureReal_sockNumber_le_eq_uniformDyckMeasure
    (C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ⊤ ⟨fun _ ↦ trivial⟩
    (ProbabilityTheory.cond (uniformMeasure 2 n)
      {M : OrderedMatching 2 n | M.IsNestingFree})
    (map_dyckTrace_cond_isNestingFree n ⊤ ⟨fun _ ↦ trivial⟩)).symm

end ConditionalSockNumberConcentration

end OrderedMatching

end Papers.arxiv_2402_02223
