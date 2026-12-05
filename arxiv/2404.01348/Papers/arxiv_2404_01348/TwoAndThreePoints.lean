module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David J. Aldous and Shi Feng,
"Markov chains and mappings of distributions on compact spaces", arXiv:2404.01348 (v1),
https://arxiv.org/abs/2404.01348v1. Original paper copyright (c) 2024 David J. Aldous and Shi Feng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2404_01348.Stationarity

/-!
# Two-Point Binomial Formula and Three-Point Spaces

This module formalizes Section 3 of David J. Aldous and Shi Feng, *Markov
chains and mappings of distributions on compact spaces* (`arXiv:2404.01348v1`):

1. **Section 3.1**: on any two-point subset $\{a, b\} \subseteq S$ with
   $a \ne b$ and $\theta = p \delta_a + (1 - p) \delta_b$, the transition probabilities of
   $K^{\theta, j, k}$ between $a$ and $b$ are binomial tail probabilities, yielding the explicit
   stationary distribution mass $\pi_{j,k}(p) = \Pr(\mathrm{Bin}(k, p) > k - j) /
   (\Pr(\mathrm{Bin}(k, p) > k - j) + \Pr(\mathrm{Bin}(k, p) < j))$, together with the
   omnipresent fixed points $p \in \{0, 1/2, 1\}$.
2. **Section 3.2 (, Theorem `\ref{T:3}`)**: on a three-point metric space
   $S = \{a, b, c\}$ with $d(a, b) < d(a, c) < d(b, c)$, there are no $\pi_{1,2}$-invariant
   distributions other than the omnipresent ones ($\delta_s$ and
   $\frac{1}{2}(\delta_{s_1} + \delta_{s_2})$).

## Main declarations

- `Papers.arxiv_2404_01348.bernoulliTwoPoint`,
  `Papers.arxiv_2404_01348.isProbabilityMeasure_bernoulliTwoPoint`: two-point Bernoulli
  distribution $p \delta_a + (1 - p) \delta_b$ on $S$.
- `Papers.arxiv_2404_01348.nearestOrderKernel_twoPoint_apply_singleton_b`,
  `Papers.arxiv_2404_01348.nearestOrderKernel_twoPoint_apply_singleton_a`: binomial tail formulas
  for transition probabilities on a two-point space, together with their identification with
  `ProbabilityTheory.binomial`.
- `Papers.arxiv_2404_01348.nearestOrderStatDist_twoPoint_apply_singleton_a`: the Section 3.1
  rational binomial formula for $\pi_{j,k}(\theta)\{a\}$ for $0 < p < 1$, and its evaluation at
  the omnipresent fixed points $p \in \{0, 1/2, 1\}$.
- `Papers.arxiv_2404_01348.no_fullSupport_finTwo_zero_invariant_of_three`: full-support
  impossibility for $d(a, b) < d(a, c) < d(b, c)$.
- `Papers.arxiv_2404_01348.eq_dirac_or_twoPointMeasure_of_invariant_three`: Theorem `\ref{T:3}` —
  every $\pi_{1,2}$-invariant distribution on a three-point space $\{a, b, c\}$ with
  $d(a, b) < d(a, c) < d(b, c)$ is either `Measure.dirac s` or `twoPointMeasure s₁ s₂`.

## Source correspondence

`main.tex` (Section 3):
- Lines 325–342 (, Eq. `\eqref{Bin:FP}`).
- Lines 371–417 (, Eq. `\eqref{abc}`, Theorem `\ref{T:3}`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Function

namespace Papers.arxiv_2404_01348

section TwoPoints

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Two-point Bernoulli distribution `p • δ_a + (1 - p) • δ_b` on `S`. -/
noncomputable def bernoulliTwoPoint (a b : S) (p : ℝ) : Measure S :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- Definitional unfolding of `bernoulliTwoPoint`. -/
theorem bernoulliTwoPoint_def (a b : S) (p : ℝ) :
    bernoulliTwoPoint a b p =
      ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b := by
  unfold bernoulliTwoPoint
  rfl

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- `bernoulliTwoPoint a b p` is a probability measure whenever `0 ≤ p` and `p ≤ 1`. -/
theorem isProbabilityMeasure_bernoulliTwoPoint (a b : S) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : IsProbabilityMeasure (bernoulliTwoPoint a b p) := by
  refine ⟨?_⟩
  simp only [bernoulliTwoPoint_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- At `p = 0`, `bernoulliTwoPoint a b 0` reduces to `Measure.dirac b`. -/
@[simp]
theorem bernoulliTwoPoint_zero (a b : S) :
    bernoulliTwoPoint a b 0 = Measure.dirac b := by
  simp [bernoulliTwoPoint_def]

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- At `p = 1`, `bernoulliTwoPoint a b 1` reduces to `Measure.dirac a`. -/
@[simp]
theorem bernoulliTwoPoint_one (a b : S) :
    bernoulliTwoPoint a b 1 = Measure.dirac a := by
  simp [bernoulliTwoPoint_def]

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- At `p = 1 / 2`, `bernoulliTwoPoint a b (1 / 2)` reduces to `twoPointMeasure a b`. -/
theorem bernoulliTwoPoint_half (a b : S) :
    bernoulliTwoPoint a b (1 / 2) = twoPointMeasure a b := by
  rw [bernoulliTwoPoint_def, twoPointMeasure_def]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  rw [h1, h2]

/-- Mass of `{a}` under `bernoulliTwoPoint a b p` when `a ≠ b` and `0 ≤ p`. -/
theorem bernoulliTwoPoint_apply_singleton_a {a b : S} (hab : a ≠ b) {p : ℝ} (_hp0 : 0 ≤ p) :
    bernoulliTwoPoint a b p {a} = ENNReal.ofReal p := by
  rw [bernoulliTwoPoint_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton a), hab.symm]

/-- Mass of `{b}` under `bernoulliTwoPoint a b p` when `a ≠ b` and `p ≤ 1`. -/
theorem bernoulliTwoPoint_apply_singleton_b {a b : S} (hab : a ≠ b) {p : ℝ} (_hp1 : p ≤ 1) :
    bernoulliTwoPoint a b p {b} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliTwoPoint_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton b), hab]

private lemma bernoulliTwoPoint_compl_pair (a b : S) (p : ℝ) :
    bernoulliTwoPoint a b p ({a, b} : Set S)ᶜ = 0 := by
  have hm : MeasurableSet ({a, b} : Set S) :=
    (measurableSet_singleton a).union (measurableSet_singleton b)
  rw [bernoulliTwoPoint_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hm.compl]
  have h1 : ({a, b}ᶜ : Set S).indicator (1 : S → ℝ≥0∞) a = 0 :=
    Set.indicator_of_notMem (by simp) _
  have h2 : ({a, b}ᶜ : Set S).indicator (1 : S → ℝ≥0∞) b = 0 :=
    Set.indicator_of_notMem (by simp) _
  rw [h1, h2]
  simp

private lemma ae_pi_mem_bernoulliTwoPoint (a b : S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k : ℕ) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0 hp1
    ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ bernoulliTwoPoint a b p),
      ∀ i : Fin k, y i = a ∨ y i = b := by
  intro _
  have hm : MeasurableSet ({a, b} : Set S) :=
    (measurableSet_singleton a).union (measurableSet_singleton b)
  rw [ae_iff]
  have hsub : {y : Fin k → S | ¬ ∀ i : Fin k, y i = a ∨ y i = b} ⊆
      ⋃ i : Fin k, (fun y : Fin k → S ↦ y i) ⁻¹' ({a, b}ᶜ) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    exact hy
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hmp : MeasurePreserving (fun y : Fin k → S ↦ y i)
      (Measure.pi fun _ : Fin k ↦ bernoulliTwoPoint a b p) (bernoulliTwoPoint a b p) :=
    measurePreserving_eval (fun _ : Fin k ↦ bernoulliTwoPoint a b p) i
  rw [hmp.measure_preimage hm.compl.nullMeasurableSet]
  exact bernoulliTwoPoint_compl_pair a b p

private noncomputable def countA {k : ℕ} (a : S) (y : Fin k → S) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin k ↦ y i = a).card

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma nthNearest_eq_snd_iff_countA_le {a b : S} (hab : a ≠ b) {k : ℕ} (j : Fin k)
    {y : Fin k → S} (hy : ∀ i : Fin k, y i = a ∨ y i = b) :
    nthNearest j a y = b ↔ countA a y ≤ j.1 := by
  classical
  let idxSet : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ y i = a)
  have hcardA : countA a y = idxSet.card := by
    simp [countA, idxSet]
  rw [hcardA]
  constructor
  · intro hjb
    by_contra hlt
    push Not at hlt
    let e : Fin k ≃ Fin k :=
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injective_nthNearestIdx a y))
    have he_apply : ∀ u : Fin k, e u = nthNearestIdx u a y := fun _ ↦ rfl
    let preA : Finset (Fin k) := idxSet.map e.symm.toEmbedding
    have hpre_card : preA.card = idxSet.card := Finset.card_map _
    have hlt_card : (Finset.univ.filter (fun u : Fin k ↦ u < j)).card = j.1 := by
      rw [← Fin.card_Iio]
      congr 1
      ext u
      simp
    have hex : ∃ u ∈ preA, ¬ u < j := by
      by_contra hall
      push Not at hall
      have hsub : preA ⊆ Finset.univ.filter (fun u : Fin k ↦ u < j) := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hall u hu⟩
      have hle := Finset.card_le_card hsub
      rw [hpre_card, hlt_card] at hle
      omega
    obtain ⟨u, hu_mem, hu_nlt⟩ := hex
    have hju : j ≤ u := not_lt.mp hu_nlt
    rw [Finset.mem_map] at hu_mem
    obtain ⟨i, hi_mem, hiu⟩ := hu_mem
    have hiu' : e.symm i = u := hiu
    have hyi : y i = a := (Finset.mem_filter.mp hi_mem).2
    have hnth_u : nthNearest u a y = a := by
      rw [nthNearest_def, ← he_apply, ← hiu', Equiv.apply_symm_apply]
      exact hyi
    have hmono := dist_nthNearest_mono a y hju
    rw [hjb, hnth_u, dist_self] at hmono
    exact not_lt_of_ge hmono (dist_pos.mpr hab)
  · intro hcnt
    by_contra hnb
    have hja : nthNearest j a y = a := (hy (nthNearestIdx j a y)).resolve_right hnb
    have hsub : (Finset.univ.filter (fun u : Fin k ↦ u ≤ j)).image
        (fun u : Fin k ↦ nthNearestIdx u a y) ⊆ idxSet := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨u, hu, rfl⟩ := hi
      have huj : u ≤ j := (Finset.mem_filter.mp hu).2
      have hmono := dist_nthNearest_mono a y huj
      rw [hja, dist_self] at hmono
      have hdist0 : dist a (nthNearest u a y) = 0 := le_antisymm hmono dist_nonneg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change nthNearest u a y = a
      exact (dist_eq_zero.mp hdist0).symm
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (injective_nthNearestIdx a y)] at hcard_le
    have hle_card : (Finset.univ.filter (fun u : Fin k ↦ u ≤ j)).card = j.1 + 1 := by
      rw [← Fin.card_Iic]
      congr 1
      ext u
      simp
    rw [hle_card] at hcard_le
    omega

omit [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma countA_add_countB {a b : S} (hab : a ≠ b) {k : ℕ} {y : Fin k → S}
    (hy : ∀ i : Fin k, y i = a ∨ y i = b) :
    countA a y + countA b y = k := by
  classical
  have h1 : countA a y = (Finset.univ.filter fun i : Fin k ↦ y i = a).card := by simp [countA]
  have h2 : countA b y = (Finset.univ.filter fun i : Fin k ↦ y i = b).card := by simp [countA]
  rw [h1, h2, ← Finset.card_union_of_disjoint]
  · have hunion : (Finset.univ.filter fun i : Fin k ↦ y i = a) ∪
        (Finset.univ.filter fun i : Fin k ↦ y i = b) = Finset.univ := by
      ext i
      simp [hy i]
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · refine Finset.disjoint_filter.mpr fun i _ hia hib ↦ hab (hia.symm.trans hib)

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma nthNearest_eq_fst_iff_countA_ge {a b : S} (hab : a ≠ b) {k : ℕ} (j : Fin k)
    {y : Fin k → S} (hy : ∀ i : Fin k, y i = a ∨ y i = b) :
    nthNearest j b y = a ↔ k - j.1 ≤ countA a y := by
  rw [nthNearest_eq_snd_iff_countA_le hab.symm j (fun i ↦ (hy i).symm)]
  have hsum := countA_add_countB hab hy
  omega

private lemma measurableSet_countA_eq (a : S) (k m : ℕ) :
    MeasurableSet {y : Fin k → S | countA a y = m} := by
  classical
  have hf : Measurable (fun y : Fin k → S ↦ countA a y) := by
    refine measurable_to_countable' fun n ↦ ?_
    have hset : (fun y : Fin k → S ↦ countA a y) ⁻¹' {n} =
        ⋃ s ∈ Finset.powersetCard n (Finset.univ : Finset (Fin k)),
          ((⋂ i ∈ s, (fun y : Fin k → S ↦ y i) ⁻¹' {a}) ∩
            (⋂ i ∈ (Finset.univ \ s), (fun y : Fin k → S ↦ y i) ⁻¹' {a}ᶜ)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, countA, Set.mem_iUnion,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_sdiff, Set.mem_compl_iff]
      constructor
      · intro hcard
        refine ⟨Finset.univ.filter (fun i : Fin k ↦ y i = a), hcard, ?_, ?_⟩
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
        · intro i hi hya
          exact hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hya⟩)
      · rintro ⟨s, hscard, hin, hout⟩
        have hfilt : (Finset.univ.filter fun i : Fin k ↦ y i = a) = s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hya ↦ ?_, fun his ↦ hin i his⟩
          by_contra hnot
          exact hout i ⟨Finset.mem_univ i, hnot⟩ hya
        rw [hfilt, hscard]
    rw [hset]
    refine MeasurableSet.biUnion
      (Finset.powersetCard n (Finset.univ : Finset (Fin k))).countable_toSet fun s _ ↦
      MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.biInter s.countable_toSet fun i _ ↦
        (measurable_pi_apply i) (measurableSet_singleton a)
    · exact MeasurableSet.biInter (Finset.univ \ s).countable_toSet fun i _ ↦
        (measurable_pi_apply i) (measurableSet_singleton a).compl
  exact hf (measurableSet_singleton m)

private lemma pi_bernoulliTwoPoint_countA_eq {a b : S} (hab : a ≠ b)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k m : ℕ) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0 hp1
    (Measure.pi fun _ : Fin k ↦ bernoulliTwoPoint a b p) {y : Fin k → S | countA a y = m} =
      ENNReal.ofReal ((Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) := by
  classical
  intro this
  let μπ := Measure.pi fun _ : Fin k ↦ bernoulliTwoPoint a b p
  let E_all : Set (Fin k → S) := {y : Fin k → S | ∀ i : Fin k, y i = a ∨ y i = b}
  have hE_all_ae : E_all ∈ ae μπ := ae_pi_mem_bernoulliTwoPoint a b hp0 hp1 k
  have hae_eq : ({y : Fin k → S | countA a y = m} : Set (Fin k → S)) =ᵐ[μπ]
      (E_all ∩ {y : Fin k → S | countA a y = m}) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y ⟨hm, hnot⟩ ↦ fun hall ↦ hnot ⟨hall, hm⟩) hE_all_ae,
      by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_right]⟩
  rw [measure_congr hae_eq]
  let rect : Finset (Fin k) → Set (Fin k → S) := fun s ↦
    Set.univ.pi (fun i : Fin k ↦ if i ∈ s then {a} else {b})
  have hrect_meas : ∀ s : Finset (Fin k), MeasurableSet (rect s) := fun s ↦
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_singleton _
  have hdecomp : E_all ∩ {y : Fin k → S | countA a y = m} =
      ⋃ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)), rect s := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_all, Set.mem_iUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, rect, Set.mem_univ_pi]
    constructor
    · rintro ⟨hy, hcnt⟩
      refine ⟨Finset.univ.filter (fun i : Fin k ↦ y i = a), ?_, fun i ↦ ?_⟩
      · simpa [countA] using hcnt
      · by_cases hi : y i = a
        · simp [hi]
        · have hb := (hy i).resolve_left hi
          simp [hb, hab.symm]
    · rintro ⟨s, hscard, hrect⟩
      have hfilt : (Finset.univ.filter fun i : Fin k ↦ y i = a) = s := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hrect i
        by_cases his : i ∈ s
        · simp only [his, ↓reduceIte, Set.mem_singleton_iff] at hi
          exact ⟨fun _ ↦ his, fun _ ↦ hi⟩
        · simp only [his, ↓reduceIte, Set.mem_singleton_iff] at hi
          exact ⟨fun hya ↦ absurd (hya.symm.trans hi) hab, fun h ↦ absurd h his⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hrect i
        by_cases his : i ∈ s
        · simp only [his, ↓reduceIte, Set.mem_singleton_iff] at hi
          exact Or.inl hi
        · simp only [his, ↓reduceIte, Set.mem_singleton_iff] at hi
          exact Or.inr hi
      · simp [countA, hfilt, hscard]
  have hdisj : ((Finset.powersetCard m (Finset.univ : Finset (Fin k))) :
      Set (Finset (Fin k))).Pairwise (Disjoint on rect) := by
    intro s₁ hs₁ s₂ hs₂ hne
    refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ hne ?_
    simp only [rect, Set.mem_univ_pi] at hy1 hy2
    ext i
    have h1 := hy1 i
    have h2 := hy2 i
    by_cases his1 : i ∈ s₁ <;> by_cases his2 : i ∈ s₂
    · exact ⟨fun _ ↦ his2, fun _ ↦ his1⟩
    · simp only [his1, ↓reduceIte, Set.mem_singleton_iff] at h1
      simp only [his2, ↓reduceIte, Set.mem_singleton_iff] at h2
      exact absurd (h1.symm.trans h2) hab
    · simp only [his1, ↓reduceIte, Set.mem_singleton_iff] at h1
      simp only [his2, ↓reduceIte, Set.mem_singleton_iff] at h2
      exact absurd (h2.symm.trans h1) hab
    · exact ⟨fun h ↦ absurd h his1, fun h ↦ absurd h his2⟩
  rw [hdecomp, measure_biUnion_finset hdisj fun s _ ↦ hrect_meas s]
  have hterm : ∀ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)),
      μπ (rect s) = ENNReal.ofReal (p ^ m * (1 - p) ^ (k - m)) := by
    intro s hs
    have hscard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    rw [Measure.pi_pi]
    have hprod : (∏ i : Fin k, bernoulliTwoPoint a b p (if i ∈ s then {a} else {b})) =
        (∏ i ∈ s, ENNReal.ofReal p) * (∏ i ∈ Finset.univ \ s, ENNReal.ofReal (1 - p)) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ s), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [hi, bernoulliTwoPoint_apply_singleton_a hab hp0]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hnot : i ∉ s := (Finset.mem_sdiff.mp hi).2
        simp [hnot, bernoulliTwoPoint_apply_singleton_b hab hp1]
    rw [hprod, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
      hscard, ← ENNReal.ofReal_pow hp0 m,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1) (k - m),
      ← ENNReal.ofReal_mul (pow_nonneg hp0 m)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast (Nat.choose k m),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]

/-- **Two-point transition probability `K^{θ, j, k}(a, {b})` (Section 3.1)**: when
`θ = bernoulliTwoPoint a b p` (`a ≠ b`, `0 ≤ p ≤ 1`) and `j : Fin k`, the probability of jumping
from `a` to `b` equals the lower binomial tail `∑_{m=0}^{j} C(k, m) p^m (1 - p)^{k - m}`. -/
theorem nearestOrderKernel_twoPoint_apply_singleton_b {a b : S} (hab : a ≠ b)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0 hp1
    nearestOrderKernel (bernoulliTwoPoint a b p) j a {b} =
      ENNReal.ofReal (∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) := by
  intro this
  let μπ := Measure.pi fun _ : Fin k ↦ bernoulliTwoPoint a b p
  rw [nearestOrderKernel_apply_measurable _ j a (measurableSet_singleton b)]
  let E_all : Set (Fin k → S) := {y : Fin k → S | ∀ i : Fin k, y i = a ∨ y i = b}
  have hE_all_ae : E_all ∈ ae μπ := ae_pi_mem_bernoulliTwoPoint a b hp0 hp1 k
  have hae_eq : (nthNearest j a ⁻¹' {b}) =ᵐ[μπ]
      (E_all ∩ {y : Fin k → S | countA a y ≤ j.1}) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun y ⟨hyb, hnot⟩ ↦ fun hall ↦ hnot ⟨hall, ?_⟩) hE_all_ae
      exact (nthNearest_eq_snd_iff_countA_le hab j hall).mp hyb
    · refine measure_mono_null (fun y ⟨⟨hall, hcnt⟩, hnot⟩ ↦ ?_) measure_empty
      exact absurd ((nthNearest_eq_snd_iff_countA_le hab j hall).mpr hcnt) hnot
  have hae_eq2 : (E_all ∩ {y : Fin k → S | countA a y ≤ j.1}) =ᵐ[μπ]
      {y : Fin k → S | countA a y ≤ j.1} := by
    rw [ae_eq_set]
    refine ⟨by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_right],
      measure_mono_null (fun y ⟨hcnt, hnot⟩ ↦ fun hall ↦ hnot ⟨hall, hcnt⟩) hE_all_ae⟩
  rw [measure_congr (hae_eq.trans hae_eq2)]
  have hunion : {y : Fin k → S | countA a y ≤ j.1} =
      ⋃ m ∈ Finset.Iic j.1, {y : Fin k → S | countA a y = m} := by
    ext y
    simp
  have hdisj : ((Finset.Iic j.1 : Finset ℕ) : Set ℕ).Pairwise
      (Disjoint on fun m : ℕ ↦ {y : Fin k → S | countA a y = m}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hunion, measure_biUnion_finset hdisj fun m _ ↦ measurableSet_countA_eq a k m]
  have hcount : ∀ m : ℕ,
      μπ {y : Fin k → S | countA a y = m} =
        ENNReal.ofReal ((Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) := fun m ↦
    pi_bernoulliTwoPoint_countA_eq hab hp0 hp1 k m
  simp_rw [hcount]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro m _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 m))
    (pow_nonneg (sub_nonneg.mpr hp1) (k - m))

/-- **Two-point transition probability `K^{θ, j, k}(b, {a})` (Section 3.1)**: when
`θ = bernoulliTwoPoint a b p` (`a ≠ b`, `0 ≤ p ≤ 1`) and `j : Fin k`, the probability of jumping
from `b` to `a` equals the upper binomial tail `∑_{m = k - j}^{k} C(k, m) p^m (1 - p)^{k - m}`. -/
theorem nearestOrderKernel_twoPoint_apply_singleton_a {a b : S} (hab : a ≠ b)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0 hp1
    nearestOrderKernel (bernoulliTwoPoint a b p) j b {a} =
      ENNReal.ofReal
        (∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) := by
  intro this
  let μπ := Measure.pi fun _ : Fin k ↦ bernoulliTwoPoint a b p
  rw [nearestOrderKernel_apply_measurable _ j b (measurableSet_singleton a)]
  let E_all : Set (Fin k → S) := {y : Fin k → S | ∀ i : Fin k, y i = a ∨ y i = b}
  have hE_all_ae : E_all ∈ ae μπ := ae_pi_mem_bernoulliTwoPoint a b hp0 hp1 k
  have hcnt_le : ∀ y : Fin k → S, countA a y ≤ k := by
    intro y
    classical
    calc
      countA a y = (Finset.univ.filter fun i : Fin k ↦ y i = a).card := by simp [countA]
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k
  have hae_eq : (nthNearest j b ⁻¹' {a}) =ᵐ[μπ]
      (E_all ∩ {y : Fin k → S | k - j.1 ≤ countA a y}) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun y ⟨hya, hnot⟩ ↦ fun hall ↦ hnot ⟨hall, ?_⟩) hE_all_ae
      exact (nthNearest_eq_fst_iff_countA_ge hab j hall).mp hya
    · refine measure_mono_null (fun y ⟨⟨hall, hcnt⟩, hnot⟩ ↦ ?_) measure_empty
      exact absurd ((nthNearest_eq_fst_iff_countA_ge hab j hall).mpr hcnt) hnot
  have hae_eq2 : (E_all ∩ {y : Fin k → S | k - j.1 ≤ countA a y}) =ᵐ[μπ]
      {y : Fin k → S | k - j.1 ≤ countA a y} := by
    rw [ae_eq_set]
    refine ⟨by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_right],
      measure_mono_null (fun y ⟨hcnt, hnot⟩ ↦ fun hall ↦ hnot ⟨hall, hcnt⟩) hE_all_ae⟩
  rw [measure_congr (hae_eq.trans hae_eq2)]
  have hunion : {y : Fin k → S | k - j.1 ≤ countA a y} =
      ⋃ m ∈ Finset.Ico (k - j.1) (k + 1), {y : Fin k → S | countA a y = m} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico]
    exact ⟨fun h ↦ ⟨countA a y, ⟨h, Nat.lt_succ_of_le (hcnt_le y)⟩, rfl⟩,
      fun ⟨m, ⟨hm, _⟩, heq⟩ ↦ heq ▸ hm⟩
  have hdisj : ((Finset.Ico (k - j.1) (k + 1) : Finset ℕ) : Set ℕ).Pairwise
      (Disjoint on fun m : ℕ ↦ {y : Fin k → S | countA a y = m}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hunion, measure_biUnion_finset hdisj fun m _ ↦ measurableSet_countA_eq a k m]
  have hcount : ∀ m : ℕ,
      μπ {y : Fin k → S | countA a y = m} =
        ENNReal.ofReal ((Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) := fun m ↦
    pi_bernoulliTwoPoint_countA_eq hab hp0 hp1 k m
  simp_rw [hcount]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro m _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 m))
    (pow_nonneg (sub_nonneg.mpr hp1) (k - m))

/-- Identification of `nearestOrderKernel (bernoulliTwoPoint a b p) j a {b}` with
`ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩ (Set.Iio (j.1 + 1))`. -/
theorem nearestOrderKernel_twoPoint_apply_singleton_b_eq_binomial {a b : S} (hab : a ≠ b)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0 hp1
    nearestOrderKernel (bernoulliTwoPoint a b p) j a {b} =
      ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩ (Set.Iio (j.1 + 1)) := by
  intro this
  rw [(nearestOrderKernel_twoPoint_apply_singleton_b hab hp0 hp1 j : _ = _)]
  have hunion : (Set.Iio (j.1 + 1) : Set ℕ) = ⋃ m ∈ Finset.Iic j.1, ({m} : Set ℕ) := by
    ext m
    simp only [Set.mem_Iio, Set.mem_iUnion, Finset.mem_Iic, Set.mem_singleton_iff, exists_prop,
      Nat.lt_succ_iff]
    exact ⟨fun hm ↦ ⟨m, hm, rfl⟩, fun ⟨i, hi, hmi⟩ ↦ hmi ▸ hi⟩
  have hdisj : ((Finset.Iic j.1 : Finset ℕ) : Set ℕ).Pairwise
      (Disjoint on fun m : ℕ ↦ ({m} : Set ℕ)) := fun _ _ _ _ hne ↦
    Set.disjoint_singleton.mpr hne
  rw [hunion, measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
  simp_rw [binomial_singleton]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro m _
  exact binomial_nonneg (p := ⟨p, hp0, hp1⟩)

/-- Identification of `nearestOrderKernel (bernoulliTwoPoint a b p) j b {a}` with
`ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩ (Set.Ioi (k - (j.1 + 1)))`. -/
theorem nearestOrderKernel_twoPoint_apply_singleton_a_eq_binomial {a b : S} (hab : a ≠ b)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0 hp1
    nearestOrderKernel (bernoulliTwoPoint a b p) j b {a} =
      ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩ (Set.Ioi (k - (j.1 + 1))) := by
  intro this
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Measure ℕ) (A : Set ℕ),
      (∑ m ∈ s, f m) A = ∑ m ∈ s, f m A := by
    intro s f A
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih]
  rw [(nearestOrderKernel_twoPoint_apply_singleton_a hab hp0 hp1 j : _ = _)]
  rw [binomial_eq_sum_dirac, hsum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi]
  have hsum_eq :
      (∑ m ∈ Finset.Iic k,
        ENNReal.ofReal ((k.choose m : ℝ) * p ^ m * (1 - p) ^ (k - m)) *
          (Set.Ioi (k - (j.1 + 1))).indicator 1 m) =
      ∑ m ∈ Finset.Ico (k - j.1) (k + 1),
        ENNReal.ofReal ((k.choose m : ℝ) * p ^ m * (1 - p) ^ (k - m)) := by
    rw [← Finset.sum_subset (s₁ := Finset.Ico (k - j.1) (k + 1)) (s₂ := Finset.Iic k)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmem : m ∈ Set.Ioi (k - (j.1 + 1)) := by
        simp only [Finset.mem_Ico] at hm
        simp only [Set.mem_Ioi]
        have hjlt : j.1 < k := j.isLt
        omega
      simp [Set.indicator_of_mem hmem]
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      simp only [Finset.mem_Iic]
      omega
    · intro m hm hnot
      have hnmem : m ∉ Set.Ioi (k - (j.1 + 1)) := by
        simp only [Finset.mem_Iic] at hm
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        simp only [Set.mem_Ioi, not_lt]
        have hjlt : j.1 < k := j.isLt
        omega
      simp [Set.indicator_of_notMem hnmem]
  rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg]
  intro m _
  exact binomial_nonneg (p := ⟨p, hp0, hp1⟩)

private lemma binomial_lower_tail_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) (j : Fin k) :
    0 < ∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m) := by
  refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _), ?_⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 m))
      (pow_nonneg (sub_nonneg.mpr hp1.le) (k - m))
  · simp [pow_pos (sub_pos.mpr hp1) k]

private lemma binomial_upper_tail_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) (j : Fin k) :
    0 < ∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m) := by
  refine Finset.sum_pos' (fun m _ ↦ ?_)
    ⟨k, Finset.mem_Ico.mpr ⟨Nat.sub_le k j.1, Nat.lt_succ_self k⟩, ?_⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le m))
      (pow_nonneg (sub_nonneg.mpr hp1) (k - m))
  · simp [pow_pos hp0 k]

private lemma nearestOrderKernel_twoPoint_compl_pair (a b : S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (j : Fin k) (s : S) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0 hp1
    nearestOrderKernel (bernoulliTwoPoint a b p) j s ({a, b} : Set S)ᶜ = 0 := by
  intro this
  have hm : MeasurableSet ({a, b} : Set S) :=
    (measurableSet_singleton a).union (measurableSet_singleton b)
  rw [nearestOrderKernel_apply_measurable _ j s hm.compl]
  refine measure_mono_null (fun y hy ↦ ?_)
    (ae_iff.mp (ae_pi_mem_bernoulliTwoPoint a b hp0 hp1 k))
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    nthNearest_def] at hy ⊢
  intro hall
  exact hy (hall _)

private lemma split_pair_measure {a b : S} (hab : a ≠ b) (ν : Measure S)
    (hcompl : ν ({a, b} : Set S)ᶜ = 0) {A : Set S} [Decidable (a ∈ A)] [Decidable (b ∈ A)]
    (_hA : MeasurableSet A) :
    ν A = (if a ∈ A then ν {a} else 0) + (if b ∈ A then ν {b} else 0) := by
  have hm : MeasurableSet ({a, b} : Set S) :=
    (measurableSet_singleton a).union (measurableSet_singleton b)
  have hA_ae : A =ᵐ[ν] (A ∩ {a, b}) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x ⟨hxA, hx⟩ ↦ fun hp ↦ hx ⟨hxA, hp⟩) hcompl,
      by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]⟩
  rw [measure_congr hA_ae]
  have hdecomp : A ∩ {a, b} =
      (if a ∈ A then {a} else ∅) ∪ (if b ∈ A then {b} else ∅) := by
    ext x
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
    · simp only [haA, hbA, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_union]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    · simp only [haA, hbA, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_union, Set.mem_empty_iff_false, or_false]
      exact ⟨fun ⟨hxA, h⟩ ↦ by rcases h with rfl | rfl; exacts [rfl, absurd hxA hbA],
        fun h ↦ ⟨h ▸ haA, Or.inl h⟩⟩
    · simp only [haA, hbA, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_union, Set.mem_empty_iff_false, false_or]
      exact ⟨fun ⟨hxA, h⟩ ↦ by rcases h with rfl | rfl; exacts [absurd hxA haA, rfl],
        fun h ↦ ⟨h ▸ hbA, Or.inr h⟩⟩
    · simp only [haA, hbA, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_union, Set.mem_empty_iff_false, or_self]
      exact ⟨fun ⟨hxA, h⟩ ↦ by rcases h with rfl | rfl <;> contradiction, False.elim⟩
  have hdisj :
      Disjoint (if a ∈ A then ({a} : Set S) else ∅) (if b ∈ A then ({b} : Set S) else ∅) := by
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> simp [haA, hbA, hab]
  have hm_b : MeasurableSet (if b ∈ A then {b} else ∅) := by
    by_cases hbA : b ∈ A <;> simp [hbA]
  rw [hdecomp, measure_union hdisj hm_b]
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> simp [haA, hbA]

private lemma pair_singleton_sum_eq_one {a b : S} (hab : a ≠ b) (ν : Measure S)
    [IsProbabilityMeasure ν] (hcompl : ν ({a, b} : Set S)ᶜ = 0) :
    ν {a} + ν {b} = 1 := by
  classical
  have h := split_pair_measure hab ν hcompl MeasurableSet.univ
  simp only [measure_univ] at h
  exact h.symm

/-- **Stationary distribution on a two-point space (Section 3.1)**: for `a ≠ b`, `0 < p < 1`,
`k ≥ 2`, and `j : Fin k`, `nearestOrderStatDist (bernoulliTwoPoint a b p) hk j` equals
`bernoulliTwoPoint a b (q_ba / (q_ba + q_ab))`, where `q_ba` and `q_ab` are the upper and lower
binomial tail probabilities. -/
theorem nearestOrderStatDist_twoPoint_eq_bernoulliTwoPoint {a b : S} (hab : a ≠ b)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0.le hp1.le
    nearestOrderStatDist (bernoulliTwoPoint a b p) hk j =
      bernoulliTwoPoint a b
        ((∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) /
          ((∑ m ∈ Finset.Ico (k - j.1) (k + 1),
              (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) +
            (∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)))) := by
  classical
  intro this
  let q_ab : ℝ := ∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)
  let q_ba : ℝ :=
    ∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)
  have hq_ab_pos : 0 < q_ab := binomial_lower_tail_pos hp0.le hp1 k j
  have hq_ba_pos : 0 < q_ba := binomial_upper_tail_pos hp0 hp1.le k j
  have hden_pos : 0 < q_ba + q_ab := add_pos hq_ba_pos hq_ab_pos
  let r : ℝ := q_ba / (q_ba + q_ab)
  have hr0 : 0 ≤ r := div_nonneg hq_ba_pos.le hden_pos.le
  have hr1 : r ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  let π : Measure S := bernoulliTwoPoint a b r
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_bernoulliTwoPoint a b hr0 hr1
  let K : Kernel S S := nearestOrderKernel (bernoulliTwoPoint a b p) j
  have hKa_b : K a {b} = ENNReal.ofReal q_ab :=
    nearestOrderKernel_twoPoint_apply_singleton_b hab hp0.le hp1.le j
  have hKb_a : K b {a} = ENNReal.ofReal q_ba :=
    nearestOrderKernel_twoPoint_apply_singleton_a hab hp0.le hp1.le j
  have hq_ab_le : q_ab ≤ 1 := by
    have hle : K a {b} ≤ 1 := prob_le_one
    rw [hKa_b] at hle
    exact (ENNReal.ofReal_le_one).mp hle
  have hKa_a : K a {a} = ENNReal.ofReal (1 - q_ab) := by
    have hsum := pair_singleton_sum_eq_one hab (K a)
      (nearestOrderKernel_twoPoint_compl_pair a b hp0.le hp1.le j a)
    rw [hKa_b] at hsum
    have htr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq_ab_pos.le, ENNReal.toReal_one] at htr
    rw [← ENNReal.ofReal_toReal (measure_ne_top (K a) {a})]
    congr 1
    linarith
  have hcomp_eval : ∀ {A : Set S} (hA : MeasurableSet A),
      (K ∘ₘ π) A = ENNReal.ofReal r * K a A + ENNReal.ofReal (1 - r) * K b A := by
    intro A hA
    rw [Measure.bind_apply hA K.aemeasurable]
    simp only [π, bernoulliTwoPoint_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ (K.measurable_coe hA), smul_eq_mul]
  have hcomp_compl : (K ∘ₘ π) ({a, b} : Set S)ᶜ = 0 := by
    have hm : MeasurableSet ({a, b} : Set S) :=
      (measurableSet_singleton a).union (measurableSet_singleton b)
    rw [hcomp_eval hm.compl,
      (nearestOrderKernel_twoPoint_compl_pair a b hp0.le hp1.le j a : _ = _),
      (nearestOrderKernel_twoPoint_compl_pair a b hp0.le hp1.le j b : _ = _)]
    simp
  have hcomp_a : (K ∘ₘ π) {a} = π {a} := by
    rw [hcomp_eval (measurableSet_singleton a), hKa_a, hKb_a,
      bernoulliTwoPoint_apply_singleton_a hab hr0,
      ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hr1),
      ← ENNReal.ofReal_add (mul_nonneg hr0 (sub_nonneg.mpr hq_ab_le))
        (mul_nonneg (sub_nonneg.mpr hr1) hq_ba_pos.le)]
    congr 1
    have hrel : r * (1 - q_ab) + (1 - r) * q_ba = r := by
      have hmul : r * (q_ba + q_ab) = q_ba := div_mul_cancel₀ q_ba hden_pos.ne'
      linarith [show r * (1 - q_ab) + (1 - r) * q_ba = r + q_ba - r * (q_ba + q_ab) by ring]
    exact hrel
  have hcomp_prob : IsProbabilityMeasure (K ∘ₘ π) := by
    refine ⟨?_⟩
    rw [hcomp_eval MeasurableSet.univ, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1), add_sub_cancel, ENNReal.ofReal_one]
  have hcomp_b : (K ∘ₘ π) {b} = π {b} := by
    have h1 := pair_singleton_sum_eq_one hab (K ∘ₘ π) hcomp_compl
    have h2 := pair_singleton_sum_eq_one hab π (bernoulliTwoPoint_compl_pair a b r)
    rw [hcomp_a] at h1
    have htr1 := congrArg ENNReal.toReal h1
    have htr2 := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (by linarith)
  have hinv : K.Invariant π := by
    rw [Kernel.Invariant]
    ext A hA
    rw [split_pair_measure hab (K ∘ₘ π) hcomp_compl hA,
      split_pair_measure hab π (bernoulliTwoPoint_compl_pair a b r) hA, hcomp_a, hcomp_b]
  exact (nearestOrderStatDist_eq_of_invariant (bernoulliTwoPoint a b p) π hk j hinv).symm

/-- **Section 3.1 stationary probability formula**: for `a ≠ b`, `0 < p < 1`, `k ≥ 2`, and
`j : Fin k`, `(nearestOrderStatDist (bernoulliTwoPoint a b p) hk j).real {a}` equals
`q_ba / (q_ba + q_ab)`. -/
theorem nearestOrderStatDist_twoPoint_apply_singleton_a {a b : S} (hab : a ≠ b)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0.le hp1.le
    (nearestOrderStatDist (bernoulliTwoPoint a b p) hk j).real {a} =
      (∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) /
        ((∑ m ∈ Finset.Ico (k - j.1) (k + 1),
            (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) +
          (∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m))) := by
  intro this
  rw [(nearestOrderStatDist_twoPoint_eq_bernoulliTwoPoint hab hp0 hp1 hk j : _ = _),
    measureReal_def]
  have hq_ab_pos : 0 < ∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m) :=
    binomial_lower_tail_pos hp0.le hp1 k j
  have hq_ba_pos :
      0 < ∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m) :=
    binomial_upper_tail_pos hp0 hp1.le k j
  have hr0 : 0 ≤
      (∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) /
        ((∑ m ∈ Finset.Ico (k - j.1) (k + 1),
            (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) +
          (∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m))) :=
    div_nonneg hq_ba_pos.le (add_pos hq_ba_pos hq_ab_pos).le
  rw [bernoulliTwoPoint_apply_singleton_a hab hr0, ENNReal.toReal_ofReal hr0]

/-- **Section 3.1 stationary probability formula in terms of `ProbabilityTheory.binomial`**:
for `a ≠ b`, `0 < p < 1`, `k ≥ 2`, and `j : Fin k`,
`(nearestOrderStatDist (bernoulliTwoPoint a b p) hk j).real {a} =
  Bin(k, p).real (Set.Ioi (k - (j.1 + 1))) /
    (Bin(k, p).real (Set.Ioi (k - (j.1 + 1))) + Bin(k, p).real (Set.Iio (j.1 + 1)))`. -/
theorem nearestOrderStatDist_twoPoint_apply_singleton_a_eq_binomial {a b : S} (hab : a ≠ b)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b hp0.le hp1.le
    (nearestOrderStatDist (bernoulliTwoPoint a b p) hk j).real {a} =
      (ProbabilityTheory.binomial k ⟨p, hp0.le, hp1.le⟩).real (Set.Ioi (k - (j.1 + 1))) /
        ((ProbabilityTheory.binomial k ⟨p, hp0.le, hp1.le⟩).real (Set.Ioi (k - (j.1 + 1))) +
          (ProbabilityTheory.binomial k ⟨p, hp0.le, hp1.le⟩).real (Set.Iio (j.1 + 1))) := by
  intro this
  have hb : nearestOrderKernel (bernoulliTwoPoint a b p) j a {b} =
      ENNReal.ofReal (∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) :=
    nearestOrderKernel_twoPoint_apply_singleton_b hab hp0.le hp1.le j
  have ha : nearestOrderKernel (bernoulliTwoPoint a b p) j b {a} =
      ENNReal.ofReal
        (∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)) :=
    nearestOrderKernel_twoPoint_apply_singleton_a hab hp0.le hp1.le j
  rw [(nearestOrderKernel_twoPoint_apply_singleton_b_eq_binomial hab hp0.le hp1.le j : _ = _)] at hb
  rw [(nearestOrderKernel_twoPoint_apply_singleton_a_eq_binomial hab hp0.le hp1.le j : _ = _)] at ha
  have hb_real :
      (ProbabilityTheory.binomial k ⟨p, hp0.le, hp1.le⟩).real (Set.Iio (j.1 + 1)) =
        ∑ m ∈ Finset.Iic j.1, (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m) := by
    have htr := congrArg ENNReal.toReal hb
    rw [← measureReal_def, ENNReal.toReal_ofReal] at htr
    · exact htr
    · exact (binomial_lower_tail_pos hp0.le hp1 k j).le
  have ha_real :
      (ProbabilityTheory.binomial k ⟨p, hp0.le, hp1.le⟩).real (Set.Ioi (k - (j.1 + 1))) =
        ∑ m ∈ Finset.Ico (k - j.1) (k + 1), (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m) := by
    have htr := congrArg ENNReal.toReal ha
    rw [← measureReal_def, ENNReal.toReal_ofReal] at htr
    · exact htr
    · exact (binomial_upper_tail_pos hp0 hp1.le k j).le
  rw [(nearestOrderStatDist_twoPoint_apply_singleton_a hab hp0 hp1 hk j : _ = _),
    ha_real, hb_real]

/-- **Omnipresent fixed point `p = 0` (Section 3.1)**:
`nearestOrderStatDist (bernoulliTwoPoint a b 0) hk j = Measure.dirac b`. -/
theorem nearestOrderStatDist_twoPoint_zero (a b : S) {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b le_rfl zero_le_one
    nearestOrderStatDist (bernoulliTwoPoint a b 0) hk j = Measure.dirac b := by
  intro this
  have hinv : (nearestOrderKernel (bernoulliTwoPoint a b 0) j).Invariant (Measure.dirac b) := by
    simpa only [bernoulliTwoPoint_zero] using nearestOrderKernel_invariant_dirac b j
  exact (nearestOrderStatDist_eq_of_invariant (bernoulliTwoPoint a b 0) (Measure.dirac b) hk j
    hinv).symm

/-- **Omnipresent fixed point `p = 1 / 2` (Section 3.1)**:
`nearestOrderStatDist (bernoulliTwoPoint a b (1 / 2)) hk j = twoPointMeasure a b`. -/
theorem nearestOrderStatDist_twoPoint_half (a b : S) {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    have : IsProbabilityMeasure (bernoulliTwoPoint a b (1 / 2)) :=
      isProbabilityMeasure_bernoulliTwoPoint a b (by norm_num) (by norm_num)
    nearestOrderStatDist (bernoulliTwoPoint a b (1 / 2)) hk j = twoPointMeasure a b := by
  intro this
  have hinv :
      (nearestOrderKernel (bernoulliTwoPoint a b (1 / 2)) j).Invariant (twoPointMeasure a b) := by
    simpa only [bernoulliTwoPoint_half] using nearestOrderKernel_invariant_twoPoint a b j
  exact (nearestOrderStatDist_eq_of_invariant (bernoulliTwoPoint a b (1 / 2)) (twoPointMeasure a b)
    hk j hinv).symm

/-- **Omnipresent fixed point `p = 1` (Section 3.1)**:
`nearestOrderStatDist (bernoulliTwoPoint a b 1) hk j = Measure.dirac a`. -/
theorem nearestOrderStatDist_twoPoint_one (a b : S) {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    have := isProbabilityMeasure_bernoulliTwoPoint a b zero_le_one le_rfl
    nearestOrderStatDist (bernoulliTwoPoint a b 1) hk j = Measure.dirac a := by
  intro this
  have hinv : (nearestOrderKernel (bernoulliTwoPoint a b 1) j).Invariant (Measure.dirac a) := by
    simpa only [bernoulliTwoPoint_one] using nearestOrderKernel_invariant_dirac a j
  exact (nearestOrderStatDist_eq_of_invariant (bernoulliTwoPoint a b 1) (Measure.dirac a) hk j
    hinv).symm

end TwoPoints

section ThreePoints

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma distinct_of_dist_lt {a b c : S} (hab : dist a b < dist a c)
    (hbc : dist a c < dist b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact lt_irrefl _ hbc
  · rintro rfl
    rw [dist_self] at hab
    exact not_lt_of_ge dist_nonneg hab
  · rintro rfl
    exact lt_irrefl _ hab

omit [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma finset_sum_three [DecidableEq S] {α : Type*} [AddCommMonoid α] {a b c : S}
    (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c) (f : S → α) :
    ∑ u ∈ ({a, b, c} : Finset S), f u = f a + f b + f c := by
  have ha_not : a ∉ ({b, c} : Finset S) := by simp [hd.1, hd.2.1]
  have hb_not : b ∉ ({c} : Finset S) := by simp [hd.2.2]
  rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton, add_assoc]

private lemma ae_pi_finTwo_threePoint (θ : Measure S) [IsProbabilityMeasure θ]
    {a b c : S} (hsupp : θ ({a, b, c} : Set S)ᶜ = 0) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ θ),
      y 0 ∈ ({a, b, c} : Set S) ∧ y 1 ∈ ({a, b, c} : Set S) := by
  have hm : MeasurableSet ({a, b, c} : Set S) :=
    (measurableSet_singleton a).union
      ((measurableSet_singleton b).union (measurableSet_singleton c))
  rw [ae_iff]
  have hsub : {y : Fin 2 → S | ¬ (y 0 ∈ ({a, b, c} : Set S) ∧ y 1 ∈ ({a, b, c} : Set S))} ⊆
      ((fun y : Fin 2 → S ↦ y 0) ⁻¹' ({a, b, c}ᶜ)) ∪
        ((fun y : Fin 2 → S ↦ y 1) ⁻¹' ({a, b, c}ᶜ)) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, not_and_or, Set.mem_union, Set.mem_preimage,
      Set.mem_compl_iff] at hy ⊢
    exact hy
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · have hmp : MeasurePreserving (fun y : Fin 2 → S ↦ y 0)
        (Measure.pi fun _ : Fin 2 ↦ θ) θ :=
      measurePreserving_eval (fun _ : Fin 2 ↦ θ) 0
    rw [hmp.measure_preimage hm.compl.nullMeasurableSet]
    exact hsupp
  · have hmp : MeasurePreserving (fun y : Fin 2 → S ↦ y 1)
        (Measure.pi fun _ : Fin 2 ↦ θ) θ :=
      measurePreserving_eval (fun _ : Fin 2 ↦ θ) 1
    rw [hmp.measure_preimage hm.compl.nullMeasurableSet]
    exact hsupp

private lemma pi_finTwo_threePoint_eq [DecidableEq S] (θ : Measure S) [IsProbabilityMeasure θ]
    {a b c : S} (hsupp : θ ({a, b, c} : Set S)ᶜ = 0) (s x : S) :
    (Measure.pi fun _ : Fin 2 ↦ θ).real {y : Fin 2 → S | nthNearest (0 : Fin 2) s y = x} =
      ∑ u ∈ ({a, b, c} : Finset S), ∑ v ∈ ({a, b, c} : Finset S),
        if (if dist s u ≤ dist s v then u else v) = x then θ.real {u} * θ.real {v} else 0 := by
  let μπ := Measure.pi fun _ : Fin 2 ↦ θ
  let T : Finset S := {a, b, c}
  let E_all : Set (Fin 2 → S) := {y : Fin 2 → S | y 0 ∈ ({a, b, c} : Set S) ∧
    y 1 ∈ ({a, b, c} : Set S)}
  have hE_all_ae : E_all ∈ ae μπ := ae_pi_finTwo_threePoint θ hsupp
  have hae_eq : ({y : Fin 2 → S | nthNearest (0 : Fin 2) s y = x} : Set (Fin 2 → S)) =ᵐ[μπ]
      (E_all ∩ {y : Fin 2 → S | nthNearest (0 : Fin 2) s y = x}) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y ⟨hx, hnot⟩ ↦ fun hall ↦ hnot ⟨hall, hx⟩) hE_all_ae,
      by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_right]⟩
  rw [measureReal_def, measure_congr hae_eq]
  let P_good : Finset (S × S) :=
    (T ×ˢ T).filter (fun p : S × S ↦ (if dist s p.1 ≤ dist s p.2 then p.1 else p.2) = x)
  let cell : S × S → Set (Fin 2 → S) := fun p ↦
    Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then {p.1} else {p.2})
  have hcell_meas : ∀ p : S × S, MeasurableSet (cell p) := fun p ↦
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_singleton _
  have hdecomp : E_all ∩ {y : Fin 2 → S | nthNearest (0 : Fin 2) s y = x} =
      ⋃ p ∈ P_good, cell p := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_all, Set.mem_iUnion, P_good,
      Finset.mem_filter, Finset.mem_product, T, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, cell, Set.mem_univ_pi]
    constructor
    · rintro ⟨⟨hy0, hy1⟩, hnth⟩
      refine ⟨(y 0, y 1), ⟨⟨hy0, hy1⟩, ?_⟩, fun i ↦ ?_⟩
      · rwa [nthNearest_finTwo_zero] at hnth
      · fin_cases i <;> simp
    · rintro ⟨p, ⟨⟨hp1, hp2⟩, hcond⟩, hcell⟩
      have hy0 : y 0 = p.1 := by simpa using hcell 0
      have hy1 : y 1 = p.2 := by simpa using hcell 1
      refine ⟨⟨hy0 ▸ hp1, hy1 ▸ hp2⟩, ?_⟩
      rw [nthNearest_finTwo_zero, hy0, hy1]
      exact hcond
  have hdisj : (P_good : Set (S × S)).Pairwise (Disjoint on cell) := by
    intro p₁ _ p₂ _ hne
    refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ hne ?_
    simp only [cell, Set.mem_univ_pi] at hy1 hy2
    have h0a : y 0 = p₁.1 := by simpa using hy1 0
    have h0b : y 0 = p₂.1 := by simpa using hy2 0
    have h1a : y 1 = p₁.2 := by simpa using hy1 1
    have h1b : y 1 = p₂.2 := by simpa using hy2 1
    exact Prod.ext (h0a.symm.trans h0b) (h1a.symm.trans h1b)
  rw [hdecomp, measure_biUnion_finset hdisj fun p _ ↦ hcell_meas p]
  have hcell_val : ∀ p : S × S, μπ (cell p) = θ {p.1} * θ {p.2} := by
    intro p
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp
  simp_rw [hcell_val]
  rw [ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, ← measureReal_def]
  rw [Finset.sum_filter, Finset.sum_product]

private lemma threePoint_kernel_eval {a b c : S} (hab : dist a b < dist a c)
    (hbc : dist a c < dist b c) (θ : Measure S) [IsProbabilityMeasure θ]
    (hsupp : θ ({a, b, c} : Set S)ᶜ = 0) :
    let θa := θ.real {a}
    let θb := θ.real {b}
    let θc := θ.real {c}
    (nearestOrderKernel θ (0 : Fin 2) a).real {c} = θc ^ 2 ∧
    (nearestOrderKernel θ (0 : Fin 2) b).real {c} = θc ^ 2 ∧
    (nearestOrderKernel θ (0 : Fin 2) c).real {c} =
      θa * θc + θb * θc + (θc * θa + θc * θb + θc * θc) ∧
    (nearestOrderKernel θ (0 : Fin 2) a).real {b} =
      θb * θb + θb * θc + θc * θb ∧
    (nearestOrderKernel θ (0 : Fin 2) b).real {b} =
      θa * θb + (θb * θa + θb * θb + θb * θc) + θc * θb ∧
    (nearestOrderKernel θ (0 : Fin 2) c).real {b} = θb ^ 2 ∧
    (nearestOrderKernel θ (0 : Fin 2) a).real {a} =
      (θa * θa + θa * θb + θa * θc) + θb * θa + θc * θa ∧
    (nearestOrderKernel θ (0 : Fin 2) b).real {a} =
      θa * θa + θa * θc + θc * θa ∧
    (nearestOrderKernel θ (0 : Fin 2) c).real {a} =
      θa * θa + θa * θb + θb * θa := by
  classical
  have hd := distinct_of_dist_lt hab hbc
  have hac : dist a b < dist b c := hab.trans hbc
  have hab_pos : 0 < dist a b := dist_pos.mpr hd.1
  have hac_pos : 0 < dist a c := dist_pos.mpr hd.2.1
  have hbc_pos : 0 < dist b c := dist_pos.mpr hd.2.2
  have hrow : ∀ s x : S, (nearestOrderKernel θ (0 : Fin 2) s).real {x} =
      ∑ u ∈ ({a, b, c} : Finset S), ∑ v ∈ ({a, b, c} : Finset S),
        if (if dist s u ≤ dist s v then u else v) = x then θ.real {u} * θ.real {v} else 0 := by
    intro s x
    rw [measureReal_def,
      nearestOrderKernel_apply_measurable θ (0 : Fin 2) s (measurableSet_singleton x)]
    exact pi_finTwo_threePoint_eq θ hsupp s x
  have hsum3 : ∀ f : S → ℝ, ∑ u ∈ ({a, b, c} : Finset S), f u = f a + f b + f c :=
    finset_sum_three hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hrow, hsum3]
    simp_rw [hsum3]
    simp only [dist_self, dist_comm, hab.le, hbc.le, hac.le,
      not_le_of_gt hab, not_le_of_gt hbc, not_le_of_gt hac,
      not_le_of_gt hab_pos, not_le_of_gt hac_pos, not_le_of_gt hbc_pos,
      hab_pos.le, hac_pos.le, hbc_pos.le, le_rfl, ↓reduceIte,
      hd.1, hd.1.symm, hd.2.1, hd.2.1.symm, hd.2.2, hd.2.2.symm,
      zero_add, add_zero, sq]

private lemma invariant_threePoint_equations {a b c : S} (hab : dist a b < dist a c)
    (hbc : dist a c < dist b c) (θ : Measure S) [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (0 : Fin 2)).Invariant θ)
    (hsupp : θ ({a, b, c} : Set S)ᶜ = 0) :
    let θa := θ.real {a}
    let θb := θ.real {b}
    let θc := θ.real {c}
    θa + θb + θc = 1 ∧
    θc = θc * (1 - (1 - θc) ^ 2) + θb * θc ^ 2 + θa * θc ^ 2 ∧
    θb = θc * θb ^ 2 + θb * (1 - (1 - θb) ^ 2) + θa * (θb ^ 2 + 2 * θb * θc) ∧
    θa = θc * (θa ^ 2 + 2 * θa * θb) + θb * (θa ^ 2 + 2 * θa * θc) +
      θa * (1 - (1 - θa) ^ 2) := by
  classical
  have hd := distinct_of_dist_lt hab hbc
  have hm : MeasurableSet ({a, b, c} : Set S) :=
    (measurableSet_singleton a).union
      ((measurableSet_singleton b).union (measurableSet_singleton c))
  have hsum_one : θ.real {a} + θ.real {b} + θ.real {c} = 1 := by
    have huniv : θ {a} + θ {b} + θ {c} = 1 := by
      have hdisj :
          (({a, b, c} : Finset S) : Set S).PairwiseDisjoint (fun x : S ↦ ({x} : Set S)) :=
        fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
      have hu := measure_biUnion_finset (μ := θ) hdisj
        (fun x _ ↦ measurableSet_singleton x)
      have hset : (⋃ x ∈ ({a, b, c} : Finset S), ({x} : Set S)) = ({a, b, c} : Set S) := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_singleton_iff,
          exists_prop, Set.mem_insert_iff]
        exact ⟨fun ⟨i, hi, hxi⟩ ↦ by subst hxi; exact hi, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rw [hset, finset_sum_three hd] at hu
      have htot := measure_add_measure_compl (μ := θ) hm
      rw [hsupp, add_zero, measure_univ, hu] at htot
      exact htot
    have htr := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
    simpa only [measureReal_def] using htr
  have hcomp_single : ∀ x : S,
      θ.real {x} =
        θ.real {a} * (nearestOrderKernel θ (0 : Fin 2) a).real {x} +
          θ.real {b} * (nearestOrderKernel θ (0 : Fin 2) b).real {x} +
          θ.real {c} * (nearestOrderKernel θ (0 : Fin 2) c).real {x} := by
    intro x
    let K := nearestOrderKernel θ (0 : Fin 2)
    have hev := congrArg (fun ν : Measure S ↦ ν {x}) hinv.def
    rw [Measure.bind_apply (measurableSet_singleton x) K.aemeasurable] at hev
    have hlin : ∫⁻ s, K s {x} ∂θ =
        θ {a} * K a {x} + θ {b} * K b {x} + θ {c} * K c {x} := by
      have h1 := lintegral_add_compl (fun s ↦ K s {x}) hm (μ := θ)
      have h2 : ∫⁻ s in ({a, b, c} : Set S)ᶜ, K s {x} ∂θ = 0 :=
        setLIntegral_measure_zero _ _ hsupp
      rw [h2, add_zero] at h1
      have hset : ({a, b, c} : Set S) = ({a} : Set S) ∪ (({b} : Set S) ∪ ({c} : Set S)) := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
      rw [← h1, hset,
        lintegral_union ((measurableSet_singleton b).union (measurableSet_singleton c))
          (by simp [hd.1, hd.2.1]),
        lintegral_union (measurableSet_singleton c) (by simp [hd.2.2]),
        lintegral_singleton, lintegral_singleton, lintegral_singleton,
        mul_comm (K a {x}), mul_comm (K b {x}), mul_comm (K c {x}), add_assoc]
    rw [hlin] at hev
    have htr := congrArg ENNReal.toReal hev
    rw [ENNReal.toReal_add
          (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
            ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩)
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
        ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at htr
    simpa only [measureReal_def] using htr.symm
  obtain ⟨hk_ac, hk_bc, hk_cc, hk_ab, hk_bb, hk_cb, hk_aa, hk_ba, hk_ca⟩ :=
    threePoint_kernel_eval hab hbc θ hsupp
  refine ⟨hsum_one, ?_, ?_, ?_⟩
  · have hc := hcomp_single c
    rw [hk_ac, hk_bc, hk_cc] at hc
    linear_combination hc + 2 * θ.real {c} ^ 2 * hsum_one
  · have hb := hcomp_single b
    rw [hk_ab, hk_bb, hk_cb] at hb
    linear_combination hb + 2 * θ.real {b} ^ 2 * hsum_one
  · have ha := hcomp_single a
    rw [hk_aa, hk_ba, hk_ca] at ha
    linear_combination ha + 2 * θ.real {a} ^ 2 * hsum_one

/-- **Full-support impossibility on three points (Section 3.2)**: if `a, b, c : S` satisfy
`dist a b < dist a c` and `dist a c < dist b c`, then there is no probability measure `θ`
invariant under `nearestOrderKernel θ (0 : Fin 2)` giving strictly positive mass to each of
`{a}`, `{b}`, and `{c}` with `θ {a, b, c}ᶜ = 0`. -/
theorem no_fullSupport_finTwo_zero_invariant_of_three {a b c : S}
    (hab : dist a b < dist a c) (hbc : dist a c < dist b c)
    (θ : Measure S) [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (0 : Fin 2)).Invariant θ)
    (ha : 0 < θ {a}) (hb : 0 < θ {b}) (hc : 0 < θ {c})
    (hsupp : θ ({a, b, c} : Set S)ᶜ = 0) : False := by
  classical
  obtain ⟨hsum, heq_c, heq_b, _⟩ := invariant_threePoint_equations hab hbc θ hinv hsupp
  let θa := θ.real {a}
  let θb := θ.real {b}
  let θc := θ.real {c}
  have hθa_pos : 0 < θa := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
  have hθb_pos : 0 < θb := ENNReal.toReal_pos hb.ne' (measure_ne_top _ _)
  have hθc_pos : 0 < θc := ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)
  have hθc_lt_one : θc < 1 := by linarith
  have hquad_c : θc * ((2 * θc - 1) * (θc - 1)) = 0 := by
    dsimp only [θa, θb, θc] at *
    linear_combination heq_c + θ.real {c} ^ 2 * hsum
  have hθc_half : θc = 1 / 2 := by
    rcases mul_eq_zero.mp hquad_c with h0 | h12
    · exact absurd h0 hθc_pos.ne'
    · rcases mul_eq_zero.mp h12 with hhalf | hone
      · linarith
      · linarith
  have hθa_eq : θa = 1 / 2 - θb := by linarith
  have heq_b' : θb = (1 / 2) * θb ^ 2 + θb * (1 - (1 - θb) ^ 2) +
      (1 / 2 - θb) * (θb ^ 2 + 2 * θb * (1 / 2)) := by
    have h0 : θb = θc * θb ^ 2 + θb * (1 - (1 - θb) ^ 2) + θa * (θb ^ 2 + 2 * θb * θc) := heq_b
    rw [hθa_eq, hθc_half] at h0
    exact h0
  have hquad_b : (1 / 2) * θb * (2 * θb - 1) ^ 2 = 0 := by
    linear_combination heq_b'
  have hθb_half : θb = 1 / 2 := by
    rcases mul_eq_zero.mp hquad_b with h0 | hsq
    · rcases mul_eq_zero.mp h0 with hhalf | hb0
      · norm_num at hhalf
      · exact absurd hb0 hθb_pos.ne'
    · have hlin : 2 * θb - 1 = 0 := sq_eq_zero_iff.mp hsq
      linarith
  linarith

private lemma eq_dirac_or_twoPointMeasure_of_pair_cubic {s₁ s₂ : S} (θ : Measure S)
    [IsProbabilityMeasure θ] (hcompl : θ ({s₁, s₂} : Set S)ᶜ = 0)
    (hcubic : θ.real {s₁} * (2 * θ.real {s₁} - 1) * (θ.real {s₁} - 1) = 0) :
    (∃ s : S, θ = Measure.dirac s) ∨ (∃ u v : S, θ = twoPointMeasure u v) := by
  classical
  by_cases h12 : s₁ = s₂
  · subst h12
    have hsingle : θ ({s₁} : Set S)ᶜ = 0 := by simpa using hcompl
    refine Or.inl ⟨s₁, ?_⟩
    ext A hA
    rw [Measure.dirac_apply' _ hA]
    have htot := measure_add_measure_compl (μ := θ) (measurableSet_singleton s₁)
    rw [hsingle, add_zero, measure_univ] at htot
    by_cases hs : s₁ ∈ A
    · rw [Set.indicator_of_mem hs, Pi.one_apply]
      refine le_antisymm ?_ ?_
      · exact prob_le_one
      · rw [← htot]
        exact measure_mono (Set.singleton_subset_iff.mpr hs)
    · rw [Set.indicator_of_notMem hs]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hs) hsingle
  · have hp0 : 0 ≤ θ.real {s₁} := measureReal_nonneg
    have hp1 : θ.real {s₁} ≤ 1 := measureReal_le_one
    have hθ_eq : θ = bernoulliTwoPoint s₁ s₂ (θ.real {s₁}) := by
      have hπ_prob := isProbabilityMeasure_bernoulliTwoPoint s₁ s₂ hp0 hp1
      have h_a : θ {s₁} = bernoulliTwoPoint s₁ s₂ (θ.real {s₁}) {s₁} := by
        rw [bernoulliTwoPoint_apply_singleton_a h12 hp0, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have h_b : θ {s₂} = bernoulliTwoPoint s₁ s₂ (θ.real {s₁}) {s₂} := by
        have hsum1 := pair_singleton_sum_eq_one h12 θ hcompl
        have hsum2 := pair_singleton_sum_eq_one h12 (bernoulliTwoPoint s₁ s₂ (θ.real {s₁}))
          (bernoulliTwoPoint_compl_pair s₁ s₂ (θ.real {s₁}))
        rw [h_a] at hsum1
        have htr1 := congrArg ENNReal.toReal hsum1
        have htr2 := congrArg ENNReal.toReal hsum2
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.toReal_one] at htr1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.toReal_one] at htr2
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
          (by linarith)
      ext A hA
      rw [split_pair_measure h12 θ hcompl hA,
        split_pair_measure h12 (bernoulliTwoPoint s₁ s₂ (θ.real {s₁}))
          (bernoulliTwoPoint_compl_pair s₁ s₂ (θ.real {s₁})) hA, h_a, h_b]
    rcases mul_eq_zero.mp hcubic with h01 | h1
    · rcases mul_eq_zero.mp h01 with h0 | hhalf
      · rw [hθ_eq, h0, bernoulliTwoPoint_zero]
        exact Or.inl ⟨s₂, rfl⟩
      · have hp_half : θ.real {s₁} = 1 / 2 := by linarith
        rw [hθ_eq, hp_half, bernoulliTwoPoint_half]
        exact Or.inr ⟨s₁, s₂, rfl⟩
    · have hp_one : θ.real {s₁} = 1 := by linarith
      rw [hθ_eq, hp_one, bernoulliTwoPoint_one]
      exact Or.inl ⟨s₁, rfl⟩

/-- **Theorem (`\ref{T:3}`, Section 3.2)**: if `S` is a three-point compact metric space
`Set.univ = ({a, b, c} : Set S)` satisfying `dist a b < dist a c` and `dist a c < dist b c`, then
every probability measure `θ` invariant under `nearestOrderKernel θ (0 : Fin 2)` is one of the
omnipresent invariant distributions (`Measure.dirac s` or `twoPointMeasure s₁ s₂`). -/
theorem eq_dirac_or_twoPointMeasure_of_invariant_three {a b c : S}
    (huniv : (Set.univ : Set S) = {a, b, c})
    (hab : dist a b < dist a c) (hbc : dist a c < dist b c)
    (θ : Measure S) [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (0 : Fin 2)).Invariant θ) :
    (∃ s : S, θ = Measure.dirac s) ∨ (∃ s₁ s₂ : S, θ = twoPointMeasure s₁ s₂) := by
  classical
  have hsupp : θ ({a, b, c} : Set S)ᶜ = 0 := by
    rw [← huniv, Set.compl_univ, measure_empty]
  obtain ⟨hsum, _, heq_b, heq_a⟩ := invariant_threePoint_equations hab hbc θ hinv hsupp
  by_cases ha0 : θ {a} = 0
  · have hθa0 : θ.real {a} = 0 := by simp [measureReal_def, ha0]
    have hcompl_bc : θ ({b, c} : Set S)ᶜ = 0 := by
      have hsub : ({b, c} : Set S)ᶜ ⊆ ({a, b, c} : Set S)ᶜ ∪ {a} := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
          at hx ⊢
        tauto
      exact measure_mono_null hsub (measure_union_null hsupp ha0)
    have hθc_eq : θ.real {c} = 1 - θ.real {b} := by linarith
    have heq_b' : θ.real {b} = (1 - θ.real {b}) * θ.real {b} ^ 2 +
        θ.real {b} * (1 - (1 - θ.real {b}) ^ 2) +
        0 * (θ.real {b} ^ 2 + 2 * θ.real {b} * (1 - θ.real {b})) := by
      have h0 := heq_b
      rw [hθa0, hθc_eq] at h0
      exact h0
    have hcubic : θ.real {b} * (2 * θ.real {b} - 1) * (θ.real {b} - 1) = 0 := by
      linear_combination heq_b'
    exact eq_dirac_or_twoPointMeasure_of_pair_cubic θ hcompl_bc hcubic
  · by_cases hb0 : θ {b} = 0
    · have hθb0 : θ.real {b} = 0 := by simp [measureReal_def, hb0]
      have hcompl_ac : θ ({a, c} : Set S)ᶜ = 0 := by
        have hsub : ({a, c} : Set S)ᶜ ⊆ ({a, b, c} : Set S)ᶜ ∪ {b} := by
          intro x hx
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
            at hx ⊢
          tauto
        exact measure_mono_null hsub (measure_union_null hsupp hb0)
      have hθc_eq : θ.real {c} = 1 - θ.real {a} := by linarith
      have heq_a' : θ.real {a} = (1 - θ.real {a}) * (θ.real {a} ^ 2 + 2 * θ.real {a} * 0) +
          0 * (θ.real {a} ^ 2 + 2 * θ.real {a} * (1 - θ.real {a})) +
          θ.real {a} * (1 - (1 - θ.real {a}) ^ 2) := by
        have h0 := heq_a
        rw [hθb0, hθc_eq] at h0
        exact h0
      have hcubic : θ.real {a} * (2 * θ.real {a} - 1) * (θ.real {a} - 1) = 0 := by
        linear_combination heq_a'
      exact eq_dirac_or_twoPointMeasure_of_pair_cubic θ hcompl_ac hcubic
    · by_cases hc0 : θ {c} = 0
      · have hθc0 : θ.real {c} = 0 := by simp [measureReal_def, hc0]
        have hcompl_ab : θ ({a, b} : Set S)ᶜ = 0 := by
          have hsub : ({a, b} : Set S)ᶜ ⊆ ({a, b, c} : Set S)ᶜ ∪ {c} := by
            intro x hx
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
              at hx ⊢
            tauto
          exact measure_mono_null hsub (measure_union_null hsupp hc0)
        have hθb_eq : θ.real {b} = 1 - θ.real {a} := by linarith
        have heq_a' : θ.real {a} = 0 * (θ.real {a} ^ 2 + 2 * θ.real {a} * (1 - θ.real {a})) +
            (1 - θ.real {a}) * (θ.real {a} ^ 2 + 2 * θ.real {a} * 0) +
            θ.real {a} * (1 - (1 - θ.real {a}) ^ 2) := by
          have h0 := heq_a
          rw [hθc0, hθb_eq] at h0
          exact h0
        have hcubic : θ.real {a} * (2 * θ.real {a} - 1) * (θ.real {a} - 1) = 0 := by
          linear_combination heq_a'
        exact eq_dirac_or_twoPointMeasure_of_pair_cubic θ hcompl_ab hcubic
      · exact False.elim (no_fullSupport_finTwo_zero_invariant_of_three hab hbc θ hinv
          (pos_iff_ne_zero.mpr ha0) (pos_iff_ne_zero.mpr hb0) (pos_iff_ne_zero.mpr hc0) hsupp)

end ThreePoints

end Papers.arxiv_2404_01348
