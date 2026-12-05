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

public import Papers.arxiv_2410_17958.TolerantNoDist

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5 (Part 3): Indistinguishability of
$\mathcal{D}_{\mathrm{yes}} / \mathcal{D}_{\mathrm{no}}$ and Theorem 2 (`thm:tolerant`)

This module completes Section 5 (`sections/anindya-indistinguishability.tex`) and proves headline
**Theorem 2 (`thm:tolerant`, `sections/intro.tex:69-73`)** of `arXiv:2410.17958`:

* **Bad event `tolerantBad` (`anindya-indistinguishability.tex:38-41`)** and sub-events
  `tolerantDiamond` ($\diamond$) and `tolerantStar` ($\star$).
* **Lemma 24 (`lemma:bad-is-the-only-way-to-distinguish`,
  `anindya-indistinguishability.tex:56-74`)**: `bad_is_the_only_way_to_distinguish` and
  `accept_diff_le_prob_tolerantBad`.
* **Lemma 26 (`lem:xyfar`, `anindya-indistinguishability.tex:112-129`)**: `tolerant_lem_xyfar`.
* **Claim 28 (`clm:goodxy`, `anindya-indistinguishability.tex:161-191`)**: `tolerant_clm_goodxy`.
* **Lemma 27 (`lem:xynear`, `anindya-indistinguishability.tex:132-134, 193-331`)**:
  `tolerant_lem_xynear`.
* **Lemma 25 (`lemma:bad-is-unlikely`, `anindya-indistinguishability.tex:79-145`)**:
  `bad_is_unlikely`.
* **Theorem 2 (`thm:tolerant`, `intro.tex:69-73`)**: `tolerant_nonadaptive_lower_bound`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Bad event `tolerantBad` and Lemma 24 (`lemma:bad-is-the-only-way-to-distinguish`) -/

/-- Two real action coordinates belong to two *distinct* regions among
`{tolerantTop c₂, tolerantMiddle c₂, tolerantBottom c₂}`
(`anindya-indistinguishability.tex:40, 87`). -/
@[expose]
def tolerantDistinctRegions (c₂ s t : ℝ) : Prop :=
  (s ∈ tolerantTop c₂ ∧ (t ∈ tolerantMiddle c₂ ∨ t ∈ tolerantBottom c₂)) ∨
    (s ∈ tolerantMiddle c₂ ∧ (t ∈ tolerantTop c₂ ∨ t ∈ tolerantBottom c₂)) ∨
    (s ∈ tolerantBottom c₂ ∧ (t ∈ tolerantTop c₂ ∨ t ∈ tolerantMiddle c₂))

/-- Action-separation event $(\diamond)$: $|x_{\boldsymbol{A}} - y_{\boldsymbol{A}}| \ge \rho(c_2)$
(`eq:diamond`, `anindya-indistinguishability.tex:100-102`). -/
@[expose]
def tolerantDiamond {n : ℕ} (c₂ : ℝ) (x y : Euc (n + 1)) : Set (OrthogonalGroup (n + 1)) :=
  {U | tolerantGapWidth c₂ ≤ |tolAction U x - tolAction U y|}

theorem measurableSet_tolerantDiamond {n : ℕ} (c₂ : ℝ) (x y : Euc (n + 1)) :
    MeasurableSet (tolerantDiamond c₂ x y) := by
  have hc1 : Continuous fun U : OrthogonalGroup (n + 1) ↦ tolAction U x :=
    (continuous_tolAction_uncurry n).comp (continuous_id.prodMk continuous_const)
  have hc2 : Continuous fun U : OrthogonalGroup (n + 1) ↦ tolAction U y :=
    (continuous_tolAction_uncurry n).comp (continuous_id.prodMk continuous_const)
  exact measurableSet_le measurable_const (hc1.sub hc2).abs.measurable

/-- Same-unique-flap event $(\star)$: $\exists \ell \in [N], S_{\boldsymbol{B}}(x) =
S_{\boldsymbol{B}}(y) = \{\ell\}$ (`eq:star`, `anindya-indistinguishability.tex:104-106`). -/
@[expose]
def tolerantStar {n N : ℕ} (r : ℝ) (x y : Euc (n + 1)) :
    Set (OrthogonalGroup (n + 1) × (Fin N → Euc n)) :=
  {Ug | ∃ ℓ : Fin N, flapSupport r Ug.1 Ug.2 x = {ℓ} ∧ flapSupport r Ug.1 Ug.2 y = {ℓ}}

theorem mem_tolerantStar_iff {n N : ℕ} {r : ℝ} {x y : Euc (n + 1)}
    {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n)} :
    Ug ∈ tolerantStar r x y ↔
      ∃ ℓ : Fin N, flapSupport r Ug.1 Ug.2 x = {ℓ} ∧ flapSupport r Ug.1 Ug.2 y = {ℓ} :=
  Iff.rfl

theorem measurableSet_tolerantStar {n N : ℕ} (r : ℝ) (x y : Euc (n + 1)) :
    MeasurableSet (tolerantStar (N := N) r x y) := by
  have hmU : ∀ (z : Euc (n + 1)) (ℓ : Fin N),
      MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
        tolControl Ug.1 z ∈ nazarovUniqueFlap r Ug.2 ℓ} := fun z ℓ ↦ by
    have hmC : Continuous fun Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) ↦
        tolControl Ug.1 z :=
      (continuous_tolControl_uncurry n).comp (continuous_fst.prodMk continuous_const)
    have hfl : ∀ j : Fin N, MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
        tolControl Ug.1 z ∈ nazarovFlap r (Ug.2 j)} := fun j ↦ by
      have hgj : Continuous fun Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) ↦ Ug.2 j :=
        (continuous_apply j).comp continuous_snd
      have hfl_eq : {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
          tolControl Ug.1 z ∈ nazarovFlap r (Ug.2 j)} =
          {Ug | ‖tolControl Ug.1 z‖ ≤ √(n : ℝ)} \
            {Ug | ⟪tolControl Ug.1 z, Ug.2 j⟫ ≤ r} := by
        ext Ug
        change (tolControl Ug.1 z ∈ closedBall (0 : Euc n) √(n : ℝ) ∧
            ¬ (⟪tolControl Ug.1 z, Ug.2 j⟫ ≤ r)) ↔ _
        rw [mem_closedBall_zero_iff]
        rfl
      rw [hfl_eq]
      exact (measurableSet_le (g := fun _ ↦ √(n : ℝ))
        (continuous_norm.comp hmC).measurable measurable_const).diff
        (measurableSet_le (g := fun _ ↦ r) (hmC.inner hgj).measurable measurable_const)
    have heq : {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
        tolControl Ug.1 z ∈ nazarovUniqueFlap r Ug.2 ℓ} =
        {Ug | tolControl Ug.1 z ∈ nazarovFlap r (Ug.2 ℓ)} \
          ⋃ j ∈ Finset.univ.erase ℓ, {Ug | tolControl Ug.1 z ∈ nazarovFlap r (Ug.2 j)} := by
      ext Ug; simp [mem_nazarovUniqueFlap_iff]
    rw [heq]
    exact (hfl ℓ).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hfl j)
  have heq : tolerantStar (N := N) r x y =
      ⋃ ℓ : Fin N, ({Ug | tolControl Ug.1 x ∈ nazarovUniqueFlap r Ug.2 ℓ} ∩
        {Ug | tolControl Ug.1 y ∈ nazarovUniqueFlap r Ug.2 ℓ}) := by
    ext Ug
    simp [tolerantStar, flapSupport_eq_singleton_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun ℓ ↦ (hmU x ℓ).inter (hmU y ℓ)

/-- Pairwise bad event $\mathrm{Bad}_{x, y}$ (`anindya-indistinguishability.tex:84-88`). -/
@[expose]
def tolerantBadPair {n N : ℕ} (r c₂ τ : ℝ) (x y : Euc (n + 1))
    (Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n)) : Prop :=
  x ∈ tolerantShell n τ ∧ y ∈ tolerantShell n τ ∧
    Ug ∈ tolerantStar r x y ∧ tolerantDistinctRegions c₂ (tolAction Ug.1 x) (tolAction Ug.1 y)

/-- Global bad event $\mathrm{Bad}$ over query set $Q \subseteq \mathbb{R}^{n+1}$
(`anindya-indistinguishability.tex:38-41`). -/
@[expose]
def tolerantBad {n N : ℕ} (r c₂ τ : ℝ) (Q : Finset (Euc (n + 1))) :
    Set (OrthogonalGroup (n + 1) × (Fin N → Euc n)) :=
  {Ug | ∃ x ∈ Q, ∃ y ∈ Q, tolerantBadPair r c₂ τ x y Ug}

theorem mem_tolerantBad_iff {n N : ℕ} {r c₂ τ : ℝ} {Q : Finset (Euc (n + 1))}
    {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n)} :
    Ug ∈ tolerantBad r c₂ τ Q ↔ ∃ x ∈ Q, ∃ y ∈ Q, tolerantBadPair r c₂ τ x y Ug :=
  Iff.rfl

theorem measurableSet_tolerantBadPair {n N : ℕ} (r c₂ τ : ℝ) (x y : Euc (n + 1)) :
    MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
      tolerantBadPair r c₂ τ x y Ug} := by
  by_cases hsh : x ∈ tolerantShell n τ ∧ y ∈ tolerantShell n τ
  · have hmAx : Measurable fun Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) ↦
        tolAction Ug.1 x :=
      ((continuous_tolAction_uncurry n).comp (continuous_fst.prodMk continuous_const)).measurable
    have hmAy : Measurable fun Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) ↦
        tolAction Ug.1 y :=
      ((continuous_tolAction_uncurry n).comp (continuous_fst.prodMk continuous_const)).measurable
    have hDist : MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
        tolerantDistinctRegions c₂ (tolAction Ug.1 x) (tolAction Ug.1 y)} := by
      have hTx : MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
          tolAction Ug.1 x ∈ tolerantTop c₂} := measurableSet_Iio.preimage hmAx
      have hMx : MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
          tolAction Ug.1 x ∈ tolerantMiddle c₂} := measurableSet_Ioo.preimage hmAx
      have hBx : MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
          tolAction Ug.1 x ∈ tolerantBottom c₂} := measurableSet_Ioi.preimage hmAx
      have hTy : MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
          tolAction Ug.1 y ∈ tolerantTop c₂} := measurableSet_Iio.preimage hmAy
      have hMy : MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
          tolAction Ug.1 y ∈ tolerantMiddle c₂} := measurableSet_Ioo.preimage hmAy
      have hBy : MeasurableSet {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
          tolAction Ug.1 y ∈ tolerantBottom c₂} := measurableSet_Ioi.preimage hmAy
      exact (hTx.inter (hMy.union hBy)).union
        ((hMx.inter (hTy.union hBy)).union (hBx.inter (hTy.union hMy)))
    have heq : {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) | tolerantBadPair r c₂ τ x y Ug} =
        tolerantStar (N := N) r x y ∩
          {Ug | tolerantDistinctRegions c₂ (tolAction Ug.1 x) (tolAction Ug.1 y)} := by
      ext Ug; simp [tolerantBadPair, hsh.1, hsh.2]
    rw [heq]
    exact (measurableSet_tolerantStar r x y).inter hDist
  · have hemp : {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
        tolerantBadPair r c₂ τ x y Ug} = ∅ := by
      ext Ug; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hx, hy, -⟩; exact hsh ⟨hx, hy⟩
    rw [hemp]; exact MeasurableSet.empty

theorem measurableSet_tolerantBad {n N : ℕ} (r c₂ τ : ℝ) (Q : Finset (Euc (n + 1))) :
    MeasurableSet (tolerantBad (N := N) r c₂ τ Q) := by
  have heq : tolerantBad (N := N) r c₂ τ Q =
      ⋃ x ∈ Q, ⋃ y ∈ Q, {Ug | tolerantBadPair r c₂ τ x y Ug} := by
    ext Ug; simp [tolerantBad]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun x _ ↦
    Finset.measurableSet_biUnion _ fun y _ ↦ measurableSet_tolerantBadPair r c₂ τ x y

/-- Conditional bit-flip bijection on `(U, g) ∉ tolerantBad`: flipping $P_\ell$ whenever $Q$ queries
an important point in $U_\ell$ whose action coordinate falls in $\mathrm{Top} \cup \mathrm{Bottom}$
makes `tolerantYesSet` at $P$ and `tolerantNoSet` at `xor flips P` agree on every $x \in Q$. -/
private theorem mem_tolerantYesSet_iff_mem_tolerantNoSet_xor {n N : ℕ} (r : ℝ) {c₂ τ : ℝ}
    (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1 / 2) {Q : Finset (Euc (n + 1))}
    {U : OrthogonalGroup (n + 1)} {g : Fin N → Euc n} (hnotBad : (U, g) ∉ tolerantBad r c₂ τ Q) :
    ∃ flips : Fin N → Bool, ∀ P : Fin N → Bool, ∀ x ∈ Q,
      (x ∈ tolerantYesSet r c₂ τ (U, g, P) ↔
        x ∈ tolerantNoSet r c₂ τ (U, g, fun ℓ ↦ xor (flips ℓ) (P ℓ))) := by
  classical
  obtain ⟨hq12, hq20, hsym1, hsym2, _⟩ := tolerantQuantile_order hc₂0 hc₂1
  let flips : Fin N → Bool := fun ℓ ↦
    decide (∃ y ∈ Q, y ∈ tolerantShell n τ ∧ tolControl U y ∈ nazarovUniqueFlap r g ℓ ∧
      (tolAction U y ∈ tolerantTop c₂ ∨ tolAction U y ∈ tolerantBottom c₂))
  refine ⟨flips, fun P x hxQ ↦ ?_⟩
  set P' : Fin N → Bool := fun ℓ ↦ xor (flips ℓ) (P ℓ)
  by_cases hxSh : x ∈ tolerantShell n τ
  · by_cases hxBody : tolControl U x ∈ nazarovBody r g
    · simp [mem_tolerantYesSet_iff, mem_tolerantNoSet_iff, hxSh, hxBody]
    · by_cases hexU : ∃ ℓ : Fin N, tolControl U x ∈ nazarovUniqueFlap r g ℓ
      · obtain ⟨ℓ, hxℓ⟩ := hexU
        have huniq : ∀ j : Fin N, tolControl U x ∈ nazarovUniqueFlap r g j ↔ j = ℓ := fun j ↦
          ⟨fun hxj ↦ by
            by_contra hne
            exact Set.disjoint_left.1
              (pairwiseDisjoint_nazarovUniqueFlap r g (mem_univ j) (mem_univ ℓ) hne) hxj hxℓ,
            fun hj ↦ hj ▸ hxℓ⟩
        by_cases hxCurb : tolAction U x ∈ tolerantCurb c₂
        · simp [mem_tolerantYesSet_iff, mem_tolerantNoSet_iff, hxSh, hxBody, hxCurb]
        · have hreg : tolAction U x ∈ tolerantTop c₂ ∨ tolAction U x ∈ tolerantMiddle c₂ ∨
              tolAction U x ∈ tolerantBottom c₂ := by
            by_contra hnot
            exact hxCurb ((tolerantRegions_partition hc₂0 hc₂1 (tolAction U x)).2 hnot)
          have hyes_iff : x ∈ tolerantYesSet r c₂ τ (U, g, P) ↔ P ℓ = false := by
            simp [mem_tolerantYesSet_iff, hxSh, hxBody, huniq, hxCurb]
          have hno_iff : x ∈ tolerantNoSet r c₂ τ (U, g, P') ↔
              (P' ℓ = true ∧ tolAction U x ∉ tolerantMiddle c₂) ∨
                (P' ℓ = false ∧ tolAction U x ∈ tolerantMiddle c₂) := by
            simp [mem_tolerantNoSet_iff, hxSh, hxBody, huniq, hxCurb]
          rw [hyes_iff, hno_iff]
          rcases hreg with hTop | hMid | hBot
          · have hflip_true : flips ℓ = true :=
              decide_eq_true ⟨x, hxQ, hxSh, hxℓ, Or.inl hTop⟩
            have hnMid : tolAction U x ∉ tolerantMiddle c₂ := by
              simp only [mem_tolerantTop_iff, mem_tolerantMiddle_iff] at hTop ⊢
              intro ⟨hm1, _⟩; linarith
            have hP' : P' ℓ = !(P ℓ) := by simp [P', hflip_true]
            rw [hP']; cases P ℓ <;> simp [hnMid]
          · have hflip_false : flips ℓ = false := by
              rw [decide_eq_false_iff_not]
              rintro ⟨y, hyQ, hySh, hyℓ, hyTB⟩
              apply hnotBad
              refine ⟨x, hxQ, y, hyQ, hxSh, hySh, ⟨ℓ, flapSupport_eq_singleton_iff.2 hxℓ,
                flapSupport_eq_singleton_iff.2 hyℓ⟩, ?_⟩
              exact Or.inr (Or.inl ⟨hMid, hyTB⟩)
            have hP' : P' ℓ = P ℓ := by simp [P', hflip_false]
            rw [hP']; cases P ℓ <;> simp [hMid]
          · have hflip_true : flips ℓ = true :=
              decide_eq_true ⟨x, hxQ, hxSh, hxℓ, Or.inr hBot⟩
            have hnMid : tolAction U x ∉ tolerantMiddle c₂ := by
              simp only [mem_tolerantBottom_iff, mem_tolerantMiddle_iff] at hBot ⊢
              rw [hsym1]
              rw [hsym2] at hBot
              intro ⟨_, hm2⟩; linarith
            have hP' : P' ℓ = !(P ℓ) := by simp [P', hflip_true]
            rw [hP']; cases P ℓ <;> simp [hnMid]
      · push Not at hexU
        simp [mem_tolerantYesSet_iff, mem_tolerantNoSet_iff, hxSh, hxBody, hexU]
  · simp [mem_tolerantYesSet_iff, mem_tolerantNoSet_iff, hxSh]

private theorem measurable_decide_pred {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Prop}
    (hP : MeasurableSet {ω | P ω}) (d : ∀ ω, Decidable (P ω)) :
    Measurable fun ω ↦ @decide (P ω) (d ω) := by
  classical
  have heq : (fun ω ↦ @decide (P ω) (d ω)) = fun ω ↦ if P ω then true else false :=
    funext fun ω ↦ by
      cases d ω with
      | isTrue h => simp [h]
      | isFalse h => simp [h]
  rw [heq]
  exact Measurable.ite hP measurable_const measurable_const

private theorem probReal_union_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A B : Set Ω) :
    μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top μ A, measure_ne_top μ B⟩) (measure_union_le A B)

private theorem probReal_union_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A B : Set Ω} (hd : Disjoint A B) (hB : MeasurableSet B) :
    μ.real (A ∪ B) = μ.real A + μ.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def, measure_union hd hB,
    ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)]

private theorem probReal_biUnion_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {s : Finset ι} {f : ι → Set Ω}
    (hd : (s : Set ι).PairwiseDisjoint f) (hm : ∀ b ∈ s, MeasurableSet (f b)) :
    μ.real (⋃ b ∈ s, f b) = ∑ b ∈ s, μ.real (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hdisj : Disjoint (f a) (⋃ b ∈ s, f b) :=
        Set.disjoint_iUnion₂_right.2 fun b hb ↦
          hd (Finset.mem_coe.2 (Finset.mem_insert_self a s))
            (Finset.mem_coe.2 (Finset.mem_insert_of_mem hb))
            (fun heq ↦ ha (heq ▸ hb))
      have hm_rest : MeasurableSet (⋃ b ∈ s, f b) :=
        Finset.measurableSet_biUnion s fun b hb ↦ hm b (Finset.mem_insert_of_mem hb)
      rw [Finset.set_biUnion_insert, probReal_union_eq μ hdisj hm_rest, Finset.sum_insert ha,
        ih (hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
          (fun b hb ↦ hm b (Finset.mem_insert_of_mem hb))]

private theorem bad_only_way_abstract {n N q : ℕ}
    {B : Set (OrthogonalGroup (n + 1) × (Fin N → Euc n))} (hBm0 : MeasurableSet B)
    {KY KN : TolerantSample n N → Set (Euc (n + 1))}
    (hKY : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ KY p.1})
    (hKN : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ KN p.1})
    (A₀ : DetNonAdaptiveAlg (n + 1) q)
    (hflip : ∀ {U : OrthogonalGroup (n + 1)} {g : Fin N → Euc n}, (U, g) ∉ B →
      ∃ flips : Fin N → Bool, ∀ P : Fin N → Bool, ∀ j : Fin q,
        (A₀.queries j ∈ KY (U, g, P) ↔
          A₀.queries j ∈ KN (U, g, fun ℓ ↦ xor (flips ℓ) (P ℓ))))
    (resp : Fin q → Bool) :
    (tolerantMeasure n N).real
        {ω | (ω.1, ω.2.1) ∉ B ∧
          (fun j : Fin q ↦ @decide (A₀.queries j ∈ KY ω) (Classical.propDecidable _)) = resp} =
      (tolerantMeasure n N).real
        {ω | (ω.1, ω.2.1) ∉ B ∧
          (fun j : Fin q ↦ @decide (A₀.queries j ∈ KN ω) (Classical.propDecidable _)) = resp} := by
  classical
  let assoc : TolerantSample n N ≃ᵐ
      (OrthogonalGroup (n + 1) × (Fin N → Euc n)) × (Fin N → Bool) :=
    (MeasurableEquiv.prodAssoc).symm
  have hmp_assoc : MeasurePreserving assoc (tolerantMeasure n N)
      (((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).prod (fairCoinMeasure N)) :=
    (measurePreserving_prodAssoc (haarOrthogonal (n + 1)) (nazarovDraw n N)
      (fairCoinMeasure N)).symm
  let SY : Set (((OrthogonalGroup (n + 1) × (Fin N → Euc n)) × (Fin N → Bool))) :=
    {p | p.1 ∉ B ∧ (fun j : Fin q ↦ decide (A₀.queries j ∈ KY (p.1.1, p.1.2, p.2))) = resp}
  let SN : Set (((OrthogonalGroup (n + 1) × (Fin N → Euc n)) × (Fin N → Bool))) :=
    {p | p.1 ∉ B ∧ (fun j : Fin q ↦ decide (A₀.queries j ∈ KN (p.1.1, p.1.2, p.2))) = resp}
  have hm_viewY : Measurable fun p :
      ((OrthogonalGroup (n + 1) × (Fin N → Euc n)) × (Fin N → Bool)) ↦
      fun j : Fin q ↦ decide (A₀.queries j ∈ KY (p.1.1, p.1.2, p.2)) := by
    refine Measurable.of_eval fun j ↦ ?_
    have hm_mem : MeasurableSet
        {p : ((OrthogonalGroup (n + 1) × (Fin N → Euc n)) × (Fin N → Bool)) |
          A₀.queries j ∈ KY (p.1.1, p.1.2, p.2)} :=
      hKY.preimage ((assoc.symm.measurable).prodMk measurable_const)
    exact measurable_decide_pred hm_mem _
  have hm_viewN : Measurable fun p :
      ((OrthogonalGroup (n + 1) × (Fin N → Euc n)) × (Fin N → Bool)) ↦
      fun j : Fin q ↦ decide (A₀.queries j ∈ KN (p.1.1, p.1.2, p.2)) := by
    refine Measurable.of_eval fun j ↦ ?_
    have hm_mem : MeasurableSet
        {p : ((OrthogonalGroup (n + 1) × (Fin N → Euc n)) × (Fin N → Bool)) |
          A₀.queries j ∈ KN (p.1.1, p.1.2, p.2)} :=
      hKN.preimage ((assoc.symm.measurable).prodMk measurable_const)
    exact measurable_decide_pred hm_mem _
  have hSYm : MeasurableSet SY :=
    (hBm0.compl.preimage measurable_fst).inter (hm_viewY (measurableSet_singleton resp))
  have hSNm : MeasurableSet SN :=
    (hBm0.compl.preimage measurable_fst).inter (hm_viewN (measurableSet_singleton resp))
  have h1 : (tolerantMeasure n N).real
      {ω | (ω.1, ω.2.1) ∉ B ∧ (fun j ↦ decide (A₀.queries j ∈ KY ω)) = resp} =
      (((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).prod (fairCoinMeasure N)).real SY := by
    rw [← hmp_assoc.measureReal_preimage hSYm.nullMeasurableSet]
    rfl
  have h2 : (tolerantMeasure n N).real
      {ω | (ω.1, ω.2.1) ∉ B ∧ (fun j ↦ decide (A₀.queries j ∈ KN ω)) = resp} =
      (((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).prod (fairCoinMeasure N)).real SN := by
    rw [← hmp_assoc.measureReal_preimage hSNm.nullMeasurableSet]
    rfl
  rw [h1, h2, measureReal_def, measureReal_def, Measure.prod_apply hSYm, Measure.prod_apply hSNm]
  congr 1
  refine lintegral_congr fun Ug ↦ ?_
  by_cases hB : Ug ∈ B
  · have heY : {P : Fin N → Bool | (Ug, P) ∈ SY} = ∅ :=
      Set.ext fun P ↦ ⟨fun h ↦ h.1 hB, False.elim⟩
    have heN : {P : Fin N → Bool | (Ug, P) ∈ SN} = ∅ :=
      Set.ext fun P ↦ ⟨fun h ↦ h.1 hB, False.elim⟩
    change fairCoinMeasure N {P | (Ug, P) ∈ SY} = fairCoinMeasure N {P | (Ug, P) ∈ SN}
    rw [heY, heN]
  · obtain ⟨flips, hflips⟩ := hflip (U := Ug.1) (g := Ug.2) hB
    have hmp_xor := measurePreserving_xor_fairCoinMeasure flips
    let TY : Set (Fin N → Bool) :=
      {P | (fun j : Fin q ↦ decide (A₀.queries j ∈ KY (Ug.1, Ug.2, P))) = resp}
    let TN : Set (Fin N → Bool) :=
      {P | (fun j : Fin q ↦ decide (A₀.queries j ∈ KN (Ug.1, Ug.2, P))) = resp}
    have hTN_disc : MeasurableSet TN := Set.Countable.measurableSet (Set.to_countable _)
    have hpre_xor : (fun P : Fin N → Bool ↦ fun ℓ ↦ xor (flips ℓ) (P ℓ)) ⁻¹' TN = TY := by
      ext P
      simp only [Set.mem_preimage, TN, TY, mem_ofPred_eq]
      have heq_fn : (fun j : Fin q ↦
          decide (A₀.queries j ∈ KN (Ug.1, Ug.2, fun ℓ ↦ xor (flips ℓ) (P ℓ)))) =
          fun j : Fin q ↦ decide (A₀.queries j ∈ KY (Ug.1, Ug.2, P)) :=
        funext fun j ↦ decide_eq_decide.2 (hflips P j).symm
      rw [heq_fn]
    have hsliceY : {P | (Ug, P) ∈ SY} = TY :=
      Set.ext fun P ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hB, h⟩⟩
    have hsliceN : {P | (Ug, P) ∈ SN} = TN :=
      Set.ext fun P ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hB, h⟩⟩
    change fairCoinMeasure N {P | (Ug, P) ∈ SY} = fairCoinMeasure N {P | (Ug, P) ∈ SN}
    rw [hsliceY, hsliceN, ← hpre_xor, hmp_xor.measure_preimage hTN_disc.nullMeasurableSet]

private theorem accept_diff_abstract {n N q : ℕ}
    {B : Set (OrthogonalGroup (n + 1) × (Fin N → Euc n))} (hBm0 : MeasurableSet B)
    {KY KN : TolerantSample n N → Set (Euc (n + 1))}
    (hKY : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ KY p.1})
    (hKN : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ KN p.1})
    (A₀ : DetNonAdaptiveAlg (n + 1) q)
    (heq_resp : ∀ resp : Fin q → Bool,
      (tolerantMeasure n N).real
          {ω | (ω.1, ω.2.1) ∉ B ∧
            (fun j : Fin q ↦ @decide (A₀.queries j ∈ KY ω) (Classical.propDecidable _)) = resp} =
        (tolerantMeasure n N).real
          {ω | (ω.1, ω.2.1) ∉ B ∧
            (fun j : Fin q ↦ @decide (A₀.queries j ∈ KN ω) (Classical.propDecidable _)) = resp}) :
    (tolerantMeasure n N).real {ω | A₀.evalSet (KY ω) = true} -
        (tolerantMeasure n N).real {ω | A₀.evalSet (KN ω) = true} ≤
      ((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).real B := by
  classical
  let Bset : Set (TolerantSample n N) := {ω | (ω.1, ω.2.1) ∈ B}
  have hBm : MeasurableSet Bset :=
    hBm0.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hB_prob : (tolerantMeasure n N).real Bset =
      ((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).real B := by
    let assoc : TolerantSample n N ≃ᵐ
        (OrthogonalGroup (n + 1) × (Fin N → Euc n)) × (Fin N → Bool) :=
      (MeasurableEquiv.prodAssoc).symm
    have hmp : MeasurePreserving assoc (tolerantMeasure n N)
        (((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).prod (fairCoinMeasure N)) :=
      (measurePreserving_prodAssoc (haarOrthogonal (n + 1)) (nazarovDraw n N)
        (fairCoinMeasure N)).symm
    have hpre : Bset = assoc ⁻¹' (B ×ˢ Set.univ) :=
      Set.ext fun ω ↦ ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    rw [hpre, hmp.measureReal_preimage (hBm0.prod MeasurableSet.univ).nullMeasurableSet,
      measureReal_prod_prod, probReal_univ, mul_one]
  have hsubY : {ω : TolerantSample n N | A₀.evalSet (KY ω) = true} ⊆
      Bset ∪ {ω | (ω.1, ω.2.1) ∉ B ∧ A₀.evalSet (KY ω) = true} := fun ω hω ↦ by
    by_cases hB : (ω.1, ω.2.1) ∈ B
    · exact Or.inl hB
    · exact Or.inr ⟨hB, hω⟩
  have hsubN : {ω : TolerantSample n N | (ω.1, ω.2.1) ∉ B ∧ A₀.evalSet (KN ω) = true} ⊆
      {ω | A₀.evalSet (KN ω) = true} := fun _ h ↦ h.2
  let AccResp : Finset (Fin q → Bool) := Finset.univ.filter fun resp ↦ A₀.decideOut resp = true
  have hpartY : {ω : TolerantSample n N | (ω.1, ω.2.1) ∉ B ∧ A₀.evalSet (KY ω) = true} =
      ⋃ resp ∈ AccResp, {ω | (ω.1, ω.2.1) ∉ B ∧
        (fun j ↦ decide (A₀.queries j ∈ KY ω)) = resp} := by
    ext ω
    simp [AccResp, DetNonAdaptiveAlg.evalSet_eq]
  have hpartN : {ω : TolerantSample n N | (ω.1, ω.2.1) ∉ B ∧ A₀.evalSet (KN ω) = true} =
      ⋃ resp ∈ AccResp, {ω | (ω.1, ω.2.1) ∉ B ∧
        (fun j ↦ decide (A₀.queries j ∈ KN ω)) = resp} := by
    ext ω
    simp [AccResp, DetNonAdaptiveAlg.evalSet_eq]
  have hdisjY : (AccResp : Set (Fin q → Bool)).PairwiseDisjoint
      (fun resp ↦ {ω : TolerantSample n N | (ω.1, ω.2.1) ∉ B ∧
        (fun j ↦ decide (A₀.queries j ∈ KY ω)) = resp}) :=
    fun r1 _ r2 _ hne ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hdisjN : (AccResp : Set (Fin q → Bool)).PairwiseDisjoint
      (fun resp ↦ {ω : TolerantSample n N | (ω.1, ω.2.1) ∉ B ∧
        (fun j ↦ decide (A₀.queries j ∈ KN ω)) = resp}) :=
    fun r1 _ r2 _ hne ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hmY : ∀ resp : Fin q → Bool, MeasurableSet
      {ω : TolerantSample n N | (ω.1, ω.2.1) ∉ B ∧
        (fun j ↦ decide (A₀.queries j ∈ KY ω)) = resp} := fun resp ↦ by
    refine hBm.compl.inter ((Measurable.of_eval fun j ↦ ?_) (measurableSet_singleton resp))
    have hm_mem : MeasurableSet {ω : TolerantSample n N | A₀.queries j ∈ KY ω} :=
      hKY.preimage (measurable_id.prodMk measurable_const)
    exact measurable_decide_pred hm_mem _
  have hmN : ∀ resp : Fin q → Bool, MeasurableSet
      {ω : TolerantSample n N | (ω.1, ω.2.1) ∉ B ∧
        (fun j ↦ decide (A₀.queries j ∈ KN ω)) = resp} := fun resp ↦ by
    refine hBm.compl.inter ((Measurable.of_eval fun j ↦ ?_) (measurableSet_singleton resp))
    have hm_mem : MeasurableSet {ω : TolerantSample n N | A₀.queries j ∈ KN ω} :=
      hKN.preimage (measurable_id.prodMk measurable_const)
    exact measurable_decide_pred hm_mem _
  have heq_good : (tolerantMeasure n N).real
      {ω | (ω.1, ω.2.1) ∉ B ∧ A₀.evalSet (KY ω) = true} =
      (tolerantMeasure n N).real
        {ω | (ω.1, ω.2.1) ∉ B ∧ A₀.evalSet (KN ω) = true} := by
    rw [hpartY, hpartN, probReal_biUnion_finset (tolerantMeasure n N) hdisjY fun r1 _ ↦ hmY r1,
      probReal_biUnion_finset (tolerantMeasure n N) hdisjN fun r1 _ ↦ hmN r1]
    exact Finset.sum_congr rfl fun resp _ ↦ heq_resp resp
  have hubY := (measureReal_mono hsubY (measure_ne_top (tolerantMeasure n N) _)).trans
    (probReal_union_le (tolerantMeasure n N) _ _)
  have hlbN := measureReal_mono hsubN (measure_ne_top (tolerantMeasure n N) _)
  linarith [hB_prob, heq_good]

/-- **Lemma 24 (`lemma:bad-is-the-only-way-to-distinguish`,
`anindya-indistinguishability.tex:56-74`)**:
for any deterministic $q$-query non-adaptive algorithm $\mathcal{A}_0$, the joint event of
$\overline{\mathrm{Bad}}$ and any fixed query-answer view `resp : Fin q → Bool` has identical
probability under $\mathcal{D}_{\mathrm{yes}}$ and $\mathcal{D}_{\mathrm{no}}$. -/
theorem bad_is_the_only_way_to_distinguish {n N q : ℕ} (r : ℝ) {c₂ τ : ℝ} (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (A₀ : DetNonAdaptiveAlg (n + 1) q) (resp : Fin q → Bool) :
    (tolerantMeasure n N).real
        {ω | (ω.1, ω.2.1) ∉ tolerantBad (N := N) r c₂ τ (Finset.univ.image A₀.queries) ∧
          (fun j : Fin q ↦
            @decide (A₀.queries j ∈ tolerantYesSet r c₂ τ ω)
              (Classical.propDecidable _)) = resp} =
      (tolerantMeasure n N).real
        {ω | (ω.1, ω.2.1) ∉ tolerantBad (N := N) r c₂ τ (Finset.univ.image A₀.queries) ∧
          (fun j : Fin q ↦
            @decide (A₀.queries j ∈ tolerantNoSet r c₂ τ ω)
              (Classical.propDecidable _)) = resp} :=
  bad_only_way_abstract (measurableSet_tolerantBad r c₂ τ _)
    (measurableSet_uncurry_tolerantYesSet n N r c₂ τ)
    (measurableSet_uncurry_tolerantNoSet n N r c₂ τ) A₀
    (fun hB ↦ by
      obtain ⟨flips, hflips⟩ := mem_tolerantYesSet_iff_mem_tolerantNoSet_xor r hc₂0 hc₂1 hB
      exact ⟨flips, fun P j ↦ hflips P (A₀.queries j)
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
    resp

/-- Direct acceptance-gap corollary of **Lemma 24** (`eq:goal`,
`anindya-indistinguishability.tex:33-35, 43-46`): any deterministic $q$-query non-adaptive
algorithm $\mathcal{A}_0$ satisfies
$\Pr_{\mathcal{D}_{\mathrm{yes}}}[\mathcal{A}_0\text{ accepts}] -
\Pr_{\mathcal{D}_{\mathrm{no}}}[\mathcal{A}_0\text{ accepts}] \le \Pr[\mathrm{Bad}]$. -/
theorem accept_diff_le_prob_tolerantBad {n N q : ℕ} (r : ℝ) {c₂ τ : ℝ} (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (A₀ : DetNonAdaptiveAlg (n + 1) q) :
    (tolerantMeasure n N).real {ω | A₀.evalSet (tolerantYesSet r c₂ τ ω) = true} -
        (tolerantMeasure n N).real {ω | A₀.evalSet (tolerantNoSet r c₂ τ ω) = true} ≤
      ((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).real
        (tolerantBad (N := N) r c₂ τ (Finset.univ.image A₀.queries)) :=
  accept_diff_abstract (measurableSet_tolerantBad r c₂ τ _)
    (measurableSet_uncurry_tolerantYesSet n N r c₂ τ)
    (measurableSet_uncurry_tolerantNoSet n N r c₂ τ) A₀
    (bad_is_the_only_way_to_distinguish (N := N) (τ := τ) r hc₂0 hc₂1 A₀)

/-! ### Lemma 26 (`lem:xyfar`), Claim 28 (`clm:goodxy`), and Lemma 27 (`lem:xynear`) -/

/-- **Lemma 26 (`lem:xyfar`, `anindya-indistinguishability.tex:112-129`)**:
for $n \ge 1$, $0 < c_2 < 1/2$, $c_3 > 0$, and $c \le \frac{\rho(c_2)}{4\sqrt{c_3 + 1}}$, whenever
$\|x - y\| \le c n^{3/8}$ we have $\Pr[\diamond] \le 2^{-4 c_3 n^{1/4}}$. -/
theorem tolerant_lem_xyfar {n : ℕ} (hn : 1 ≤ n) {c₂ c₃ c : ℝ} (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (hc₃ : 0 < c₃)
    (hc : c ≤ tolerantGapWidth c₂ / (4 * √(c₃ + 1))) {x y : Euc (n + 1)}
    (hxy : ‖x - y‖ ≤ c * (n : ℝ) ^ (3 / 8 : ℝ)) :
    (haarOrthogonal (n + 1)).real (tolerantDiamond c₂ x y) ≤
      (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hgap_pos : 0 < tolerantGapWidth c₂ := (tolerantQuantile_order hc₂0 hc₂1).2.2.2.2
  set z := x - y
  rcases eq_or_ne z 0 with hz0 | hz_ne
  · have hemp : tolerantDiamond c₂ x y = ∅ := by
      ext U
      simp only [tolerantDiamond, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have h0 : tolAction U x - tolAction U y = 0 := by
        rw [← map_sub, show x - y = z from rfl, hz0, map_zero]
      rw [h0, abs_zero]; exact hgap_pos
    rw [hemp, measureReal_empty]; positivity
  · have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc_pos : 0 < c := by
      have hrp : 0 < (n : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle hrp.le]
    let e_last : sphere (0 : Euc (n + 1)) 1 := ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
    let v₀ : Euc (n + 1) := ‖z‖⁻¹ • z
    have hv₀ : ‖v₀‖ = 1 := by simp [v₀, norm_smul, hnz.ne']
    set ε : ℝ := tolerantGapWidth c₂ / ‖z‖
    have hε_pos : 0 < ε := div_pos hgap_pos hnz
    have hmap_eq : (haarOrthogonal (n + 1)).real (tolerantDiamond c₂ x y) =
        (TauCeti.Probability.uniformSphereMeasure (Euc (n + 1))).real
          {u : sphere (0 : Euc (n + 1)) 1 | ε ≤ |⟪v₀, (u : Euc (n + 1))⟫|} := by
      have hfm : Continuous fun U : OrthogonalGroup (n + 1) ↦
          (⟨orthAct U (e_last : Euc (n + 1)), by
            rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
              norm_eq_of_mem_sphere e_last]⟩ : sphere (0 : Euc (n + 1)) 1) :=
        Continuous.subtype_mk
          ((continuous_orthAct_uncurry (n + 1)).comp (continuous_id.prodMk continuous_const)) _
      have hSm : MeasurableSet {u : sphere (0 : Euc (n + 1)) 1 | ε ≤ |⟪v₀, (u : Euc (n + 1))⟫|} :=
        measurableSet_le measurable_const
          (continuous_abs.comp ((@continuous_inner ℝ (Euc (n + 1)) _ _ _).comp
            (continuous_const.prodMk continuous_subtype_val))).measurable
      rw [← haarOrthogonal_map_unit (Nat.succ_pos n) e_last,
        map_measureReal_apply hfm.measurable hSm]
      congr 1; ext U
      rw [Set.mem_preimage]
      dsimp only [tolerantDiamond, mem_ofPred_eq, e_last, v₀, ε]
      have hsub_act : tolAction U x - tolAction U y = ⟪tolUnitVec U, z⟫ := by
        rw [← map_sub, tolAction_eq_inner_tolUnitVec]
      rw [hsub_act, tolUnitVec_eq_orthAct, real_inner_smul_left, real_inner_comm _ z, abs_mul,
        abs_of_pos (inv_pos.2 hnz), div_eq_inv_mul]
      exact (mul_le_mul_iff_right₀ (inv_pos.2 hnz)).symm
    obtain ⟨hcap_eq, hcap_le⟩ := spherical_cap (Nat.succ_pos n) hv₀ hε_pos
    have hsph_ub : (haarOrthogonal (n + 1)).real (tolerantDiamond c₂ x y) ≤
        2 * Real.exp (-((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2) := by
      rw [hmap_eq]; linarith
    have hε_lb : 4 * √(c₃ + 1) * (n : ℝ) ^ (-3 / 8 : ℝ) ≤ ε := by
      dsimp [ε]
      have hz_ub : ‖z‖ ≤ (tolerantGapWidth c₂ / (4 * √(c₃ + 1))) * (n : ℝ) ^ (3 / 8 : ℝ) :=
        hxy.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn_pos.le _))
      rw [le_div_iff₀ hnz]
      calc 4 * √(c₃ + 1) * (n : ℝ) ^ (-3 / 8 : ℝ) * ‖z‖
          ≤ 4 * √(c₃ + 1) * (n : ℝ) ^ (-3 / 8 : ℝ) *
              ((tolerantGapWidth c₂ / (4 * √(c₃ + 1))) * (n : ℝ) ^ (3 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hz_ub (by positivity)
        _ = tolerantGapWidth c₂ * ((n : ℝ) ^ ((-3 / 8 : ℝ) + 3 / 8)) := by
            rw [Real.rpow_add hn_pos]
            have hne : 4 * √(c₃ + 1) ≠ 0 := by positivity
            field_simp
        _ = tolerantGapWidth c₂ := by norm_num
    have hε_sq : 16 * (c₃ + 1) * (n : ℝ) ^ (-3 / 4 : ℝ) ≤ ε ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hε_lb
      calc 16 * (c₃ + 1) * (n : ℝ) ^ (-3 / 4 : ℝ)
          = (4 * √(c₃ + 1)) ^ 2 * ((n : ℝ) ^ ((-3 / 8 : ℝ) + (-3 / 8 : ℝ))) := by
            rw [mul_pow, Real.sq_sqrt (by positivity),
              show ((-3 / 8 : ℝ) + (-3 / 8 : ℝ)) = (-3 / 4 : ℝ) by norm_num]
            ring
        _ = (4 * √(c₃ + 1) * (n : ℝ) ^ (-3 / 8 : ℝ)) *
              (4 * √(c₃ + 1) * (n : ℝ) ^ (-3 / 8 : ℝ)) := by
            rw [Real.rpow_add hn_pos]; ring
        _ ≤ ε ^ 2 := by simpa [sq] using hsq
    have hexp_ge : 8 * (c₃ + 1) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2 := by
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc 8 * (c₃ + 1) * (n : ℝ) ^ (1 / 4 : ℝ)
          = 8 * (c₃ + 1) * ((n : ℝ) ^ ((1 : ℝ) + (-3 / 4 : ℝ))) := by congr 1; norm_num
        _ = ((n : ℝ) * (16 * (c₃ + 1) * (n : ℝ) ^ (-3 / 4 : ℝ))) / 2 := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]; ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul hn_le hε_sq (by positivity) (by positivity)) two_pos.le
    have hn4_ge1 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow hn_ge1 (by norm_num)
    have hln2_le1 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp two_pos).2 (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have h2_le_exp8 : (2 : ℝ) ≤ Real.exp 8 := by
      calc (2 : ℝ) ≤ 1 + 8 := by norm_num
        _ ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    calc (haarOrthogonal (n + 1)).real (tolerantDiamond c₂ x y)
        ≤ 2 * Real.exp (-((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2) := hsph_ub
      _ ≤ Real.exp 8 * Real.exp (-(8 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ) + 8)) := by
          refine mul_le_mul h2_le_exp8 (Real.exp_le_exp.2 ?_)
            (Real.exp_pos _).le (Real.exp_pos _).le
          rw [neg_mul]
          nlinarith
      _ = Real.exp (-8 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log 2) := by
          apply Real.exp_le_exp.2
          have hcn_pos : 0 < c₃ * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_pos hc₃ (Real.rpow_pos_of_pos hn_pos _)
          linarith [mul_le_mul_of_nonneg_left hln2_le1 hcn_pos.le]
      _ = (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.rpow_def_of_pos two_pos]; congr 1; ring

/-- Single-vector projection helper for **Claim 28 (`clm:goodxy`)**:
for any $z \in \mathbb{R}^{n+1}$
with $\|z\| \le 4\sqrt{n}$ ($n \ge 1$), $\Pr_U[\|z_{\boldsymbol{C}}\| < \|z\| - 1] \le
2 e^{-n^{1/4} / 8}$. -/
private theorem prob_tolControl_lt_norm_sub_one_le {n : ℕ} (hn : 1 ≤ n) {z : Euc (n + 1)}
    (hz_ub : ‖z‖ ≤ 4 * √(n : ℝ)) :
    (haarOrthogonal (n + 1)).real {U | ‖tolControl U z‖ < ‖z‖ - 1} ≤
      2 * Real.exp (-(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  rcases le_or_gt ‖z‖ 1 with hz_le1 | hz_gt1
  · have hemp : {U : OrthogonalGroup (n + 1) | ‖tolControl U z‖ < ‖z‖ - 1} = ∅ := by
      ext U; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [norm_nonneg (tolControl U z)]
    rw [hemp, measureReal_empty]; positivity
  · have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_gt1; linarith
    have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set ε : ℝ := (1 / 2) * (n : ℝ) ^ (-3 / 8 : ℝ)
    have hε_pos : 0 < ε := by positivity
    have hsub : {U : OrthogonalGroup (n + 1) | ‖tolControl U z‖ < ‖z‖ - 1} ⊆
        {U | ε * ‖z‖ ≤ |tolAction U z|} := fun U hU ↦ by
      change ‖tolControl U z‖ < ‖z‖ - 1 at hU
      have hpyth := norm_sq_eq_tolControl_add_tolAction U z
      have hdiff_gt1 : 1 < ‖z‖ - ‖tolControl U z‖ := by linarith
      have hsum_gez : ‖z‖ ≤ ‖z‖ + ‖tolControl U z‖ := by linarith [norm_nonneg (tolControl U z)]
      have hact_sq_gt : ‖z‖ ≤ (tolAction U z) ^ 2 := by
        have : 1 * ‖z‖ ≤ (‖z‖ - ‖tolControl U z‖) * (‖z‖ + ‖tolControl U z‖) :=
          mul_le_mul hdiff_gt1.le hsum_gez hnz.le (by linarith)
        nlinarith
      have hεz_sq : (ε * ‖z‖) ^ 2 ≤ ‖z‖ := by
        have h1 : ε ^ 2 = (1 / 4) * (n : ℝ) ^ (-3 / 4 : ℝ) := by
          dsimp [ε]
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-3 / 8 : ℝ)) 2,
            ← Real.rpow_mul hn_pos.le]
          norm_num
        have hsqrt_eq : √(n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
        have h2 : ε ^ 2 * ‖z‖ ≤ (n : ℝ) ^ (-1 / 4 : ℝ) := by
          calc ε ^ 2 * ‖z‖ ≤ ((1 / 4) * (n : ℝ) ^ (-3 / 4 : ℝ)) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
                rw [h1, ← hsqrt_eq]; exact mul_le_mul_of_nonneg_left hz_ub (by positivity)
            _ = (n : ℝ) ^ ((-3 / 4 : ℝ) + 1 / 2) := by rw [Real.rpow_add hn_pos]; ring
            _ = (n : ℝ) ^ (-1 / 4 : ℝ) := by norm_num
        have h3 : (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
        calc (ε * ‖z‖) ^ 2 = (ε ^ 2 * ‖z‖) * ‖z‖ := by ring
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (h2.trans h3) hnz.le
          _ = ‖z‖ := one_mul _
      exact (sq_le_sq₀ (mul_nonneg hε_pos.le hnz.le) (abs_nonneg _)).1 (by rw [sq_abs]; linarith)
    let e_last : sphere (0 : Euc (n + 1)) 1 := ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
    let v₀ : Euc (n + 1) := ‖z‖⁻¹ • z
    have hv₀ : ‖v₀‖ = 1 := by simp [v₀, norm_smul, hnz.ne']
    have hmap_eq : (haarOrthogonal (n + 1)).real {U | ε * ‖z‖ ≤ |tolAction U z|} =
        (TauCeti.Probability.uniformSphereMeasure (Euc (n + 1))).real
          {u : sphere (0 : Euc (n + 1)) 1 | ε ≤ |⟪v₀, (u : Euc (n + 1))⟫|} := by
      have hfm : Continuous fun U : OrthogonalGroup (n + 1) ↦
          (⟨orthAct U (e_last : Euc (n + 1)), by
            rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
              norm_eq_of_mem_sphere e_last]⟩ : sphere (0 : Euc (n + 1)) 1) :=
        Continuous.subtype_mk
          ((continuous_orthAct_uncurry (n + 1)).comp (continuous_id.prodMk continuous_const)) _
      have hSm : MeasurableSet {u : sphere (0 : Euc (n + 1)) 1 | ε ≤ |⟪v₀, (u : Euc (n + 1))⟫|} :=
        measurableSet_le measurable_const
          (continuous_abs.comp ((@continuous_inner ℝ (Euc (n + 1)) _ _ _).comp
            (continuous_const.prodMk continuous_subtype_val))).measurable
      rw [← haarOrthogonal_map_unit (Nat.succ_pos n) e_last,
        map_measureReal_apply hfm.measurable hSm]
      congr 1; ext U
      rw [Set.mem_preimage]
      dsimp only [mem_ofPred_eq, e_last, v₀]
      rw [tolAction_eq_inner_tolUnitVec, tolUnitVec_eq_orthAct, real_inner_smul_left,
        real_inner_comm _ z, abs_mul, abs_of_pos (inv_pos.2 hnz), le_inv_mul_iff₀ hnz, mul_comm]
    obtain ⟨hcap_eq, hcap_le⟩ := spherical_cap (Nat.succ_pos n) hv₀ hε_pos
    refine (measureReal_mono hsub).trans ?_
    rw [hmap_eq]
    have hexp_ge : (1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2 := by
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1 : ε ^ 2 = (1 / 4) * (n : ℝ) ^ (-3 / 4 : ℝ) := by
        dsimp [ε]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-3 / 8 : ℝ)) 2,
          ← Real.rpow_mul hn_pos.le]
        norm_num
      calc (1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ)
          = (1 / 8) * ((n : ℝ) ^ ((1 : ℝ) + (-3 / 4 : ℝ))) := by congr 1; norm_num
        _ = ((n : ℝ) * ((1 / 4) * (n : ℝ) ^ (-3 / 4 : ℝ))) / 2 := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]; ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2 := by
            rw [← h1]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hn_le (sq_nonneg _)) two_pos.le
    have hmon := Real.exp_le_exp.2 (by linarith :
      -((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2 ≤ -(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ))
    linarith

/-- **Claim 28 (`clm:goodxy`, `anindya-indistinguishability.tex:161-191`)**:
for $n \ge 4$, $\sqrt{n + 1} \ge 4\sqrt{2\ln(2/\tau)}$, and $x, y \in \mathrm{Shell}_{n+1}$ with
$\|x - y\| > c n^{3/8}$, with probability at least $1 - 6 e^{-n^{1/4}/8}$ over $U \sim
\mathrm{haarOrthogonal}(n + 1)$ we have $\|x_{\boldsymbol{C}}\| \ge \|x\| - 1$,
$\|y_{\boldsymbol{C}}\| \ge \|y\| - 1$, and $\|(x - y)_{\boldsymbol{C}}\| \ge c n^{3/8} - 1$. -/
theorem tolerant_clm_goodxy {n : ℕ} (hn : 4 ≤ n) {τ c : ℝ}
    (hsh_cond : 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ))
    {x y : Euc (n + 1)} (hx : x ∈ tolerantShell n τ) (hy : y ∈ tolerantShell n τ)
    (hxy : c * (n : ℝ) ^ (3 / 8 : ℝ) < ‖x - y‖) :
    1 - 6 * Real.exp (-(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
      (haarOrthogonal (n + 1)).real
        {U | ‖x‖ - 1 ≤ ‖tolControl U x‖ ∧ ‖y‖ - 1 ≤ ‖tolControl U y‖ ∧
          c * (n : ℝ) ^ (3 / 8 : ℝ) - 1 ≤ ‖tolControl U (x - y)‖} := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hnorm_sh : ∀ {w : Euc (n + 1)}, w ∈ tolerantShell n τ → ‖w‖ ≤ 2 * √(n : ℝ) :=
    fun {w} hw ↦ by
      have hw_ub := hw.2
      have hs : √(2 * Real.log (2 / τ)) ≤ (1 / 4) * √((n + 1 : ℕ) : ℝ) := by linarith
      have hsn1 : √((n + 1 : ℕ) : ℝ) ≤ (3 / 2) * √(n : ℝ) := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast; linarith
      linarith [Real.sqrt_nonneg (n : ℝ)]
  have hx_ub : ‖x‖ ≤ 4 * √(n : ℝ) := (hnorm_sh hx).trans (by linarith [Real.sqrt_nonneg (n : ℝ)])
  have hy_ub : ‖y‖ ≤ 4 * √(n : ℝ) := (hnorm_sh hy).trans (by linarith [Real.sqrt_nonneg (n : ℝ)])
  have hxy_ub : ‖x - y‖ ≤ 4 * √(n : ℝ) :=
    (norm_sub_le x y).trans (by linarith [hnorm_sh hx, hnorm_sh hy])
  let Good : Set (OrthogonalGroup (n + 1)) :=
    {U | ‖x‖ - 1 ≤ ‖tolControl U x‖ ∧ ‖y‖ - 1 ≤ ‖tolControl U y‖ ∧
      c * (n : ℝ) ^ (3 / 8 : ℝ) - 1 ≤ ‖tolControl U (x - y)‖}
  have hmC : ∀ z : Euc (n + 1), Measurable fun U : OrthogonalGroup (n + 1) ↦ ‖tolControl U z‖ :=
    fun z ↦ (continuous_norm.comp
      ((continuous_tolControl_uncurry n).comp (continuous_id.prodMk continuous_const))).measurable
  have hGoodm : MeasurableSet Good :=
    (measurableSet_le (f := fun _ ↦ ‖x‖ - 1) measurable_const (hmC x)).inter
      ((measurableSet_le (f := fun _ ↦ ‖y‖ - 1) measurable_const (hmC y)).inter
        (measurableSet_le (f := fun _ ↦ c * (n : ℝ) ^ (3 / 8 : ℝ) - 1)
          measurable_const (hmC (x - y))))
  have hcompl_sub : Goodᶜ ⊆
      {U | ‖tolControl U x‖ < ‖x‖ - 1} ∪
        {U | ‖tolControl U y‖ < ‖y‖ - 1} ∪
        {U | ‖tolControl U (x - y)‖ < ‖x - y‖ - 1} := fun U hU ↦ by
    simp only [Good, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hU
    rcases hU with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (show ‖tolControl U (x - y)‖ < ‖x - y‖ - 1 by linarith)
  have hb1 := prob_tolControl_lt_norm_sub_one_le hn1 hx_ub
  have hb2 := prob_tolControl_lt_norm_sub_one_le hn1 hy_ub
  have hb3 := prob_tolControl_lt_norm_sub_one_le hn1 hxy_ub
  have hcompl_ub : (haarOrthogonal (n + 1)).real Goodᶜ ≤
      6 * Real.exp (-(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    have hu1 := probReal_union_le (haarOrthogonal (n + 1))
      ({U | ‖tolControl U x‖ < ‖x‖ - 1} ∪ {U | ‖tolControl U y‖ < ‖y‖ - 1})
      {U | ‖tolControl U (x - y)‖ < ‖x - y‖ - 1}
    have hu2 := probReal_union_le (haarOrthogonal (n + 1))
      {U | ‖tolControl U x‖ < ‖x‖ - 1} {U | ‖tolControl U y‖ < ‖y‖ - 1}
    have hmon := measureReal_mono hcompl_sub (measure_ne_top (haarOrthogonal (n + 1)) _)
    linarith
  change 1 - 6 * Real.exp (-(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
    (haarOrthogonal (n + 1)).real Good
  rw [← compl_compl Good, probReal_compl_eq_one_sub hGoodm.compl]
  linarith

end Papers.arxiv_2410_17958
