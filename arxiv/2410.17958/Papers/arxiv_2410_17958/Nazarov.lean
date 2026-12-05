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

public import CslibFrontier.Foundations.Probability.Gaussian.Quantile
public import Papers.arxiv_2410_17958.Prelims

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Section 3 (Part 1): Nazarov's Body, Radius Asymptotics, and Dog-Ear Bounds

This module formalizes Nazarov's randomized convex body construction $\mathrm{Naz}(r, N)$ on
$\mathbb{R}^n$ and Lemmas 7, 8, and 11 of Section 3 (`sections/nazarov.tex`) of `arXiv:2410.17958`:

* **Definition 7 (`def:nazarov-body`, `nazarov.tex:9-52`)**: `nazarovDraw`, `nazarovHalfspace`,
  `nazarovBody`, `nazarovFlap`, `nazarovFlapInter`, `nazarovHighDegreeFlaps`, `nazarovUniqueFlap`,
  and `nazarovUniqueUnion`, together with exact pointwise membership probabilities
  (`prob_mem_nazarovHalfspace`, `prob_mem_nazarovBody`, `prob_mem_nazarovUniqueFlap`,
  `prob_mem_nazarovUniqueUnion`).
* **Choice of $r$ (`eq:r-condition`, `nazarov.tex:114-116`) & Lemma 7 (`lemma:r-N-relationship`,
  `nazarov.tex:119-124`)**: `nazarovRadius`, non-asymptotic bounds `nazarovRadius_le` and
  `nazarovRadius_sq_lower`, and asymptotic equivalence `nazarovRadius_asymptotic`.
* **Lemma 8 (`lemma:small-vol-high-degree`, `nazarov.tex:161-165`)**:
  `prob_mem_nazarovHighDegreeFlaps_le`.
* **Lemma 11 (`lemma:flaps-vs-dog-ears`, `nazarov.tex:321-327`)**: `flaps_vs_dog_ears`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Definition 7 (`def:nazarov-body`, `nazarov.tex:9-52`) -/

/-- Product Gaussian law on $(\mathbb{R}^n)^N$ sampling independent $\boldsymbol{g}^1, \dots,
\boldsymbol{g}^N \sim N(0, I_n)$ (`def:nazarov-body`, `nazarov.tex:13`). -/
@[expose]
noncomputable def nazarovDraw (n N : ℕ) : Measure (Fin N → Euc n) :=
  Measure.pi fun _ : Fin N ↦ gaussianMeasure n

theorem nazarovDraw_eq_pi (n N : ℕ) :
    nazarovDraw n N = Measure.pi fun _ : Fin N ↦ gaussianMeasure n :=
  rfl

instance isProbabilityMeasure_nazarovDraw (n N : ℕ) :
    IsProbabilityMeasure (nazarovDraw n N) := by
  dsimp [nazarovDraw]
  infer_instance

/-- Halfspace $\boldsymbol{H}_i := \{x \in \mathbb{R}^n : \langle x, g \rangle \le r\}$
(`eq:boldH`, `nazarov.tex:14-16`). -/
@[expose]
def nazarovHalfspace {n : ℕ} (r : ℝ) (g : Euc n) : Set (Euc n) :=
  {x | ⟪x, g⟫ ≤ r}

theorem mem_nazarovHalfspace_iff {n : ℕ} {r : ℝ} {g x : Euc n} :
    x ∈ nazarovHalfspace r g ↔ ⟪x, g⟫ ≤ r :=
  Iff.rfl

/-- Nazarov's body $\boldsymbol{B} := \mathrm{Ball}(\sqrt{n}) \cap \bigcap_{i=1}^N \boldsymbol{H}_i$
(`def:nazarov-body`, `nazarov.tex:18-20`). -/
@[expose]
noncomputable def nazarovBody {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) : Set (Euc n) :=
  closedBall 0 √(n : ℝ) ∩ ⋂ i : Fin N, nazarovHalfspace r (g i)

theorem mem_nazarovBody_iff {n N : ℕ} {r : ℝ} {g : Fin N → Euc n} {x : Euc n} :
    x ∈ nazarovBody r g ↔ ‖x‖ ≤ √(n : ℝ) ∧ ∀ i : Fin N, ⟪x, g i⟫ ≤ r := by
  simp [nazarovBody, nazarovHalfspace]

theorem convex_nazarovHalfspace {n : ℕ} (r : ℝ) (g : Euc n) :
    Convex ℝ (nazarovHalfspace r g) := by
  intro x hx y hy a b ha hb hab
  change ⟪a • x + b • y, g⟫ ≤ r
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change ⟪x, g⟫ ≤ r at hx
  change ⟪y, g⟫ ≤ r at hy
  calc a * ⟪x, g⟫ + b * ⟪y, g⟫
      ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * r := (add_mul a b r).symm
    _ = r := by rw [hab, one_mul]

theorem convex_nazarovBody {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) :
    Convex ℝ (nazarovBody r g) :=
  (convex_closedBall 0 √(n : ℝ)).inter
    (convex_iInter fun i ↦ convex_nazarovHalfspace r (g i))

theorem nazarovBody_mem_Pconv {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) :
    nazarovBody r g ∈ Pconv n :=
  convex_nazarovBody r g

theorem measurableSet_nazarovHalfspace {n : ℕ} (r : ℝ) (g : Euc n) :
    MeasurableSet (nazarovHalfspace r g) :=
  measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_nazarovBody {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) :
    MeasurableSet (nazarovBody r g) :=
  measurableSet_closedBall.inter
    (MeasurableSet.iInter fun i ↦ measurableSet_nazarovHalfspace r (g i))

/-- Flap $\boldsymbol{F}_i := \mathrm{Ball}(\sqrt{n}) \setminus \boldsymbol{H}_i$
(`nazarov.tex:46`). -/
@[expose]
noncomputable def nazarovFlap {n : ℕ} (r : ℝ) (g : Euc n) : Set (Euc n) :=
  closedBall 0 √(n : ℝ) \ nazarovHalfspace r g

theorem mem_nazarovFlap_iff {n : ℕ} {r : ℝ} {g x : Euc n} :
    x ∈ nazarovFlap r g ↔ ‖x‖ ≤ √(n : ℝ) ∧ ¬ ⟪x, g⟫ ≤ r := by
  simp [nazarovFlap, nazarovHalfspace]

theorem measurableSet_nazarovFlap {n : ℕ} (r : ℝ) (g : Euc n) :
    MeasurableSet (nazarovFlap r g) :=
  measurableSet_closedBall.diff (measurableSet_nazarovHalfspace r g)

theorem nazarovBody_eq_ball_diff_flaps {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) :
    nazarovBody r g = closedBall 0 √(n : ℝ) \ ⋃ i : Fin N, nazarovFlap r (g i) := by
  ext x
  simp only [nazarovBody, nazarovFlap, Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff,
    Set.mem_iUnion, not_exists, not_and, not_not]
  exact ⟨fun ⟨hb, hh⟩ ↦ ⟨hb, fun i _ ↦ hh i⟩, fun ⟨hb, hh⟩ ↦ ⟨hb, fun i ↦ hh i hb⟩⟩

/-- Intersection of flaps $\boldsymbol{F}_T := \bigcap_{i \in T} \boldsymbol{F}_i$
(`nazarov.tex:49`). -/
@[expose]
noncomputable def nazarovFlapInter {n N : ℕ} (r : ℝ) (g : Fin N → Euc n)
    (T : Finset (Fin N)) : Set (Euc n) :=
  ⋂ i ∈ T, nazarovFlap r (g i)

theorem mem_nazarovFlapInter_iff {n N : ℕ} {r : ℝ} {g : Fin N → Euc n} {T : Finset (Fin N)}
    {x : Euc n} :
    x ∈ nazarovFlapInter r g T ↔ ∀ i ∈ T, x ∈ nazarovFlap r (g i) := by
  simp [nazarovFlapInter]

/-- Union of high-multiplicity flap intersections $\bigcup_{|T| \ge q} \boldsymbol{F}_T$
(`nazarov.tex:163, 325`). -/
@[expose]
noncomputable def nazarovHighDegreeFlaps {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) (q : ℕ) :
    Set (Euc n) :=
  ⋃ (T : Finset (Fin N)) (_ : q ≤ T.card), nazarovFlapInter r g T

theorem mem_nazarovHighDegreeFlaps_iff {n N : ℕ} {r : ℝ} {g : Fin N → Euc n} {q : ℕ} {x : Euc n} :
    x ∈ nazarovHighDegreeFlaps r g q ↔
      ∃ T : Finset (Fin N), q ≤ T.card ∧ x ∈ nazarovFlapInter r g T := by
  simp [nazarovHighDegreeFlaps]

/-- Unique flap $\boldsymbol{U}_i := \boldsymbol{F}_i \setminus \bigcup_{j \ne i} \boldsymbol{F}_j$
(`nazarov.tex:51`). -/
@[expose]
noncomputable def nazarovUniqueFlap {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) (i : Fin N) :
    Set (Euc n) :=
  nazarovFlap r (g i) \ ⋃ j ∈ Finset.univ.erase i, nazarovFlap r (g j)

theorem mem_nazarovUniqueFlap_iff {n N : ℕ} {r : ℝ} {g : Fin N → Euc n} {i : Fin N} {x : Euc n} :
    x ∈ nazarovUniqueFlap r g i ↔
      x ∈ nazarovFlap r (g i) ∧ ∀ j ∈ Finset.univ.erase i, x ∉ nazarovFlap r (g j) := by
  simp [nazarovUniqueFlap]

theorem pairwiseDisjoint_nazarovUniqueFlap {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) :
    (univ : Set (Fin N)).PairwiseDisjoint (nazarovUniqueFlap r g) := by
  intro i _ j _ hij
  refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
  exact hxi.2 (mem_biUnion (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩) hxj.1)

/-- Disjoint union of unique flaps $\bigsqcup_{i=1}^N \boldsymbol{U}_i$
(`nazarov.tex:187, 241, 324`). -/
@[expose]
noncomputable def nazarovUniqueUnion {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) : Set (Euc n) :=
  ⋃ i : Fin N, nazarovUniqueFlap r g i

theorem mem_nazarovUniqueUnion_iff {n N : ℕ} {r : ℝ} {g : Fin N → Euc n} {x : Euc n} :
    x ∈ nazarovUniqueUnion r g ↔ ∃ i : Fin N, x ∈ nazarovUniqueFlap r g i := by
  simp [nazarovUniqueUnion]

theorem measurableSet_nazarovUniqueFlap {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) (i : Fin N) :
    MeasurableSet (nazarovUniqueFlap r g i) :=
  (measurableSet_nazarovFlap r (g i)).diff
    (Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_nazarovFlap r (g j))

theorem measurableSet_nazarovUniqueUnion {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) :
    MeasurableSet (nazarovUniqueUnion r g) :=
  MeasurableSet.iUnion fun i ↦ measurableSet_nazarovUniqueFlap r g i

theorem measurableSet_nazarovHighDegreeFlaps {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) (q : ℕ) :
    MeasurableSet (nazarovHighDegreeFlaps r g q) :=
  MeasurableSet.iUnion fun T ↦ MeasurableSet.iUnion fun _ ↦
    Finset.measurableSet_biInter T fun i _ ↦ measurableSet_nazarovFlap r (g i)

/-- Exact decomposition $\mathrm{Ball}(\sqrt{n}) \setminus \boldsymbol{B} =
\left(\bigsqcup_{i=1}^N \boldsymbol{U}_i\right) \sqcup \left(\bigcup_{|T| \ge 2}
\boldsymbol{F}_T\right)$ of the falsified region into unique flaps and
multi-halfspace "dog-ears". -/
theorem ball_diff_nazarovBody_eq_unique_union_highDegree {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) :
    closedBall 0 √(n : ℝ) \ nazarovBody r g =
      nazarovUniqueUnion r g ∪ nazarovHighDegreeFlaps r g 2 ∧
    Disjoint (nazarovUniqueUnion r g) (nazarovHighDegreeFlaps r g 2) := by
  classical
  refine ⟨Set.ext fun x ↦ ?_, Set.disjoint_left.2 fun x hxu hxh ↦ ?_⟩
  · constructor
    · intro hx
      rw [nazarovBody_eq_ball_diff_flaps] at hx
      have hball : x ∈ closedBall 0 √(n : ℝ) := hx.1
      have hex : ∃ i : Fin N, x ∈ nazarovFlap r (g i) := by
        by_contra hno
        exact hx.2 ⟨hball, by simpa [Set.mem_iUnion] using hno⟩
      let S : Finset (Fin N) := Finset.univ.filter fun i ↦ x ∈ nazarovFlap r (g i)
      obtain ⟨i₀, hi₀⟩ := hex
      rcases lt_or_ge S.card 2 with hcard1 | hcard2
      · left
        refine mem_iUnion.2 ⟨i₀, hi₀, ?_⟩
        rw [mem_iUnion₂]
        rintro ⟨j, hj_er, hj_in⟩
        have hji : j ≠ i₀ := (Finset.mem_erase.1 hj_er).1
        have hsub : ({i₀, j} : Finset (Fin N)) ⊆ S := by
          intro k hk
          rcases Finset.mem_insert.1 hk with rfl | hk'
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
          · rw [Finset.mem_singleton.1 hk']
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_in⟩
        have h2 : 2 ≤ S.card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hji.symm] at this
        omega
      · right
        exact mem_iUnion.2 ⟨S, mem_iUnion.2 ⟨hcard2, mem_iInter₂.2 fun i hi ↦
          (Finset.mem_filter.1 hi).2⟩⟩
    · rintro (hxu | hxh)
      · obtain ⟨i, hxi, _⟩ := mem_iUnion.1 hxu
        exact ⟨hxi.1, fun hb ↦ hxi.2 (Set.mem_iInter.1 hb.2 i)⟩
      · obtain ⟨T, hT⟩ := mem_iUnion.1 hxh
        obtain ⟨hcard, hxT⟩ := mem_iUnion.1 hT
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
        have hxi : x ∈ nazarovFlap r (g i) := (mem_iInter₂.1 hxT) i hi
        exact ⟨hxi.1, fun hb ↦ hxi.2 (Set.mem_iInter.1 hb.2 i)⟩
  · obtain ⟨i, _, hxno⟩ := mem_iUnion.1 hxu
    obtain ⟨T, hT⟩ := mem_iUnion.1 hxh
    obtain ⟨hcard, hxT⟩ := mem_iUnion.1 hT
    have hex_ne : ∃ j ∈ T, j ≠ i := by
      by_contra hall
      push Not at hall
      have hsub : T ⊆ {i} := fun j hj ↦ Finset.mem_singleton.2 (hall j hj)
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨j, hjT, hji⟩ := hex_ne
    exact hxno (mem_biUnion (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
      ((mem_iInter₂.1 hxT) j hjT))

/-! ### Exact Pointwise Membership Probabilities (`eq:halfspace-prob`, `eq:nazarov-prob`) -/

theorem measurableSet_mem_nazarovHalfspace {n : ℕ} (x : Euc n) (r : ℝ) :
    MeasurableSet {g : Euc n | x ∈ nazarovHalfspace r g} :=
  measurableSet_le (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable
    measurable_const

/-- Equation `(2)` (`eq:halfspace-prob`, `nazarov.tex:26-30`): for any $x \ne 0$ in $\mathbb{R}^n$,
$\Pr_{\boldsymbol{g} \sim N(0, I_n)}[x \in \boldsymbol{H}_i] = \Phi(r / \|x\|)$. -/
theorem prob_mem_nazarovHalfspace {n : ℕ} {x : Euc n} (hx : x ≠ 0) (r : ℝ) :
    (gaussianMeasure n).real {g : Euc n | x ∈ nazarovHalfspace r g} = stdPhi (r / ‖x‖) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  let u : Euc n := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnx.ne']
  have hlaw : (stdGaussian (Euc n)).map (fun g ↦ ⟪u, g⟫) = gaussianReal 0 1 := by
    rw [stdGaussian_map_inner, show ‖u‖₊ ^ 2 = (1 : ℝ≥0) from NNReal.eq (by simp [hu])]
  have hset : {g : Euc n | x ∈ nazarovHalfspace r g} =
      (fun g : Euc n ↦ ⟪u, g⟫) ⁻¹' Iic (r / ‖x‖) := by
    ext g
    simp only [mem_ofPred_eq, nazarovHalfspace, Set.mem_preimage, Set.mem_Iic, u,
      real_inner_smul_left]
    rw [div_eq_inv_mul]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.2 hnx.le),
      fun h ↦ (mul_le_mul_iff_right₀ (inv_pos.2 hnx)).1 h⟩
  rw [gaussianMeasure_eq_stdGaussian, hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    hlaw, ← cdf_eq_real]

theorem prob_notMem_nazarovHalfspace {n : ℕ} {x : Euc n} (hx : x ≠ 0) (r : ℝ) :
    (gaussianMeasure n).real {g : Euc n | x ∉ nazarovHalfspace r g} = 1 - stdPhi (r / ‖x‖) := by
  have hcompl : {g : Euc n | x ∉ nazarovHalfspace r g} =
      ({g : Euc n | x ∈ nazarovHalfspace r g})ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_mem_nazarovHalfspace x r),
    prob_mem_nazarovHalfspace hx r]

theorem prob_pi_forall_mem {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {A : Fin N → Set α}
    (_hA : ∀ i ∈ S, MeasurableSet (A i)) :
    (Measure.pi fun _ : Fin N ↦ μ).real {g : Fin N → α | ∀ i ∈ S, g i ∈ A i} =
      ∏ i ∈ S, μ.real (A i) := by
  classical
  let B : Fin N → Set α := fun i ↦ if i ∈ S then A i else univ
  have hset : {g : Fin N → α | ∀ i ∈ S, g i ∈ A i} = univ.pi B := by
    ext g
    simp only [mem_ofPred_eq, Set.mem_univ_pi, B]
    exact ⟨fun h i ↦ by by_cases hi : i ∈ S <;> simp [hi, h],
      fun h i hi ↦ by simpa [hi] using h i⟩
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rw [(Finset.prod_sdiff (Finset.subset_univ S)).symm]
  have hsdiff : ∏ i ∈ Finset.univ \ S, (μ (B i)).toReal = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [B, (Finset.mem_sdiff.1 hi).2]
  rw [hsdiff, one_mul]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [B, hi, measureReal_def]

/-- Equation `(3)` (`eq:nazarov-prob`, `nazarov.tex:34-38`): for any $x \ne 0$,
$\Pr_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}[x \in \boldsymbol{B}] =
\mathbf{1}[\|x\| \le \sqrt{n}] \cdot \Phi(r / \|x\|)^N$. -/
theorem prob_mem_nazarovBody {n N : ℕ} {x : Euc n} (hx : x ≠ 0) (r : ℝ) :
    (nazarovDraw n N).real {g | x ∈ nazarovBody r g} =
      if ‖x‖ ≤ √(n : ℝ) then stdPhi (r / ‖x‖) ^ N else 0 := by
  split_ifs with hball
  · have hx_ball : x ∈ closedBall (0 : Euc n) √(n : ℝ) := by simpa using hball
    have hset : {g : Fin N → Euc n | x ∈ nazarovBody r g} =
        {g : Fin N → Euc n | ∀ i ∈ (Finset.univ : Finset (Fin N)),
          g i ∈ {v : Euc n | x ∈ nazarovHalfspace r v}} := by
      ext g
      simp [nazarovBody, hx_ball]
    rw [nazarovDraw, hset, prob_pi_forall_mem (gaussianMeasure n) Finset.univ
      (fun _ _ ↦ measurableSet_mem_nazarovHalfspace x r)]
    simp [prob_mem_nazarovHalfspace hx r]
  · have hx_nball : x ∉ closedBall (0 : Euc n) √(n : ℝ) := by simpa using hball
    have hset : {g : Fin N → Euc n | x ∈ nazarovBody r g} = ∅ := by
      ext g
      simp [nazarovBody, hx_nball]
    rw [hset, measureReal_empty]

/-- Equation `(7)` (`eq:fix-x-prob-in-U_i`, `nazarov.tex:197`): for any $x \ne 0$ and $i \in [N]$,
$\Pr_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}[x \in \boldsymbol{U}_i] =
\mathbf{1}[\|x\| \le \sqrt{n}] (1 - \Phi(r / \|x\|)) \Phi(r / \|x\|)^{N - 1}$. -/
theorem prob_mem_nazarovUniqueFlap {n N : ℕ} {x : Euc n} (hx : x ≠ 0) (r : ℝ) (i : Fin N) :
    (nazarovDraw n N).real {g | x ∈ nazarovUniqueFlap r g i} =
      if ‖x‖ ≤ √(n : ℝ) then (1 - stdPhi (r / ‖x‖)) * stdPhi (r / ‖x‖) ^ (N - 1) else 0 := by
  split_ifs with hball
  · have hx_ball : x ∈ closedBall (0 : Euc n) √(n : ℝ) := by simpa using hball
    let A : Fin N → Set (Euc n) := fun j ↦
      if j = i then {v | x ∉ nazarovHalfspace r v} else {v | x ∈ nazarovHalfspace r v}
    have hset : {g : Fin N → Euc n | x ∈ nazarovUniqueFlap r g i} =
        {g : Fin N → Euc n | ∀ j ∈ (Finset.univ : Finset (Fin N)), g j ∈ A j} := by
      ext g
      simp only [mem_ofPred_eq, nazarovUniqueFlap, nazarovFlap, Set.mem_sdiff, hx_ball, true_and,
        Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_not, A,
        forall_true_left]
      exact ⟨fun ⟨hi, hrest⟩ j ↦ by by_cases hj : j = i <;> simp [hj, hi, hrest],
        fun hall ↦ ⟨by simpa [A] using hall i, fun j hj ↦ by simpa [A, hj] using hall j⟩⟩
    rw [nazarovDraw, hset, prob_pi_forall_mem (gaussianMeasure n) Finset.univ fun j _ ↦ by
      dsimp [A]
      split_ifs
      · exact (measurableSet_mem_nazarovHalfspace x r).compl
      · exact measurableSet_mem_nazarovHalfspace x r]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_val : (gaussianMeasure n).real (A i) = 1 - stdPhi (r / ‖x‖) := by
      simp [A, prob_notMem_nazarovHalfspace hx r]
    have hrest_val : ∏ j ∈ Finset.univ.erase i, (gaussianMeasure n).real (A j) =
        stdPhi (r / ‖x‖) ^ (N - 1) := by
      have hcongr : ∀ j ∈ Finset.univ.erase i, (gaussianMeasure n).real (A j) =
          stdPhi (r / ‖x‖) :=
        fun j hj ↦ by simp [A, (Finset.mem_erase.1 hj).1, prob_mem_nazarovHalfspace hx r]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hi_val, hrest_val]
  · have hx_nball : x ∉ closedBall (0 : Euc n) √(n : ℝ) := by simpa using hball
    have hset : {g : Fin N → Euc n | x ∈ nazarovUniqueFlap r g i} = ∅ := by
      ext g
      simp [nazarovUniqueFlap, nazarovFlap, hx_nball]
    rw [hset, measureReal_empty]

theorem prob_mem_nazarovUniqueUnion {n N : ℕ} {x : Euc n} (hx : x ≠ 0) (r : ℝ) :
    (nazarovDraw n N).real {g | x ∈ nazarovUniqueUnion r g} =
      if ‖x‖ ≤ √(n : ℝ) then
        (N : ℝ) * ((1 - stdPhi (r / ‖x‖)) * stdPhi (r / ‖x‖) ^ (N - 1))
      else 0 := by
  have heq : {g : Fin N → Euc n | x ∈ nazarovUniqueUnion r g} =
      ⋃ i ∈ (Finset.univ : Finset (Fin N)), {g | x ∈ nazarovUniqueFlap r g i} := by
    ext g
    simp [nazarovUniqueUnion]
  have hdisj : (univ : Set (Fin N)).PairwiseDisjoint
      fun i ↦ {g : Fin N → Euc n | x ∈ nazarovUniqueFlap r g i} :=
    fun i hi j hj hij ↦ Set.disjoint_left.2 fun g hgi hgj ↦
      Set.disjoint_left.1 (pairwiseDisjoint_nazarovUniqueFlap r g hi hj hij) hgi hgj
  have hm_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      MeasurableSet {g : Fin N → Euc n | x ∈ nazarovUniqueFlap r g i} := fun i _ ↦ by
    have h1 : ∀ j : Fin N, MeasurableSet {g : Fin N → Euc n | x ∈ nazarovFlap r (g j)} :=
      fun j ↦ by
        have heq_j : {g : Fin N → Euc n | x ∈ nazarovFlap r (g j)} =
            {g | x ∈ closedBall 0 √(n : ℝ)} ∩
              ((fun g : Fin N → Euc n ↦ g j) ⁻¹' {v | x ∈ nazarovHalfspace r v}ᶜ) := by
          ext g; simp [nazarovFlap]
        rw [heq_j]
        exact (MeasurableSet.const _).inter
          ((measurableSet_mem_nazarovHalfspace x r).compl.preimage (measurable_pi_apply j))
    have heq_i : {g : Fin N → Euc n | x ∈ nazarovUniqueFlap r g i} =
        {g | x ∈ nazarovFlap r (g i)} \
          ⋃ j ∈ Finset.univ.erase i, {g | x ∈ nazarovFlap r (g j)} := by
      ext g
      simp [nazarovUniqueFlap]
    rw [heq_i]
    exact (h1 i).diff (Finset.measurableSet_biUnion _ fun j _ ↦ h1 j)
  rw [heq, measureReal_biUnion_finset (by simpa using hdisj) hm_i]
  split_ifs with hball
  · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (nazarovDraw n N).real {g | x ∈ nazarovUniqueFlap r g i} =
          (1 - stdPhi (r / ‖x‖)) * stdPhi (r / ‖x‖) ^ (N - 1) := fun i _ ↦ by
      rw [prob_mem_nazarovUniqueFlap hx r i]
      simp only [hball, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (nazarovDraw n N).real {g | x ∈ nazarovUniqueFlap r g i} = 0 := fun i _ ↦ by
      rw [prob_mem_nazarovUniqueFlap hx r i]
      simp only [hball, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]

/-! ### Choice of $r$ (`eq:r-condition`) and Lemma 7 (`lemma:r-N-relationship`,
  `nazarov.tex:119`) -/

/-- The unique radius $r$ satisfying $\Phi(r / \sqrt{n}) = 1 - c_1 / N$ (`eq:r-condition`,
`nazarov.tex:114-116`). -/
@[expose]
noncomputable def nazarovRadius (n N : ℕ) (c₁ : ℝ) : ℝ :=
  √(n : ℝ) * gaussianQuantile (1 - c₁ / (N : ℝ))

theorem stdPhi_nazarovRadius {n N : ℕ} (hn : 1 ≤ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcN : c₁ < (N : ℝ)) :
    stdPhi (nazarovRadius n N c₁ / √(n : ℝ)) = 1 - c₁ / (N : ℝ) := by
  have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hN_pos : 0 < (N : ℝ) := hc₁.trans hcN
  have hα : 1 - c₁ / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_one hN_pos).2 hcN], by linarith [div_pos hc₁ hN_pos]⟩
  rw [nazarovRadius, mul_div_cancel_left₀ _ hn_pos.ne', stdPhi_eq_cdf, cdf_gaussianQuantile hα]

theorem nazarovRadius_pos {n N : ℕ} (hn : 1 ≤ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcN : 2 * c₁ < (N : ℝ)) :
    0 < nazarovRadius n N c₁ := by
  have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hc_half : c₁ / (N : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hN_pos two_pos]; linarith
  have hα : 1 - c₁ / (N : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [div_pos hc₁ hN_pos]⟩
  have hq : 0 < gaussianQuantile (1 - c₁ / (N : ℝ)) := by
    rw [← gaussianQuantile_half]
    exact strictMonoOn_gaussianQuantile (by norm_num) hα (by linarith)
  exact mul_pos hn_pos hq

theorem two_lt_nazarovRadius_div_sqrt {n N : ℕ} (hn : 1 ≤ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcN : 72 * c₁ ≤ (N : ℝ)) :
    2 < nazarovRadius n N c₁ / √(n : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := by linarith
  have htail2 : (1 / 72 : ℝ) < 1 - stdPhi 2 := by
    have hlow := gaussian_tail_lower (r := 2) two_pos
    have hpi : √(2 * π) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    have hexp2 : Real.exp 2 < 9 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 3 * 3 := mul_lt_mul'' he1 he1 (Real.exp_pos 1).le (Real.exp_pos 1).le
        _ = 9 := by norm_num
    have hexp_neg2 : (1 / 9 : ℝ) < Real.exp (-(2 : ℝ) ^ 2 / 2) := by
      rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, Real.exp_neg, one_div,
        inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)]
      exact hexp2
    have hdiv : (1 / 3 : ℝ) < 1 / √(2 * π) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by positivity)) hpi
    have h38 : (1 / 2 - 1 / (2 : ℝ) ^ 3) = 3 / 8 := by norm_num
    rw [h38] at hlow
    refine (lt_of_eq_of_lt (by norm_num : (1 / 72 : ℝ) = (1 / 3) * (3 / 8) * (1 / 9)) ?_).trans_le
      hlow
    exact mul_lt_mul'' (mul_lt_mul_of_pos_right hdiv (by norm_num : (0 : ℝ) < 3 / 8)) hexp_neg2
      (by positivity) (by positivity)
  have hc_le : c₁ / (N : ℝ) ≤ 1 / 72 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
  have hphi_lt : stdPhi 2 < stdPhi (nazarovRadius n N c₁ / √(n : ℝ)) := by
    rw [stdPhi_nazarovRadius hn hc₁ (by linarith)]
    linarith
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 hphi_lt

/-- Non-asymptotic upper bound `(5)` (`eq:r-upper-bound`, `nazarov.tex:140-141`): whenever
$n \ge 1$, $c_1 > 0$, and $N \ge 72 c_1$,
$r \le \sqrt{2n \ln\left(\frac{N}{c_1}\sqrt{\frac{n}{2\pi}}\right)}$. -/
theorem nazarovRadius_le {n N : ℕ} (hn : 1 ≤ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcN : 72 * c₁ ≤ (N : ℝ)) :
    nazarovRadius n N c₁ ≤
      √(2 * (n : ℝ) * Real.log (((N : ℝ) / c₁) * √((n : ℝ) / (2 * π)))) := by
  set r := nazarovRadius n N c₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hsn_ge1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hz2 : 2 < r / √(n : ℝ) := two_lt_nazarovRadius_div_sqrt hn hc₁ hcN
  have hr_gt2 : 2 < r := by
    have := mul_lt_mul_of_pos_right hz2 hsn_pos
    rw [div_mul_cancel₀ _ hsn_pos.ne'] at this
    nlinarith
  have hmills := gaussian_tail_le_mills (r := r / √(n : ℝ)) (by linarith)
  rw [stdPhi_nazarovRadius hn hc₁ (by linarith),
    show 1 - (1 - c₁ / (N : ℝ)) = c₁ / (N : ℝ) by ring,
    div_pow, Real.sq_sqrt hn_pos.le,
    show Real.exp (-(r ^ 2 / (n : ℝ)) / 2) = (Real.exp (r ^ 2 / (2 * (n : ℝ))))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring] at hmills
  have hexp_le : Real.exp (r ^ 2 / (2 * (n : ℝ))) ≤
      ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π)) := by
    rw [Real.sqrt_div hn_pos.le, div_eq_mul_inv]
    have h2 := mul_le_mul_of_nonneg_left hmills
      (show 0 ≤ ((N : ℝ) / c₁) * r * Real.exp (r ^ 2 / (2 * (n : ℝ))) by positivity)
    have hL : ((N : ℝ) / c₁) * r * Real.exp (r ^ 2 / (2 * (n : ℝ))) * (c₁ / (N : ℝ)) =
        r * Real.exp (r ^ 2 / (2 * (n : ℝ))) := by field_simp
    have hR : ((N : ℝ) / c₁) * r * Real.exp (r ^ 2 / (2 * (n : ℝ))) *
        ((√(2 * π))⁻¹ * (1 / (r / √(n : ℝ))) * (Real.exp (r ^ 2 / (2 * (n : ℝ))))⁻¹) =
        ((N : ℝ) / c₁) * (√(n : ℝ) * (√(2 * π))⁻¹) := by field_simp
    calc Real.exp (r ^ 2 / (2 * (n : ℝ))) ≤ r * Real.exp (r ^ 2 / (2 * (n : ℝ))) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
      _ ≤ ((N : ℝ) / c₁) * (√(n : ℝ) * (√(2 * π))⁻¹) := by linarith
  have hlog : r ^ 2 / (2 * (n : ℝ)) ≤ Real.log (((N : ℝ) / c₁) * √((n : ℝ) / (2 * π))) := by
    rw [← Real.log_exp (r ^ 2 / (2 * (n : ℝ)))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀' (by positivity)).1 hlog)

/-- Non-asymptotic lower bound from `(6)` (`eq:r-lower-bound`, `nazarov.tex:145-152`): whenever
$n \ge 1$, $c_1 > 0$, and $N \ge 72 c_1$,
$\ln\left(\frac{3}{4}\frac{N}{c_1}\sqrt{\frac{n}{2\pi}}\right) - \ln r \le \frac{r^2}{2n}$. -/
theorem nazarovRadius_sq_lower {n N : ℕ} (hn : 1 ≤ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcN : 72 * c₁ ≤ (N : ℝ)) :
    Real.log ((3 / 4) * ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π))) -
      Real.log (nazarovRadius n N c₁) ≤
      (nazarovRadius n N c₁) ^ 2 / (2 * (n : ℝ)) := by
  set r := nazarovRadius n N c₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hz2 : 2 < r / √(n : ℝ) := two_lt_nazarovRadius_div_sqrt hn hc₁ hcN
  have hr_pos : 0 < r := by
    have := mul_lt_mul_of_pos_right hz2 hsn_pos
    rw [div_mul_cancel₀ _ hsn_pos.ne'] at this
    linarith
  have hlow := gaussian_tail_lower (r := r / √(n : ℝ)) (by linarith)
  rw [stdPhi_nazarovRadius hn hc₁ (by linarith),
    show 1 - (1 - c₁ / (N : ℝ)) = c₁ / (N : ℝ) by ring] at hlow
  have h34 : 3 / 4 ≤ 1 - (n : ℝ) / r ^ 2 := by
    have hsq : 4 < (r / √(n : ℝ)) ^ 2 := by nlinarith
    rw [div_pow, Real.sq_sqrt hn_pos.le] at hsq
    have : (n : ℝ) / r ^ 2 < 1 / 4 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hr_pos) (by norm_num)]
      linarith [(lt_div_iff₀ hn_pos).1 hsq]
    linarith
  have hfactor : 1 / (r / √(n : ℝ)) - 1 / (r / √(n : ℝ)) ^ 3 =
      (√(n : ℝ) / r) * (1 - (n : ℝ) / r ^ 2) := by
    have hsn_sq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsn_cu : √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) := by rw [pow_succ', hsn_sq, mul_comm]
    rw [one_div_div, div_pow, one_div_div, hsn_cu]
    field_simp
  have hexp_inv : Real.exp (-(r / √(n : ℝ)) ^ 2 / 2) =
      (Real.exp (r ^ 2 / (2 * (n : ℝ))))⁻¹ := by
    rw [div_pow, Real.sq_sqrt hn_pos.le, ← Real.exp_neg]; congr 1; ring
  rw [hfactor, hexp_inv] at hlow
  have hmul : (3 / 4) * ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π)) ≤
      r * Real.exp (r ^ 2 / (2 * (n : ℝ))) := by
    rw [Real.sqrt_div hn_pos.le]
    have hstep : 1 / √(2 * π) * ((√(n : ℝ) / r) * (3 / 4)) *
        (Real.exp (r ^ 2 / (2 * (n : ℝ))))⁻¹ ≤ c₁ / (N : ℝ) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h34 (by positivity))
          (by positivity)) (by positivity)).trans hlow
    have h2 := mul_le_mul_of_nonneg_left hstep
      (show 0 ≤ ((N : ℝ) / c₁) * r * Real.exp (r ^ 2 / (2 * (n : ℝ))) by positivity)
    have hL : ((N : ℝ) / c₁) * r * Real.exp (r ^ 2 / (2 * (n : ℝ))) *
        (1 / √(2 * π) * ((√(n : ℝ) / r) * (3 / 4)) * (Real.exp (r ^ 2 / (2 * (n : ℝ))))⁻¹) =
        (3 / 4) * ((N : ℝ) / c₁) * (√(n : ℝ) / √(2 * π)) := by field_simp
    have hR : ((N : ℝ) / c₁) * r * Real.exp (r ^ 2 / (2 * (n : ℝ))) * (c₁ / (N : ℝ)) =
        r * Real.exp (r ^ 2 / (2 * (n : ℝ))) := by field_simp
    linarith
  have hlog := Real.log_le_log (by positivity) hmul
  rw [Real.log_mul hr_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

/-- Explicit $O(n^{3/2})$ bound on $r^2$ in the $N \asymp 2^{\sqrt{n}}$ regime. -/
theorem nazarovRadius_sq_le_six_mul_sqrt {n N : ℕ} (hn : 90000 ≤ n) {c₁ : ℝ}
    (hc₁_pos : 0 < c₁) (hc₁_lb : (2 : ℝ) ^ (-√(n : ℝ)) ≤ c₁)
    (hN_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ)) (hcN : 72 * c₁ ≤ (N : ℝ)) :
    (nazarovRadius n N c₁) ^ 2 ≤ 6 * (n : ℝ) * √(n : ℝ) := by
  set r := nazarovRadius n N c₁
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hr_pos : 0 < r := nazarovRadius_pos hn1 hc₁_pos (by linarith)
  have hub := nazarovRadius_le hn1 hc₁_pos hcN
  have hsq := mul_self_le_mul_self hr_pos.le hub
  have harg_ge1 : 1 ≤ ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π)) := by
    have h1 : (72 : ℝ) ≤ (N : ℝ) / c₁ := (le_div_iff₀ hc₁_pos).2 hcN
    have h2 : 1 ≤ √((n : ℝ) / (2 * π)) := by
      rw [Real.one_le_sqrt, one_le_div (by positivity)]
      have : (90000 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.pi_lt_four]
    nlinarith
  rw [Real.mul_self_sqrt (mul_nonneg (by positivity) (Real.log_nonneg harg_ge1))] at hsq
  have hprod_le : ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π)) ≤ Real.exp (3 * √(n : ℝ)) := by
    have hdiv_le : (N : ℝ) / c₁ ≤ 2 * (2 : ℝ) ^ (2 * √(n : ℝ)) := by
      rw [div_le_iff₀ hc₁_pos]
      calc (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := hN_ub
        _ = 2 * (2 : ℝ) ^ (2 * √(n : ℝ)) * (2 : ℝ) ^ (-√(n : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add two_pos]; ring_nf
        _ ≤ 2 * (2 : ℝ) ^ (2 * √(n : ℝ)) * c₁ :=
            mul_le_mul_of_nonneg_left hc₁_lb (by positivity)
    have hsq_le : √((n : ℝ) / (2 * π)) ≤ √(n : ℝ) := by
      rw [Real.sqrt_le_sqrt_iff hn_pos.le]
      exact div_le_self hn_pos.le (by linarith [Real.pi_gt_three])
    have hrpow : (2 : ℝ) ^ (2 * √(n : ℝ)) ≤ Real.exp (2 * √(n : ℝ)) := by
      have hln2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp two_pos]
        linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
      rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
      exact mul_le_of_le_one_left (by positivity) hln2.le
    have hlin : 2 * √(n : ℝ) ≤ Real.exp √(n : ℝ) := by
      have hhalf := Real.add_one_le_exp (√(n : ℝ) / 2)
      have hsq2 := mul_self_le_mul_self (by positivity) hhalf
      rw [← Real.exp_add, add_halves] at hsq2
      have hsn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
      have : (90000 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π))
        ≤ (2 * (2 : ℝ) ^ (2 * √(n : ℝ))) * √(n : ℝ) :=
          mul_le_mul hdiv_le hsq_le (Real.sqrt_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (2 * √(n : ℝ)) * (2 * √(n : ℝ)) := by ring
      _ ≤ Real.exp (2 * √(n : ℝ)) * Real.exp √(n : ℝ) :=
          mul_le_mul hrpow hlin (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * √(n : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hlog_le : Real.log (((N : ℝ) / c₁) * √((n : ℝ) / (2 * π))) ≤ 3 * √(n : ℝ) := by
    have := Real.log_le_log (by positivity) hprod_le
    rwa [Real.log_exp] at this
  calc r ^ 2 = r * r := sq r
    _ ≤ 2 * (n : ℝ) * Real.log (((N : ℝ) / c₁) * √((n : ℝ) / (2 * π))) := hsq
    _ ≤ 2 * (n : ℝ) * (3 * √(n : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 6 * (n : ℝ) * √(n : ℝ) := by ring

/-- **Lemma 7 (`lemma:r-N-relationship`, `nazarov.tex:119-124`)**:
under the standing super-polynomial regime $\frac{\ln(N / c_1)}{\ln n} \to \infty$
(`nazarov.tex:109`: $N = n^{\omega_n(1)}$), the radius $r$ satisfies
$\frac{r}{\sqrt{2n \ln\left(\frac{N}{c_1}\sqrt{\frac{n}{2\pi}}\right)}} \to 1$ as $n \to \infty$. -/
theorem nazarovRadius_asymptotic {N : ℕ → ℕ} {c₁ : ℕ → ℝ}
    (hc₁ : ∀ᶠ n in atTop, 0 < c₁ n)
    (hgrowth : Tendsto (fun n : ℕ ↦ Real.log ((N n : ℝ) / c₁ n) / Real.log (n : ℝ))
      atTop atTop) :
    Tendsto (fun n : ℕ ↦
      nazarovRadius n (N n) (c₁ n) /
        √(2 * (n : ℝ) * Real.log (((N n : ℝ) / c₁ n) * √((n : ℝ) / (2 * π)))))
      atTop (𝓝 1) := by
  set L : ℕ → ℝ := fun n ↦ Real.log (((N n : ℝ) / c₁ n) * √((n : ℝ) / (2 * π)))
  set R : ℕ → ℝ := fun n ↦ nazarovRadius n (N n) (c₁ n) / √(2 * (n : ℝ) * L n)
  have hlog_n_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hratio_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log ((N n : ℝ) / c₁ n) / Real.log (n : ℝ) :=
    hgrowth.eventually (eventually_ge_atTop 2)
  have hNc_large : ∀ᶠ n : ℕ in atTop, 72 * c₁ n ≤ (N n : ℝ) := by
    filter_upwards [eventually_ge_atTop 9, hc₁, hlog_n_pos, hratio_ge2] with n hn hc hln hrat
    have hlog_ge : 2 * Real.log (n : ℝ) ≤ Real.log ((N n : ℝ) / c₁ n) :=
      (le_div_iff₀ hln).1 hrat
    have hexp := Real.exp_le_exp.2 hlog_ge
    have hN_pos : 0 < (N n : ℝ) / c₁ n := by
      rcases Nat.eq_zero_or_pos (N n) with hN0 | hNp
      · exfalso
        simp [hN0] at hlog_ge
        linarith
      · exact div_pos (Nat.cast_pos.2 hNp) hc
    rw [Real.exp_log hN_pos, mul_comm, Real.exp_mul,
      Real.exp_log (by exact_mod_cast (by omega : 0 < n))] at hexp
    have hn81 : (72 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (9 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact (le_div_iff₀ hc).1 (hn81.trans hexp)
  suffices hsq : Tendsto (fun n ↦ (R n) ^ 2) atTop (𝓝 1) by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Function.comp_def, Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 9, hc₁, hNc_large] with n hn hc hNc
    exact Real.sqrt_sq (div_nonneg
      (nazarovRadius_pos (by omega) hc (by linarith)).le (Real.sqrt_nonneg _))
  have hL_tend : Tendsto (fun n : ℕ ↦ L n / Real.log (n : ℝ)) atTop atTop := by
    have hdiff : ∀ᶠ n : ℕ in atTop,
        Real.log ((N n : ℝ) / c₁ n) / Real.log (n : ℝ) - 1 ≤ L n / Real.log (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 9, hc₁, hNc_large, hlog_n_pos] with n hn hc hNc hln
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hNc_pos : 0 < (N n : ℝ) / c₁ n := div_pos (by linarith) hc
      dsimp [L]
      rw [Real.log_mul hNc_pos.ne' (Real.sqrt_pos.2 (by positivity)).ne', add_div]
      have hpi : (1 : ℝ) ≤ (n : ℝ) / (2 * π) := by
        rw [one_le_div (by positivity)]
        have : (9 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [Real.pi_lt_four]
      have hdiv_nonneg : 0 ≤ Real.log √((n : ℝ) / (2 * π)) / Real.log (n : ℝ) :=
        div_nonneg (Real.log_nonneg (Real.one_le_sqrt.2 hpi)) hln.le
      linarith
    exact tendsto_atTop_mono' atTop hdiff (tendsto_atTop_add_const_right atTop (-1) hgrowth)
  have hL_atTop : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hL_tend.eventually (eventually_ge_atTop 1), hlog_n_pos] with n h1 hln
    dsimp only [Function.comp_apply]
    linarith [(le_div_iff₀ hln).1 h1]
  have herr_zero : Tendsto (fun n : ℕ ↦
      (Real.log (3 / 4) - Real.log (nazarovRadius n (N n) (c₁ n))) / L n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (3 / 4) / L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL_atTop
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (nazarovRadius n (N n) (c₁ n)) / L n)
        atTop (𝓝 0) := by
      have hln_div_L : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / L n) atTop (𝓝 0) := by
        refine (tendsto_inv_atTop_zero.comp hL_tend).congr' ?_
        filter_upwards [eventually_ge_atTop 3] with n _
        simp [inv_div]
      have hlogL_div_L : Tendsto (fun n : ℕ ↦ Real.log (L n) / L n) atTop (𝓝 0) := by
        have hlog_le_sqrt : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 2 * √x := fun x hx ↦ by
          have h := Real.add_one_le_exp √x
          have hsq := mul_self_le_mul_self (Real.sqrt_nonneg x)
            (by linarith [Real.sqrt_nonneg x] : √x ≤ Real.exp √x)
          rw [Real.mul_self_sqrt (by positivity), ← Real.exp_add, ← two_mul] at hsq
          have := Real.log_le_log (by positivity) hsq
          rwa [Real.log_exp] at this
        refine squeeze_zero' ?_ ?_ (by
          simpa using (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp hL_atTop)).const_mul 2)
        · filter_upwards [hL_atTop.eventually (eventually_ge_atTop 1)] with n hLn
          exact div_nonneg (Real.log_nonneg hLn) (by positivity)
        · filter_upwards [hL_atTop.eventually (eventually_ge_atTop 1)] with n hLn
          have hLn_pos : 0 < L n := by positivity
          have hsqL : √(L n) * √(L n) = L n := Real.mul_self_sqrt hLn_pos.le
          calc Real.log (L n) / L n ≤ (2 * √(L n)) / L n :=
                div_le_div_of_nonneg_right (hlog_le_sqrt (L n) hLn) hLn_pos.le
            _ = 2 * (√(L n))⁻¹ := by
                have hsnz : √(L n) ≠ 0 := (Real.sqrt_pos.2 hLn_pos).ne'
                field_simp
                linarith [hsqL]
      have hlog2_div_L : Tendsto (fun n : ℕ ↦ Real.log 2 / L n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hL_atTop
      have hsum0 : Tendsto (fun x : ℕ ↦
          (1 / 2) * (Real.log 2 / L x + Real.log (x : ℝ) / L x + Real.log (L x) / L x))
          atTop (𝓝 0) := by
        convert ((hlog2_div_L.add hln_div_L).add hlogL_div_L).const_mul (1 / 2 : ℝ) using 2
        norm_num
      refine squeeze_zero' ?_ ?_ hsum0
      · filter_upwards [eventually_ge_atTop (9 : ℕ), hc₁, hNc_large,
          hL_atTop.eventually (eventually_ge_atTop 1)] with n hn hc hNc hLn
        have hz2 := two_lt_nazarovRadius_div_sqrt (by omega : 1 ≤ n) hc hNc
        have hsn_ge1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
        have hr_gt1 : 1 ≤ nazarovRadius n (N n) (c₁ n) := by
          have hsn_pos : 0 < √(n : ℝ) := by positivity
          have := mul_lt_mul_of_pos_right hz2 hsn_pos
          rw [div_mul_cancel₀ _ hsn_pos.ne'] at this
          nlinarith
        exact div_nonneg (Real.log_nonneg hr_gt1) (by positivity)
      · filter_upwards [eventually_ge_atTop (9 : ℕ), hc₁, hNc_large,
          hL_atTop.eventually (eventually_ge_atTop 1)] with n hn hc hNc hLn
        have hn1 : 1 ≤ n := by omega
        have hr_pos : 0 < nazarovRadius n (N n) (c₁ n) :=
          nazarovRadius_pos hn1 hc (by linarith)
        have hub := nazarovRadius_le hn1 hc hNc
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hlog_ub := Real.log_le_log hr_pos hub
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul two_ne_zero hn_pos.ne'] at hlog_ub
        have hdiv := div_le_div_of_nonneg_right hlog_ub (by positivity : 0 ≤ L n)
        linarith [show (1 / 2 * (Real.log 2 + Real.log (n : ℝ) + Real.log (L n))) / L n =
          (1 / 2) * (Real.log 2 / L n + Real.log (n : ℝ) / L n + Real.log (L n) / L n) by ring]
    simpa [sub_div] using h1.sub h2
  have hlim1 : Tendsto (fun n : ℕ ↦
      1 + (Real.log (3 / 4) - Real.log (nazarovRadius n (N n) (c₁ n))) / L n)
      atTop (𝓝 1) := by
    simpa using herr_zero.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (9 : ℕ), hc₁, hNc_large,
      hL_atTop.eventually (eventually_ge_atTop 1)] with n hn hc hNc hLn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlow := nazarovRadius_sq_lower hn1 hc hNc
    have hNc_pos : 0 < ((N n : ℝ) / c₁ n) * √((n : ℝ) / (2 * π)) :=
      mul_pos (div_pos (by linarith) hc) (Real.sqrt_pos.2 (by positivity))
    rw [show (3 / 4) * ((N n : ℝ) / c₁ n) * √((n : ℝ) / (2 * π)) =
      (3 / 4) * (((N n : ℝ) / c₁ n) * √((n : ℝ) / (2 * π))) by ring,
      Real.log_mul (by norm_num) hNc_pos.ne'] at hlow
    dsimp [R]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ) * L n)]
    have hdiv := div_le_div_of_nonneg_right hlow (by positivity : 0 ≤ L n)
    have hL_ne : L n ≠ 0 := by positivity
    calc 1 + (Real.log (3 / 4) - Real.log (nazarovRadius n (N n) (c₁ n))) / L n
        = (Real.log (3 / 4) + L n - Real.log (nazarovRadius n (N n) (c₁ n))) / L n := by
          field_simp; ring
      _ ≤ ((nazarovRadius n (N n) (c₁ n)) ^ 2 / (2 * (n : ℝ))) / L n := hdiv
      _ = (nazarovRadius n (N n) (c₁ n)) ^ 2 / (2 * (n : ℝ) * L n) := div_div _ _ _
  · filter_upwards [eventually_ge_atTop (9 : ℕ), hc₁, hNc_large,
      hL_atTop.eventually (eventually_ge_atTop 1)] with n hn hc hNc hLn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hr_pos : 0 < nazarovRadius n (N n) (c₁ n) :=
      nazarovRadius_pos hn1 hc (by linarith)
    have hsq := mul_self_le_mul_self hr_pos.le (nazarovRadius_le hn1 hc hNc)
    rw [Real.mul_self_sqrt (by positivity)] at hsq
    dsimp [R]
    rw [div_pow, Real.sq_sqrt (by positivity), div_le_one (by positivity), sq]
    exact hsq

/-! ### Lemma 8 (`lemma:small-vol-high-degree`, `nazarov.tex:161-165`) -/

private theorem choose_le_pow_div_factorial (N q : ℕ) :
    (N.choose q : ℝ) ≤ (N : ℝ) ^ q / (q ! : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos q))]
  have h1 : N.choose q * q ! = N.descFactorial q := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  exact_mod_cast h1.trans_le (Nat.descFactorial_le_pow N q)

/-- **Lemma 8 (`lemma:small-vol-high-degree`, `nazarov.tex:161-165`)**:
for $n \ge 1$, $c_1 > 0$, $2 c_1 < N$, $r = \mathrm{nazarovRadius}\ n\ N\ c_1$, any point
$x \in \mathbb{R}^n$ with $\|x\| \le \sqrt{n}$, and any $q \in \mathbb{N}$,
$\Pr_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}\left[x \in \bigcup_{|T| \ge q} \boldsymbol{F}_T\right]
\le \frac{c_1^q}{q!}$. -/
theorem prob_mem_nazarovHighDegreeFlaps_le {n N : ℕ} (hn : 1 ≤ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcN : 2 * c₁ < (N : ℝ)) {x : Euc n} (hx : ‖x‖ ≤ √(n : ℝ)) (q : ℕ) :
    (nazarovDraw n N).real {g | x ∈ nazarovHighDegreeFlaps (nazarovRadius n N c₁) g q} ≤
      c₁ ^ q / (q ! : ℝ) := by
  set r := nazarovRadius n N c₁
  have hr_pos : 0 < r := nazarovRadius_pos hn hc₁ hcN
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp [measureReal_le_one]
  by_cases hqN : q ≤ N
  · rcases eq_or_ne x 0 with rfl | hx0
    · have hemp : {g : Fin N → Euc n | (0 : Euc n) ∈ nazarovHighDegreeFlaps r g q} = ∅ := by
        ext g
        simp only [mem_ofPred_eq, nazarovHighDegreeFlaps, mem_iUnion, mem_empty_iff_false,
          iff_false, not_exists]
        intro T hT hmem
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (hq_pos.trans_le hT)
        exact ((mem_iInter₂.1 hmem) i hi).2 (by simp [nazarovHalfspace, hr_pos.le])
      rw [hemp, measureReal_empty]
      positivity
    · have hset : {g : Fin N → Euc n | x ∈ nazarovHighDegreeFlaps r g q} =
          ⋃ S ∈ (univ : Finset (Fin N)).powersetCard q,
            {g : Fin N → Euc n | ∀ i ∈ S, x ∈ nazarovFlap r (g i)} := by
        ext g
        simp only [mem_ofPred_eq, nazarovHighDegreeFlaps, nazarovFlapInter, mem_iUnion,
          Finset.mem_powersetCard, Finset.subset_univ, true_and, mem_iInter]
        exact ⟨fun ⟨T, hT, hm⟩ ↦ let ⟨S, hST, hSc⟩ := Finset.exists_subset_card_eq hT
          ⟨S, hSc, fun i hi ↦ hm i (hST hi)⟩,
          fun ⟨S, hSc, hm⟩ ↦ ⟨S, hSc.ge, hm⟩⟩
      rw [hset]
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hx_ball : x ∈ closedBall (0 : Euc n) √(n : ℝ) := by simpa using hx
      have hterm : ∀ S ∈ (univ : Finset (Fin N)).powersetCard q,
          (nazarovDraw n N).real {g : Fin N → Euc n | ∀ i ∈ S, x ∈ nazarovFlap r (g i)} =
            (1 - stdPhi (r / ‖x‖)) ^ q := fun S hS ↦ by
        have hScard : S.card = q := (Finset.mem_powersetCard.1 hS).2
        have hrew : {g : Fin N → Euc n | ∀ i ∈ S, x ∈ nazarovFlap r (g i)} =
            {g : Fin N → Euc n | ∀ i ∈ S, g i ∈ ({v : Euc n | x ∈ nazarovHalfspace r v})ᶜ} := by
          ext g
          simp [nazarovFlap, hx_ball]
        rw [hrew, nazarovDraw, prob_pi_forall_mem (gaussianMeasure n) S
          (fun _ _ ↦ (measurableSet_mem_nazarovHalfspace x r).compl)]
        have hval : (gaussianMeasure n).real ({v : Euc n | x ∈ nazarovHalfspace r v})ᶜ =
            1 - stdPhi (r / ‖x‖) := prob_notMem_nazarovHalfspace hx0 r
        simp [hval, hScard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hphi_ge : stdPhi (r / √(n : ℝ)) ≤ stdPhi (r / ‖x‖) :=
        (monotone_cdf _) (div_le_div_of_nonneg_left hr_pos.le hnx hx)
      have h1_sub : 1 - stdPhi (r / ‖x‖) ≤ c₁ / (N : ℝ) := by
        linarith [stdPhi_nazarovRadius hn hc₁ (by linarith)]
      have hN_pos : 0 < (N : ℝ) := by linarith
      calc (N.choose q : ℝ) * (1 - stdPhi (r / ‖x‖)) ^ q
          ≤ ((N : ℝ) ^ q / (q ! : ℝ)) * (c₁ / (N : ℝ)) ^ q :=
            mul_le_mul (choose_le_pow_div_factorial N q)
              (pow_le_pow_left₀ (sub_nonneg.2 (cdf_le_one _ _)) h1_sub q)
              (pow_nonneg (sub_nonneg.2 (cdf_le_one _ _)) q) (by positivity)
        _ = c₁ ^ q / (q ! : ℝ) := by rw [div_pow]; field_simp
  · have hemp : {g : Fin N → Euc n | x ∈ nazarovHighDegreeFlaps r g q} = ∅ := by
      ext g
      simp only [mem_ofPred_eq, nazarovHighDegreeFlaps, mem_iUnion, mem_empty_iff_false, iff_false,
        not_exists]
      intro T hT _
      have := T.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    rw [hemp, measureReal_empty]
    positivity

/-! ### Tonelli exchange helpers -/

theorem integral_gaussianVol_eq {n N : ℕ} {E : (Fin N → Euc n) → Set (Euc n)}
    (hEm : MeasurableSet {p : (Fin N → Euc n) × Euc n | p.2 ∈ E p.1}) :
    ∫ g, gaussianVol (E g) ∂nazarovDraw n N =
      ∫ x, (nazarovDraw n N).real {g | x ∈ E g} ∂gaussianMeasure n := by
  let S : Set ((Fin N → Euc n) × Euc n) := {p | p.2 ∈ E p.1}
  have h1 : ∫ g, gaussianVol (E g) ∂nazarovDraw n N =
      ((nazarovDraw n N).prod (gaussianMeasure n)).real S := by
    rw [measureReal_def, Measure.prod_apply hEm]
    have hfin : ∫⁻ g, gaussianMeasure n (Prod.mk g ⁻¹' S) ∂nazarovDraw n N =
        ∫⁻ g, ENNReal.ofReal (gaussianVol (E g)) ∂nazarovDraw n N :=
      lintegral_congr fun g ↦ by
        change gaussianMeasure n (E g) = ENNReal.ofReal (gaussianVol (E g))
        rw [gaussianVol_eq_measureReal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hint : Integrable (fun g ↦ gaussianVol (E g)) (nazarovDraw n N) :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hEm)).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]
          exact gaussianVol_le_one _)
    rw [hfin, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ gaussianVol_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianVol_nonneg _)]
  have h2 : ∫ x, (nazarovDraw n N).real {g | x ∈ E g} ∂gaussianMeasure n =
      ((nazarovDraw n N).prod (gaussianMeasure n)).real S := by
    rw [measureReal_def, Measure.prod_apply_symm hEm]
    have hfin : ∫⁻ x, nazarovDraw n N ((fun g ↦ (g, x)) ⁻¹' S) ∂gaussianMeasure n =
        ∫⁻ x, ENNReal.ofReal ((nazarovDraw n N).real {g | x ∈ E g}) ∂gaussianMeasure n :=
      lintegral_congr fun x ↦ by
        change nazarovDraw n N {g | x ∈ E g} =
          ENNReal.ofReal ((nazarovDraw n N).real {g | x ∈ E g})
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hint : Integrable (fun x ↦ (nazarovDraw n N).real {g | x ∈ E g}) (gaussianMeasure n) :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp
          (measurable_measure_prodMk_left (hEm.preimage measurable_swap))).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [hfin, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  exact h1.trans h2.symm

theorem integrable_prob_of_uncurry {n N : ℕ} {E : (Fin N → Euc n) → Set (Euc n)}
    (hEm : MeasurableSet {p : (Fin N → Euc n) × Euc n | p.2 ∈ E p.1}) :
    Integrable (fun x ↦ (nazarovDraw n N).real {g | x ∈ E g}) (gaussianMeasure n) :=
  Integrable.of_bound
    (ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (hEm.preimage measurable_swap))).aestronglyMeasurable
    1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

theorem measurableSet_uncurry_nazarovUniqueUnion (n N : ℕ) (r : ℝ) :
    MeasurableSet {p : (Fin N → Euc n) × Euc n | p.2 ∈ nazarovUniqueUnion r p.1} := by
  have hflap : ∀ i : Fin N, MeasurableSet
      {p : (Fin N → Euc n) × Euc n | p.2 ∈ nazarovFlap r (p.1 i)} := fun i ↦
    (measurableSet_closedBall.preimage measurable_snd).diff
      (measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const)
  have hunique : ∀ i : Fin N, MeasurableSet
      {p : (Fin N → Euc n) × Euc n | p.2 ∈ nazarovUniqueFlap r p.1 i} := fun i ↦ by
    have heq : {p : (Fin N → Euc n) × Euc n | p.2 ∈ nazarovUniqueFlap r p.1 i} =
        {p | p.2 ∈ nazarovFlap r (p.1 i)} \
          ⋃ j ∈ Finset.univ.erase i, {p | p.2 ∈ nazarovFlap r (p.1 j)} := by
      ext p; simp [nazarovUniqueFlap]
    rw [heq]
    exact (hflap i).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hflap j)
  have heq : {p : (Fin N → Euc n) × Euc n | p.2 ∈ nazarovUniqueUnion r p.1} =
      ⋃ i : Fin N, {p | p.2 ∈ nazarovUniqueFlap r p.1 i} := by ext p; simp [nazarovUniqueUnion]
  rw [heq]
  exact MeasurableSet.iUnion hunique

theorem measurableSet_uncurry_nazarovHighDegreeFlaps (n N : ℕ) (r : ℝ) (q : ℕ) :
    MeasurableSet {p : (Fin N → Euc n) × Euc n | p.2 ∈ nazarovHighDegreeFlaps r p.1 q} := by
  have hflap : ∀ i : Fin N, MeasurableSet
      {p : (Fin N → Euc n) × Euc n | p.2 ∈ nazarovFlap r (p.1 i)} := fun i ↦
    (measurableSet_closedBall.preimage measurable_snd).diff
      (measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const)
  have heq : {p : (Fin N → Euc n) × Euc n | p.2 ∈ nazarovHighDegreeFlaps r p.1 q} =
      ⋃ (T : Finset (Fin N)) (_ : q ≤ T.card), ⋂ i ∈ T, {p | p.2 ∈ nazarovFlap r (p.1 i)} := by
    ext p; simp [nazarovHighDegreeFlaps, nazarovFlapInter]
  rw [heq]
  exact MeasurableSet.iUnion fun T ↦ MeasurableSet.iUnion fun _ ↦
    Finset.measurableSet_biInter T fun i _ ↦ hflap i

@[fun_prop]
theorem measurable_gaussianVol_nazarovUniqueUnion (n N : ℕ) (r : ℝ) :
    Measurable fun g : Fin N → Euc n ↦ gaussianVol (nazarovUniqueUnion r g) :=
  ENNReal.measurable_toReal.comp
    (measurable_measure_prodMk_left (measurableSet_uncurry_nazarovUniqueUnion n N r))

/-! ### Lemma 11 (`lemma:flaps-vs-dog-ears`, `nazarov.tex:321-327`) -/

private theorem bernoulli_one_sub_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * u ≤ (1 - u) ^ k
  | 0 => by simp
  | k + 1 => by
      have hmul := mul_le_mul_of_nonneg_right (bernoulli_one_sub_pow hu0 hu1 k)
        (by linarith : 0 ≤ 1 - u)
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg u]

/-- **Lemma 11 (`lemma:flaps-vs-dog-ears`, `nazarov.tex:321-327`)**:
for $n \ge 1$, $c_1 > 0$, $2 c_1 < N$, and $r = \mathrm{nazarovRadius}\ n\ N\ c_1$,
$\mathbb{E}_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}\!\left[\mathrm{Vol}\!\left(\bigsqcup_{i=1}^N
\boldsymbol{U}_i\right)\right] \ge \left(\frac{2}{c_1} - 2\right)
\mathbb{E}_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}\!\left[\mathrm{Vol}\!\left(\bigcup_{|T| \ge 2}
\boldsymbol{F}_T\right)\right]$. -/
theorem flaps_vs_dog_ears {n N : ℕ} (hn : 1 ≤ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcN : 2 * c₁ < (N : ℝ)) :
    (2 / c₁ - 2) *
        ∫ g, gaussianVol (nazarovHighDegreeFlaps (nazarovRadius n N c₁) g 2)
          ∂nazarovDraw n N ≤
      ∫ g, gaussianVol (nazarovUniqueUnion (nazarovRadius n N c₁) g) ∂nazarovDraw n N := by
  set r := nazarovRadius n N c₁
  have hr_pos : 0 < r := nazarovRadius_pos hn hc₁ hcN
  have hN_pos : 0 < (N : ℝ) := by linarith
  rcases le_or_gt 1 c₁ with hc1_ge | hc1_lt
  · have hcoef_nonpos : 2 / c₁ - 2 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hc₁]; linarith
    exact (mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos
      (integral_nonneg fun _ ↦ measureReal_nonneg)).trans
      (integral_nonneg fun _ ↦ measureReal_nonneg)
  have hcoef_pos : 0 < 2 / c₁ - 2 := by rw [sub_pos, lt_div_iff₀ hc₁]; linarith
  rw [integral_gaussianVol_eq (measurableSet_uncurry_nazarovHighDegreeFlaps n N r 2),
    integral_gaussianVol_eq (measurableSet_uncurry_nazarovUniqueUnion n N r),
    ← integral_const_mul]
  refine integral_mono
    ((integrable_prob_of_uncurry (measurableSet_uncurry_nazarovHighDegreeFlaps n N r 2)).const_mul
      _)
    (integrable_prob_of_uncurry (measurableSet_uncurry_nazarovUniqueUnion n N r)) fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · have hemp : {g : Fin N → Euc n | (0 : Euc n) ∈ nazarovHighDegreeFlaps r g 2} = ∅ := by
      ext g
      simp only [mem_ofPred_eq, nazarovHighDegreeFlaps, mem_iUnion, mem_empty_iff_false, iff_false,
        not_exists]
      intro T hT hmem
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
      exact ((mem_iInter₂.1 hmem) i hi).2 (by simp [nazarovHalfspace, hr_pos.le])
    rw [hemp, measureReal_empty, mul_zero]
    exact measureReal_nonneg
  by_cases hball : ‖x‖ ≤ √(n : ℝ)
  · have hdog_prob : (nazarovDraw n N).real {g | x ∈ nazarovHighDegreeFlaps r g 2} ≤
        ((N : ℝ) ^ 2 / 2) * (1 - stdPhi (r / ‖x‖)) ^ 2 := by
      by_cases h2N : 2 ≤ N
      · have hx_ball : x ∈ closedBall (0 : Euc n) √(n : ℝ) := by simpa using hball
        have hset : {g : Fin N → Euc n | x ∈ nazarovHighDegreeFlaps r g 2} =
            ⋃ S ∈ (univ : Finset (Fin N)).powersetCard 2,
              {g : Fin N → Euc n | ∀ i ∈ S, x ∈ nazarovFlap r (g i)} := by
          ext g
          simp only [mem_ofPred_eq, nazarovHighDegreeFlaps, nazarovFlapInter, mem_iUnion,
            Finset.mem_powersetCard, Finset.subset_univ, true_and, mem_iInter]
          exact ⟨fun ⟨T, hT, hm⟩ ↦ let ⟨S, hST, hSc⟩ := Finset.exists_subset_card_eq hT
            ⟨S, hSc, fun i hi ↦ hm i (hST hi)⟩,
            fun ⟨S, hSc, hm⟩ ↦ ⟨S, hSc.ge, hm⟩⟩
        rw [hset]
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        have hterm : ∀ S ∈ (univ : Finset (Fin N)).powersetCard 2,
            (nazarovDraw n N).real {g : Fin N → Euc n | ∀ i ∈ S, x ∈ nazarovFlap r (g i)} =
              (1 - stdPhi (r / ‖x‖)) ^ 2 := fun S hS ↦ by
          have hScard : S.card = 2 := (Finset.mem_powersetCard.1 hS).2
          have hrew : {g : Fin N → Euc n | ∀ i ∈ S, x ∈ nazarovFlap r (g i)} =
              {g : Fin N → Euc n | ∀ i ∈ S, g i ∈ ({v : Euc n | x ∈ nazarovHalfspace r v})ᶜ} := by
            ext g; simp [nazarovFlap, hx_ball]
          rw [hrew, nazarovDraw, prob_pi_forall_mem (gaussianMeasure n) S
            (fun _ _ ↦ (measurableSet_mem_nazarovHalfspace x r).compl)]
          have hval : (gaussianMeasure n).real ({v : Euc n | x ∈ nazarovHalfspace r v})ᶜ =
              1 - stdPhi (r / ‖x‖) := prob_notMem_nazarovHalfspace hx0 r
          simp [hval, hScard]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using choose_le_pow_div_factorial N 2)
          (sq_nonneg _)
      · have hemp : {g : Fin N → Euc n | x ∈ nazarovHighDegreeFlaps r g 2} = ∅ := by
          ext g
          simp only [mem_ofPred_eq, nazarovHighDegreeFlaps, Set.mem_iUnion,
            Set.mem_empty_iff_false, iff_false, not_exists]
          intro T hT _; have := T.card_le_univ; rw [Fintype.card_fin] at this; omega
        rw [hemp, measureReal_empty]
        positivity
    set p := stdPhi (r / ‖x‖)
    have hp_ge : 1 - c₁ / (N : ℝ) ≤ p := by
      rw [← stdPhi_nazarovRadius hn hc₁ (by linarith)]
      exact (monotone_cdf _) (div_le_div_of_nonneg_left hr_pos.le (norm_pos_iff.2 hx0) hball)
    have hp_le1 : p ≤ 1 := cdf_le_one _ _
    have h1_sub_p : 1 - p ≤ c₁ / (N : ℝ) := by linarith
    have hbern : 1 - c₁ ≤ p ^ (N - 1) := by
      have hu0 : 0 ≤ c₁ / (N : ℝ) := div_nonneg hc₁.le hN_pos.le
      have hu1 : c₁ / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
      calc 1 - c₁ ≤ 1 - ((N - 1 : ℕ) : ℝ) * (c₁ / (N : ℝ)) := by
            have := mul_le_mul_of_nonneg_right
              (show ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.sub_le N 1) hu0
            rw [mul_div_cancel₀ _ hN_pos.ne'] at this; linarith
        _ ≤ (1 - c₁ / (N : ℝ)) ^ (N - 1) := bernoulli_one_sub_pow hu0 hu1 (N - 1)
        _ ≤ p ^ (N - 1) := pow_le_pow_left₀ (by linarith) hp_ge (N - 1)
    rw [prob_mem_nazarovUniqueUnion hx0 r]
    simp only [hball, ↓reduceIte]
    calc (2 / c₁ - 2) * (nazarovDraw n N).real {g | x ∈ nazarovHighDegreeFlaps r g 2}
        ≤ (2 / c₁ - 2) * (((N : ℝ) ^ 2 / 2) * (1 - p) ^ 2) :=
          mul_le_mul_of_nonneg_left hdog_prob hcoef_pos.le
      _ = ((2 * (1 - c₁) / c₁) * ((N : ℝ) ^ 2 / 2) * (1 - p)) * (1 - p) := by field_simp
      _ ≤ ((2 * (1 - c₁) / c₁) * ((N : ℝ) ^ 2 / 2) * (1 - p)) * (c₁ / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_sub_p
            (mul_nonneg (mul_nonneg (div_nonneg (by linarith) hc₁.le) (by positivity))
              (by linarith))
      _ = (N : ℝ) * (1 - p) * (1 - c₁) := by field_simp
      _ ≤ (N : ℝ) * ((1 - p) * p ^ (N - 1)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hbern (mul_nonneg hN_pos.le (by linarith))
  · rw [prob_mem_nazarovUniqueUnion hx0 r]
    simp only [hball, ↓reduceIte]
    have hx_nball : x ∉ closedBall (0 : Euc n) √(n : ℝ) := by simpa using hball
    have hemp : {g : Fin N → Euc n | x ∈ nazarovHighDegreeFlaps r g 2} = ∅ := by
      ext g
      simp only [mem_ofPred_eq, nazarovHighDegreeFlaps, nazarovFlapInter, mem_iUnion,
        mem_empty_iff_false, iff_false, not_exists]
      intro T hT hmem
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
      exact hx_nball ((mem_iInter₂.1 hmem) i hi).1
    rw [hemp, measureReal_empty, mul_zero]

end Papers.arxiv_2410_17958
