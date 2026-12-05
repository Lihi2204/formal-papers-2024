module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm 2 and Slater-Point Reduction

Formalization of Algorithm 2, Theorem `\label{th:interior starting}`, and Proposition
`\label{prop:problequiv}` from Section 4 of Lampariello–Sagratella–Sasso–Shikhman
(`arXiv:2401.13831`) under standard Lean axioms.

## Main declarations

- Disagreement active-equality index set and Algorithm 2 point:
  `Papers.arxiv_2401_13831.badDisagIndices`,
  `Papers.arxiv_2401_13831.goodDisagIndices`,
  `Papers.arxiv_2401_13831.algTwoPoint`,
  `Papers.arxiv_2401_13831.exists_slater_or_subset_efficient`.
- Classification by `|\overline{J}|`:
  `Papers.arxiv_2401_13831.isSlaterPoint_algTwoPoint_of_badDisagIndices_empty`,
  `Papers.arxiv_2401_13831.satisfiesDisagSlater_of_badDisagIndices_empty`,
  `Papers.arxiv_2401_13831.weaklyEfficient_of_badDisagIndices_nonempty`,
  `Papers.arxiv_2401_13831.weaklyEfficient_of_card_badDisagIndices_pos`,
  `Papers.arxiv_2401_13831.efficient_of_card_badDisagIndices_eq`.
- Reduced multi-objective problem:
  `Papers.arxiv_2401_13831.reducedFeasibleSet`,
  `Papers.arxiv_2401_13831.reducedDisagFeasibleSet`,
  `Papers.arxiv_2401_13831.reducedDisagFeasibleSet_eq`,
  `Papers.arxiv_2401_13831.satisfiesDisagSlater_reduced`,
  `Papers.arxiv_2401_13831.badDisagIndices_reduced_eq_empty`,
  `Papers.arxiv_2401_13831.efficient_disag_iff_reduced`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 4, lines 1407–1524):
  `\label{alg:two}`, reduced problem `\eqref{eq:mobj reduced}`,
  and `\label{prop:problequiv}`.

## Formalization Notes

In `\label{th:interior starting}` (iii), the source prints `|J| = m`; the mathematically intended
hypothesis is `|\overline{J}| = m`, formalized here as
`(badDisagIndices K f a).card = Fintype.card ι`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set

/-! ### Finite convex-combination helpers for `[AddCommMonoid E]` -/

section ConvexFinsetAvg

private lemma convex_sum_mem_of_nonneg_sum_one {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) (s : Finset ι) :
    ∀ (w : ι → ℝ) (z : ι → E), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      (∀ i ∈ s, z i ∈ K) → ∑ i ∈ s, w i • z i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro w z _ hw _
      simp at hw
  | @insert j s hj ih =>
      intro w z hw_nn hw_sum hz_mem
      have hj_nn : 0 ≤ w j := hw_nn j (Finset.mem_insert_self j s)
      have hs_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)
      have hsum_split : w j + ∑ i ∈ s, w i = 1 := by
        simpa [Finset.sum_insert hj] using hw_sum
      have hs_sum_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hs_nn
      rw [Finset.sum_insert hj]
      rcases eq_or_lt_of_le hs_sum_nn with hzero | hpos
      · have hw_zero : ∀ i ∈ s, w i = 0 := fun i hi ↦
          le_antisymm (by
            have hle := Finset.single_le_sum hs_nn hi
            linarith) (hs_nn i hi)
        have hwj_one : w j = 1 := by linarith
        have hsz : ∑ i ∈ s, w i • z i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hw_zero i hi]
        rw [hwj_one, one_smul, hsz, add_zero]
        exact hz_mem j (Finset.mem_insert_self j s)
      · let S := ∑ i ∈ s, w i
        have hS_pos : 0 < S := hpos
        have hsub_mem : ∑ i ∈ s, (w i / S) • z i ∈ K :=
          ih (fun i ↦ w i / S) z (fun i hi ↦ div_nonneg (hs_nn i hi) hS_pos.le)
            (by rw [← Finset.sum_div]; exact div_self hS_pos.ne')
            (fun i hi ↦ hz_mem i (Finset.mem_insert_of_mem hi))
        have hscaled : S • ∑ i ∈ s, (w i / S) • z i = ∑ i ∈ s, w i • z i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
        rw [← hscaled]
        exact hK (hz_mem j (Finset.mem_insert_self j s)) hsub_mem hj_nn hS_pos.le hsum_split

private lemma convexOn_map_sum_le_of_nonneg_sum_one {E ι : Type*} [AddCommMonoid E]
    [Module ℝ E] {K : Set E} {g : E → ℝ} (hg : ConvexOn ℝ K g) (s : Finset ι) :
    ∀ (w : ι → ℝ) (z : ι → E), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      (∀ i ∈ s, z i ∈ K) → g (∑ i ∈ s, w i • z i) ≤ ∑ i ∈ s, w i * g (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro w z _ hw _
      simp at hw
  | @insert j s hj ih =>
      intro w z hw_nn hw_sum hz_mem
      have hj_nn : 0 ≤ w j := hw_nn j (Finset.mem_insert_self j s)
      have hs_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)
      have hsum_split : w j + ∑ i ∈ s, w i = 1 := by
        simpa [Finset.sum_insert hj] using hw_sum
      have hs_sum_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hs_nn
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      rcases eq_or_lt_of_le hs_sum_nn with hzero | hpos
      · have hw_zero : ∀ i ∈ s, w i = 0 := fun i hi ↦
          le_antisymm (by
            have hle := Finset.single_le_sum hs_nn hi
            linarith) (hs_nn i hi)
        have hwj_one : w j = 1 := by linarith
        have hsz : ∑ i ∈ s, w i • z i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hw_zero i hi]
        have hsg : ∑ i ∈ s, w i * g (z i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hw_zero i hi]
        rw [hwj_one, one_smul, one_mul, hsz, hsg, add_zero, add_zero]
      · let S := ∑ i ∈ s, w i
        have hS_pos : 0 < S := hpos
        have hsub_mem : ∑ i ∈ s, (w i / S) • z i ∈ K :=
          convex_sum_mem_of_nonneg_sum_one hg.1 s (fun i ↦ w i / S) z
            (fun i hi ↦ div_nonneg (hs_nn i hi) hS_pos.le)
            (by rw [← Finset.sum_div]; exact div_self hS_pos.ne')
            (fun i hi ↦ hz_mem i (Finset.mem_insert_of_mem hi))
        have hsub_le : g (∑ i ∈ s, (w i / S) • z i) ≤ ∑ i ∈ s, (w i / S) * g (z i) :=
          ih (fun i ↦ w i / S) z (fun i hi ↦ div_nonneg (hs_nn i hi) hS_pos.le)
            (by rw [← Finset.sum_div]; exact div_self hS_pos.ne')
            (fun i hi ↦ hz_mem i (Finset.mem_insert_of_mem hi))
        have hscaled : S • ∑ i ∈ s, (w i / S) • z i = ∑ i ∈ s, w i • z i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
        have hcomb := hg.2 (hz_mem j (Finset.mem_insert_self j s)) hsub_mem
          hj_nn hS_pos.le hsum_split
        simp only [smul_eq_mul] at hcomb
        rw [hscaled] at hcomb
        have hmul : S * g (∑ i ∈ s, (w i / S) • z i) ≤ S * ∑ i ∈ s, (w i / S) * g (z i) :=
          mul_le_mul_of_nonneg_left hsub_le hS_pos.le
        have hS_sum : S * ∑ i ∈ s, (w i / S) * g (z i) = ∑ i ∈ s, w i * g (z i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc S * ((w i / S) * g (z i)) = (S * (w i / S)) * g (z i) := by ring
            _ = w i * g (z i) := by rw [mul_div_cancel₀ _ hS_pos.ne']
        linarith

end ConvexFinsetAvg

/-! ### Algorithm 2 active-equality index set and averaged point -/

section AlgorithmTwo

variable {E ι : Type*} [Fintype ι]

/-- The index set `\overline{J} = {j | ∀ x ∈ disagFeasibleSet K f a, f x j = a j}` produced
by Algorithm 2. -/
noncomputable def badDisagIndices (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun j ↦ ∀ x ∈ disagFeasibleSet K f a, f x j = a j)
    (Classical.decPred _) Finset.univ

/-- Definitional equality for `badDisagIndices`. -/
theorem badDisagIndices_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    badDisagIndices K f a =
      @Finset.filter ι (fun j ↦ ∀ x ∈ disagFeasibleSet K f a, f x j = a j)
        (Classical.decPred _) Finset.univ := (rfl)

/-- Membership characterization for `badDisagIndices`. -/
@[simp, grind =]
theorem mem_badDisagIndices_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {j : ι} :
    j ∈ badDisagIndices K f a ↔ ∀ x ∈ disagFeasibleSet K f a, f x j = a j := by
  simp [badDisagIndices]

/-- Non-membership in `badDisagIndices` is equivalent to strict disagreement feasibility on
coordinate `j`. -/
theorem notMem_badDisagIndices_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {j : ι} :
    j ∉ badDisagIndices K f a ↔ ∃ x ∈ disagFeasibleSet K f a, f x j < a j := by
  rw [mem_badDisagIndices_iff]
  push Not
  refine ⟨fun ⟨x, hx, hne⟩ ↦ ⟨x, hx, lt_of_le_of_ne ((mem_disagFeasibleSet_iff.mp hx).2 j) hne⟩,
    fun ⟨x, hx, hlt⟩ ↦ ⟨x, hx, hlt.ne⟩⟩

/-- The complementary index set `{j | j ∉ badDisagIndices K f a}` of non-equality coordinates. -/
noncomputable def goodDisagIndices (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun j ↦ j ∉ badDisagIndices K f a)
    (Classical.decPred _) Finset.univ

/-- Definitional equality for `goodDisagIndices`. -/
theorem goodDisagIndices_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    goodDisagIndices K f a =
      @Finset.filter ι (fun j ↦ j ∉ badDisagIndices K f a)
        (Classical.decPred _) Finset.univ := (rfl)

/-- Membership characterization for `goodDisagIndices`. -/
@[simp, grind =]
theorem mem_goodDisagIndices_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {j : ι} :
    j ∈ goodDisagIndices K f a ↔ j ∉ badDisagIndices K f a := by
  simp [goodDisagIndices]

/-- Cardinality of `goodDisagIndices K f a`. -/
theorem card_goodDisagIndices (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    (goodDisagIndices K f a).card = Fintype.card ι - (badDisagIndices K f a).card := by
  classical
  have heq : goodDisagIndices K f a = (badDisagIndices K f a)ᶜ := by
    ext j
    simp
  rw [heq, Finset.card_compl]

/-- Characterization of `badDisagIndices K f a = ∅`. -/
theorem badDisagIndices_eq_empty_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} :
    badDisagIndices K f a = ∅ ↔ ∀ j, ∃ x ∈ disagFeasibleSet K f a, f x j < a j := by
  simp only [Finset.eq_empty_iff_forall_notMem, notMem_badDisagIndices_iff]

/-- Characterization of `badDisagIndices K f a = Finset.univ`. -/
theorem badDisagIndices_eq_univ_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} :
    badDisagIndices K f a = Finset.univ ↔ ∀ x ∈ disagFeasibleSet K f a, f x = a := by
  simp only [Finset.eq_univ_iff_forall, mem_badDisagIndices_iff]
  exact ⟨fun h x hx ↦ funext fun j ↦ h j x hx, fun h j x hx ↦ congr_fun (h x hx) j⟩

/-- Cardinality characterization `(badDisagIndices K f a).card = Fintype.card ι`. -/
theorem card_badDisagIndices_eq_card_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} :
    (badDisagIndices K f a).card = Fintype.card ι ↔ badDisagIndices K f a = Finset.univ :=
  ⟨Finset.eq_univ_of_card _, fun h ↦ by rw [h, Finset.card_univ]⟩

/-- When `badDisagIndices K f a ≠ Finset.univ`, `disagFeasibleSet K f a` is nonempty. -/
theorem disagFeasibleSet_nonempty_of_badDisagIndices_ne_univ {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} (hne : badDisagIndices K f a ≠ Finset.univ) :
    (disagFeasibleSet K f a).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  apply hne
  ext j
  simp [hemp]

/-- The averaged point `\overline{x} = (m - |\overline{J}|)⁻¹ ∑_{j ∉ \overline{J}} x^j`
returned by Algorithm 2. -/
noncomputable def algTwoPoint [AddCommMonoid E] [Module ℝ E] (K : Set E) (f : E → ι → ℝ)
    (a : ι → ℝ) (xChoice : ι → E) : E :=
  (1 / ((goodDisagIndices K f a).card : ℝ)) • ∑ j ∈ goodDisagIndices K f a, xChoice j

/-- Definitional equality for `algTwoPoint`. -/
theorem algTwoPoint_def [AddCommMonoid E] [Module ℝ E] (K : Set E) (f : E → ι → ℝ)
    (a : ι → ℝ) (xChoice : ι → E) :
    algTwoPoint K f a xChoice =
      (1 / ((goodDisagIndices K f a).card : ℝ)) • ∑ j ∈ goodDisagIndices K f a, xChoice j :=
  (rfl)

/-- Evaluation lemma for `algTwoPoint`. -/
@[simp, grind =]
theorem algTwoPoint_apply [AddCommMonoid E] [Module ℝ E] (K : Set E) (f : E → ι → ℝ)
    (a : ι → ℝ) (xChoice : ι → E) :
    algTwoPoint K f a xChoice =
      (1 / ((goodDisagIndices K f a).card : ℝ)) • ∑ j ∈ goodDisagIndices K f a, xChoice j :=
  (rfl)

/-- When `badDisagIndices K f a ≠ Finset.univ`, Algorithm 2's point `algTwoPoint` belongs to `K`
and strictly satisfies all disagreement constraints outside `badDisagIndices K f a`. -/
theorem algTwoPoint_mem_and_lt [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j))
    (hne : badDisagIndices K f a ≠ Finset.univ) {xChoice : ι → E}
    (hxChoice : ∀ j ∉ badDisagIndices K f a,
      xChoice j ∈ disagFeasibleSet K f a ∧ f (xChoice j) j < a j) :
    algTwoPoint K f a xChoice ∈ K ∧
      ∀ j ∉ badDisagIndices K f a, f (algTwoPoint K f a xChoice) j < a j := by
  let s : Finset ι := goodDisagIndices K f a
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext j
    have hj : j ∉ s := by simp [hemp]
    simpa [s] using hj
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  let w : ι → ℝ := fun _ ↦ 1 / (s.card : ℝ)
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ div_nonneg zero_le_one hs_pos.le
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel hs_pos.ne'
  have hx_memK : ∀ i ∈ s, xChoice i ∈ K := fun i hi ↦
    disagFeasibleSet_subset (hxChoice i (mem_goodDisagIndices_iff.mp hi)).1
  have havg_eq : algTwoPoint K f a xChoice = ∑ i ∈ s, w i • xChoice i := by
    rw [algTwoPoint_apply, Finset.smul_sum]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [havg_eq]
    exact convex_sum_mem_of_nonneg_sum_one hK s w xChoice hw_nn hw_sum hx_memK
  · rw [havg_eq]
    have hle := convexOn_map_sum_le_of_nonneg_sum_one (hf j) s w xChoice hw_nn hw_sum hx_memK
    have hj_mem : j ∈ s := mem_goodDisagIndices_iff.mpr hj
    have hlt_sum : ∑ i ∈ s, w i * f (xChoice i) j < ∑ i ∈ s, w i * a j := by
      refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨j, hj_mem, ?_⟩
      · have hfi : f (xChoice i) j ≤ a j :=
          (mem_disagFeasibleSet_iff.mp (hxChoice i (mem_goodDisagIndices_iff.mp hi)).1).2 j
        exact mul_le_mul_of_nonneg_left hfi (hw_nn i hi)
      · have hwj_pos : 0 < w j := div_pos zero_lt_one hs_pos
        exact mul_lt_mul_of_pos_left (hxChoice j hj).2 hwj_pos
    have hsum_a : ∑ i ∈ s, w i * a j = a j := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    linarith

/-- Algorithm 2 either certifies `badDisagIndices K f a = Finset.univ`
(so every point of `disagFeasibleSet K f a` is Pareto optimal) or yields choices `xChoice`
whose average `algTwoPoint` belongs to `K` and satisfies `f · j < a j` for all
`j ∉ badDisagIndices K f a`. -/
theorem exists_slater_or_subset_efficient [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {f : E → ι → ℝ} {a : ι → ℝ} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) :
    (badDisagIndices K f a = Finset.univ ∧
      ∀ x ∈ disagFeasibleSet K f a, Multiobjective.IsEfficient K f x) ∨
      ∃ xChoice : ι → E,
        (∀ j ∉ badDisagIndices K f a,
          xChoice j ∈ disagFeasibleSet K f a ∧ f (xChoice j) j < a j) ∧
        algTwoPoint K f a xChoice ∈ K ∧
        ∀ j ∉ badDisagIndices K f a, f (algTwoPoint K f a xChoice) j < a j := by
  by_cases hJ : badDisagIndices K f a = Finset.univ
  · refine Or.inl ⟨hJ, fun xHat hxHat ↦ Multiobjective.isEfficient_iff_eq_of_le.mpr
      ⟨disagFeasibleSet_subset hxHat, fun x hxK hle ↦ ?_⟩⟩
    have hx_feas : x ∈ disagFeasibleSet K f a := mem_disagFeasibleSet_iff.mpr ⟨hxK, fun j ↦
      (hle j).trans ((mem_disagFeasibleSet_iff.mp hxHat).2 j)⟩
    have hfun := badDisagIndices_eq_univ_iff.mp hJ
    rw [hfun x hx_feas, hfun xHat hxHat]
  · refine Or.inr ?_
    have hex : ∀ j, ∃ x : E,
        j ∉ badDisagIndices K f a → x ∈ disagFeasibleSet K f a ∧ f x j < a j := by
      intro j
      by_cases hj : j ∈ badDisagIndices K f a
      · exact ⟨0, fun h ↦ absurd hj h⟩
      · obtain ⟨x, hx, hlt⟩ := notMem_badDisagIndices_iff.mp hj
        exact ⟨x, fun _ ↦ ⟨hx, hlt⟩⟩
    choose xChoice hxChoice using hex
    exact ⟨xChoice, hxChoice, algTwoPoint_mem_and_lt hK hf hJ hxChoice⟩

end AlgorithmTwo

/-! ### Classification by `|\overline{J}|` -/

section InteriorStarting

variable {E ι : Type*} [Fintype ι]

/-- `\label{th:interior starting}` (i): if `badDisagIndices K f a = ∅` and `[Nonempty ι]`,
Algorithm 2's point `algTwoPoint` is a Slater point for `\eqref{eq:ineq}`. -/
theorem isSlaterPoint_algTwoPoint_of_badDisagIndices_empty [Nonempty ι] [AddCommMonoid E]
    [Module ℝ E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hJ : badDisagIndices K f a = ∅)
    {xChoice : ι → E}
    (hxChoice : ∀ j, xChoice j ∈ disagFeasibleSet K f a ∧ f (xChoice j) j < a j) :
    IsSlaterPoint K f a (algTwoPoint K f a xChoice) := by
  have hne : badDisagIndices K f a ≠ Finset.univ := by
    rw [hJ]
    exact (Finset.univ_nonempty (α := ι)).ne_empty.symm
  have hres := algTwoPoint_mem_and_lt hK hf hne fun j _ ↦ hxChoice j
  exact isSlaterPoint_iff.mpr ⟨hres.1, fun j ↦ hres.2 j (by simp [hJ])⟩

/-- `\label{th:interior starting}` (i) (existence form): if `badDisagIndices K f a = ∅` and
`[Nonempty ι]`, the disagreement system `\eqref{eq:ineq}` satisfies the Slater condition. -/
theorem satisfiesDisagSlater_of_badDisagIndices_empty [Nonempty ι] [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hJ : badDisagIndices K f a = ∅) :
    SatisfiesDisagSlater K f a := by
  have hex : ∀ j, ∃ x ∈ disagFeasibleSet K f a, f x j < a j :=
    badDisagIndices_eq_empty_iff.mp hJ
  choose xChoice hxChoice using hex
  have hsl := isSlaterPoint_algTwoPoint_of_badDisagIndices_empty hK hf hJ hxChoice
  exact satisfiesDisagSlater_iff.mpr ⟨algTwoPoint K f a xChoice, isSlaterPoint_iff.mp hsl⟩

/-- Whenever `badDisagIndices K f a` is nonempty, every point of `disagFeasibleSet K f a` is
weakly Pareto optimal for `\eqref{eq:mobj}`. -/
theorem weaklyEfficient_of_badDisagIndices_nonempty {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    (hne : (badDisagIndices K f a).Nonempty) {x : E} (hx : x ∈ disagFeasibleSet K f a) :
    Multiobjective.IsWeaklyEfficient K f x := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hns : ¬ SatisfiesDisagSlater K f a := by
    intro hsl
    obtain ⟨xBar, hxBarK, hxBar_lt⟩ := satisfiesDisagSlater_iff.mp hsl
    have hxBar_feas : xBar ∈ disagFeasibleSet K f a :=
      mem_disagFeasibleSet_iff.mpr ⟨hxBarK, fun j ↦ (hxBar_lt j).le⟩
    have heq := mem_badDisagIndices_iff.mp hj₀ xBar hxBar_feas
    exact (hxBar_lt j₀).ne heq
  exact weaklyEfficient_of_not_satisfiesDisagSlater hns hx

/-- `\label{th:interior starting}` (ii): if `0 < (badDisagIndices K f a).card`, every point of
`disagFeasibleSet K f a` is weakly Pareto optimal. -/
theorem weaklyEfficient_of_card_badDisagIndices_pos {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    (hpos : 0 < (badDisagIndices K f a).card) {x : E} (hx : x ∈ disagFeasibleSet K f a) :
    Multiobjective.IsWeaklyEfficient K f x :=
  weaklyEfficient_of_badDisagIndices_nonempty (Finset.card_pos.mp hpos) hx

/-- `\label{th:interior starting}` (iii): if `(badDisagIndices K f a).card = Fintype.card ι`
(source typo `|J| = m` for `|\overline{J}| = m`), every point of `disagFeasibleSet K f a` is
Pareto optimal. -/
theorem efficient_of_card_badDisagIndices_eq {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    (hcard : (badDisagIndices K f a).card = Fintype.card ι)
    {x : E} (hx : x ∈ disagFeasibleSet K f a) :
    Multiobjective.IsEfficient K f x := by
  have hfun := badDisagIndices_eq_univ_iff.mp (card_badDisagIndices_eq_card_iff.mp hcard)
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr
    ⟨disagFeasibleSet_subset hx, fun y hyK hle ↦ ?_⟩
  have hy_feas : y ∈ disagFeasibleSet K f a := mem_disagFeasibleSet_iff.mpr ⟨hyK, fun j ↦
    (hle j).trans ((mem_disagFeasibleSet_iff.mp hx).2 j)⟩
  rw [hfun y hy_feas, hfun x hx]

end InteriorStarting

/-! ### Reduced problem and equivalence -/

section ReducedProblem

variable {E ι : Type*} [Fintype ι]

/-- Feasible set `\widetilde K = {y ∈ K | ∀ j ∈ \overline{J}, f_j(y) ≤ a_j}` of the reduced
multi-objective problem `\eqref{eq:mobj reduced}`. -/
def reducedFeasibleSet (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) : Set E :=
  {y ∈ K | ∀ j ∈ badDisagIndices K f a, f y j ≤ a j}

/-- Definitional equality for `reducedFeasibleSet`. -/
theorem reducedFeasibleSet_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    reducedFeasibleSet K f a = {y ∈ K | ∀ j ∈ badDisagIndices K f a, f y j ≤ a j} := (rfl)

/-- Membership characterization for `reducedFeasibleSet`. -/
@[simp, grind =]
theorem mem_reducedFeasibleSet_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {x : E} :
    x ∈ reducedFeasibleSet K f a ↔ x ∈ K ∧ ∀ j ∈ badDisagIndices K f a, f x j ≤ a j := Iff.rfl

/-- `reducedFeasibleSet K f a` is contained in `K`. -/
theorem reducedFeasibleSet_subset {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} :
    reducedFeasibleSet K f a ⊆ K := fun _ hx ↦ hx.1

/-- `disagFeasibleSet K f a` is contained in `reducedFeasibleSet K f a`. -/
theorem disagFeasibleSet_subset_reducedFeasibleSet {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} :
    disagFeasibleSet K f a ⊆ reducedFeasibleSet K f a := fun _ hx ↦
  let ⟨hxK, hfa⟩ := mem_disagFeasibleSet_iff.mp hx
  mem_reducedFeasibleSet_iff.mpr ⟨hxK, fun j _ ↦ hfa j⟩

/-- `reducedFeasibleSet K f a` is convex when `K` is convex and each `f · j` is convex on `K`. -/
theorem convex_reducedFeasibleSet [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) :
    Convex ℝ (reducedFeasibleSet K f a) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  refine mem_reducedFeasibleSet_iff.mpr ⟨hK hx.1 hy.1 hc₁ hc₂ hsum, fun j hj ↦ ?_⟩
  have hfj := (hf j).2 hx.1 hy.1 hc₁ hc₂ hsum
  simp only [smul_eq_mul] at hfj
  have hsum_a : c₁ * a j + c₂ * a j = a j := by linear_combination a j * hsum
  have hcomb_a : c₁ * f x j + c₂ * f y j ≤ c₁ * a j + c₂ * a j :=
    add_le_add (mul_le_mul_of_nonneg_left (hx.2 j hj) hc₁)
      (mul_le_mul_of_nonneg_left (hy.2 j hj) hc₂)
  linarith

/-- `reducedFeasibleSet K f a` is closed when `K` is closed and each `f · j` is continuous on `K`.
-/
theorem isClosed_reducedFeasibleSet [TopologicalSpace E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    (hK : IsClosed K) (hf : ∀ j, ContinuousOn (fun x ↦ f x j) K) :
    IsClosed (reducedFeasibleSet K f a) := by
  have heq : reducedFeasibleSet K f a =
      K ∩ ⋂ j ∈ badDisagIndices K f a, (K ∩ {x : E | f x j ≤ a j}) := by
    ext x
    simp only [mem_reducedFeasibleSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨hxK, h⟩ ↦ ⟨hxK, fun j hj ↦ ⟨hxK, h j hj⟩⟩,
      fun ⟨hxK, h⟩ ↦ ⟨hxK, fun j hj ↦ (h j hj).2⟩⟩
  rw [heq]
  exact hK.inter (isClosed_biInter fun j _ ↦
    (hf j).preimage_isClosed_of_isClosed hK isClosed_Iic)

/-- Disagreement feasible set `\widetilde F` of the reduced problem `\eqref{eq:mobj reduced}`. -/
def reducedDisagFeasibleSet (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) : Set E :=
  disagFeasibleSet (reducedFeasibleSet K f a)
    (fun x (k : {j : ι // j ∉ badDisagIndices K f a}) ↦ f x k.1)
    (fun k ↦ a k.1)

/-- Definitional equality for `reducedDisagFeasibleSet`. -/
theorem reducedDisagFeasibleSet_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    reducedDisagFeasibleSet K f a =
      disagFeasibleSet (reducedFeasibleSet K f a)
        (fun x (k : {j : ι // j ∉ badDisagIndices K f a}) ↦ f x k.1)
        (fun k ↦ a k.1) := (rfl)

/-- Membership characterization for `reducedDisagFeasibleSet`. -/
@[simp, grind =]
theorem mem_reducedDisagFeasibleSet_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {x : E} :
    x ∈ reducedDisagFeasibleSet K f a ↔
      x ∈ reducedFeasibleSet K f a ∧ ∀ j ∉ badDisagIndices K f a, f x j ≤ a j := by
  simp only [reducedDisagFeasibleSet, mem_disagFeasibleSet_iff, Subtype.forall]

/-- The reduced disagreement feasible set equals the original one: `\widetilde F = F`. -/
theorem reducedDisagFeasibleSet_eq (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    reducedDisagFeasibleSet K f a = disagFeasibleSet K f a := by
  ext x
  rw [mem_reducedDisagFeasibleSet_iff, mem_reducedFeasibleSet_iff, mem_disagFeasibleSet_iff]
  refine ⟨fun ⟨⟨hxK, hbad⟩, hgood⟩ ↦ ⟨hxK, fun j ↦ ?_⟩,
    fun ⟨hxK, hfa⟩ ↦ ⟨⟨hxK, fun j _ ↦ hfa j⟩, fun j _ ↦ hfa j⟩⟩
  by_cases hj : j ∈ badDisagIndices K f a
  · exact hbad j hj
  · exact hgood j hj

/-- The active-equality index set `badDisagIndices` of `\eqref{eq:mobj reduced}` is empty. -/
theorem badDisagIndices_reduced_eq_empty (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ)
    [Fintype {j : ι // j ∉ badDisagIndices K f a}] :
    badDisagIndices (reducedFeasibleSet K f a)
      (fun x (k : {j : ι // j ∉ badDisagIndices K f a}) ↦ f x k.1) (fun k ↦ a k.1) = ∅ := by
  rw [badDisagIndices_eq_empty_iff]
  intro k
  obtain ⟨x, hx, hlt⟩ := notMem_badDisagIndices_iff.mp k.2
  exact ⟨x, by rw [← reducedDisagFeasibleSet_def, reducedDisagFeasibleSet_eq]; exact hx, hlt⟩

/-- When `badDisagIndices K f a ≠ Finset.univ` and `K` and `f · j` are convex, the reduced
multi-objective problem `\eqref{eq:mobj reduced}` automatically satisfies the Slater condition. -/
theorem satisfiesDisagSlater_reduced [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j))
    (hne : badDisagIndices K f a ≠ Finset.univ) :
    SatisfiesDisagSlater (reducedFeasibleSet K f a)
      (fun x (k : {j : ι // j ∉ badDisagIndices K f a}) ↦ f x k.1)
      (fun k ↦ a k.1) := by
  classical
  have hbad_compl : ∃ j : ι, j ∉ badDisagIndices K f a := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  have : Nonempty {j : ι // j ∉ badDisagIndices K f a} :=
    ⟨⟨hbad_compl.choose, hbad_compl.choose_spec⟩⟩
  have hK_red := convex_reducedFeasibleSet (a := a) hK hf
  have hf_red : ∀ k : {j : ι // j ∉ badDisagIndices K f a},
      ConvexOn ℝ (reducedFeasibleSet K f a) (fun x ↦ f x k.1) := fun k ↦
    (hf k.1).subset reducedFeasibleSet_subset hK_red
  have hex : ∀ k : {j : ι // j ∉ badDisagIndices K f a},
      ∃ x ∈ reducedDisagFeasibleSet K f a, f x k.1 < a k.1 := by
    intro k
    obtain ⟨x, hx, hlt⟩ := notMem_badDisagIndices_iff.mp k.2
    exact ⟨x, (reducedDisagFeasibleSet_eq K f a).symm ▸ hx, hlt⟩
  choose xChoice hxChoice using hex
  have hxChoice' : ∀ k : {j : ι // j ∉ badDisagIndices K f a},
      xChoice k ∈ disagFeasibleSet (reducedFeasibleSet K f a)
        (fun x (k : {j : ι // j ∉ badDisagIndices K f a}) ↦ f x k.1) (fun k ↦ a k.1) ∧
      f (xChoice k) k.1 < a k.1 := fun k ↦ by
    rw [← reducedDisagFeasibleSet_def]
    exact hxChoice k
  have hbad_empty := badDisagIndices_reduced_eq_empty K f a
  have hsl :=
    isSlaterPoint_algTwoPoint_of_badDisagIndices_empty hK_red hf_red hbad_empty hxChoice'
  exact satisfiesDisagSlater_iff.mpr ⟨_, isSlaterPoint_iff.mp hsl⟩

/-- Equivalence of Pareto optimality between the original problem `\eqref{eq:mobj}` on
`disagFeasibleSet K f a` and the reduced problem `\eqref{eq:mobj reduced}`. -/
theorem efficient_disag_iff_reduced {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {xHat : E} :
    (xHat ∈ disagFeasibleSet K f a ∧ Multiobjective.IsEfficient K f xHat) ↔
      (xHat ∈ reducedDisagFeasibleSet K f a ∧
        Multiobjective.IsEfficient (reducedFeasibleSet K f a)
          (fun x (k : {j : ι // j ∉ badDisagIndices K f a}) ↦ f x k.1) xHat) := by
  have heq := reducedDisagFeasibleSet_eq K f a
  constructor
  · rintro ⟨hxHat_F, hxHat_P⟩
    refine ⟨heq.symm ▸ hxHat_F, Multiobjective.isEfficient_iff_eq_of_le.mpr
      ⟨disagFeasibleSet_subset_reducedFeasibleSet hxHat_F, fun x hx_red hle ↦ ?_⟩⟩
    have hxK : x ∈ K := (mem_reducedFeasibleSet_iff.mp hx_red).1
    have hle_all : ∀ j, f x j ≤ f xHat j := by
      intro j
      by_cases hj : j ∈ badDisagIndices K f a
      · have h1 : f x j ≤ a j := (mem_reducedFeasibleSet_iff.mp hx_red).2 j hj
        have h2 : f xHat j = a j := mem_badDisagIndices_iff.mp hj xHat hxHat_F
        linarith
      · exact hle ⟨j, hj⟩
    have hfeq := (Multiobjective.isEfficient_iff_eq_of_le.mp hxHat_P).2 x hxK hle_all
    ext k
    exact congr_fun hfeq k.1
  · rintro ⟨hxHat_Ft, hxHat_Pt⟩
    have hxHat_F : xHat ∈ disagFeasibleSet K f a := heq ▸ hxHat_Ft
    refine ⟨hxHat_F, Multiobjective.isEfficient_iff_eq_of_le.mpr
      ⟨disagFeasibleSet_subset hxHat_F, fun x hxK hle ↦ ?_⟩⟩
    have hx_F : x ∈ disagFeasibleSet K f a := mem_disagFeasibleSet_iff.mpr ⟨hxK, fun j ↦
      (hle j).trans ((mem_disagFeasibleSet_iff.mp hxHat_F).2 j)⟩
    have hx_red : x ∈ reducedFeasibleSet K f a := disagFeasibleSet_subset_reducedFeasibleSet hx_F
    have hle_red : ∀ k : {j : ι // j ∉ badDisagIndices K f a}, f x k.1 ≤ f xHat k.1 := fun k ↦
      hle k.1
    have hfeq_red := (Multiobjective.isEfficient_iff_eq_of_le.mp hxHat_Pt).2 x hx_red hle_red
    ext j
    by_cases hj : j ∈ badDisagIndices K f a
    · rw [mem_badDisagIndices_iff.mp hj x hx_F, mem_badDisagIndices_iff.mp hj xHat hxHat_F]
    · exact congr_fun hfeq_red ⟨j, hj⟩

end ReducedProblem

end Papers.arxiv_2401_13831
