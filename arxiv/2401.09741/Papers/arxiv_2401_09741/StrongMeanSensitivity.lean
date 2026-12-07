module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, Xiaojun Huang, "A note on
   weak mean equicontinuity and strong mean sensitivity", arXiv:2401.09741v2,
   https://arxiv.org/abs/2401.09741. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09741.WeakMeanEquicontinuity
public import Papers.arxiv_2401_09741.AlmostWeakMeanEquicontinuity
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Strong Mean Sensitivity and Strong Sensitivity in the Mean

Formalization of Section 5 of Zhongxuan Yang and Xiaojun Huang, *"A note on weak mean
equicontinuity and strong mean sensitivity"*, `arXiv:2401.09741v2` (`main.tex:622–871`):
Borel measurability and four-way equivalence of strong mean sensitivity (Proposition 5.1),
relations with mean sensitivity, strong sensitivity in the mean, and emptiness of
$\mathscr{E}_\varepsilon, \mathscr{E}^*_\varepsilon$ (Remark 5.2, Proposition 5.3),
Auslander–Yorke dichotomies and minimal equivalence (Proposition 5.4, Theorems 5.5, 5.7, 5.9,
Corollaries 5.6, 5.8), two full-support ergodic measures (Theorem 5.10, Corollary 5.11),
factor lifting and minimal transitive subsystems (Propositions 5.12, 5.15, Theorems 5.13–5.14),
invertible minimal asymptoticity dichotomy (Theorem 5.16), and products (Theorem 5.17).

## Formalization Notes

* Proposition 5.15 (`main.tex:823`) assumes transitivity of `(X, T)` as well as `(Y, S)`, but the
  subsystem construction uses only point-transitivity of `(Y, S)` (which with surjectivity of `π`
  yields nonemptiness of `X` and `Y`).
* Theorems 5.5, 5.7, 5.14 and Proposition 5.15 hold under `Dynamics.IsPointTransitive`, matching
  the point-transitivity definition at `main.tex:245`, without requiring
  `Dynamics.IsTopologicallyTransitive`.
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology MeasureTheory

/-! ### Private Helpers -/

section Helpers

private lemma continuous_permDist_avg {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (fun p : X × X ↦
      (∑ i : Fin n, dist (T^[i.1 + 1] p.1) (T^[(σ i).1 + 1] p.2)) / (n : ℝ)) := by
  have hsum : ∀ s : Finset (Fin n), Continuous (fun p : X × X ↦
      ∑ i ∈ s, dist (T^[i.1 + 1] p.1) (T^[(σ i).1 + 1] p.2)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (((hT.iterate (i.1 + 1)).comp continuous_fst).dist
        ((hT.iterate ((σ i).1 + 1)).comp continuous_snd)).add ih
  exact (hsum Finset.univ).div_const _

private lemma bddAbove_weakMeanStep {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) : BddAbove (Set.range fun n : ℕ ↦ weakMeanStep T (n + 1) x y) :=
  ⟨Metric.diam (Set.univ : Set X), by rintro _ ⟨n, rfl⟩; exact weakMeanStep_le_diam T (n + 1) x y⟩

private lemma weakMeanStep_le_supWeakMeanStep {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) {n : ℕ} (hn : 1 ≤ n) (x y : X) : weakMeanStep T n x y ≤ supWeakMeanStep T x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [supWeakMeanStep_def]; exact le_ciSup (bddAbove_weakMeanStep T x y) k

private lemma supWeakMeanStep_comm {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    supWeakMeanStep T x y = supWeakMeanStep T y x := by
  simp only [supWeakMeanStep_def, weakMeanStep_comm]

private lemma supWeakMeanStep_triangle {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y z : X) :
    supWeakMeanStep T x z ≤ supWeakMeanStep T x y + supWeakMeanStep T y z := by
  rw [supWeakMeanStep_def]
  exact ciSup_le fun n ↦ (weakMeanStep_triangle T (n + 1) x y z).trans
    (add_le_add (weakMeanStep_le_supWeakMeanStep T (Nat.succ_pos n) x y)
      (weakMeanStep_le_supWeakMeanStep T (Nat.succ_pos n) y z))

private lemma card_filter_add_ge_le {n r : ℕ} :
    (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + r < n)).card ≤ r :=
  (Finset.card_le_card_of_injOn Fin.val
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.sub_le_of_le_add (by simpa using hi), i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)).trans (by simp [Nat.card_Ico]; omega)

private lemma weakMeanStep_shift_sub_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (n k : ℕ) (x y : X) :
    weakMeanStep T n x y ≤ weakMeanStep T n (T^[k] x) (T^[k] y) +
      2 * (k : ℝ) * Metric.diam (Set.univ : Set X) / (n : ℝ) := by
  let M := Metric.diam (Set.univ : Set X); have hM : 0 ≤ M := Metric.diam_nonneg
  have hbd : ∀ a b : X, dist a b ≤ M := fun a b ↦
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weakMeanStep_zero]
  · rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    let _ : NeZero n := ⟨hn.ne'⟩
    let ck : Equiv.Perm (Fin n) := Equiv.addRight ⟨k % n, Nat.mod_lt k hn⟩
    have hperm_inv : permDistSum dist (fun i : Fin n ↦ T^[i.1 + 1] x)
          (fun i : Fin n ↦ T^[i.1 + 1] y) =
        permDistSum dist (fun i : Fin n ↦ T^[(ck i).1 + 1] x)
          (fun i : Fin n ↦ T^[(ck i).1 + 1] y) := by
      rw [permDistSum_def, permDistSum_def]
      refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦
          (Finset.inf'_le _ (Finset.mem_univ (ck⁻¹.trans (σ.trans ck)))).trans_eq
            (Fintype.sum_equiv ck _ _ fun i ↦ by simp [Equiv.trans_apply]).symm)
        (Finset.le_inf' _ _ fun σ _ ↦
          (Finset.inf'_le _ (Finset.mem_univ (ck.trans (σ.trans ck⁻¹)))).trans_eq
            (Fintype.sum_equiv ck⁻¹ _ _ fun i ↦ by simp [Equiv.trans_apply]).symm)
    rw [hperm_inv, permDistSum_def, permDistSum_def]
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦
        ∑ i : Fin n, dist (T^[i.1 + 1] (T^[k] x)) (T^[(σ i).1 + 1] (T^[k] y)))
    rw [hσ]; refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
    have hck : ∀ (i : Fin n) (z : X), i.1 + k < n →
        T^[i.1 + 1] (T^[k] z) = T^[(ck i).1 + 1] z := fun i z hi ↦ by
      have hci : (ck i).1 = i.1 + k := by
        simp [ck, Fin.val_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hi),
          Nat.mod_eq_of_lt hi]
      rw [← Function.iterate_add_apply, hci, Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    have hterm : ∀ i : Fin n, dist (T^[(ck i).1 + 1] x) (T^[(ck (σ i)).1 + 1] y) ≤
        dist (T^[i.1 + 1] (T^[k] x)) (T^[(σ i).1 + 1] (T^[k] y)) +
          (if i.1 + k < n then (0 : ℝ) else M) +
          (if (σ i).1 + k < n then (0 : ℝ) else M) := fun i ↦ by
      by_cases hi : i.1 + k < n <;> by_cases hj : (σ i).1 + k < n
      · simp only [hi, ↓reduceIte, hj, add_zero, hck i x hi, hck (σ i) y hj, le_refl]
      all_goals
        simp only [hi, ↓reduceIte, hj, add_zero]
        linarith [hbd (T^[(ck i).1 + 1] x) (T^[(ck (σ i)).1 + 1] y), hM,
          dist_nonneg (x := T^[i.1 + 1] (T^[k] x)) (y := T^[(σ i).1 + 1] (T^[k] y))]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hr_bad : (∑ i : Fin n, if i.1 + k < n then (0 : ℝ) else M) ≤ (k : ℝ) * M := by
      simpa [Finset.sum_ite] using
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_filter_add_ge_le) hM
    have hs_bad : (∑ i : Fin n, if (σ i).1 + k < n then (0 : ℝ) else M) ≤ (k : ℝ) * M := by
      rwa [Fintype.sum_equiv σ _ (fun i ↦ if i.1 + k < n then (0 : ℝ) else M) fun _ ↦ rfl]
    linarith

private lemma iterate_restrict_val {X : Type*} {T : X → X} {K : Set X}
    (hK : Set.MapsTo T K K) (n : ℕ) (z : K) :
    ((Set.MapsTo.restrict T K K hK)^[n] z).1 = T^[n] z.1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Set.MapsTo.val_restrict_apply]

private lemma lt_of_weakMeanStep_gt_of_forall_Icc {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {x y : X} {δ : ℝ} {M n : ℕ} (hn1 : 1 ≤ n) (hnδ : δ < weakMeanStep T n x y)
    (h : ∀ i ∈ Finset.Icc 1 M, dist (T^[i] x) (T^[i] y) < δ) : M < n := by
  by_contra hle; have hnM : n ≤ M := Nat.le_of_not_lt hle; refine (hnδ.trans ?_).false
  rw [weakMeanStep_def, permDistSum_def, div_lt_iff₀ (Nat.cast_pos.mpr hn1)]
  refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_lt ?_
  calc ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[i.1 + 1] y)
      < ∑ _ : Fin n, δ := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
        fun i _ ↦ h (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    _ = δ * (n : ℝ) := by simp [mul_comm]

end Helpers

/-! ### Proposition 5.1: Borel Measurability and Equivalent Characterizations -/

section Prop5_1

private lemma le_limsup_iff_forall_nat_lt {u : ℕ → ℝ} (hbd : IsBoundedUnder (· ≤ ·) atTop u)
    (hcobd : IsCoboundedUnder (· ≤ ·) atTop u) (η : ℝ) :
    η ≤ limsup u atTop ↔ ∀ m l : ℕ, ∃ n, l ≤ n ∧ η - 1 / (m + 1 : ℝ) < u n := by
  refine ⟨fun h m l ↦ ?_, fun h ↦ le_of_forall_lt fun b hb ↦ ?_⟩
  · exact (frequently_atTop.mp (frequently_lt_of_lt_limsup hcobd
      ((sub_lt_self η (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))).trans_le h))) l
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
    have hfreq : ∃ᶠ n in atTop, η - 1 / (m + 1 : ℝ) ≤ u n :=
      frequently_atTop.mpr fun l ↦ let ⟨n, hnl, hnu⟩ := h m l; ⟨n, hnl, hnu.le⟩
    exact (by linarith : b < η - 1 / (m + 1 : ℝ)).trans_le (le_limsup_of_frequently_le hfreq hbd)

private lemma isOpen_lt_weakMeanStep_rel {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (n : ℕ) (r : ℝ) :
    IsOpen {p : X × X | r < weakMeanStep T n p.1 p.2} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp_rw [weakMeanStep_zero]; exact isOpen_const
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq : {p : X × X | r < weakMeanStep T n p.1 p.2} =
        ⋂ σ : Equiv.Perm (Fin n), {p : X × X | r <
          (∑ i : Fin n, dist (T^[i.1 + 1] p.1) (T^[(σ i).1 + 1] p.2)) / (n : ℝ)} := by
      ext p; simp only [Set.mem_ofPred_eq, weakMeanStep_def, permDistSum_def,
        lt_div_iff₀ hn_pos, Finset.lt_inf'_iff, Finset.mem_univ, true_implies, Set.mem_iInter]
    exact heq ▸ isOpen_iInter_of_finite fun σ ↦
      isOpen_lt continuous_const (continuous_permDist_avg hT σ)

/-- For a continuous map $T$ on a compact second-countable Borel pseudometric space $X$, the
strong mean sensitive level relation $D_\eta = \{(x, y) : \overline{F}(x, y) \ge \eta\}$ is a
Borel subset of $X \times X$. -/
theorem measurableSet_strongMeanSensitiveRel {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (η : ℝ) : MeasurableSet (strongMeanSensitiveRel T η) := by
  have heq : strongMeanSensitiveRel T η = ⋂ m : ℕ, ⋂ l : ℕ, ⋃ (n : ℕ) (_ : l ≤ n),
      {p : X × X | η - 1 / (m + 1 : ℝ) < weakMeanStep T n p.1 p.2} := by
    ext p; simp only [mem_strongMeanSensitiveRel_iff, upperWeakMeanDist_def, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact le_limsup_iff_forall_nat_lt (isBoundedUnder_weakMeanStep T p.1 p.2)
      (isCoboundedUnder_le_weakMeanStep T p.1 p.2) η
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ (isOpen_lt_weakMeanStep_rel hT n _).measurableSet

/-- For a continuous map $T$ on a compact second-countable Borel pseudometric space $X$, the
strong mean sensitive cell $D_\eta(x) = \{y \in X : \overline{F}(x, y) \ge \eta\}$ is a Borel
subset of $X$ for every $x \in X$. -/
theorem measurableSet_strongMeanSensitiveCell {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (η : ℝ) (x : X) : MeasurableSet (strongMeanSensitiveCell T η x) := by
  rw [(by ext y; simp : strongMeanSensitiveCell T η x =
    (fun y : X ↦ (x, y)) ⁻¹' strongMeanSensitiveRel T η)]
  exact (measurableSet_strongMeanSensitiveRel hT η).preimage
    (continuous_const.prodMk continuous_id).measurable

/-- On a compact pseudometric space, a map $T$ is strong mean sensitive if and only if there exists
$\delta > 0$ such that every nonempty open set $U \subseteq X$ contains a pair $x, y \in U$ with
$\overline{F}(x, y) > \delta$. -/
theorem isStrongMeanSensitive_iff_forall_open {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} :
    IsStrongMeanSensitive T ↔
      ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ x ∈ U, ∃ y ∈ U, δ < upperWeakMeanDist T x y := by
  rw [isStrongMeanSensitive_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun U hU ⟨x, hxU⟩ ↦ ?_⟩,
      fun ⟨δ, hδ, h⟩ ↦ ⟨δ / 2, half_pos hδ, fun x ε hε ↦ ?_⟩⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨y, hy, hyδ⟩ := h x r hr; exact ⟨x, hxU, y, hball hy, hyδ⟩
  · obtain ⟨y, hy, z, hz, hyz⟩ := h _ Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
    have htri := upperWeakMeanDist_triangle T y x z
    rw [upperWeakMeanDist_comm T y x] at htri
    by_cases hxy : δ / 2 < upperWeakMeanDist T x y
    exacts [⟨y, hy, hxy⟩, ⟨z, hz, by linarith⟩]

/-- Four-way characterization of strong mean sensitivity on a compact second-countable Borel
pseudometric space: pointwise ball separation, open-set pair separation, dense Borel cells
$D_\eta(x)$, and a dense Borel relation $D_\eta \subseteq X \times X$. -/
theorem isStrongMeanSensitive_tfae {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) :
    List.TFAE
      [IsStrongMeanSensitive T,
        ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
          ∃ x ∈ U, ∃ y ∈ U, δ < upperWeakMeanDist T x y,
        ∃ η > 0, ∀ x : X,
          Dense (strongMeanSensitiveCell T η x) ∧ MeasurableSet (strongMeanSensitiveCell T η x),
        ∃ η > 0,
          Dense (strongMeanSensitiveRel T η) ∧ MeasurableSet (strongMeanSensitiveRel T η)] := by
  tfae_have 1 → 4 := by
    intro hsens; obtain ⟨δ, hδ, h⟩ := isStrongMeanSensitive_iff.mp hsens
    refine ⟨δ / 2, half_pos hδ, dense_iff_inter_open.mpr fun W hW ⟨⟨x, z⟩, hxzW⟩ ↦ ?_,
      measurableSet_strongMeanSensitiveRel hT _⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (x, z) hxzW
    by_cases hxz : δ / 2 ≤ upperWeakMeanDist T x z
    · exact ⟨(x, z), hxzW, mem_strongMeanSensitiveRel_iff.mpr hxz⟩
    · obtain ⟨y, hy, hxy⟩ := h x ε hε
      have htri := upperWeakMeanDist_triangle T x z y
      rw [upperWeakMeanDist_comm T z y] at htri
      refine ⟨(y, z), hball (by rw [Metric.mem_ball, Prod.dist_eq, dist_self,
        max_eq_left dist_nonneg]; exact Metric.mem_ball.mp hy),
        mem_strongMeanSensitiveRel_iff.mpr (by linarith [not_le.mp hxz])⟩
  tfae_have 4 → 3 := by
    rintro ⟨η₀, hη₀, hdense, _⟩
    refine ⟨η₀ / 2, half_pos hη₀, fun x ↦ ⟨dense_iff_inter_open.mpr fun U hU hUne ↦ ?_,
      measurableSet_strongMeanSensitiveCell hT _ x⟩⟩
    obtain ⟨⟨y, z⟩, ⟨hyU, hzU⟩, hyz⟩ :=
      dense_iff_inter_open.mp hdense (U ×ˢ U) (hU.prod hU) (hUne.prod hUne)
    rw [mem_strongMeanSensitiveRel_iff] at hyz
    have htri := upperWeakMeanDist_triangle T y x z; rw [upperWeakMeanDist_comm T y x] at htri
    by_cases hxy : η₀ / 2 ≤ upperWeakMeanDist T x y
    exacts [⟨y, hyU, mem_strongMeanSensitiveCell_iff.mpr hxy⟩,
      ⟨z, hzU, mem_strongMeanSensitiveCell_iff.mpr (by linarith [not_le.mp hxy])⟩]
  tfae_have 3 → 2 := by
    rintro ⟨η, hη, hcell⟩; refine ⟨η / 2, half_pos hη, fun U hU ⟨x, hxU⟩ ↦ ?_⟩
    obtain ⟨y, hyU, hy⟩ := dense_iff_inter_open.mp (hcell x).1 U hU ⟨x, hxU⟩
    exact ⟨x, hxU, y, hyU, (half_lt_self hη).trans_le (mem_strongMeanSensitiveCell_iff.mp hy)⟩
  tfae_have 2 → 1 := isStrongMeanSensitive_iff_forall_open.mpr
  tfae_finish

end Prop5_1

/-! ### Pointwise Dichotomies, Remark 5.2, and Proposition 5.3 -/

section Remark5_2AndProp5_3

/-- A point $x \in X$ is strong mean sensitive if and only if it is not weakly mean
equicontinuous. -/
theorem isStrongMeanSensitivePt_iff_not_isWeaklyMeanEquicontinuousPt {X : Type*}
    [PseudoMetricSpace X] {T : X → X} {x : X} :
    IsStrongMeanSensitivePt T x ↔ ¬ IsWeaklyMeanEquicontinuousPt T x := by
  rw [isStrongMeanSensitivePt_iff, isWeaklyMeanEquicontinuousPt_iff]; push Not
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun ε hε ↦ let ⟨y, hy, hyδ⟩ := h ε hε; ⟨y, hy, hyδ.le⟩⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨ε / 2, half_pos hε, fun δ hδ ↦ ?_⟩⟩
  obtain ⟨y, hy, hyε⟩ := h δ hδ; exact ⟨y, hy, (half_lt_self hε).trans_le hyε⟩

/-- On a compact pseudometric space, a point $x \in X$ is strong sensitive in the mean if and only
if it is not weakly equicontinuous in the mean. -/
theorem isStrongSensitiveInMeanPt_iff_not_isWeaklyEquicontinuousInMeanPt {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} {x : X} :
    IsStrongSensitiveInMeanPt T x ↔ ¬ IsWeaklyEquicontinuousInMeanPt T x := by
  rw [isStrongSensitiveInMeanPt_iff, isWeaklyEquicontinuousInMeanPt_iff]; push Not
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun ε hε ↦ ?_⟩, fun ⟨ε, hε, h⟩ ↦ ⟨ε / 2, half_pos hε, ?_⟩⟩
  · obtain ⟨n, hn, y, hy, hstep⟩ := h ε hε
    exact ⟨y, hy, hstep.le.trans (weakMeanStep_le_supWeakMeanStep T hn x y)⟩
  · intro δ hδ; obtain ⟨y, hy, hsup⟩ := h δ hδ
    have hlt : ε / 2 < supWeakMeanStep T x y := (half_lt_self hε).trans_le hsup
    rw [supWeakMeanStep_def, lt_ciSup_iff (bddAbove_weakMeanStep T x y)] at hlt
    obtain ⟨n₀, hn₀⟩ := hlt; exact ⟨n₀ + 1, Nat.succ_pos n₀, y, hy, hn₀⟩

/-- Every strong mean sensitive map on a compact pseudometric space is mean sensitive. -/
theorem IsStrongMeanSensitive.isMeanSensitive {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} (hsens : IsStrongMeanSensitive T) : IsMeanSensitive T := by
  obtain ⟨δ, hδ, h⟩ := isStrongMeanSensitive_iff.mp hsens
  refine isMeanSensitive_iff.mpr ⟨δ, hδ, fun U hU ⟨x, hxU⟩ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨y, hy, hyδ⟩ := h x r hr
  refine ⟨x, hxU, y, hball hy, hyδ.trans_le ?_⟩
  have hle : ∀ n : ℕ, weakMeanStep T n x y ≤ meanOrbitalStep T n x y := fun n ↦ by
    rw [weakMeanStep_def, meanOrbitalStep_def, permDistSum_def]
    exact div_le_div_of_nonneg_right
      ((Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_eq
        (Fin.sum_univ_eq_sum_range (fun k ↦ dist (T^[k + 1] x) (T^[k + 1] y)) n))
      (Nat.cast_nonneg n)
  rw [upperWeakMeanDist_def]
  refine limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_le_weakMeanStep T x y)
    (isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun n ↦ ?_⟩)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [meanOrbitalStep_def] using Metric.diam_nonneg
  · rw [meanOrbitalStep_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact (Finset.sum_le_sum fun _ _ ↦ Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ _) (Set.mem_univ _)).trans_eq (by simp [mul_comm])

/-- Every strong mean sensitive map on a pseudometric space is strong sensitive in the mean. -/
theorem IsStrongMeanSensitive.isStrongSensitiveInMean {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hsens : IsStrongMeanSensitive T) : IsStrongSensitiveInMean T := by
  obtain ⟨δ, hδ, h⟩ := isStrongMeanSensitive_iff.mp hsens
  refine isStrongSensitiveInMean_iff.mpr ⟨δ, hδ, fun x ε hε ↦ ?_⟩
  obtain ⟨y, hy, hyδ⟩ := h x ε hε
  obtain ⟨n, hn1, hnδ⟩ := (frequently_atTop.mp (frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_weakMeanStep T x y) (upperWeakMeanDist_def T x y ▸ hyδ))) 1
  exact ⟨n, hn1, y, hy, hnδ⟩

/-- On a compact pseudometric space, a map $T$ is strong mean sensitive if and only if there exists
$\varepsilon > 0$ with $\mathscr{E}_\varepsilon = \emptyset$. -/
theorem isStrongMeanSensitive_iff_exists_weakMeanEquicontinuousSetEps_empty {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} :
    IsStrongMeanSensitive T ↔ ∃ ε > 0, weakMeanEquicontinuousSetEps T ε = ∅ := by
  rw [isStrongMeanSensitive_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩,
      fun ⟨ε, hε, hemp⟩ ↦ ⟨ε / 3, by positivity, fun x δ hδ ↦ ?_⟩⟩
  · obtain ⟨r, hr, hball⟩ := mem_weakMeanEquicontinuousSetEps_iff.mp hx
    obtain ⟨y, hy, hyδ⟩ := h x r hr
    exact (hyδ.trans (hball x (Metric.mem_ball_self hr) y hy)).false
  · have hnot : x ∉ weakMeanEquicontinuousSetEps T ε := hemp ▸ Set.notMem_empty x
    rw [mem_weakMeanEquicontinuousSetEps_iff] at hnot; push Not at hnot
    obtain ⟨y, hy, z, hz, hyz⟩ := hnot δ hδ
    have htri := upperWeakMeanDist_triangle T y x z; rw [upperWeakMeanDist_comm T y x] at htri
    by_cases hxy : ε / 3 < upperWeakMeanDist T x y
    exacts [⟨y, hy, hxy⟩, ⟨z, hz, by linarith⟩]

/-- On a compact pseudometric space, a map $T$ is strong sensitive in the mean if and only if
there exists $\varepsilon > 0$ with $\mathscr{E}^*_\varepsilon = \emptyset$. -/
theorem isStrongSensitiveInMean_iff_exists_weakEquicontinuousInMeanSetEps_empty {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} :
    IsStrongSensitiveInMean T ↔ ∃ ε > 0, weakEquicontinuousInMeanSetEps T ε = ∅ := by
  rw [isStrongSensitiveInMean_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩,
      fun ⟨ε, hε, hemp⟩ ↦ ⟨ε / 3, by positivity, fun x δ hδ ↦ ?_⟩⟩
  · obtain ⟨r, hr, hball⟩ := mem_weakEquicontinuousInMeanSetEps_iff.mp hx
    obtain ⟨n, hn, y, hy, hstep⟩ := h x r hr
    exact (lt_trans (hstep.trans_le (weakMeanStep_le_supWeakMeanStep T hn x y))
      (hball x (Metric.mem_ball_self hr) y hy)).false
  · have hnot : x ∉ weakEquicontinuousInMeanSetEps T ε := hemp ▸ Set.notMem_empty x
    rw [mem_weakEquicontinuousInMeanSetEps_iff] at hnot; push Not at hnot
    obtain ⟨y, hy, z, hz, hyz⟩ := hnot δ hδ
    have htri := supWeakMeanStep_triangle T y x z; rw [supWeakMeanStep_comm T y x] at htri
    obtain ⟨w, hw, hwlt⟩ : ∃ w ∈ Metric.ball x δ, ε / 3 < supWeakMeanStep T x w := by
      by_cases hxy : ε / 3 < supWeakMeanStep T x y
      exacts [⟨y, hy, hxy⟩, ⟨z, hz, by linarith⟩]
    rw [supWeakMeanStep_def, lt_ciSup_iff (bddAbove_weakMeanStep T x w)] at hwlt
    obtain ⟨n₀, hn₀⟩ := hwlt; exact ⟨n₀ + 1, Nat.succ_pos n₀, w, hw, hn₀⟩

/-- For a continuous map $T$ on a pseudometric space $X$, strong sensitivity in the mean is
equivalent to the existence of $\delta > 0$ such that every nonempty open $U \subseteq X$ and
every $N \in \mathbb{N}$ admit $m \ge \max(N, 1)$ and $x, y \in U$ with
$\mathrm{weakMeanStep}_m(x, y) > \delta$. -/
theorem isStrongSensitiveInMean_iff_forall_open_exists_ge {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : Continuous T) :
    IsStrongSensitiveInMean T ↔
      ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∀ N : ℕ,
        ∃ m ≥ N, 1 ≤ m ∧ ∃ x ∈ U, ∃ y ∈ U, δ < weakMeanStep T m x y := by
  rw [isStrongSensitiveInMean_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun U hU ⟨x, hxU⟩ N ↦ ?_⟩,
      fun ⟨δ, hδ, h⟩ ↦ ⟨δ / 2, half_pos hδ, fun x ε hε ↦ ?_⟩⟩
  · let V : Set X := U ∩ ⋂ i ∈ Finset.Icc 1 N, {y : X | dist (T^[i] x) (T^[i] y) < δ}
    have hV_open : IsOpen V := hU.inter (isOpen_biInter_finset fun i _ ↦
      isOpen_lt (continuous_const.dist (hT.iterate i)) continuous_const)
    have hxV : x ∈ V := ⟨hxU, Set.mem_iInter₂.mpr fun i _ ↦
      show dist (T^[i] x) (T^[i] x) < δ by rw [dist_self]; exact hδ⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open x hxV
    obtain ⟨m, hm1, y, hy, hmδ⟩ := h x r hr
    have hyV : y ∈ V := hball hy
    have hmN : N ≤ m := (lt_of_weakMeanStep_gt_of_forall_Icc hm1 hmδ fun i hi ↦
      Set.mem_iInter₂.mp hyV.2 i hi).le
    exact ⟨m, hmN, hm1, x, hxU, y, hyV.1, hmδ⟩
  · obtain ⟨m, _, hm1, u, hu, v, hv, hstep⟩ :=
      h _ Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩ 1
    have htri := weakMeanStep_triangle T m u x v; rw [weakMeanStep_comm T m u x] at htri
    by_cases hxu : δ / 2 < weakMeanStep T m x u
    · exact ⟨m, hm1, u, hu, hxu⟩
    · exact ⟨m, hm1, v, hv, by linarith⟩

end Remark5_2AndProp5_3

/-! ### Prop 5.4, Thms 5.5–5.9, Cors 5.6, 5.8: Dichotomies and Minimal Equivalence -/

section DichotomiesAndThm5_9

private lemma not_isWeaklyMeanEquicontinuousPt_and_isStrongMeanSensitive {X : Type*}
    [PseudoMetricSpace X] {T : X → X} {x : X} (hw : IsWeaklyMeanEquicontinuousPt T x)
    (hs : IsStrongMeanSensitive T) : False := by
  obtain ⟨δ, hδ, h⟩ := isStrongMeanSensitive_iff.mp hs
  obtain ⟨ε, hε, hb⟩ := isWeaklyMeanEquicontinuousPt_iff.mp hw δ hδ
  obtain ⟨y, hy, hyδ⟩ := h x ε hε; exact (hyδ.trans (hb y hy)).false

private lemma not_isWeaklyEquicontinuousInMeanPt_and_isStrongSensitiveInMean {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} {x : X}
    (hw : IsWeaklyEquicontinuousInMeanPt T x) (hs : IsStrongSensitiveInMean T) : False := by
  obtain ⟨δ, hδ, h⟩ := isStrongSensitiveInMean_iff.mp hs
  obtain ⟨ε, hε, hb⟩ := isWeaklyEquicontinuousInMeanPt_iff.mp hw δ hδ
  obtain ⟨n, hn, y, hy, hstep⟩ := h x ε hε
  exact ((hstep.trans_le (weakMeanStep_le_supWeakMeanStep T hn x y)).trans (hb y hy)).false

/-- On a compact pseudometric space, if a continuous map $T$ has a transitive point $x$ that is
strong mean sensitive, then $(X, T)$ is strong mean sensitive. -/
theorem IsStrongMeanSensitivePt.isStrongMeanSensitive_of_isTransitivePoint {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T) {x : X}
    (hsens : IsStrongMeanSensitivePt T x) (hx : Dynamics.IsTransitivePoint T x) :
    IsStrongMeanSensitive T := by
  obtain ⟨δ, hδ, h⟩ := isStrongMeanSensitivePt_iff.mp hsens
  refine isStrongMeanSensitive_iff_forall_open.mpr ⟨δ, hδ, fun U hU hUne ↦ ?_⟩
  obtain ⟨_, hmemU, ⟨i, rfl⟩⟩ :=
    (Dynamics.isTransitivePoint_iff.mp hx).inter_open_nonempty U hU hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage (hT.iterate i)) x hmemU
  obtain ⟨y, hy, hyδ⟩ := h ε hε
  exact ⟨T^[i] x, hmemU, T^[i] y, hball hy, by rwa [upperWeakMeanDist_iterate]⟩

/-- Every continuous point-transitive map on a compact pseudometric space is either almost weakly
mean equicontinuous or strong mean sensitive. -/
theorem IsPointTransitive.isAlmostWeaklyMeanEquicontinuous_or_isStrongMeanSensitive
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsPointTransitive T) :
    IsAlmostWeaklyMeanEquicontinuous T ∨ IsStrongMeanSensitive T := by
  obtain ⟨x, hx⟩ := Dynamics.isPointTransitive_iff.mp htrans
  by_cases hpt : IsWeaklyMeanEquicontinuousPt T x
  · exact Or.inl (isAlmostWeaklyMeanEquicontinuous_iff.mpr
      ⟨htrans, ⟨x, mem_weakMeanEquicontinuousSet_iff.mpr hpt⟩⟩)
  · exact Or.inr ((isStrongMeanSensitivePt_iff_not_isWeaklyMeanEquicontinuousPt.mpr hpt
      ).isStrongMeanSensitive_of_isTransitivePoint hT hx)

/-- A dynamical system cannot be both almost weakly mean equicontinuous and strong mean
sensitive. -/
theorem isAlmostWeaklyMeanEquicontinuous_not_and_isStrongMeanSensitive {X : Type*}
    [PseudoMetricSpace X] (T : X → X) :
    ¬ (IsAlmostWeaklyMeanEquicontinuous T ∧ IsStrongMeanSensitive T) := fun ⟨ha, hs⟩ ↦
  let ⟨_, _, hx⟩ := isAlmostWeaklyMeanEquicontinuous_iff.mp ha
  not_isWeaklyMeanEquicontinuousPt_and_isStrongMeanSensitive
    (mem_weakMeanEquicontinuousSet_iff.mp hx) hs

/-- Every minimal continuous map on a compact metric space is either weakly mean equicontinuous or
strong mean sensitive. -/
theorem IsMinimalMap.isWeaklyMeanEquicontinuous_or_isStrongMeanSensitive {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T) :
    IsWeaklyMeanEquicontinuous T ∨ IsStrongMeanSensitive T := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x⟩⟩
  · exact Or.inr (isStrongMeanSensitive_iff.mpr ⟨1, zero_lt_one, fun y ↦ IsEmpty.elim hE y⟩)
  · exact (IsPointTransitive.isAlmostWeaklyMeanEquicontinuous_or_isStrongMeanSensitive hT
      (Dynamics.isPointTransitive_iff.mpr ⟨x, Dynamics.isMinimalMap_iff.mp hmin x⟩)).imp
      (IsMinimalMap.isWeaklyMeanEquicontinuous_of_isAlmostWeaklyMeanEquicontinuous hT hmin) id

/-- On a nonempty pseudometric space, a map cannot be both weakly mean equicontinuous and strong
mean sensitive. -/
theorem isWeaklyMeanEquicontinuous_not_and_isStrongMeanSensitive {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] (T : X → X) :
    ¬ (IsWeaklyMeanEquicontinuous T ∧ IsStrongMeanSensitive T) := fun ⟨hw, hs⟩ ↦
  not_isWeaklyMeanEquicontinuousPt_and_isStrongMeanSensitive
    (isWeaklyMeanEquicontinuous_iff.mp hw ‹Nonempty X›.some) hs

/-- Every continuous point-transitive map on a compact pseudometric space is either almost weakly
equicontinuous in the mean or strong sensitive in the mean. -/
theorem IsPointTransitive.isAlmostWeaklyEquicontinuousInMean_or_isStrongSensitiveInMean
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsPointTransitive T) :
    IsAlmostWeaklyEquicontinuousInMean T ∨ IsStrongSensitiveInMean T := by
  obtain ⟨x₀, hx₀⟩ := Dynamics.isPointTransitive_iff.mp htrans
  by_cases hpt : IsWeaklyEquicontinuousInMeanPt T x₀
  · exact Or.inl (isAlmostWeaklyEquicontinuousInMean_iff.mpr
      ⟨htrans, ⟨x₀, mem_weakEquicontinuousInMeanSet_iff.mpr hpt⟩⟩)
  · right
    obtain ⟨δ, hδ, hs⟩ := isStrongSensitiveInMeanPt_iff.mp
      (isStrongSensitiveInMeanPt_iff_not_isWeaklyEquicontinuousInMeanPt.mpr hpt)
    refine isStrongSensitiveInMean_iff.mpr ⟨δ / 4, by positivity, fun z ε hε ↦ ?_⟩
    obtain ⟨_, hz, ⟨k, rfl⟩⟩ := (Dynamics.isTransitivePoint_iff.mp hx₀).inter_open_nonempty
      (Metric.ball z ε) Metric.isOpen_ball (Metric.nonempty_ball.mpr hε)
    let D := Metric.diam (Set.univ : Set X); let M := Nat.ceil (4 * (k : ℝ) * D / δ) + 1
    let W : Set X := ((T^[k]) ⁻¹' Metric.ball z ε) ∩
      ⋂ i ∈ Finset.Icc 1 M, {y : X | dist (T^[i] x₀) (T^[i] y) < δ}
    have hW_open : IsOpen W := (Metric.isOpen_ball.preimage (hT.iterate k)).inter
      (isOpen_biInter_finset fun i _ ↦
        isOpen_lt (continuous_const.dist (hT.iterate i)) continuous_const)
    have hx₀W : x₀ ∈ W := ⟨hz, Set.mem_iInter₂.mpr fun i _ ↦
      show dist (T^[i] x₀) (T^[i] x₀) < δ by rw [dist_self]; exact hδ⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀W
    obtain ⟨n, hn1, y, hy, hnδ⟩ := hs r hr
    have hyW : y ∈ W := hball hy
    have hMn : M < n := lt_of_weakMeanStep_gt_of_forall_Icc hn1 hnδ fun i hi ↦
      Set.mem_iInter₂.mp hyW.2 i hi
    have herr : 2 * (k : ℝ) * D / (n : ℝ) ≤ δ / 2 := by
      have hD : 0 ≤ D := Metric.diam_nonneg
      have hceil : 4 * (k : ℝ) * D / δ < (M : ℝ) := by
        dsimp only [M]; push_cast; linarith [Nat.le_ceil (4 * (k : ℝ) * D / δ)]
      have hmul : 4 * (k : ℝ) * D < (n : ℝ) * δ :=
        (div_lt_iff₀ hδ).mp (hceil.trans (Nat.cast_lt.mpr hMn))
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn1) (by norm_num : (0 : ℝ) < 2)]; linarith
    have hshift : δ / 2 < weakMeanStep T n (T^[k] x₀) (T^[k] y) := by
      linarith [weakMeanStep_shift_sub_le T n k x₀ y]
    have htri := weakMeanStep_triangle T n (T^[k] x₀) z (T^[k] y)
    rw [weakMeanStep_comm T n (T^[k] x₀) z] at htri
    by_cases hzx : δ / 4 < weakMeanStep T n z (T^[k] x₀)
    · exact ⟨n, hn1, T^[k] x₀, hz, hzx⟩
    · exact ⟨n, hn1, T^[k] y, hyW.1, by linarith⟩

/-- A dynamical system on a compact pseudometric space cannot be both almost weakly equicontinuous
in the mean and strong sensitive in the mean. -/
theorem isAlmostWeaklyEquicontinuousInMean_not_and_isStrongSensitiveInMean {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] (T : X → X) :
    ¬ (IsAlmostWeaklyEquicontinuousInMean T ∧ IsStrongSensitiveInMean T) := fun ⟨ha, hs⟩ ↦
  let ⟨_, _, hx⟩ := isAlmostWeaklyEquicontinuousInMean_iff.mp ha
  not_isWeaklyEquicontinuousInMeanPt_and_isStrongSensitiveInMean
    (mem_weakEquicontinuousInMeanSet_iff.mp hx) hs

/-- Every minimal continuous map on a compact metric space is either weakly equicontinuous in the
mean or strong sensitive in the mean. -/
theorem IsMinimalMap.isWeaklyEquicontinuousInMean_or_isStrongSensitiveInMean {X : Type*}
    [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) :
    IsWeaklyEquicontinuousInMean T ∨ IsStrongSensitiveInMean T := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x⟩⟩
  · exact Or.inr (isStrongSensitiveInMean_iff.mpr ⟨1, zero_lt_one, fun y ↦ IsEmpty.elim hE y⟩)
  · exact (IsPointTransitive.isAlmostWeaklyEquicontinuousInMean_or_isStrongSensitiveInMean hT
      (Dynamics.isPointTransitive_iff.mpr ⟨x, Dynamics.isMinimalMap_iff.mp hmin x⟩)).imp
      (IsMinimalMap.isWeaklyEquicontinuousInMean_of_isAlmostWeaklyEquicontinuousInMean hT hmin) id

/-- On a nonempty compact pseudometric space, a map cannot be both weakly equicontinuous in the
mean and strong sensitive in the mean. -/
theorem isWeaklyEquicontinuousInMean_not_and_isStrongSensitiveInMean {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X) :
    ¬ (IsWeaklyEquicontinuousInMean T ∧ IsStrongSensitiveInMean T) := fun ⟨hw, hs⟩ ↦
  not_isWeaklyEquicontinuousInMeanPt_and_isStrongSensitiveInMean
    (isWeaklyEquicontinuousInMean_iff.mp hw ‹Nonempty X›.some) hs

/-- On a compact metric space, a minimal continuous map is strong sensitive in the mean if and only
if it is strong mean sensitive. -/
theorem IsMinimalMap.isStrongSensitiveInMean_iff_isStrongMeanSensitive {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T) :
    IsStrongSensitiveInMean T ↔ IsStrongMeanSensitive T := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact iff_of_true
      (isStrongSensitiveInMean_iff.mpr ⟨1, zero_lt_one, fun x ↦ IsEmpty.elim hE x⟩)
      (isStrongMeanSensitive_iff.mpr ⟨1, zero_lt_one, fun x ↦ IsEmpty.elim hE x⟩)
  · refine ⟨fun hsim ↦ ?_, IsStrongMeanSensitive.isStrongSensitiveInMean⟩
    rcases IsMinimalMap.isWeaklyMeanEquicontinuous_or_isStrongMeanSensitive hT hmin with
        hwme | hsm
    · have hwem :=
        (IsMinimalMap.isWeaklyMeanEquicontinuous_iff_isWeaklyEquicontinuousInMean hT hmin).mp hwme
      exact (isWeaklyEquicontinuousInMean_not_and_isStrongSensitiveInMean T ⟨hwem, hsim⟩).elim
    · exact hsm

end DichotomiesAndThm5_9

/-! ### Theorem 5.10 and Corollary 5.11: Distinct Full-Support Ergodic Measures -/

section ErgodicMeasures


private lemma isGenericPoint_full_support_isTransitivePoint {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} {μ : Measure X}
    (hProb : IsProbabilityMeasure μ) (hSupp : μ.support = Set.univ) {x : X}
    (hx : Dynamics.IsGenericPoint T x ⟨μ, hProb⟩) : Dynamics.IsTransitivePoint T x := by
  rw [Dynamics.isTransitivePoint_iff, Metric.dense_iff]; intro z₀ r hr
  let g : X → ℝ := fun z ↦ max 0 (r - dist z z₀)
  let gb : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨g, continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have hball_pos : 0 < μ (Metric.ball z₀ (r / 2)) := by
    have hzS : z₀ ∈ μ.support := hSupp.symm ▸ Set.mem_univ z₀
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hzS
    exact hzS _ (Metric.mem_ball_self (half_pos hr)) Metric.isOpen_ball
  have hint_pos : 0 < ∫ z, gb z ∂μ := by
    let ind : X → ℝ := (Metric.ball z₀ (r / 2)).indicator (fun _ ↦ r / 2)
    have hle : ind ≤ g := fun z ↦ by
      dsimp only [ind, g]; by_cases hz : z ∈ Metric.ball z₀ (r / 2)
      · rw [Set.indicator_of_mem hz]; exact le_max_of_le_right (by linarith [Metric.mem_ball.mp hz])
      · rw [Set.indicator_of_notMem hz]; exact le_max_left _ _
    have hpos_ind : 0 < ∫ z, ind z ∂μ := by
      simp only [ind, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
        smul_eq_mul, Measure.real]
      exact mul_pos (ENNReal.toReal_pos hball_pos.ne' (measure_ne_top μ _)) (half_pos hr)
    exact hpos_ind.trans_le (integral_mono
      ((integrable_const (r / 2)).indicator Metric.isOpen_ball.measurableSet)
      (gb.integrable μ) hle)
  have htend := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (Dynamics.isGenericPoint_iff.mp hx) gb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds hint_pos))
  have hposN : 0 < ∫ z, gb z ∂(occupationProbMeasure (fun j ↦ T^[j] x) N : Measure X) :=
    hN N le_rfl
  rw [coe_occupationProbMeasure, integral_occupationMeasure_real_of_stronglyMeasurable _ _
    gb.continuous.stronglyMeasurable] at hposN
  have hsum_pos : 0 < ∑ j ∈ Finset.range (N + 1), g (T^[j] x) :=
    pos_of_mul_pos_right hposN (by positivity)
  have hex_pos : ∃ j ∈ Finset.range (N + 1), 0 < g (T^[j] x) := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_eq_zero fun j hj ↦ le_antisymm (hnone j hj) (le_max_left _ _)]
  obtain ⟨j, -, hj_pos⟩ := hex_pos
  exact ⟨T^[j] x, Metric.mem_ball.mpr (by rcases lt_max_iff.mp hj_pos with _ | _ <;> linarith),
    ⟨j, rfl⟩⟩

private lemma tendsto_cesaro_succ_of_isGenericPoint {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} {μ : Measure X}
    (hProb : IsProbabilityMeasure μ) {x : X} (hx : Dynamics.IsGenericPoint T x ⟨μ, hProb⟩)
    (f : BoundedContinuousFunction X ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (T^[i + 1] x)) / (n : ℝ))
      atTop (𝓝 (∫ z, f z ∂μ)) := by
  have htend_avg : Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (N + 1), f (T^[j] x))) atTop (𝓝 (∫ z, f z ∂μ)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (Dynamics.isGenericPoint_iff.mp hx) f).congr fun N ↦ by
      rw [coe_occupationProbMeasure, integral_occupationMeasure_real_of_stronglyMeasurable _ _
        f.continuous.stronglyMeasurable]; push_cast; rfl
  have hdiff : Tendsto (fun N : ℕ ↦
      (∑ i ∈ Finset.range (N + 1), f (T^[i + 1] x)) / (N + 1 : ℝ) -
        ((N + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (N + 1), f (T^[j] x))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ((tendsto_const_nhds (x := 2 * ‖f‖)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_)
    have hsum_eq : (∑ i ∈ Finset.range (N + 1), f (T^[i + 1] x)) -
        ∑ j ∈ Finset.range (N + 1), f (T^[j] x) = f (T^[N + 1] x) - f x := by
      have h1 := Finset.sum_range_succ' (fun j ↦ f (T^[j] x)) (N + 1)
      rw [Finset.sum_range_succ (fun j ↦ f (T^[j] x)) (N + 1), Function.iterate_zero_apply] at h1
      linarith
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, div_eq_inv_mul, ← mul_sub, hsum_eq, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hN1.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
      linarith [(Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm (T^[N + 1] x),
        (Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm x])) hN1.le
  have htend_succ : Tendsto (fun N : ℕ ↦
      (∑ i ∈ Finset.range (N + 1), f (T^[i + 1] x)) / (N + 1 : ℝ)) atTop (𝓝 (∫ z, f z ∂μ)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add htend_avg
  exact (tendsto_add_atTop_iff_nat 1).mp (htend_succ.congr fun N ↦ by push_cast; rfl)

private lemma tendsto_cesaro_sub_zero_of_upperWeakMeanDist_eq_zero {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} {x y : X} (hdist : upperWeakMeanDist T x y = 0)
    (f : BoundedContinuousFunction X ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (T^[i + 1] x)) / (n : ℝ) -
      (∑ i ∈ Finset.range n, f (T^[i + 1] y)) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  let C : ℝ := 2 * ‖f‖ / δ; have hC : 0 ≤ C := by positivity
  have hpoint : ∀ a b : X, |f a - f b| ≤ ε / 2 + C * dist a b := fun a b ↦ by
    by_cases hlt : dist a b < δ
    · have hf : |f a - f b| < ε / 2 := by simpa [Real.dist_eq] using huc hlt
      linarith [mul_nonneg hC (dist_nonneg : 0 ≤ dist a b)]
    · have hC_mul : 2 * ‖f‖ ≤ C * dist a b :=
        (by dsimp only [C]; field_simp [hδ.ne'] : 2 * ‖f‖ = C * δ).trans_le
          (mul_le_mul_of_nonneg_left (not_lt.mp hlt) hC)
      linarith [abs_sub (f a) (f b), (Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm a,
        (Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm b]
  have hbound_step : ∀ n : ℕ, 1 ≤ n →
      |(∑ i ∈ Finset.range n, f (T^[i + 1] x)) / (n : ℝ) -
        (∑ i ∈ Finset.range n, f (T^[i + 1] y)) / (n : ℝ)| ≤
        ε / 2 + C * weakMeanStep T n x y := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [weakMeanStep_def, permDistSum_def]
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
    rw [hσ, ← Fin.sum_univ_eq_sum_range _ n, ← Fin.sum_univ_eq_sum_range _ n,
      ← Fintype.sum_equiv σ (fun i ↦ f (T^[(σ i).1 + 1] y)) (fun i ↦ f (T^[i.1 + 1] y))
        fun _ ↦ rfl, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg hn_pos.le]
    have hsum_le : |∑ i : Fin n, (f (T^[i.1 + 1] x) - f (T^[(σ i).1 + 1] y))| ≤
        (n : ℝ) * (ε / 2) + C * ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hpoint _ _).trans_eq
        (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]))
    exact (div_le_div_of_nonneg_right hsum_le hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  have hev_C : ∀ᶠ n in atTop, C * weakMeanStep T n x y < ε / 2 := by
    by_cases hC0 : C = 0
    · exact Eventually.of_forall fun n ↦ by simpa [hC0] using half_pos hε
    · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      exact (eventually_lt_of_limsup_lt (upperWeakMeanDist_def T x y ▸
          (by rw [hdist]; positivity : upperWeakMeanDist T x y < ε / (2 * C)))
        (isBoundedUnder_weakMeanStep T x y)).mono fun n hn ↦
          (mul_lt_mul_of_pos_left hn hC_pos).trans_eq (by field_simp [hC_pos.ne'])
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_C.and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
  exact (hbound_step n (hN n hn).2).trans_lt (by linarith [(hN n hn).1])

/-- If a continuous map $T$ on a compact Borel metric space admits two distinct $T$-invariant
ergodic Borel probability measures with full support, then $(X, T)$ is strong mean sensitive. -/
theorem isStrongMeanSensitive_of_two_ergodic_full_support {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {μ ν : Measure X} (hμ_erg : Ergodic T μ) (hμ_prob : IsProbabilityMeasure μ)
    (hμ_supp : μ.support = Set.univ) (hν_erg : Ergodic T ν) (hν_prob : IsProbabilityMeasure ν)
    (hν_supp : ν.support = Set.univ) (hne : μ ≠ ν) : IsStrongMeanSensitive T := by
  by_contra hnot
  let μp : ProbabilityMeasure X := ⟨μ, hμ_prob⟩; let νp : ProbabilityMeasure X := ⟨ν, hν_prob⟩
  obtain ⟨x, hx_gen⟩ := (Dynamics.ae_isGenericPoint_of_ergodic (μ := μp) hμ_erg).exists
  have hx_tr := isGenericPoint_full_support_isTransitivePoint hμ_prob hμ_supp hx_gen
  rcases IsPointTransitive.isAlmostWeaklyMeanEquicontinuous_or_isStrongMeanSensitive hT
      (Dynamics.isPointTransitive_iff.mpr ⟨x, hx_tr⟩) with halmost | hsens
  · obtain ⟨y, hy_gen⟩ := (Dynamics.ae_isGenericPoint_of_ergodic (μ := νp) hν_erg).exists
    have hy_tr := isGenericPoint_full_support_isTransitivePoint hν_prob hν_supp hy_gen
    have hy_wme : y ∈ weakMeanEquicontinuousSet T := mem_weakMeanEquicontinuousSet_iff.mpr
      (halmost.isWeaklyMeanEquicontinuousPt_of_isTransitivePoint hT hy_tr)
    have hy_orb : y ∈ closure (Set.range fun n : ℕ ↦ T^[n] x) := by
      rw [(Dynamics.isTransitivePoint_iff.mp hx_tr).closure_eq]; exact Set.mem_univ y
    have hxy0 : upperWeakMeanDist T x y = 0 :=
      (isWeaklyMeanEquicontinuousPt_and_upperWeakMeanDist_eq_zero_of_mem_closure_orbit
        hT hy_wme hy_orb).2
    have hpeq : μp = νp := ProbabilityMeasure.eq_of_forall_integral_eq fun f ↦ by
      dsimp only [μp, νp]
      have hy_eq : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (T^[i + 1] y)) / (n : ℝ))
          atTop (𝓝 (∫ z, f z ∂μ)) := by
        simpa only [sub_sub_cancel, sub_zero] using
          (tendsto_cesaro_succ_of_isGenericPoint hμ_prob hx_gen f).sub
            (tendsto_cesaro_sub_zero_of_upperWeakMeanDist_eq_zero hxy0 f)
      exact tendsto_nhds_unique hy_eq (tendsto_cesaro_succ_of_isGenericPoint hν_prob hy_gen f)
    exact hne (congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X)) hpeq)
  · exact hnot hsens

/-- If a continuous map $T$ on a compact Borel metric space admits two distinct $T$-invariant
ergodic Borel probability measures with full support, then $(X, T)$ is both strong sensitive in the
mean and mean sensitive. -/
theorem isStrongSensitiveInMean_and_isMeanSensitive_of_two_ergodic_full_support {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) {μ ν : Measure X} (hμ_erg : Ergodic T μ)
    (hμ_prob : IsProbabilityMeasure μ) (hμ_supp : μ.support = Set.univ) (hν_erg : Ergodic T ν)
    (hν_prob : IsProbabilityMeasure ν) (hν_supp : ν.support = Set.univ) (hne : μ ≠ ν) :
    IsStrongSensitiveInMean T ∧ IsMeanSensitive T :=
  let h := isStrongMeanSensitive_of_two_ergodic_full_support hT hμ_erg hμ_prob hμ_supp
    hν_erg hν_prob hν_supp hne
  ⟨h.isStrongSensitiveInMean, h.isMeanSensitive⟩

end ErgodicMeasures

/-! ### Props 5.12 & 5.15, Thms 5.13, 5.14, 5.16, 5.17: Factors, Invertible Minimal, Products -/

section FactorsMinimalAndProducts

/-- If $\pi : (X, T) \to (Y, S)$ is a topological semiconjugacy from a compact pseudometric system
onto a compact metric system and $y \in Y$ is a strong mean sensitive point, then $\pi^{-1}(\{y\})$
contains a strong mean sensitive point of $(X, T)$. -/
theorem IsTopologicalSemiconj.exists_isStrongMeanSensitivePt_preimage {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {π : X → Y} {T : X → X} {S : Y → Y} (hπ : Dynamics.IsTopologicalSemiconj π T S) {y : Y}
    (hy : IsStrongMeanSensitivePt S y) :
    ∃ x ∈ π ⁻¹' {y}, IsStrongMeanSensitivePt T x := by
  classical
  by_contra hnone; push Not at hnone
  have hfib : ∀ x ∈ π ⁻¹' {y}, IsWeaklyMeanEquicontinuousPt T x := fun x hx ↦ by_contra fun h ↦
    hnone x hx (isStrongMeanSensitivePt_iff_not_isWeaklyMeanEquicontinuousPt.mpr h)
  rcases Dynamics.isTopologicalSemiconj_iff.mp hπ with ⟨hπ_cont, hπ_surj, hπ_semi⟩
  have hy_wme : IsWeaklyMeanEquicontinuousPt S y := by
    rw [isWeaklyMeanEquicontinuousPt_iff]; intro ε hε
    let M := Metric.diam (Set.univ : Set Y); have hM_nonneg : 0 ≤ M := Metric.diam_nonneg
    let η : ℝ := ε / (2 * (M + 1)); have hη_pos : 0 < η := by positivity
    obtain ⟨θ', hθ'_pos, hθ'⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hπ_cont) η hη_pos
    let θ : ℝ := min θ' (min η 1); have hθ_pos : 0 < θ := lt_min hθ'_pos (lt_min hη_pos zero_lt_one)
    have hθ_le_η : θ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_ex : ∀ x ∈ π ⁻¹' {y}, ∃ δ > 0,
        ∀ w ∈ Metric.ball x δ, upperWeakMeanDist T x w < (θ / 2) * θ := fun x hx ↦
      isWeaklyMeanEquicontinuousPt_iff.mp (hfib x hx) _ (mul_pos (half_pos hθ_pos) hθ_pos)
    let δ : X → ℝ := fun x ↦ if hx : x ∈ π ⁻¹' {y} then (hδ_ex x hx).choose else 1
    have hδ_spec : ∀ x ∈ π ⁻¹' {y},
        0 < δ x ∧ ∀ w ∈ Metric.ball x (δ x), upperWeakMeanDist T x w < (θ / 2) * θ :=
      fun x hx ↦ by dsimp only [δ]; split_ifs; exact (hδ_ex x hx).choose_spec
    let U : Set X := ⋃ x ∈ π ⁻¹' {y}, Metric.ball x (δ x)
    have hUc_closed : IsClosed (π '' Uᶜ) :=
      ((isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl.isCompact.image
        hπ_cont).isClosed
    have hy_mem : y ∈ (π '' Uᶜ)ᶜ := fun ⟨x, hxUc, hx_eq⟩ ↦
      hxUc (Set.mem_biUnion hx_eq (Metric.mem_ball_self (hδ_spec x hx_eq).1))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUc_closed.isOpen_compl y hy_mem
    refine ⟨r, hr_pos, fun y' hy' ↦ ?_⟩
    obtain ⟨w, rfl⟩ := hπ_surj y'
    have hwU : w ∈ U := by by_contra hwUc; exact hr_sub hy' ⟨w, hwUc, rfl⟩
    obtain ⟨x, hx_eq, hxw⟩ := Set.mem_iUnion₂.mp hwU
    have hev_T := eventually_lt_of_limsup_lt
      (upperWeakMeanDist_def T x w ▸ (hδ_spec x hx_eq).2 w hxw) (isBoundedUnder_weakMeanStep T x w)
    have hcnt_le : ∀ n : ℕ, permExceedCount S n η y (π w) ≤ permExceedCount T n (θ / 2) x w :=
      fun n ↦ by
      rw [permExceedCount_def, permExceedCount_def, Finset.le_inf'_iff]; intro σ _
      refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.card_le_card fun i hi ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hx_eq, ← hπ_semi.iterate_right (i.1 + 1) x, ← hπ_semi.iterate_right ((σ i).1 + 1) w]
        at hi
      exact (half_lt_self hθ_pos).trans_le ((min_le_left _ _).trans (not_lt.mp fun hlt ↦
        hi.not_ge (hθ' hlt).le))
    have hev_S : ∀ᶠ n in atTop, (permExceedCount S n η y (π w) : ℝ) / (n : ℝ) < θ :=
      hev_T.mono fun n hn ↦ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcnt_le n))
        (Nat.cast_nonneg n)).trans_lt (by nlinarith [half_pos hθ_pos,
          permExceedCount_mul_le_weakMeanStep T n (half_pos hθ_pos).le x w])
    have hup_le : upperWeakMeanDist S y (π w) ≤ M * θ + η := by
      rw [upperWeakMeanDist_def]
      refine limsup_le_of_le (isCoboundedUnder_le_weakMeanStep S y (π w)) (hev_S.mono fun n hn ↦ ?_)
      exact (weakMeanStep_le_diam_mul_permExceedCount S n hη_pos.le y (π w)).trans (by gcongr)
    have hbound : M * θ + η ≤ ε / 2 := by
      have hM1 : M + 1 ≠ 0 := by positivity
      exact (add_le_add (mul_le_mul_of_nonneg_left hθ_le_η hM_nonneg) le_rfl).trans_eq
        (by dsimp only [η]; field_simp [hM1])
    exact hup_le.trans_lt (hbound.trans_lt (half_lt_self hε))
  exact (isStrongMeanSensitivePt_iff_not_isWeaklyMeanEquicontinuousPt.mp hy) hy_wme

/-- If $\pi : (X, T) \to (Y, S)$ is a topological semiconjugacy between compact pseudometric
systems that is open at $x \in X$, and $y = \pi(x)$ is a strong mean sensitive point of $(Y, S)$,
then $x$ is a strong mean sensitive point of $(X, T)$. -/
theorem IsTopologicalSemiconj.isStrongMeanSensitivePt_of_isOpenMapAt {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {π : X → Y} {T : X → X} {S : Y → Y} (hπ : Dynamics.IsTopologicalSemiconj π T S)
    {x : X} {y : Y} (hxy : π x = y) (hopen : _root_.IsOpenMapAt π x)
    (hy : IsStrongMeanSensitivePt S y) : IsStrongMeanSensitivePt T x := by
  by_contra hnot
  have hx_wme : x ∈ weakMeanEquicontinuousSet T := mem_weakMeanEquicontinuousSet_iff.mpr
    (by_contra fun h ↦ hnot (isStrongMeanSensitivePt_iff_not_isWeaklyMeanEquicontinuousPt.mpr h))
  have hy_wme := IsTopologicalSemiconj.isWeaklyMeanEquicontinuousPt_of_isOpenMapAt hπ hx_wme hopen
  rw [hxy, mem_weakMeanEquicontinuousSet_iff] at hy_wme
  exact (isStrongMeanSensitivePt_iff_not_isWeaklyMeanEquicontinuousPt.mp hy) hy_wme

/-- If $\pi : (X, T) \to (Y, S)$ is a semi-open topological semiconjugacy between compact metric
systems with $(X, T)$ point-transitive and $(Y, S)$ strong mean sensitive, then $(X, T)$ is
strong mean sensitive. -/
theorem IsTopologicalSemiconj.isStrongMeanSensitive_of_isSemiOpenMap {X Y : Type*} [MetricSpace X]
    [CompactSpace X] [MetricSpace Y] [CompactSpace Y] {π : X → Y} {T : X → X} {S : Y → Y}
    (hT : Continuous T) (hπ : Dynamics.IsTopologicalSemiconj π T S) (hsemi : IsSemiOpenMap π)
    (htransX : Dynamics.IsPointTransitive T) (hsensY : IsStrongMeanSensitive S) :
    IsStrongMeanSensitive T := by
  obtain ⟨x₀, _⟩ := Dynamics.isPointTransitive_iff.mp htransX
  have : Nonempty X := ⟨x₀⟩
  rcases IsPointTransitive.isAlmostWeaklyMeanEquicontinuous_or_isStrongMeanSensitive
      hT htransX with halmost | hsens
  · exact (isAlmostWeaklyMeanEquicontinuous_not_and_isStrongMeanSensitive S
      ⟨IsTopologicalSemiconj.isAlmostWeaklyMeanEquicontinuous_of_isSemiOpenMap
        hT hπ hsemi halmost, hsensY⟩).elim
  · exact hsens

/-- If $\pi : (X, T) \to (Y, S)$ is a topological semiconjugacy from a compact metric system onto
a point-transitive strong mean sensitive compact metric system, then $(X, T)$ contains a
topologically transitive, strong mean sensitive closed invariant subsystem $(Z, T|_Z)$. -/
theorem IsTopologicalSemiconj.exists_subsystem_isStrongMeanSensitive {X Y : Type*} [MetricSpace X]
    [CompactSpace X] [MetricSpace Y] [CompactSpace Y] {π : X → Y}
    {T : X → X} {S : Y → Y} (hT : Continuous T)
    (htransY : Dynamics.IsPointTransitive S) (hπ : Dynamics.IsTopologicalSemiconj π T S)
    (hsensY : IsStrongMeanSensitive S) :
    ∃ (Z : Set X) (hZinv : Set.MapsTo T Z Z), Z.Nonempty ∧ IsClosed Z ∧
      Dynamics.IsTopologicallyTransitive (fun z : Z ↦ (⟨T z.1, hZinv z.2⟩ : Z)) ∧
      IsStrongMeanSensitive (fun z : Z ↦ (⟨T z.1, hZinv z.2⟩ : Z)) := by
  classical
  rcases Dynamics.isTopologicalSemiconj_iff.mp hπ with ⟨hπ_cont, hπ_surj, hπ_semi⟩
  obtain ⟨y, hy_tr⟩ := Dynamics.isPointTransitive_iff.mp htransY
  obtain ⟨x_init, _⟩ := hπ_surj y
  have : Nonempty X := ⟨x_init⟩
  let ℱ : Set (Set X) :=
    {K : Set X | K.Nonempty ∧ IsClosed K ∧ Set.MapsTo T K K ∧ π '' K = Set.univ}
  have huniv : (Set.univ : Set X) ∈ ℱ := ⟨Set.univ_nonempty, isClosed_univ,
    Set.mapsTo_univ _ _, by rw [Set.image_univ, hπ_surj.range_eq]⟩
  have hzorn : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ ℱ, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hchain ⟨K₀, hK₀⟩
    let L : Set X := ⋂ K ∈ c, K
    have hL_cl : IsClosed L := isClosed_biInter fun K hK ↦ (hc hK).2.1
    have hL_inv : Set.MapsTo T L L := fun x hx ↦
      Set.mem_iInter₂.mpr fun K hK ↦ (hc hK).2.2.1 (Set.mem_iInter₂.mp hx K hK)
    have hL_surj : π '' L = Set.univ := Set.eq_univ_of_forall fun w ↦ by
      have : Nonempty c := ⟨⟨K₀, hK₀⟩⟩
      have hdir : Directed (· ⊇ ·) (fun K : c ↦ (K : Set X) ∩ π ⁻¹' {w}) :=
        fun ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ ↦ (hchain.total h₁ h₂).elim
          (fun h ↦ ⟨⟨K₁, h₁⟩, Set.Subset.rfl, Set.inter_subset_inter_left _ h⟩)
          fun h ↦ ⟨⟨K₂, h₂⟩, Set.inter_subset_inter_left _ h, Set.Subset.rfl⟩
      have hcl_i : ∀ K : c, IsClosed ((K : Set X) ∩ π ⁻¹' {w}) := fun K ↦
        (hc K.2).2.1.inter (isClosed_singleton.preimage hπ_cont)
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun K : c ↦ (K : Set X) ∩ π ⁻¹' {w}) hdir
        (fun K ↦ let ⟨x, hxK, hxy⟩ := (hc K.2).2.2.2 ▸ Set.mem_univ w; ⟨x, hxK, hxy⟩)
        (fun K ↦ (hcl_i K).isCompact) hcl_i
      exact ⟨x, Set.mem_iInter₂.mpr fun K hK ↦ (Set.mem_iInter.mp hx ⟨K, hK⟩).1,
        (Set.mem_iInter.mp hx ⟨K₀, hK₀⟩).2⟩
    obtain ⟨x, hxL, _⟩ := hL_surj ▸ Set.mem_univ y
    exact ⟨L, ⟨⟨x, hxL⟩, hL_cl, hL_inv, hL_surj⟩, fun s hs ↦ Set.biInter_subset_of_mem hs⟩
  obtain ⟨Z, _, hZ_min⟩ := zorn_superset_nonempty ℱ hzorn Set.univ huniv
  rcases hZ_min.prop with ⟨hZ_ne, hZ_cl, hZ_inv, hZ_surj⟩
  let TZ : Z → Z := Set.MapsTo.restrict T Z Z hZ_inv
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_cl.isCompact
  have : Nonempty Z := hZ_ne.to_subtype
  have hTZ_cont : Continuous TZ := hT.continuousOn.mapsToRestrict hZ_inv
  have hπZ_factor : Dynamics.IsTopologicalSemiconj (fun z : Z ↦ π z.1) TZ S := by
    refine Dynamics.isTopologicalSemiconj_iff.mpr
      ⟨hπ_cont.comp continuous_subtype_val, fun w ↦ ?_, fun z ↦ hπ_semi z.1⟩
    obtain ⟨x, hxZ, rfl⟩ := hZ_surj ▸ Set.mem_univ w; exact ⟨⟨x, hxZ⟩, rfl⟩
  have hy_sens : IsStrongMeanSensitivePt S y :=
    let ⟨δ, hδ, h⟩ := isStrongMeanSensitive_iff.mp hsensY
    isStrongMeanSensitivePt_iff.mpr ⟨δ, hδ, h y⟩
  obtain ⟨x, hx_fib, hx_sens⟩ :=
    IsTopologicalSemiconj.exists_isStrongMeanSensitivePt_preimage hπZ_factor hy_sens
  change π x.1 = y at hx_fib
  let Z' : Set X := ⋂ N : ℕ, closure {w : X | ∃ n : ℕ, N ≤ n ∧ T^[n] x.1 = w}
  have hZ'_sub : Z' ⊆ Z := fun z hz ↦ closure_minimal
    (by rintro w ⟨n, _, rfl⟩; exact hZ_inv.iterate n x.2) hZ_cl (Set.mem_iInter.mp hz 0)
  have hZ'_inv : Set.MapsTo T Z' Z' := fun z hz ↦ Set.mem_iInter.mpr fun N ↦ by
    refine closure_mono ?_ (image_closure_subset_closure_image hT ⟨z, Set.mem_iInter.mp hz N, rfl⟩)
    rintro _ ⟨w, ⟨n, hnN, rfl⟩, rfl⟩
    exact ⟨n + 1, by omega, Function.iterate_succ_apply' T n x.1⟩
  have hS_hit_ge : ∀ (w : Y) (r : ℝ) (hr : 0 < r) (N : ℕ),
      ∃ n : ℕ, N ≤ n ∧ dist (S^[n] y) w < r := fun w r hr N ↦ by
    let F : Finset Y := (Finset.range N).image (fun k ↦ S^[k] y)
    let F' : Finset Y := F.filter (· ≠ w)
    let ε : ℝ := if hne : F'.Nonempty then min r (F'.inf' hne fun z ↦ dist w z) else r
    have hε : 0 < ε := by
      dsimp only [ε]; split_ifs with hne
      · exact lt_min hr ((Finset.lt_inf'_iff hne).mpr fun z hz ↦
          dist_pos.mpr (Finset.mem_filter.mp hz).2.symm)
      · exact hr
    obtain ⟨_, _, hsens_ball⟩ := isStrongMeanSensitive_iff.mp hsensY
    obtain ⟨v, hv_ball, hvδ⟩ := hsens_ball w ε hε
    have hvw : v ≠ w := by rintro rfl; simp only [upperWeakMeanDist_self] at hvδ; linarith
    have hv_notF : v ∉ (F : Set Y) := fun hvF ↦ by
      have hvF' : v ∈ F' := Finset.mem_filter.mpr ⟨hvF, hvw⟩
      have hε_le : ε ≤ dist w v := by
        dsimp only [ε]; split_ifs with hne'
        exacts [(min_le_right _ _).trans (Finset.inf'_le _ hvF'), (hne' ⟨v, hvF'⟩).elim]
      linarith [show dist w v < ε from dist_comm v w ▸ Metric.mem_ball.mp hv_ball]
    have hv_ball_r : v ∈ Metric.ball w r := by
      refine Metric.mem_ball.mpr ((Metric.mem_ball.mp hv_ball).trans_le ?_)
      dsimp only [ε]; split_ifs; exacts [min_le_left _ _, le_rfl]
    obtain ⟨_, ⟨hwr, hnF⟩, ⟨n, rfl⟩⟩ :=
      (Dynamics.isTransitivePoint_iff.mp hy_tr).inter_open_nonempty
        _ (Metric.isOpen_ball.sdiff F.finite_toSet.isClosed) ⟨v, hv_ball_r, hv_notF⟩
    refine ⟨n, ?_, Metric.mem_ball.mp hwr⟩; by_contra hnlt
    exact hnF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
  have hZ'_surj : π '' Z' = Set.univ := Set.eq_univ_of_forall fun w ↦ by
    choose n hn_ge hn_dist using fun k : ℕ ↦ hS_hit_ge w (1 / (k + 1 : ℝ)) (by positivity) k
    obtain ⟨z₀, ψ, hψ_mono, hψ_lim⟩ :=
      CompactSpace.tendsto_subseq (fun k ↦ (⟨T^[n k] x.1, hZ_inv.iterate (n k) x.2⟩ : Z))
    have hψ_val : Tendsto (fun j ↦ T^[n (ψ j)] x.1) atTop (𝓝 z₀.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hψ_lim
    have hz₀_mem : z₀.1 ∈ Z' := Set.mem_iInter.mpr fun N ↦
      mem_closure_of_tendsto hψ_val (eventually_atTop.mpr ⟨N, fun j hj ↦
        ⟨n (ψ j), hj.trans ((hψ_mono.id_le j).trans (hn_ge (ψ j))), rfl⟩⟩)
    have hπ_lim2 : Tendsto (fun j ↦ π (T^[n (ψ j)] x.1)) atTop (𝓝 w) := by
      have heq : (fun j ↦ π (T^[n (ψ j)] x.1)) = fun j ↦ S^[n (ψ j)] y :=
        funext fun j ↦ by rw [hπ_semi.iterate_right (n (ψ j)) x.1, hx_fib]
      rw [heq, Metric.tendsto_atTop]; intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun j hj ↦ (hn_dist (ψ j)).trans (lt_of_le_of_lt ?_ hK)⟩
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (hj.trans (hψ_mono.id_le j)))
    exact ⟨z₀.1, hz₀_mem, tendsto_nhds_unique (hπ_cont.continuousAt.tendsto.comp hψ_val) hπ_lim2⟩
  obtain ⟨x₀, hx₀, _⟩ := hZ'_surj ▸ Set.mem_univ y
  have hZ'_eq : Z' = Z :=
    hZ_min.eq_of_le ⟨⟨x₀, hx₀⟩, isClosed_iInter fun _ ↦ isClosed_closure, hZ'_inv, hZ'_surj⟩
      hZ'_sub
  have hx_tr : Dynamics.IsTransitivePoint TZ x := by
    rw [Dynamics.isTransitivePoint_iff, dense_iff_inter_open]
    intro U hU ⟨z, hzU⟩; obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨_, hmemV, ⟨n, _, rfl⟩⟩ := mem_closure_iff.mp
      (Set.mem_iInter.mp ((Set.ext_iff.mp hZ'_eq z.1).mpr z.2) 0) V hVo hzU
    exact ⟨TZ^[n] x, by rw [Set.mem_preimage, iterate_restrict_val hZ_inv]; exact hmemV, ⟨n, rfl⟩⟩
  have hTZ_tr : Dynamics.IsTopologicallyTransitive TZ := by
    rw [Dynamics.isTopologicallyTransitive_iff]
    intro U V hU hUne hV ⟨v, hvV⟩
    obtain ⟨_, hmU, ⟨m, rfl⟩⟩ :=
      (Dynamics.isTransitivePoint_iff.mp hx_tr).inter_open_nonempty U hU hUne
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨_, hmemW, ⟨k, hmk, rfl⟩⟩ := mem_closure_iff.mp
      (Set.mem_iInter.mp ((Set.ext_iff.mp hZ'_eq v.1).mpr v.2) m) W hWo hvV
    refine ⟨k - m, TZ^[k - m] (TZ^[m] x), ⟨TZ^[m] x, hmU, rfl⟩, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmk, Set.mem_preimage,
      iterate_restrict_val hZ_inv]
    exact hmemW
  exact ⟨Z, hZ_inv, hZ_ne, hZ_cl, hTZ_tr,
    hx_sens.isStrongMeanSensitive_of_isTransitivePoint hTZ_cont hx_tr⟩

/-- For an invertible minimal continuous map $T$ on a compact metric space $X$, if there exist
$x, y \in X$ and $\delta > 0$ with $\liminf_{k \to \infty} d(T^{-k} x, T^{-k} y) = 0$ and
$\overline{F}(x, y) > \delta$, then $(X, T)$ is both strong mean sensitive and strong sensitive in
the mean. -/
theorem Homeomorph.isStrongMeanSensitive_and_isStrongSensitiveInMean_of_isMinimalMap {X : Type*}
    [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) (hmin : Dynamics.IsMinimalMap (⇑T))
    {x y : X} {δ : ℝ} (hδ : 0 < δ)
    (hlim : liminf (fun k : ℕ ↦ dist ((T.symm)^[k] x) ((T.symm)^[k] y)) atTop = 0)
    (hupper : δ < upperWeakMeanDist (⇑T) x y) :
    IsStrongMeanSensitive (⇑T) ∧ IsStrongSensitiveInMean (⇑T) := by
  have hsens : IsStrongMeanSensitive (⇑T) := by
    rcases IsMinimalMap.isWeaklyMeanEquicontinuous_or_isStrongMeanSensitive T.continuous hmin with
        hwme | hsm
    · exfalso; obtain ⟨η, hη, hball⟩ := isWeaklyMeanEquicontinuous_uniform hwme δ hδ
      have hcobd : IsCoboundedUnder (· ≥ ·) atTop
          (fun k : ℕ ↦ dist ((T.symm)^[k] x) ((T.symm)^[k] y)) :=
        isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall fun k ↦
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
      obtain ⟨k, _, hk⟩ := (frequently_atTop.mp (frequently_lt_of_liminf_lt hcobd (hlim ▸ hη))) 0
      have hwm := hball ((T.symm)^[k] x) ((T.symm)^[k] y) hk
      have hinv : ∀ z : X, (⇑T)^[k] ((T.symm)^[k] z) = z := fun z ↦ T.rightInverse_symm.iterate k z
      rw [← upperWeakMeanDist_iterate (⇑T) ((T.symm)^[k] x) ((T.symm)^[k] y) k k,
        hinv x, hinv y] at hwm
      exact (hupper.trans hwm).false
    · exact hsm
  exact ⟨hsens,
    (IsMinimalMap.isStrongSensitiveInMean_iff_isStrongMeanSensitive T.continuous hmin).mpr hsens⟩

private lemma upperWeakMeanDist_le_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] {T : X → X} {S : Y → Y} {x₁ x₂ : X} {y₁ y₂ : Y}
    (h : ∀ m n : ℕ, dist (T^[m] x₁) (T^[n] x₂) ≤ dist (S^[m] y₁) (S^[n] y₂)) :
    upperWeakMeanDist T x₁ x₂ ≤ upperWeakMeanDist S y₁ y₂ := by
  have hs : ∀ n : ℕ, weakMeanStep T n x₁ x₂ ≤ weakMeanStep S n y₁ y₂ := fun n ↦ by
    rw [weakMeanStep_def, weakMeanStep_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [permDistSum_def, permDistSum_def, Finset.le_inf'_iff]
    exact fun σ _ ↦ (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.sum_le_sum fun _ _ ↦ h _ _)
  rw [upperWeakMeanDist_def, upperWeakMeanDist_def]
  exact limsup_le_limsup (Eventually.of_forall hs) (isCoboundedUnder_le_weakMeanStep T x₁ x₂)
    (isBoundedUnder_weakMeanStep S y₁ y₂)

/-- If $(X, T)$ is strong mean sensitive on a compact pseudometric space, then the product system
$(X \times Y, T \times S)$ with any compact pseudometric system $(Y, S)$ is strong mean
sensitive. -/
theorem isStrongMeanSensitive_prod_left {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] {T : X → X} (S : Y → Y)
    (hT : IsStrongMeanSensitive T) : IsStrongMeanSensitive (Prod.map T S) := by
  obtain ⟨δ, hδ, h⟩ := isStrongMeanSensitive_iff.mp hT
  refine isStrongMeanSensitive_iff.mpr ⟨δ, hδ, fun ⟨x, y⟩ ε hε ↦ ?_⟩
  obtain ⟨u, hu, huδ⟩ := h x ε hε
  refine ⟨(u, y), by simpa [Metric.mem_ball, Prod.dist_eq] using hu, huδ.trans_le ?_⟩
  exact upperWeakMeanDist_le_of_dist_le fun m n ↦ by
    simp only [Prod.map_iterate, Prod.map_apply, Prod.dist_eq]; exact le_max_left _ _

/-- If $(Y, S)$ is strong mean sensitive on a compact pseudometric space, then the product system
$(X \times Y, T \times S)$ with any compact pseudometric system $(X, T)$ is strong mean
sensitive. -/
theorem isStrongMeanSensitive_prod_right {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (T : X → X) {S : Y → Y}
    (hS : IsStrongMeanSensitive S) : IsStrongMeanSensitive (Prod.map T S) := by
  obtain ⟨δ, hδ, h⟩ := isStrongMeanSensitive_iff.mp hS
  refine isStrongMeanSensitive_iff.mpr ⟨δ, hδ, fun ⟨x, y⟩ ε hε ↦ ?_⟩
  obtain ⟨v, hv, hvδ⟩ := h y ε hε
  refine ⟨(x, v), by simpa [Metric.mem_ball, Prod.dist_eq] using hv, hvδ.trans_le ?_⟩
  exact upperWeakMeanDist_le_of_dist_le fun m n ↦ by
    simp only [Prod.map_iterate, Prod.map_apply, Prod.dist_eq]; exact le_max_right _ _

end FactorsMinimalAndProducts

end Papers.arxiv_2401_09741
