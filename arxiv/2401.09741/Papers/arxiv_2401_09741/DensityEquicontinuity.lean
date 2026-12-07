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

public import Papers.arxiv_2401_09741.StrongMeanSensitivity
public import Papers.arxiv_2401_09741.MeanTuples
import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic

/-!
# Weak Density-Equicontinuity, Density $\overline{F}$-Sensitivity, and §§6–7 Errata Counterexamples

Formalization of Section 7 (`main.tex:1231–1394`) of Yang and Huang,
*"A note on weak mean equicontinuity and strong mean sensitivity"*, `arXiv:2401.09741v2`, plus the
`Option (ℕ → Bool)` and $\mathbb{Z}/3\mathbb{Z} \times \{0,1\}^\mathbb{N}$ errata counterexamples:
Propositions 7.1, 7.2, 7.5, 7.6 backward, Theorem 7.7 (`densityFSensitiveTuples`), and the seven
counterexamples (`prop7_2_part2_counterexample`, `thm6_3_forward_counterexample`,
`thm6_5_forward_counterexample`, `thm6_10_forward_counterexample`,
`cor6_11_backward_counterexample`, `prop7_6_forward_counterexample`,
`thm6_16_part2_counterexample`).
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### Private Helpers -/

section Helpers

private lemma isBoundedUnder_div_nat {f : ℕ → ℕ} (hf : ∀ n, f n ≤ n) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) :=
  isBoundedUnder_of ⟨1, fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (hf n))⟩

private lemma isCoboundedUnder_le_div_nat (f : ℕ → ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ by positivity)

private lemma limsup_permExceedCount_nonneg {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (ε : ℝ) (x y : X) :
    0 ≤ limsup (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) atTop :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ by positivity)
    (isBoundedUnder_div_nat fun n ↦ permExceedCount_le_n T n ε x y)

private lemma limsup_permExceedCount_antitone {X : Type*} [PseudoMetricSpace X] (T : X → X)
    {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (x y : X) :
    limsup (fun n : ℕ ↦ (permExceedCount T n ε₂ x y : ℝ) / (n : ℝ)) atTop ≤
      limsup (fun n : ℕ ↦ (permExceedCount T n ε₁ x y : ℝ) / (n : ℝ)) atTop :=
  limsup_le_limsup (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (permExceedCount_antitone T n h x y)) (Nat.cast_nonneg n))
    (isCoboundedUnder_le_div_nat _) (isBoundedUnder_div_nat fun n ↦ permExceedCount_le_n T n _ x y)

private lemma dense_of_isOpen_of_preimage_subset {X : Type*} [TopologicalSpace X] {T : X → X}
    (htrans : Dynamics.IsTopologicallyTransitive T) {U : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hinv : T ⁻¹' U ⊆ U) : Dense U := by
  have hiter (n : ℕ) : T^[n] ⁻¹' U ⊆ U := Nat.rec Set.Subset.rfl (fun _ ih _ hx ↦
    ih (by rw [Set.mem_preimage, Function.iterate_succ_apply'] at hx; exact hinv hx)) n
  exact dense_iff_inter_open.mpr fun V hV hVne ↦ let ⟨n, x, hxV, hxU⟩ :=
    (Dynamics.isTopologicallyTransitive_iff_preimage.mp htrans) V U hV hVne hU hUne
    ⟨x, hxV, hiter n hxU⟩

private lemma mem_of_preimage_subset_of_isTransitivePoint {X : Type*} [TopologicalSpace X]
    {T : X → X} {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hinv : T ⁻¹' U ⊆ U)
    {x : X} (hx : Dynamics.IsTransitivePoint T x) : x ∈ U := by
  obtain ⟨_, hyU, ⟨n, rfl⟩⟩ := (Dynamics.isTransitivePoint_iff.mp hx).inter_open_nonempty U hU hUne
  induction n with
  | zero => exact hyU
  | succ n ih => dsimp only at hyU; rw [Function.iterate_succ_apply'] at hyU; exact ih (hinv hyU)

private lemma permHitCount_eq_zero_of_forall {X : Type*} (T : X → X) (n : ℕ) (U₁ U₂ : Set X)
    (y₁ y₂ : X) (σ : Equiv.Perm (Fin n))
    (h : ∀ i : Fin n, ¬ (T^[i.1 + 1] y₁ ∈ U₁ ∧ T^[(σ i).1 + 1] y₂ ∈ U₂)) :
    permHitCount T n U₁ U₂ y₁ y₂ = 0 := by
  rw [permHitCount_def]
  refine Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (Finset.mem_univ σ)).trans_eq
    (Finset.card_eq_zero.mpr (Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact h i)))

private lemma permExceedCount_le_card {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (η : ℝ) (x y : X) (σ : Equiv.Perm (Fin n)) {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ i, p i ↔ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y)) :
    permExceedCount T n η x y ≤ (Finset.univ.filter p).card :=
  permExceedCount_def T n η x y ▸ (Finset.inf'_le _ (Finset.mem_univ σ)).trans_eq
    (congrArg Finset.card (Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp]))

private lemma exists_permExceedCount {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (η : ℝ) (x y : X) : ∃ σ : Equiv.Perm (Fin n), permExceedCount T n η x y =
      (@Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
        (Classical.decPred _) Finset.univ).card :=
  let ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty _
  ⟨σ, (permExceedCount_def T n η x y).trans hσ⟩

end Helpers

/-! ### Proposition 7.1: Weak Mean Equicontinuity via Weak Density-$t$-Equicontinuity -/

section Prop7_1

/-- On a compact pseudometric space, $(X, T)$ is weakly mean equicontinuous if and only if it is
weakly density-$t$-equicontinuous for every $t \in [0, 1)$. -/
theorem isWeaklyMeanEquicontinuous_iff_forall_isWeaklyDensityTEquicontinuous {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} :
    IsWeaklyMeanEquicontinuous T ↔
      ∀ t : ℝ, 0 ≤ t → t < 1 → IsWeaklyDensityTEquicontinuous T t := by
  rw [isWeaklyMeanEquicontinuous_iff_limsup_permExceedCount]; constructor
  · intro hWME t _ ht1; rw [isWeaklyDensityTEquicontinuous_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hWME (min ε (1 - t)) (lt_min hε (sub_pos.mpr ht1))
    exact ⟨δ, hδ, fun x y hxy ↦ (limsup_permExceedCount_antitone T (min_le_left _ _) x y).trans
      ((hball x y hxy).le.trans (min_le_right _ _))⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := isWeaklyDensityTEquicontinuous_iff.mp
      (h (max 0 (1 - ε / 2)) (le_max_left _ _) (max_lt one_pos (by linarith))) ε hε
    exact ⟨δ, hδ, fun x y hxy ↦
      (hball x y hxy).trans_lt (by linarith [le_max_right (0 : ℝ) (1 - ε / 2)])⟩

end Prop7_1

/-! ### Proposition 7.2: Topological Properties of $D_\varepsilon$ and $D_{\overline{F}}$ -/

section Prop7_2

/-- Symmetry of permutation exceedance counts in the initial points `x` and `y`. -/
lemma permExceedCount_comm {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (η : ℝ)
    (x y : X) : permExceedCount T n η x y = permExceedCount T n η y x := by
  classical
  suffices h : ∀ a b, permExceedCount T n η a b ≤ permExceedCount T n η b a from
    le_antisymm (h x y) (h y x)
  intro a b; rw [permExceedCount_def T n η b a, Finset.le_inf'_iff]; intro σ _
  refine (permExceedCount_le_card T n η a b σ⁻¹ fun _ ↦ .rfl).trans_eq (Finset.card_bij
    (fun i _ ↦ σ⁻¹ i) (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [dist_comm] using (Finset.mem_filter.mp hi).2⟩) (fun _ _ _ _ e ↦ σ⁻¹.injective e)
    fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [dist_comm] using (Finset.mem_filter.mp hj).2⟩, by simp⟩)

/-- Triangle inequality for permutation exceedance counts: the number of indices exceeding
`ε₁ + ε₂` from `x` to `z` is at most the sum of the exceedance counts at `ε₁` from `x` to `y` and
at `ε₂` from `y` to `z`. -/
lemma permExceedCount_triangle {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (ε₁ ε₂ : ℝ) (x y z : X) :
    permExceedCount T n (ε₁ + ε₂) x z ≤
      permExceedCount T n ε₁ x y + permExceedCount T n ε₂ y z := by
  classical
  obtain ⟨σ₁, hσ₁⟩ := exists_permExceedCount T n ε₁ x y
  obtain ⟨σ₂, hσ₂⟩ := exists_permExceedCount T n ε₂ y z; rw [hσ₁, hσ₂]
  refine (permExceedCount_le_card T n (ε₁ + ε₂) x z (σ₁.trans σ₂) fun _ ↦ .rfl).trans ?_
  let A := Finset.univ.filter fun i : Fin n ↦ ε₁ < dist (T^[i.1 + 1] x) (T^[(σ₁ i).1 + 1] y)
  let B := Finset.univ.filter fun i : Fin n ↦
    ε₂ < dist (T^[(σ₁ i).1 + 1] y) (T^[(σ₂ (σ₁ i)).1 + 1] z)
  have hsub : Finset.univ.filter (fun i : Fin n ↦
      ε₁ + ε₂ < dist (T^[i.1 + 1] x) (T^[((σ₁.trans σ₂) i).1 + 1] z)) ⊆ A ∪ B := fun i hi ↦ by
    have hi' := (Finset.mem_filter.mp hi).2; rw [Equiv.trans_apply] at hi'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
    by_contra hnot; push Not at hnot
    linarith [dist_triangle (T^[i.1 + 1] x) (T^[(σ₁ i).1 + 1] y) (T^[(σ₂ (σ₁ i)).1 + 1] z)]
  have hB : B.card = (Finset.univ.filter fun j : Fin n ↦
      ε₂ < dist (T^[j.1 + 1] y) (T^[(σ₂ j).1 + 1] z)).card := Finset.card_bij (fun i _ ↦ σ₁ i)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ e ↦ σ₁.injective e) fun j hj ↦ ⟨σ₁.symm j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by rw [hB]))

/-- One-step shift inequality for permutation exceedance counts: shifting both initial points
forward by one iterate changes `permExceedCount` by at most `2`. -/
lemma permExceedCount_shift_diff_le {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (ε : ℝ) (u v : X) :
    permExceedCount T n ε u v ≤ permExceedCount T n ε (T u) (T v) + 2 := by
  classical
  rcases le_or_gt n 2 with hn2 | hn2; · exact (permExceedCount_le_n T n ε u v).trans (by omega)
  have : NeZero n := ⟨by omega⟩
  let c : Equiv.Perm (Fin n) := Equiv.addRight (1 : Fin n)
  obtain ⟨τ, hτ⟩ := exists_permExceedCount T n ε (T u) (T v); rw [hτ]
  let σ : Equiv.Perm (Fin n) := c⁻¹.trans (τ.trans c)
  refine (permExceedCount_le_card T n ε u v σ fun _ ↦ .rfl).trans ?_
  let F := Finset.univ.filter fun i : Fin n ↦ ε < dist (T^[i.1 + 1] u) (T^[(σ i).1 + 1] v)
  let G := Finset.univ.filter fun j : Fin n ↦ ε < dist (T^[j.1 + 1] (T u)) (T^[(τ j).1 + 1] (T v))
  let bad : Finset (Fin n) := {⟨n - 1, by omega⟩, τ⁻¹ ⟨n - 1, by omega⟩}
  have hsub : F.map c⁻¹.toEmbedding ⊆ G ∪ bad := fun j hj ↦ by
    obtain ⟨i, hiF, hij⟩ := Finset.mem_map.mp hj
    have hdist : ε < dist (T^[(c j).1 + 1] u) (T^[(c (τ j)).1 + 1] v) := by
      rw [← (by simp [σ] : σ (c j) = c (τ j)), ← (by rw [← hij]; simp : i = c j)]
      exact (Finset.mem_filter.mp hiF).2
    by_cases hj1 : j.1 + 1 < n
    · by_cases hj2 : (τ j).1 + 1 < n
      · have hc (k : Fin n) (hk : k.1 + 1 < n) : (c k).1 = k.1 + 1 := by
          simp [c, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hk]
        simp only [hc j hj1, hc (τ j) hj2, Function.iterate_succ_apply] at hdist
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩)
      · have htv : (τ j).1 = n - 1 := by have := (τ j).2; omega
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (τ.injective (Fin.ext (by simp [htv])))))
    · exact Finset.mem_union_right _ (Finset.mem_insert.mpr
        (Or.inl (Fin.ext (by have := j.2; change j.1 = n - 1; omega))))
  exact (Finset.card_map _).symm.trans_le ((Finset.card_le_card hsub).trans
    ((Finset.card_union_le G bad).trans (Nat.add_le_add_left ((Finset.card_insert_le _ _).trans
      (by simp)) _)))

private lemma limsup_permExceedCount_le_iterate {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (k : ℕ) (ε : ℝ) (u v : X) :
    limsup (fun n : ℕ ↦ (permExceedCount T n ε u v : ℝ) / (n : ℝ)) atTop ≤
      limsup (fun n : ℕ ↦ (permExceedCount T n ε (T^[k] u) (T^[k] v) : ℝ) / (n : ℝ)) atTop := by
  have hshift (n : ℕ) : permExceedCount T n ε u v ≤
      permExceedCount T n ε (T^[k] u) (T^[k] v) + 2 * k := Nat.rec (by simp) (fun j ih ↦ by
    have hs := permExceedCount_shift_diff_le T n ε (T^[j] u) (T^[j] v)
    simp_rw [← Function.iterate_succ_apply'] at hs; omega) k
  have hvan : Tendsto (fun n : ℕ ↦ (2 * k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbd := isBoundedUnder_div_nat fun n ↦ permExceedCount_le_n T n ε (T^[k] u) (T^[k] v)
  exact ((limsup_le_limsup (Eventually.of_forall fun n ↦ (div_le_div_of_nonneg_right
    (by exact_mod_cast hshift n) (Nat.cast_nonneg n)).trans_eq (add_div _ _ _))
    (isCoboundedUnder_le_div_nat _) (isBoundedUnder_le_add hbd hvan.isBoundedUnder_le)).trans
    (limsup_add_le (isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩) hbd hvan.isCoboundedUnder_le
      hvan.isBoundedUnder_le)).trans_eq (by rw [hvan.limsup_eq, add_zero])

private lemma limsup_permExceedCount_add_le {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (ε₁ ε₂ : ℝ) (x y z : X) :
    limsup (fun n : ℕ ↦ (permExceedCount T n (ε₁ + ε₂) x z : ℝ) / (n : ℝ)) atTop ≤
      limsup (fun n : ℕ ↦ (permExceedCount T n ε₁ y x : ℝ) / (n : ℝ)) atTop +
        limsup (fun n : ℕ ↦ (permExceedCount T n ε₂ y z : ℝ) / (n : ℝ)) atTop := by
  have hbd1 := isBoundedUnder_div_nat fun n ↦ permExceedCount_le_n T n ε₁ y x
  have hbd2 := isBoundedUnder_div_nat fun n ↦ permExceedCount_le_n T n ε₂ y z
  refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_) (isCoboundedUnder_le_div_nat _)
    (isBoundedUnder_le_add hbd1 hbd2)).trans (limsup_add_le
    (isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩) hbd1 (isCoboundedUnder_le_div_nat _) hbd2)
  rw [Pi.add_apply, ← add_div, ← permExceedCount_comm T n ε₁ x y]
  exact div_le_div_of_nonneg_right (by exact_mod_cast permExceedCount_triangle T n ε₁ ε₂ x y z)
    (Nat.cast_nonneg n)

/-- For every $\varepsilon \in \mathbb{R}$, the $\varepsilon$-density-equicontinuity locus
$D_\varepsilon(X, T)$ is open. -/
theorem isOpen_weakDensityEquicontinuousSetEps {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (ε : ℝ) : IsOpen (weakDensityEquicontinuousSetEps T ε) := by
  refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := mem_weakDensityEquicontinuousSetEps_iff.mp hx
  have hsub {y w : X} (hy : y ∈ Metric.ball x (δ / 2)) (hw : w ∈ Metric.ball y (δ / 2)) :
      w ∈ Metric.ball x δ := by rw [Metric.mem_ball] at hy hw ⊢; linarith [dist_triangle w y x]
  exact ⟨δ / 2, half_pos hδ, fun y hy ↦ mem_weakDensityEquicontinuousSetEps_iff.mpr
    ⟨δ / 2, half_pos hδ, fun u hu v hv ↦ hball u (hsub hy hu) v (hsub hy hv)⟩⟩

/-- For a continuous map $T$ on a pseudometric space, $D_\varepsilon(X, T)$ is inversely
invariant under $T$, i.e. $T^{-1}(D_\varepsilon(X, T)) \subseteq D_\varepsilon(X, T)$. -/
theorem preimage_weakDensityEquicontinuousSetEps_subset {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : Continuous T) (ε : ℝ) :
    T ⁻¹' weakDensityEquicontinuousSetEps T ε ⊆ weakDensityEquicontinuousSetEps T ε := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := mem_weakDensityEquicontinuousSetEps_iff.mp hx
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hT.continuousAt δ hδ
  refine mem_weakDensityEquicontinuousSetEps_iff.mpr ⟨η, hη, fun y hy z hz ↦ le_antisymm ?_
    (limsup_permExceedCount_nonneg T ε y z)⟩
  have h1 := hball (T y) (Metric.mem_ball.mpr (hcont hy)) (T z) (Metric.mem_ball.mpr (hcont hz))
  exact (limsup_permExceedCount_le_iterate T 1 ε y z).trans_eq (by simpa using h1)

/-- On a pseudometric space, the set of weakly density-equicontinuous points equals the countable
intersection $\bigcap_{m \in \mathbb{N}} D_{1/(m+1)}(X, T)$. -/
theorem weakDensityEquicontinuousSet_eq_iInter {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weakDensityEquicontinuousSet T =
      ⋂ m : ℕ, weakDensityEquicontinuousSetEps T (1 / (m + 1 : ℝ)) := by
  ext x; simp only [mem_weakDensityEquicontinuousSet_iff, isWeaklyDensityEquicontinuousPt_iff,
    Set.mem_iInter, mem_weakDensityEquicontinuousSetEps_iff]
  refine ⟨fun hx m ↦ ?_, fun hx ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := hx (1 / (2 * (m + 1 : ℝ))) (by positivity)
    refine ⟨δ, hδ, fun y hy z hz ↦ le_antisymm ?_ (limsup_permExceedCount_nonneg T _ y z)⟩
    have hub := limsup_permExceedCount_add_le T (1 / (2 * (m + 1 : ℝ)))
      (1 / (2 * (m + 1 : ℝ))) y x z
    have hsplit : (1 : ℝ) / (m + 1 : ℝ) = 1 / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) := by
      rw [← add_div, one_add_one_eq_two, ← div_div, div_self two_ne_zero]
    rwa [← hsplit, hball y hy, hball z hz, add_zero] at hub
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨δ, hδ, hball⟩ := hx m
    exact ⟨δ, hδ, fun y hy ↦ le_antisymm ((limsup_permExceedCount_antitone T hm.le x y).trans_eq
      (hball x (Metric.mem_ball_self hδ) y hy)) (limsup_permExceedCount_nonneg T ε x y)⟩

/-- On a pseudometric space, the set of weakly density-equicontinuous points is a $G_\delta$
subset. -/
theorem isGδ_weakDensityEquicontinuousSet {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsGδ (weakDensityEquicontinuousSet T) :=
  weakDensityEquicontinuousSet_eq_iInter T ▸
    IsGδ.iInter_of_isOpen fun _ ↦ isOpen_weakDensityEquicontinuousSetEps T _

/-- For a continuous topologically transitive map on a pseudometric space, the set of weakly
density-equicontinuous points is either empty or residual. -/
theorem weakDensityEquicontinuousSet_eq_empty_or_residual {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T) :
    weakDensityEquicontinuousSet T = ∅ ∨ weakDensityEquicontinuousSet T ∈ residual X := by
  by_cases hne : ∀ m : ℕ, (weakDensityEquicontinuousSetEps T (1 / (m + 1 : ℝ))).Nonempty
  · right; rw [weakDensityEquicontinuousSet_eq_iInter, countable_iInter_mem]
    exact fun m ↦ residual_of_dense_open (isOpen_weakDensityEquicontinuousSetEps T _)
      (dense_of_isOpen_of_preimage_subset htrans (isOpen_weakDensityEquicontinuousSetEps T _)
        (hne m) (preimage_weakDensityEquicontinuousSetEps_subset hT _))
  · left; push Not at hne; obtain ⟨m, hm⟩ := hne; rw [weakDensityEquicontinuousSet_eq_iInter]
    exact Set.eq_empty_of_subset_empty fun x hx ↦ hm ▸ Set.mem_iInter.mp hx m

private lemma optionPiBoolPtShift_weakDensityEquicontinuousSet :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    weakDensityEquicontinuousSet optionPiBoolPtShift = {none} := by
  intro _
  have : CompactSpace (Option (ℕ → Bool)) := optionPiBool_compact
  ext x; rw [Set.mem_singleton_iff]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · cases x with
    | none => rfl
    | some s =>
      exfalso
      have hwme : some s ∈ weakMeanEquicontinuousSet optionPiBoolPtShift := by
        rw [mem_weakMeanEquicontinuousSet_iff, isWeaklyMeanEquicontinuousPt_iff]; intro ε hε
        let M := Metric.diam (Set.univ : Set (Option (ℕ → Bool)))
        have hM : 0 ≤ M := Metric.diam_nonneg
        let η := (ε / 2) / (M + 1)
        have hη : 0 < η := by positivity
        obtain ⟨δ, hδ, hball⟩ := isWeaklyDensityEquicontinuousPt_iff.mp
          (mem_weakDensityEquicontinuousSet_iff.mp hx) η hη
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        have hev : ∀ᶠ n in atTop,
            (permExceedCount optionPiBoolPtShift n η (some s) y : ℝ) / (n : ℝ) < η :=
          eventually_lt_of_limsup_lt ((hball y hy).trans_lt hη)
            (isBoundedUnder_div_nat fun n ↦ permExceedCount_le_n _ n _ _ _)
        have hbd : IsCoboundedUnder (· ≤ ·) atTop
            (fun n : ℕ ↦ weakMeanStep optionPiBoolPtShift n (some s) y) :=
          isCoboundedUnder_le_of_eventually_le atTop
            (Eventually.of_forall fun _ ↦ weakMeanStep_nonneg _ _ _ _)
        rw [upperWeakMeanDist_def]
        refine ((limsup_le_limsup (hev.mono fun n hn ↦ ?_) hbd
          isBoundedUnder_const).trans_eq (limsup_const (ε / 2))).trans_lt (half_lt_self hε)
        calc weakMeanStep optionPiBoolPtShift n (some s) y
            ≤ M * ((permExceedCount optionPiBoolPtShift n η (some s) y : ℝ) / (n : ℝ)) + η :=
              weakMeanStep_le_diam_mul_permExceedCount optionPiBoolPtShift n hη.le (some s) y
          _ ≤ M * η + η := by gcongr
          _ = (M + 1) * ((ε / 2) / (M + 1)) := by dsimp [η]; ring
          _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
      rw [optionPiBoolPtShift_weakMeanEquicontinuousSet, Set.mem_singleton_iff] at hwme
      simp at hwme
  · subst hx; rw [mem_weakDensityEquicontinuousSet_iff, isWeaklyDensityEquicontinuousPt_iff]
    refine fun ε hε ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    have hy_none : y = none := by
      cases y with
      | none => rfl
      | some s =>
        exfalso; rw [Metric.mem_ball, optionPiBoolMetricSpace_dist, optionPiBoolDist_some_none]
          at hy
        linarith
    subst hy_none
    have hzero (n : ℕ) : permExceedCount optionPiBoolPtShift n ε none none = 0 :=
      Nat.eq_zero_of_le_zero ((permExceedCount_le_card optionPiBoolPtShift n ε none none
        (Equiv.refl _) fun _ ↦ .rfl).trans_eq (Finset.card_eq_zero.mpr
        (Finset.eq_empty_of_forall_notMem fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.refl_apply, dist_self]
            at hi
          linarith)))
    simp [hzero]

/-- Erratum counterexample showing the empty-or-residual dichotomy for
`weakDensityEquicontinuousSet` fails under mere point-transitivity: `optionPiBoolPtShift` is
continuous and point-transitive on the compact metric space `Option (ℕ → Bool)`, yet
$D = \{\mathrm{none}\}$ is neither empty nor residual. -/
theorem prop7_2_part2_counterexample :
    ∃ (m : MetricSpace (Option (ℕ → Bool))) (T : Option (ℕ → Bool) → Option (ℕ → Bool)),
      let _ : MetricSpace (Option (ℕ → Bool)) := m
      CompactSpace (Option (ℕ → Bool)) ∧ Continuous T ∧ Dynamics.IsPointTransitive T ∧
        weakDensityEquicontinuousSet T = {none} ∧ weakDensityEquicontinuousSet T ≠ ∅ ∧
        weakDensityEquicontinuousSet T ∉ residual (Option (ℕ → Bool)) := by
  let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
  have : CompactSpace (Option (ℕ → Bool)) := optionPiBool_compact
  have hnot_res :
      ({none} : Set (Option (ℕ → Bool))) ∉ residual (Option (ℕ → Bool)) := fun hr ↦ by
    have heq : ({none} : Set (Option (ℕ → Bool))) = Set.univ := by
      rw [← isClosed_singleton.closure_eq, (dense_of_mem_residual hr).closure_eq]
    have hmem :
        (some (fun _ ↦ false) : Option (ℕ → Bool)) ∈ ({none} : Set (Option (ℕ → Bool))) :=
      heq ▸ Set.mem_univ _
    simp at hmem
  exact ⟨optionPiBoolMetricSpace, optionPiBoolPtShift, optionPiBool_compact,
    optionPiBoolPtShift_continuous, optionPiBoolPtShift_isPointTransitive,
    optionPiBoolPtShift_weakDensityEquicontinuousSet,
    by rw [optionPiBoolPtShift_weakDensityEquicontinuousSet]; exact Set.singleton_ne_empty none,
    by rw [optionPiBoolPtShift_weakDensityEquicontinuousSet]; exact hnot_res⟩

/-- In an almost weakly density-equicontinuous continuous system on a pseudometric space, every
transitive point is weakly density-equicontinuous. -/
theorem IsAlmostWeaklyDensityEquicontinuous.isWeaklyDensityEquicontinuousPt_of_isTransitivePoint
    {X : Type*} [PseudoMetricSpace X] {T : X → X} (hT : Continuous T)
    (halmost : IsAlmostWeaklyDensityEquicontinuous T) {x : X}
    (hx : Dynamics.IsTransitivePoint T x) : IsWeaklyDensityEquicontinuousPt T x := by
  obtain ⟨y, _, hy⟩ := isAlmostWeaklyDensityEquicontinuous_iff.mp halmost
  rw [← mem_weakDensityEquicontinuousSet_iff, weakDensityEquicontinuousSet_eq_iInter,
    Set.mem_iInter] at hy ⊢
  exact fun m ↦ mem_of_preimage_subset_of_isTransitivePoint
    (isOpen_weakDensityEquicontinuousSetEps T _) ⟨y, hy m⟩
    (preimage_weakDensityEquicontinuousSetEps_subset hT _) hx

/-- Every minimal almost weakly density-equicontinuous continuous system on a compact pseudometric
space is weakly density-equicontinuous. -/
theorem IsMinimalMap.isWeaklyDensityEquicontinuous_of_isAlmostWeaklyDensityEquicontinuous
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) (halmost : IsAlmostWeaklyDensityEquicontinuous T) :
    IsWeaklyDensityEquicontinuous T := by
  have hpt (x : X) := halmost.isWeaklyDensityEquicontinuousPt_of_isTransitivePoint hT
    (Dynamics.isMinimalMap_iff.mp hmin x)
  rw [isWeaklyDensityEquicontinuous_iff, isWeaklyDensityTEquicontinuous_iff]; intro ε hε
  choose r hr_pos hr_lt using fun z : X ↦
    (isWeaklyDensityEquicontinuousPt_iff.mp (hpt z)) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ ↦ Metric.isOpen_ball) (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hr_pos z)⟩)
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩; obtain ⟨z, hz⟩ := hδ x (Set.mem_univ x)
  have hub := limsup_permExceedCount_add_le T (ε / 2) (ε / 2) x z y
  rw [add_halves ε, hr_lt z x (hz (Metric.mem_ball_self hδ_pos)),
    hr_lt z y (hz (Metric.mem_ball.mpr (by simpa [dist_comm] using hxy))), add_zero] at hub
  linarith

end Prop7_2

/-! ### Proposition 7.5: Density Dichotomies for Transitive and Minimal Systems -/

section Prop7_5

private lemma not_isWeaklyDensityEquicontinuousPt_and_isDensityFSensitive {X : Type*}
    [PseudoMetricSpace X] {T : X → X} {x : X} (hpt : IsWeaklyDensityEquicontinuousPt T x)
    (hsens : IsDensityFSensitive T) : False := by
  obtain ⟨δ, hδ, hU⟩ := isDensityFSensitive_iff.mp hsens
  obtain ⟨ε, hε, hball⟩ := isWeaklyDensityEquicontinuousPt_iff.mp hpt (δ / 2) (half_pos hδ)
  obtain ⟨u, hu, v, hv, hpos⟩ := hU _ Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
  have hub := limsup_permExceedCount_add_le T (δ / 2) (δ / 2) u x v
  rw [add_halves δ, hball u hu, hball v hv, add_zero] at hub; exact hpos.not_ge hub

/-- Every continuous point-transitive map on a pseudometric space is either almost weakly
density-equicontinuous or density $\overline{F}$-sensitive. -/
theorem IsPointTransitive.isAlmostWeaklyDensityEquicontinuous_or_isDensityFSensitive
    {X : Type*} [PseudoMetricSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsPointTransitive T) :
    IsAlmostWeaklyDensityEquicontinuous T ∨ IsDensityFSensitive T := by
  obtain ⟨x, hx⟩ := Dynamics.isPointTransitive_iff.mp htrans
  by_cases hpt : IsWeaklyDensityEquicontinuousPt T x
  · exact Or.inl (isAlmostWeaklyDensityEquicontinuous_iff.mpr ⟨x, hx, hpt⟩)
  right; rw [isWeaklyDensityEquicontinuousPt_iff] at hpt; push Not at hpt
  obtain ⟨δ, hδ, hball⟩ := hpt; rw [isDensityFSensitive_iff]; refine ⟨δ, hδ, fun U hU hUne ↦ ?_⟩
  obtain ⟨_, hmemU, ⟨k, rfl⟩⟩ :=
    (Dynamics.isTransitivePoint_iff.mp hx).inter_open_nonempty U hU hUne
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hU.preimage (hT.iterate k)) x hmemU
  obtain ⟨y, hy_ball, hy_ne⟩ := hball ε hε
  exact ⟨T^[k] x, hmemU, T^[k] y, hsub hy_ball, (lt_of_le_of_ne
    (limsup_permExceedCount_nonneg T δ x y) hy_ne.symm).trans_le
    (limsup_permExceedCount_le_iterate T k δ x y)⟩

/-- A pseudometric dynamical system cannot be both almost weakly density-equicontinuous and
density $\overline{F}$-sensitive. -/
theorem isAlmostWeaklyDensityEquicontinuous_not_and_isDensityFSensitive {X : Type*}
    [PseudoMetricSpace X] (T : X → X) :
    ¬ (IsAlmostWeaklyDensityEquicontinuous T ∧ IsDensityFSensitive T) := by
  rintro ⟨halmost, hsens⟩; obtain ⟨_, _, hpt⟩ := isAlmostWeaklyDensityEquicontinuous_iff.mp halmost
  exact not_isWeaklyDensityEquicontinuousPt_and_isDensityFSensitive hpt hsens

/-- Every minimal continuous map on a compact pseudometric space is either weakly
density-equicontinuous or density $\overline{F}$-sensitive. -/
theorem IsMinimalMap.isWeaklyDensityEquicontinuous_or_isDensityFSensitive {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) :
    IsWeaklyDensityEquicontinuous T ∨ IsDensityFSensitive T := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x⟩⟩
  · exact Or.inr (isDensityFSensitive_iff.mpr ⟨1, zero_lt_one, fun _ _ ⟨y, _⟩ ↦ IsEmpty.elim hE y⟩)
  · exact (IsPointTransitive.isAlmostWeaklyDensityEquicontinuous_or_isDensityFSensitive hT
      (Dynamics.isPointTransitive_iff.mpr ⟨x, Dynamics.isMinimalMap_iff.mp hmin x⟩)).imp
      (IsMinimalMap.isWeaklyDensityEquicontinuous_of_isAlmostWeaklyDensityEquicontinuous hT hmin) id

/-- On a nonempty pseudometric space, a map cannot be both weakly density-equicontinuous and
density $\overline{F}$-sensitive. -/
theorem isWeaklyDensityEquicontinuous_not_and_isDensityFSensitive {X : Type*}
    [PseudoMetricSpace X] [Nonempty X] (T : X → X) :
    ¬ (IsWeaklyDensityEquicontinuous T ∧ IsDensityFSensitive T) := by
  rintro ⟨hw, hs⟩; obtain ⟨x⟩ := ‹Nonempty X›
  refine not_isWeaklyDensityEquicontinuousPt_and_isDensityFSensitive (x := x) ?_ hs
  rw [isWeaklyDensityEquicontinuousPt_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := isWeaklyDensityTEquicontinuous_iff.mp
    (isWeaklyDensityEquicontinuous_iff.mp hw) ε hε
  exact ⟨δ, hδ, fun y hy ↦ le_antisymm
    ((hball x y (by rw [dist_comm]; exact Metric.mem_ball.mp hy)).trans_eq (sub_self 1))
    (limsup_permExceedCount_nonneg T ε x y)⟩

end Prop7_5

/-! ### Density $\overline{F}$-Sensitive Tuples: Inclusions and Backward Characterization -/

section DensityTuplesAndProp7_6

/-- Every $\overline{F}$-mean sensitive tuple is a density $\overline{F}$-sensitive tuple:
$MS_{\overline{F}}(X, T) \subseteq DS_{\overline{F}}(X, T)$. -/
theorem fMeanSensitiveTuples_subset_densityFSensitiveTuples {X : Type*} [PseudoMetricSpace X]
    (T : X → X) : fMeanSensitiveTuples T ⊆ densityFSensitiveTuples T := by
  rintro ⟨x₁, x₂⟩ hx
  simp only [mem_fMeanSensitiveTuples_iff, isFMeanSensitiveTuple_iff,
    mem_densityFSensitiveTuples_iff, isDensityFSensitiveTuple_iff] at hx ⊢
  refine ⟨hx.1, fun ε hε U hUo hUne ↦ ?_⟩
  obtain ⟨c, hc, hU⟩ := hx.2 ε hε; obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ := hU U hUo hUne
  exact ⟨y₁, hy₁, y₂, hy₂, hc.trans hlim⟩

/-- On a metric space, admitting a density $\overline{F}$-sensitive tuple implies density
$\overline{F}$-sensitivity. -/
theorem isDensityFSensitive_of_nonempty_densityFSensitiveTuples {X : Type*} [MetricSpace X]
    {T : X → X} (hne : (densityFSensitiveTuples T).Nonempty) : IsDensityFSensitive T := by
  obtain ⟨⟨x₁, x₂⟩, hmem⟩ := hne
  simp only [mem_densityFSensitiveTuples_iff, isDensityFSensitiveTuple_iff] at hmem
  let r : ℝ := dist x₁ x₂ / 4; have hr : 0 < r := div_pos (dist_pos.mpr hmem.1) (by norm_num)
  rw [isDensityFSensitive_iff]; refine ⟨2 * r, by positivity, fun U hU hUne ↦ ?_⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ := hmem.2 r hr U hU hUne
  refine ⟨y₁, hy₁, y₂, hy₂, hlim.trans_le (limsup_le_limsup (Eventually.of_forall fun n ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n))
    (isCoboundedUnder_le_div_nat _)
    (isBoundedUnder_div_nat fun n ↦ permExceedCount_le_n T n _ _ _))⟩
  rw [permHitCount_def, permExceedCount_def, Finset.le_inf'_iff]; intro σ _
  refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball] at hi ⊢
  rw [dist_comm] at hi; linarith [dist_triangle4 x₁ (T^[i.1 + 1] y₁) (T^[(σ i).1 + 1] y₂) x₂,
    show 4 * r = dist x₁ x₂ by dsimp [r]; ring]

/-- Every strong mean sensitive map on a compact pseudometric space is density
$\overline{F}$-sensitive. -/
theorem IsStrongMeanSensitive.isDensityFSensitive {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hsens : IsStrongMeanSensitive T) : IsDensityFSensitive T := by
  obtain ⟨η, hη, hU⟩ := isStrongMeanSensitive_iff_limsup_permExceedCount.mp hsens
  refine isDensityFSensitive_iff.mpr ⟨η, hη, fun U hUo hUne ↦ ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, hlim⟩ := hU U hUo hUne; exact ⟨x₁, hx₁, x₂, hx₂, hη.trans hlim⟩

end DensityTuplesAndProp7_6

/-! ### Minimal $DS_{\overline{F}} = \emptyset$ and Theorem 7.7(1)–(2) -/

section MinimalAndFactorDensityTuples

private lemma occupationProbMeasure_real_apply {X : Type*} [MeasurableSpace X]
    (f : ℕ → X) {m : ℕ} (hm : 1 ≤ m) {S : Set X} (hS : MeasurableSet S)
    {p : Fin m → Prop} [DecidablePred p] (hp : ∀ i : Fin m, p i ↔ f i.1 ∈ S) :
    (occupationProbMeasure f (m - 1) : Measure X).real S =
      ((Finset.univ.filter p).card : ℝ) / (m : ℝ) := by
  rw [coe_occupationProbMeasure, Nat.sub_add_cancel hm, Measure.real,
    occupationMeasure_apply _ _ hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_mul_eq_div, ← Fin.sum_univ_eq_sum_range]
  have hind (t : Fin m) : S.indicator (1 : X → ℝ≥0∞) (f t.1) =
      if t ∈ Finset.univ.filter p then (1 : ℝ≥0∞) else 0 :=
    if ht : p t then by simp [Set.indicator_of_mem ((hp t).mp ht), ht]
    else by simp [Set.indicator_of_notMem (mt (hp t).mpr ht), ht]
  simp_rw [hind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ENNReal.toReal_natCast]

private lemma permHitCount_pos_measure_add_ge_one {X : Type*} [MeasurableSpace X]
    {T : X → X} {m : ℕ} (hm : 1 ≤ m) {U₁ U₂ : Set X} (hU₁ : MeasurableSet U₁)
    (hU₂ : MeasurableSet U₂) {y₁ y₂ : X} (hpos : 0 < permHitCount T m U₁ U₂ y₁ y₂) :
    (1 : ℝ) ≤ (occupationProbMeasure (fun t ↦ T^[t + 1] y₁) (m - 1) : Measure X).real U₁ +
      (occupationProbMeasure (fun t ↦ T^[t + 1] y₂) (m - 1) : Measure X).real U₂ := by
  rw [permHitCount_eq_sub] at hpos
  rw [@occupationProbMeasure_real_apply _ _ (fun t ↦ T^[t + 1] y₁) m hm U₁ hU₁ _
      (Classical.decPred _) (fun _ ↦ .rfl),
    @occupationProbMeasure_real_apply _ _ (fun t ↦ T^[t + 1] y₂) m hm U₂ hU₂ _
      (Classical.decPred _) (fun _ ↦ .rfl), ← add_div, one_le_div (Nat.cast_pos.mpr hm)]
  exact_mod_cast (by omega : m ≤ _ + _)

private lemma closed_sum_ge_one_of_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {μs νs : ℕ → ProbabilityMeasure X}
    {μ ν : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    {F₁ F₂ : Set X} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hsum : ∀ᶠ j in atTop,
      (1 : ℝ) ≤ (μs j : Measure X).real F₁ + (νs j : Measure X).real F₂) :
    (1 : ℝ) ≤ (μ : Measure X).real F₁ + (ν : Measure X).real F₂ := by
  have hlim (ρs : ℕ → ProbabilityMeasure X) (ρ : ProbabilityMeasure X)
      (hρ : Tendsto ρs atTop (𝓝 ρ)) (F : Set X) (hF : IsClosed F) (r' : ℝ)
      (hr' : (ρ : Measure X).real F < r') : ∀ᶠ j in atTop, (ρs j : Measure X).real F < r' :=
    (eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ
      hF).trans_lt (by rwa [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (measureReal_nonneg.trans_lt hr').le]))
      (isBoundedUnder_of ⟨1, fun _ ↦ prob_le_one⟩)).mono fun _ ↦ ENNReal.toReal_lt_of_lt_ofReal
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨j, _, _, _⟩ := (hsum.and ((hlim _ μ hμ _ hF₁ ((μ : Measure X).real F₁ + ε / 2)
    (by linarith)).and (hlim _ ν hν _ hF₂ ((ν : Measure X).real F₂ + ε / 2)
    (by linarith)))).exists; linarith

private lemma mem_invariantProbMeasures_of_tendsto_occupationProbMeasure {X : Type*}
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {m : ℕ → ℕ} (hm : ∀ k : ℕ, k + 1 ≤ m k) (y : ℕ → X)
    {μ : ProbabilityMeasure X}
    (hlim : Tendsto (fun k : ℕ ↦ occupationProbMeasure (fun t ↦ T^[t + 1] (y k)) (m k - 1))
      atTop (𝓝 μ)) : μ ∈ Dynamics.invariantProbMeasures T := by
  rw [Dynamics.mem_invariantProbMeasures_iff_forall_integral_eq hT]; intro g
  have hlim' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
  refine sub_eq_zero.mp (tendsto_nhds_unique ((hlim' (g.compContinuous ⟨T, hT⟩)).sub (hlim' g))
    (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖g‖ / ε); refine ⟨N, fun k hk ↦ ?_⟩
  let μk := occupationProbMeasure (fun t ↦ T^[t + 1] (y k)) (m k - 1)
  have hmk_pos : 1 ≤ m k := (Nat.succ_le_succ k.zero_le).trans (hm k)
  have hmk_real : (0 : ℝ) < m k := Nat.cast_pos.mpr hmk_pos
  have hint (h : X →ᵇ ℝ) : ∫ x, h x ∂(μk : Measure X) =
      (m k : ℝ)⁻¹ * ∑ t ∈ Finset.range (m k), h (T^[t + 1] (y k)) := by
    rw [coe_occupationProbMeasure, Nat.sub_add_cancel hmk_pos,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ h.continuous.stronglyMeasurable]
  rw [Real.dist_eq, sub_zero]
  change |∫ x, g (T x) ∂(μk : Measure X) - ∫ x, g x ∂(μk : Measure X)| < ε
  rw [hint g, show ∫ x, g (T x) ∂(μk : Measure X) =
      (m k : ℝ)⁻¹ * ∑ t ∈ Finset.range (m k), g (T^[t + 2] (y k)) from
      (hint (g.compContinuous ⟨T, hT⟩)).trans (congrArg ((m k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl
        fun t _ ↦ congrArg g (Function.iterate_succ_apply' T (t + 1) (y k)).symm)),
    ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun t ↦ g (T^[t + 1] (y k))) _,
    abs_mul, abs_inv, abs_of_pos hmk_real, inv_mul_eq_div]
  have hbd : |g (T^[m k + 1] (y k))| + |g (T^[1] (y k))| ≤ 2 * ‖g‖ := by
    linarith [Real.norm_eq_abs (g (T^[m k + 1] (y k))) ▸ g.norm_coe_le_norm (T^[m k + 1] (y k)),
      Real.norm_eq_abs (g (T^[1] (y k))) ▸ g.norm_coe_le_norm (T^[1] (y k))]
  have hm_gt : (N : ℝ) < m k := Nat.cast_lt.mpr (hk.trans_lt ((Nat.lt_succ_self k).trans_le (hm k)))
  refine (div_le_div_of_nonneg_right (abs_sub _ _) hmk_real.le).trans_lt ((div_lt_iff₀ hmk_real).mpr
    (by nlinarith [(div_lt_iff₀ hε).mp hN, norm_nonneg g, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))

private lemma finite_not_mem_densityFSensitiveTuples {X : Type*} [MetricSpace X] [Finite X]
    (T : X → X) : densityFSensitiveTuples T = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
  simp only [mem_densityFSensitiveTuples_iff, isDensityFSensitiveTuple_iff] at hx
  obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ := hx.2 (dist x₁ x₂ / 4) (div_pos (dist_pos.mpr hx.1)
    (by norm_num)) {x₁} (isClosed_compl_iff.mp (Set.toFinite _).isClosed) ⟨x₁, rfl⟩
  rw [Set.mem_singleton_iff.mp hy₁, Set.mem_singleton_iff.mp hy₂] at hlim
  have hzero (n : ℕ) : permHitCount T n
      (Metric.ball x₁ (dist x₁ x₂ / 4)) (Metric.ball x₂ (dist x₁ x₂ / 4)) x₁ x₁ = 0 :=
    permHitCount_eq_zero_of_forall T n _ _ x₁ x₁ (Equiv.refl _) fun i ⟨h1, h2⟩ ↦ by
      rw [Metric.mem_ball, dist_comm] at h1; rw [Equiv.refl_apply, Metric.mem_ball] at h2
      linarith [dist_triangle x₁ (T^[i.1 + 1] x₁) x₂, dist_pos.mpr hx.1]
  simp [hzero] at hlim

/-- On a compact metric space, a minimal continuous map has no density $\overline{F}$-sensitive
tuples: $DS_{\overline{F}}(X, T) = \emptyset$. -/
theorem IsMinimalMap.densityFSensitiveTuples_eq_empty {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T) :
    densityFSensitiveTuples T = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
  have hx' := hx; simp only [mem_densityFSensitiveTuples_iff, isDensityFSensitiveTuple_iff] at hx'
  have : Nonempty X := ⟨x₁⟩; let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  have hdx : 0 < dist x₁ x₂ / 4 := div_pos (dist_pos.mpr hx'.1) (by norm_num)
  have hinv_seq (k : ℕ) : ∃ μ ν : ProbabilityMeasure X,
      μ ∈ Dynamics.invariantProbMeasures T ∧ ν ∈ Dynamics.invariantProbMeasures T ∧
      (1 : ℝ) ≤ (μ : Measure X).real (Metric.closedBall x₁ (1 / (k + 1 : ℝ))) +
        (ν : Measure X).real (Metric.closedBall x₂ (1 / (k + 1 : ℝ))) := by
    let r := min (1 / (k + 1 : ℝ)) (dist x₁ x₂ / 4)
    obtain ⟨y₁, _, y₂, _, hlim⟩ :=
      hx'.2 r (lt_min (by positivity) hdx) Set.univ isOpen_univ Set.univ_nonempty
    have hstepN (N : ℕ) : ∃ m ≥ N + 1,
        0 < permHitCount T m (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₂ :=
      let ⟨m, hm, hgt⟩ := (frequently_atTop.mp (frequently_lt_of_lt_limsup
        (isCoboundedUnder_le_div_nat _) hlim)) (N + 1)
      ⟨m, hm, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hgt⟩
    choose m_seq hm_seq hpos_seq using hstepN
    have hseq_cpt := Dynamics.isSeqCompact_of_isCompact_probabilityMeasure
      (Dynamics.isCompact_probabilityMeasure_univ (X := X))
    obtain ⟨μ, _, ψ₁, hψ₁, hμ_lim⟩ := hseq_cpt fun N ↦
      Set.mem_univ (occupationProbMeasure (fun t ↦ T^[t + 1] y₁) (m_seq N - 1))
    obtain ⟨ν, _, ψ₂, hψ₂, hν_lim⟩ := hseq_cpt fun j ↦
      Set.mem_univ (occupationProbMeasure (fun t ↦ T^[t + 1] y₂) (m_seq (ψ₁ j) - 1))
    have hμ_sub := hμ_lim.comp hψ₂.tendsto_atTop
    have hm_sub (j : ℕ) : j + 1 ≤ m_seq (ψ₁ (ψ₂ j)) :=
      (Nat.succ_le_succ ((hψ₁.comp hψ₂).id_le j)).trans (hm_seq _)
    have hsub (x₀ : X) : Metric.ball x₀ r ⊆ Metric.closedBall x₀ (1 / (k + 1 : ℝ)) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
    exact ⟨μ, ν, mem_invariantProbMeasures_of_tendsto_occupationProbMeasure hT hm_sub (fun _ ↦ y₁)
        hμ_sub, mem_invariantProbMeasures_of_tendsto_occupationProbMeasure hT hm_sub (fun _ ↦ y₂)
        hν_lim, closed_sum_ge_one_of_tendsto hμ_sub hν_lim Metric.isClosed_closedBall
        Metric.isClosed_closedBall <| Eventually.of_forall fun j ↦
          (permHitCount_pos_measure_add_ge_one ((Nat.succ_le_succ j.zero_le).trans (hm_sub j))
            Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet (hpos_seq _)).trans
          (add_le_add (measureReal_mono (hsub x₁) (measure_ne_top _ _))
            (measureReal_mono (hsub x₂) (measure_ne_top _ _)))⟩
  choose μ_k ν_k hμk_inv hνk_inv hsum_k using hinv_seq
  have hinv_cpt := Dynamics.isSeqCompact_of_isCompact_probabilityMeasure
    (Dynamics.isCompact_invariantProbMeasures hT)
  obtain ⟨μ₀, hμ₀_inv, ψ₁, hψ₁, hμ₀_lim⟩ := hinv_cpt hμk_inv
  obtain ⟨ν₀, hν₀_inv, ψ₂, hψ₂, hν₀_lim⟩ := hinv_cpt (fun j ↦ hνk_inv (ψ₁ j))
  have hclosed_m (m : ℕ) : (1 : ℝ) ≤ (μ₀ : Measure X).real (Metric.closedBall x₁ (1 / (m + 1 : ℝ)))
      + (ν₀ : Measure X).real (Metric.closedBall x₂ (1 / (m + 1 : ℝ))) :=
    closed_sum_ge_one_of_tendsto (hμ₀_lim.comp hψ₂.tendsto_atTop) hν₀_lim
      Metric.isClosed_closedBall Metric.isClosed_closedBall <| (eventually_ge_atTop m).mono
        fun j hj ↦
          have hm_le : 1 / ((ψ₁ (ψ₂ j) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le
            (by positivity) (by exact_mod_cast Nat.succ_le_succ (hj.trans ((hψ₁.comp hψ₂).id_le j)))
          (hsum_k (ψ₁ (ψ₂ j))).trans (add_le_add
            (measureReal_mono (Metric.closedBall_subset_closedBall hm_le) (measure_ne_top _ _))
            (measureReal_mono (Metric.closedBall_subset_closedBall hm_le) (measure_ne_top _ _)))
  have hinter (x₀ : X) : (⋂ m : ℕ, Metric.closedBall x₀ (1 / (m + 1 : ℝ))) = {x₀} :=
    Set.Subset.antisymm (fun y hy ↦ dist_le_zero.mp <| le_of_forall_pos_le_add fun ε hε ↦
      let ⟨m, hm⟩ := exists_nat_one_div_lt hε
      (Metric.mem_closedBall.mp (Set.mem_iInter.mp hy m)).trans (by linarith))
      (Set.subset_iInter fun _ ↦ Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by
        positivity)))
  have htend_atom (ρ : ProbabilityMeasure X) (x₀ : X) :
      Tendsto (fun m : ℕ ↦ (ρ : Measure X).real (Metric.closedBall x₀ (1 / (m + 1 : ℝ))))
        atTop (𝓝 ((ρ : Measure X).real {x₀})) :=
    hinter x₀ ▸ (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (MeasureTheory.tendsto_measure_iInter_atTop
        (fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet) (fun _ _ h ↦
          Metric.closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ h))) ⟨0, measure_ne_top _ _⟩)
  have hsum_sing : (1 : ℝ) ≤ (μ₀ : Measure X).real {x₁} + (ν₀ : Measure X).real {x₂} :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((htend_atom μ₀ x₁).add (htend_atom ν₀ x₂))
      (Eventually.of_forall hclosed_m)
  obtain ⟨ρ, x, hρ_inv, hx_pos⟩ : ∃ (ρ : ProbabilityMeasure X) (x : X),
      ρ ∈ Dynamics.invariantProbMeasures T ∧ 0 < (ρ : Measure X).real {x} :=
    if h1 : 0 < (μ₀ : Measure X).real {x₁} then ⟨μ₀, x₁, hμ₀_inv, h1⟩
    else ⟨ν₀, x₂, hν₀_inv, by linarith⟩
  have hρ_le (k : ℕ) : (ρ : Measure X) {x} ≤ (ρ : Measure X) {T^[k] x} :=
    (((Dynamics.mem_invariantProbMeasures_iff.mp hρ_inv).iterate k).measure_preimage
      (measurableSet_singleton (T^[k] x)).nullMeasurableSet) ▸
      measure_mono (Set.singleton_subset_iff.mpr rfl)
  have hex_rep : ∃ j k : ℕ, j < k ∧ T^[j] x = T^[k] x := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective (fun k : ℕ ↦ T^[k] x) := fun j k hjk ↦ by
      rcases lt_trichotomy j k with hlt | rfl | hgt
      exacts [(hno j k hlt hjk).elim, rfl, (hno k j hgt hjk.symm).elim]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ρ : Measure X).real {x})
    have hsum_le : ∑ k ∈ Finset.range N, (ρ : Measure X).real {T^[k] x} ≤ 1 := by
      simp_rw [Measure.real, ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
        ← measure_biUnion_finset (fun _ _ _ _ hjk ↦ Set.disjoint_singleton.mpr fun h ↦
          hjk (hinj h)) fun _ _ ↦ measurableSet_singleton _]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    have hN_le := (Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
      ENNReal.toReal_mono (measure_ne_top _ _) (hρ_le k)).trans hsum_le
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Measure.real_def] at hN_le
    linarith [(div_lt_iff₀ hx_pos).mp hN]
  obtain ⟨j, k, hjk, hjk_eq⟩ := hex_rep
  let p := k - j; have hp_pos : 0 < p := Nat.sub_pos_of_lt hjk; let z := T^[j] x
  have hz_per : T^[p] z = z := by
    dsimp only [z, p]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjk.le, hjk_eq]
  have horb_fin : (Set.range fun n : ℕ ↦ T^[n] z).Finite :=
    (Set.finite_range fun i : Fin p ↦ T^[i.1] z).subset <| by
      rintro _ ⟨n, rfl⟩; refine ⟨⟨n % p, Nat.mod_lt n hp_pos⟩, ?_⟩; dsimp only
      conv_rhs => rw [← Nat.div_add_mod n p, add_comm, Function.iterate_add_apply,
        Function.iterate_mul, Function.IsFixedPt.iterate hz_per]
  have : Finite X := Set.finite_univ_iff.mp (by
    rwa [← (Dynamics.isTransitivePoint_iff.mp (hmin z)).closure_eq, horb_fin.isClosed.closure_eq])
  rwa [finite_not_mem_densityFSensitiveTuples T] at hx

private lemma permHitCount_map_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {π : X → Y} {T : X → X} {S : Y → Y} (hsemi : Function.Semiconj π T S)
    {x₁ x₂ : X} {ε δ₁ δ₂ : ℝ} (h1 : ∀ {z : X}, dist z x₁ < δ₁ → dist (π z) (π x₁) < ε)
    (h2 : ∀ {z : X}, dist z x₂ < δ₂ → dist (π z) (π x₂) < ε) (n : ℕ) (y₁ y₂ : X) :
    permHitCount T n (Metric.ball x₁ (min δ₁ δ₂)) (Metric.ball x₂ (min δ₁ δ₂)) y₁ y₂ ≤
      permHitCount S n (Metric.ball (π x₁) ε) (Metric.ball (π x₂) ε) (π y₁) (π y₂) := by
  rw [permHitCount_def, permHitCount_def, Finset.le_inf'_iff]; intro σ _
  refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball] at hi ⊢
  rw [← hsemi.iterate_right (i.1 + 1) y₁, ← hsemi.iterate_right ((σ i).1 + 1) y₂]
  exact ⟨h1 (hi.1.trans_le (min_le_left _ _)), h2 (hi.2.trans_le (min_le_right _ _))⟩

/-- The product image of density $\overline{F}$-sensitive tuples under a topological semiconjugacy
$\pi : (X, T) \to (Y, S)$ lies in $DS_{\overline{F}}(Y, S) \cup \Delta(Y)$. -/
theorem IsTopologicalSemiconj.prod_image_densityFSensitiveTuples_subset {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {π : X → Y} {T : X → X} {S : Y → Y}
    (hπ : Dynamics.IsTopologicalSemiconj π T S) :
    Prod.map π π '' densityFSensitiveTuples T ⊆ densityFSensitiveTuples S ∪ Set.diagonal Y := by
  rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
  by_cases hdiag : π x₁ = π x₂; · exact Or.inr (Set.mem_diagonal_iff.mpr hdiag)
  left; rcases Dynamics.isTopologicalSemiconj_iff.mp hπ with ⟨hπ_cont, hπ_surj, hπ_semi⟩
  simp only [mem_densityFSensitiveTuples_iff, isDensityFSensitiveTuple_iff] at hx ⊢
  refine ⟨hdiag, fun ε hε V hV ⟨v₀, hv₀⟩ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (hπ_cont.continuousAt (x := x₁)) ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp (hπ_cont.continuousAt (x := x₂)) ε hε
  obtain ⟨u₀, rfl⟩ := hπ_surj v₀
  obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ :=
    hx.2 (min δ₁ δ₂) (lt_min hδ₁ hδ₂) (π ⁻¹' V) (hV.preimage hπ_cont) ⟨u₀, hv₀⟩
  exact ⟨π y₁, hy₁, π y₂, hy₂, hlim.trans_le (limsup_le_limsup (Eventually.of_forall fun n ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (permHitCount_map_le hπ_semi (fun h ↦ h1 h)
      (fun h ↦ h2 h) n y₁ y₂)) (Nat.cast_nonneg n)) (isCoboundedUnder_le_div_nat _)
    (isBoundedUnder_div_nat fun n ↦ permHitCount_le_n _ n _ _ _ _))⟩

/-- For a topological semiconjugacy $\pi : (X, T) \to (Y, S)$ from a compact minimal metric system
onto a metric system, $(\pi \times \pi)(DS_{\overline{F}}(X, T) \cup \Delta(X)) =
DS_{\overline{F}}(Y, S) \cup \Delta(Y)$. -/
theorem IsMinimalMap.prod_image_densityFSensitiveTuples_union_diagonal {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] {π : X → Y} {T : X → X} {S : Y → Y}
    (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T)
    (hπ : Dynamics.IsTopologicalSemiconj π T S) :
    Prod.map π π '' (densityFSensitiveTuples T ∪ Set.diagonal X) =
      densityFSensitiveTuples S ∪ Set.diagonal Y := by
  rcases Dynamics.isTopologicalSemiconj_iff.mp hπ with ⟨hπ_cont, hπ_surj, hπ_semi⟩
  have : CompactSpace Y := ⟨hπ_surj.range_eq ▸ isCompact_range hπ_cont⟩
  have hS_cont : Continuous S := continuous_iff_isClosed.mpr fun F hF ↦
    (show S ⁻¹' F = π '' (T ⁻¹' (π ⁻¹' F)) by
      ext y; obtain ⟨x, rfl⟩ := hπ_surj y
      exact ⟨fun hy ↦ ⟨x, by simpa [hπ_semi x] using hy, rfl⟩,
        fun ⟨w, hw, hwx⟩ ↦ by simpa [← hwx, hπ_semi w] using hw⟩) ▸
      ((hF.preimage hπ_cont).preimage hT).isCompact.image hπ_cont |>.isClosed
  have hminS : Dynamics.IsMinimalMap S := fun y ↦ by
    obtain ⟨x, rfl⟩ := hπ_surj y
    rw [Dynamics.isTransitivePoint_iff, dense_iff_inter_open]; intro V hV ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := hπ_surj v
    obtain ⟨_, hw, ⟨n, rfl⟩⟩ := (Dynamics.isTransitivePoint_iff.mp (hmin x)).inter_open_nonempty
      (π ⁻¹' V) (hV.preimage hπ_cont) ⟨u, hv⟩
    exact ⟨S^[n] (π x), by simpa [hπ_semi.iterate_right n x] using hw, n, rfl⟩
  rw [IsMinimalMap.densityFSensitiveTuples_eq_empty hT hmin,
    IsMinimalMap.densityFSensitiveTuples_eq_empty hS_cont hminS, Set.empty_union, Set.empty_union]
  ext ⟨y₁, y₂⟩; simp only [Set.mem_image, Prod.exists, Set.mem_diagonal_iff, Prod.map_apply,
    Prod.mk.injEq]
  exact ⟨by rintro ⟨x₁, x₂, rfl, h1, h2⟩; exact h1.symm.trans h2,
    fun heq ↦ let ⟨x, hx⟩ := hπ_surj y₁; ⟨x, x, rfl, hx, hx.trans heq⟩⟩

end MinimalAndFactorDensityTuples

/-! ### `ZMod 3 × (ℕ → Bool)` Errata Counterexamples for Sections 6 and 7 -/

section ZMod3ShiftCounterexamples

private def zmod3Shift : ZMod 3 × (ℕ → Bool) → ZMod 3 × (ℕ → Bool) :=
  fun p ↦ (p.1 + 1, boolShift p.2)

private lemma zmod3Shift_eq_raw :
    (fun p : ZMod 3 × (ℕ → Bool) ↦ (p.1 + 1, fun n ↦ p.2 (n + 1))) = zmod3Shift :=
  funext fun p ↦ Prod.ext rfl (funext fun n ↦ (boolShift_apply p.2 n).symm)

private lemma zmod3Shift_iterate (k : ℕ) (p : ZMod 3 × (ℕ → Bool)) :
    zmod3Shift^[k] p = (p.1 + (k : ZMod 3), fun n ↦ p.2 (n + k)) :=
  Nat.rec (by simp) (fun k ih ↦ by
    rw [Function.iterate_succ_apply', ih]
    ext <;> simp [zmod3Shift, boolShift_apply, add_assoc, add_comm 1 k]) k

private lemma dist_piBool_le_pow_of_agree {s₁ s₂ : ℕ → Bool} {N : ℕ}
    (hagree : ∀ k ≤ N, s₁ k = s₂ k) :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    dist s₁ s₂ ≤ (2⁻¹ : ℝ) ^ N := by
  intro _ _
  rw [PiCountable.dist_eq_tsum, ← (PiCountable.dist_summable s₁ s₂).sum_add_tsum_nat_add (N + 1),
    Finset.sum_eq_zero fun k hk ↦ by simp [hagree k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))],
    zero_add]
  refine (((summable_nat_add_iff (N + 1)).mpr (PiCountable.dist_summable s₁ s₂)).tsum_le_tsum
    (fun _ ↦ min_le_left _ _) ((summable_nat_add_iff (N + 1)).mpr (by
      simpa only [one_div] using summable_geometric_two))).trans_eq ?_
  simp_rw [Encodable.encode_nat, pow_add, tsum_mul_right, show (∑' k : ℕ, (2⁻¹ : ℝ) ^ k) = 2 from by
    simpa only [one_div] using tsum_geometric_two]; ring

private lemma zmod3Shift_continuous :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    Continuous zmod3Shift := by
  intro _ _ _
  have hadd : Continuous (fun k : ZMod 3 ↦ k + 1) := Metric.continuous_iff.mpr fun a _ hε ↦
    ⟨1 / 2, by norm_num, fun b _ ↦ by
      by_cases h : b = a; · subst h; simpa using hε
      · have h1 : dist b a = 1 := ite_eq_right h; linarith⟩
  exact (hadd.comp continuous_fst).prodMk (boolShift_continuous.comp continuous_snd)

private lemma zmod3Shift_isTopologicallyTransitive :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    Dynamics.IsTopologicallyTransitive zmod3Shift := by
  intro _ _ _; rw [Dynamics.isTopologicallyTransitive_iff_preimage]
  intro U V hU ⟨⟨k₁, s₁⟩, hU1⟩ hV ⟨⟨k₂, s₂⟩, hV2⟩
  obtain ⟨r₁, hr₁, hball1⟩ := Metric.isOpen_iff.mp hU (k₁, s₁) hU1
  obtain ⟨r₂, hr₂, hball2⟩ := Metric.isOpen_iff.mp hV (k₂, s₂) hV2
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hr₁ hr₂) (by norm_num : (2⁻¹ : ℝ) < 1)
  let n : ℕ := 3 * (N + 1) + (k₂ - k₁).val
  let s (m : ℕ) : Bool := if m ≤ N then s₁ m else s₂ (m - n)
  refine ⟨n, (k₁, s), hball1 ?_, hball2 ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (dist_piBool_le_pow_of_agree (s₁ := s) (s₂ := s₁) fun m hm ↦ by simp [s, hm]).trans_lt
      (hN.trans_le (min_le_left _ _))
  · have hk_eq : k₁ + (n : ZMod 3) = k₂ := by
      dsimp only [n]; rw [Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl,
        zero_mul, zero_add, ZMod.natCast_zmod_val, add_sub_cancel]
    rw [zmod3Shift_iterate, Metric.mem_ball, Prod.dist_eq, hk_eq, dist_self,
      max_eq_right dist_nonneg]
    exact (dist_piBool_le_pow_of_agree fun m _ ↦ by simp [s, show ¬(m + n ≤ N) by
      dsimp only [n]; omega]).trans_lt (hN.trans_le (min_le_right _ _))

private lemma boolShift_isStrongMeanSensitive :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    IsStrongMeanSensitive boolShift := by
  intro _ _
  obtain ⟨c, hc, hgap⟩ := exists_ball_upperWeakMeanDist_ge_boolShift
  refine isStrongMeanSensitive_iff.mpr ⟨c / 2, half_pos hc, fun s ε hε ↦ ?_⟩
  obtain ⟨s', hs', hge⟩ := hgap s hε
  exact ⟨s', hs', by linarith⟩

private lemma zmod3Shift_isStrongMeanSensitive :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    IsStrongMeanSensitive zmod3Shift := by
  intro _ _ _
  exact isStrongMeanSensitive_prod_right (fun k : ZMod 3 ↦ k + 1) boolShift_isStrongMeanSensitive

private lemma zmod3Shift_permHitCount_eq_zero {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (x₁ x₂ y₁ y₂ : ZMod 3 × (ℕ → Bool)) :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    permHitCount zmod3Shift m (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ = 0 := by
  intro _ _ _; classical
  have hcard_bound (x y : ZMod 3 × (ℕ → Bool)) : (@Finset.filter (Fin m)
      (fun i ↦ zmod3Shift^[i.1 + 1] y ∈ Metric.ball x ε) (Classical.decPred _)
      Finset.univ).card ≤ (m + 2) / 3 := by
    have hzmod (i : Fin m) (hi : zmod3Shift^[i.1 + 1] y ∈ Metric.ball x ε) :
        y.1 + ((i.1 + 1 : ℕ) : ZMod 3) = x.1 := by
      rw [Metric.mem_ball, zmod3Shift_iterate, Prod.dist_eq] at hi; by_contra hne
      have h1 : dist (y.1 + ((i.1 + 1 : ℕ) : ZMod 3)) x.1 = 1 := ite_eq_right hne
      linarith [(le_max_left _ _ |>.trans_lt hi).trans_le hε]
    exact (Finset.card_le_card_of_injOn (fun i : Fin m ↦ i.1 / 3) (fun i _ ↦ by
      rw [Finset.coe_range, Set.mem_Iio]; dsimp only; have := i.2; omega) fun a ha b hb hab ↦
        Fin.ext (by
          have h1 := hzmod a (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have h2 := hzmod b (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          push_cast at h1 h2
          have hmod : a.1 % 3 = b.1 % 3 := by
            simpa [ZMod.val_natCast] using congrArg ZMod.val (add_right_cancel
              (add_left_cancel (h1.trans h2.symm)) : ((a.1 : ℕ) : ZMod 3) = ((b.1 : ℕ) : ZMod 3))
          dsimp only at hab; omega)).trans_eq (Finset.card_range _)
  rw [permHitCount_eq_sub]; have h1 := hcard_bound x₁ y₁; have h2 := hcard_bound x₂ y₂; omega

private lemma zmod3Shift_weaklyFSensitiveInMeanTuples_eq_empty :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    weaklyFSensitiveInMeanTuples zmod3Shift = ∅ := by
  intro _ _ _
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
  simp only [mem_weaklyFSensitiveInMeanTuples_iff, isWeaklyFSensitiveInMeanTuple_iff] at hx
  let ε : ℝ := min (1 / 2) (dist x₁ x₂ / 4)
  obtain ⟨c, hc, hτ⟩ := hx.2 ε (lt_min (by norm_num) (div_pos (dist_pos.mpr hx.1) (by norm_num)))
  obtain ⟨τ, hτ_pos, huc⟩ := Metric.uniformContinuous_iff.mp
    (@CompactSpace.uniformContinuous_of_continuous _ _ PseudoMetricSpace.toUniformSpace
      PseudoMetricSpace.toUniformSpace _ _ zmod3Shift_continuous) _
    (half_pos (dist_pos.mpr hx.1))
  obtain ⟨m, hm1, y₁, y₂, hdist, hgt⟩ := hτ τ hτ_pos
  have hzero : permHitCount zmod3Shift m (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ = 0 := by
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · refine permHitCount_eq_zero_of_forall zmod3Shift 1 _ _ y₁ y₂ (Equiv.refl _)
        fun i ⟨h1, h2⟩ ↦ ?_
      rw [Subsingleton.elim i 0] at h1 h2
      simp only [Equiv.refl_apply, Fin.val_zero, zero_add, Function.iterate_one, Metric.mem_ball]
        at h1 h2
      have := huc hdist; rw [dist_comm (zmod3Shift y₁) x₁] at h1
      linarith [dist_triangle4 x₁ (zmod3Shift y₁) (zmod3Shift y₂) x₂, (min_le_right _ _ : ε ≤ _)]
    · exact zmod3Shift_permHitCount_eq_zero hm2 (min_le_left _ _) x₁ x₂ y₁ y₂
  rw [hzero, Nat.cast_zero, zero_div] at hgt; exact hc.not_ge hgt.le

private lemma zmod3Shift_densityFSensitiveTuples_eq_empty :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    densityFSensitiveTuples zmod3Shift = ∅ := by
  intro _ _ _
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
  simp only [mem_densityFSensitiveTuples_iff, isDensityFSensitiveTuple_iff] at hx
  obtain ⟨y₁, _, y₂, _, hlim⟩ := hx.2 (1 / 2) (by norm_num) Set.univ isOpen_univ Set.univ_nonempty
  rw [(tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ by
    rw [zmod3Shift_permHitCount_eq_zero hn le_rfl, Nat.cast_zero, zero_div]⟩)).limsup_eq] at hlim
  linarith

private lemma boolShift_pair_mem_weaklyFSensitiveInMeanTuples :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    (fun _ : ℕ ↦ false, fun _ : ℕ ↦ true) ∈ weaklyFSensitiveInMeanTuples boolShift := by
  intro _ _; classical
  let x₁ : ℕ → Bool := fun _ ↦ false; let x₂ : ℕ → Bool := fun _ ↦ true
  rw [mem_weaklyFSensitiveInMeanTuples_iff, isWeaklyFSensitiveInMeanTuple_iff]
  refine ⟨fun h ↦ Bool.false_ne_true (congrFun h 0), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  refine ⟨1 / 2, by norm_num, fun τ hτ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hτ (by norm_num : (2⁻¹ : ℝ) < 1)
  let m : ℕ := 2 * N + 2; let y₁ : ℕ → Bool := fun _ ↦ false
  let y₂ : ℕ → Bool := fun t ↦ if t ≤ N then false else true
  have hdist : dist y₁ y₂ < τ :=
    (dist_piBool_le_pow_of_agree (s₁ := y₁) (s₂ := y₂) fun t ht ↦ by simp [y₁, y₂, ht]).trans_lt hN
  let B := @Finset.filter (Fin m) (fun j ↦ boolShift^[j.1 + 1] y₂ ∈ Metric.ball x₂ ε)
    (Classical.decPred _) Finset.univ
  have hcard1 : (@Finset.filter (Fin m) (fun i ↦ boolShift^[i.1 + 1] y₁ ∈ Metric.ball x₁ ε)
      (Classical.decPred _) Finset.univ).card = m := by
    rw [Finset.filter_true_of_mem fun i _ ↦ Metric.mem_ball.mpr ((dist_piBool_le_pow_of_agree
      (s₁ := boolShift^[i.1 + 1] y₁) (s₂ := x₁) fun _ _ ↦ by
        rw [boolShift_iterate]).trans_lt hK), Finset.card_univ, Fintype.card_fin]
  have hcard2 : N + 2 ≤ B.card :=
    (Finset.card_fin (N + 2)).symm.trans_le (Finset.card_le_card_of_injOn
      (fun t : Fin (N + 2) ↦ (⟨N + t.1, by dsimp [m]; omega⟩ : Fin m))
      (fun t _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Metric.mem_ball.mpr ((dist_piBool_le_pow_of_agree (s₁ := boolShift^[N + t.1 + 1] y₂)
          (s₂ := x₂) fun r _ ↦ by
            rw [boolShift_iterate]
            simp [y₂, x₂, show ¬(r + (N + t.1 + 1) ≤ N) by omega]).trans_lt hK)⟩))
      fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  refine ⟨m, by omega, y₁, y₂, hdist, ?_⟩
  rw [permHitCount_eq_sub, hcard1, Nat.add_sub_cancel_left, lt_div_iff₀ (by dsimp [m]; positivity)]
  have hB : (N + 2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard2
  rw [show (m : ℝ) = 2 * (N : ℝ) + 2 by dsimp only [m]; push_cast; ring]; linarith

/-- Counterexample showing that a compact, nonempty, continuous, topologically transitive,
strong mean sensitive system can have empty set of $\overline{F}$-mean sensitive tuples,
constructed on `ZMod 3 × (ℕ → Bool)` under `(k, s) ↦ (k + 1, fun n ↦ s (n + 1))`. -/
theorem thm6_3_forward_counterexample :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    let T : ZMod 3 × (ℕ → Bool) → ZMod 3 × (ℕ → Bool) := fun p ↦ (p.1 + 1, fun n ↦ p.2 (n + 1))
    (IsStrongMeanSensitive T ∧ fMeanSensitiveTuples T = ∅) ∧
      CompactSpace (ZMod 3 × (ℕ → Bool)) ∧ Nonempty (ZMod 3 × (ℕ → Bool)) ∧ Continuous T ∧
      Dynamics.IsTopologicallyTransitive T := by
  intro _ _ _ T; rw [show T = zmod3Shift from zmod3Shift_eq_raw]
  exact ⟨⟨zmod3Shift_isStrongMeanSensitive, Set.eq_empty_of_subset_empty
      ((fMeanSensitiveTuples_subset_fSensitiveInMeanTuples _).trans
        ((fSensitiveInMeanTuples_subset_weaklyFSensitiveInMeanTuples _).trans
          zmod3Shift_weaklyFSensitiveInMeanTuples_eq_empty.subset))⟩, inferInstance,
    ⟨(0, fun _ ↦ false)⟩, zmod3Shift_continuous, zmod3Shift_isTopologicallyTransitive⟩

/-- Counterexample showing that a compact, nonempty, continuous, topologically transitive system
that is strong sensitive in the mean can have empty set of $\overline{F}$-sensitive in the mean
tuples, constructed on `ZMod 3 × (ℕ → Bool)`. -/
theorem thm6_5_forward_counterexample :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    let T : ZMod 3 × (ℕ → Bool) → ZMod 3 × (ℕ → Bool) := fun p ↦ (p.1 + 1, fun n ↦ p.2 (n + 1))
    (IsStrongSensitiveInMean T ∧ fSensitiveInMeanTuples T = ∅) ∧
      CompactSpace (ZMod 3 × (ℕ → Bool)) ∧ Nonempty (ZMod 3 × (ℕ → Bool)) ∧ Continuous T ∧
      Dynamics.IsTopologicallyTransitive T := by
  intro _ _ _ T; rw [show T = zmod3Shift from zmod3Shift_eq_raw]
  exact ⟨⟨zmod3Shift_isStrongMeanSensitive.isStrongSensitiveInMean,
      Set.eq_empty_of_subset_empty
        ((fSensitiveInMeanTuples_subset_weaklyFSensitiveInMeanTuples _).trans
          zmod3Shift_weaklyFSensitiveInMeanTuples_eq_empty.subset)⟩, inferInstance,
    ⟨(0, fun _ ↦ false)⟩, zmod3Shift_continuous, zmod3Shift_isTopologicallyTransitive⟩

/-- Counterexample showing that a compact, nonempty, continuous, topologically transitive system
that is weakly $\overline{F}$-sensitive in the mean can have empty set of weakly
$\overline{F}$-sensitive in the mean tuples, constructed on `ZMod 3 × (ℕ → Bool)`. -/
theorem thm6_10_forward_counterexample :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    let T : ZMod 3 × (ℕ → Bool) → ZMod 3 × (ℕ → Bool) := fun p ↦ (p.1 + 1, fun n ↦ p.2 (n + 1))
    (IsWeaklyFSensitiveInMean T ∧ weaklyFSensitiveInMeanTuples T = ∅) ∧
      CompactSpace (ZMod 3 × (ℕ → Bool)) ∧ Nonempty (ZMod 3 × (ℕ → Bool)) ∧ Continuous T ∧
      Dynamics.IsTopologicallyTransitive T := by
  intro _ _ _ T; rw [show T = zmod3Shift from zmod3Shift_eq_raw]
  exact ⟨⟨(isWeaklyMeanEquicontinuous_iff_not_isWeaklyFSensitiveInMean
        zmod3Shift_continuous).not_left.mp fun hWME ↦
        isWeaklyMeanEquicontinuous_not_and_isStrongMeanSensitive zmod3Shift
          ⟨hWME, zmod3Shift_isStrongMeanSensitive⟩,
      zmod3Shift_weaklyFSensitiveInMeanTuples_eq_empty⟩, inferInstance,
    ⟨(0, fun _ ↦ false)⟩, zmod3Shift_continuous, zmod3Shift_isTopologicallyTransitive⟩

/-- Counterexample showing that a compact, nonempty, continuous, topologically transitive system
with empty set of weakly $\overline{F}$-sensitive in the mean tuples need not be weakly mean
equicontinuous, constructed on `ZMod 3 × (ℕ → Bool)`. -/
theorem cor6_11_backward_counterexample :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    let T : ZMod 3 × (ℕ → Bool) → ZMod 3 × (ℕ → Bool) := fun p ↦ (p.1 + 1, fun n ↦ p.2 (n + 1))
    (weaklyFSensitiveInMeanTuples T = ∅ ∧ ¬ IsWeaklyMeanEquicontinuous T) ∧
      CompactSpace (ZMod 3 × (ℕ → Bool)) ∧ Nonempty (ZMod 3 × (ℕ → Bool)) ∧ Continuous T ∧
      Dynamics.IsTopologicallyTransitive T := by
  intro _ _ _ T; rw [show T = zmod3Shift from zmod3Shift_eq_raw]
  exact ⟨⟨zmod3Shift_weaklyFSensitiveInMeanTuples_eq_empty, fun hWME ↦
      isWeaklyMeanEquicontinuous_not_and_isStrongMeanSensitive zmod3Shift
        ⟨hWME, zmod3Shift_isStrongMeanSensitive⟩⟩, inferInstance,
    ⟨(0, fun _ ↦ false)⟩, zmod3Shift_continuous, zmod3Shift_isTopologicallyTransitive⟩

/-- Counterexample showing that a compact, nonempty, continuous, topologically transitive,
density $\overline{F}$-sensitive system can have empty set of density $\overline{F}$-sensitive
tuples, constructed on `ZMod 3 × (ℕ → Bool)`. -/
theorem prop7_6_forward_counterexample :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    let T : ZMod 3 × (ℕ → Bool) → ZMod 3 × (ℕ → Bool) := fun p ↦ (p.1 + 1, fun n ↦ p.2 (n + 1))
    (IsDensityFSensitive T ∧ densityFSensitiveTuples T = ∅) ∧
      CompactSpace (ZMod 3 × (ℕ → Bool)) ∧ Nonempty (ZMod 3 × (ℕ → Bool)) ∧ Continuous T ∧
      Dynamics.IsTopologicallyTransitive T := by
  intro _ _ _ T; rw [show T = zmod3Shift from zmod3Shift_eq_raw]
  exact ⟨⟨zmod3Shift_isStrongMeanSensitive.isDensityFSensitive,
      zmod3Shift_densityFSensitiveTuples_eq_empty⟩, inferInstance,
    ⟨(0, fun _ ↦ false)⟩, zmod3Shift_continuous, zmod3Shift_isTopologicallyTransitive⟩

/-- Counterexample showing that a topological semiconjugacy from a compact, continuous,
topologically transitive system onto the full shift `(ℕ → Bool, S)` need not lift a nonempty set
of weakly $\overline{F}$-sensitive in the mean tuples: `weaklyFSensitiveInMeanTuples S` is
nonempty while `weaklyFSensitiveInMeanTuples T = ∅`. -/
theorem thm6_16_part2_counterexample :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let _ : MetricSpace (ZMod 3) := Dynamics.zmodDiscreteMetricSpace 3
    let S : (ℕ → Bool) → (ℕ → Bool) := fun s n ↦ s (n + 1)
    let T : ZMod 3 × (ℕ → Bool) → ZMod 3 × (ℕ → Bool) := fun p ↦ (p.1 + 1, S p.2)
    CompactSpace (ZMod 3 × (ℕ → Bool)) ∧ CompactSpace (ℕ → Bool) ∧
      Continuous T ∧ Continuous S ∧ Dynamics.IsTopologicallyTransitive T ∧
      Dynamics.IsTopologicalSemiconj Prod.snd T S ∧
      (fun _ : ℕ ↦ false, fun _ : ℕ ↦ true) ∈ weaklyFSensitiveInMeanTuples S ∧
      (weaklyFSensitiveInMeanTuples S).Nonempty ∧ weaklyFSensitiveInMeanTuples T = ∅ := by
  intro _ _ _ S T
  have hS : S = boolShift := funext fun s ↦ funext fun n ↦ (boolShift_apply s n).symm
  have hT : T = zmod3Shift := zmod3Shift_eq_raw
  rw [hS, hT]
  exact ⟨inferInstance, inferInstance, zmod3Shift_continuous, boolShift_continuous,
    zmod3Shift_isTopologicallyTransitive,
    Dynamics.isTopologicalSemiconj_iff.mpr ⟨continuous_snd, fun s ↦ ⟨(0, s), rfl⟩, fun _ ↦ rfl⟩,
    boolShift_pair_mem_weaklyFSensitiveInMeanTuples,
    ⟨_, boolShift_pair_mem_weaklyFSensitiveInMeanTuples⟩,
    zmod3Shift_weaklyFSensitiveInMeanTuples_eq_empty⟩

end ZMod3ShiftCounterexamples

end Papers.arxiv_2401_09741
