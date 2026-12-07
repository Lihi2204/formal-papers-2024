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

public import Papers.arxiv_2401_09741.WeakMeanMetric
public import Papers.arxiv_2401_09741.AlmostWeakMeanEquicontinuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Weak Mean Equicontinuity and Strong Mean Sensitivity Relative to Continuous Observables

Section 8 (Lemma 8.5 through Theorem 8.13, `main.tex:1482–1600`)
of Zhongxuan Yang and Xiaojun Huang, *"A note on weak mean equicontinuity and strong mean
sensitivity"*, `arXiv:2401.09741v2`.

* Def 8.7 (`1512`) and Thm 8.13 (`1593`) print $\inf_{\sigma \in S_n} \#\{\le \varepsilon\}$
  instead of $\sup_{\sigma \in S_n} \#\{\le \varepsilon\}$ (equals
  $n - \inf_{\sigma \in S_n} \#\{> \varepsilon\}$; refuted on `(ZMod 2, (· + 1))` by
  `zmodTwo_funcWeakMeanEquicontinuousSetEps_counterexample`); Thm 8.9(1) (`1532`) and Thm 8.10(1)
  (`1550`) fail under point-transitivity (`thm8_9_part1_counterexample`,
  `thm8_10_part1_counterexample`); Thm 8.11 (`1576`) omits the boundary shift error term
  (`funcWeakMeanStep_shift_sub_le`).
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology

/-! ### Markov exceedance estimates for `funcPermExceedCount` -/
section FuncExceedMarkov

private noncomputable def permCardInf {X : Type*} (n : ℕ) (P : X → X → Prop) (u v : Fin n → X) :
    ℕ := (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty fun σ ↦
  (@Finset.filter (Fin n) (fun i ↦ P (u i) (v (σ i))) (Classical.decPred _) Finset.univ).card

private lemma funcPermExceedCount_eq_permCardInf {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ)
    (δ : ℝ) (x y : X) : funcPermExceedCount T f n δ x y = permCardInf n
      (fun a b ↦ δ < |f a - f b|) (fun i ↦ T^[i.1 + 1] x) (fun i ↦ T^[i.1 + 1] y) :=
  funcPermExceedCount_def T f n δ x y

private lemma permExceedCount_eq_permCardInf {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (n : ℕ) (η : ℝ) (x y : X) : permExceedCount T n η x y = permCardInf n
      (fun a b ↦ η < dist a b) (fun i ↦ T^[i.1 + 1] x) (fun i ↦ T^[i.1 + 1] y) :=
  permExceedCount_def T n η x y

/-- Cardinality upper bound `funcPermExceedCount T f n δ x y ≤ n`. -/
lemma funcPermExceedCount_le_n {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (δ : ℝ) (x y : X) :
    funcPermExceedCount T f n δ x y ≤ n :=
  funcPermExceedCount_def T f n δ x y ▸ (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans
    (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)

/-- Symmetry of `funcPermExceedCount` in the starting points `x` and `y`. -/
lemma funcPermExceedCount_comm {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (δ : ℝ) (x y : X) :
    funcPermExceedCount T f n δ x y = funcPermExceedCount T f n δ y x := by
  classical
  suffices h : ∀ a b, funcPermExceedCount T f n δ a b ≤ funcPermExceedCount T f n δ b a from
    le_antisymm (h x y) (h y x)
  intro a b; rw [funcPermExceedCount_def, funcPermExceedCount_def, Finset.le_inf'_iff]; intro σ _
  exact (Finset.inf'_le _ (Finset.mem_univ σ⁻¹)).trans_eq (Finset.card_bij (fun i _ ↦ σ⁻¹ i)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [abs_sub_comm] using (Finset.mem_filter.mp hi).2⟩) (fun _ _ _ _ e ↦ σ⁻¹.injective e)
    (fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [abs_sub_comm] using (Finset.mem_filter.mp hj).2⟩, by simp⟩))

/-- Antitonicity of `funcPermExceedCount` in the threshold parameter `δ`. -/
lemma funcPermExceedCount_antitone {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (x y : X) :
    funcPermExceedCount T f n δ₂ x y ≤ funcPermExceedCount T f n δ₁ x y := by
  classical
  rw [funcPermExceedCount_def, funcPermExceedCount_def, Finset.le_inf'_iff]
  exact fun σ _ ↦ (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.card_le_card fun _ hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ.trans_lt (Finset.mem_filter.mp hi).2⟩)

/-- Markov lower bound relating `funcPermExceedCount` density to `funcWeakMeanStep`. -/
lemma funcPermExceedCount_mul_le_funcWeakMeanStep {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (x y : X) :
    δ * ((funcPermExceedCount T f n δ x y : ℝ) / (n : ℝ)) ≤ funcWeakMeanStep T f n x y := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [funcWeakMeanStep_zero]
  rw [funcWeakMeanStep_def, funcPermExceedCount_def, permDistSum_def, mul_div_assoc',
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn), Finset.le_inf'_iff]; intro σ _
  let F := Finset.univ.filter fun i : Fin n ↦ δ < |f (T^[i.1 + 1] x) - f (T^[(σ i).1 + 1] y)|
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.inf'_le _ (Finset.mem_univ σ)))
    hδ).trans (((by simp [mul_comm] : δ * (F.card : ℝ) = ∑ _ ∈ F, δ).trans_le (Finset.sum_le_sum
      fun _ hi ↦ (Finset.mem_filter.mp hi).2.le)).trans (Finset.sum_le_univ_sum_of_nonneg
        fun _ ↦ abs_nonneg _))

private lemma funcWeakMeanStep_le_permCardInf {X : Type*} (T : X → X) (f : X → ℝ)
    (P : X → X → Prop) {M r : ℝ} (hM : ∀ a b : X, |f a - f b| ≤ M)
    (hr : ∀ a b : X, ¬ P a b → |f a - f b| ≤ r) (hr0 : 0 ≤ r) (n : ℕ) (x y : X) :
    funcWeakMeanStep T f n x y ≤ M * ((permCardInf n P
      (fun i ↦ T^[i.1 + 1] x) (fun i ↦ T^[i.1 + 1] y) : ℝ) / n) + r := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simpa [funcWeakMeanStep_zero] using hr0
  let F (σ : Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun i : Fin n ↦ P (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun σ ↦ (F σ).card
  have hle : ∑ i : Fin n, |f (T^[i.1 + 1] x) - f (T^[(σ i).1 + 1] y)| ≤
      ((F σ).card : ℝ) * M + (n : ℝ) * r := (Finset.sum_le_sum fun i _ ↦ show _ ≤
    (if P (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) then M else 0) + r by
      split_ifs with hi <;> [exact (hM _ _).trans (le_add_of_nonneg_right hr0);
        exact (hr _ _ hi).trans_eq (zero_add r).symm]).trans_eq
    (by simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]; rfl)
  rw [funcWeakMeanStep_def, permCardInf, show _ = (F σ).card from hσ, permDistSum_def,
    mul_div_assoc']
  exact (div_le_div_of_nonneg_right ((Finset.inf'_le _ (Finset.mem_univ σ)).trans hle)
    (Nat.cast_nonneg n)).trans_eq (by field_simp [(Nat.cast_pos.mpr hn).ne'])

/-- Markov-type upper bound on `funcWeakMeanStep` via `funcPermExceedCount`. -/
lemma funcWeakMeanStep_le_bound_mul_funcPermExceedCount {X : Type*} (T : X → X) (f : X → ℝ)
    (n : ℕ) {M δ : ℝ} (hM : ∀ a b : X, |f a - f b| ≤ M) (hδ : 0 ≤ δ) (x y : X) :
    funcWeakMeanStep T f n x y ≤ M * ((funcPermExceedCount T f n δ x y : ℝ) / (n : ℝ)) + δ :=
  funcPermExceedCount_eq_permCardInf T f n δ x y ▸ funcWeakMeanStep_le_permCardInf T f
    (fun a b ↦ δ < |f a - f b|) hM (fun _ _ h ↦ not_lt.mp h) hδ n x y

private lemma exceedDiv_le_one {X : Type*} (T : X → X) (f : X → ℝ) (δ : ℝ) (x y : X) (n : ℕ) :
    (funcPermExceedCount T f n δ x y : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn <;> [simp; exact (div_le_one
    (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (funcPermExceedCount_le_n _ _ _ _ _ _))]

private lemma exceedDiv_bd {X : Type*} (T : X → X) (f : X → ℝ) (δ : ℝ) (x y : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (funcPermExceedCount T f n δ x y : ℝ) / n) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (funcPermExceedCount T f n δ x y : ℝ) / n) ∧
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (funcPermExceedCount T f n δ x y : ℝ) / n) :=
  ⟨isBoundedUnder_of ⟨1, exceedDiv_le_one T f δ x y⟩, isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩,
   isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ by positivity)⟩

private lemma limsup_mul_add_le {M : ℝ} (hM : 0 ≤ M) (r : ℝ) {u : ℕ → ℝ}
    (hu_ge : IsBoundedUnder (· ≥ ·) atTop u) (hu_le : IsBoundedUnder (· ≤ ·) atTop u) :
    limsup (fun n ↦ M * u n + r) atTop ≤ M * limsup u atTop + r := by
  obtain ⟨b, hb⟩ := hu_ge.eventually_ge; rcases eq_or_lt_of_le hM with rfl | hMp; · simp
  refine le_of_forall_pos_le_add fun γ hγ ↦ limsup_le_of_le (isCoboundedUnder_le_of_eventually_le
    atTop (hb.mono fun _ h ↦ add_le_add (mul_le_mul_of_nonneg_left h hM) le_rfl))
    ((eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (div_pos hγ hMp)) hu_le).mono fun _ hn ↦
      by nlinarith [mul_div_cancel₀ γ hMp.ne'])

private noncomputable def funcDensitySet {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ limsup (fun n : ℕ ↦ (funcPermExceedCount T f n ε x y : ℝ) / n) atTop < ε}

private lemma funcDensitySet_bd {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    BddBelow (funcDensitySet T f x y) ∧ (2 : ℝ) ∈ funcDensitySet T f x y :=
  ⟨⟨0, fun _ h ↦ h.1.le⟩, by norm_num, (limsup_le_of_le (exceedDiv_bd T f 2 x y).2.2
    (Eventually.of_forall (exceedDiv_le_one T f 2 x y))).trans_lt (by norm_num)⟩

end FuncExceedMarkov

/-! ### Lemma 8.5: Pseudometric properties and equivalence of $d_f$ and $d_{\widetilde{f}}$ -/
section Lemma8_5

/-- Nonnegativity of the density-based observable pseudometric $d_{\widetilde{f}}(x, y)$. -/
theorem funcDensityWeakMeanDist_nonneg {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    0 ≤ funcDensityWeakMeanDist T f x y :=
  funcDensityWeakMeanDist_def T f x y ▸ le_csInf ⟨2, (funcDensitySet_bd T f x y).2⟩ fun _ h ↦ h.1.le

/-- Reflexivity of $d_{\widetilde{f}}$: $d_{\widetilde{f}}(x, x) = 0$. -/
@[simp]
theorem funcDensityWeakMeanDist_self {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    funcDensityWeakMeanDist T f x x = 0 := by
  refine le_antisymm (funcDensityWeakMeanDist_def T f x x ▸ le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (funcDensityWeakMeanDist_nonneg T f x x)
  have hz : ∀ n : ℕ, funcPermExceedCount T f n ε x x = 0 := fun n ↦
    funcPermExceedCount_def T f n ε x x ▸ Nat.eq_zero_of_le_zero ((Finset.inf'_le _
      (Finset.mem_univ (Equiv.refl (Fin n)))).trans_eq (by simp [not_lt_of_ge hε.le]))
  rw [zero_add]; exact csInf_le (funcDensitySet_bd T f x x).1 ⟨hε, by simpa [hz] using hε⟩

/-- Symmetry of $d_{\widetilde{f}}$: $d_{\widetilde{f}}(x, y) = d_{\widetilde{f}}(y, x)$. -/
theorem funcDensityWeakMeanDist_comm {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    funcDensityWeakMeanDist T f x y = funcDensityWeakMeanDist T f y x := by
  simp only [funcDensityWeakMeanDist_def, funcPermExceedCount_comm]

private lemma funcPermExceedCount_triangle {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ)
    (r₁ r₂ : ℝ) (x y z : X) : funcPermExceedCount T f n (r₁ + r₂) x z ≤
      funcPermExceedCount T f n r₁ x y + funcPermExceedCount T f n r₂ y z := by
  classical
  let s (a b : X) (r : ℝ) (σ : Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun i : Fin n ↦ r < |f (T^[i.1 + 1] a) - f (T^[(σ i).1 + 1] b)|
  obtain ⟨σ₁, _, hσ₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun σ ↦ (s x y r₁ σ).card
  obtain ⟨σ₂, _, hσ₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun σ ↦ (s y z r₂ σ).card
  simp only [funcPermExceedCount_def]
  rw [show _ = (s x y r₁ σ₁).card from hσ₁, show _ = (s y z r₂ σ₂).card from hσ₂]
  refine (Finset.inf'_le _ (Finset.mem_univ (σ₁.trans σ₂))).trans ((Finset.card_le_card
    (t := s x y r₁ σ₁ ∪ (s y z r₂ σ₂).map σ₁⁻¹.toEmbedding) fun i hi ↦
      if h1 : r₁ < |f (T^[i.1 + 1] x) - f (T^[(σ₁ i).1 + 1] y)| then
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      else Finset.mem_union_right _ (Finset.mem_map.mpr ⟨σ₁ i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          linarith [not_lt.mp h1, show r₁ + r₂ < |f (T^[i.1 + 1] x) - f (T^[(σ₂ (σ₁ i)).1 + 1] z)|
            from (Finset.mem_filter.mp hi).2, abs_sub_le (f (T^[i.1 + 1] x))
            (f (T^[(σ₁ i).1 + 1] y)) (f (T^[(σ₂ (σ₁ i)).1 + 1] z))]⟩, by simp⟩)).trans
    ((Finset.card_union_le _ _).trans_eq (by simp)))

/-- Triangle inequality for $d_{\widetilde{f}}$. -/
theorem funcDensityWeakMeanDist_triangle {X : Type*} (T : X → X) (f : X → ℝ) (x y z : X) :
    funcDensityWeakMeanDist T f x z ≤
      funcDensityWeakMeanDist T f x y + funcDensityWeakMeanDist T f y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hw := fun a b ↦ (csInf_lt_iff (funcDensitySet_bd T f a b).1
    ⟨2, (funcDensitySet_bd T f a b).2⟩).mp (show sInf (funcDensitySet T f a b) <
      funcDensityWeakMeanDist T f a b + ε / 2 by
        dsimp only [funcDensitySet]; rw [← funcDensityWeakMeanDist_def]; linarith)
  obtain ⟨r₁, hr₁, _⟩ := hw x y; obtain ⟨r₂, hr₂, _⟩ := hw y z
  let b1 := exceedDiv_bd T f r₁ x y; let b2 := exceedDiv_bd T f r₂ y z
  have hlim : limsup (fun n ↦ (funcPermExceedCount T f n (r₁ + r₂) x z : ℝ) / n) atTop <
      r₁ + r₂ := ((limsup_le_limsup (Eventually.of_forall fun n ↦ (div_le_div_of_nonneg_right
    (by exact_mod_cast funcPermExceedCount_triangle T f n r₁ r₂ x y z)
    (Nat.cast_nonneg n)).trans_eq (add_div _ _ _)) (exceedDiv_bd T f (r₁ + r₂) x z).2.2
    (isBoundedUnder_le_add b1.1 b2.1)).trans
    (limsup_add_le b1.2.1 b1.1 b2.2.2 b2.1)).trans_lt (add_lt_add hr₁.2 hr₂.2)
  linarith [funcDensityWeakMeanDist_def T f x z ▸
    csInf_le (funcDensitySet_bd T f x z).1 ⟨add_pos hr₁.1 hr₂.1, hlim⟩]

private lemma upperFuncWeakMeanDist_le_of_limsup_exceed_le {X : Type*} [TopologicalSpace X]
    {T : X → X} {f : C(X, ℝ)} {M r b : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a b : X, |f a - f b| ≤ M) (hr0 : 0 ≤ r) {x y : X}
    (hlim : limsup (fun n : ℕ ↦ (funcPermExceedCount T f n r x y : ℝ) / (n : ℝ)) atTop ≤ b) :
    upperFuncWeakMeanDist T f x y ≤ M * b + r :=
  upperFuncWeakMeanDist_def T f x y ▸ ((limsup_le_limsup (Eventually.of_forall fun n ↦
    funcWeakMeanStep_le_bound_mul_funcPermExceedCount T f n hM hr0 x y)
    (isCoboundedUnder_le_funcWeakMeanStep T f x y) (isBoundedUnder_of ⟨M + r, fun n ↦ by
      nlinarith [exceedDiv_le_one T f r x y n]⟩)).trans (limsup_mul_add_le hM0 r
    (exceedDiv_bd T f r x y).2.1 (exceedDiv_bd T f r x y).1)).trans (by gcongr)

private lemma mul_limsup_exceed_le_upperFuncWeakMeanDist {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) {r : ℝ} (hr : 0 < r) (x y : X) :
    r * limsup (fun n : ℕ ↦ (funcPermExceedCount T f n r x y : ℝ) / (n : ℝ)) atTop ≤
      upperFuncWeakMeanDist T f x y := by
  obtain ⟨M, hM0, hM⟩ := continuous_bound_abs_sub f
  refine (mul_le_mul_of_nonneg_left ((limsup_le_limsup (Eventually.of_forall fun n ↦ by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
    exact funcPermExceedCount_mul_le_funcWeakMeanStep T f n hr.le x y)
    (exceedDiv_bd T f r x y).2.2 (isBoundedUnder_of ⟨(1 / r) * M, fun n ↦ mul_le_mul_of_nonneg_left
      (funcWeakMeanStep_le_of_bound T f hM0 hM n x y) (by positivity)⟩)).trans
    (by
      simpa only [add_zero, ← upperFuncWeakMeanDist_def] using limsup_mul_add_le
        (by positivity : 0 ≤ 1 / r) 0 (isBoundedUnder_ge_funcWeakMeanStep T f x y)
        (isBoundedUnder_funcWeakMeanStep T f x y))) hr.le).trans_eq
    (by rw [← mul_assoc, mul_one_div_cancel hr.ne', one_mul])

/-- Lemma 8.5 (direction 1): `(X, d_{\widetilde{f}}) → (X, d_f)` is uniformly continuous. -/
theorem exists_upperFuncWeakMeanDist_lt_of_funcDensityWeakMeanDist_lt {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (T : X → X) (f : C(X, ℝ)) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y : X,
      funcDensityWeakMeanDist T f x y < δ → upperFuncWeakMeanDist T f x y < ε := fun ε hε ↦
  let ⟨M, hM0, hM⟩ := continuous_bound_abs_sub f
  ⟨ε / (M + 1), by positivity, fun x y hxy ↦ by
    obtain ⟨r, hr, hr_lt⟩ := (csInf_lt_iff (funcDensitySet_bd T f x y).1
      ⟨2, (funcDensitySet_bd T f x y).2⟩).mp (funcDensityWeakMeanDist_def T f x y ▸ hxy)
    linarith [upperFuncWeakMeanDist_le_of_limsup_exceed_le hM0 hM hr.1.le hr.2.le,
      mul_lt_mul_of_pos_left hr_lt (by positivity : 0 < M + 1),
      show (M + 1) * (ε / (M + 1)) = ε from mul_div_cancel₀ _ (by positivity)]⟩

/-- Lemma 8.5 (direction 2): `(X, d_f) → (X, d_{\widetilde{f}})` is uniformly continuous. -/
theorem exists_funcDensityWeakMeanDist_lt_of_upperFuncWeakMeanDist_lt {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (T : X → X) (f : C(X, ℝ)) : ∀ ε > 0, ∃ δ > 0, ∀ x y : X,
      upperFuncWeakMeanDist T f x y < δ → funcDensityWeakMeanDist T f x y < ε := fun ε hε ↦
  ⟨(ε / 2) ^ 2, sq_pos_of_pos (half_pos hε), fun x y hxy ↦
    (funcDensityWeakMeanDist_def T f x y ▸ csInf_le (funcDensitySet_bd T f x y).1
      ⟨half_pos hε, lt_of_mul_lt_mul_left (((mul_limsup_exceed_le_upperFuncWeakMeanDist T f
        (half_pos hε) x y).trans_lt hxy).trans_eq (sq _)) (half_pos hε).le⟩).trans_lt
      (half_lt_self hε)⟩

end Lemma8_5

/-! ### Remark 8.6: Density-metric characterizations and uniform $f$-weak mean equicontinuity -/
section Remark8_6

private lemma ball_transfer {X : Type*} [PseudoMetricSpace X] {d₁ d₂ : X → X → ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x y, d₁ x y < δ → d₂ x y < ε) {x : X}
    (hx : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, d₁ x y < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, d₂ x y < ε := fun ε hε ↦
  let ⟨η, hη, himp⟩ := h ε hε; let ⟨δ, hδ, hb⟩ := hx η hη; ⟨δ, hδ, fun y hy ↦ himp x y (hb y hy)⟩

private lemma sens_transfer {X : Type*} [TopologicalSpace X] {d₁ d₂ : X → X → ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x y, d₁ x y < δ → d₂ x y < ε) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, δ < d₂ x y) :
    ∃ η > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, η < d₁ x y :=
  let ⟨η, hη, himp⟩ := h δ hδ; ⟨η / 2, half_pos hη, fun U hU hUne ↦
    let ⟨x, hx, y, hy, hxy⟩ := hs U hU hUne; ⟨x, hx, y, hy, by_contra fun hle ↦
      (hxy.trans (himp x y ((not_lt.mp hle).trans_lt (half_lt_self hη)))).false⟩⟩

/-- Pointwise characterization of $f$-weak mean equicontinuity in terms of $d_{\widetilde{f}}$. -/
theorem isFuncWeaklyMeanEquicontinuousPt_iff_funcDensity {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) (x : X) : IsFuncWeaklyMeanEquicontinuousPt T f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, funcDensityWeakMeanDist T f x y < ε := by
  rw [isFuncWeaklyMeanEquicontinuousPt_iff]
  exact ⟨ball_transfer (exists_funcDensityWeakMeanDist_lt_of_upperFuncWeakMeanDist_lt T f),
    ball_transfer (exists_upperFuncWeakMeanDist_lt_of_funcDensityWeakMeanDist_lt T f)⟩

/-- Remark 8.6: characterization of $f$-weak mean equicontinuity via $d_{\widetilde{f}}$. -/
theorem isFuncWeaklyMeanEquicontinuous_iff_funcDensity {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) : IsFuncWeaklyMeanEquicontinuous T f ↔
      ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, funcDensityWeakMeanDist T f x y < ε := by
  simp_rw [isFuncWeaklyMeanEquicontinuous_iff, isFuncWeaklyMeanEquicontinuousPt_iff_funcDensity]

/-- Remark 8.6: characterization of $f$-strong mean sensitivity via $d_{\widetilde{f}}$. -/
theorem isFuncStrongMeanSensitive_iff_funcDensity {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) : IsFuncStrongMeanSensitive T f ↔
      ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ x ∈ U, ∃ y ∈ U, δ < funcDensityWeakMeanDist T f x y :=
  isFuncStrongMeanSensitive_iff.trans
    ⟨fun ⟨_, hδ, hs⟩ ↦ sens_transfer
      (exists_upperFuncWeakMeanDist_lt_of_funcDensityWeakMeanDist_lt T f) hδ hs,
     fun ⟨_, hδ, hs⟩ ↦ sens_transfer
      (exists_funcDensityWeakMeanDist_lt_of_upperFuncWeakMeanDist_lt T f) hδ hs⟩

/-- Remark 8.6: $f$-weak mean equicontinuity implies uniform $f$-weak mean equicontinuity. -/
theorem isFuncWeaklyMeanEquicontinuous_uniform {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} {f : C(X, ℝ)} (h : IsFuncWeaklyMeanEquicontinuous T f) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → upperFuncWeakMeanDist T f x y < ε := by
  intro ε hε
  choose r hr_pos hr_ball using fun x : X ↦ (isFuncWeaklyMeanEquicontinuousPt_iff.mp
    (isFuncWeaklyMeanEquicontinuous_iff.mp h x)) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  refine ⟨δ, hδ_pos, fun x y hxy ↦ let ⟨z, hz⟩ := hleb x (Set.mem_univ x)
    (upperFuncWeakMeanDist_triangle T f x z y).trans_lt (by
      rw [upperFuncWeakMeanDist_comm T f x z]
      linarith [hr_ball z x (hz (Metric.mem_ball_self hδ_pos)),
        hr_ball z y (hz (Metric.mem_ball.mpr (by rwa [dist_comm])))])⟩

/-- Equivalence between pointwise and uniform $f$-weak mean equicontinuity on compact spaces. -/
theorem isFuncWeaklyMeanEquicontinuous_iff_uniform {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) : IsFuncWeaklyMeanEquicontinuous T f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → upperFuncWeakMeanDist T f x y < ε :=
  ⟨isFuncWeaklyMeanEquicontinuous_uniform, fun hunif ↦ isFuncWeaklyMeanEquicontinuous_iff.mpr
    fun x ↦ isFuncWeaklyMeanEquicontinuousPt_iff.mpr fun ε hε ↦ let ⟨δ, hδ, hd⟩ := hunif ε hε
      ⟨δ, hδ, fun y hy ↦ hd x y (by simpa [Metric.mem_ball, dist_comm] using hy)⟩⟩

/-- Remark 8.6 (sentence 1): on a compact space, `upperFuncWeakMeanDist` ($d_f$) and
`funcDensityWeakMeanDist` ($d_{\widetilde{f}}$) do not depend on the compatible pseudometric on
$X$, any two compatible pseudometrics are uniformly equivalent, and $d_f$ and $d_{\widetilde{f}}$
are uniformly equivalent across compatible pseudometrics. -/
theorem upperFuncWeakMeanDist_eq_of_compatible {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) (T : X → X)
    (f : @ContinuousMap X ℝ m₁.toUniformSpace.toTopologicalSpace _) :
    let f₂ : @ContinuousMap X ℝ m₂.toUniformSpace.toTopologicalSpace _ :=
      @ContinuousMap.mk X ℝ m₂.toUniformSpace.toTopologicalSpace _
        (@ContinuousMap.toFun X ℝ m₁.toUniformSpace.toTopologicalSpace _ f)
        (htop ▸ @ContinuousMap.continuous_toFun X ℝ m₁.toUniformSpace.toTopologicalSpace _ f)
    (∀ x y : X, upperFuncWeakMeanDist T f x y = upperFuncWeakMeanDist T f₂ x y) ∧
    (∀ x y : X, funcDensityWeakMeanDist T f x y = funcDensityWeakMeanDist T f₂ x y) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X, @dist X m₁.toDist x y < δ → @dist X m₂.toDist x y < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X, @dist X m₂.toDist x y < δ → @dist X m₁.toDist x y < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X,
      funcDensityWeakMeanDist T f x y < δ → upperFuncWeakMeanDist T f₂ x y < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X,
      upperFuncWeakMeanDist T f x y < δ → funcDensityWeakMeanDist T f₂ x y < ε) := by
  have hc₂ : @CompactSpace X m₂.toUniformSpace.toTopologicalSpace := htop ▸ hc
  let f₂ : @ContinuousMap X ℝ m₂.toUniformSpace.toTopologicalSpace _ :=
    @ContinuousMap.mk X ℝ m₂.toUniformSpace.toTopologicalSpace _
      (@ContinuousMap.toFun X ℝ m₁.toUniformSpace.toTopologicalSpace _ f)
      (htop ▸ @ContinuousMap.continuous_toFun X ℝ m₁.toUniformSpace.toTopologicalSpace _ f)
  have huc12 : @UniformContinuous X X m₁.toUniformSpace m₂.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous X X m₁.toUniformSpace m₂.toUniformSpace hc id
      (show @Continuous X X m₁.toUniformSpace.toTopologicalSpace
          m₂.toUniformSpace.toTopologicalSpace id from by
        rw [htop]; exact @continuous_id X m₂.toUniformSpace.toTopologicalSpace)
  have huc21 : @UniformContinuous X X m₂.toUniformSpace m₁.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous X X m₂.toUniformSpace m₁.toUniformSpace hc₂ id
      (show @Continuous X X m₂.toUniformSpace.toTopologicalSpace
          m₁.toUniformSpace.toTopologicalSpace id from by
        rw [htop]; exact @continuous_id X m₂.toUniformSpace.toTopologicalSpace)
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := (@Metric.uniformContinuous_iff X X m₁ m₂ id).mp huc12 ε hε
      ⟨δ, hδ, fun x y hxy ↦ h hxy⟩,
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := (@Metric.uniformContinuous_iff X X m₂ m₁ id).mp huc21 ε hε
      ⟨δ, hδ, fun x y hxy ↦ h hxy⟩,
    fun ε hε ↦ @exists_upperFuncWeakMeanDist_lt_of_funcDensityWeakMeanDist_lt
      X m₂.toUniformSpace.toTopologicalSpace hc₂ T f₂ ε hε,
    fun ε hε ↦ @exists_funcDensityWeakMeanDist_lt_of_upperFuncWeakMeanDist_lt
      X m₂.toUniformSpace.toTopologicalSpace hc₂ T f₂ ε hε⟩

/-- Pointwise $f$-weak mean equicontinuity is invariant under replacing the pseudometric on $X$
by any topologically equivalent pseudometric. -/
theorem isFuncWeaklyMeanEquicontinuousPt_congr_metric {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (T : X → X) (f : X → ℝ) (x : X) :
    @IsFuncWeaklyMeanEquicontinuousPt X m₁ T f x ↔
      @IsFuncWeaklyMeanEquicontinuousPt X m₂ T f x := by
  have haux : ∀ (a b : PseudoMetricSpace X),
      a.toUniformSpace.toTopologicalSpace = b.toUniformSpace.toTopologicalSpace →
      @IsFuncWeaklyMeanEquicontinuousPt X a T f x →
      @IsFuncWeaklyMeanEquicontinuousPt X b T f x := fun a b hab ha ↦
    (@isFuncWeaklyMeanEquicontinuousPt_iff X b).mpr fun ε hε ↦ by
      rw [@isFuncWeaklyMeanEquicontinuousPt_iff X a] at ha
      obtain ⟨δ₁, hδ₁, hb₁⟩ := ha ε hε
      have hnhds : @Metric.ball X a x δ₁ ∈ @nhds X b.toUniformSpace.toTopologicalSpace x := by
        rw [← hab]; exact @Metric.ball_mem_nhds X a x δ₁ hδ₁
      obtain ⟨δ₂, hδ₂, hsub⟩ := (@Metric.mem_nhds_iff X b _ _).mp hnhds
      exact ⟨δ₂, hδ₂, fun y hy ↦ hb₁ y (hsub hy)⟩
  exact ⟨haux m₁ m₂ htop, haux m₂ m₁ htop.symm⟩

/-- The set $E^f$ of $f$-weak mean equicontinuity points is invariant under replacing the
pseudometric on $X$ by any topologically equivalent pseudometric. -/
theorem funcWeakMeanEquicontinuousSet_congr_metric {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (T : X → X) (f : X → ℝ) :
    @funcWeakMeanEquicontinuousSet X m₁ T f = @funcWeakMeanEquicontinuousSet X m₂ T f := by
  ext x
  rw [@mem_funcWeakMeanEquicontinuousSet_iff X m₁, @mem_funcWeakMeanEquicontinuousSet_iff X m₂]
  exact isFuncWeaklyMeanEquicontinuousPt_congr_metric m₁ m₂ htop T f x

/-- $f$-weak mean equicontinuity is invariant under replacing the pseudometric on $X$ by any
topologically equivalent pseudometric. -/
theorem isFuncWeaklyMeanEquicontinuous_congr_metric {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (T : X → X) (f : X → ℝ) :
    @IsFuncWeaklyMeanEquicontinuous X m₁ T f ↔ @IsFuncWeaklyMeanEquicontinuous X m₂ T f := by
  rw [@isFuncWeaklyMeanEquicontinuous_iff X m₁, @isFuncWeaklyMeanEquicontinuous_iff X m₂]
  exact forall_congr' fun x ↦ isFuncWeaklyMeanEquicontinuousPt_congr_metric m₁ m₂ htop T f x

/-- $f$-strong mean sensitivity is invariant under replacing the pseudometric on $X$ by any
topologically equivalent pseudometric. -/
theorem isFuncStrongMeanSensitive_congr_metric {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (T : X → X) (f : X → ℝ) :
    @IsFuncStrongMeanSensitive X m₁.toUniformSpace.toTopologicalSpace T f ↔
      @IsFuncStrongMeanSensitive X m₂.toUniformSpace.toTopologicalSpace T f := by
  rw [htop]

end Remark8_6

/-! ### Lemma 8.8, clean equicontinuity loci, and `ZMod 2` erratum counterexample -/
section Lemma8_8AndErrata

private lemma isOpen_ballPairSet {X : Type*} [PseudoMetricSpace X] (P : X → X → Prop) :
    IsOpen {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, P y z} :=
  Metric.isOpen_iff.mpr fun x ⟨δ, hδ, h⟩ ↦ ⟨δ / 2, half_pos hδ, fun w hw ↦
    ⟨δ / 2, half_pos hδ, fun y hy z hz ↦ by
      rw [Metric.mem_ball] at hy hz hw; exact h y ((dist_triangle y w x).trans_lt (by linarith))
        z ((dist_triangle z w x).trans_lt (by linarith))⟩⟩

private lemma preimage_ballPairSet_subset {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) {P : X → X → Prop} (hinv : ∀ y z, P (T y) (T z) → P y z) :
    T ⁻¹' {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, P y z} ⊆
      {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, P y z} := by
  rintro x ⟨η, hη, hb⟩; obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hT.continuousAt η hη
  exact ⟨δ, hδ, fun y hy z hz ↦ hinv y z (hb _ (hc hy) _ (hc hz))⟩

private lemma permInf_shift_pair {X : Type*} (P : X → X → Prop) (n : ℕ)
    (c : Equiv.Perm (Fin n)) (E : Finset (Fin n)) (hE : E.card ≤ 1) {u₁ u₂ v₁ v₂ : Fin n → X}
    (h1 : ∀ i ∉ E, u₁ i = v₁ (c i)) (h2 : ∀ i ∉ E, u₂ i = v₂ (c i)) :
    permCardInf n P u₁ u₂ ≤ permCardInf n P v₁ v₂ + 2 := by
  classical
  let F (a b : Fin n → X) (σ : Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun i : Fin n ↦ P (a i) (b (σ i))
  obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun τ ↦ (F v₁ v₂ τ).card)
  let σ : Equiv.Perm (Fin n) := c.trans (τ.trans c⁻¹)
  have hsub : F u₁ u₂ σ ⊆ (F v₁ v₂ τ).map c⁻¹.toEmbedding ∪ (E ∪ E.map σ⁻¹.toEmbedding) :=
    fun i hi ↦ if hiE : i ∈ E then Finset.mem_union_right _ (Finset.mem_union_left _ hiE)
    else if hσE : σ i ∈ E then Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, hσE, by simp⟩))
    else Finset.mem_union_left _ (Finset.mem_map.mpr ⟨c i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      show P (v₁ (c i)) (v₂ (τ (c i))) by
        rw [← h1 i hiE, show τ (c i) = c (σ i) by simp [σ], ← h2 (σ i) hσE]
        exact (Finset.mem_filter.mp hi).2⟩, by simp⟩)
  have := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (add_le_add le_rfl (Finset.card_union_le _ _))
  simp only [Finset.card_map] at this; rw [permCardInf, permCardInf, hτ]
  exact (Finset.inf'_le _ (Finset.mem_univ σ)).trans (by change (F u₁ u₂ σ).card ≤ _; omega)

private lemma permInf_shift_both {X : Type*} (P : X → X → Prop) (T : X → X) (n : ℕ) (y z : X) :
    permCardInf n P (fun i ↦ T^[i.1 + 1] (T y)) (fun i ↦ T^[i.1 + 1] (T z)) ≤
      permCardInf n P (fun i ↦ T^[i.1 + 1] y) (fun i ↦ T^[i.1 + 1] z) + 2 ∧
    permCardInf n P (fun i ↦ T^[i.1 + 1] y) (fun i ↦ T^[i.1 + 1] z) ≤
      permCardInf n P (fun i ↦ T^[i.1 + 1] (T y)) (fun i ↦ T^[i.1 + 1] (T z)) + 2 := by
  classical
  rcases le_or_gt n 2 with hn | hn
  · constructor <;> exact (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans
      (((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)).trans (by omega))
  · let _ : NeZero n := ⟨by omega⟩; let c : Equiv.Perm (Fin n) := Equiv.addRight (1 : Fin n)
    let E : Finset (Fin n) := {⟨n - 1, Nat.sub_lt (by omega) one_pos⟩}
    have hstep : ∀ x : X, ∀ i ∉ E, T^[i.1 + 1] (T x) = T^[(c i).1 + 1] x := fun x i hi ↦ by
      have hne : i.1 ≠ n - 1 := fun h ↦ hi (Finset.mem_singleton.mpr (Fin.ext h)); have := i.2
      rw [show (c i).1 = i.1 + 1 by simp [c, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)], ← Function.iterate_succ_apply]
    have hinv : ∀ x : X, ∀ j ∉ E.map c.toEmbedding, T^[j.1 + 1] x = T^[(c⁻¹ j).1 + 1] (T x) :=
      fun x j hj ↦ by simpa using
        (hstep x (c⁻¹ j) fun h ↦ hj (Finset.mem_map.mpr ⟨_, h, by simp⟩)).symm
    exact ⟨permInf_shift_pair P n c E (by simp [E]) (hstep y) (hstep z),
      permInf_shift_pair P n c⁻¹ (E.map c.toEmbedding) (by simp [E]) (hinv y) (hinv z)⟩

private lemma nat_div_add_two_le {a b n : ℕ} (h : a ≤ b + 2) :
    (a : ℝ) / n ≤ (b : ℝ) / n + (2 : ℝ) / n := by
  rcases Nat.eq_zero_or_pos n with rfl | _ <;> [simp; rw [← add_div]]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)

private lemma tendsto_two_div_nat : Tendsto (fun n : ℕ ↦ (2 : ℝ) / n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma liminf_div_shift_le {a b : ℕ → ℕ} (hb : ∀ n, b n ≤ n) (hstep : ∀ n, a n ≤ b n + 2) :
    liminf (fun n : ℕ ↦ (a n : ℝ) / n) atTop ≤ liminf (fun n : ℕ ↦ (b n : ℝ) / n) atTop := by
  have hv : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (b n : ℝ) / n) := isBoundedUnder_of
    ⟨1, fun n ↦ by rcases Nat.eq_zero_or_pos n with rfl | hn <;> [simp; exact (div_le_one
      (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (hb n))]⟩
  exact ((liminf_le_liminf (Eventually.of_forall fun n ↦ (nat_div_add_two_le
    (hstep n)).trans_eq (add_comm _ _)) (isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩)
    (isCoboundedUnder_ge_add tendsto_two_div_nat.isBoundedUnder_le hv.isCoboundedUnder_ge)).trans
    (liminf_add_le tendsto_two_div_nat.isBoundedUnder_ge tendsto_two_div_nat.isBoundedUnder_le
      (isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩) hv.isCoboundedUnder_ge)).trans_eq
    (by rw [tendsto_two_div_nat.limsup_eq, zero_add])

private lemma limsup_funcPermExceed_shift_le {X : Type*} (T : X → X) (f : X → ℝ) (ε : ℝ)
    (y z : X) : limsup (fun n : ℕ ↦ (funcPermExceedCount T f n ε y z : ℝ) / n) atTop ≤
      limsup (fun n : ℕ ↦ (funcPermExceedCount T f n ε (T y) (T z) : ℝ) / n) atTop :=
  let bd := exceedDiv_bd T f ε (T y) (T z)
  ((limsup_le_limsup (Eventually.of_forall fun n ↦ nat_div_add_two_le (by
    simpa only [funcPermExceedCount_eq_permCardInf] using
      (permInf_shift_both (fun a b ↦ ε < |f a - f b|) T n y z).2))
    (exceedDiv_bd T f ε y z).2.2 (isBoundedUnder_le_add bd.1
      tendsto_two_div_nat.isBoundedUnder_le)).trans (limsup_add_le bd.2.1 bd.1
    tendsto_two_div_nat.isCoboundedUnder_le tendsto_two_div_nat.isBoundedUnder_le)).trans_eq
    (by rw [tendsto_two_div_nat.limsup_eq, add_zero])

/-- Lemma 8.8(1): the literal $\varepsilon$-locus $E_\varepsilon^f$ is open in $X$. -/
theorem isOpen_funcWeakMeanEquicontinuousSetEps {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) (ε : ℝ) : IsOpen (funcWeakMeanEquicontinuousSetEps T f ε) :=
  funcWeakMeanEquicontinuousSetEps_def T f ε ▸ isOpen_ballPairSet _

/-- Lemma 8.8(1): $E_\varepsilon^f$ is inversely invariant under a continuous map $T$. -/
theorem preimage_funcWeakMeanEquicontinuousSetEps_subset {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : Continuous T) (f : X → ℝ) (ε : ℝ) :
    T ⁻¹' funcWeakMeanEquicontinuousSetEps T f ε ⊆ funcWeakMeanEquicontinuousSetEps T f ε :=
  funcWeakMeanEquicontinuousSetEps_def T f ε ▸ preimage_ballPairSet_subset hT fun y z h ↦
    h.trans (liminf_div_shift_le (fun n ↦ (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans
      (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _))
      fun n ↦ (permInf_shift_both (fun a b ↦ |f a - f b| ≤ ε) T n y z).1)

/-- Clean $d_f$-ball $\varepsilon$-equicontinuity locus. -/
def funcEpsSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) (ε : ℝ) : Set X :=
  {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, upperFuncWeakMeanDist T f y z < ε}

/-- Definitional unfolding of `funcEpsSet`. -/
lemma funcEpsSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) (ε : ℝ) :
    funcEpsSet T f ε = {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
      upperFuncWeakMeanDist T f y z < ε} := by rfl

/-- Membership characterization of `funcEpsSet`. -/
@[simp]
lemma mem_funcEpsSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {f : X → ℝ} {ε : ℝ}
    {x : X} : x ∈ funcEpsSet T f ε ↔ ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
      upperFuncWeakMeanDist T f y z < ε := by rfl

/-- The $d_f$-ball locus `funcEpsSet T f ε` is open. -/
theorem isOpen_funcEpsSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ)
    (ε : ℝ) : IsOpen (funcEpsSet T f ε) := funcEpsSet_def T f ε ▸ isOpen_ballPairSet _

/-- On a compact space, `funcEpsSet T f ε` is inversely invariant under continuous $T$. -/
theorem preimage_funcEpsSet_subset {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (f : C(X, ℝ)) (ε : ℝ) :
    T ⁻¹' funcEpsSet T f ε ⊆ funcEpsSet T f ε :=
  funcEpsSet_def T f ε ▸ preimage_ballPairSet_subset hT fun y z h ↦ by
    rwa [show T y = T^[1] y from rfl, show T z = T^[1] z from rfl,
      upperFuncWeakMeanDist_iterate] at h

private lemma ballPt_iff_forall_ballPair {X : Type*} [PseudoMetricSpace X] (P : ℝ → X → X → Prop)
    (hmono : ∀ {a b y z}, a ≤ b → P a y z → P b y z) (hsym : ∀ {a y z}, P a y z → P a z y)
    (htri : ∀ {a y x z}, P (a / 2) y x → P (a / 2) x z → P a y z) (x : X) :
    (∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, P ε x y) ↔
      ∀ m : ℕ, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, P (1 / (m + 1 : ℝ)) y z :=
  ⟨fun hx m ↦ let ⟨δ, hδ, hb⟩ := hx _ (by positivity : 0 < (1 : ℝ) / (m + 1 : ℝ) / 2)
      ⟨δ, hδ, fun y hy z hz ↦ htri (hsym (hb y hy)) (hb z hz)⟩,
    fun hx ε hε ↦ let ⟨m, hm⟩ := exists_nat_one_div_lt hε; let ⟨δ, hδ, hb⟩ := hx m
      ⟨δ, hδ, fun y hy ↦ hmono hm.le (hb x (Metric.mem_ball_self hδ) y hy)⟩⟩

/-- Characterization $E^f = \bigcap_m \mathrm{funcEpsSet}(T, f, \frac{1}{m + 1})$. -/
theorem funcWeakMeanEquicontinuousSet_eq_iInter {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) :
    funcWeakMeanEquicontinuousSet T f = ⋂ m : ℕ, funcEpsSet T f (1 / (m + 1 : ℝ)) := by
  ext x; simp only [mem_funcWeakMeanEquicontinuousSet_iff, isFuncWeaklyMeanEquicontinuousPt_iff,
    Set.mem_iInter, mem_funcEpsSet_iff]
  exact ballPt_iff_forall_ballPair (fun ε y z ↦ upperFuncWeakMeanDist T f y z < ε)
    (fun hle h ↦ h.trans_le hle) (fun h ↦ by rwa [upperFuncWeakMeanDist_comm])
    (fun h1 h2 ↦ (upperFuncWeakMeanDist_triangle T f _ _ _).trans_lt (by linarith)) x

/-- Lemma 8.8(2): $E^f$ is inversely invariant under continuous $T$ on a compact space. -/
theorem preimage_funcWeakMeanEquicontinuousSet_subset {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (f : C(X, ℝ)) :
    T ⁻¹' funcWeakMeanEquicontinuousSet T f ⊆ funcWeakMeanEquicontinuousSet T f := by
  rw [funcWeakMeanEquicontinuousSet_eq_iInter, Set.preimage_iInter]
  exact Set.iInter_mono fun m ↦ preimage_funcEpsSet_subset hT f _

/-- The set $E^f$ of $f$-weakly mean equicontinuity points is a $G_\delta$ subset of $X$. -/
theorem isGδ_funcWeakMeanEquicontinuousSet {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) : IsGδ (funcWeakMeanEquicontinuousSet T f) :=
  (funcWeakMeanEquicontinuousSet_eq_iInter T f).symm ▸
    IsGδ.iInter_of_isOpen fun m ↦ isOpen_funcEpsSet T f (1 / (m + 1 : ℝ))

/-- Repaired $\sup_{\sigma \in S_n} \#\{\le \varepsilon\}$ locus for Definition 8.7. -/
def funcSupCountEpsSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) (ε : ℝ) :
    Set X := {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, 1 - ε ≤ liminf
  (fun n : ℕ ↦ (((Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty (fun σ ↦
    (@Finset.filter (Fin n) (fun i ↦ |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)| ≤ ε)
      (Classical.decPred _) Finset.univ).card) : ℕ) : ℝ) / (n : ℝ)) atTop}

/-- Definitional unfolding of `funcSupCountEpsSet`. -/
lemma funcSupCountEpsSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) (ε : ℝ) :
    funcSupCountEpsSet T f ε = {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
      1 - ε ≤ liminf (fun n : ℕ ↦ (((Finset.univ : Finset (Equiv.Perm (Fin n))).sup'
        Finset.univ_nonempty (fun σ ↦ (@Finset.filter (Fin n) (fun i ↦
          |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)| ≤ ε)
          (Classical.decPred _) Finset.univ).card) : ℕ) : ℝ) / (n : ℝ)) atTop} := by rfl

/-- Membership characterization of `funcSupCountEpsSet`. -/
@[simp]
lemma mem_funcSupCountEpsSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {f : X → ℝ}
    {ε : ℝ} {x : X} : x ∈ funcSupCountEpsSet T f ε ↔ ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
      ∀ z ∈ Metric.ball x δ, 1 - ε ≤ liminf (fun n : ℕ ↦ (((Finset.univ :
        Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty (fun σ ↦ (@Finset.filter (Fin n)
          (fun i ↦ |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)| ≤ ε)
          (Classical.decPred _) Finset.univ).card) : ℕ) : ℝ) / (n : ℝ)) atTop := by rfl

private lemma funcSupCount_add_funcPermExceedCount {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ)
    (ε : ℝ) (y z : X) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty (fun σ ↦
      (@Finset.filter (Fin n) (fun i ↦ |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)| ≤ ε)
        (Classical.decPred _) Finset.univ).card) + funcPermExceedCount T f n ε y z = n := by
  classical
  let s1 (σ : Equiv.Perm (Fin n)) :=
    (Finset.univ.filter fun i : Fin n ↦ |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)| ≤ ε).card
  let s2 (σ : Equiv.Perm (Fin n)) :=
    (Finset.univ.filter fun i : Fin n ↦ ε < |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)|).card
  have hcomp : ∀ σ, s1 σ + s2 σ = n := fun σ ↦ by
    simpa only [not_le, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (fun i : Fin n ↦
        |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)| ≤ ε) (s := Finset.univ)
  obtain ⟨σ₁, _, hσ₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s1
  obtain ⟨σ₂, _, hσ₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s2
  rw [funcPermExceedCount_def]; change Finset.univ.sup' _ s1 + Finset.univ.inf' _ s2 = n
  rw [hσ₁, hσ₂]; have := hσ₁ ▸ Finset.le_sup' s1 (Finset.mem_univ σ₂)
  have := hσ₂ ▸ Finset.inf'_le s2 (Finset.mem_univ σ₁); have := hcomp σ₁; have := hcomp σ₂; omega

/-- Equivalence relating `funcSupCountEpsSet` to `limsup (funcPermExceedCount / n) ≤ ε`. -/
theorem mem_funcSupCountEpsSet_iff_limsup {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} {ε : ℝ} {x : X} :
    x ∈ funcSupCountEpsSet T f ε ↔ ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
      limsup (fun n : ℕ ↦ (funcPermExceedCount T f n ε y z : ℝ) / (n : ℝ)) atTop ≤ ε := by
  rw [mem_funcSupCountEpsSet_iff]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall₂_congr fun y _ ↦
    forall₂_congr fun z _ ↦ ?_
  rw [liminf_congr ((eventually_ge_atTop 1).mono fun n hn ↦
    show _ = 1 - (funcPermExceedCount T f n ε y z : ℝ) / (n : ℝ) from by
      have hsum := congrArg (Nat.cast (R := ℝ)) (funcSupCount_add_funcPermExceedCount T f n ε y z)
      push_cast at hsum
      rw [eq_sub_iff_add_eq, ← add_div, hsum, div_self (Nat.cast_pos.mpr hn).ne']),
    liminf_const_sub atTop _ 1 (exceedDiv_bd T f ε y z).1 (exceedDiv_bd T f ε y z).2.2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The repaired $\sup_\sigma$ locus `funcSupCountEpsSet T f ε` is open. -/
theorem isOpen_funcSupCountEpsSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ)
    (ε : ℝ) : IsOpen (funcSupCountEpsSet T f ε) :=
  funcSupCountEpsSet_def T f ε ▸ isOpen_ballPairSet _

/-- The repaired $\sup_\sigma$ locus `funcSupCountEpsSet T f ε` is inversely invariant under
continuous $T$. -/
theorem preimage_funcSupCountEpsSet_subset {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (f : X → ℝ) (ε : ℝ) :
    T ⁻¹' funcSupCountEpsSet T f ε ⊆ funcSupCountEpsSet T f ε := by
  rintro x hx; obtain ⟨η, hη, hb⟩ := mem_funcSupCountEpsSet_iff_limsup.mp hx
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hT.continuousAt η hη
  exact mem_funcSupCountEpsSet_iff_limsup.mpr ⟨δ, hδ, fun y hy z hz ↦
    (limsup_funcPermExceed_shift_le T f ε y z).trans
      (hb (T y) (hc (Metric.mem_ball.mp hy)) (T z) (hc (Metric.mem_ball.mp hz)))⟩

/-- For every $\varepsilon > 0$, some `funcSupCountEpsSet T f η` lies in `funcEpsSet T f ε`. -/
theorem funcSupCountEpsSet_subset_funcEpsSet_of_pos {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, funcSupCountEpsSet T f η ⊆ funcEpsSet T f ε := by
  obtain ⟨M, hM0, hM⟩ := continuous_bound_abs_sub f
  let η : ℝ := ε / (2 * (M + 1)); have hη : 0 < η := by positivity
  refine ⟨η, hη, fun x hx ↦ let ⟨δ, hδ, hb⟩ := mem_funcSupCountEpsSet_iff_limsup.mp hx
    mem_funcEpsSet_iff.mpr ⟨δ, hδ, fun y hy z hz ↦ by
      linarith [upperFuncWeakMeanDist_le_of_limsup_exceed_le hM0 hM hη.le (hb y hy z hz),
        show M * η + η = ε / 2 by dsimp only [η]; field_simp [(by positivity : M + 1 ≠ 0)]]⟩⟩

/-- For every $\varepsilon > 0$, some `funcEpsSet T f η` lies in `funcSupCountEpsSet T f ε`. -/
theorem funcEpsSet_subset_funcSupCountEpsSet_of_pos {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, funcEpsSet T f η ⊆ funcSupCountEpsSet T f ε :=
  ⟨ε ^ 2 / 2, by positivity, fun x hx ↦ mem_funcSupCountEpsSet_iff_limsup.mpr
    (let ⟨δ, hδ, hb⟩ := mem_funcEpsSet_iff.mp hx; ⟨δ, hδ, fun y hy z hz ↦
      (lt_of_mul_lt_mul_left (((mul_limsup_exceed_le_upperFuncWeakMeanDist T f hε y z).trans_lt
        (hb y hy z hz)).trans_le (by nlinarith)) hε.le).le⟩)⟩

/-- Characterization $E^f = \bigcap_m \mathrm{funcSupCountEpsSet}(T, f, \frac{1}{m + 1})$. -/
theorem funcWeakMeanEquicontinuousSet_eq_iInter_funcSupCountEpsSet {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] (T : X → X) (f : C(X, ℝ)) :
    funcWeakMeanEquicontinuousSet T f = ⋂ m : ℕ, funcSupCountEpsSet T f (1 / (m + 1 : ℝ)) := by
  have hme : ∀ {a b : ℝ}, a ≤ b → funcEpsSet T f a ⊆ funcEpsSet T f b :=
    fun hle _ ⟨δ, hδ, hb⟩ ↦ ⟨δ, hδ, fun y hy z hz ↦ (hb y hy z hz).trans_le hle⟩
  have hms : ∀ {a b : ℝ}, a ≤ b → funcSupCountEpsSet T f a ⊆ funcSupCountEpsSet T f b :=
    fun hle _ hx ↦ let ⟨δ, hδ, hb⟩ := mem_funcSupCountEpsSet_iff_limsup.mp hx
      mem_funcSupCountEpsSet_iff_limsup.mpr ⟨δ, hδ, fun y hy z hz ↦ (limsup_le_limsup
        (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr
          (funcPermExceedCount_antitone T f n hle y z)) (Nat.cast_nonneg n))
        (exceedDiv_bd T f _ y z).2.2 (exceedDiv_bd T f _ y z).1).trans ((hb y hy z hz).trans hle)⟩
  rw [funcWeakMeanEquicontinuousSet_eq_iInter]
  refine Set.Subset.antisymm ?_ ?_ <;> intro x hx <;> rw [Set.mem_iInter] at hx ⊢ <;> intro m
  · obtain ⟨η, hη, hs⟩ := funcEpsSet_subset_funcSupCountEpsSet_of_pos T f Nat.one_div_pos_of_nat
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη; exact hs (hme hk.le (hx k))
  · obtain ⟨η, hη, hs⟩ := funcSupCountEpsSet_subset_funcEpsSet_of_pos T f Nat.one_div_pos_of_nat
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη; exact hs (hms hk.le (hx k))

private lemma add_one_zmodTwo_iterate (k : ℕ) (x : ZMod 2) :
    (fun y : ZMod 2 ↦ y + 1)^[k] x = x + (k : ZMod 2) := by
  induction k <;> simp_all [Function.iterate_succ_apply', add_assoc]

/-- Errata counterexample on `(ZMod 2, fun x ↦ x + 1)` with `Dynamics.zmodDiscreteMetricSpace 2`:
refutes both `main.tex:1515` and the literal $\inf_\sigma$ lower bound at `main.tex:1593`. -/
theorem zmodTwo_funcWeakMeanEquicontinuousSetEps_counterexample :
    let _ : MetricSpace (ZMod 2) := Dynamics.zmodDiscreteMetricSpace 2
    let T : ZMod 2 → ZMod 2 := fun x ↦ x + 1
    let f : C(ZMod 2, ℝ) := ⟨fun x ↦ if x = 0 then 0 else 1, continuous_of_discreteTopology⟩
    funcWeakMeanEquicontinuousSet T f = Set.univ ∧
      funcWeakMeanEquicontinuousSetEps T f (1 / 2) = ∅ ∧
      funcWeakMeanEquicontinuousSet T f ≠
        ⋂ (ε : ℝ) (_ : 0 < ε), funcWeakMeanEquicontinuousSetEps T f ε ∧
      IsWeaklyMeanEquicontinuous T ∧
      ∀ x y : ZMod 2, liminf (fun n : ℕ ↦
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
          (@Finset.filter (Fin n) (fun i ↦ dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) ≤ 1 / 2)
            (Classical.decPred _) Finset.univ).card) : ℕ) : ℝ) / (n : ℝ)) atTop < 1 - 1 / 2 := by
  intro _ T f; have hball : ∀ x y : ZMod 2, y ∈ Metric.ball x (1 / 2 : ℝ) → y = x := fun x y hy ↦ by
    by_contra hne; rw [Metric.mem_ball] at hy; have : dist y x = 1 := ite_eq_right hne; linarith
  have hf_univ : funcWeakMeanEquicontinuousSet T f = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    mem_funcWeakMeanEquicontinuousSet_iff.mpr <| isFuncWeaklyMeanEquicontinuousPt_iff.mpr
      fun _ _ ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by rwa [hball x y hy, upperFuncWeakMeanDist_self]⟩
  have hWME : IsWeaklyMeanEquicontinuous T := isWeaklyMeanEquicontinuous_iff.mpr fun x ↦
    isWeaklyMeanEquicontinuousPt_iff.mpr fun _ _ ↦
      ⟨1 / 2, by norm_num, fun y hy ↦ by rwa [hball x y hy, upperWeakMeanDist_self]⟩
  have heven : ∀ (m : ℕ) (x y : ZMod 2), ∃ σ : Equiv.Perm (Fin (2 * m)),
      ∀ i : Fin (2 * m), T^[i.1 + 1] x ≠ T^[(σ i).1 + 1] y := fun m x y ↦
    if hxy : x = y then ⟨⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩, fun i h ↦ by
      have h1 : (((i.1 + 1 : ℕ) : ZMod 2)) = (((Fin.rev i).1 + 1 : ℕ) : ZMod 2) := by
        simpa [hxy, T, add_one_zmodTwo_iterate] using h
      have h0 : ((2 * m + 1 : ℕ) : ZMod 2) = 0 := by
        rw [show 2 * m + 1 = i.1 + 1 + ((Fin.rev i).1 + 1) by simp [Fin.val_rev]; omega,
          Nat.cast_add, h1, CharTwo.add_self_eq_zero]
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl] at h0; simp at h0⟩
    else ⟨Equiv.refl _, fun i h ↦ hxy (by simpa [T, add_one_zmodTwo_iterate] using h)⟩
  have hdist_lim : ∀ x y : ZMod 2, liminf (fun n : ℕ ↦
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
        (@Finset.filter (Fin n) (fun i ↦ dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) ≤ 1 / 2)
          (Classical.decPred _) Finset.univ).card) : ℕ) : ℝ) / (n : ℝ)) atTop < 1 - 1 / 2 :=
    fun x y ↦ (liminf_le_of_frequently_le (a := (0 : ℝ)) (frequently_atTop.mpr fun N ↦ by
      obtain ⟨σ, hσ⟩ := heven (N + 1) x y
      refine ⟨2 * (N + 1), by omega, div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)⟩
      exact_mod_cast (Finset.inf'_le _ (Finset.mem_univ σ)).trans_eq
        (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
          have : dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) = 1 := ite_eq_right (hσ i); linarith)))
      (isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩)).trans_lt (by norm_num)
  have hf_dist : ∀ a b : ZMod 2, |f a - f b| = dist a b := fun a b ↦ by
    change |f a - f b| = if a = b then (0 : ℝ) else 1
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl <;>
        simp [f, (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)]
  have heps_empty : funcWeakMeanEquicontinuousSetEps T f (1 / 2) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨δ, hδ, hb⟩ := funcWeakMeanEquicontinuousSetEps_def T f (1 / 2) ▸ hx
      have := hb x (Metric.mem_ball_self hδ) x (Metric.mem_ball_self hδ)
      simp only [hf_dist] at this; linarith [hdist_lim x x]
  refine ⟨hf_univ, heps_empty, fun heq ↦ Set.notMem_empty _ (heps_empty ▸ Set.mem_iInter.mp
    (Set.mem_iInter.mp (heq ▸ hf_univ ▸ Set.mem_univ (0 : ZMod 2)) (1 / 2)) (by norm_num)),
    hWME, hdist_lim⟩

end Lemma8_8AndErrata

/-! ### Theorems 8.9 and 8.10: Transitive and minimal dichotomies -/
section Theorems8_9And8_10

private lemma preimage_iterate_subset_of_preimage_subset {X : Type*} {T : X → X} {S : Set X}
    (hsub : T ⁻¹' S ⊆ S) (k : ℕ) : T^[k] ⁻¹' S ⊆ S := Nat.rec (fun _ hx ↦ hx)
  (fun _ ih _ hx ↦ hsub (ih (by rwa [Set.mem_preimage, Function.iterate_succ_apply] at hx))) k

private lemma forall_of_isMinimal_residual {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {T : X → X} (hmin : Dynamics.IsMinimalMap T) {S : ℕ → Set X}
    (hopen : ∀ m, IsOpen (S m)) (hinv : ∀ m, T ⁻¹' S m ⊆ S m) {E : Set X}
    (hE : E = ⋂ m : ℕ, S m) (hres : E ∈ residual X) : ∀ x : X, x ∈ E := fun x ↦ by
  rw [hE, countable_iInter_mem] at hres; rw [hE, Set.mem_iInter]; intro m
  obtain ⟨_, hm, ⟨k, rfl⟩⟩ :=
    (hmin x).inter_open_nonempty (S m) (hopen m) (dense_of_mem_residual (hres m)).nonempty
  exact preimage_iterate_subset_of_preimage_subset (hinv m) k hm

private lemma residual_or_empty_ball {X : Type*} [MetricSpace X] {T : X → X}
    (htr : Dynamics.IsTopologicallyTransitive T) (S : ℕ → Set X) (hopen : ∀ m, IsOpen (S m))
    (hinv : ∀ m, T ⁻¹' S m ⊆ S m) : (⋂ m, S m) ∈ residual X ∨ ∃ m : ℕ, ∀ U : Set X,
      IsOpen U → U.Nonempty → ∃ x : X, ∃ δ > 0, Metric.ball x δ ⊆ U ∧ x ∉ S m :=
  by_cases (fun hall : ∀ m, (S m).Nonempty ↦ Or.inl (countable_iInter_mem.mpr fun m ↦
    residual_of_dense_open (hopen m) (dense_iff_inter_open.mpr fun U hU hUne ↦
      let ⟨k, x, hxU, hxS⟩ := (Dynamics.isTopologicallyTransitive_iff_preimage.mp htr)
        U (S m) hU hUne (hopen m) (hall m)
      ⟨x, hxU, preimage_iterate_subset_of_preimage_subset (hinv m) k hxS⟩))) fun hno ↦
    let ⟨m, hemp⟩ := not_forall.mp hno
    Or.inr ⟨m, fun _ hU ⟨x, hxU⟩ ↦ let ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU x hxU
      ⟨x, δ, hδ, hb, Set.not_nonempty_iff_eq_empty.mp hemp ▸ Set.notMem_empty x⟩⟩

/-- If $(X, T)$ is $f$-strong mean sensitive, then $E^f = \emptyset$. -/
theorem funcWeakMeanEquicontinuousSet_eq_empty_of_isFuncStrongMeanSensitive {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} {f : C(X, ℝ)}
    (hsens : IsFuncStrongMeanSensitive T f) :
    funcWeakMeanEquicontinuousSet T f = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨δ, hδ, hU⟩ := isFuncStrongMeanSensitive_iff.mp hsens
      obtain ⟨η, hη, hb⟩ := (isFuncWeaklyMeanEquicontinuousPt_iff.mp
        (mem_funcWeakMeanEquicontinuousSet_iff.mp hx)) (δ / 2) (half_pos hδ)
      obtain ⟨y, hy, z, hz, hyz⟩ := hU _ Metric.isOpen_ball ⟨x, Metric.mem_ball_self hη⟩
      exact (hyz.trans ((upperFuncWeakMeanDist_triangle T f y x z).trans_lt
        (by rw [upperFuncWeakMeanDist_comm T f y x]; linarith [hb y hy, hb z hz]))).false

/-- Exclusivity: $(X, T)$ cannot be both $f$-almost weakly mean equicontinuous and
$f$-strong mean sensitive. -/
theorem isFuncAlmostWeaklyMeanEquicontinuous_not_and_isFuncStrongMeanSensitive {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X) (f : C(X, ℝ)) :
    ¬ (IsFuncAlmostWeaklyMeanEquicontinuous T f ∧ IsFuncStrongMeanSensitive T f) :=
  fun ⟨ha, hs⟩ ↦ Set.not_nonempty_empty (dense_of_mem_residual
    (funcWeakMeanEquicontinuousSet_eq_empty_of_isFuncStrongMeanSensitive hs ▸
      isFuncAlmostWeaklyMeanEquicontinuous_iff.mp ha)).nonempty

/-- Theorem 8.9(1): every transitive system is either $f$-almost weakly mean equicontinuous or
$f$-strong mean sensitive. -/
theorem isFuncAlmostWeaklyMeanEquicontinuous_or_isFuncStrongMeanSensitive {X : Type*}
    [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htr : Dynamics.IsTopologicallyTransitive T) (f : C(X, ℝ)) :
    IsFuncAlmostWeaklyMeanEquicontinuous T f ∨ IsFuncStrongMeanSensitive T f :=
  (residual_or_empty_ball htr _ (fun _ ↦ isOpen_funcEpsSet T f _)
    (fun _ ↦ preimage_funcEpsSet_subset hT f _)).imp
    (fun h ↦ isFuncAlmostWeaklyMeanEquicontinuous_iff.mpr
      (funcWeakMeanEquicontinuousSet_eq_iInter T f ▸ h))
    (fun ⟨m, hm⟩ ↦ isFuncStrongMeanSensitive_iff.mpr ⟨1 / (m + 1 : ℝ) / 2, by positivity,
      fun U hU hUne ↦ let ⟨_, δ, hδ, hb, hnx⟩ := hm U hU hUne; by
        rw [mem_funcEpsSet_iff] at hnx; push Not at hnx; obtain ⟨y, hy, z, hz, _⟩ := hnx δ hδ
        exact ⟨y, hb hy, z, hb hz, by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := m)]⟩⟩)

private lemma not_mem_residual_singleton_none :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    ({none} : Set (Option (ℕ → Bool))) ∉ residual (Option (ℕ → Bool)) := by
  intro _ hres
  have : CompactSpace (Option (ℕ → Bool)) := optionPiBool_compact
  have heq : ({none} : Set (Option (ℕ → Bool))) = Set.univ := by
    rw [← isClosed_singleton.closure_eq, (dense_of_mem_residual hres).closure_eq]
  have hmem : (some (fun _ ↦ false) : Option (ℕ → Bool)) ∈ ({none} : Set (Option (ℕ → Bool))) :=
    heq ▸ Set.mem_univ _
  simp at hmem

private lemma optionPiBool_eq_none_of_mem_ball {y : Option (ℕ → Bool)} :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    y ∈ Metric.ball none 1 → y = none := by
  intro _ hy
  cases y with
  | none => rfl
  | some s =>
    exfalso; rw [Metric.mem_ball, optionPiBoolMetricSpace_dist, optionPiBoolDist_some_none] at hy
    linarith

private noncomputable def optionPiBoolHeadObs :
    @ContinuousMap (Option (ℕ → Bool)) ℝ
      optionPiBoolMetricSpace.toUniformSpace.toTopologicalSpace _ :=
  let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
  ⟨fun x ↦ match x with | none => 0 | some s => if s 0 then 1 else 0,
    Metric.continuous_iff.mpr fun x ε hε ↦ by
      cases x with
      | none =>
        refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
        cases y with
        | none => simpa using hε
        | some s =>
          exfalso; rw [optionPiBoolMetricSpace_dist, optionPiBoolDist_some_none] at hy
          linarith
      | some s =>
        let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
        let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
        refine ⟨min (1 / 2) ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ)), by positivity, fun y hy ↦ ?_⟩
        cases y with
        | none =>
          exfalso; rw [optionPiBoolMetricSpace_dist, optionPiBoolDist_none_some] at hy
          linarith [min_le_left (1 / 2 : ℝ) ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ))]
        | some s' =>
          have hpi : dist s' s < (2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ) := by
            rw [optionPiBoolMetricSpace_dist, optionPiBoolDist_some_some] at hy
            exact hy.trans_le (min_le_right _ _)
          have h0 : dist (s' 0) (s 0) < 1 :=
            (@PiCountable.dist_le_dist_pi_of_dist_lt ℕ _ (fun _ ↦ Bool)
              (fun _ ↦ Dynamics.boolDiscreteMetricSpace.toPseudoMetricSpace) s' s 0 hpi).trans_lt
              (by
                rw [optionPiBoolMetricSpace_dist, optionPiBoolDist_some_some] at hy
                exact hy.trans_le ((min_le_left _ _).trans (by norm_num)))
          have hs0 : s' 0 = s 0 := by
            by_contra hne; have : dist (s' 0) (s 0) = 1 := ite_eq_right hne; linarith
          simpa [hs0] using hε⟩

private lemma optionPiBoolHeadObs_some (s : ℕ → Bool) :
    optionPiBoolHeadObs (some s) = if s 0 then 1 else 0 := rfl

private lemma dist_piBool_le_pow_of_agree {s₁ s₂ : ℕ → Bool} {N : ℕ}
    (hagree : ∀ k ≤ N, s₁ k = s₂ k) :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    dist s₁ s₂ ≤ (2⁻¹ : ℝ) ^ N := by
  intro _ _
  rw [PiCountable.dist_eq_tsum]
  let g : ℕ → ℝ := fun k ↦ if k ≤ N then 0 else (2⁻¹ : ℝ) ^ k
  have hg_sum : Summable g := @Summable.of_nonneg_of_le ℕ (fun k ↦ (2⁻¹ : ℝ) ^ k) g
    (fun k ↦ by dsimp [g]; split_ifs <;> positivity)
    (fun k ↦ by dsimp [g]; split_ifs <;> [exact pow_nonneg (by norm_num) k; exact le_rfl])
    (by simpa only [one_div] using summable_geometric_two)
  have hle : ∑' k : ℕ, min ((2⁻¹ : ℝ) ^ Encodable.encode k) (dist (s₁ k) (s₂ k)) ≤
      ∑' k : ℕ, g k := (PiCountable.dist_summable s₁ s₂).tsum_le_tsum (fun k ↦ by
    dsimp [g]; split_ifs with hk
    · simp [hagree k hk]
    · exact min_le_left _ _) hg_sum
  have hzero : ∑ k ∈ Finset.range (N + 1), g k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp [g, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
  have htail : ∑' k : ℕ, g (k + (N + 1)) = (2⁻¹ : ℝ) ^ (N + 1) * ∑' k : ℕ, (2⁻¹ : ℝ) ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      have hgt : ¬(k + (N + 1) ≤ N) := by omega
      simp [g, hgt, pow_add, mul_comm]
  refine hle.trans_eq ?_
  rw [← hg_sum.sum_add_tsum_nat_add (N + 1), hzero, zero_add, htail,
    show (∑' k : ℕ, (2⁻¹ : ℝ) ^ k) = 2 from by simpa only [one_div] using tsum_geometric_two]
  ring

private lemma exists_ball_freq_funcWeakMeanStep_ge_optionPiBoolPtShift (s : ℕ → Bool)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    ∃ s' ∈ Metric.ball s ε, ∃ᶠ n in atTop, 1 ≤ n ∧
      (1 / 4 : ℝ) ≤
        funcWeakMeanStep optionPiBoolPtShift optionPiBoolHeadObs n (some s) (some s') := by
  classical
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  let N₁ := max N 1
  let cntTrue : ℕ → ℕ := fun n ↦ (Finset.univ.filter fun i : Fin n ↦ s (i.1 + 1) = true).card
  let b : Bool := if ∃ᶠ n in atTop, n ≤ 2 * cntTrue n then false else true
  let s' : ℕ → Bool := fun k ↦ if k ≤ N₁ then s k else b
  have hs'_ball : s' ∈ Metric.ball s ε := Metric.mem_ball.mpr
    ((dist_piBool_le_pow_of_agree (s₁ := s') (s₂ := s) (N := N₁)
      fun k hk ↦ by simp [s', hk]).trans_lt
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left N 1)).trans_lt hN))
  have hfreq_target : ∃ᶠ n in atTop,
      4 * N₁ ≤ n ∧ n ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ s (i.1 + 1) = !b).card := by
    have hfreq : ∃ᶠ n in atTop,
        n ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ s (i.1 + 1) = !b).card := by
      by_cases hf : ∃ᶠ n in atTop, n ≤ 2 * cntTrue n
      · have hb : b = false := by dsimp [b]; split_ifs; rfl
        simp only [hb, Bool.not_false]; exact hf
      · refine ((Filter.not_frequently.mp hf).mono fun n hn ↦ ?_).frequently
        have hlt : 2 * cntTrue n < n := Nat.lt_of_not_le hn
        have hcompl := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i ↦ s (i.1 + 1) = false)
        simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fin] at hcompl
        have hb : b = true := by dsimp [b]; split_ifs; rfl
        have hcnt : cntTrue n = (Finset.univ.filter fun i : Fin n ↦ s (i.1 + 1) = true).card := rfl
        simp only [hb, Bool.not_true]; omega
    exact (hfreq.and_eventually (eventually_ge_atTop (4 * N₁))).mono fun n ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  refine ⟨s', hs'_ball, hfreq_target.mono fun n ⟨hn4, htarget⟩ ↦ ⟨by omega, ?_⟩⟩
  rw [funcWeakMeanStep_def, permDistSum_def, le_div_iff₀ (Nat.cast_pos.mpr (by omega)),
    Finset.le_inf'_iff]
  intro σ _
  let P := Finset.univ.filter (fun i : Fin n ↦ s (i.1 + 1) = !b)
  let Q := Finset.univ.filter (fun i : Fin n ↦ s' ((σ i).1 + 1) = !b)
  have hs'_notb : (Finset.univ.filter fun j : Fin n ↦ s' (j.1 + 1) = !b).card ≤ N₁ :=
    (Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ Finset.mem_range.mpr (by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hjge; simp [s', show ¬(j.1 + 1 ≤ N₁) by omega] at hj))
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range N₁)
  have hQ_card : Q.card ≤ N₁ := (Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)).trans_le hs'_notb
  have hR_nat : n ≤ 4 * (P \ Q).card := by
    have := Finset.card_sdiff_add_card_inter P Q
    have : (P ∩ Q).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_right
    change n ≤ 2 * P.card at htarget; omega
  have hterm_one : ∀ i ∈ P \ Q,
      (1 : ℝ) ≤ |optionPiBoolHeadObs (optionPiBoolPtShift^[i.1 + 1] (some s)) -
        optionPiBoolHeadObs (optionPiBoolPtShift^[(σ i).1 + 1] (some s'))| := fun i hi ↦ by
    obtain ⟨hiP, hiQ⟩ := Finset.mem_sdiff.mp hi
    rw [optionPiBoolPtShift_iterate_some, optionPiBoolPtShift_iterate_some,
      optionPiBoolHeadObs_some, optionPiBoolHeadObs_some, boolShift_iterate, boolShift_iterate,
      zero_add, zero_add]
    have h1 : s (i.1 + 1) = !b := (Finset.mem_filter.mp hiP).2
    have h2 : s' ((σ i).1 + 1) ≠ !b := fun h ↦ hiQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    cases hs1 : s (i.1 + 1) <;> cases hs2 : s' ((σ i).1 + 1) <;> simp_all
  calc (1 / 4 : ℝ) * (n : ℝ) ≤ (1 / 4 : ℝ) * (4 * ((P \ Q).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hR_nat) (by positivity)
    _ = ∑ _ ∈ P \ Q, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ P \ Q, |optionPiBoolHeadObs (optionPiBoolPtShift^[i.1 + 1] (some s)) -
          optionPiBoolHeadObs (optionPiBoolPtShift^[(σ i).1 + 1] (some s'))| :=
        Finset.sum_le_sum hterm_one
    _ ≤ ∑ i : Fin n, |optionPiBoolHeadObs (optionPiBoolPtShift^[i.1 + 1] (some s)) -
          optionPiBoolHeadObs (optionPiBoolPtShift^[(σ i).1 + 1] (some s'))| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

private lemma optionPiBoolPtShift_funcWeakMeanEquicontinuousSet :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    funcWeakMeanEquicontinuousSet optionPiBoolPtShift optionPiBoolHeadObs = {none} := by
  intro _
  have : CompactSpace (Option (ℕ → Bool)) := optionPiBool_compact
  ext x; rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · cases x with
    | none => rfl
    | some s =>
      exfalso
      obtain ⟨δ, hδ, hball⟩ := isFuncWeaklyMeanEquicontinuousPt_iff.mp
        (mem_funcWeakMeanEquicontinuousSet_iff.mp hx) (1 / 4) (by norm_num)
      obtain ⟨s', hs', hfreq⟩ := exists_ball_freq_funcWeakMeanStep_ge_optionPiBoolPtShift s hδ
      have hup : (1 / 4 : ℝ) ≤
          upperFuncWeakMeanDist optionPiBoolPtShift optionPiBoolHeadObs (some s) (some s') :=
        upperFuncWeakMeanDist_def optionPiBoolPtShift optionPiBoolHeadObs (some s) (some s') ▸
          le_limsup_of_frequently_le (hfreq.mono fun _ h ↦ h.2)
            (isBoundedUnder_funcWeakMeanStep optionPiBoolPtShift optionPiBoolHeadObs _ _)
      have hs'_ball : some s' ∈ Metric.ball (some s) δ := by
        rw [Metric.mem_ball, optionPiBoolMetricSpace_dist, optionPiBoolDist_some_some]; exact hs'
      linarith [hball (some s') hs'_ball]
  · subst hx; rw [mem_funcWeakMeanEquicontinuousSet_iff, isFuncWeaklyMeanEquicontinuousPt_iff]
    exact fun ε hε ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      rw [optionPiBool_eq_none_of_mem_ball hy, upperFuncWeakMeanDist_self]; exact hε⟩

private lemma optionPiBoolPtShift_funcWeakEquicontinuousInMeanSet :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    funcWeakEquicontinuousInMeanSet optionPiBoolPtShift optionPiBoolHeadObs = {none} := by
  intro _
  ext x; rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · cases x with
    | none => rfl
    | some s =>
      exfalso
      obtain ⟨δ, hδ, hball⟩ := isFuncWeaklyEquicontinuousInMeanPt_iff.mp
        (mem_funcWeakEquicontinuousInMeanSet_iff.mp hx) (1 / 4) (by norm_num)
      obtain ⟨s', hs', hfreq⟩ := exists_ball_freq_funcWeakMeanStep_ge_optionPiBoolPtShift s hδ
      obtain ⟨n, hn, hge⟩ := hfreq.exists
      have hs'_ball : some s' ∈ Metric.ball (some s) δ := by
        rw [Metric.mem_ball, optionPiBoolMetricSpace_dist, optionPiBoolDist_some_some]; exact hs'
      linarith [hball (some s') hs'_ball n hn]
  · subst hx
    rw [mem_funcWeakEquicontinuousInMeanSet_iff, isFuncWeaklyEquicontinuousInMeanPt_iff]
    exact fun ε hε ↦ ⟨1, zero_lt_one, fun y hy n _ ↦ by
      rw [optionPiBool_eq_none_of_mem_ball hy, funcWeakMeanStep_self]; exact hε⟩

/-- Erratum counterexample showing Theorem 8.9(1) (`main.tex:1532`) fails under mere
point-transitivity (`main.tex:245`): on `Option (ℕ → Bool)` with `optionPiBoolMetricSpace`,
`optionPiBoolPtShift` is continuous and point-transitive and `optionPiBoolHeadObs` is continuous,
yet $E^f = \{\mathrm{none}\}$ is not residual and the system is not $f$-strong mean sensitive. -/
theorem thm8_9_part1_counterexample :
    ∃ (m : MetricSpace (Option (ℕ → Bool))) (T : Option (ℕ → Bool) → Option (ℕ → Bool)),
      let _ : MetricSpace (Option (ℕ → Bool)) := m
      ∃ f : C(Option (ℕ → Bool), ℝ),
        CompactSpace (Option (ℕ → Bool)) ∧ Continuous T ∧ Dynamics.IsPointTransitive T ∧
          funcWeakMeanEquicontinuousSet T f = {none} ∧
          ¬ IsFuncAlmostWeaklyMeanEquicontinuous T f ∧ ¬ IsFuncStrongMeanSensitive T f := by
  let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
  refine ⟨optionPiBoolMetricSpace, optionPiBoolPtShift, optionPiBoolHeadObs,
    optionPiBool_compact, optionPiBoolPtShift_continuous, optionPiBoolPtShift_isPointTransitive,
    optionPiBoolPtShift_funcWeakMeanEquicontinuousSet, ?_, ?_⟩
  · rw [isFuncAlmostWeaklyMeanEquicontinuous_iff,
      optionPiBoolPtShift_funcWeakMeanEquicontinuousSet]
    exact not_mem_residual_singleton_none
  · rw [isFuncStrongMeanSensitive_iff]; rintro ⟨δ, hδ, hU⟩
    obtain ⟨y, hy, z, hz, hlt⟩ := hU (Metric.ball none 1) Metric.isOpen_ball
      ⟨none, Metric.mem_ball_self zero_lt_one⟩
    rw [optionPiBool_eq_none_of_mem_ball hy, optionPiBool_eq_none_of_mem_ball hz,
      upperFuncWeakMeanDist_self] at hlt
    linarith

/-- Exclusivity: $(X, T)$ cannot be both $f$-weakly mean equicontinuous and
$f$-strong mean sensitive. -/
theorem isFuncWeaklyMeanEquicontinuous_not_and_isFuncStrongMeanSensitive {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X) (f : C(X, ℝ)) :
    ¬ (IsFuncWeaklyMeanEquicontinuous T f ∧ IsFuncStrongMeanSensitive T f) := fun ⟨hwme, hs⟩ ↦
  let ⟨x⟩ := ‹Nonempty X›; Set.notMem_empty _
    (funcWeakMeanEquicontinuousSet_eq_empty_of_isFuncStrongMeanSensitive hs ▸
      mem_funcWeakMeanEquicontinuousSet_iff.mpr (isFuncWeaklyMeanEquicontinuous_iff.mp hwme x))

/-- Theorem 8.9(2): every minimal system is either $f$-weakly mean equicontinuous or
$f$-strong mean sensitive. -/
theorem IsMinimalMap.isFuncWeaklyMeanEquicontinuous_or_isFuncStrongMeanSensitive {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) (f : C(X, ℝ)) :
    IsFuncWeaklyMeanEquicontinuous T f ∨ IsFuncStrongMeanSensitive T f :=
  (isFuncAlmostWeaklyMeanEquicontinuous_or_isFuncStrongMeanSensitive hT
    hmin.isTopologicallyTransitive f).imp (fun hal ↦ isFuncWeaklyMeanEquicontinuous_iff.mpr fun x ↦
      mem_funcWeakMeanEquicontinuousSet_iff.mp (forall_of_isMinimal_residual hmin
        (fun _ ↦ isOpen_funcEpsSet T f _) (fun _ ↦ preimage_funcEpsSet_subset hT f _)
        (funcWeakMeanEquicontinuousSet_eq_iInter T f)
        (isFuncAlmostWeaklyMeanEquicontinuous_iff.mp hal) x)) id

/-- Open $\varepsilon$-locus for $f$-weak equicontinuity in the mean. -/
def funcInMeanEpsSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) (ε : ℝ) : Set X :=
  {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
    ∀ n : ℕ, 1 ≤ n → funcWeakMeanStep T f n y z < ε}

/-- Definitional unfolding of `funcInMeanEpsSet`. -/
lemma funcInMeanEpsSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) (ε : ℝ) :
    funcInMeanEpsSet T f ε = {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
      ∀ n : ℕ, 1 ≤ n → funcWeakMeanStep T f n y z < ε} := by rfl

/-- Membership characterization of `funcInMeanEpsSet`. -/
@[simp]
lemma mem_funcInMeanEpsSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {f : X → ℝ}
    {ε : ℝ} {x : X} : x ∈ funcInMeanEpsSet T f ε ↔ ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
      ∀ z ∈ Metric.ball x δ, ∀ n : ℕ, 1 ≤ n → funcWeakMeanStep T f n y z < ε := by rfl

/-- The locus `funcInMeanEpsSet T f ε` is open. -/
theorem isOpen_funcInMeanEpsSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ)
    (ε : ℝ) : IsOpen (funcInMeanEpsSet T f ε) := funcInMeanEpsSet_def T f ε ▸ isOpen_ballPairSet _

private lemma funcWeakMeanStep_succ_le {X : Type*} (T : X → X) (f : X → ℝ) (m : ℕ) (y z : X) :
    (m.succ : ℝ) * funcWeakMeanStep T f m.succ y z ≤
      |f (T y) - f (T z)| + (m : ℝ) * funcWeakMeanStep T f m (T y) (T z) := by
  rw [funcWeakMeanStep_def, funcWeakMeanStep_def, permDistSum_def, permDistSum_def,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.succ_pos m)).ne']
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun σ : Equiv.Perm (Fin m) ↦ ∑ i : Fin m, |f (T^[i.1 + 1] (T y)) - f (T^[(σ i).1 + 1] (T z))|
  let σ : Equiv.Perm (Fin m.succ) := ⟨Fin.cases 0 (fun j ↦ (τ j).succ),
    Fin.cases 0 (fun j ↦ (τ.symm j).succ), fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i,
    fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i⟩
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne', hτ]
  exact (Finset.inf'_le _ (Finset.mem_univ σ)).trans_eq (by rw [Fin.sum_univ_succ]; congr 1)

/-- The locus `funcInMeanEpsSet T f ε` is inversely invariant under continuous $T$ and $f$. -/
theorem preimage_funcInMeanEpsSet_subset {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (f : C(X, ℝ)) (ε : ℝ) :
    T ⁻¹' funcInMeanEpsSet T f ε ⊆ funcInMeanEpsSet T f ε := by
  rintro x ⟨η, hη, hball⟩
  have hε : 0 < ε := by
    simpa [funcWeakMeanStep_self] using
      hball (T x) (Metric.mem_ball_self hη) (T x) (Metric.mem_ball_self hη) 1 le_rfl
  obtain ⟨δ₁, hδ₁, hT1⟩ := Metric.continuousAt_iff.mp hT.continuousAt η hη
  obtain ⟨δ₂, hδ₂, hF2⟩ :=
    Metric.continuousAt_iff.mp (f.continuous.comp hT).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy z hz n hn ↦ ?_⟩
  have hf1 : |f (T y) - f (T z)| < ε := (abs_sub_le (f (T y)) (f (T x)) (f (T z))).trans_lt <| by
    simpa only [Function.comp_apply, Real.dist_eq, abs_sub_comm (f (T z)) (f (T x))] using
      (add_lt_add (hF2 ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _)))
        (hF2 ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _)))).trans_eq (add_halves ε)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases m with _ | m; · simpa [funcWeakMeanStep_def, permDistSum_def] using hf1
  exact lt_of_mul_lt_mul_left ((funcWeakMeanStep_succ_le T f (m + 1) y z).trans_lt
    ((add_lt_add hf1 (mul_lt_mul_of_pos_left (hball (T y)
      (hT1 ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))) (T z)
      (hT1 ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))) (m + 1) (by omega))
      (by positivity : (0 : ℝ) < (m + 1 : ℕ)))).trans_eq (by push_cast; ring))) (Nat.cast_nonneg _)

/-- Characterization of `funcWeakEquicontinuousInMeanSet` as $\bigcap_m$ of `funcInMeanEpsSet`. -/
theorem funcWeakEquicontinuousInMeanSet_eq_iInter {X : Type*} [PseudoMetricSpace X]
    (T : X → X) (f : X → ℝ) :
    funcWeakEquicontinuousInMeanSet T f = ⋂ m : ℕ, funcInMeanEpsSet T f (1 / (m + 1 : ℝ)) := by
  ext x; simp only [mem_funcWeakEquicontinuousInMeanSet_iff,
    isFuncWeaklyEquicontinuousInMeanPt_iff, Set.mem_iInter, mem_funcInMeanEpsSet_iff]
  exact ballPt_iff_forall_ballPair (fun ε y z ↦ ∀ n : ℕ, 1 ≤ n → funcWeakMeanStep T f n y z < ε)
    (fun hle h n hn ↦ (h n hn).trans_le hle) (fun h n hn ↦ funcWeakMeanStep_comm T f n _ _ ▸
      h n hn) (fun h1 h2 n hn ↦ (funcWeakMeanStep_triangle T f n _ _ _).trans_lt
      (by linarith [h1 n hn, h2 n hn])) x

/-- The set of $f$-weakly equicontinuous in the mean points is a $G_\delta$ subset of $X$. -/
theorem isGδ_funcWeakEquicontinuousInMeanSet {X : Type*} [PseudoMetricSpace X]
    (T : X → X) (f : X → ℝ) : IsGδ (funcWeakEquicontinuousInMeanSet T f) :=
  (funcWeakEquicontinuousInMeanSet_eq_iInter T f).symm ▸
    IsGδ.iInter_of_isOpen fun m ↦ isOpen_funcInMeanEpsSet T f (1 / (m + 1 : ℝ))

/-- If $(X, T)$ is $f$-strong sensitive in the mean, `funcWeakEquicontinuousInMeanSet T f = ∅`. -/
theorem funcWeakEquicontinuousInMeanSet_eq_empty_of_isFuncStrongSensitiveInMean {X : Type*}
    [PseudoMetricSpace X] {T : X → X} {f : X → ℝ} (hsens : IsFuncStrongSensitiveInMean T f) :
    funcWeakEquicontinuousInMeanSet T f = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨δ, hδ, hU⟩ := isFuncStrongSensitiveInMean_iff.mp hsens
      obtain ⟨η, hη, hb⟩ := (isFuncWeaklyEquicontinuousInMeanPt_iff.mp
        (mem_funcWeakEquicontinuousInMeanSet_iff.mp hx)) (δ / 2) (half_pos hδ)
      obtain ⟨n, hn, y, hy, z, hz, hyz⟩ := hU _ Metric.isOpen_ball ⟨x, Metric.mem_ball_self hη⟩
      exact (hyz.trans ((funcWeakMeanStep_triangle T f n y x z).trans_lt
        (by rw [funcWeakMeanStep_comm T f n y x]; linarith [hb y hy n hn, hb z hz n hn]))).false

/-- Exclusivity: $(X, T)$ cannot be both $f$-almost weakly equicontinuous in the mean and
$f$-strong sensitive in the mean. -/
theorem isFuncAlmostWeaklyEquicontinuousInMean_not_and_isFuncStrongSensitiveInMean {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X) (f : C(X, ℝ)) :
    ¬ (IsFuncAlmostWeaklyEquicontinuousInMean T f ∧ IsFuncStrongSensitiveInMean T f) :=
  fun ⟨ha, hs⟩ ↦ Set.not_nonempty_empty (dense_of_mem_residual
    (funcWeakEquicontinuousInMeanSet_eq_empty_of_isFuncStrongSensitiveInMean hs ▸
      isFuncAlmostWeaklyEquicontinuousInMean_iff.mp ha)).nonempty

/-- Theorem 8.10(1): every transitive system is either $f$-almost weakly equicontinuous in the
mean or $f$-strong sensitive in the mean. -/
theorem isFuncAlmostWeaklyEquicontinuousInMean_or_isFuncStrongSensitiveInMean {X : Type*}
    [MetricSpace X] {T : X → X} (hT : Continuous T)
    (htr : Dynamics.IsTopologicallyTransitive T) (f : C(X, ℝ)) :
    IsFuncAlmostWeaklyEquicontinuousInMean T f ∨ IsFuncStrongSensitiveInMean T f :=
  (residual_or_empty_ball htr _ (fun _ ↦ isOpen_funcInMeanEpsSet T f _)
    (fun _ ↦ preimage_funcInMeanEpsSet_subset hT f _)).imp
    (fun h ↦ isFuncAlmostWeaklyEquicontinuousInMean_iff.mpr
      (funcWeakEquicontinuousInMeanSet_eq_iInter T f ▸ h))
    (fun ⟨m, hm⟩ ↦ isFuncStrongSensitiveInMean_iff.mpr ⟨1 / (m + 1 : ℝ) / 2, by positivity,
      fun U hU hUne ↦ let ⟨_, δ, hδ, hb, hnx⟩ := hm U hU hUne; by
        rw [mem_funcInMeanEpsSet_iff] at hnx; push Not at hnx
        obtain ⟨y, hy, z, hz, n, hn, _⟩ := hnx δ hδ
        exact ⟨n, hn, y, hb hy, z, hb hz, by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := m)]⟩⟩)

/-- Erratum counterexample showing Theorem 8.10(1) (`main.tex:1550`) fails under mere
point-transitivity (`main.tex:245`): `optionPiBoolPtShift` is continuous and point-transitive on
`Option (ℕ → Bool)` and `optionPiBoolHeadObs` is continuous, yet $E^{*,f} = \{\mathrm{none}\}$ is
not residual and the system is not $f$-strong sensitive in the mean. -/
theorem thm8_10_part1_counterexample :
    ∃ (m : MetricSpace (Option (ℕ → Bool))) (T : Option (ℕ → Bool) → Option (ℕ → Bool)),
      let _ : MetricSpace (Option (ℕ → Bool)) := m
      ∃ f : C(Option (ℕ → Bool), ℝ),
        CompactSpace (Option (ℕ → Bool)) ∧ Continuous T ∧ Dynamics.IsPointTransitive T ∧
          funcWeakEquicontinuousInMeanSet T f = {none} ∧
          ¬ IsFuncAlmostWeaklyEquicontinuousInMean T f ∧ ¬ IsFuncStrongSensitiveInMean T f := by
  let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
  refine ⟨optionPiBoolMetricSpace, optionPiBoolPtShift, optionPiBoolHeadObs,
    optionPiBool_compact, optionPiBoolPtShift_continuous, optionPiBoolPtShift_isPointTransitive,
    optionPiBoolPtShift_funcWeakEquicontinuousInMeanSet, ?_, ?_⟩
  · rw [isFuncAlmostWeaklyEquicontinuousInMean_iff,
      optionPiBoolPtShift_funcWeakEquicontinuousInMeanSet]
    exact not_mem_residual_singleton_none
  · rw [isFuncStrongSensitiveInMean_iff]; rintro ⟨δ, hδ, hU⟩
    obtain ⟨n, _, y, hy, z, hz, hlt⟩ := hU (Metric.ball none 1) Metric.isOpen_ball
      ⟨none, Metric.mem_ball_self zero_lt_one⟩
    rw [optionPiBool_eq_none_of_mem_ball hy, optionPiBool_eq_none_of_mem_ball hz,
      funcWeakMeanStep_self] at hlt
    linarith

/-- Exclusivity: $(X, T)$ cannot be both $f$-weakly equicontinuous in the mean and
$f$-strong sensitive in the mean. -/
theorem isFuncWeaklyEquicontinuousInMean_not_and_isFuncStrongSensitiveInMean {X : Type*}
    [PseudoMetricSpace X] [Nonempty X] (T : X → X) (f : X → ℝ) :
    ¬ (IsFuncWeaklyEquicontinuousInMean T f ∧ IsFuncStrongSensitiveInMean T f) := fun ⟨hwem, hs⟩ ↦
  let ⟨x⟩ := ‹Nonempty X›; Set.notMem_empty _
    (funcWeakEquicontinuousInMeanSet_eq_empty_of_isFuncStrongSensitiveInMean hs ▸
      mem_funcWeakEquicontinuousInMeanSet_iff.mpr (isFuncWeaklyEquicontinuousInMean_iff.mp hwem x))

/-- Theorem 8.10(2): every minimal system is either $f$-weakly equicontinuous in the mean or
$f$-strong sensitive in the mean. -/
theorem IsMinimalMap.isFuncWeaklyEquicontinuousInMean_or_isFuncStrongSensitiveInMean {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) (f : C(X, ℝ)) :
    IsFuncWeaklyEquicontinuousInMean T f ∨ IsFuncStrongSensitiveInMean T f :=
  (isFuncAlmostWeaklyEquicontinuousInMean_or_isFuncStrongSensitiveInMean hT
    hmin.isTopologicallyTransitive f).imp (fun hal ↦ isFuncWeaklyEquicontinuousInMean_iff.mpr
      fun x ↦ mem_funcWeakEquicontinuousInMeanSet_iff.mp (forall_of_isMinimal_residual hmin
        (fun _ ↦ isOpen_funcInMeanEpsSet T f _) (fun _ ↦ preimage_funcInMeanEpsSet_subset hT f _)
        (funcWeakEquicontinuousInMeanSet_eq_iInter T f)
        (isFuncAlmostWeaklyEquicontinuousInMean_iff.mp hal) x)) id

end Theorems8_9And8_10

/-! ### Theorem 8.11 and Theorem 8.12: Equivalence in minimal systems -/
section Theorem8_11And8_12

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun a ↦ ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]; exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma funcWeakMeanStep_shift_sub_le {X : Type*} (T : X → X) (f : X → ℝ) {M : ℝ}
    (hM : ∀ a b : X, |f a - f b| ≤ M) (n k : ℕ) (x y : X) : funcWeakMeanStep T f n x y ≤
      funcWeakMeanStep T f n (T^[k] x) (T^[k] y) + (2 * (k : ℝ) * M) / (n : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x y)
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [funcWeakMeanStep_zero]
  let _ : NeZero n := ⟨hn.ne'⟩; let ck := Equiv.addRight (⟨k % n, Nat.mod_lt k hn⟩ : Fin n)
  rw [funcWeakMeanStep_def, funcWeakMeanStep_def, permDistSum_def, permDistSum_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦
    ∑ i : Fin n, |f (T^[i.1 + 1] (T^[k] x)) - f (T^[(σ i).1 + 1] (T^[k] y))|
  rw [hσ]; refine (Finset.inf'_le _ (Finset.mem_univ (ck⁻¹.trans (σ.trans ck)))).trans ?_
  rw [← Fintype.sum_equiv ck (fun i ↦ |f (T^[(ck i).1 + 1] x) - f (T^[(ck (σ i)).1 + 1] y)|) _
    fun i ↦ by simp [Equiv.trans_apply]]
  have hx (a : Fin n) (ha : a.1 + k < n) (z : X) : T^[a.1 + 1] (T^[k] z) = T^[(ck a).1 + 1] z := by
    rw [show (ck a).1 = a.1 + k by simp [ck, Fin.val_add, Nat.mod_eq_of_lt (by omega : k < n),
      Nat.mod_eq_of_lt ha], ← Function.iterate_add_apply, add_assoc, add_comm 1 k, ← add_assoc]
  have hterm : ∀ i : Fin n, |f (T^[(ck i).1 + 1] x) - f (T^[(ck (σ i)).1 + 1] y)| ≤
      |f (T^[i.1 + 1] (T^[k] x)) - f (T^[(σ i).1 + 1] (T^[k] y))| +
        (if i.1 + k < n then (0 : ℝ) else M) + (if (σ i).1 + k < n then 0 else M) := fun i ↦ by
    by_cases hi : i.1 + k < n <;> by_cases hj : (σ i).1 + k < n
    · simp only [hi, ↓reduceIte, hj, add_zero, hx i hi x, hx (σ i) hj y, le_refl]
    all_goals simp only [hi, hj, ↓reduceIte, add_zero]
    all_goals exact (hM _ _).trans (le_add_of_nonneg_left (by positivity))
  have hr : (∑ i : Fin n, if i.1 + k < n then (0 : ℝ) else M) ≤ (k : ℝ) * M := by
    simpa [Finset.sum_ite] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card_of_injOn Fin.val (t := Finset.Ico (n - k) n) (fun i hi ↦
        Finset.mem_Ico.mpr ⟨(by simp only [Finset.mem_coe, Finset.mem_filter] at hi; omega),
          i.2⟩) fun _ _ _ _ h ↦ Fin.ext h).trans (by rw [Nat.card_Ico]; omega))) hM0
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact (add_le_add (add_le_add le_rfl hr) ((Fintype.sum_equiv σ _
      (fun i ↦ if i.1 + k < n then (0 : ℝ) else M) fun _ ↦ rfl).trans_le hr)).trans_eq (by ring))

/-- Theorem 8.11: on a minimal system on a nonempty compact metric space, $f$-weak mean
equicontinuity is equivalent to $f$-weak equicontinuity in the mean. -/
theorem IsMinimalMap.isFuncWeaklyMeanEquicontinuous_iff_isFuncWeaklyEquicontinuousInMean
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) (f : C(X, ℝ)) :
    IsFuncWeaklyMeanEquicontinuous T f ↔ IsFuncWeaklyEquicontinuousInMean T f := by
  constructor
  · intro hwme
    simp_rw [isFuncWeaklyEquicontinuousInMean_iff, isFuncWeaklyEquicontinuousInMeanPt_iff]
    intro x₀ ε hε
    obtain ⟨δ₁, hδ₁, hunif⟩ := isFuncWeaklyMeanEquicontinuous_uniform hwme (ε / 8) (by positivity)
    obtain ⟨z⟩ := ‹Nonempty X›; let K : Set X := Metric.closedBall z (δ₁ / 2)
    let A : ℕ → Set X := fun m ↦ K ∩ ⋂ (n : ℕ) (_ : m ≤ n), {x | funcWeakMeanStep T f n x z ≤ ε / 4}
    have hA_closed : ∀ m : ℕ, IsClosed (A m) := fun m ↦ Metric.isClosed_closedBall.inter <|
      isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ (show {x | funcWeakMeanStep T f n x z ≤ ε / 4}
        = ⋃ σ : Equiv.Perm (Fin n), {x | (∑ i : Fin n,
            |f (T^[i.1 + 1] x) - f (T^[(σ i).1 + 1] z)|) / n ≤ ε / 4} from by
          ext x; simp only [Set.mem_ofPred_eq, funcWeakMeanStep_def, permDistSum_def,
            Set.mem_iUnion]
          obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun σ :
            Equiv.Perm (Fin n) ↦ ∑ i : Fin n, |f (T^[i.1 + 1] x) - f (T^[(σ i).1 + 1] z)|
          exact ⟨fun hx ↦ ⟨σ, hσ ▸ hx⟩, fun ⟨τ, hτ⟩ ↦ (div_le_div_of_nonneg_right
            (Finset.inf'_le _ (Finset.mem_univ τ)) (Nat.cast_nonneg n)).trans hτ⟩) ▸
        isClosed_iUnion_of_finite fun σ ↦ isClosed_le ((continuous_finset_sum_real Finset.univ
          fun i _ ↦ ((f.continuous.comp (hT.iterate _)).sub continuous_const).abs).div_const _)
          continuous_const
    obtain ⟨m₁, ⟨u₀, hu₀⟩⟩ : ∃ m₁ : ℕ, (interior (A m₁)).Nonempty := by
      by_contra hno; push Not at hno
      have hsub := interior_mono (Metric.ball_subset_closedBall.trans (show K ⊆ ⋃ m : ℕ, A m from
        fun x hx ↦ let ⟨m, hm⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
          (upperFuncWeakMeanDist_def T f x z ▸ (hunif x z ((Metric.mem_closedBall.mp hx).trans_lt
            (half_lt_self hδ₁))).trans (by linarith)) (isBoundedUnder_funcWeakMeanStep T f x z))
        Set.mem_iUnion.mpr ⟨m, hx, Set.mem_iInter₂.mpr fun n hn ↦ (hm n hn).le⟩))
      rw [Metric.isOpen_ball.interior_eq, interior_iUnion_of_isClosed hA_closed
        fun m ↦ (hA_closed m).isNowhereDense_iff.mpr (hno m)] at hsub
      exact absurd (hsub (Metric.mem_ball_self (half_pos hδ₁))) (Set.notMem_empty _)
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun k : ℕ ↦ T^[k] ⁻¹' interior (A m₁))
      (fun k ↦ isOpen_interior.preimage (hT.iterate k)) fun x _ ↦ by
        obtain ⟨_, hkU, ⟨k, rfl⟩⟩ := (hmin x).inter_open_nonempty _ isOpen_interior ⟨u₀, hu₀⟩
        exact Set.mem_iUnion.mpr ⟨k, hkU⟩
    let m₂ : ℕ := F.sup id + 1
    obtain ⟨δ₂, hδ₂, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun k : Fin m₂ ↦ isOpen_interior.preimage (hT.iterate k.1)) fun x hx ↦
        let ⟨k, hkF, hkx⟩ := Set.mem_iUnion₂.mp (hF hx)
        Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le (Finset.le_sup (f := id) hkF)⟩, hkx⟩
    obtain ⟨M, hM0, hM⟩ := continuous_bound_abs_sub f
    let m : ℕ := max m₁ (Nat.ceil (8 * (m₂ : ℝ) * M / ε) + 1)
    choose η_fn hη_pos hη_dist using fun i : ℕ ↦ Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (f.continuous.comp (hT.iterate i)))
      (ε / 4) (by positivity)
    have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    let δ := min δ₂ ((Finset.range (m + 1)).inf' hne η_fn)
    refine ⟨δ, lt_min hδ₂ ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hη_pos i), fun y hy n hn ↦ ?_⟩
    have hyx : dist x₀ y < δ := by rwa [Metric.mem_ball, dist_comm] at hy
    rcases le_or_gt n m with hnm | hmn
    · rw [funcWeakMeanStep_def, permDistSum_def, div_lt_iff₀ (Nat.cast_pos.mpr hn)]
      refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans_lt
        ((Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦
          (Real.dist_eq _ _).symm ▸ hη_dist (i.1 + 1) ((hyx.trans_le (min_le_right _ _)).trans_le
            (Finset.inf'_le _ (Finset.mem_range.mpr (by omega))))).trans_le
          (by simpa [mul_comm] using (mul_lt_mul_of_pos_right (by linarith : ε / 4 < ε)
            (Nat.cast_pos.mpr hn)).le))
    · obtain ⟨k, hk⟩ := hleb x₀ (Set.mem_univ x₀)
      have hm1 : m₁ ≤ n := (le_max_left m₁ _).trans hmn.le
      have hTk : funcWeakMeanStep T f n (T^[k.1] x₀) (T^[k.1] y) ≤ ε / 2 :=
        (funcWeakMeanStep_triangle T f n _ z _).trans (by
          rw [funcWeakMeanStep_comm T f n z (T^[k.1] y)]; linarith [Set.mem_ofPred_eq.mp
              (Set.mem_iInter₂.mp (interior_subset (hk (Metric.mem_ball_self hδ₂))).2 n hm1),
            Set.mem_ofPred_eq.mp (Set.mem_iInter₂.mp (interior_subset (hk (Metric.mem_ball.mpr
              (by rw [dist_comm]; exact hyx.trans_le (min_le_left _ _))))).2 n hm1)])
      have htail : (2 * (k.1 : ℝ) * M) / (n : ℝ) < ε / 4 := by
        rcases eq_or_lt_of_le hM0 with rfl | hMp; · simp [hε]
        have : 8 * (m₂ : ℝ) * M < ε * n := ((div_lt_iff₀ hε).mp (lt_of_le_of_lt (Nat.le_ceil _)
          (by exact_mod_cast (le_max_right m₁ _).trans hmn.le))).trans_eq (mul_comm _ _)
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]; nlinarith [Nat.cast_lt (α := ℝ).mpr k.2, hMp]
      linarith [funcWeakMeanStep_shift_sub_le T f hM n k.1 x₀ y]
  · intro hwem; simp_rw [isFuncWeaklyMeanEquicontinuous_iff, isFuncWeaklyMeanEquicontinuousPt_iff]
    simp_rw [isFuncWeaklyEquicontinuousInMean_iff, isFuncWeaklyEquicontinuousInMeanPt_iff] at hwem
    intro x ε hε; obtain ⟨δ, hδ, hball⟩ := hwem x (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun y hy ↦ upperFuncWeakMeanDist_def T f x y ▸ (limsup_le_of_le
      (isCoboundedUnder_le_funcWeakMeanStep T f x y) ((eventually_ge_atTop 1).mono fun n hn ↦
        (hball y hy n hn).le)).trans_lt (half_lt_self hε)⟩

/-- Theorem 8.12: on a minimal system on a nonempty compact metric space, $f$-strong mean
sensitivity is equivalent to $f$-strong sensitivity in the mean. -/
theorem IsMinimalMap.isFuncStrongMeanSensitive_iff_isFuncStrongSensitiveInMean {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) (f : C(X, ℝ)) :
    IsFuncStrongMeanSensitive T f ↔ IsFuncStrongSensitiveInMean T f := by
  have := IsMinimalMap.isFuncWeaklyMeanEquicontinuous_iff_isFuncWeaklyEquicontinuousInMean hT hmin f
  have := IsMinimalMap.isFuncWeaklyMeanEquicontinuous_or_isFuncStrongMeanSensitive hT hmin f
  have := IsMinimalMap.isFuncWeaklyEquicontinuousInMean_or_isFuncStrongSensitiveInMean hT hmin f
  have := isFuncWeaklyMeanEquicontinuous_not_and_isFuncStrongMeanSensitive T f
  have := isFuncWeaklyEquicontinuousInMean_not_and_isFuncStrongSensitiveInMean T f; tauto

end Theorem8_11And8_12

/-! ### Theorem 8.13: Weak mean equicontinuity implies $f$-weak mean equicontinuity for all $f$ -/
section Theorem8_13

/-- Theorem 8.13: if $(X, T)$ is weakly mean equicontinuous on a compact pseudometric space,
then it is $f$-weakly mean equicontinuous for every $f \in C(X, \mathbb{R})$. -/
theorem IsWeaklyMeanEquicontinuous.isFuncWeaklyMeanEquicontinuous {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X}
    (hwme : IsWeaklyMeanEquicontinuous T) (f : C(X, ℝ)) : IsFuncWeaklyMeanEquicontinuous T f := by
  simp_rw [isFuncWeaklyMeanEquicontinuous_iff, isFuncWeaklyMeanEquicontinuousPt_iff]
  intro x ε hε; obtain ⟨M, hM0, hM⟩ := continuous_bound_abs_sub f
  obtain ⟨δ', hδ', hf_unif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  let η : ℝ := δ' / 2; have hη : 0 < η := half_pos hδ'
  let C : ℝ := M / η; have hC0 : 0 ≤ C := div_nonneg hM0 hη.le; let r : ℝ := (ε / 2) / (C + 1)
  obtain ⟨δ, hδ, hball⟩ := (isWeaklyMeanEquicontinuousPt_iff.mp
    (isWeaklyMeanEquicontinuous_iff.mp hwme x)) r (by positivity)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hup : upperFuncWeakMeanDist T f x y ≤ C * upperWeakMeanDist T x y + ε / 2 :=
    upperFuncWeakMeanDist_def T f x y ▸ upperWeakMeanDist_def T x y ▸ (limsup_le_limsup
      (Eventually.of_forall fun n ↦ by
        linarith [permExceedCount_eq_permCardInf T n η x y ▸ funcWeakMeanStep_le_permCardInf T f
          (fun a b ↦ η < dist a b) hM (fun _ _ hab ↦ (Real.dist_eq _ _).symm ▸
            (hf_unif ((not_lt.mp hab).trans_lt (half_lt_self hδ'))).le)
          (half_pos hε).le n x y, (mul_le_mul_of_nonneg_left ((le_div_iff₀' hη).mpr
            (permExceedCount_mul_le_weakMeanStep T n hη.le x y)) hM0).trans_eq
            (by dsimp only [C]; ring :
              M * (weakMeanStep T n x y / η) = C * weakMeanStep T n x y)])
        (isCoboundedUnder_le_funcWeakMeanStep T f x y)
      (isBoundedUnder_of ⟨C * Metric.diam (Set.univ : Set X) + ε / 2, fun n ↦ add_le_add
        (mul_le_mul_of_nonneg_left (weakMeanStep_le_diam T n x y) hC0) le_rfl⟩)).trans
      (limsup_mul_add_le hC0 (ε / 2) (isBoundedUnder_ge_weakMeanStep T x y)
        (isBoundedUnder_weakMeanStep T x y))
  linarith [mul_le_mul_of_nonneg_left (hball y hy).le hC0,
    mul_lt_mul_of_pos_right (by linarith : C < C + 1) (by positivity : 0 < r),
    show (C + 1) * r = ε / 2 from mul_div_cancel₀ _ (by positivity)]

/-- Theorem 8.13 ($C(X) = C_{me}$): for a weakly mean equicontinuous system on a compact
pseudometric space, `weakMeanEquicontinuousFuncs T = Set.univ`. -/
theorem IsWeaklyMeanEquicontinuous.weakMeanEquicontinuousFuncs_eq_univ {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (hwme : IsWeaklyMeanEquicontinuous T) :
    weakMeanEquicontinuousFuncs T = Set.univ := Set.eq_univ_iff_forall.mpr fun f ↦
  mem_weakMeanEquicontinuousFuncs_iff.mpr (hwme.isFuncWeaklyMeanEquicontinuous f)

end Theorem8_13

end Papers.arxiv_2401_09741
