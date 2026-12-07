module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Voracek, Tomas Werner, "Convergence
   of Some Convex Message Passing Algorithms to a Fixed Point", arXiv:2403.07004 (v2),
   https://arxiv.org/abs/2403.07004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2403_07004.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence of Coordinate Descent on Pointwise Maxima of Affine Functions

Formalization of Section 2 and Section 2.1 of Voracek and Werner (`arXiv:2403.07004v2`):
existence, uniqueness, and closed-form characterization of the coordinate update for
$g_j(x) = \max_{i : a_{ij} \neq 0} (Ax + b)_i$, monotonicity of $f(x)$, the lexicographic
exponential energy $E_{1 + C/c}(Ax + b)$ and its per-step decrease (Lemma `lem:energy_2` and
Proposition `prop:energy_decrease`), $\mathcal{O}(1/\varepsilon)$ termination and iterate
convergence of Algorithm 1 (Theorem `thm:main_aff`; see
`Papers/arxiv_2403_07004/Section2Examples.lean` for the Section 2 examples and remarks).

## Main declarations

- `Papers.arxiv_2403_07004.existsUnique_coordFixedPointAt`: existence and uniqueness of the
  coordinate minimizer balancing negative- and positive-slope maxima under `SignConsistent A`.
- `Papers.arxiv_2403_07004.coordMin_spec`, `coordMin_eq_of_isCoordFixedPointAt`,
  `coordMin_eq_half_sub_of_unit_slopes`: characterization and $\{-1, 0, 1\}$ closed form.
- `Papers.arxiv_2403_07004.activeMaxAffineObj_coordStep_le`, `activeMaxAffineObj_coordStep_lt`,
  `maxAffineObj_coordStep_le`, `maxAffineObj_coordSweep_le`,
  `maxAffineObj_coordDescentIter_antitone`: surrogate and objective monotonicity.
- `Papers.arxiv_2403_07004.lexExpEnergy_eq_sort`, `exists_sort_perm_argmax`,
  `lexExpEnergy_sub_ge_of_step`: sorting formula and Lemma `lem:energy_2`.
- `Papers.arxiv_2403_07004.lexExpEnergy_coordStep_sub`, `lexExpEnergy_coordSweep_sub`:
  Proposition `prop:energy_decrease` per inner step and per outer sweep.
- `Papers.arxiv_2403_07004.firstStopStep`,
  `maxAffine_coordDescent_terminates_O_inv_eps`, `maxAffine_coordDescent_isBigO`,
  `maxAffine_coordDescent_eta_tendsto_zero`, `maxAffine_coordDescent_converges_to_fixedPoint`:
  Theorem `thm:main_aff`.

## Source correspondence

- `main.tex` (`arXiv:2403.07004v2`, Section 2 and Section 2.1):
  Equations `\ref{eq:phi}`, `\ref{eq:fixedpt-x}`, `\ref{eq:fixedpt-x-101}`,
  `\ref{eq:lex-energy}`, `\ref{eq:slopes}`, Lemma `\ref{lem:energy_2}`,
  Proposition `\ref{prop:energy_decrease}`, Theorem `\ref{thm:main_aff}`.
-/

namespace Papers.arxiv_2403_07004

open scoped Matrix
open Filter Topology

public section

/-! ### Coordinate Minimizer Existence, Uniqueness, and Monotonicity -/

private lemma affineValue_update_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin n) (t : ℝ) (i : Fin m) :
    affineValue A b (Function.update x j t) i =
      A i j * t + affineValue A b (Function.update x j 0) i := by
  simp only [affineValue_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, mul_zero, zero_add]
  have hsum : ∑ k ∈ Finset.univ.erase j, A i k * Function.update x j t k =
      ∑ k ∈ Finset.univ.erase j, A i k * Function.update x j 0 k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp [hkj]
  rw [hsum]
  ring

private lemma affineValue_update_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin n) (t s : ℝ) (i : Fin m) :
    affineValue A b (Function.update x j t) i - affineValue A b (Function.update x j s) i =
      A i j * (t - s) := by
  rw [affineValue_update_eq A b x j t i, affineValue_update_eq A b x j s i]
  ring

private lemma finset_sup'_add_const {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    S.sup' hS (fun i ↦ f i + c) = S.sup' hS f + c := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i hi
    exact add_le_add_left (Finset.le_sup' f hi) c
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hS f
    rw [hmax]
    exact Finset.le_sup' (fun i ↦ f i + c) hi

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (S : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous fun x : α ↦ ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    have hcongr : (fun x : α ↦ ∑ i ∈ insert a s, f i x) =
        fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_affineValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) :
    Continuous fun y : Fin n → ℝ ↦ affineValue A b y i := by
  have h : (fun y : Fin n → ℝ ↦ affineValue A b y i) =
      fun y : Fin n → ℝ ↦ ∑ k : Fin n, A i k * y k + b i :=
    funext fun y ↦ affineValue_apply A b y i
  rw [h]
  have hsum : Continuous fun y : Fin n → ℝ ↦ ∑ k : Fin n, A i k * y k :=
    continuous_sum_finset Finset.univ _ fun k _ ↦ continuous_const.mul (continuous_apply k)
  exact hsum.add continuous_const

private lemma continuous_affineValue_update {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) (i : Fin m) :
    Continuous fun t : ℝ ↦ affineValue A b (Function.update x j t) i := by
  have h : (fun t : ℝ ↦ affineValue A b (Function.update x j t) i) =
      fun t : ℝ ↦ A i j * t + affineValue A b (Function.update x j 0) i :=
    funext fun t ↦ affineValue_update_eq A b x j t i
  rw [h]
  exact (continuous_const.mul continuous_id).add continuous_const

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] (S : Finset ι)
    (hS : S.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous fun x : α ↦ S.sup' hS (fun i ↦ f i x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcongr :
        (fun x : α ↦
            (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩ (fun i ↦ f i x)) =
          fun x : α ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.sup'_cons hs (fun i ↦ f i x)
    rw [hcongr]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_negSlopeMax {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (j : Fin n) :
    Continuous fun y : Fin n → ℝ ↦ negSlopeMax A b j y := by
  have hcongr : (fun y : Fin n → ℝ ↦ negSlopeMax A b j y) =
      fun y : Fin n → ℝ ↦ (negSlopeFinset A j).sup' (hA.negSlopeFinset_nonempty j)
        (fun i ↦ affineValue A b y i) :=
    funext fun y ↦ negSlopeMax_eq_sup' hA b j y
  rw [hcongr]
  exact continuous_finset_sup' _ _ _ fun i _ ↦ continuous_affineValue A b i

private lemma continuous_posSlopeMax {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (j : Fin n) :
    Continuous fun y : Fin n → ℝ ↦ posSlopeMax A b j y := by
  have hcongr : (fun y : Fin n → ℝ ↦ posSlopeMax A b j y) =
      fun y : Fin n → ℝ ↦ (posSlopeFinset A j).sup' (hA.posSlopeFinset_nonempty j)
        (fun i ↦ affineValue A b y i) :=
    funext fun y ↦ posSlopeMax_eq_sup' hA b j y
  rw [hcongr]
  exact continuous_finset_sup' _ _ _ fun i _ ↦ continuous_affineValue A b i

private lemma continuous_negSlopeMax_update {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    Continuous fun t : ℝ ↦ negSlopeMax A b j (Function.update x j t) := by
  have hcongr : (fun t : ℝ ↦ negSlopeMax A b j (Function.update x j t)) =
      fun t : ℝ ↦ (negSlopeFinset A j).sup' (hA.negSlopeFinset_nonempty j)
        (fun i ↦ affineValue A b (Function.update x j t) i) :=
    funext fun t ↦ negSlopeMax_eq_sup' hA b j (Function.update x j t)
  rw [hcongr]
  exact continuous_finset_sup' _ _ _ fun i _ ↦ continuous_affineValue_update A b x j i

private lemma continuous_posSlopeMax_update {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    Continuous fun t : ℝ ↦ posSlopeMax A b j (Function.update x j t) := by
  have hcongr : (fun t : ℝ ↦ posSlopeMax A b j (Function.update x j t)) =
      fun t : ℝ ↦ (posSlopeFinset A j).sup' (hA.posSlopeFinset_nonempty j)
        (fun i ↦ affineValue A b (Function.update x j t) i) :=
    funext fun t ↦ posSlopeMax_eq_sup' hA b j (Function.update x j t)
  rw [hcongr]
  exact continuous_finset_sup' _ _ _ fun i _ ↦ continuous_affineValue_update A b x j i

private lemma strictAnti_negSlopeMax_update {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    StrictAnti fun t : ℝ ↦ negSlopeMax A b j (Function.update x j t) := by
  intro s t hst
  dsimp only
  rw [negSlopeMax_eq_sup' hA, negSlopeMax_eq_sup' hA]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (hA.negSlopeFinset_nonempty j)
    (affineValue A b (Function.update x j t))
  rw [hmax]
  have hAij : A i j < 0 := (mem_negSlopeFinset A j i).mp hi
  have hlt : affineValue A b (Function.update x j t) i <
      affineValue A b (Function.update x j s) i := by
    have hsub := affineValue_update_sub A b x j t s i
    nlinarith
  exact lt_of_lt_of_le hlt (Finset.le_sup' (affineValue A b (Function.update x j s)) hi)

private lemma strictMono_posSlopeMax_update {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    StrictMono fun t : ℝ ↦ posSlopeMax A b j (Function.update x j t) := by
  intro s t hst
  dsimp only
  rw [posSlopeMax_eq_sup' hA, posSlopeMax_eq_sup' hA]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (hA.posSlopeFinset_nonempty j)
    (affineValue A b (Function.update x j s))
  rw [hmax]
  have hAij : 0 < A i j := (mem_posSlopeFinset A j i).mp hi
  have hlt : affineValue A b (Function.update x j s) i <
      affineValue A b (Function.update x j t) i := by
    have hsub := affineValue_update_sub A b x j t s i
    nlinarith
  exact lt_of_lt_of_le hlt (Finset.le_sup' (affineValue A b (Function.update x j t)) hi)

/-- Existence and uniqueness of the coordinate minimizer `t` satisfying
Equation `\ref{eq:fixedpt-x}` for column `j` under column sign consistency `SignConsistent A`. -/
theorem existsUnique_coordFixedPointAt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    ∃! t : ℝ, IsCoordFixedPointAt A b (Function.update x j t) j := by
  let diff : ℝ → ℝ := fun t ↦
    posSlopeMax A b j (Function.update x j t) - negSlopeMax A b j (Function.update x j t)
  have hdiff_cont : Continuous diff :=
    (continuous_posSlopeMax_update hA b x j).sub (continuous_negSlopeMax_update hA b x j)
  have hdiff_mono : StrictMono diff := fun s t hst ↦
    sub_lt_sub (strictMono_posSlopeMax_update hA b x j hst)
      (strictAnti_negSlopeMax_update hA b x j hst)
  obtain ⟨ipos, hipos⟩ := hA.posSlopeFinset_nonempty j
  obtain ⟨ineg, hineg⟩ := hA.negSlopeFinset_nonempty j
  have hApos : 0 < A ipos j := (mem_posSlopeFinset A j ipos).mp hipos
  have hAneg : A ineg j < 0 := (mem_negSlopeFinset A j ineg).mp hineg
  let cpos0 : ℝ := affineValue A b (Function.update x j 0) ipos
  let cneg0 : ℝ := affineValue A b (Function.update x j 0) ineg
  let L : ℝ := min 0 ((posSlopeMax A b j (Function.update x j 0) - cneg0) / A ineg j)
  let R : ℝ := max 0 ((negSlopeMax A b j (Function.update x j 0) - cpos0) / A ipos j)
  have hL0 : L ≤ 0 := min_le_left _ _
  have hR0 : 0 ≤ R := le_max_left _ _
  have hLR : L ≤ R := le_trans hL0 hR0
  have hdiffL : diff L ≤ 0 := by
    have hposL : posSlopeMax A b j (Function.update x j L) ≤
        posSlopeMax A b j (Function.update x j 0) :=
      (strictMono_posSlopeMax_update hA b x j).monotone hL0
    have hnegL_ge : affineValue A b (Function.update x j L) ineg ≤
        negSlopeMax A b j (Function.update x j L) := by
      rw [negSlopeMax_eq_sup' hA]
      exact Finset.le_sup' (affineValue A b (Function.update x j L)) hineg
    have hL_bound : L ≤ (posSlopeMax A b j (Function.update x j 0) - cneg0) / A ineg j :=
      min_le_right _ _
    have hmul : posSlopeMax A b j (Function.update x j 0) - cneg0 ≤ A ineg j * L := by
      have := (le_div_iff_of_neg hAneg).mp hL_bound
      linarith
    have hvalL : affineValue A b (Function.update x j L) ineg = A ineg j * L + cneg0 :=
      affineValue_update_eq A b x j L ineg
    dsimp [diff]
    linarith
  have hdiffR : 0 ≤ diff R := by
    have hnegR : negSlopeMax A b j (Function.update x j R) ≤
        negSlopeMax A b j (Function.update x j 0) :=
      (strictAnti_negSlopeMax_update hA b x j).antitone hR0
    have hposR_ge : affineValue A b (Function.update x j R) ipos ≤
        posSlopeMax A b j (Function.update x j R) := by
      rw [posSlopeMax_eq_sup' hA]
      exact Finset.le_sup' (affineValue A b (Function.update x j R)) hipos
    have hR_bound : (negSlopeMax A b j (Function.update x j 0) - cpos0) / A ipos j ≤ R :=
      le_max_right _ _
    have hmul : negSlopeMax A b j (Function.update x j 0) - cpos0 ≤ A ipos j * R := by
      have := (div_le_iff₀ hApos).mp hR_bound
      linarith
    have hvalR : affineValue A b (Function.update x j R) ipos = A ipos j * R + cpos0 :=
      affineValue_update_eq A b x j R ipos
    dsimp [diff]
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hLR hdiff_cont.continuousOn ⟨hdiffL, hdiffR⟩
  refine ⟨t, ?_, ?_⟩
  · dsimp only
    rw [isCoordFixedPointAt_def]
    linarith
  · intro s hs
    rw [isCoordFixedPointAt_def] at hs
    apply hdiff_mono.injective
    linarith

/-- The coordinate update `coordStep A b j x` satisfies coordinate stationarity at `j`. -/
theorem coordMin_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : SignConsistent A)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    IsCoordFixedPointAt A b (coordStep A b j x) j := by
  rw [coordStep_def, coordMin_def]
  exact Classical.epsilon_spec (existsUnique_coordFixedPointAt hA b x j).exists

/-- Uniqueness of the coordinate minimizer: any `t` satisfying coordinate stationarity at `j`
equals `coordMin A b x j`. -/
theorem coordMin_eq_of_isCoordFixedPointAt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) {t : ℝ}
    (ht : IsCoordFixedPointAt A b (Function.update x j t) j) :
    t = coordMin A b x j := by
  have hspec : IsCoordFixedPointAt A b (Function.update x j (coordMin A b x j)) j := by
    rw [← coordStep_def]
    exact coordMin_spec hA b x j
  exact (existsUnique_coordFixedPointAt hA b x j).unique ht hspec

private lemma nonzeroSlopeFinset_eq_union {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    nonzeroSlopeFinset A j = negSlopeFinset A j ∪ posSlopeFinset A j := by
  ext i
  simp only [mem_nonzeroSlopeFinset, Finset.mem_union, mem_negSlopeFinset, mem_posSlopeFinset]
  exact ne_iff_lt_or_gt

private lemma activeMaxAffineObj_eq_max {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (j : Fin n) (y : Fin n → ℝ) :
    activeMaxAffineObj A b j y = max (negSlopeMax A b j y) (posSlopeMax A b j y) := by
  rw [activeMaxAffineObj_eq_sup' hA, negSlopeMax_eq_sup' hA, posSlopeMax_eq_sup' hA]
  have hunion := nonzeroSlopeFinset_eq_union A j
  have hsup : (nonzeroSlopeFinset A j).sup' (hA.nonzeroSlopeFinset_nonempty j) (affineValue A b y) =
      (negSlopeFinset A j ∪ posSlopeFinset A j).sup'
        ((hA.negSlopeFinset_nonempty j).mono Finset.subset_union_left)
        (affineValue A b y) := by
    congr 1
  rw [hsup, Finset.sup'_union]

private lemma activeMaxAffineObj_coordStep_gap {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    activeMaxAffineObj A b j (coordStep A b j x) +
        minNonzeroSlope A * |t - coordMin A b x j| ≤
      activeMaxAffineObj A b j (Function.update x j t) := by
  let xStar := coordStep A b j x
  let tStar := coordMin A b x j
  have hfp : negSlopeMax A b j xStar = posSlopeMax A b j xStar :=
    (isCoordFixedPointAt_def A b xStar j).mp (coordMin_spec hA b x j)
  have hactStar : activeMaxAffineObj A b j xStar = negSlopeMax A b j xStar := by
    rw [activeMaxAffineObj_eq_max hA, hfp, max_self]
  rcases le_total tStar t with hle | hle
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (hA.posSlopeFinset_nonempty j)
      (affineValue A b xStar)
    have hAij : 0 < A i j := (mem_posSlopeFinset A j i).mp hi
    have hvalStar : activeMaxAffineObj A b j xStar = affineValue A b xStar i := by
      rw [hactStar, hfp, posSlopeMax_eq_sup' hA, hmax]
    have hdiff : affineValue A b (Function.update x j t) i - affineValue A b xStar i =
        A i j * (t - tStar) := by
      dsimp [xStar, tStar]
      rw [coordStep_def]
      exact affineValue_update_sub A b x j t (coordMin A b x j) i
    have habs_t : |t - tStar| = t - tStar := abs_of_nonneg (sub_nonneg.mpr hle)
    have habs_A : |A i j| = A i j := abs_of_pos hAij
    have hc_le : minNonzeroSlope A * |t - tStar| ≤ A i j * (t - tStar) := by
      rw [habs_t, ← habs_A]
      exact mul_le_mul_of_nonneg_right (minNonzeroSlope_le_abs (ne_of_gt hAij))
        (sub_nonneg.mpr hle)
    have hmem_nz : i ∈ nonzeroSlopeFinset A j :=
      (mem_nonzeroSlopeFinset A j i).mpr (ne_of_gt hAij)
    have hle_act : affineValue A b (Function.update x j t) i ≤
        activeMaxAffineObj A b j (Function.update x j t) := by
      rw [activeMaxAffineObj_eq_sup' hA]
      exact Finset.le_sup' (affineValue A b (Function.update x j t)) hmem_nz
    linarith
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (hA.negSlopeFinset_nonempty j)
      (affineValue A b xStar)
    have hAij : A i j < 0 := (mem_negSlopeFinset A j i).mp hi
    have hvalStar : activeMaxAffineObj A b j xStar = affineValue A b xStar i := by
      rw [hactStar, negSlopeMax_eq_sup' hA, hmax]
    have hdiff : affineValue A b (Function.update x j t) i - affineValue A b xStar i =
        (-A i j) * (tStar - t) := by
      dsimp [xStar, tStar]
      rw [coordStep_def, affineValue_update_sub A b x j t (coordMin A b x j) i]
      ring
    have habs_t : |t - tStar| = tStar - t := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    have habs_A : |A i j| = -A i j := abs_of_neg hAij
    have hc_le : minNonzeroSlope A * |t - tStar| ≤ (-A i j) * (tStar - t) := by
      rw [habs_t, ← habs_A]
      exact mul_le_mul_of_nonneg_right (minNonzeroSlope_le_abs (ne_of_lt hAij))
        (sub_nonneg.mpr hle)
    have hmem_nz : i ∈ nonzeroSlopeFinset A j :=
      (mem_nonzeroSlopeFinset A j i).mpr (ne_of_lt hAij)
    have hle_act : affineValue A b (Function.update x j t) i ≤
        activeMaxAffineObj A b j (Function.update x j t) := by
      rw [activeMaxAffineObj_eq_sup' hA]
      exact Finset.le_sup' (affineValue A b (Function.update x j t)) hmem_nz
    linarith

/-- Quantitative global optimality of `coordStep A b j x` for the active-slope surrogate
`t ↦ g_j(Function.update x j t)`. -/
theorem activeMaxAffineObj_coordStep_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    activeMaxAffineObj A b j (coordStep A b j x) +
        minNonzeroSlope A * |x j - coordMin A b x j| ≤
      activeMaxAffineObj A b j x := by
  have h := activeMaxAffineObj_coordStep_gap hA b x j (x j)
  simpa only [Function.update_eq_self] using h

/-- Strict global minimality of `t = coordMin A b x j` for `t ↦ g_j(Function.update x j t)`. -/
theorem activeMaxAffineObj_coordStep_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) {t : ℝ}
    (ht : t ≠ coordMin A b x j) :
    activeMaxAffineObj A b j (coordStep A b j x) <
      activeMaxAffineObj A b j (Function.update x j t) := by
  have hgap := activeMaxAffineObj_coordStep_gap hA b x j t
  have hpos : 0 < minNonzeroSlope A * |t - coordMin A b x j| :=
    mul_pos (minNonzeroSlope_pos A) (abs_pos.mpr (sub_ne_zero.mpr ht))
  linarith

/-- Single coordinate update does not increase the objective `f(x)`. -/
theorem maxAffineObj_coordStep_le {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (j : Fin n) (x : Fin n → ℝ) :
    maxAffineObj A b (coordStep A b j x) ≤ maxAffineObj A b x := by
  rw [maxAffineObj_le_iff]
  intro i
  by_cases hAij : A i j = 0
  · have hsame : affineValue A b (coordStep A b j x) i = affineValue A b x i := by
      rw [coordStep_def, affineValue_update_eq, hAij, zero_mul, zero_add]
      have h0 : affineValue A b (Function.update x j 0) i = affineValue A b x i := by
        have := affineValue_update_eq A b x j (x j) i
        rw [Function.update_eq_self, hAij, zero_mul, zero_add] at this
        exact this.symm
      exact h0
    rw [hsame]
    exact affineValue_le_maxAffineObj A b x i
  · have hmem : i ∈ nonzeroSlopeFinset A j := (mem_nonzeroSlopeFinset A j i).mpr hAij
    have h1 : affineValue A b (coordStep A b j x) i ≤
        activeMaxAffineObj A b j (coordStep A b j x) := by
      rw [activeMaxAffineObj_eq_sup' hA]
      exact Finset.le_sup' (affineValue A b (coordStep A b j x)) hmem
    have h2 : activeMaxAffineObj A b j (coordStep A b j x) ≤ activeMaxAffineObj A b j x := by
      have hgap := activeMaxAffineObj_coordStep_le hA b x j
      have hnonneg : 0 ≤ minNonzeroSlope A * |x j - coordMin A b x j| :=
        mul_nonneg (le_of_lt (minNonzeroSlope_pos A)) (abs_nonneg _)
      linarith
    have h3 : activeMaxAffineObj A b j x ≤ maxAffineObj A b x := by
      rw [activeMaxAffineObj_eq_sup' hA]
      exact Finset.sup'_le _ _ fun r _ ↦ affineValue_le_maxAffineObj A b x r
    exact le_trans h1 (le_trans h2 h3)

private lemma maxAffineObj_coordSweepPrefix_le {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) :
    maxAffineObj A b (coordSweepPrefix A b k hk x) ≤ maxAffineObj A b x := by
  induction k with
  | zero => rw [coordSweepPrefix_zero]
  | succ k ih =>
    rw [coordSweepPrefix_succ]
    exact le_trans (maxAffineObj_coordStep_le hA b ⟨k, hk⟩ _) (ih (Nat.le_of_lt hk))

/-- One outer sweep of Algorithm 1 does not increase the objective `f(x)`. -/
theorem maxAffineObj_coordSweep_le {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    maxAffineObj A b (coordSweep A b x) ≤ maxAffineObj A b x := by
  rw [coordSweep_def]
  exact maxAffineObj_coordSweepPrefix_le hA b n le_rfl x

/-- The objective sequence `t ↦ f(x^(t))` along Algorithm 1 is antitone. -/
theorem maxAffineObj_coordDescentIter_antitone {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : SignConsistent A) (b : Fin m → ℝ) (x₀ : Fin n → ℝ) :
    Antitone fun t : ℕ ↦ maxAffineObj A b (coordDescentIter A b x₀ t) := by
  refine antitone_nat_of_succ_le (α := ℝ) fun t ↦ ?_
  rw [coordDescentIter_succ]
  exact maxAffineObj_coordSweep_le hA b (coordDescentIter A b x₀ t)

/-- Closed-form coordinate update formula (Equation `\ref{eq:fixedpt-x-101}`) when all matrix
entries belong to `{-1, 0, 1}`. -/
theorem coordMin_eq_half_sub_of_unit_slopes {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A)
    (hunit : ∀ (i : Fin m) (j : Fin n), A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    coordMin A b x j =
      (1 / 2 : ℝ) *
        (negSlopeMax A b j (Function.update x j 0) -
          posSlopeMax A b j (Function.update x j 0)) := by
  let N0 := negSlopeMax A b j (Function.update x j 0)
  let P0 := posSlopeMax A b j (Function.update x j 0)
  let t : ℝ := (1 / 2 : ℝ) * (N0 - P0)
  symm
  apply coordMin_eq_of_isCoordFixedPointAt hA b x j
  have hneg_eq : negSlopeMax A b j (Function.update x j t) = N0 - t := by
    rw [negSlopeMax_eq_sup' hA]
    have hcongr : ∀ i ∈ negSlopeFinset A j,
        affineValue A b (Function.update x j t) i =
          affineValue A b (Function.update x j 0) i + (-t) := by
      intro i hi
      have hAij : A i j < 0 := (mem_negSlopeFinset A j i).mp hi
      have hA_neg1 : A i j = -1 := by
        rcases hunit i j with h1 | h0 | h1 <;> linarith
      rw [affineValue_update_eq, hA_neg1]
      ring
    have hsup_congr : (negSlopeFinset A j).sup' (hA.negSlopeFinset_nonempty j)
        (affineValue A b (Function.update x j t)) =
        (negSlopeFinset A j).sup' (hA.negSlopeFinset_nonempty j)
          (fun i ↦ affineValue A b (Function.update x j 0) i + (-t)) :=
      Finset.sup'_congr (H := hA.negSlopeFinset_nonempty j) rfl hcongr
    rw [hsup_congr, finset_sup'_add_const, ← negSlopeMax_eq_sup' hA]
    dsimp [N0]
    ring
  have hpos_eq : posSlopeMax A b j (Function.update x j t) = P0 + t := by
    rw [posSlopeMax_eq_sup' hA]
    have hcongr : ∀ i ∈ posSlopeFinset A j,
        affineValue A b (Function.update x j t) i =
          affineValue A b (Function.update x j 0) i + t := by
      intro i hi
      have hAij : 0 < A i j := (mem_posSlopeFinset A j i).mp hi
      have hA_pos1 : A i j = 1 := by
        rcases hunit i j with h1 | h0 | h1 <;> linarith
      rw [affineValue_update_eq, hA_pos1]
      ring
    have hsup_congr : (posSlopeFinset A j).sup' (hA.posSlopeFinset_nonempty j)
        (affineValue A b (Function.update x j t)) =
        (posSlopeFinset A j).sup' (hA.posSlopeFinset_nonempty j)
          (fun i ↦ affineValue A b (Function.update x j 0) i + t) :=
      Finset.sup'_congr (H := hA.posSlopeFinset_nonempty j) rfl hcongr
    rw [hsup_congr, finset_sup'_add_const, ← posSlopeMax_eq_sup' hA]
  rw [isCoordFixedPointAt_def, hneg_eq, hpos_eq]
  dsimp [t]
  ring

/-! ### Lexicographic Exponential Energy and Lemma `lem:energy_2` -/

private lemma lexExpEnergyPerm_lt_swap {m : ℕ} {k : ℝ} (hk : 1 < k) (y : Fin m → ℝ)
    (π : Equiv.Perm (Fin m)) {i j : Fin m} (hij : i < j) (hy : y (π j) < y (π i)) :
    lexExpEnergyPerm k y π < lexExpEnergyPerm k y (π * Equiv.swap i j) := by
  let π' := π * Equiv.swap i j
  have hne : i ≠ j := ne_of_lt hij
  have hdiff : lexExpEnergyPerm k y π' - lexExpEnergyPerm k y π =
      (k ^ ((j : ℕ) + 1) - k ^ ((i : ℕ) + 1)) * (y (π i) - y (π j)) := by
    simp only [lexExpEnergyPerm_def]
    rw [← Finset.sum_sub_distrib]
    let f : Fin m → ℝ := fun r ↦ k ^ ((r : ℕ) + 1) * y (π' r) - k ^ ((r : ℕ) + 1) * y (π r)
    change ∑ r : Fin m, f r = _
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, f r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hswap : π' r = π r := by
        simp [π', Equiv.swap_apply_of_ne_of_ne hri hrj]
      dsimp [f]
      rw [hswap, sub_self]
    rw [hrest, add_zero]
    have hπi : π' i = π j := by simp [π']
    have hπj : π' j = π i := by simp [π']
    dsimp [f]
    rw [hπi, hπj]
    ring
  have hpow_lt : k ^ ((i : ℕ) + 1) < k ^ ((j : ℕ) + 1) :=
    pow_lt_pow_right₀ hk (Nat.add_lt_add_right hij 1)
  have hprod_pos : 0 < (k ^ ((j : ℕ) + 1) - k ^ ((i : ℕ) + 1)) * (y (π i) - y (π j)) :=
    mul_pos (sub_pos.mpr hpow_lt) (sub_pos.mpr hy)
  linarith

/-- Sorting characterization of the lexicographic exponential energy
(Equation `\ref{eq:lex-energy}`): for `k > 1`, `E_k(y) = ∑_i k^{i+1} y_{sort(y)(i)}`. -/
theorem lexExpEnergy_eq_sort {m : ℕ} {k : ℝ} (hk : 1 < k) (y : Fin m → ℝ) :
    lexExpEnergy k y = ∑ i : Fin m, k ^ ((i : ℕ) + 1) * y (Tuple.sort y i) := by
  rw [← lexExpEnergyPerm_def]
  apply le_antisymm
  · rw [lexExpEnergy_def]
    obtain ⟨π₀, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (lexExpEnergyPerm k y)
    rw [hmax]
    have hmono : Monotone (y ∘ π₀) := by
      by_contra hnot
      have hnot' : ¬ ∀ i j : Fin m, i < j → (y ∘ π₀) i ≤ (y ∘ π₀) j := by
        intro hall
        exact hnot (monotone_iff_forall_lt.mpr hall)
      push Not at hnot'
      obtain ⟨i, j, hij, hy⟩ := hnot'
      have hlt := lexExpEnergyPerm_lt_swap hk y π₀ hij hy
      have hle : lexExpEnergyPerm k y (π₀ * Equiv.swap i j) ≤ lexExpEnergyPerm k y π₀ := by
        rw [← hmax, ← lexExpEnergy_def]
        exact lexExpEnergyPerm_le_lexExpEnergy k y _
      linarith
    have hcomp : y ∘ π₀ = y ∘ Tuple.sort y :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
    simp only [lexExpEnergyPerm_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : y (π₀ i) = y (Tuple.sort y i) := congr_fun hcomp i
    rw [hi]
  · exact lexExpEnergyPerm_le_lexExpEnergy k y (Tuple.sort y)

/-- Existence of a sorting permutation `π` of `y'` that places a maximizer `iStar ∈ I` at the
latest position among all indices in `I`. -/
theorem exists_sort_perm_argmax {m : ℕ} (y' : Fin m → ℝ) (I : Finset (Fin m))
    {iStar : Fin m} (hiStar : iStar ∈ I) (hmax : ∀ i ∈ I, y' i ≤ y' iStar) :
    ∃ π : Equiv.Perm (Fin m), Monotone (y' ∘ π) ∧ ∀ i ∈ I, π.symm i ≤ π.symm iStar := by
  classical
  let π₀ := Tuple.sort y'
  have hmono₀ : Monotone (y' ∘ π₀) := Tuple.monotone_sort y'
  let K : Finset (Fin m) := Finset.univ.filter fun p : Fin m ↦ y' (π₀ p) = y' iStar
  have hmemK : π₀.symm iStar ∈ K := by
    simp [K]
  let pMax : Fin m := K.max' ⟨π₀.symm iStar, hmemK⟩
  have hpMax_mem : pMax ∈ K := Finset.max'_mem K ⟨π₀.symm iStar, hmemK⟩
  have hpMax_val : y' (π₀ pMax) = y' iStar := (Finset.mem_filter.mp hpMax_mem).2
  have hbound₀ : ∀ i ∈ I, π₀.symm i ≤ pMax := by
    intro i hi
    rcases lt_or_eq_of_le (hmax i hi) with hlt | heq
    · by_contra hnotle
      have hgt : pMax < π₀.symm i := lt_of_not_ge hnotle
      have hle_val : y' (π₀ pMax) ≤ y' (π₀ (π₀.symm i)) := hmono₀ (le_of_lt hgt)
      simp only [Equiv.apply_symm_apply, hpMax_val] at hle_val
      linarith
    · have hiK : π₀.symm i ∈ K := by
        simp [K, heq]
      exact Finset.le_max' K (π₀.symm i) hiK
  let sw := Equiv.swap (π₀.symm iStar) pMax
  refine ⟨π₀ * sw, ?_, ?_⟩
  · have hcomp : y' ∘ (π₀ * sw) = y' ∘ π₀ := by
      ext r
      simp only [Function.comp_apply, Equiv.Perm.coe_mul, sw]
      by_cases hr1 : r = π₀.symm iStar
      · subst hr1
        simp [hpMax_val]
      · by_cases hr2 : r = pMax
        · subst hr2
          simp [hpMax_val]
        · simp [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
    rw [hcomp]
    exact hmono₀
  · intro i hi
    have hsymm_app : ∀ x : Fin m, (π₀ * sw).symm x = sw (π₀.symm x) := by
      intro x
      apply (π₀ * sw).injective
      simp [sw]
    rw [hsymm_app i, hsymm_app iStar]
    dsimp [sw]
    rw [Equiv.swap_apply_left]
    by_cases h1 : π₀.symm i = π₀.symm iStar
    · rw [h1, Equiv.swap_apply_left]
    · by_cases h2 : π₀.symm i = pMax
      · rw [h2, Equiv.swap_apply_right]
        exact hbound₀ iStar hiStar
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hbound₀ i hi

private lemma geom_sum_shift_eq {k : ℝ} (N : ℕ) :
    (k - 1) * ∑ s ∈ Finset.range N, k ^ (s + 1) = k ^ (N + 1) - k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Lemma `lem:energy_2`: if `y'` differs from `y` only on `I`, increases by at most `C` on `I`,
and decreases by at least `c` at a maximizer `iStar ∈ I` of `y'|_I`, then
`E_{1 + C/c}(y) ≥ E_{1 + C/c}(y') + c`. -/
theorem lexExpEnergy_sub_ge_of_step {m : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (y y' : Fin m → ℝ) (I : Finset (Fin m)) (houtside : ∀ i : Fin m, i ∉ I → y' i = y i)
    (hupper : ∀ i ∈ I, y' i ≤ y i + C) {iStar : Fin m} (hiStar : iStar ∈ I)
    (hmax : ∀ i ∈ I, y' i ≤ y' iStar) (hlower : y' iStar ≤ y iStar - c) :
    lexExpEnergy (1 + C / c) y ≥ lexExpEnergy (1 + C / c) y' + c := by
  classical
  let k : ℝ := 1 + C / c
  have hk_gt : 1 < k := by
    have : 0 < C / c := div_pos hC hc
    dsimp [k]
    linarith
  have hk_pos : 0 < k := lt_trans zero_lt_one hk_gt
  obtain ⟨π, hmono, hargmax⟩ := exists_sort_perm_argmax y' I hiStar hmax
  have hE_y' : lexExpEnergy k y' = lexExpEnergyPerm k y' π := by
    rw [lexExpEnergy_eq_sort hk_gt y']
    have hcomp : y' ∘ π = y' ∘ Tuple.sort y' :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
    simp only [lexExpEnergyPerm_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : y' (π r) = y' (Tuple.sort y' r) := congr_fun hcomp r
    rw [hr]
  have hE_y : lexExpEnergyPerm k y π ≤ lexExpEnergy k y :=
    lexExpEnergyPerm_le_lexExpEnergy k y π
  let j : Fin m := π.symm iStar
  have hπj : π j = iStar := Equiv.apply_symm_apply π iStar
  have hdiff_eq : lexExpEnergyPerm k y π - lexExpEnergyPerm k y' π =
      ∑ r : Fin m, k ^ ((r : ℕ) + 1) * (y (π r) - y' (π r)) := by
    simp only [lexExpEnergyPerm_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  let Slt : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ (r : ℕ) < (j : ℕ)
  let Sgt : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ (j : ℕ) < (r : ℕ)
  have hsplit : ∑ r : Fin m, k ^ ((r : ℕ) + 1) * (y (π r) - y' (π r)) =
      (∑ r ∈ Slt, k ^ ((r : ℕ) + 1) * (y (π r) - y' (π r))) +
        k ^ ((j : ℕ) + 1) * (y (π j) - y' (π j)) +
        ∑ r ∈ Sgt, k ^ ((r : ℕ) + 1) * (y (π r) - y' (π r)) := by
    have huniv : (Finset.univ : Finset (Fin m)) = insert j (Slt ∪ Sgt) := by
      ext r
      dsimp [Slt, Sgt]
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy (r : ℕ) (j : ℕ) with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (Fin.ext h2)
      · exact Or.inr (Or.inr h3)
    have hj_not_mem : j ∉ Slt ∪ Sgt := by
      simp [Slt, Sgt]
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_filter]
      intro r _ h1 h2
      omega
    rw [huniv, Finset.sum_insert hj_not_mem, Finset.sum_union hdisj]
    ring
  have hSgt_zero : ∑ r ∈ Sgt, k ^ ((r : ℕ) + 1) * (y (π r) - y' (π r)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_gt : (j : ℕ) < (r : ℕ) := (Finset.mem_filter.mp hr).2
    have hnotI : π r ∉ I := by
      intro hmemI
      have hle := hargmax (π r) hmemI
      rw [Equiv.symm_apply_apply] at hle
      have : (r : ℕ) ≤ (j : ℕ) := hle
      omega
    rw [houtside (π r) hnotI, sub_self, mul_zero]
  have hj_lower : c * k ^ ((j : ℕ) + 1) ≤ k ^ ((j : ℕ) + 1) * (y (π j) - y' (π j)) := by
    rw [hπj]
    have hpow_pos : 0 < k ^ ((j : ℕ) + 1) := pow_pos hk_pos _
    nlinarith
  have hSlt_lower : ∑ r ∈ Slt, (-C) * k ^ ((r : ℕ) + 1) ≤
      ∑ r ∈ Slt, k ^ ((r : ℕ) + 1) * (y (π r) - y' (π r)) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hpow_pos : 0 < k ^ ((r : ℕ) + 1) := pow_pos hk_pos _
    by_cases hmemI : π r ∈ I
    · have hup := hupper (π r) hmemI
      nlinarith
    · rw [houtside (π r) hmemI, sub_self, mul_zero]
      nlinarith
  have hSlt_geom : ∑ r ∈ Slt, k ^ ((r : ℕ) + 1) = ∑ s ∈ Finset.range (j : ℕ), k ^ (s + 1) := by
    refine Finset.sum_nbij (fun r : Fin m ↦ (r : ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro s hs
      have hs_lt : s < m := lt_trans (Finset.mem_range.mp hs) j.isLt
      refine ⟨⟨s, hs_lt⟩, ?_, rfl⟩
      dsimp [Slt]
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.mem_range.mp hs⟩
    · intro r _
      rfl
  have hgeom_val : C * ∑ s ∈ Finset.range (j : ℕ), k ^ (s + 1) =
      c * k ^ ((j : ℕ) + 1) - c * k := by
    have hk_sub : k - 1 = C / c := by dsimp [k]; ring
    have h1 := geom_sum_shift_eq (k := k) (j : ℕ)
    rw [hk_sub] at h1
    have hc_ne : c ≠ 0 := ne_of_gt hc
    field_simp at h1 ⊢
    linarith
  have hsum_Slt_val : ∑ r ∈ Slt, (-C) * k ^ ((r : ℕ) + 1) =
      -(C * ∑ s ∈ Finset.range (j : ℕ), k ^ (s + 1)) := by
    rw [← Finset.mul_sum, hSlt_geom]
    ring
  have hck : c ≤ c * k := by
    nlinarith
  linarith

/-! ### Proposition `prop:energy_decrease`: Energy Decrease per Inner Step and Sweep -/

/-- Proposition `prop:energy_decrease` (inner step): updating coordinate `j` decreases the
lexicographic exponential energy `E_{1 + C/c}(Ax + b)` by at least `c * |x_j - x^*_j|`. -/
theorem lexExpEnergy_coordStep_sub {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ coordStep A b j x + b) +
        minNonzeroSlope A * |x j - coordMin A b x j| ≤
      lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x + b) := by
  let c := minNonzeroSlope A
  let C := maxSlope A
  have hc_pos : 0 < c := minNonzeroSlope_pos A
  have hc_le_C : c ≤ C := minNonzeroSlope_le_maxSlope hA
  have hC_pos : 0 < C := lt_of_lt_of_le hc_pos hc_le_C
  let t := x j
  let tStar := coordMin A b x j
  by_cases hteq : t = tStar
  · have hx_eq : coordStep A b j x = x := by
      dsimp [t, tStar] at hteq
      rw [coordStep_def, ← hteq, Function.update_eq_self]
    rw [hx_eq]
    have habs0 : |t - tStar| = 0 := by simp [hteq]
    dsimp [t, tStar] at habs0
    rw [habs0, mul_zero, add_zero]
  · let δ := |t - tStar|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hteq)
    let cStep := c * δ
    let CStep := C * δ
    have hcStep_pos : 0 < cStep := mul_pos hc_pos hδ_pos
    have hCStep_pos : 0 < CStep := mul_pos hC_pos hδ_pos
    have hratio : 1 + CStep / cStep = 1 + C / c := by
      dsimp [CStep, cStep]
      rw [mul_div_mul_right C c (ne_of_gt hδ_pos)]
    let x' := coordStep A b j x
    let y := A *ᵥ x + b
    let y' := A *ᵥ x' + b
    let I := nonzeroSlopeFinset A j
    have hy_val' : ∀ i : Fin m, y' i = affineValue A b x' i := fun i ↦
      (affineValue_def A b x' i).symm
    have hy_diff : ∀ i : Fin m, y' i - y i = A i j * (tStar - t) := by
      intro i
      have h1 : y' i = affineValue A b (Function.update x j tStar) i := by
        dsimp [y', x', tStar]
        rw [coordStep_def]
        exact (affineValue_def A b (Function.update x j (coordMin A b x j)) i).symm
      have h2 : y i = affineValue A b (Function.update x j t) i := by
        dsimp [y, t]
        rw [Function.update_eq_self]
        exact (affineValue_def A b x i).symm
      rw [h1, h2]
      exact affineValue_update_sub A b x j tStar t i
    have houtside : ∀ i : Fin m, i ∉ I → y' i = y i := by
      intro i hi
      have hAij : A i j = 0 := by
        by_contra hne
        exact hi ((mem_nonzeroSlopeFinset A j i).mpr hne)
      have := hy_diff i
      rw [hAij, zero_mul] at this
      linarith
    have hupper : ∀ i ∈ I, y' i ≤ y i + CStep := by
      intro i _
      have hdiff := hy_diff i
      have habs_le : A i j * (tStar - t) ≤ |A i j| * |tStar - t| := by
        rw [← abs_mul]
        exact le_abs_self _
      have habs_symm : |tStar - t| = δ := abs_sub_comm tStar t
      have hC_bound : |A i j| * |tStar - t| ≤ CStep := by
        rw [habs_symm]
        exact mul_le_mul_of_nonneg_right (abs_le_maxSlope A i j) (le_of_lt hδ_pos)
      linarith
    have hfp : negSlopeMax A b j x' = posSlopeMax A b j x' :=
      (isCoordFixedPointAt_def A b x' j).mp (coordMin_spec hA b x j)
    have hact_eq : activeMaxAffineObj A b j x' = negSlopeMax A b j x' := by
      rw [activeMaxAffineObj_eq_max hA, hfp, max_self]
    have hex_star : ∃ iStar ∈ I, (∀ i ∈ I, y' i ≤ y' iStar) ∧ y' iStar ≤ y iStar - cStep := by
      rcases lt_or_gt_of_ne hteq with hlt | hgt
      · obtain ⟨iStar, hiStar_neg, hmax_neg⟩ :=
          Finset.exists_mem_eq_sup' (hA.negSlopeFinset_nonempty j) (affineValue A b x')
        have hA_neg : A iStar j < 0 := (mem_negSlopeFinset A j iStar).mp hiStar_neg
        have hiStar_I : iStar ∈ I := (mem_nonzeroSlopeFinset A j iStar).mpr (ne_of_lt hA_neg)
        refine ⟨iStar, hiStar_I, ?_, ?_⟩
        · intro i hi
          have h1 : y' i ≤ activeMaxAffineObj A b j x' := by
            rw [hy_val' i, activeMaxAffineObj_eq_sup' hA]
            exact Finset.le_sup' (affineValue A b x') hi
          have h2 : activeMaxAffineObj A b j x' = y' iStar := by
            rw [hact_eq, negSlopeMax_eq_sup' hA, hmax_neg, ← hy_val' iStar]
          linarith
        · have hdiff := hy_diff iStar
          have habs_A : |A iStar j| = -A iStar j := abs_of_neg hA_neg
          have habs_t : δ = tStar - t := by
            dsimp [δ]
            rw [abs_sub_comm]
            exact abs_of_pos (sub_pos.mpr hlt)
          have hc_bound : cStep ≤ (-A iStar j) * (tStar - t) := by
            dsimp [cStep]
            rw [← habs_A, ← habs_t]
            exact mul_le_mul_of_nonneg_right (minNonzeroSlope_le_abs (ne_of_lt hA_neg))
              (le_of_lt hδ_pos)
          linarith
      · obtain ⟨iStar, hiStar_pos, hmax_pos⟩ :=
          Finset.exists_mem_eq_sup' (hA.posSlopeFinset_nonempty j) (affineValue A b x')
        have hA_pos : 0 < A iStar j := (mem_posSlopeFinset A j iStar).mp hiStar_pos
        have hiStar_I : iStar ∈ I := (mem_nonzeroSlopeFinset A j iStar).mpr (ne_of_gt hA_pos)
        refine ⟨iStar, hiStar_I, ?_, ?_⟩
        · intro i hi
          have h1 : y' i ≤ activeMaxAffineObj A b j x' := by
            rw [hy_val' i, activeMaxAffineObj_eq_sup' hA]
            exact Finset.le_sup' (affineValue A b x') hi
          have h2 : activeMaxAffineObj A b j x' = y' iStar := by
            rw [hact_eq, hfp, posSlopeMax_eq_sup' hA, hmax_pos, ← hy_val' iStar]
          linarith
        · have hdiff := hy_diff iStar
          have habs_A : |A iStar j| = A iStar j := abs_of_pos hA_pos
          have habs_t : δ = t - tStar := abs_of_pos (sub_pos.mpr hgt)
          have hc_bound : cStep ≤ A iStar j * (t - tStar) := by
            dsimp [cStep]
            rw [← habs_A, ← habs_t]
            exact mul_le_mul_of_nonneg_right (minNonzeroSlope_le_abs (ne_of_gt hA_pos))
              (le_of_lt hδ_pos)
          linarith
    obtain ⟨iStar, hiStar, hmax, hlower⟩ := hex_star
    have hstep := lexExpEnergy_sub_ge_of_step hcStep_pos hCStep_pos y y' I houtside hupper
      hiStar hmax hlower
    rw [hratio] at hstep
    dsimp [cStep, δ, t, tStar, y, y', x', c, C] at hstep
    linarith

private lemma sweepEtaPrefix_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) :
    0 ≤ sweepEtaPrefix A b k hk x := by
  induction k with
  | zero => rw [sweepEtaPrefix_zero]
  | succ k ih =>
    rw [sweepEtaPrefix_succ]
    exact le_trans (ih (Nat.le_of_lt hk)) (le_max_right _ _)

private lemma lexExpEnergy_coordSweepPrefix_sub {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : SignConsistent A) (b : Fin m → ℝ)
    (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) :
    lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
        (A *ᵥ coordSweepPrefix A b k hk x + b) +
      minNonzeroSlope A * sweepEtaPrefix A b k hk x ≤
      lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x + b) := by
  induction k with
  | zero =>
    rw [coordSweepPrefix_zero, sweepEtaPrefix_zero, mul_zero, add_zero]
  | succ k ih =>
    rw [coordSweepPrefix_succ, sweepEtaPrefix_succ]
    let xPrev := coordSweepPrefix A b k (Nat.le_of_lt hk) x
    let δ := |xPrev ⟨k, hk⟩ - coordMin A b xPrev ⟨k, hk⟩|
    let ηPrev := sweepEtaPrefix A b k (Nat.le_of_lt hk) x
    have hc_pos : 0 < minNonzeroSlope A := minNonzeroSlope_pos A
    have hstep := lexExpEnergy_coordStep_sub hA b xPrev ⟨k, hk⟩
    have hih := ih (Nat.le_of_lt hk)
    have hηPrev_nonneg : 0 ≤ ηPrev := sweepEtaPrefix_nonneg A b k (Nat.le_of_lt hk) x
    have hδ_nonneg : 0 ≤ δ := abs_nonneg _
    rw [mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
    apply add_le_of_le_sub_left
    apply max_le
    · have : minNonzeroSlope A * ηPrev ≥ 0 := mul_nonneg (le_of_lt hc_pos) hηPrev_nonneg
      linarith
    · have : minNonzeroSlope A * δ ≥ 0 := mul_nonneg (le_of_lt hc_pos) hδ_nonneg
      linarith

/-- Proposition `prop:energy_decrease` (outer sweep): one full pass of Algorithm 1 decreases
the lexicographic exponential energy by at least `c * sweepEta A b x`. -/
theorem lexExpEnergy_coordSweep_sub {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ coordSweep A b x + b) +
        minNonzeroSlope A * sweepEta A b x ≤
      lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x + b) := by
  rw [coordSweep_def, sweepEta_def]
  exact lexExpEnergy_coordSweepPrefix_sub hA b n le_rfl x

/-! ### Theorem `thm:main_aff`: Finite Termination in `O(1/ε)` and Iterate Convergence -/

private lemma sweepEta_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : 0 ≤ sweepEta A b x := by
  rw [sweepEta_def]
  exact sweepEtaPrefix_nonneg A b n le_rfl x

private lemma energy_iter_antitone {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x₀ : Fin n → ℝ) :
    Antitone fun t : ℕ ↦
      lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
        (A *ᵥ coordDescentIter A b x₀ t + b) := by
  refine antitone_nat_of_succ_le
    (f := fun t : ℕ ↦
      lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
        (A *ᵥ coordDescentIter A b x₀ t + b))
    fun t ↦ ?_
  rw [coordDescentIter_succ]
  have hstep := lexExpEnergy_coordSweep_sub hA b (coordDescentIter A b x₀ t)
  have hnonneg : 0 ≤ minNonzeroSlope A * sweepEta A b (coordDescentIter A b x₀ t) :=
    mul_nonneg (le_of_lt (minNonzeroSlope_pos A)) (sweepEta_nonneg A b _)
  linarith

private lemma energy_iter_linear_bound {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x₀ : Fin n → ℝ) {ε : ℝ}
    (N : ℕ) (hN : ∀ s < N, ε ≤ sweepEta A b (coordDescentIter A b x₀ s)) :
    lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
        (A *ᵥ coordDescentIter A b x₀ N + b) +
      (N : ℝ) * (minNonzeroSlope A * ε) ≤
      lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x₀ + b) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hprev := ih fun s hs ↦ hN s (Nat.lt_succ_of_lt hs)
    have hstep := lexExpEnergy_coordSweep_sub hA b (coordDescentIter A b x₀ N)
    have hη : ε ≤ sweepEta A b (coordDescentIter A b x₀ N) := hN N (Nat.lt_succ_self N)
    have hc_pos : 0 < minNonzeroSlope A := minNonzeroSlope_pos A
    have hmul : minNonzeroSlope A * ε ≤
        minNonzeroSlope A * sweepEta A b (coordDescentIter A b x₀ N) :=
      mul_le_mul_of_nonneg_left hη (le_of_lt hc_pos)
    rw [coordDescentIter_succ]
    push_cast
    linarith

/-- Theorem `thm:main_aff` (finite termination for `ε > 0`): when the lexicographic exponential
energy is bounded below by `B`, Algorithm 1 halts after `T = O(1/ε)` outer iterations. -/
theorem maxAffine_coordDescent_terminates_O_inv_eps {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : SignConsistent A) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) {B : ℝ}
    (hB : ∀ t : ℕ, B ≤ lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
      (A *ᵥ coordDescentIter A b x₀ t + b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧
      (T : ℝ) ≤
        (lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x₀ + b) - B) /
          (minNonzeroSlope A * ε) + 1 ∧
      (∀ t < T - 1, ε ≤ sweepEta A b (coordDescentIter A b x₀ t)) ∧
      sweepEta A b (coordDescentIter A b x₀ (T - 1)) < ε := by
  classical
  let k := 1 + maxSlope A / minNonzeroSlope A
  let E : ℕ → ℝ := fun t ↦ lexExpEnergy k (A *ᵥ coordDescentIter A b x₀ t + b)
  let η : ℕ → ℝ := fun t ↦ sweepEta A b (coordDescentIter A b x₀ t)
  have hE0 : E 0 = lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x₀ + b) := by
    dsimp [E, k]
    rw [coordDescentIter_zero]
  have hc_pos : 0 < minNonzeroSlope A := minNonzeroSlope_pos A
  have hcε_pos : 0 < minNonzeroSlope A * ε := mul_pos hc_pos hε
  have hex_lt : ∃ s : ℕ, η s < ε := by
    by_contra hall
    push Not at hall
    let N : ℕ := Nat.floor ((E 0 - B) / (minNonzeroSlope A * ε)) + 1
    have hlin := energy_iter_linear_bound hA b x₀ N fun s _ ↦ hall s
    have hBN : B ≤ E N := hB N
    have hfloor : (E 0 - B) / (minNonzeroSlope A * ε) < (N : ℝ) := by
      dsimp [N]
      push_cast
      exact Nat.lt_floor_add_one _
    have hmul : E 0 - B < (N : ℝ) * (minNonzeroSlope A * ε) :=
      (div_lt_iff₀ hcε_pos).mp hfloor
    rw [← hE0] at hlin
    linarith
  let s₀ : ℕ := Nat.find hex_lt
  have hs₀_spec : η s₀ < ε := Nat.find_spec hex_lt
  have hs₀_min : ∀ t < s₀, ε ≤ η t := by
    intro t ht
    exact not_lt.mp (Nat.find_min hex_lt ht)
  refine ⟨s₀ + 1, Nat.le_add_left 1 s₀, ?_, ?_, ?_⟩
  · have hlin := energy_iter_linear_bound hA b x₀ s₀ hs₀_min
    have hBs₀ : B ≤ E s₀ := hB s₀
    have hmul : (s₀ : ℝ) * (minNonzeroSlope A * ε) ≤ E 0 - B := by
      rw [← hE0] at hlin
      linarith
    have hdiv : (s₀ : ℝ) ≤ (E 0 - B) / (minNonzeroSlope A * ε) :=
      (le_div_iff₀ hcε_pos).mpr hmul
    rw [← hE0]
    push_cast
    linarith
  · intro t ht
    have ht' : t < s₀ := by omega
    exact hs₀_min t ht'
  · simpa using hs₀_spec

/-- First outer iteration count `T ≥ 1` at which the sweep residual drops strictly below `ε`. -/
noncomputable def firstStopStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (ε : ℝ) : ℕ :=
  sInf {T : ℕ | 1 ≤ T ∧ sweepEta A b (coordDescentIter A b x₀ (T - 1)) < ε}

/-- Asymptotic `O(1/ε)` outer iteration complexity of Algorithm 1 as `ε → 0⁺`. -/
theorem maxAffine_coordDescent_isBigO {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : SignConsistent A) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (hbnd : IsEnergyBounded A b x₀) :
    (fun ε : ℝ ↦ (firstStopStep A b x₀ ε : ℝ)) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε⁻¹) := by
  obtain ⟨B, hB⟩ := (isEnergyBounded_def A b x₀).mp hbnd
  let E0 := lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x₀ + b)
  let M : ℝ := max 0 ((E0 - B) / minNonzeroSlope A) + 1
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    linarith [le_max_left (0 : ℝ) ((E0 - B) / minNonzeroSlope A)]
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨T, hT1, hT_bound, _, hT_lt⟩ :=
    maxAffine_coordDescent_terminates_O_inv_eps hA b x₀ hB hε0
  have hfirst_le : firstStopStep A b x₀ ε ≤ T :=
    Nat.sInf_le ⟨hT1, hT_lt⟩
  have hfirst_real : (firstStopStep A b x₀ ε : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr hfirst_le
  have hεinv_gt1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr (le_of_lt hε1)
  have hεinv_nonneg : 0 ≤ ε⁻¹ := inv_nonneg.mpr (le_of_lt hε0)
  have hdiv_eq : (E0 - B) / (minNonzeroSlope A * ε) =
      ((E0 - B) / minNonzeroSlope A) * ε⁻¹ := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hbound_M : (T : ℝ) ≤ M * ε⁻¹ := by
    have h1 : (T : ℝ) ≤ ((E0 - B) / minNonzeroSlope A) * ε⁻¹ + 1 := by
      rw [← hdiv_eq]
      exact hT_bound
    have h2 : ((E0 - B) / minNonzeroSlope A) * ε⁻¹ ≤
        max 0 ((E0 - B) / minNonzeroSlope A) * ε⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hεinv_nonneg
    dsimp [M]
    nlinarith
  rw [Real.norm_natCast, Real.norm_of_nonneg hεinv_nonneg]
  exact le_trans hfirst_real hbound_M

/-- Theorem `thm:main_aff` (vanishing residual for `ε = 0`): when the lexicographic exponential
energy is bounded below, `lim_{t → ∞} η^(t) = 0`. -/
theorem maxAffine_coordDescent_eta_tendsto_zero {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : SignConsistent A) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (hbnd : IsEnergyBounded A b x₀) :
    Tendsto (fun t : ℕ ↦ sweepEta A b (coordDescentIter A b x₀ t)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := (isEnergyBounded_def A b x₀).mp hbnd
  let E : ℕ → ℝ := fun t ↦
    lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
      (A *ᵥ coordDescentIter A b x₀ t + b)
  have hE_anti : Antitone E := energy_iter_antitone hA b x₀
  have hE_bdd : BddBelow (Set.range E) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hB t
  have hE_conv : Tendsto E atTop (𝓝 (⨅ t, E t)) :=
    tendsto_atTop_ciInf hE_anti hE_bdd
  have hE_succ : Tendsto (fun t ↦ E (t + 1)) atTop (𝓝 (⨅ t, E t)) :=
    hE_conv.comp (tendsto_add_atTop_nat 1)
  have hE_diff : Tendsto (fun t ↦ E t - E (t + 1)) atTop (𝓝 0) := by
    simpa using hE_conv.sub hE_succ
  have hc_pos : 0 < minNonzeroSlope A := minNonzeroSlope_pos A
  have hc_ne : minNonzeroSlope A ≠ 0 := ne_of_gt hc_pos
  have hscaled : Tendsto (fun t ↦ (minNonzeroSlope A)⁻¹ * (E t - E (t + 1))) atTop (𝓝 0) := by
    simpa using hE_diff.const_mul (minNonzeroSlope A)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled ?_ ?_
  · intro t
    exact sweepEta_nonneg A b _
  · intro t
    have hstep := lexExpEnergy_coordSweep_sub hA b (coordDescentIter A b x₀ t)
    have hsub : minNonzeroSlope A * sweepEta A b (coordDescentIter A b x₀ t) ≤ E t - E (t + 1) := by
      dsimp [E]
      rw [coordDescentIter_succ]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (le_of_lt hc_pos))
    rwa [inv_mul_cancel_left₀ hc_ne] at hmul

private lemma coordSweepPrefix_apply_of_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) (j : Fin n) (hj : k ≤ (j : ℕ)) :
    coordSweepPrefix A b k hk x j = x j := by
  induction k with
  | zero => rw [coordSweepPrefix_zero]
  | succ k ih =>
    rw [coordSweepPrefix_succ]
    have hne : j ≠ ⟨k, hk⟩ := by
      intro h
      rw [h] at hj
      exact Nat.not_succ_le_self k hj
    rw [coordStep_of_ne A b hne]
    exact ih (Nat.le_of_lt hk) (Nat.le_of_succ_le hj)

private lemma coordSweepPrefix_apply_of_gt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) (j : Fin n) (hj : (j : ℕ) < k) :
    coordSweepPrefix A b k hk x j =
      coordSweepPrefix A b ((j : ℕ) + 1) (Nat.succ_le_of_lt j.isLt) x j := by
  induction k with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · rw [coordSweepPrefix_succ]
      have hne : j ≠ ⟨k, hk⟩ := by
        intro h
        rw [h] at hlt
        exact Nat.lt_irrefl k hlt
      rw [coordStep_of_ne A b hne]
      exact ih (Nat.le_of_lt hk) hlt
    · subst heq
      rfl

private lemma sweepEtaPrefix_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) (x : Fin n → ℝ) :
    sweepEtaPrefix A b k₁ (le_trans hk₁ hk₂) x ≤ sweepEtaPrefix A b k₂ hk₂ x := by
  induction hk₁ with
  | refl => exact le_rfl
  | @step m' hm ih =>
    rw [sweepEtaPrefix_succ]
    exact le_trans (ih (Nat.le_of_lt hk₂)) (le_max_right _ _)

private lemma dist_coordSweep_le_sweepEta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    dist x (coordSweep A b x) ≤ sweepEta A b x := by
  rw [dist_pi_le_iff (sweepEta_nonneg A b x)]
  intro j
  rw [Real.dist_eq, coordSweep_def, coordSweepPrefix_apply_of_gt A b n le_rfl x j j.isLt]
  have hj_succ : (j : ℕ) + 1 ≤ n := Nat.succ_le_of_lt j.isLt
  rw [coordSweepPrefix_succ, coordStep_self]
  have hprev : coordSweepPrefix A b (j : ℕ) (Nat.le_of_lt hj_succ) x j = x j :=
    coordSweepPrefix_apply_of_le A b (j : ℕ) (Nat.le_of_lt hj_succ) x j le_rfl
  rw [← hprev]
  have h1 : |coordSweepPrefix A b (j : ℕ) (Nat.le_of_lt hj_succ) x j -
      coordMin A b (coordSweepPrefix A b (j : ℕ) (Nat.le_of_lt hj_succ) x) j| ≤
      sweepEtaPrefix A b ((j : ℕ) + 1) hj_succ x := by
    rw [sweepEtaPrefix_succ]
    exact le_max_left _ _
  have h2 : sweepEtaPrefix A b ((j : ℕ) + 1) hj_succ x ≤ sweepEta A b x := by
    rw [sweepEta_def]
    exact sweepEtaPrefix_mono A b hj_succ le_rfl x
  exact le_trans h1 h2

private lemma summable_sweepEta_iter {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (hbnd : IsEnergyBounded A b x₀) :
    Summable fun t : ℕ ↦ sweepEta A b (coordDescentIter A b x₀ t) := by
  obtain ⟨B, hB⟩ := (isEnergyBounded_def A b x₀).mp hbnd
  let E : ℕ → ℝ := fun t ↦
    lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
      (A *ᵥ coordDescentIter A b x₀ t + b)
  have hc_pos : 0 < minNonzeroSlope A := minNonzeroSlope_pos A
  have hc_ne : minNonzeroSlope A ≠ 0 := ne_of_gt hc_pos
  have hsum_scaled :
      Summable fun t : ℕ ↦
        minNonzeroSlope A * sweepEta A b (coordDescentIter A b x₀ t) := by
    refine summable_of_sum_range_le (c := E 0 - B)
      (fun t ↦ mul_nonneg (le_of_lt hc_pos) (sweepEta_nonneg A b _)) fun N ↦ ?_
    have htele : ∀ N : ℕ,
        ∑ t ∈ Finset.range N, minNonzeroSlope A * sweepEta A b (coordDescentIter A b x₀ t) ≤
          E 0 - E N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hstep := lexExpEnergy_coordSweep_sub hA b (coordDescentIter A b x₀ N)
        have hsub : minNonzeroSlope A * sweepEta A b (coordDescentIter A b x₀ N) ≤
            E N - E (N + 1) := by
          dsimp [E]
          rw [coordDescentIter_succ]
          linarith
        linarith
    have hBN : B ≤ E N := hB N
    linarith [htele N]
  have hmul_inv := hsum_scaled.mul_left (minNonzeroSlope A)⁻¹
  refine hmul_inv.congr fun t ↦ ?_
  exact inv_mul_cancel_left₀ hc_ne _

private lemma continuous_mulVec_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Continuous fun x : Fin n → ℝ ↦ A *ᵥ x + b :=
  continuous_pi fun i ↦ by
    simpa only [affineValue_def] using continuous_affineValue A b i

/-- Theorem `thm:main_aff` (iterate and residual convergence for `ε = 0`): when the lexicographic
exponential energy is bounded below, both `x^(t)` and `A x^(t) + b` converge as `t → ∞`, and
the limit `x^*` is a fixed point of Algorithm 1. -/
theorem maxAffine_coordDescent_converges_to_fixedPoint {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : SignConsistent A) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (hbnd : IsEnergyBounded A b x₀) :
    ∃ xStar : Fin n → ℝ,
      Tendsto (coordDescentIter A b x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun t : ℕ ↦ A *ᵥ coordDescentIter A b x₀ t + b) atTop (𝓝 (A *ᵥ xStar + b)) ∧
      IsCoordFixedPoint A b xStar := by
  have hsum_eta := summable_sweepEta_iter hA b x₀ hbnd
  have hsum_dist : Summable fun t : ℕ ↦
      dist (coordDescentIter A b x₀ t) (coordDescentIter A b x₀ (t + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun t ↦ ?_) hsum_eta
    rw [coordDescentIter_succ]
    exact dist_coordSweep_le_sweepEta A b (coordDescentIter A b x₀ t)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  have hxStar_succ : Tendsto (fun t : ℕ ↦ coordDescentIter A b x₀ (t + 1)) atTop (𝓝 xStar) :=
    hxStar.comp (tendsto_add_atTop_nat 1)
  have hAx_conv : Tendsto (fun t : ℕ ↦ A *ᵥ coordDescentIter A b x₀ t + b) atTop
      (𝓝 (A *ᵥ xStar + b)) :=
    (continuous_mulVec_add A b).continuousAt.tendsto.comp hxStar
  refine ⟨xStar, hxStar, hAx_conv, ?_⟩
  rw [isCoordFixedPoint_def]
  intro j
  have hj_succ : (j : ℕ) + 1 ≤ n := Nat.succ_le_of_lt j.isLt
  let ySeq : ℕ → Fin n → ℝ := fun t ↦
    coordSweepPrefix A b ((j : ℕ) + 1) hj_succ (coordDescentIter A b x₀ t)
  have hySeq_conv : Tendsto ySeq atTop (𝓝 xStar) := by
    rw [tendsto_pi_nhds]
    intro r
    by_cases hr : (r : ℕ) < (j : ℕ) + 1
    · have heq : (fun t : ℕ ↦ ySeq t r) =
          fun t : ℕ ↦ coordDescentIter A b x₀ (t + 1) r := by
        ext t
        dsimp [ySeq]
        rw [coordDescentIter_succ, coordSweep_def,
          coordSweepPrefix_apply_of_gt A b n le_rfl (coordDescentIter A b x₀ t) r
            (lt_of_lt_of_le hr hj_succ),
          coordSweepPrefix_apply_of_gt A b ((j : ℕ) + 1) hj_succ (coordDescentIter A b x₀ t) r hr]
      rw [heq]
      exact (tendsto_pi_nhds.mp hxStar_succ) r
    · have hle : (j : ℕ) + 1 ≤ (r : ℕ) := Nat.not_lt.mp hr
      have heq : (fun t : ℕ ↦ ySeq t r) =
          fun t : ℕ ↦ coordDescentIter A b x₀ t r := by
        ext t
        dsimp [ySeq]
        exact coordSweepPrefix_apply_of_le A b ((j : ℕ) + 1) hj_succ
          (coordDescentIter A b x₀ t) r hle
      rw [heq]
      exact (tendsto_pi_nhds.mp hxStar) r
  have hySeq_fp : ∀ t : ℕ, negSlopeMax A b j (ySeq t) = posSlopeMax A b j (ySeq t) := by
    intro t
    dsimp [ySeq]
    rw [coordSweepPrefix_succ]
    exact (isCoordFixedPointAt_def A b _ j).mp (coordMin_spec hA b _ j)
  have hneg_lim : Tendsto (fun t : ℕ ↦ negSlopeMax A b j (ySeq t)) atTop
      (𝓝 (negSlopeMax A b j xStar)) :=
    (continuous_negSlopeMax hA b j).continuousAt.tendsto.comp hySeq_conv
  have hpos_lim : Tendsto (fun t : ℕ ↦ posSlopeMax A b j (ySeq t)) atTop
      (𝓝 (posSlopeMax A b j xStar)) :=
    (continuous_posSlopeMax hA b j).continuousAt.tendsto.comp hySeq_conv
  have hpos_lim' : Tendsto (fun t : ℕ ↦ negSlopeMax A b j (ySeq t)) atTop
      (𝓝 (posSlopeMax A b j xStar)) := by
    refine hpos_lim.congr fun t ↦ (hySeq_fp t).symm
  rw [isCoordFixedPointAt_def]
  exact tendsto_nhds_unique hneg_lim hpos_lim'

end

end Papers.arxiv_2403_07004
