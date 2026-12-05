module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.CyclicSignHelpers
public import Mathlib.Data.Real.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Cyclic Sign-Variation Functional $\sigma$ on $\mathcal{O}$ and $\Lambda$

This module develops the integer-valued sign-variation Lyapunov functional $\sigma$ on the open
dense sets $\mathcal{O}$ and $\Lambda \subseteq \mathbb{R}^n$ from Section 3 of Gao–Zhou
(`main.tex` L366–391):

1. **Open dense domains $\mathcal{O}$ (`nonZeroSet`) and $\Lambda$ (`lambdaSet`)**:
   openness (`isOpen_nonZeroSet`, `isOpen_lambdaSet`), nonzero perturbation `perturbToO`, and
   density (`dense_nonZeroSet`, `dense_lambdaSet`).
2. **Sign-variation functional `sigma`**:
   equivalence with `card {i | δ_i x_i x_{i-1} ≤ 0}` on `nonZeroSet`, sign/scaling/reversal
   symmetries (`sigma_neg`, `sigma_smul`, `sigma_comp_reversePerm`), sign-agreement invariance and
   local constancy on `lambdaSet` (`locally_constant_sigma_on_lambdaSet`,
   `continuousOn_sigma_lambdaSet`), oddness, and bounds `1 ≤ sigma x ≤ tildeN n`.
3. **`Fin 3` witnesses**:
   explicit evaluations on `Fin 3` inside `lambdaSet \ nonZeroSet` and outside `lambdaSet`.

## Main declarations

- `Papers.arxiv_2401_08137.nonZeroSet`, `Papers.arxiv_2401_08137.lambdaSet`,
  `Papers.arxiv_2401_08137.perturbToO`, `Papers.arxiv_2401_08137.sigma`.
- `Papers.arxiv_2401_08137.isOpen_nonZeroSet`, `Papers.arxiv_2401_08137.dense_nonZeroSet`,
  `Papers.arxiv_2401_08137.isOpen_lambdaSet`, `Papers.arxiv_2401_08137.dense_lambdaSet`.
- `Papers.arxiv_2401_08137.locally_constant_sigma_on_lambdaSet`,
  `Papers.arxiv_2401_08137.continuousOn_sigma_lambdaSet`,
  `Papers.arxiv_2401_08137.odd_sigma_of_mem_lambdaSet`,
  `Papers.arxiv_2401_08137.one_le_sigma_of_mem_lambdaSet`,
  `Papers.arxiv_2401_08137.sigma_le_tildeN_of_mem_lambdaSet`.

## Source correspondence

Corresponds to `main.tex` (Definition 3.1, L366–391):
`nonZeroSet`, `lambdaSet`, `sigma`, and its topological/parity properties on $\Lambda$.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology

section SignVariationFunctional

/-- The open dense set $\mathcal{O} = \{x \in \mathbb{R}^n \mid \forall i,\, x_i \ne 0\}$ of
vectors with no zero coordinates. -/
def nonZeroSet {n : ℕ} : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, x i ≠ 0}

/-- Defining equality for `nonZeroSet`. -/
theorem nonZeroSet_def (n : ℕ) :
    nonZeroSet (n := n) = {x : Fin n → ℝ | ∀ i : Fin n, x i ≠ 0} := (rfl)

@[simp, grind =]
theorem mem_nonZeroSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonZeroSet ↔ ∀ i : Fin n, x i ≠ 0 := Iff.rfl

/-- `nonZeroSet` is open in `Fin n → ℝ`. -/
theorem isOpen_nonZeroSet (n : ℕ) : IsOpen (nonZeroSet (n := n)) := by
  have heq : nonZeroSet (n := n) = ⋂ i : Fin n, {x : Fin n → ℝ | x i ≠ 0} := by
    ext x
    simp [nonZeroSet_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_apply i)

variable {n : ℕ} [NeZero n]

/-- The open dense domain
$\Lambda = \{x \in \mathbb{R}^n \mid \forall i,\, x_i = 0 \implies \delta_i \delta_{i+1}
x_{i+1} x_{i-1} < 0\}$
on which the cyclic sign-variation functional $\sigma$ extends continuously. -/
def lambdaSet : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    ∀ i : Fin n, x i = 0 →
      feedbackSign i * feedbackSign (ODE.cyclicNext i) *
        x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0}

/-- Defining equality for `lambdaSet`. -/
theorem lambdaSet_def :
    lambdaSet (n := n) =
      {x : Fin n → ℝ |
        ∀ i : Fin n, x i = 0 →
          feedbackSign i * feedbackSign (ODE.cyclicNext i) *
            x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0} := (rfl)

@[simp, grind =]
theorem mem_lambdaSet_iff {x : Fin n → ℝ} :
    x ∈ lambdaSet ↔
      ∀ i : Fin n, x i = 0 →
        feedbackSign i * feedbackSign (ODE.cyclicNext i) *
          x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0 := Iff.rfl

theorem nonZeroSet_subset_lambdaSet : nonZeroSet (n := n) ⊆ lambdaSet := by
  intro x hx i hxi
  exact absurd hxi (hx i)

theorem zero_notMem_lambdaSet : (0 : Fin n → ℝ) ∉ lambdaSet := by
  intro h
  have h0 := h (0 : Fin n) rfl
  simp at h0

theorem ne_zero_of_mem_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) : x ≠ 0 :=
  fun h ↦ zero_notMem_lambdaSet (h ▸ hx)

theorem adjacent_ne_zero_of_mem_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) (i : Fin n) :
    x i ≠ 0 ∨ x (ODE.cyclicNext i) ≠ 0 := by
  by_contra h
  push Not at h
  have hlt := hx i h.1
  rw [h.2, mul_zero, zero_mul] at hlt
  exact lt_irrefl _ hlt

theorem adjacent_pair_ne_zero_of_mem_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) (i : Fin n) :
    (x i, x (ODE.cyclicNext i)) ≠ (0, 0) := by
  intro h
  rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
  exact (adjacent_ne_zero_of_mem_lambdaSet hx i).elim (fun hn ↦ hn h1) (fun hn ↦ hn h2)

/-- `lambdaSet` is open in `Fin n → ℝ`. -/
theorem isOpen_lambdaSet : IsOpen (lambdaSet (n := n)) := by
  have heq : lambdaSet (n := n) =
      ⋂ i : Fin n,
        {x : Fin n → ℝ | x i ≠ 0} ∪
          {x : Fin n → ℝ |
            feedbackSign i * feedbackSign (ODE.cyclicNext i) *
              x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0} := by
    ext x
    simp only [mem_lambdaSet_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq, ne_eq]
    refine forall_congr' fun i ↦ ?_
    tauto
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  refine (isOpen_ne.preimage (continuous_apply i)).union ?_
  have hcont : Continuous (fun x : Fin n → ℝ ↦
      feedbackSign i * feedbackSign (ODE.cyclicNext i) *
        x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) :=
    ((continuous_const.mul (continuous_apply (ODE.cyclicNext i))).mul
      (continuous_apply (ODE.cyclicPrev i)))
  exact isOpen_lt hcont continuous_const

/-- Perturbation of `x : Fin n → ℝ` into `nonZeroSet` replacing each zero coordinate by `ε`. -/
noncomputable def perturbToO {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) (i : Fin n) : ℝ :=
  if x i = 0 then ε else x i

/-- Defining equality for `perturbToO`. -/
theorem perturbToO_def {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) :
    perturbToO x ε = fun i ↦ if x i = 0 then ε else x i := (rfl)

@[simp, grind =]
theorem perturbToO_apply {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) (i : Fin n) :
    perturbToO x ε i = if x i = 0 then ε else x i := (rfl)

theorem mem_nonZeroSet_perturbToO {n : ℕ} (x : Fin n → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    perturbToO x ε ∈ nonZeroSet := fun i ↦ by
  rw [perturbToO_apply]
  split_ifs with h
  · exact hε
  · exact h

theorem dist_perturbToO_le {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) :
    dist (perturbToO x ε) x ≤ |ε| := by
  rw [dist_pi_le_iff (abs_nonneg ε)]
  intro i
  rw [perturbToO_apply, Real.dist_eq]
  split_ifs with h
  · rw [h, sub_zero]
  · rw [sub_self, abs_zero]
    exact abs_nonneg ε

/-- `nonZeroSet` is dense in `Fin n → ℝ`. -/
theorem dense_nonZeroSet {n : ℕ} : Dense (nonZeroSet (n := n)) := by
  rw [Metric.dense_iff]
  intro x r hr
  refine ⟨perturbToO x (r / 2), ?_, mem_nonZeroSet_perturbToO x (half_pos hr).ne'⟩
  rw [Metric.mem_ball]
  have hdist := dist_perturbToO_le x (r / 2)
  rw [abs_of_pos (half_pos hr)] at hdist
  linarith

/-- `lambdaSet` is dense in `Fin n → ℝ`. -/
theorem dense_lambdaSet : Dense (lambdaSet (n := n)) :=
  dense_nonZeroSet.mono nonZeroSet_subset_lambdaSet

/-- The integer-valued cyclic sign-variation Lyapunov functional $\sigma(x)$, equal on
$\mathcal{O}$ to $\mathrm{card}\{i \mid \delta_i x_i x_{i-1} \le 0\}$ and extended continuously to
$\Lambda$ via $\mathrm{card}\{i \mid \delta_i x_i x_{i-1} < 0\} + \mathrm{card}\{i \mid x_i = 0\}$.
-/
noncomputable def sigma (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ feedbackSign i * x i * x (ODE.cyclicPrev i) < 0).card +
  (Finset.univ.filter fun i : Fin n ↦ x i = 0).card

/-- Defining equality for `sigma`. -/
theorem sigma_def (x : Fin n → ℝ) :
    sigma x =
      (Finset.univ.filter fun i : Fin n ↦ feedbackSign i * x i * x (ODE.cyclicPrev i) < 0).card +
      (Finset.univ.filter fun i : Fin n ↦ x i = 0).card := (rfl)

/-- On $\mathcal{O}$, `sigma x` matches Definition 3.1:
`card {i | feedbackSign i * x i * x (cyclicPrev i) ≤ 0}`. -/
theorem sigma_eq_card_le_zero_of_mem_nonZeroSet {x : Fin n → ℝ} (hx : x ∈ nonZeroSet) :
    sigma x =
      (Finset.univ.filter fun i : Fin n ↦
        feedbackSign i * x i * x (ODE.cyclicPrev i) ≤ 0).card := by
  rw [sigma_def]
  have hzero : Finset.univ.filter (fun i : Fin n ↦ x i = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    exact hx i
  rw [hzero, Finset.card_empty, add_zero]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : feedbackSign i * x i * x (ODE.cyclicPrev i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (feedbackSign_ne_zero i) (hx i)) (hx (ODE.cyclicPrev i))
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩

theorem sigma_neg (x : Fin n → ℝ) : sigma (-x) = sigma x := by
  rw [sigma_def, sigma_def]
  congr 1
  · congr 1
    ext i
    simp [mul_neg, neg_mul]
  · congr 1
    ext i
    simp

theorem mem_lambdaSet_neg_iff {x : Fin n → ℝ} : -x ∈ lambdaSet ↔ x ∈ lambdaSet := by
  simp only [mem_lambdaSet_iff, Pi.neg_apply, neg_eq_zero, mul_neg, neg_mul, neg_neg]

theorem sigma_smul {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) : sigma (c • x) = sigma x := by
  rw [sigma_def, sigma_def]
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  congr 1
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
    have hrew : feedbackSign i * (c * x i) * (c * x (ODE.cyclicPrev i)) =
        (c * c) * (feedbackSign i * x i * x (ODE.cyclicPrev i)) := by ring
    rw [hrew, mul_neg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨hc2, h⟩
  · congr 1
    ext i
    simp [hc]

theorem mem_lambdaSet_smul_iff {c : ℝ} (hc : c ≠ 0) {x : Fin n → ℝ} :
    c • x ∈ lambdaSet ↔ x ∈ lambdaSet := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [mem_lambdaSet_iff, Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  have hrew : feedbackSign i * feedbackSign (ODE.cyclicNext i) *
      (c * x (ODE.cyclicNext i)) * (c * x (ODE.cyclicPrev i)) =
      (c * c) * (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
        x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by ring
  rw [hrew, mul_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · linarith
  · intro h
    exact Or.inl ⟨hc2, h⟩

theorem sigma_comp_reversePerm (x : Fin n → ℝ) : sigma (x ∘ reversePerm n) = sigma x := by
  rw [sigma_def, sigma_def]
  congr 1
  · let e : Fin n ≃ Fin n := (reversePerm n).trans (ODE.cyclicNextEquiv n)
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      change feedbackSign (ODE.cyclicNext (reversePerm n i)) *
          x (ODE.cyclicNext (reversePerm n i)) *
          x (ODE.cyclicPrev (ODE.cyclicNext (reversePerm n i))) < 0
      rwa [feedbackSign_cyclicNext_reversePerm, ODE.cyclicPrev_cyclicNext,
        ← reversePerm_cyclicPrev, mul_right_comm]
    · intro a _ b _ h
      exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
      have he : ODE.cyclicNext (reversePerm n (e.symm j)) = j := e.apply_symm_apply j
      have hep : reversePerm n (ODE.cyclicPrev (e.symm j)) = j := by
        rw [reversePerm_cyclicPrev]
        exact he
      have hpr : reversePerm n (e.symm j) = ODE.cyclicPrev j := by
        calc reversePerm n (e.symm j)
            = ODE.cyclicPrev (ODE.cyclicNext (reversePerm n (e.symm j))) :=
                (ODE.cyclicPrev_cyclicNext _).symm
          _ = ODE.cyclicPrev j := congrArg ODE.cyclicPrev he
      have hf : feedbackSign (e.symm j) = feedbackSign j := by
        rw [← feedbackSign_cyclicNext_reversePerm (e.symm j)]
        exact congrArg feedbackSign he
      rw [hf, hpr, hep, mul_right_comm]
      exact hj
  · refine Finset.card_bij (fun i _ ↦ reversePerm n i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro a _ b _ h
      exact (reversePerm n).injective h
    · intro j hj
      exact ⟨reversePerm n j, by simpa using hj, by simp⟩

theorem mem_lambdaSet_comp_reversePerm_iff {x : Fin n → ℝ} :
    (x ∘ reversePerm n) ∈ lambdaSet ↔ x ∈ lambdaSet := by
  have fwd : ∀ y : Fin n → ℝ, y ∈ lambdaSet → (y ∘ reversePerm n) ∈ lambdaSet := by
    intro y hy i hzi
    have h0 : y (reversePerm n i) = 0 := hzi
    have hlt := hy (reversePerm n i) h0
    simp only [Function.comp_apply, reversePerm_cyclicNext, reversePerm_cyclicPrev]
    have hrew : feedbackSign i * feedbackSign (ODE.cyclicNext i) *
        y (ODE.cyclicPrev (reversePerm n i)) * y (ODE.cyclicNext (reversePerm n i)) =
        feedbackSign (reversePerm n i) * feedbackSign (ODE.cyclicNext (reversePerm n i)) *
          y (ODE.cyclicNext (reversePerm n i)) * y (ODE.cyclicPrev (reversePerm n i)) := by
      rw [feedbackSign_reversePerm, feedbackSign_cyclicNext_reversePerm]
      ring
    rwa [hrew]
  exact ⟨fun h ↦ by
    have h2 := fwd (x ∘ reversePerm n) h
    have heq : (x ∘ reversePerm n) ∘ reversePerm n = x := by
      ext i; simp
    rwa [heq] at h2, fwd x⟩

private lemma sigma_eq_sum_indicator (z : Fin n → ℝ) :
    sigma z =
      ∑ i : Fin n,
        ((if feedbackSign i * z i * z (ODE.cyclicPrev i) < 0 then 1 else 0) +
          (if z i = 0 then 1 else 0)) := by
  rw [sigma_def, Finset.sum_add_distrib]
  congr 1 <;>
  · rw [Finset.card_filter]

/-- Any two vectors `x, y ∈ Λ` whose nonzero coordinates of `x` keep the same sign in `y`
have the same `sigma` value. -/
theorem sigma_eq_of_lambdaSet_sign_agree {x y : Fin n → ℝ} (hx : x ∈ lambdaSet)
    (hy : y ∈ lambdaSet) (hagree : ∀ j : Fin n, x j ≠ 0 → 0 < x j * y j) :
    sigma y = sigma x := by
  classical
  rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | hn2
  · exact absurd (NeZero.pos n) (by omega)
  · have hx0 : x (0 : Fin n) ≠ 0 := by
      intro h
      have hlt := hx (0 : Fin n) h
      rw [show ODE.cyclicNext (0 : Fin n) = 0 by ext; simp [hn1], h, mul_zero,
        zero_mul] at hlt
      exact lt_irrefl _ hlt
    have hy0 : y (0 : Fin n) ≠ 0 := fun h ↦ by
      have hp := hagree 0 hx0
      rw [h, mul_zero] at hp
      exact lt_irrefl _ hp
    have heq1 : ∀ z : Fin n → ℝ, z (0 : Fin n) ≠ 0 → sigma z = 1 := fun z hz ↦ by
      rw [sigma_eq_sum_indicator]
      have hu : (Finset.univ : Finset (Fin n)) = {(0 : Fin n)} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by have := i.isLt; omega)
      rw [hu, Finset.sum_singleton]
      have hprev : ODE.cyclicPrev (0 : Fin n) = 0 := by ext; simp [hn1]
      have hneg : feedbackSign (0 : Fin n) * z 0 * z (ODE.cyclicPrev 0) < 0 := by
        rw [hprev, feedbackSign_zero]
        nlinarith [sq_pos_of_ne_zero hz]
      change (if feedbackSign (0 : Fin n) * z 0 * z (ODE.cyclicPrev 0) < 0
          then 1 else 0) + (if z 0 = 0 then 1 else 0) = 1
      simp only [hneg, ↓reduceIte, hz]
    exact (heq1 y hy0).trans (heq1 x hx0).symm
  · let eNeg (z : Fin n → ℝ) (i : Fin n) : ℕ :=
      if feedbackSign i * z i * z (ODE.cyclicPrev i) < 0 then 1 else 0
    let zAt (z : Fin n → ℝ) (i : Fin n) : ℕ := if z i = 0 then 1 else 0
    let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i = 0
    have hZ_next_notMem : ∀ i ∈ Z, ODE.cyclicNext i ∉ Z := by
      intro i hi hnext
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi hnext
      exact (adjacent_ne_zero_of_mem_lambdaSet hx i).elim (fun h ↦ h hi) (fun h ↦ h hnext)
    have hdisj : Disjoint Z (Z.image ODE.cyclicNext) := by
      rw [Finset.disjoint_left]
      intro i hi himg
      rw [Finset.mem_image] at himg
      rcases himg with ⟨j, hj, rfl⟩
      exact hZ_next_notMem j hj hi
    have hsplit_eNeg : ∀ z : Fin n → ℝ,
        (∑ i : Fin n, eNeg z i) =
          (∑ i ∈ Z, eNeg z i) + (∑ i ∈ Z, eNeg z (ODE.cyclicNext i)) +
          (∑ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg z i) := fun z ↦ by
      have hsum_union : (∑ i ∈ Z ∪ Z.image ODE.cyclicNext, eNeg z i) =
          (∑ i ∈ Z, eNeg z i) + (∑ i ∈ Z, eNeg z (ODE.cyclicNext i)) := by
        rw [Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ hab ↦ ODE.cyclicNext_injective hab)]
      rw [← Finset.sum_sdiff (Finset.subset_univ (Z ∪ Z.image ODE.cyclicNext)), hsum_union]
      ring
    have hsplit_zAt : ∀ z : Fin n → ℝ, (∀ i ∉ Z, z i ≠ 0) →
        (∑ i : Fin n, zAt z i) = ∑ i ∈ Z, zAt z i := fun z hnz ↦ by
      rw [← Finset.sum_sdiff (Finset.subset_univ Z)]
      have h0 : ∑ i ∈ Finset.univ \ Z, zAt z i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_sdiff] at hi
        simp [zAt, hnz i hi.2]
      rw [h0, zero_add]
    have hxy_nz : ∀ i ∉ Z, y i ≠ 0 := fun i hi hyi ↦ by
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hp := hagree i hi
      rw [hyi, mul_zero] at hp
      exact lt_irrefl _ hp
    have hxx_nz : ∀ i ∉ Z, x i ≠ 0 := fun i hi ↦ by
      simpa [Z] using hi
    have hblock : ∀ z ∈ ({x, y} : Set (Fin n → ℝ)),
        (∀ j, x j ≠ 0 → 0 < x j * z j) → z ∈ lambdaSet →
        ∀ i ∈ Z, zAt z i + eNeg z i + eNeg z (ODE.cyclicNext i) = 1 := by
      intro z _ hzag _ i hi
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hxi_prev : x (ODE.cyclicPrev i) ≠ 0 := by
        have h := adjacent_ne_zero_of_mem_lambdaSet hx (ODE.cyclicPrev i)
        rw [ODE.cyclicNext_cyclicPrev] at h
        exact h.resolve_right (not_not.mpr hi)
      have hxi_next : x (ODE.cyclicNext i) ≠ 0 :=
        (adjacent_ne_zero_of_mem_lambdaSet hx i).resolve_left (not_not.mpr hi)
      have hzi_prev : z (ODE.cyclicPrev i) ≠ 0 := fun h ↦ by
        have hp := hzag _ hxi_prev; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
      have hzi_next : z (ODE.cyclicNext i) ≠ 0 := fun h ↦ by
        have hp := hzag _ hxi_next; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
      by_cases hzi : z i = 0
      · simp [zAt, eNeg, hzi]
      · have hprod_x : feedbackSign i * feedbackSign (ODE.cyclicNext i) *
            x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0 := hx i hi
        have hprod_z : feedbackSign i * feedbackSign (ODE.cyclicNext i) *
            z (ODE.cyclicNext i) * z (ODE.cyclicPrev i) < 0 := by
          have hp1 := hzag _ hxi_prev
          have hp2 := hzag _ hxi_next
          have hmul : (x (ODE.cyclicNext i) * z (ODE.cyclicNext i)) *
              (x (ODE.cyclicPrev i) * z (ODE.cyclicPrev i)) *
              (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
                z (ODE.cyclicNext i) * z (ODE.cyclicPrev i)) =
              (z (ODE.cyclicNext i) ^ 2 * z (ODE.cyclicPrev i) ^ 2) *
                (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
                  x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by ring
          have hpos_xz : 0 < (x (ODE.cyclicNext i) * z (ODE.cyclicNext i)) *
              (x (ODE.cyclicPrev i) * z (ODE.cyclicPrev i)) := mul_pos hp2 hp1
          have hpos_sq : 0 < z (ODE.cyclicNext i) ^ 2 * z (ODE.cyclicPrev i) ^ 2 :=
            mul_pos (sq_pos_of_ne_zero hzi_next) (sq_pos_of_ne_zero hzi_prev)
          have hneg_rhs : (z (ODE.cyclicNext i) ^ 2 * z (ODE.cyclicPrev i) ^ 2) *
              (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
                x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) < 0 :=
            mul_neg_of_pos_of_neg hpos_sq hprod_x
          rw [← hmul] at hneg_rhs
          exact (mul_neg_iff.mp hneg_rhs).elim (fun h ↦ h.2)
            (fun h ↦ absurd h.1 hpos_xz.not_gt)
        let a := feedbackSign i * z i * z (ODE.cyclicPrev i)
        let b := feedbackSign (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z i
        have hab : a * b < 0 := by
          have hrew : a * b = (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
              z (ODE.cyclicNext i) * z (ODE.cyclicPrev i)) * z i ^ 2 := by
            dsimp [a, b]; ring
          rw [hrew]
          exact mul_neg_of_neg_of_pos hprod_z (sq_pos_of_ne_zero hzi)
        have hprev_eq : ODE.cyclicPrev (ODE.cyclicNext i) = i := ODE.cyclicPrev_cyclicNext i
        have hcases : (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0) := by
          rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inl ⟨ha, hb⟩
        simp only [zAt, eNeg, hzi, ↓reduceIte, hprev_eq, zero_add]
        rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · change (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) = 1
          simp [ha, hb.not_gt]
        · change (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) = 1
          simp [ha.not_gt, hb]
    have hrest : ∀ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg y i = eNeg x i := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_union] at hi
      have hni : i ∉ Z := fun h ↦ hi.2 (Or.inl h)
      have hnprev : ODE.cyclicPrev i ∉ Z := fun h ↦ hi.2 (Or.inr <| Finset.mem_image.mpr
        ⟨ODE.cyclicPrev i, h, ODE.cyclicNext_cyclicPrev i⟩)
      have hxi : x i ≠ 0 := hxx_nz i hni
      have hxprev : x (ODE.cyclicPrev i) ≠ 0 := hxx_nz _ hnprev
      have hpos : 0 < (x i * y i) * (x (ODE.cyclicPrev i) * y (ODE.cyclicPrev i)) :=
        mul_pos (hagree i hxi) (hagree _ hxprev)
      have hy_iff : feedbackSign i * y i * y (ODE.cyclicPrev i) < 0 ↔
          feedbackSign i * x i * x (ODE.cyclicPrev i) < 0 := by
        have h1 : (x i ^ 2 * x (ODE.cyclicPrev i) ^ 2) *
            (feedbackSign i * y i * y (ODE.cyclicPrev i)) =
            ((x i * y i) * (x (ODE.cyclicPrev i) * y (ODE.cyclicPrev i))) *
              (feedbackSign i * x i * x (ODE.cyclicPrev i)) := by ring
        have hsq : 0 < x i ^ 2 * x (ODE.cyclicPrev i) ^ 2 :=
          mul_pos (sq_pos_of_ne_zero hxi) (sq_pos_of_ne_zero hxprev)
        constructor
        · intro hy_neg
          have hmul_neg := mul_neg_of_pos_of_neg hsq hy_neg
          rw [h1] at hmul_neg
          exact (mul_neg_iff.mp hmul_neg).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hpos.not_gt)
        · intro hx_neg
          have hmul_neg := mul_neg_of_pos_of_neg hpos hx_neg
          rw [← h1] at hmul_neg
          exact (mul_neg_iff.mp hmul_neg).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hsq.not_gt)
      simp only [eNeg, hy_iff]
    have hsigma_eq : ∀ z ∈ ({x, y} : Set (Fin n → ℝ)),
        (∀ j, x j ≠ 0 → 0 < x j * z j) → z ∈ lambdaSet →
        (∀ i ∉ Z, z i ≠ 0) →
        sigma z = Z.card + ∑ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg z i := by
      intro z hz hzag hzlam hnz
      rw [sigma_eq_sum_indicator, Finset.sum_add_distrib, hsplit_eNeg z, hsplit_zAt z hnz]
      have hregroup :
          (∑ i ∈ Z, eNeg z i) + (∑ i ∈ Z, eNeg z (ODE.cyclicNext i)) +
            (∑ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg z i) +
            ∑ i ∈ Z, zAt z i =
          (∑ i ∈ Z, (zAt z i + eNeg z i + eNeg z (ODE.cyclicNext i))) +
            ∑ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg z i := by
        simp only [Finset.sum_add_distrib]
        ring
      rw [hregroup]
      congr 1
      calc ∑ i ∈ Z, (zAt z i + eNeg z i + eNeg z (ODE.cyclicNext i))
          = ∑ _i ∈ Z, (1 : ℕ) := Finset.sum_congr rfl fun i hi ↦ hblock z hz hzag hzlam i hi
        _ = Z.card := by simp
    rw [hsigma_eq y (Or.inr rfl) hagree hy hxy_nz,
      hsigma_eq x (Or.inl rfl) (fun j hj ↦ mul_self_pos.mpr hj) hx hxx_nz]
    congr 1
    exact Finset.sum_congr rfl hrest

theorem sigma_perturbToO_eq {x : Fin n → ℝ} (hx : x ∈ lambdaSet) {ε : ℝ} (hε : ε ≠ 0) :
    sigma (perturbToO x ε) = sigma x := by
  refine sigma_eq_of_lambdaSet_sign_agree hx
    (nonZeroSet_subset_lambdaSet (mem_nonZeroSet_perturbToO x hε)) fun j hj ↦ ?_
  simp only [perturbToO_apply, hj, ↓reduceIte]
  exact mul_self_pos.mpr hj

/-- Local constancy of `sigma` on `lambdaSet`: every `x ∈ lambdaSet` has an open neighborhood
`U ⊆ lambdaSet` on which `sigma` is identically equal to `sigma x`. -/
theorem locally_constant_sigma_on_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ lambdaSet ∧ ∀ y ∈ U, sigma y = sigma x := by
  let S : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ j : Fin n, x j ≠ 0 → 0 < x j * y j}
  have hS_open : IsOpen S := by
    have heq : S = ⋂ j : Fin n, {y : Fin n → ℝ | x j ≠ 0 → 0 < x j * y j} := by
      ext y; simp [S]
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    by_cases hj : x j = 0
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, forall_true_left]
      exact isOpen_lt continuous_const (continuous_const.mul (continuous_apply j))
  refine ⟨lambdaSet ∩ S, isOpen_lambdaSet.inter hS_open,
    ⟨hx, fun j hj ↦ mul_self_pos.mpr hj⟩, Set.inter_subset_left, ?_⟩
  rintro y ⟨hy, hyS⟩
  exact sigma_eq_of_lambdaSet_sign_agree hx hy hyS

/-- Continuity of `(sigma · : ℝ)` restricted to `lambdaSet`. -/
theorem continuousOn_sigma_lambdaSet :
    ContinuousOn (fun x : Fin n → ℝ ↦ (sigma x : ℝ)) lambdaSet := by
  intro x hx
  obtain ⟨U, hU_open, hxU, _, hU_const⟩ := locally_constant_sigma_on_lambdaSet hx
  refine (continuousOn_const (c := (sigma x : ℝ)) x hx).congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hxU)] with y hy
  exact congrArg Nat.cast (hU_const y hy)

private lemma odd_card_filter_lt_zero_of_prod_neg {α : Type*} [Fintype α]
    {f : α → ℝ} (hf_ne : ∀ a, f a ≠ 0) (hf_prod : (∏ a : α, f a) < 0) :
    Odd (Finset.univ.filter fun a : α ↦ f a < 0).card := by
  classical
  let k : ℕ := (Finset.univ.filter fun a : α ↦ f a < 0).card
  let sgn : α → ℝ := fun a ↦ if f a < 0 then -1 else 1
  have hfac : ∀ a : α, f a = sgn a * |f a| := fun a ↦ by
    dsimp [sgn]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have hprod_eq : (∏ a : α, f a) = (∏ a : α, sgn a) * ∏ a : α, |f a| := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ hfac a
  have hsgn_prod : (∏ a : α, sgn a) = (-1 : ℝ) ^ k := by
    let F := Finset.univ.filter (fun a : α ↦ f a < 0)
    have h1 : ∏ a : α, sgn a = (∏ a ∈ F, sgn a) * (∏ a ∈ Finset.univ \ F, sgn a) := by
      rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ F)]
    have hF : ∏ a ∈ F, sgn a = (-1 : ℝ) ^ k := by
      calc ∏ a ∈ F, sgn a = ∏ _a ∈ F, (-1 : ℝ) :=
            Finset.prod_congr rfl fun a ha ↦ by
              simp [sgn, (Finset.mem_filter.mp ha).2]
        _ = (-1 : ℝ) ^ F.card := Finset.prod_const (-1)
        _ = (-1 : ℝ) ^ k := rfl
    have hFc : ∏ a ∈ Finset.univ \ F, sgn a = 1 :=
      Finset.prod_eq_one fun a ha ↦ by
        have hnot : ¬ f a < 0 := by
          intro hlt
          exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
        simp [sgn, hnot]
    rw [h1, hF, hFc, mul_one]
  have habs_pos : 0 < ∏ a : α, |f a| :=
    Finset.prod_pos fun a _ ↦ abs_pos.mpr (hf_ne a)
  rw [hprod_eq, hsgn_prod] at hf_prod
  have hneg1 : (-1 : ℝ) ^ k < 0 := by
    rcases mul_neg_iff.mp hf_prod with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h habs_pos.not_gt
    · exact h
  by_contra heven
  rw [Nat.not_odd_iff_even] at heven
  rw [heven.neg_one_pow] at hneg1
  linarith

theorem odd_sigma_of_mem_nonZeroSet {x : Fin n → ℝ} (hx : x ∈ nonZeroSet) : Odd (sigma x) := by
  classical
  rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hx]
  let f : Fin n → ℝ := fun i ↦ feedbackSign i * x i * x (ODE.cyclicPrev i)
  have hf_ne : ∀ i : Fin n, f i ≠ 0 := fun i ↦
    mul_ne_zero (mul_ne_zero (feedbackSign_ne_zero i) (hx i)) (hx (ODE.cyclicPrev i))
  have hprod : (∏ i : Fin n, f i) = -(∏ i : Fin n, x i) ^ 2 := by
    have h1 : (∏ i : Fin n, f i) =
        (∏ i : Fin n, feedbackSign i) * (∏ i : Fin n, x i) *
          (∏ i : Fin n, x (ODE.cyclicPrev i)) := by
      simp only [f, Finset.prod_mul_distrib]
    have hprev : (∏ i : Fin n, x (ODE.cyclicPrev i)) = ∏ i : Fin n, x i :=
      Equiv.prod_comp (ODE.cyclicNextEquiv n).symm x
    rw [h1, prod_feedbackSign, hprev]
    ring
  have hsq : 0 < (∏ i : Fin n, x i) ^ 2 :=
    sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)
  have hprod_neg : (∏ i : Fin n, f i) < 0 := by rw [hprod]; linarith
  have hodd := odd_card_filter_lt_zero_of_prod_neg hf_ne hprod_neg
  have hset : Finset.univ.filter (fun i : Fin n ↦ f i ≤ 0) =
      Finset.univ.filter (fun i : Fin n ↦ f i < 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ lt_of_le_of_ne h (hf_ne i), le_of_lt⟩
  rwa [hset]

theorem one_le_sigma_of_mem_nonZeroSet {x : Fin n → ℝ} (hx : x ∈ nonZeroSet) : 1 ≤ sigma x :=
  Nat.pos_of_ne_zero (odd_sigma_of_mem_nonZeroSet hx).pos.ne'

theorem sigma_le_tildeN_of_mem_nonZeroSet {x : Fin n → ℝ} (hx : x ∈ nonZeroSet) :
    sigma x ≤ tildeN n := by
  refine le_tildeN_of_odd_le (odd_sigma_of_mem_nonZeroSet hx) ?_
  rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hx]
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

theorem odd_sigma_of_mem_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) : Odd (sigma x) := by
  rw [← sigma_perturbToO_eq hx (ε := 1) one_ne_zero]
  exact odd_sigma_of_mem_nonZeroSet (mem_nonZeroSet_perturbToO x one_ne_zero)

theorem one_le_sigma_of_mem_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) : 1 ≤ sigma x :=
  Nat.pos_of_ne_zero (odd_sigma_of_mem_lambdaSet hx).pos.ne'

theorem sigma_le_tildeN_of_mem_lambdaSet {x : Fin n → ℝ} (hx : x ∈ lambdaSet) :
    sigma x ≤ tildeN n := by
  rw [← sigma_perturbToO_eq hx (ε := 1) one_ne_zero]
  exact sigma_le_tildeN_of_mem_nonZeroSet (mem_nonZeroSet_perturbToO x one_ne_zero)

end SignVariationFunctional

section Witnesses

/-- Evaluation of `sigma` on `![1, 1, 1] : Fin 3 → ℝ`. -/
theorem sigma_ones_finThree : sigma (![1, 1, 1] : Fin 3 → ℝ) = 1 := by
  let y : Fin 3 → ℝ := ![1, 1, 1]
  change sigma y = 1; rw [sigma_def]
  have h1 : Finset.univ.filter (fun i : Fin 3 ↦
      feedbackSign i * y i * y (ODE.cyclicPrev i) < 0) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i
    · constructor <;> intro _
      · rfl
      · change feedbackSign (0 : Fin 3) * y 0 * y (ODE.cyclicPrev 0) < 0
        rw [feedbackSign_zero, show ODE.cyclicPrev (0 : Fin 3) = 2 by decide]; norm_num [y]
    · constructor <;> intro h
      · change feedbackSign (1 : Fin 3) * y 1 * y (ODE.cyclicPrev 1) < 0 at h
        rw [show ODE.cyclicPrev (1 : Fin 3) = 0 by decide,
          feedbackSign_of_ne_zero (by decide)] at h; norm_num [y] at h
      · cases h
    · constructor <;> intro h
      · change feedbackSign (2 : Fin 3) * y 2 * y (ODE.cyclicPrev 2) < 0 at h
        rw [show ODE.cyclicPrev (2 : Fin 3) = 1 by decide,
          feedbackSign_of_ne_zero (by decide)] at h; norm_num [y] at h
      · cases h
  have h2 : Finset.univ.filter (fun i : Fin 3 ↦ y i = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [y]
  rw [h1, h2, Finset.card_singleton, Finset.card_empty, add_zero]

/-- Positive witness on `Fin 3 → ℝ` inside `lambdaSet \ nonZeroSet` with `sigma x = 1`. -/
theorem exists_mem_lambdaSet_sigma_one_finThree :
    ∃ x : Fin 3 → ℝ, x ∈ lambdaSet ∧ x ∉ nonZeroSet ∧ sigma x = 1 := by
  let x : Fin 3 → ℝ := ![0, 1, 1]
  have hx_lam : x ∈ lambdaSet := by
    intro i hi
    fin_cases i
    · change feedbackSign (0 : Fin 3) * feedbackSign (ODE.cyclicNext 0) *
          x (ODE.cyclicNext 0) * x (ODE.cyclicPrev 0) < 0
      rw [feedbackSign_zero, show ODE.cyclicNext (0 : Fin 3) = 1 by decide,
        show ODE.cyclicPrev (0 : Fin 3) = 2 by decide,
        feedbackSign_of_ne_zero (by decide)]
      norm_num [x]
    · simp [x] at hi
    · simp [x] at hi
  have hx_not_O : x ∉ nonZeroSet := fun h ↦ h 0 rfl
  have hsig : sigma x = 1 := by
    rw [sigma_def]
    have h1 : Finset.univ.filter (fun i : Fin 3 ↦
        feedbackSign i * x i * x (ODE.cyclicPrev i) < 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      fin_cases i
      · simp [x]
      · change ¬ feedbackSign (1 : Fin 3) * x 1 * x (ODE.cyclicPrev 1) < 0
        rw [show ODE.cyclicPrev (1 : Fin 3) = 0 by decide]
        simp [x]
      · change ¬ feedbackSign (2 : Fin 3) * x 2 * x (ODE.cyclicPrev 2) < 0
        rw [show ODE.cyclicPrev (2 : Fin 3) = 1 by decide,
          feedbackSign_of_ne_zero (by decide)]
        norm_num [x]
    have h2 : Finset.univ.filter (fun i : Fin 3 ↦ x i = 0) = {0} := by
      ext i
      fin_cases i <;> simp [x]
    rw [h1, h2, Finset.card_empty, Finset.card_singleton, zero_add]
  exact ⟨x, hx_lam, hx_not_O, hsig⟩

/-- Negative witness on `Fin 3 → ℝ` outside `lambdaSet`: adjacent zeros fail `lambdaSet`. -/
theorem exists_notMem_lambdaSet_finThree :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x ∉ lambdaSet := by
  refine ⟨![1, 0, 0], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · exact fun h ↦ by
      have hbad := h 1 rfl
      have hn : ODE.cyclicNext (1 : Fin 3) = 2 := by decide
      rw [hn] at hbad
      norm_num at hbad

end Witnesses

end Papers.arxiv_2401_08137
