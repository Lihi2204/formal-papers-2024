module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Tanganelli Castrillón, "An elementary
   proof of the existence and uniqueness of solutions to an initial value problem",
   arXiv:2411.06149, https://arxiv.org/abs/2411.06149. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.06149/README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Sequences
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Dyadic Cauchy–Euler Setup, Uniform Convergence, and Dyadic Limit

Formalization of the problem setup, Definitions 1–3, Lemma 1, Proposition 1, and Lemmas 2–4 of
Luca Tanganelli Castrillón, *An elementary proof of the existence and uniqueness of solutions to an
initial value problem* (`arXiv:2411.06149`, https://arxiv.org/abs/2411.06149).

Given `a, M, L > 0`, `t₀, x₀ ∈ ℝ`, and a function `f : ℝ × ℝ → ℝ` defined on `D ⊂ ℝ²` containing
the closed rectangle `U = [t₀, t₀ + a] × [x₀ - Ma, x₀ + Ma]` on which `f` is bounded by `M` and
`L`-Lipschitz in the `ℓ¹` norm, we formalize (in reduced coordinates `t₀ = 0`, together with the
translation lemma `IsLipschitzBoundedOnRect.shift`):
1. **Rectangle and standing hypotheses** (`rect`, `IsLipschitzBoundedOnRect`).
2. **Dyadic Euler iterates and dyadic grid** (`eulerIter`, `dyadicGrid`, `dense_dyadicGrid`):
   Definitions 1–2 and grid density in `[0, a]`.
3. **A priori estimates and uniform convergence** (`eulerIter_mem_rect`, `abs_eulerIter_sub_le`,
   `eulerConvConst`, `eulerStepErr_le_const_div_two_pow`, `tendsto_eulerIterOnDyadic`,
   `abs_eulerIterOnDyadic_sub_dyadicLimit_le`): Lemma 1 and Proposition 1.
4. **Dyadic limit function** (`dyadicLimit`, `abs_dyadicLimit_sub_le`,
   `dyadicLimit_seq_convergent`, `dyadicLimit_seq_lim_eq`): Definition 3 and Lemmas 2–4.

## Main declarations

- `Papers.«arxiv-2411.06149».rect`, `Papers.«arxiv-2411.06149».IsLipschitzBoundedOnRect`:
  closed rectangle domain and `L`-Lipschitz / `M`-bounded conditions for `f`.
- `Papers.«arxiv-2411.06149».eulerIter`, `Papers.«arxiv-2411.06149».dyadicGrid`,
  `Papers.«arxiv-2411.06149».dense_dyadicGrid`: level-`m` dyadic Euler iterates and dense dyadic
  grid `D ⊂ [0, a]`.
- `Papers.«arxiv-2411.06149».eulerIter_mem_rect`, `Papers.«arxiv-2411.06149».abs_eulerIter_sub_le`:
  Lemma 1 (box invariant and discrete `M`-Lipschitz estimate).
- `Papers.«arxiv-2411.06149».eulerConvConst`,
  `Papers.«arxiv-2411.06149».eulerStepErr_le_const_div_two_pow`,
  `Papers.«arxiv-2411.06149».tendsto_eulerIterOnDyadic`,
  `Papers.«arxiv-2411.06149».abs_eulerIterOnDyadic_sub_dyadicLimit_le`:
  Proposition 1 (uniform convergence of `x_d^m` on `D`).
- `Papers.«arxiv-2411.06149».dyadicLimit`, `Papers.«arxiv-2411.06149».abs_dyadicLimit_sub_le`,
  `Papers.«arxiv-2411.06149».dyadicLimit_seq_convergent`,
  `Papers.«arxiv-2411.06149».dyadicLimit_seq_lim_eq`:
  Definition 3 and Lemmas 2–4.

## Source correspondence

- `main.tex` (Section 1):
  - Setup & rectangle `U`: `rect`, `IsLipschitzBoundedOnRect`.
  - Definitions 1–2 (`defi`): `eulerIter`, `dyadicGrid`, `dense_dyadicGrid`.
  - Lemma 1 (`lemma`): `eulerIter_mem_rect`, `abs_eulerIter_sub_le`.
  - Proposition 1 (`prop`): `eulerConvConst`, `eulerStepErr_le_const_div_two_pow`,
    `tendsto_eulerIterOnDyadic`, `abs_eulerIterOnDyadic_sub_dyadicLimit_le`.
  - Definition 3 (`defi`): `dyadicLimit`.
  - Lemmas 2–4 (`lemma`): `abs_dyadicLimit_sub_le`, `dyadicLimit_seq_convergent`,
    `dyadicLimit_seq_lim_eq`.

-/

public section

open Filter Set Topology

namespace Papers.arxiv_2411_06149

/-! ### Rectangle domain and standing Lipschitz–boundedness conditions -/

/-- The closed rectangle `[t₀, t₀ + a] × [x₀ - M * a, x₀ + M * a]` in `ℝ × ℝ`. -/
@[expose] def rect (t₀ x₀ a M : ℝ) : Set (ℝ × ℝ) :=
  Icc t₀ (t₀ + a) ×ˢ Icc (x₀ - M * a) (x₀ + M * a)

/-- Definitional unfolding of `rect`. -/
lemma rect_def (t₀ x₀ a M : ℝ) :
    rect t₀ x₀ a M = Icc t₀ (t₀ + a) ×ˢ Icc (x₀ - M * a) (x₀ + M * a) := rfl

/-- Membership characterization for `rect`. -/
@[simp, grind =]
lemma mem_rect_iff {t₀ x₀ a M t x : ℝ} :
    (t, x) ∈ rect t₀ x₀ a M ↔ t ∈ Icc t₀ (t₀ + a) ∧ x ∈ Icc (x₀ - M * a) (x₀ + M * a) :=
  Iff.rfl

/-- Standing hypotheses of the initial value problem `x'(t) = f(t, x(t)), x(t₀) = x₀`:
`a, M, L > 0`, `rect t₀ x₀ a M ⊆ D`, `f` is `L`-Lipschitz in the `ℓ¹` norm on `rect t₀ x₀ a M`,
and `|f u| ≤ M` on `rect t₀ x₀ a M`. -/
structure IsLipschitzBoundedOnRect (f : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ))
    (t₀ x₀ a M L : ℝ) : Prop where
  /-- Positive time interval length `a > 0`. -/
  a_pos : 0 < a
  /-- Positive bound `M > 0` on `|f|`. -/
  M_pos : 0 < M
  /-- Positive Lipschitz constant `L > 0`. -/
  L_pos : 0 < L
  /-- The rectangle `[t₀, t₀ + a] × [x₀ - M * a, x₀ + M * a]` is contained in `D`. -/
  subset_domain : rect t₀ x₀ a M ⊆ D
  /-- `f` is `L`-Lipschitz in the `ℓ¹` norm on `rect t₀ x₀ a M`. -/
  lipschitz : ∀ u ∈ rect t₀ x₀ a M, ∀ v ∈ rect t₀ x₀ a M,
    |f u - f v| ≤ L * (|u.1 - v.1| + |u.2 - v.2|)
  /-- `f` is bounded in absolute value by `M` on `rect t₀ x₀ a M`. -/
  bound : ∀ u ∈ rect t₀ x₀ a M, |f u| ≤ M

lemma isLipschitzBoundedOnRect_def (f : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ))
    (t₀ x₀ a M L : ℝ) :
    IsLipschitzBoundedOnRect f D t₀ x₀ a M L ↔
      0 < a ∧ 0 < M ∧ 0 < L ∧ rect t₀ x₀ a M ⊆ D ∧
      (∀ u ∈ rect t₀ x₀ a M, ∀ v ∈ rect t₀ x₀ a M,
        |f u - f v| ≤ L * (|u.1 - v.1| + |u.2 - v.2|)) ∧
      (∀ u ∈ rect t₀ x₀ a M, |f u| ≤ M) :=
  ⟨fun h ↦ ⟨h.a_pos, h.M_pos, h.L_pos, h.subset_domain, h.lipschitz, h.bound⟩,
   fun ⟨ha, hM, hL, hsub, hlip, hbd⟩ ↦ ⟨ha, hM, hL, hsub, hlip, hbd⟩⟩

/-- Translation invariance of `IsLipschitzBoundedOnRect` shifting `t₀` to `0`. -/
lemma IsLipschitzBoundedOnRect.shift {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {t₀ x₀ a M L : ℝ} (h : IsLipschitzBoundedOnRect f D t₀ x₀ a M L) :
    IsLipschitzBoundedOnRect (fun p : ℝ × ℝ ↦ f (p.1 + t₀, p.2))
      {p : ℝ × ℝ | (p.1 + t₀, p.2) ∈ D} 0 x₀ a M L where
  a_pos := h.a_pos
  M_pos := h.M_pos
  L_pos := h.L_pos
  subset_domain := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact h.subset_domain ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
  lipschitz := by
    rintro ⟨t₁, x₁⟩ ⟨ht₁, hx₁⟩ ⟨t₂, x₂⟩ ⟨ht₂, hx₂⟩
    have hu : (t₁ + t₀, x₁) ∈ rect t₀ x₀ a M :=
      ⟨⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩, hx₁⟩
    have hv : (t₂ + t₀, x₂) ∈ rect t₀ x₀ a M :=
      ⟨⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩, hx₂⟩
    simpa [add_sub_add_right_eq_sub] using h.lipschitz _ hu _ hv
  bound := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact h.bound _ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩

/-! ### Dyadic Euler iterates and dyadic grid `D` -/

/-- The level-`m` dyadic Euler polygonal grid values `x_{a k / 2^m}^m`, defined recursively in `k`:
`x_0^m = x_0` and `x_{a(k+1)/2^m}^m = x_{ak/2^m}^m + (a / 2^m) * f (a k / 2^m, x_{ak/2^m}^m)`. -/
@[expose] noncomputable def eulerIter (f : ℝ × ℝ → ℝ) (x₀ a : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    let y := eulerIter f x₀ a m k
    y + (a / (2 : ℝ) ^ m) * f (a * (k : ℝ) / (2 : ℝ) ^ m, y)

@[simp]
lemma eulerIter_zero (f : ℝ × ℝ → ℝ) (x₀ a : ℝ) (m : ℕ) :
    eulerIter f x₀ a m 0 = x₀ := rfl

lemma eulerIter_succ (f : ℝ × ℝ → ℝ) (x₀ a : ℝ) (m k : ℕ) :
    eulerIter f x₀ a m (k + 1) =
      eulerIter f x₀ a m k +
        (a / (2 : ℝ) ^ m) * f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k) := rfl

/-- The dyadic grid `D = { a k / 2 ^ m | 0 ≤ k ≤ 2 ^ m, k m : ℕ }` in `[0, a]`. -/
@[expose] def dyadicGrid (a : ℝ) : Set ℝ :=
  {d : ℝ | ∃ m k : ℕ, k ≤ 2 ^ m ∧ d = a * (k : ℝ) / (2 : ℝ) ^ m}

lemma dyadicGrid_def (a : ℝ) :
    dyadicGrid a = {d : ℝ | ∃ m k : ℕ, k ≤ 2 ^ m ∧ d = a * (k : ℝ) / (2 : ℝ) ^ m} := rfl

@[simp, grind =]
lemma mem_dyadicGrid_iff {a d : ℝ} :
    d ∈ dyadicGrid a ↔ ∃ m k : ℕ, k ≤ 2 ^ m ∧ d = a * (k : ℝ) / (2 : ℝ) ^ m := Iff.rfl

/-- Every point of `dyadicGrid a` lies in `[0, a]` when `0 ≤ a`. -/
lemma dyadicGrid_subset_Icc {a : ℝ} (ha : 0 ≤ a) : dyadicGrid a ⊆ Icc 0 a := by
  rintro d ⟨m, k, hk, rfl⟩
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right ha ((div_le_one (by positivity)).mpr hk_le)

/-- `0` belongs to `dyadicGrid a`. -/
lemma zero_mem_dyadicGrid (a : ℝ) : (0 : ℝ) ∈ dyadicGrid a :=
  ⟨0, 0, by norm_num, by simp⟩

/-- The right endpoint `a` belongs to `dyadicGrid a`. -/
lemma endpoint_mem_dyadicGrid (a : ℝ) : a ∈ dyadicGrid a :=
  ⟨0, 1, by norm_num, by simp⟩

/-- A grid point `a * k / 2^m` lies on all finer dyadic grids `n ≥ m`. -/
lemma exists_dyadic_coord_of_le {a d : ℝ} {m n k : ℕ} (hk : k ≤ 2 ^ m)
    (hd : d = a * (k : ℝ) / (2 : ℝ) ^ m) (hmn : m ≤ n) :
    ∃ j : ℕ, j ≤ 2 ^ n ∧ d = a * (j : ℝ) / (2 : ℝ) ^ n := by
  have hd' : d = 0 + (k : ℝ) * ((a - 0) / (2 : ℝ) ^ m) := by
    rw [hd]
    ring
  obtain ⟨j, hj, heq⟩ := TauCeti.exists_eq_add_mul_div_two_pow_of_le
    (a := (0 : ℝ)) (b := a) (t := d) hk hd' hmn
  refine ⟨j, hj, ?_⟩
  rw [heq]
  ring

/-- Two dyadic grid representations `a * k₁ / 2^m = a * k₂ / 2^m` yield equal indices when
`a ≠ 0`. -/
lemma dyadic_index_eq_of_eq {a : ℝ} (ha : a ≠ 0) {m k₁ k₂ : ℕ}
    (h : a * (k₁ : ℝ) / (2 : ℝ) ^ m = a * (k₂ : ℝ) / (2 : ℝ) ^ m) :
    k₁ = k₂ := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h1 : a * (k₁ : ℝ) = a * (k₂ : ℝ) := by
    calc
      a * (k₁ : ℝ) = (a * (k₁ : ℝ) / (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by field_simp
      _ = (a * (k₂ : ℝ) / (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by rw [h]
      _ = a * (k₂ : ℝ) := by field_simp
  exact_mod_cast mul_left_cancel₀ ha h1

/-- **Density of `dyadicGrid a` in `[0, a]`**. -/
theorem dense_dyadicGrid {a : ℝ} (ha : 0 < a) :
    Dense ((Subtype.val ⁻¹' dyadicGrid a) : Set (Icc 0 a)) := by
  have hsub : {t : Icc 0 a | ∃ n k : ℕ, k ≤ 2 ^ n ∧ (t : ℝ) = 0 + k * ((a - 0) / 2 ^ n)} ⊆
      Subtype.val ⁻¹' dyadicGrid a := by
    rintro t ⟨n, k, hk, ht⟩
    refine ⟨n, k, hk, ?_⟩
    linarith [show 0 + (k : ℝ) * ((a - 0) / 2 ^ n) = a * (k : ℝ) / (2 : ℝ) ^ n by ring]
  exact (TauCeti.dense_setOfPred_eq_add_mul_div_two_pow ha.le).mono hsub

/-- Every point `t ∈ [0, a]` is the limit of a sequence in `dyadicGrid a`. -/
lemma exists_seq_dyadicGrid_tendsto {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc 0 a) :
    ∃ d : ℕ → ℝ, (∀ n, d n ∈ dyadicGrid a) ∧ Tendsto d atTop (nhds t) := by
  have hd : Dense ((Subtype.val ⁻¹' dyadicGrid a) : Set (Icc 0 a)) := dense_dyadicGrid ha
  have hmem : (⟨t, ht⟩ : Icc 0 a) ∈ closure (Subtype.val ⁻¹' dyadicGrid a) := by
    rw [hd.closure_eq]
    trivial
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  refine ⟨fun n ↦ (u n : ℝ), hu_mem, ?_⟩
  exact (continuous_subtype_val.tendsto ⟨t, ht⟩).comp hu_tend

/-- Every point `t ∈ [0, a]` lies between consecutive level-`n` dyadic grid points. -/
lemma exists_dyadic_interval_around {a : ℝ} (ha : 0 < a) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 a) :
    ∃ k : ℕ, k < 2 ^ n ∧
      a * (k : ℝ) / (2 : ℝ) ^ n ≤ t ∧ t ≤ a * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  set h := a / (2 : ℝ) ^ n
  have hh : 0 < h := by positivity
  by_cases hta : t = a
  · refine ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos, ?_, ?_⟩
    · have hk_le : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sub_le (2 ^ n) 1
      rw [hta, mul_div_assoc]
      exact mul_le_of_le_one_right ha.le ((div_le_one (by positivity)).mpr hk_le)
    · have hk1 : ((2 ^ n - 1 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_two_pow (n := n))
      rw [hta, hk1, mul_div_cancel_right₀ _ (by positivity)]
  · have ht_lt : t < a := lt_of_le_of_ne ht.2 hta
    set k := ⌊t / h⌋₊
    have ht_nonneg : 0 ≤ t / h := div_nonneg ht.1 hh.le
    have hk_lt : k < 2 ^ n := by
      rw [Nat.floor_lt ht_nonneg, div_lt_iff₀ hh]
      calc
        t < a := ht_lt
        _ = ((2 ^ n : ℕ) : ℝ) * h := by
            push_cast [h]
            field_simp
    refine ⟨k, hk_lt, ?_, ?_⟩
    · have h1 : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le ht_nonneg)
      linarith [show a * (k : ℝ) / (2 : ℝ) ^ n = (k : ℝ) * h by dsimp [h]; ring]
    · have h2 : t < ((k + 1 : ℕ) : ℝ) * h := by
        have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
        push_cast at this ⊢
        exact this
      linarith [show a * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n =
        ((k + 1 : ℕ) : ℝ) * h by dsimp [h]; ring]

/-! ### Box containment and discrete `M`-Lipschitz estimate -/

/-- Box invariant along the Euler grid: for all `0 ≤ k ≤ 2^m`,
`|x_{ak/2^m}^m - x₀| ≤ M * (a * k / 2^m) ≤ M * a`, so
`(a * k / 2^m, x_{ak/2^m}^m) ∈ rect 0 x₀ a M`. -/
lemma eulerIter_mem_rect {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) (m : ℕ) :
    ∀ k ≤ 2 ^ m,
      |eulerIter f x₀ a m k - x₀| ≤ M * (a * (k : ℝ) / (2 : ℝ) ^ m) ∧
        (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k) ∈ rect 0 x₀ a M := by
  intro k hk
  induction k with
  | zero =>
    have ha_le : (0 : ℝ) ≤ 0 + a := by linarith [hf.a_pos]
    have hrect : (0, x₀) ∈ rect 0 x₀ a M := by
      rw [mem_rect_iff]
      refine ⟨⟨le_rfl, ha_le⟩, ?_, ?_⟩ <;> nlinarith [hf.M_pos.le, hf.a_pos.le]
    simpa using hrect
  | succ k ih =>
    have hk_le : k ≤ 2 ^ m := Nat.le_of_succ_le hk
    obtain ⟨ih_bd, ih_rect⟩ := ih hk_le
    have hf_bd : |f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)| ≤ M :=
      hf.bound _ ih_rect
    have hdiv_nn : 0 ≤ a / (2 : ℝ) ^ m := div_nonneg hf.a_pos.le (by positivity)
    have hstep : |eulerIter f x₀ a m (k + 1) - x₀| ≤
        M * (a * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
      rw [eulerIter_succ]
      calc
        |eulerIter f x₀ a m k +
            a / (2 : ℝ) ^ m * f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k) - x₀|
            = |(eulerIter f x₀ a m k - x₀) +
                a / (2 : ℝ) ^ m * f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)| := by
                ring_nf
        _ ≤ |eulerIter f x₀ a m k - x₀| +
              |a / (2 : ℝ) ^ m * f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)| :=
            abs_add_le _ _
        _ = |eulerIter f x₀ a m k - x₀| +
              (a / (2 : ℝ) ^ m) * |f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)| := by
            rw [abs_mul, abs_of_nonneg hdiv_nn]
        _ ≤ M * (a * (k : ℝ) / (2 : ℝ) ^ m) + (a / (2 : ℝ) ^ m) * M := by gcongr
        _ = M * (a * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by push_cast; ring
    have ht_le : a * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ a := by
      have hk_r : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right hf.a_pos.le ((div_le_one (by positivity)).mpr hk_r)
    have ht_nn : 0 ≤ a * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      have ha_nn : 0 ≤ a := hf.a_pos.le
      positivity
    have ht_le0 : a * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 0 + a := by linarith
    have hMa : M * (a * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ≤ M * a :=
      mul_le_mul_of_nonneg_left ht_le hf.M_pos.le
    have h_abs : |eulerIter f x₀ a m (k + 1) - x₀| ≤ M * a := hstep.trans hMa
    obtain ⟨hx_lo, hx_hi⟩ := abs_sub_le_iff.mp h_abs
    refine ⟨hstep, ?_⟩
    rw [mem_rect_iff]
    exact ⟨⟨ht_nn, ht_le0⟩, ⟨by linarith, by linarith⟩⟩

/-- Discrete `M`-Lipschitz estimate: for all `k₁, k₂ ≤ 2^m`,
`|x_{ak₁/2^m}^m - x_{ak₂/2^m}^m| ≤ M * |a k₁ / 2^m - a k₂ / 2^m|`. -/
lemma abs_eulerIter_sub_le {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) (m : ℕ) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ 2 ^ m → k₂ ≤ 2 ^ m →
      |eulerIter f x₀ a m k₁ - eulerIter f x₀ a m k₂| ≤
        M * |a * (k₁ : ℝ) / (2 : ℝ) ^ m - a * (k₂ : ℝ) / (2 : ℝ) ^ m| := by
  have hmono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ ≤ 2 ^ m →
      |eulerIter f x₀ a m j₂ - eulerIter f x₀ a m j₁| ≤
        M * (a * ((j₂ - j₁ : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
    intro j₁ j₂ hj₁₂ hj₂
    induction j₂ with
    | zero =>
      have hj₁0 : j₁ = 0 := Nat.le_zero.mp hj₁₂
      subst hj₁0
      simp
    | succ j₂ ih =>
      rcases eq_or_lt_of_le hj₁₂ with rfl | hlt
      · simp
      · have hj₁_le : j₁ ≤ j₂ := Nat.lt_succ_iff.mp hlt
        have hj₂_le : j₂ ≤ 2 ^ m := Nat.le_of_succ_le hj₂
        have ih' := ih hj₁_le hj₂_le
        have hrect := (eulerIter_mem_rect hf m j₂ hj₂_le).2
        have hbd : |f (a * (j₂ : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m j₂)| ≤ M :=
          hf.bound _ hrect
        have hdiv_nn : 0 ≤ a / (2 : ℝ) ^ m := div_nonneg hf.a_pos.le (by positivity)
        have hsub : ((j₂ + 1 - j₁ : ℕ) : ℝ) = ((j₂ - j₁ : ℕ) : ℝ) + 1 := by
          have : j₂ + 1 - j₁ = (j₂ - j₁) + 1 := by omega
          rw [this]
          push_cast
          ring
        rw [eulerIter_succ, hsub]
        calc
          |eulerIter f x₀ a m j₂ +
              a / (2 : ℝ) ^ m * f (a * (j₂ : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m j₂) -
              eulerIter f x₀ a m j₁|
              = |(eulerIter f x₀ a m j₂ - eulerIter f x₀ a m j₁) +
                  a / (2 : ℝ) ^ m *
                    f (a * (j₂ : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m j₂)| := by ring_nf
          _ ≤ |eulerIter f x₀ a m j₂ - eulerIter f x₀ a m j₁| +
                |a / (2 : ℝ) ^ m *
                  f (a * (j₂ : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m j₂)| := abs_add_le _ _
          _ = |eulerIter f x₀ a m j₂ - eulerIter f x₀ a m j₁| +
                (a / (2 : ℝ) ^ m) *
                  |f (a * (j₂ : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m j₂)| := by
              rw [abs_mul, abs_of_nonneg hdiv_nn]
          _ ≤ M * (a * ((j₂ - j₁ : ℕ) : ℝ) / (2 : ℝ) ^ m) + (a / (2 : ℝ) ^ m) * M := by gcongr
          _ = M * (a * (((j₂ - j₁ : ℕ) : ℝ) + 1) / (2 : ℝ) ^ m) := by ring
  intro k₁ k₂ hk₁ hk₂
  rcases le_total k₁ k₂ with hle | hle
  · have hdiff := hmono hle hk₂
    have hnonneg : 0 ≤ a * (k₂ : ℝ) / (2 : ℝ) ^ m - a * (k₁ : ℝ) / (2 : ℝ) ^ m := by
      have hk12 : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
      have ha : 0 ≤ a := hf.a_pos.le
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [sub_nonneg, div_le_div_iff_of_pos_right h2]
      exact mul_le_mul_of_nonneg_left hk12 ha
    have hcast : ((k₂ - k₁ : ℕ) : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub hle
    have hrew : a * ((k₂ - k₁ : ℕ) : ℝ) / (2 : ℝ) ^ m =
        |a * (k₁ : ℝ) / (2 : ℝ) ^ m - a * (k₂ : ℝ) / (2 : ℝ) ^ m| := by
      rw [abs_sub_comm, abs_of_nonneg hnonneg, hcast]
      ring
    rwa [abs_sub_comm, ← hrew]
  · have hdiff := hmono hle hk₁
    have hnonneg : 0 ≤ a * (k₁ : ℝ) / (2 : ℝ) ^ m - a * (k₂ : ℝ) / (2 : ℝ) ^ m := by
      have hk21 : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hle
      have ha : 0 ≤ a := hf.a_pos.le
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [sub_nonneg, div_le_div_iff_of_pos_right h2]
      exact mul_le_mul_of_nonneg_left hk21 ha
    have hcast : ((k₁ - k₂ : ℕ) : ℝ) = (k₁ : ℝ) - (k₂ : ℝ) := Nat.cast_sub hle
    have hrew : a * ((k₁ - k₂ : ℕ) : ℝ) / (2 : ℝ) ^ m =
        |a * (k₁ : ℝ) / (2 : ℝ) ^ m - a * (k₂ : ℝ) / (2 : ℝ) ^ m| := by
      rw [abs_of_nonneg hnonneg, hcast]
      ring
    rwa [← hrew]

/-! ### Uniform convergence on the dyadic grid -/

/-- Canonical evaluation of `x_d^m` for `d ∈ dyadicGrid a` whenever `d = a * k / 2^m` (`k ≤ 2^m`),
totalized to `x₀` when `d` is not yet on the level-`m` grid. -/
@[expose] noncomputable def eulerIterOnDyadic (f : ℝ × ℝ → ℝ) (x₀ a : ℝ) (m : ℕ) (d : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ k : ℕ, k ≤ 2 ^ m ∧ d = a * (k : ℝ) / (2 : ℝ) ^ m
      then eulerIter f x₀ a m h.choose
      else x₀

/-- A point `d = a * k / 2^m` (`k ≤ 2^m`) evaluates `eulerIterOnDyadic` directly to
`eulerIter f x₀ a m k` whenever `a ≠ 0`. -/
lemma eulerIterOnDyadic_eq {f : ℝ × ℝ → ℝ} {x₀ a : ℝ} (ha : a ≠ 0) {m k : ℕ} (hk : k ≤ 2 ^ m) :
    eulerIterOnDyadic f x₀ a m (a * (k : ℝ) / (2 : ℝ) ^ m) = eulerIter f x₀ a m k := by
  classical
  have hex : ∃ k' : ℕ, k' ≤ 2 ^ m ∧
      a * (k : ℝ) / (2 : ℝ) ^ m = a * (k' : ℝ) / (2 : ℝ) ^ m := ⟨k, hk, rfl⟩
  rw [eulerIterOnDyadic, dite_eq_left hex]
  congr 1
  exact (dyadic_index_eq_of_eq ha hex.choose_spec.2).symm

/-- First level `m_d` at which `d ∈ dyadicGrid a` appears on level-`m` dyadic grids. -/
@[expose] noncomputable def firstGridLevel (a d : ℝ) : ℕ :=
  by
    classical
    exact if h : ∃ m : ℕ, ∃ k : ℕ, k ≤ 2 ^ m ∧ d = a * (k : ℝ) / (2 : ℝ) ^ m
      then Nat.find h
      else 0

/-- Specification of `firstGridLevel`: `d` lies on the grid at level `firstGridLevel a d`. -/
lemma firstGridLevel_spec {a d : ℝ} (hd : d ∈ dyadicGrid a) :
    ∃ k : ℕ, k ≤ 2 ^ (firstGridLevel a d) ∧
      d = a * (k : ℝ) / (2 : ℝ) ^ (firstGridLevel a d) := by
  classical
  have hex : ∃ m : ℕ, ∃ k : ℕ, k ≤ 2 ^ m ∧ d = a * (k : ℝ) / (2 : ℝ) ^ m := hd
  rw [firstGridLevel, dite_eq_left hex]
  exact Nat.find_spec hex

/-- Minimality of `firstGridLevel`: any level `m` containing `d` satisfies
`firstGridLevel a d ≤ m`. -/
lemma firstGridLevel_le {a d : ℝ} {m k : ℕ} (hk : k ≤ 2 ^ m)
    (hd : d = a * (k : ℝ) / (2 : ℝ) ^ m) : firstGridLevel a d ≤ m := by
  classical
  have hex : ∃ m' : ℕ, ∃ k' : ℕ, k' ≤ 2 ^ m' ∧ d = a * (k' : ℝ) / (2 : ℝ) ^ m' :=
    ⟨m, k, hk, hd⟩
  rw [firstGridLevel, dite_eq_left hex]
  exact Nat.find_min' hex ⟨k, hk, hd⟩

/-- For every `d ∈ dyadicGrid a` and `m ≥ firstGridLevel a d`, `d` has a level-`m` coordinate. -/
lemma exists_dyadic_coord_of_firstGridLevel_le {a d : ℝ} (hd : d ∈ dyadicGrid a) {m : ℕ}
    (hm : firstGridLevel a d ≤ m) :
    ∃ k : ℕ, k ≤ 2 ^ m ∧ d = a * (k : ℝ) / (2 : ℝ) ^ m := by
  obtain ⟨k₀, hk₀, hd₀⟩ := firstGridLevel_spec hd
  exact exists_dyadic_coord_of_le hk₀ hd₀ hm

/-- Uniform convergence constant `C = a * (M + 1) * (exp (a * L) * (1 + a * L) - 1) / 4`. -/
@[expose] noncomputable def eulerConvConst (a M L : ℝ) : ℝ :=
  a * (M + 1) * (Real.exp (a * L) * (1 + a * L) - 1) / 4

/-- Definitional unfolding of `eulerConvConst`. -/
lemma eulerConvConst_def (a M L : ℝ) :
    eulerConvConst a M L = a * (M + 1) * (Real.exp (a * L) * (1 + a * L) - 1) / 4 := rfl

/-- Nonnegativity of `eulerConvConst a M L` when `0 ≤ a, M, L`. -/
lemma eulerConvConst_nonneg {a M L : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    0 ≤ eulerConvConst a M L := by
  have hexp : 1 ≤ Real.exp (a * L) := Real.one_le_exp (mul_nonneg ha hL)
  have hfac : 1 ≤ Real.exp (a * L) * (1 + a * L) := by nlinarith [mul_nonneg ha hL]
  rw [eulerConvConst_def]
  have hdiff : 0 ≤ Real.exp (a * L) * (1 + a * L) - 1 := sub_nonneg.mpr hfac
  positivity

/-- One-step recurrence for `e_{a k / 2^m}^m = |x_{a k / 2^m}^{m+1} - x_{a k / 2^m}^m|`:
`e_{a k / 2^m}^m ≤ e_{a(k-1)/2^m}^m * (1 + a L / 2^m) + a^2 L (M + 1) / 2^(2m + 2)`. -/
private lemma euler_step_recurrence {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) (m k : ℕ) (hk : k + 1 ≤ 2 ^ m) :
    |eulerIter f x₀ a (m + 1) (2 * (k + 1)) - eulerIter f x₀ a m (k + 1)| ≤
      |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k| *
          (1 + a * L / (2 : ℝ) ^ m) +
        a ^ 2 * L * (M + 1) / (2 : ℝ) ^ (2 * m + 2) := by
  have hk_le : k ≤ 2 ^ m := Nat.le_of_succ_le hk
  have h2k_le : 2 * k ≤ 2 ^ (m + 1) := by rw [pow_succ']; omega
  have h2k1_le : 2 * k + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ']; omega
  have heq_m : eulerIter f x₀ a m (k + 1) =
      eulerIter f x₀ a m k +
        (a / (2 : ℝ) ^ m) * f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k) :=
    eulerIter_succ f x₀ a m k
  have h2k_succ : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have heq_m1 : eulerIter f x₀ a (m + 1) (2 * (k + 1)) =
      eulerIter f x₀ a (m + 1) (2 * k) +
        (a / (2 : ℝ) ^ (m + 1)) *
          (f (a * ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1), eulerIter f x₀ a (m + 1) (2 * k)) +
           f (a * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1),
              eulerIter f x₀ a (m + 1) (2 * k + 1))) := by
    rw [h2k_succ, eulerIter_succ, eulerIter_succ]
    ring
  have hpt1 : (a * ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1),
      eulerIter f x₀ a (m + 1) (2 * k)) ∈ rect 0 x₀ a M :=
    (eulerIter_mem_rect hf (m + 1) (2 * k) h2k_le).2
  have hpt2 : (a * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1),
      eulerIter f x₀ a (m + 1) (2 * k + 1)) ∈ rect 0 x₀ a M :=
    (eulerIter_mem_rect hf (m + 1) (2 * k + 1) h2k1_le).2
  have hpt0 : (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k) ∈ rect 0 x₀ a M :=
    (eulerIter_mem_rect hf m k hk_le).2
  have ht_eq : a * ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = a * (k : ℝ) / (2 : ℝ) ^ m := by
    push_cast; rw [pow_succ']; ring
  have hLip1 : |f (a * ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1), eulerIter f x₀ a (m + 1) (2 * k)) -
      f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)| ≤
      L * |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k| := by
    refine (hf.lipschitz _ hpt1 _ hpt0).trans_eq ?_
    dsimp only
    rw [ht_eq, sub_self, abs_zero, zero_add]
  have ht_diff : |a * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) -
      a * (k : ℝ) / (2 : ℝ) ^ m| = a / (2 : ℝ) ^ (m + 1) := by
    have hsub : a * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) -
        a * (k : ℝ) / (2 : ℝ) ^ m = a / (2 : ℝ) ^ (m + 1) := by
      push_cast; rw [pow_succ']; ring
    rw [hsub, abs_of_pos (div_pos hf.a_pos (by positivity))]
  have hx_step : |eulerIter f x₀ a (m + 1) (2 * k + 1) -
      eulerIter f x₀ a (m + 1) (2 * k)| ≤ a / (2 : ℝ) ^ (m + 1) * M := by
    rw [eulerIter_succ, add_sub_cancel_left, abs_mul,
      abs_of_pos (div_pos hf.a_pos (by positivity))]
    exact mul_le_mul_of_nonneg_left (hf.bound _ hpt1) (div_nonneg hf.a_pos.le (by positivity))
  have hLip2 : |f (a * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1),
        eulerIter f x₀ a (m + 1) (2 * k + 1)) -
      f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)| ≤
      L * (a * (M + 1) / (2 : ℝ) ^ (m + 1) +
        |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k|) := by
    refine (hf.lipschitz _ hpt2 _ hpt0).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hf.L_pos.le
    rw [ht_diff]
    have htri : |eulerIter f x₀ a (m + 1) (2 * k + 1) - eulerIter f x₀ a m k| ≤
        |eulerIter f x₀ a (m + 1) (2 * k + 1) - eulerIter f x₀ a (m + 1) (2 * k)| +
        |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k| :=
      abs_sub_le _ _ _
    linarith [show a / (2 : ℝ) ^ (m + 1) + a / (2 : ℝ) ^ (m + 1) * M =
      a * (M + 1) / (2 : ℝ) ^ (m + 1) by ring]
  have hsplit : eulerIter f x₀ a (m + 1) (2 * (k + 1)) - eulerIter f x₀ a m (k + 1) =
      (eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k) +
        (a / (2 : ℝ) ^ (m + 1)) *
          ((f (a * ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1), eulerIter f x₀ a (m + 1) (2 * k)) -
            f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)) +
           (f (a * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1),
              eulerIter f x₀ a (m + 1) (2 * k + 1)) -
            f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k))) := by
    rw [heq_m1, heq_m, pow_succ']
    ring
  have h2p : (0 : ℝ) < a / (2 : ℝ) ^ (m + 1) := div_pos hf.a_pos (by positivity)
  calc
    |eulerIter f x₀ a (m + 1) (2 * (k + 1)) - eulerIter f x₀ a m (k + 1)|
        ≤ |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k| +
            (a / (2 : ℝ) ^ (m + 1)) *
              (|f (a * ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1), eulerIter f x₀ a (m + 1) (2 * k)) -
                  f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)| +
               |f (a * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1),
                    eulerIter f x₀ a (m + 1) (2 * k + 1)) -
                  f (a * (k : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m k)|) := by
          rw [hsplit]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_pos h2p]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) h2p.le
    _ ≤ |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k| +
          (a / (2 : ℝ) ^ (m + 1)) *
            (L * |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k| +
             L * (a * (M + 1) / (2 : ℝ) ^ (m + 1) +
               |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k|)) := by gcongr
    _ = |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k| *
          (1 + a * L / (2 : ℝ) ^ m) +
        a ^ 2 * L * (M + 1) / (2 : ℝ) ^ (2 * m + 2) := by
          rw [pow_succ', show (2 : ℝ) ^ (2 * m + 2) = 4 * ((2 : ℝ) ^ m) ^ 2 by
            rw [pow_add, mul_comm 2 m, pow_mul]; norm_num; ring]
          ring

/-- Uniform error estimate `|x_{ak/2^m}^{m+1} - x_{ak/2^m}^m| ≤ C / 2^m` for all `k ≤ 2^m`. -/
lemma abs_eulerIter_succ_sub_le {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) (m k : ℕ) (hk : k ≤ 2 ^ m) :
    |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k| ≤
      eulerConvConst a M L / (2 : ℝ) ^ m := by
  let α : ℝ := a * L / (2 : ℝ) ^ m
  let β : ℝ := a ^ 2 * L * (M + 1) / (2 : ℝ) ^ (2 * m + 2)
  have hα_pos : 0 < α := div_pos (mul_pos hf.a_pos hf.L_pos) (by positivity)
  have hβ_nonneg : 0 ≤ β := by
    have ha := hf.a_pos.le
    have hL := hf.L_pos.le
    have hM := hf.M_pos.le
    positivity
  have h_geom : ∀ j ≤ 2 ^ m,
      |eulerIter f x₀ a (m + 1) (2 * j) - eulerIter f x₀ a m j| ≤
        β * ∑ i ∈ Finset.range j, (1 + α) ^ i := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ 2 ^ m := Nat.le_of_succ_le hj
      have hstep := euler_step_recurrence hf m j hj
      have ih' := ih hj_le
      calc
        |eulerIter f x₀ a (m + 1) (2 * (j + 1)) - eulerIter f x₀ a m (j + 1)|
            ≤ |eulerIter f x₀ a (m + 1) (2 * j) - eulerIter f x₀ a m j| * (1 + α) + β := hstep
        _ ≤ (β * ∑ i ∈ Finset.range j, (1 + α) ^ i) * (1 + α) + β := by
            have h1α : 0 ≤ 1 + α := by linarith
            gcongr
        _ = β * (1 + ∑ i ∈ Finset.range j, (1 + α) ^ (i + 1)) := by
            rw [mul_assoc, Finset.sum_mul, mul_add]
            simp only [pow_succ]
            ring
        _ = β * ∑ i ∈ Finset.range (j + 1), (1 + α) ^ i := by
            rw [Finset.sum_range_succ']
            simp [add_comm]
  have hsum_le : ∑ i ∈ Finset.range k, (1 + α) ^ i ≤
      ∑ i ∈ Finset.range (2 ^ m + 1), (1 + α) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ_of_le hk))
      (fun _ _ _ ↦ pow_nonneg (by linarith) _)
  have h_sum_eval : ∑ i ∈ Finset.range (2 ^ m + 1), (1 + α) ^ i =
      ((1 + α) ^ (2 ^ m + 1) - 1) / α := by
    rw [geom_sum_eq (by linarith)]
    ring
  have h_exp_bound : (1 + α) ^ (2 ^ m) ≤ Real.exp (a * L) := by
    have h1 : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
    calc
      (1 + α) ^ (2 ^ m) ≤ (Real.exp α) ^ (2 ^ m) :=
        pow_le_pow_left₀ (by linarith) h1 (2 ^ m)
      _ = Real.exp ((2 ^ m : ℕ) * α) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (a * L) := by
          dsimp [α]
          congr 1
          push_cast
          field_simp
  have h_step_le : 1 + α ≤ 1 + a * L := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hdiv : a * L / (2 : ℝ) ^ m ≤ a * L := div_le_self (mul_pos hf.a_pos hf.L_pos).le h2
    linarith
  have h_pow_succ : (1 + α) ^ (2 ^ m + 1) ≤ Real.exp (a * L) * (1 + a * L) := by
    rw [pow_succ]
    exact mul_le_mul h_exp_bound h_step_le (by linarith) (Real.exp_nonneg _)
  calc
    |eulerIter f x₀ a (m + 1) (2 * k) - eulerIter f x₀ a m k|
        ≤ β * ∑ i ∈ Finset.range k, (1 + α) ^ i := h_geom k hk
    _ ≤ β * ∑ i ∈ Finset.range (2 ^ m + 1), (1 + α) ^ i :=
        mul_le_mul_of_nonneg_left hsum_le hβ_nonneg
    _ = β * (((1 + α) ^ (2 ^ m + 1) - 1) / α) := by rw [h_sum_eval]
    _ ≤ β * ((Real.exp (a * L) * (1 + a * L) - 1) / α) := by gcongr
    _ = eulerConvConst a M L / (2 : ℝ) ^ m := by
        dsimp [α, β, eulerConvConst]
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have ha : a ≠ 0 := hf.a_pos.ne'
        have hL : L ≠ 0 := hf.L_pos.ne'
        rw [show (2 : ℝ) ^ (2 * m + 2) = 4 * (2 : ℝ) ^ m * (2 : ℝ) ^ m by
          rw [pow_add, mul_comm 2 m, pow_mul]; norm_num; ring]
        field_simp

/-- Uniform dyadic step bound: for every `d ∈ dyadicGrid a` and `m ≥ firstGridLevel a d`,
`|x_d^{m+1} - x_d^m| ≤ C / 2^m`. -/
theorem eulerStepErr_le_const_div_two_pow {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {d : ℝ} (hd : d ∈ dyadicGrid a) {m : ℕ}
    (hm : firstGridLevel a d ≤ m) :
    |eulerIterOnDyadic f x₀ a (m + 1) d - eulerIterOnDyadic f x₀ a m d| ≤
      eulerConvConst a M L / (2 : ℝ) ^ m := by
  obtain ⟨k, hk, hdk⟩ := exists_dyadic_coord_of_firstGridLevel_le hd hm
  have h2k : 2 * k ≤ 2 ^ (m + 1) := by rw [pow_succ']; omega
  have hd_m1 : d = a * ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
    rw [hdk]
    push_cast
    rw [pow_succ']
    ring
  rw [hdk, eulerIterOnDyadic_eq hf.a_pos.ne' hk]
  rw [← hdk, hd_m1, eulerIterOnDyadic_eq hf.a_pos.ne' h2k]
  exact abs_eulerIter_succ_sub_le hf m k hk

/-- Telescoping bound `|x_d^m - x_d^n| ≤ 2 * C / 2^m` for `firstGridLevel a d ≤ m ≤ n`. -/
lemma abs_eulerIterOnDyadic_sub_le_of_le {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {d : ℝ} (hd : d ∈ dyadicGrid a)
    {m n : ℕ} (hm : firstGridLevel a d ≤ m) (hmn : m ≤ n) :
    |eulerIterOnDyadic f x₀ a m d - eulerIterOnDyadic f x₀ a n d| ≤
      2 * eulerConvConst a M L / (2 : ℝ) ^ m := by
  let C := eulerConvConst a M L
  have hC : 0 ≤ C := eulerConvConst_nonneg hf.a_pos.le hf.M_pos.le hf.L_pos.le
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsum : |eulerIterOnDyadic f x₀ a m d - eulerIterOnDyadic f x₀ a (m + r) d| ≤
      ∑ i ∈ Finset.range r, C / (2 : ℝ) ^ (m + i) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have htri := abs_sub_le (eulerIterOnDyadic f x₀ a m d)
        (eulerIterOnDyadic f x₀ a (m + r) d) (eulerIterOnDyadic f x₀ a (m + (r + 1)) d)
      have hstep := eulerStepErr_le_const_div_two_pow hf hd (m := m + r) (by omega)
      rw [abs_sub_comm] at hstep
      have ih' := ih (Nat.le_add_right m r)
      rw [Finset.sum_range_succ]
      calc
        |eulerIterOnDyadic f x₀ a m d - eulerIterOnDyadic f x₀ a (m + (r + 1)) d|
            ≤ |eulerIterOnDyadic f x₀ a m d - eulerIterOnDyadic f x₀ a (m + r) d| +
              |eulerIterOnDyadic f x₀ a (m + r) d - eulerIterOnDyadic f x₀ a (m + r + 1) d| :=
            htri
        _ ≤ ∑ i ∈ Finset.range r, C / (2 : ℝ) ^ (m + i) + C / (2 : ℝ) ^ (m + r) :=
            add_le_add ih' hstep
  refine hsum.trans ?_
  have hgeom : ∑ i ∈ Finset.range r, C / (2 : ℝ) ^ (m + i) =
      (C / (2 : ℝ) ^ m) * ∑ i ∈ Finset.range r, ((1 / 2 : ℝ) ^ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, one_div_pow]
    ring
  rw [hgeom]
  have hsum_le : ∑ i ∈ Finset.range r, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
    have hrew : (((1 / 2 : ℝ) ^ r - 1) / (1 / 2 - 1)) = 2 - 2 * (1 / 2 : ℝ) ^ r := by ring
    rw [hrew]
    linarith
  calc
    (C / (2 : ℝ) ^ m) * ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ i
        ≤ (C / (2 : ℝ) ^ m) * 2 :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg hC (by positivity))
    _ = 2 * C / (2 : ℝ) ^ m := by ring

/-- The sequence `m ↦ eulerIterOnDyadic f x₀ a m d` is Cauchy for every `d ∈ dyadicGrid a`. -/
lemma cauchySeq_eulerIterOnDyadic {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {d : ℝ} (hd : d ∈ dyadicGrid a) :
    CauchySeq (fun m ↦ eulerIterOnDyadic f x₀ a m d) := by
  let m₀ := firstGridLevel a d
  have h_shift : CauchySeq (fun n ↦ eulerIterOnDyadic f x₀ a (m₀ + n) d) := by
    refine cauchySeq_of_le_geometric_two (C := 2 * eulerConvConst a M L / (2 : ℝ) ^ m₀) fun n ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    have hstep := eulerStepErr_le_const_div_two_pow hf hd (m := m₀ + n) (Nat.le_add_right m₀ n)
    refine hstep.trans_eq ?_
    rw [pow_add]
    ring
  rw [Metric.cauchySeq_iff] at h_shift ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h_shift ε hε
  refine ⟨m₀ + N, fun m hm n hn ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (show m₀ ≤ m by omega)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (show m₀ ≤ n by omega)
  exact hN m' (by omega) n' (by omega)

/-! ### Dyadic limit function `x_d` -/

/-- Limit of the dyadic Euler iterates `lim_{m → ∞} x_d^m` at `d ∈ dyadicGrid a`. -/
@[expose] noncomputable def dyadicLimit (f : ℝ × ℝ → ℝ) (x₀ a d : ℝ) : ℝ :=
  limUnder atTop (fun m ↦ eulerIterOnDyadic f x₀ a m d)

lemma dyadicLimit_def (f : ℝ × ℝ → ℝ) (x₀ a d : ℝ) :
    dyadicLimit f x₀ a d = limUnder atTop (fun m ↦ eulerIterOnDyadic f x₀ a m d) := rfl

/-- Convergence of the dyadic Euler iterates `x_d^m → dyadicLimit f x₀ a d` for every
`d ∈ dyadicGrid a`. -/
theorem tendsto_eulerIterOnDyadic {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {d : ℝ} (hd : d ∈ dyadicGrid a) :
    Tendsto (fun m ↦ eulerIterOnDyadic f x₀ a m d) atTop (nhds (dyadicLimit f x₀ a d)) :=
  (cauchySeq_eulerIterOnDyadic hf hd).tendsto_limUnder

/-- Uniform convergence rate on `dyadicGrid a`: for every `d ∈ dyadicGrid a` and
`m ≥ firstGridLevel a d`, `|x_d^m - x_d| ≤ 2 * C / 2^m` (matching `C / 2^(m - 1)` for
`m ≥ 1`). -/
theorem abs_eulerIterOnDyadic_sub_dyadicLimit_le {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {x₀ a M L : ℝ} (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {d : ℝ}
    (hd : d ∈ dyadicGrid a) {m : ℕ} (hm : firstGridLevel a d ≤ m) :
    |eulerIterOnDyadic f x₀ a m d - dyadicLimit f x₀ a d| ≤
      2 * eulerConvConst a M L / (2 : ℝ) ^ m := by
  have htend : Tendsto (fun n ↦ |eulerIterOnDyadic f x₀ a m d - eulerIterOnDyadic f x₀ a n d|)
      atTop (nhds |eulerIterOnDyadic f x₀ a m d - dyadicLimit f x₀ a d|) :=
    (tendsto_const_nhds.sub (tendsto_eulerIterOnDyadic hf hd)).abs
  have hev : ∀ᶠ n in atTop,
      |eulerIterOnDyadic f x₀ a m d - eulerIterOnDyadic f x₀ a n d| ≤
        2 * eulerConvConst a M L / (2 : ℝ) ^ m := by
    rw [eventually_atTop]
    exact ⟨m, fun n hmn ↦ abs_eulerIterOnDyadic_sub_le_of_le hf hd hm hmn⟩
  exact le_of_tendsto htend hev

@[simp]
lemma dyadicLimit_zero (f : ℝ × ℝ → ℝ) (x₀ a : ℝ) :
    dyadicLimit f x₀ a 0 = x₀ := by
  have hconst : ∀ m, eulerIterOnDyadic f x₀ a m 0 = x₀ := fun m ↦ by
    classical
    have hex : ∃ k : ℕ, k ≤ 2 ^ m ∧ (0 : ℝ) = a * (k : ℝ) / (2 : ℝ) ^ m :=
      ⟨0, Nat.zero_le _, by simp⟩
    rw [eulerIterOnDyadic, dite_eq_left hex]
    by_cases ha : a = 0
    · have hk_val : ∀ k, eulerIter f x₀ 0 m k = x₀ := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => simp [eulerIter_succ, ih]
      simp [ha, hk_val]
    · have h0 : hex.choose = 0 := by
        have hspec := hex.choose_spec.2
        have h_eq : a * (hex.choose : ℝ) / (2 : ℝ) ^ m = 0 := hspec.symm
        have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        rcases div_eq_zero_iff.mp h_eq with hmul | hpow
        · rcases mul_eq_zero.mp hmul with rfl | hkc
          · exact False.elim (ha rfl)
          · exact Nat.cast_eq_zero.mp hkc
        · exact False.elim (h2_ne hpow)
      rw [h0, eulerIter_zero]
  simp_rw [dyadicLimit_def, hconst]
  exact (tendsto_const_nhds (x := x₀) (f := atTop)).limUnder_eq

/-- Discrete `M`-Lipschitz estimate for the dyadic limit: for all `c, d ∈ dyadicGrid a`,
`|x_c - x_d| ≤ M * |c - d|`. -/
theorem abs_dyadicLimit_sub_le {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {c d : ℝ}
    (hc : c ∈ dyadicGrid a) (hd : d ∈ dyadicGrid a) :
    |dyadicLimit f x₀ a c - dyadicLimit f x₀ a d| ≤ M * |c - d| := by
  have htend : Tendsto (fun m ↦ |eulerIterOnDyadic f x₀ a m c - eulerIterOnDyadic f x₀ a m d|)
      atTop (nhds |dyadicLimit f x₀ a c - dyadicLimit f x₀ a d|) :=
    ((tendsto_eulerIterOnDyadic hf hc).sub (tendsto_eulerIterOnDyadic hf hd)).abs
  have hev : ∀ᶠ m in atTop,
      |eulerIterOnDyadic f x₀ a m c - eulerIterOnDyadic f x₀ a m d| ≤ M * |c - d| := by
    rw [eventually_atTop]
    refine ⟨max (firstGridLevel a c) (firstGridLevel a d), fun m hm ↦ ?_⟩
    obtain ⟨k₁, hk₁, hck₁⟩ :=
      exists_dyadic_coord_of_firstGridLevel_le hc (le_trans (le_max_left _ _) hm)
    obtain ⟨k₂, hk₂, hdk₂⟩ :=
      exists_dyadic_coord_of_firstGridLevel_le hd (le_trans (le_max_right _ _) hm)
    rw [hck₁, hdk₂, eulerIterOnDyadic_eq hf.a_pos.ne' hk₁, eulerIterOnDyadic_eq hf.a_pos.ne' hk₂]
    exact abs_eulerIter_sub_le hf m hk₁ hk₂
  exact le_of_tendsto htend hev

/-- If `(d_n)` is a convergent sequence in `dyadicGrid a`, then `(x_{d_n})` converges. -/
theorem dyadicLimit_seq_convergent {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {d : ℕ → ℝ} (hd : ∀ n, d n ∈ dyadicGrid a)
    {t : ℝ} (ht : Tendsto d atTop (nhds t)) :
    ∃ y : ℝ, Tendsto (fun n ↦ dyadicLimit f x₀ a (d n)) atTop (nhds y) := by
  have hc_d : CauchySeq d := ht.cauchySeq
  have hc_x : CauchySeq (fun n ↦ dyadicLimit f x₀ a (d n)) := by
    rw [Metric.cauchySeq_iff] at hc_d ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc_d (ε / M) (div_pos hε hf.M_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |dyadicLimit f x₀ a (d m) - dyadicLimit f x₀ a (d n)|
          ≤ M * |d m - d n| := abs_dyadicLimit_sub_le hf (hd m) (hd n)
      _ < M * (ε / M) := by
          gcongr
          · exact hf.M_pos
          · simpa [Real.dist_eq] using hN m hm n hn
      _ = ε := mul_div_cancel₀ ε hf.M_pos.ne'
  exact ⟨_, hc_x.tendsto_limUnder⟩

/-- If `(c_n), (d_n)` in `dyadicGrid a` converge to the same point `t`, then `(x_{c_n})` and
`(x_{d_n})` converge to the same limit. -/
theorem dyadicLimit_seq_lim_eq {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {c d : ℕ → ℝ}
    (hc : ∀ n, c n ∈ dyadicGrid a) (hd : ∀ n, d n ∈ dyadicGrid a)
    {t : ℝ} (htc : Tendsto c atTop (nhds t)) (htd : Tendsto d atTop (nhds t))
    {yc yd : ℝ} (hyc : Tendsto (fun n ↦ dyadicLimit f x₀ a (c n)) atTop (nhds yc))
    (hyd : Tendsto (fun n ↦ dyadicLimit f x₀ a (d n)) atTop (nhds yd)) :
    yc = yd := by
  have hdiff : Tendsto (fun n ↦ |dyadicLimit f x₀ a (c n) - dyadicLimit f x₀ a (d n)|)
      atTop (nhds |yc - yd|) := (hyc.sub hyd).abs
  have hcd : Tendsto (fun n ↦ M * |c n - d n|) atTop (nhds 0) := by
    have h0 : Tendsto (fun n ↦ c n - d n) atTop (nhds 0) := by
      simpa using htc.sub htd
    simpa using tendsto_const_nhds.mul h0.abs
  have hle : |yc - yd| ≤ 0 := by
    refine le_of_tendsto_of_tendsto hdiff hcd ?_
    exact Eventually.of_forall fun n ↦ abs_dyadicLimit_sub_le hf (hc n) (hd n)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

end Papers.arxiv_2411_06149
