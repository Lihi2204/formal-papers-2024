module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Hyperspherical Coordinates and Jacobian Weights

Hyperspherical parameterization `ξ : [0, π]^{d-2} × [0, 2π] → 𝕊^{d-1}` (`d ≥ 2`), surjectivity
onto the unit sphere, and equality of trigonometric and Euclidean polar Jacobian weights for
`arXiv:2407.21425v1` (`\label{sec o Laplacach dla gestosci wiki}`).

## Main declarations

* `Papers.«arxiv-2407.21425».polarAngleBox`
* `Papers.«arxiv-2407.21425».hypersphericalToEuclidean`
* `Papers.«arxiv-2407.21425».hypersphericalMap`
* `Papers.«arxiv-2407.21425».exists_mem_polarAngleBox_hypersphericalMap_eq`
* `Papers.«arxiv-2407.21425».surjective_hypersphericalMap`
* `Papers.«arxiv-2407.21425».polarSineWeight`
* `Papers.«arxiv-2407.21425».spherePolarWeight`
* `Papers.«arxiv-2407.21425».polarSineWeight_eq_spherePolarWeight`

## Source correspondence

* `arXiv:2407.21425v1`, Section 3.1.1 (`\label{sec o Laplacach dla gestosci wiki}`), equations
  `\label{wzorek wiki}` and `\label{rozkład sferyczny z gestoscia}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2407_21425

section HypersphericalCoords

/-- The angular box `P = [0, π]^{d-2} × [0, 2π]` in `Fin (d - 1) → ℝ` for hyperspherical
coordinates in `ℝ^d`. -/
def polarAngleBox (d : ℕ) : Set (Fin (d - 1) → ℝ) :=
  {α | (∀ k : Fin (d - 1), k.1 + 1 < d - 1 → α k ∈ Set.Icc 0 Real.pi) ∧
    (∀ k : Fin (d - 1), k.1 + 1 = d - 1 → α k ∈ Set.Icc 0 (2 * Real.pi))}

theorem polarAngleBox_def (d : ℕ) :
    polarAngleBox d =
      {α | (∀ k : Fin (d - 1), k.1 + 1 < d - 1 → α k ∈ Set.Icc 0 Real.pi) ∧
        (∀ k : Fin (d - 1), k.1 + 1 = d - 1 → α k ∈ Set.Icc 0 (2 * Real.pi))} := by
  unfold polarAngleBox; rfl

@[simp, grind =]
theorem mem_polarAngleBox {d : ℕ} {α : Fin (d - 1) → ℝ} :
    α ∈ polarAngleBox d ↔
      (∀ k : Fin (d - 1), k.1 + 1 < d - 1 → α k ∈ Set.Icc 0 Real.pi) ∧
      (∀ k : Fin (d - 1), k.1 + 1 = d - 1 → α k ∈ Set.Icc 0 (2 * Real.pi)) := by
  unfold polarAngleBox; rfl

/-- Representation of `polarAngleBox d` as a product of compact intervals over `Fin (d - 1)`. -/
theorem polarAngleBox_eq_univ_pi (d : ℕ) :
    polarAngleBox d = Set.univ.pi fun k : Fin (d - 1) ↦
      if k.1 + 1 < d - 1 then Set.Icc 0 Real.pi else Set.Icc 0 (2 * Real.pi) := by
  ext α; simp only [mem_polarAngleBox, Set.mem_univ_pi]
  refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · split_ifs with hk
    · exact h1 k hk
    · exact h2 k (by omega)
  · simpa [hk] using h k
  · have hnot : ¬ k.1 + 1 < d - 1 := by omega
    simpa [hnot] using h k

/-- `polarAngleBox d` is compact in `Fin (d - 1) → ℝ`. -/
theorem isCompact_polarAngleBox (d : ℕ) : IsCompact (polarAngleBox d) := by
  rw [polarAngleBox_eq_univ_pi]
  refine isCompact_univ_pi fun _ ↦ ?_
  split_ifs <;> exact isCompact_Icc

/-- `polarAngleBox d` is measurable in `Fin (d - 1) → ℝ`. -/
theorem measurableSet_polarAngleBox (d : ℕ) : MeasurableSet (polarAngleBox d) :=
  (isCompact_polarAngleBox d).isClosed.measurableSet

/-- `polarAngleBox d` has finite Lebesgue measure. -/
theorem volume_polarAngleBox_lt_top (d : ℕ) : volume (polarAngleBox d) < ⊤ :=
  (isCompact_polarAngleBox d).measure_lt_top

/-- Zero belongs to `polarAngleBox d` for every `d`. -/
theorem zero_mem_polarAngleBox (d : ℕ) : (0 : Fin (d - 1) → ℝ) ∈ polarAngleBox d :=
  ⟨fun _ _ ↦ ⟨le_rfl, Real.pi_pos.le⟩, fun _ _ ↦ ⟨le_rfl, by positivity⟩⟩

/-- Recursive characterization of `polarAngleBox (m + 3)` via `Fin.cons` / `Fin.tail`. -/
theorem mem_polarAngleBox_succ {m : ℕ} {α : Fin (m + 2) → ℝ} :
    α ∈ polarAngleBox (m + 3) ↔
      α 0 ∈ Set.Icc 0 Real.pi ∧ (fun j : Fin (m + 1) ↦ α j.succ) ∈ polarAngleBox (m + 2) := by
  dsimp only [polarAngleBox]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 (0 : Fin (m + 2)) (by dsimp; omega),
      fun j hj ↦ h1 j.succ (by simp; omega), fun j hj ↦ h2 j.succ (by simp; omega)⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩; refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · revert hk; exact Fin.cases (fun _ ↦ h0) (fun j hj ↦ h1 j (by simp at hj; omega)) k
  · revert hk
    exact Fin.cases (fun h0' ↦ by simp at h0') (fun j hj ↦ h2 j (by simp at hj; omega)) k

/-- The hyperspherical coordinate transformation `Fin (d - 1) → ℝ` into
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hypersphericalToEuclidean {d : ℕ} (α : Fin (d - 1) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if h : i.1 < d - 1 then
      (∏ j ∈ Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < i.1), Real.sin (α j)) *
        Real.cos (α ⟨i.1, h⟩)
    else ∏ j : Fin (d - 1), Real.sin (α j)

theorem hypersphericalToEuclidean_def {d : ℕ} (α : Fin (d - 1) → ℝ) :
    hypersphericalToEuclidean α = WithLp.toLp 2 fun i : Fin d ↦
      if h : i.1 < d - 1 then
        (∏ j ∈ Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < i.1), Real.sin (α j)) *
          Real.cos (α ⟨i.1, h⟩)
      else ∏ j : Fin (d - 1), Real.sin (α j) := by unfold hypersphericalToEuclidean; rfl

@[simp, grind =]
theorem hypersphericalToEuclidean_apply {d : ℕ} (α : Fin (d - 1) → ℝ) (i : Fin d) :
    hypersphericalToEuclidean α i =
      if h : i.1 < d - 1 then
        (∏ j ∈ Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < i.1), Real.sin (α j)) *
          Real.cos (α ⟨i.1, h⟩)
      else ∏ j : Fin (d - 1), Real.sin (α j) := by unfold hypersphericalToEuclidean; rfl

@[fun_prop]
theorem continuous_hypersphericalToEuclidean {d : ℕ} :
    Continuous (hypersphericalToEuclidean (d := d)) := by
  unfold hypersphericalToEuclidean
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ ?_)
  split_ifs with h <;> fun_prop

@[fun_prop]
theorem measurable_hypersphericalToEuclidean {d : ℕ} :
    Measurable (hypersphericalToEuclidean (d := d)) :=
  continuous_hypersphericalToEuclidean.measurable

/-- The `0`-th coordinate of `hypersphericalToEuclidean α` in dimension `m + 2` is `cos (α 0)`. -/
theorem hypersphericalToEuclidean_zero {m : ℕ} (α : Fin (m + 1) → ℝ) :
    hypersphericalToEuclidean (d := m + 2) α 0 = Real.cos (α 0) := by
  have hlt : (0 : Fin (m + 2)).1 < (m + 2) - 1 := by simp
  simp only [hypersphericalToEuclidean_apply, hlt, dite_true]
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin ((m + 2) - 1) ↦
      j.1 < (0 : Fin (m + 2)).1), Real.sin (α j)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp at hj
  rw [hprod, one_mul]; rfl

/-- The `(k + 1)`-st coordinate of `hypersphericalToEuclidean α` factors out `sin (α 0)`. -/
theorem hypersphericalToEuclidean_succ {m : ℕ} (α : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    hypersphericalToEuclidean (d := m + 2) α k.succ =
      Real.sin (α 0) * hypersphericalToEuclidean (d := m + 1) (fun j ↦ α j.succ) k := by
  by_cases hk : k.1 < m
  · have hk' : (k.succ).1 < (m + 2) - 1 := by simp; omega
    have hk'' : k.1 < (m + 1) - 1 := by omega
    simp only [hypersphericalToEuclidean_apply, hk', hk'', dite_true]
    rw [← mul_assoc]; congr 1
    rw [Finset.prod_filter]
    simp only [Fin.val_succ]
    refine (Fin.prod_univ_succ fun x : Fin (m + 1) ↦
      if x.1 < k.1 + 1 then Real.sin (α x) else 1).trans ?_
    simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ite_true, add_lt_add_iff_right,
      Finset.prod_filter]
    rfl
  · have hk' : ¬ (k.succ).1 < (m + 2) - 1 := by simp; omega
    have hk'' : ¬ k.1 < (m + 1) - 1 := by omega
    simp only [hypersphericalToEuclidean_apply, hk', hk'', dite_false]
    exact Fin.prod_univ_succ (fun j : Fin (m + 1) ↦ Real.sin (α j))

/-- Telescoping Pythagorean identity for partial sums of squares of
`hypersphericalToEuclidean α`. -/
theorem one_sub_sum_sq_hypersphericalToEuclidean {d : ℕ} (α : Fin (d - 1) → ℝ)
    (n : ℕ) (hn : n ≤ d - 1) :
    1 - ∑ j : Fin n, (hypersphericalToEuclidean α ⟨j.1, by omega⟩) ^ 2 =
      ∏ j : Fin n, Real.sin (α ⟨j.1, by omega⟩) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n ≤ d - 1 := by omega
    have hlt : n < d - 1 := by omega
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hsum : (∑ i : Fin n, (hypersphericalToEuclidean α ⟨(Fin.castSucc i).1, by omega⟩) ^ 2) =
        ∑ i : Fin n, (hypersphericalToEuclidean α ⟨i.1, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    have hprod_cast : (∏ i : Fin n, Real.sin (α ⟨(Fin.castSucc i).1, by omega⟩) ^ 2) =
        ∏ i : Fin n, Real.sin (α ⟨i.1, by omega⟩) ^ 2 :=
      Finset.prod_congr rfl fun _ _ ↦ by simp
    have hlast : hypersphericalToEuclidean α ⟨(Fin.last n).1, by omega⟩ =
        (∏ j : Fin n, Real.sin (α ⟨j.1, by omega⟩)) * Real.cos (α ⟨n, hlt⟩) := by
      simp only [Fin.val_last, hypersphericalToEuclidean_apply, hlt, dite_true]; congr 1; symm
      refine Finset.prod_bij (fun (j : Fin n) _ ↦ (⟨j.1, by omega⟩ : Fin (d - 1)))
        (fun _ _ ↦ by simp) (fun _ _ _ _ hij ↦ Fin.ext (Fin.mk.inj hij))
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩
    rw [hsum, hprod_cast, hlast, mul_pow, ← Finset.prod_pow]
    calc 1 - ((∑ i : Fin n, (hypersphericalToEuclidean α ⟨i.1, by omega⟩) ^ 2) +
            (∏ j : Fin n, Real.sin (α ⟨j.1, by omega⟩) ^ 2) * Real.cos (α ⟨n, hlt⟩) ^ 2)
        = (1 - ∑ i : Fin n, (hypersphericalToEuclidean α ⟨i.1, by omega⟩) ^ 2) -
            (∏ j : Fin n, Real.sin (α ⟨j.1, by omega⟩) ^ 2) * Real.cos (α ⟨n, hlt⟩) ^ 2 := by ring
      _ = (∏ j : Fin n, Real.sin (α ⟨j.1, by omega⟩) ^ 2) * (1 - Real.cos (α ⟨n, hlt⟩) ^ 2) := by
          rw [ih hn']; ring
      _ = (∏ i : Fin n, Real.sin (α ⟨i.1, by omega⟩) ^ 2) *
            Real.sin (α ⟨(Fin.last n).1, by omega⟩) ^ 2 := by simp [Fin.val_last, Real.sin_sq]

/-- For `d ≥ 2`, `hypersphericalToEuclidean α` has Euclidean norm `1` for every angle tuple `α`. -/
@[simp]
theorem norm_hypersphericalToEuclidean {d : ℕ} (hd : 2 ≤ d) (α : Fin (d - 1) → ℝ) :
    ‖hypersphericalToEuclidean α‖ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hsq : ‖hypersphericalToEuclidean α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    have hlast : hypersphericalToEuclidean α (Fin.last (m + 1)) =
        ∏ j : Fin (m + 1), Real.sin (α j) := by simp [hypersphericalToEuclidean_apply]
    have hinit := one_sub_sum_sq_hypersphericalToEuclidean α (m + 1) (by omega)
    have hsum_eq : (∑ i : Fin (m + 1), (hypersphericalToEuclidean α (Fin.castSucc i)) ^ 2) =
        ∑ j : Fin (m + 1), (hypersphericalToEuclidean α ⟨j.1, by omega⟩) ^ 2 := rfl
    have hprod_eq : (∏ j : Fin (m + 1), Real.sin (α j)) ^ 2 =
        ∏ j : Fin (m + 1), Real.sin (α ⟨j.1, by omega⟩) ^ 2 := by rw [← Finset.prod_pow]; rfl
    rw [hsum_eq, hlast, hprod_eq]; linarith
  nlinarith [norm_nonneg (hypersphericalToEuclidean α)]

/-- The hyperspherical parameterization into the unit sphere `𝕊^{d-1}` for `d ≥ 2`. -/
noncomputable def hypersphericalMap {d : ℕ} (hd : 2 ≤ d) (α : Fin (d - 1) → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨hypersphericalToEuclidean α,
    mem_sphere_zero_iff_norm.mpr (norm_hypersphericalToEuclidean hd α)⟩

theorem hypersphericalMap_def {d : ℕ} (hd : 2 ≤ d) (α : Fin (d - 1) → ℝ) :
    hypersphericalMap hd α = ⟨hypersphericalToEuclidean α,
      mem_sphere_zero_iff_norm.mpr (norm_hypersphericalToEuclidean hd α)⟩ := by
  unfold hypersphericalMap; rfl

@[simp, grind =]
theorem coe_hypersphericalMap {d : ℕ} (hd : 2 ≤ d) (α : Fin (d - 1) → ℝ) :
    (hypersphericalMap hd α : EuclideanSpace ℝ (Fin d)) = hypersphericalToEuclidean α := by
  unfold hypersphericalMap; rfl

@[fun_prop]
theorem continuous_hypersphericalMap {d : ℕ} (hd : 2 ≤ d) :
    Continuous (hypersphericalMap hd) := continuous_hypersphericalToEuclidean.subtype_mk _

@[fun_prop]
theorem measurable_hypersphericalMap {d : ℕ} (hd : 2 ≤ d) :
    Measurable (hypersphericalMap hd) := (continuous_hypersphericalMap hd).measurable

private lemma exists_angle_mem_Icc_two_pi {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), Real.cos θ = x ∧ Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]; simp [show x * x + y * y = 1 by linarith]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let φ : ℝ := Complex.arg z
  have hcos : Real.cos φ = x := by simpa [φ, z, hz_norm] using Complex.cos_arg hz_ne
  have hsin : Real.sin φ = y := by simpa [φ, z, hz_norm] using Complex.sin_arg z
  by_cases hφ : 0 ≤ φ
  · exact ⟨φ, ⟨hφ, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩, hcos, hsin⟩
  · push Not at hφ
    exact ⟨φ + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩,
      by simpa [Real.cos_add_two_pi] using hcos, by simpa [Real.sin_add_two_pi] using hsin⟩

/-- Every point on the unit sphere `𝕊^{d-1}` (`d ≥ 2`) is the image under `hypersphericalMap hd`
of some angle vector in `polarAngleBox d`. -/
theorem exists_mem_polarAngleBox_hypersphericalMap_eq {d : ℕ} (hd : 2 ≤ d)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ α ∈ polarAngleBox d, hypersphericalMap hd α = ξ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  induction m with
  | zero =>
    have hnorm : ‖(ξ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm
    obtain ⟨θ, hθ, hcos, hsin⟩ := exists_angle_mem_Icc_two_pi hnorm
    exact ⟨fun _ ↦ θ, ⟨fun _ hk ↦ by omega, fun _ _ ↦ hθ⟩, Subtype.ext (by
      ext i; fin_cases i
      · simp [hcos]
      · change hypersphericalToEuclidean (d := 2) (fun _ : Fin 1 ↦ θ) ((0 : Fin 1).succ) = _
        rw [hypersphericalToEuclidean_succ (m := 0)]; simp [hsin])⟩
  | succ m ih =>
    let w : EuclideanSpace ℝ (Fin (m + 3)) := ξ
    have hnorm : ‖w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at hnorm
    set x₀ := w 0
    have htail_nn : 0 ≤ ∑ i : Fin (m + 2), (w i.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hx₀_bd : -1 ≤ x₀ ∧ x₀ ≤ 1 :=
      abs_le.mp (by simpa using Real.sqrt_le_one.mpr (show x₀ ^ 2 ≤ 1 by linarith))
    let θ₀ : ℝ := Real.arccos x₀
    have hθ₀ : θ₀ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x₀, Real.arccos_le_pi x₀⟩
    have hcos_θ₀ : Real.cos θ₀ = x₀ := Real.cos_arccos hx₀_bd.1 hx₀_bd.2
    let v : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 fun i ↦ w i.succ
    have hv_norm : ‖v‖ = Real.sin θ₀ := by
      have hv_sq : ‖v‖ ^ 2 = 1 - x₀ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        change (∑ i : Fin (m + 2), (w i.succ) ^ 2) = 1 - x₀ ^ 2; linarith
      rw [Real.sin_arccos, ← hv_sq, Real.sqrt_sq (norm_nonneg v)]
    by_cases hr : Real.sin θ₀ = 0
    · have hv_zero : v = 0 := norm_eq_zero.mp (hv_norm.trans hr)
      let α : Fin (m + 2) → ℝ := Fin.cons θ₀ (0 : Fin (m + 1) → ℝ)
      refine ⟨α, (mem_polarAngleBox_succ (m := m)).mpr
        (by simpa [α] using ⟨hθ₀, zero_mem_polarAngleBox (m + 2)⟩), Subtype.ext ?_⟩
      ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
      · change hypersphericalToEuclidean (d := (m + 1) + 2) α 0 = x₀
        rw [hypersphericalToEuclidean_zero]; simpa [α] using hcos_θ₀
      · have hwk : w k.succ = 0 := by simpa [v] using congrArg (fun z ↦ z k) hv_zero
        change hypersphericalToEuclidean (d := (m + 1) + 2) α k.succ = w k.succ
        rw [hypersphericalToEuclidean_succ (m := m + 1), hwk]; simp [α, hr]
    · have hr_pos : 0 < Real.sin θ₀ :=
        lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc hθ₀) (Ne.symm hr)
      let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := ⟨(Real.sin θ₀)⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, hv_norm,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr]⟩
      obtain ⟨β, hβ_mem, hβ_eq⟩ := ih (by omega) u
      let α : Fin (m + 2) → ℝ := Fin.cons θ₀ β
      refine ⟨α, (mem_polarAngleBox_succ (m := m)).mpr (by simpa [α] using ⟨hθ₀, hβ_mem⟩),
        Subtype.ext ?_⟩
      ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
      · change hypersphericalToEuclidean (d := (m + 1) + 2) α 0 = x₀
        rw [hypersphericalToEuclidean_zero]; simpa [α] using hcos_θ₀
      · have hu_k : hypersphericalToEuclidean β k = (Real.sin θ₀)⁻¹ * w k.succ := by
          simpa [u, v] using congrArg (fun z : EuclideanSpace ℝ (Fin (m + 2)) ↦ z k)
            (congrArg Subtype.val hβ_eq)
        change hypersphericalToEuclidean (d := (m + 1) + 2) α k.succ = w k.succ
        rw [hypersphericalToEuclidean_succ (m := m + 1)]
        simp only [α, Fin.cons_zero, Fin.cons_succ, hu_k]; field_simp [hr]

@[simp]
theorem hypersphericalMap_image_polarAngleBox {d : ℕ} (hd : 2 ≤ d) :
    hypersphericalMap hd '' polarAngleBox d = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun ξ ↦ exists_mem_polarAngleBox_hypersphericalMap_eq hd ξ

/-- `hypersphericalMap hd` is surjective onto the unit sphere `𝕊^{d-1}`. -/
theorem surjective_hypersphericalMap {d : ℕ} (hd : 2 ≤ d) :
    Function.Surjective (hypersphericalMap hd) := fun ξ ↦
  let ⟨α, _, hα⟩ := exists_mem_polarAngleBox_hypersphericalMap_eq hd ξ; ⟨α, hα⟩

end HypersphericalCoords

section PolarWeights

/-- The trigonometric spherical Jacobian weight
`∏ k : Fin (d - 2), sin(α_k)^{d - 2 - k}` for hyperspherical coordinates in `ℝ^d`. -/
noncomputable def polarSineWeight {d : ℕ} (α : Fin (d - 1) → ℝ) : ℝ :=
  ∏ k : Fin (d - 2), Real.sin (α ⟨k.1, by omega⟩) ^ (d - 2 - k.1)

theorem polarSineWeight_def {d : ℕ} (α : Fin (d - 1) → ℝ) :
    polarSineWeight α = ∏ k : Fin (d - 2), Real.sin (α ⟨k.1, by omega⟩) ^ (d - 2 - k.1) := by
  unfold polarSineWeight; rfl

@[simp]
theorem polarSineWeight_two (α : Fin 1 → ℝ) : polarSineWeight (d := 2) α = 1 := by
  simp [polarSineWeight]

@[simp]
theorem polarSineWeight_succ {m : ℕ} (α : Fin (m + 2) → ℝ) :
    polarSineWeight (d := m + 3) α =
      Real.sin (α 0) ^ (m + 1) * polarSineWeight (d := m + 2) (fun j ↦ α j.succ) := by
  unfold polarSineWeight
  refine (Fin.prod_univ_succ fun k : Fin (m + 1) ↦
    Real.sin (α ⟨k.1, by omega⟩) ^ (m + 1 - k.1)).trans ?_
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right]
  rfl

@[fun_prop]
theorem continuous_polarSineWeight {d : ℕ} : Continuous (polarSineWeight (d := d)) := by
  unfold polarSineWeight; fun_prop

@[fun_prop]
theorem measurable_polarSineWeight {d : ℕ} : Measurable (polarSineWeight (d := d)) :=
  continuous_polarSineWeight.measurable

/-- `polarSineWeight α` is nonnegative whenever `α ∈ polarAngleBox d`. -/
theorem polarSineWeight_nonneg_of_mem_polarAngleBox {d : ℕ} {α : Fin (d - 1) → ℝ}
    (hα : α ∈ polarAngleBox d) : 0 ≤ polarSineWeight α :=
  Finset.prod_nonneg fun k _ ↦
    pow_nonneg (Real.sin_nonneg_of_mem_Icc (hα.1 ⟨k.1, by omega⟩ (by simp; omega))) _

/-- The Euclidean polar Jacobian weight `∏ k : Fin (d - 2), √(1 - ∑_{j ≤ k} ξ_j^2)`. -/
noncomputable def spherePolarWeight {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin (d - 2), Real.sqrt (1 - ∑ j : Fin (k.1 + 1), (ξ ⟨j.1, by omega⟩) ^ 2)

theorem spherePolarWeight_def {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    spherePolarWeight ξ =
      ∏ k : Fin (d - 2), Real.sqrt (1 - ∑ j : Fin (k.1 + 1), (ξ ⟨j.1, by omega⟩) ^ 2) := by
  unfold spherePolarWeight; rfl

@[simp]
theorem spherePolarWeight_two (ξ : EuclideanSpace ℝ (Fin 2)) : spherePolarWeight ξ = 1 := by
  simp [spherePolarWeight]

@[fun_prop]
theorem continuous_spherePolarWeight {d : ℕ} : Continuous (spherePolarWeight (d := d)) := by
  unfold spherePolarWeight; fun_prop

@[fun_prop]
theorem measurable_spherePolarWeight {d : ℕ} : Measurable (spherePolarWeight (d := d)) :=
  continuous_spherePolarWeight.measurable

/-- `spherePolarWeight` is everywhere nonnegative. -/
theorem spherePolarWeight_nonneg {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ spherePolarWeight ξ := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _

private lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    nlinarith [Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi),
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)),
      h0 a (Finset.mem_insert_self a s), h1 a (Finset.mem_insert_self a s)]

/-- For `ξ` on the unit sphere `𝕊^{d-1}`, `spherePolarWeight ξ ≤ 1`. -/
theorem spherePolarWeight_le_one_of_mem_sphere {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : spherePolarWeight ξ ≤ 1 := by
  have hnorm_sq : ∑ i : Fin d, (ξ i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp hξ, one_pow]
  refine finset_prod_le_one_real Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun k _ ↦ ?_
  rw [Real.sqrt_le_one, ← hnorm_sq]
  linarith [show 0 ≤ ∑ j : Fin (k.1 + 1), (ξ ⟨j.1, by omega⟩) ^ 2 from
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

/-- Radial homogeneity rewrite for `spherePolarWeight` at `‖x‖⁻¹ • x` (`x ≠ 0`). -/
theorem spherePolarWeight_norm_inv_smul {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    spherePolarWeight (‖x‖⁻¹ • x) = ∏ k : Fin (d - 2),
      Real.sqrt (1 - (∑ j : Fin (k.1 + 1), (x ⟨j.1, by omega⟩) ^ 2) / ‖x‖ ^ 2) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  unfold spherePolarWeight; refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 2; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (‖x‖⁻¹ * x ⟨j.1, by omega⟩) ^ 2 = (x ⟨j.1, by omega⟩) ^ 2 / ‖x‖ ^ 2
  field_simp [hnorm]

/-- In dimension `d ≥ 3`, `spherePolarWeight` vanishes at `EuclideanSpace.single ⟨0, …⟩ 1`. -/
theorem spherePolarWeight_single_mk_zero {d : ℕ} (hd : 3 ≤ d) :
    spherePolarWeight (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) = 0 :=
  Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) (by simp)

/-- In dimension `d ≥ 3`, `spherePolarWeight` vanishes at `EuclideanSpace.single 0 1`. -/
@[simp]
theorem spherePolarWeight_single_zero {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    spherePolarWeight (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) = 0 :=
  spherePolarWeight_single_mk_zero hd

private lemma prod_prod_fin_initial (m : ℕ) (f : Fin m → ℝ) :
    (∏ k : Fin m, ∏ j : Fin (k.1 + 1), f ⟨j.1, by omega⟩) = ∏ j : Fin m, f j ^ (m - j.1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [Fin.prod_univ_succ]
    conv_rhs => rw [Fin.prod_univ_succ]
    have h0 : (∏ j : Fin ((0 : Fin (m + 1)).1 + 1), f ⟨j.1, by omega⟩) = f 0 := by
      change (∏ j : Fin 1, f ⟨j.1, by omega⟩) = f 0; rw [Fin.prod_univ_one]; rfl
    have hinner : ∀ i : Fin m, (∏ j : Fin ((i.succ).1 + 1), f ⟨j.1, by omega⟩) =
        f 0 * ∏ j : Fin (i.1 + 1), f (Fin.succ ⟨j.1, by omega⟩) := fun i ↦ by
      change (∏ j : Fin ((i.1 + 1) + 1), f ⟨j.1, by omega⟩) = _; rw [Fin.prod_univ_succ]; rfl
    rw [h0]; simp_rw [hinner]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ih (fun j ↦ f j.succ)]
    simp_rw [show ∀ j : Fin m, m + 1 - (j.succ).1 = m - j.1 from fun _ ↦ by simp]
    change f 0 * (f 0 ^ m * _) = f 0 ^ (m + 1) * _; ring

/-- On `polarAngleBox d` (`d ≥ 2`), `polarSineWeight α` equals
`spherePolarWeight (hypersphericalToEuclidean α)`. -/
theorem polarSineWeight_eq_spherePolarWeight {d : ℕ} (hd : 2 ≤ d) {α : Fin (d - 1) → ℝ}
    (hα : α ∈ polarAngleBox d) :
    polarSineWeight α = spherePolarWeight (hypersphericalToEuclidean α) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  dsimp only [spherePolarWeight, polarSineWeight]
  have hfactor : ∀ k : Fin m,
      Real.sqrt (1 - ∑ j : Fin (k.1 + 1), (hypersphericalToEuclidean α ⟨j.1, by omega⟩) ^ 2) =
        ∏ j : Fin (k.1 + 1), Real.sin (α ⟨j.1, by omega⟩) := fun k ↦ by
    rw [one_sub_sum_sq_hypersphericalToEuclidean α (k.1 + 1) (by omega), Finset.prod_pow]
    exact Real.sqrt_sq (Finset.prod_nonneg fun j _ ↦
      Real.sin_nonneg_of_mem_Icc (hα.1 ⟨j.1, by omega⟩ (by simp; omega)))
  simp_rw [hfactor]
  exact (prod_prod_fin_initial m (fun j : Fin m ↦ Real.sin (α ⟨j.1, by omega⟩))).symm

end PolarWeights

end Papers.arxiv_2407_21425
