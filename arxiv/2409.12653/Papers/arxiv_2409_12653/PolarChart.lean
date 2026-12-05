module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Hamil, B. C. Lütfüoğlu, M. Merad,
   "Dunkl-Schrodinger Equation in Higher Dimension", arXiv:2409.12653 (v1),
   https://arxiv.org/abs/2409.12653, DOI: https://doi.org/10.1088/1402-4896/ada9b2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12653.Operators
public import Papers.arxiv_2409_12653.PolarCoords
public import Papers.arxiv_2409_12653.Angular

import all Papers.arxiv_2409_12653.Operators
import all Papers.arxiv_2409_12653.PolarCoords
import all Papers.arxiv_2409_12653.Angular
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Angular Wavefunction Family and Smooth Local Polar Coordinate Chart

Constructs the `d`-dimensional separated angular wavefunction family (`polarAngularFactor`,
`polarTotalQuantumL`, `polarTotalEigenfun`) and a smooth (`ContDiffAt ℝ ⊤`) local polar angle
chart (`branchBase`, `branchAngle2`, `polarLocalAngle`) on `EuclideanSpace ℝ (Fin d)` around
any off-hyperplane point `polarToCart d r₀ θ₀` (`0 < r₀`, `∀ j, polarToCart d r₀ θ₀ j ≠ 0`, and
`∀ k, 1 ≤ k.1 → 0 < Real.sin (θ₀ k)`), matching `polarToCart` on a neighborhood of `(r₀, θ₀)`
and transforming coherently under coordinate reflections `coordReflect j` up to `2πℤ`
periodicity.

## Main declarations

* `Papers.arxiv_2409_12653.polarAngularFactor`,
  `Papers.arxiv_2409_12653.polarTotalQuantumL`,
  `Papers.arxiv_2409_12653.polarTotalEigenfun`.
* `Papers.arxiv_2409_12653.branchBase`,
  `Papers.arxiv_2409_12653.branchAngle2`,
  `Papers.arxiv_2409_12653.polarLocalAngle`.
* `Papers.arxiv_2409_12653.polarLocalAngle_polarToCart_nhds`,
  `Papers.arxiv_2409_12653.contDiffAt_polarLocalAngle_of_polar`.

## Source correspondence

`main.tex` (`arXiv:2409.12653v1`), Eqs. (`e5`), (`sol1`),
Tables 1–2.
-/

public section

noncomputable section

open Finset Filter
open scoped Real Topology

namespace Papers.arxiv_2409_12653

section PolarWavefunction

/-- Angular wavefunction factor `Θ_k` at index `k : Fin (d - 1)`: `angularSolFirst` for `k = 0`
and `angularSolAt` for `k ≥ 1`. -/
def polarAngularFactor {d : ℕ} (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    (k : Fin (d - 1)) : ℝ → ℝ :=
  if _ : k.1 = 0 then
    angularSolFirst (μ ⟨0, by omega⟩) (μ ⟨1, by omega⟩) (s ⟨0, by omega⟩) (s ⟨1, by omega⟩) (m k)
  else
    angularSolAt s μ m k

theorem polarAngularFactor_zero {d : ℕ} (hd : 2 ≤ d) (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ) :
    polarAngularFactor s μ m ⟨0, by omega⟩ =
      angularSolFirst (μ ⟨0, by omega⟩) (μ ⟨1, by omega⟩)
        (s ⟨0, by omega⟩) (s ⟨1, by omega⟩) (m ⟨0, by omega⟩) := by
  simp [polarAngularFactor]

theorem polarAngularFactor_of_pos {d : ℕ} (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    {k : Fin (d - 1)} (hk : 1 ≤ k.1) :
    polarAngularFactor s μ m k = angularSolAt s μ m k := by
  have hne : k.1 ≠ 0 := by omega
  simp [polarAngularFactor, hne]

theorem contDiff_polarAngularFactor {d : ℕ} (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    (k : Fin (d - 1)) :
    ContDiff ℝ ⊤ (polarAngularFactor s μ m k) := by
  by_cases hk : k.1 = 0
  · simp only [polarAngularFactor, hk, ↓reduceDIte]
    exact contDiff_angularSolFirst _ _ _ _ _
  · simp only [polarAngularFactor, hk, ↓reduceDIte, angularSolAt_def]
    exact contDiff_angularSolHigher _ _ _ _ _ _

theorem polarAngularFactor_periodic {d : ℕ} (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    (k : Fin (d - 1)) (θ : ℝ) (n : ℤ) :
    polarAngularFactor s μ m k (θ + 2 * (n : ℝ) * Real.pi) =
      polarAngularFactor s μ m k θ := by
  have hcos : Real.cos (θ + 2 * (n : ℝ) * Real.pi) = Real.cos θ := by
    rw [show (2 : ℝ) * (n : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi θ n
  have hsin : Real.sin (θ + 2 * (n : ℝ) * Real.pi) = Real.sin θ := by
    rw [show (2 : ℝ) * (n : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi θ n
  have hcos2 : Real.cos (2 * (θ + 2 * (n : ℝ) * Real.pi)) = Real.cos (2 * θ) := by
    rw [show 2 * (θ + 2 * (n : ℝ) * Real.pi) = 2 * θ + ((2 * n : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_add_int_mul_two_pi (2 * θ) (2 * n)
  by_cases hk : k.1 = 0
  · simp only [polarAngularFactor, hk, ↓reduceDIte, angularSolFirst_apply, hcos, hsin, hcos2]
  · simp only [polarAngularFactor, hk, ↓reduceDIte, angularSolAt_apply, angularSolHigher_apply,
      hcos, hsin, hcos2]

/-- Total angular quantum number `L = ∑_{i=0}^{d-2} ℓ_i` for parity signs `s : Fin d → ℝ`
and angular quantum numbers `m : Fin (d - 1) → ℕ`. -/
def polarTotalQuantumL {d : ℕ} (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ) : ℝ :=
  ∑ i : Fin (d - 1), angularQuantumFamily s m i

theorem polarTotalQuantumL_def {d : ℕ} (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ) :
    polarTotalQuantumL s m = ∑ i : Fin (d - 1), angularQuantumFamily s m i := by rfl

theorem polarTotalQuantumL_nonneg {d : ℕ} (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ) :
    0 ≤ polarTotalQuantumL s m := by
  rw [polarTotalQuantumL_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by have := i.isLt; omega⟩ from Fin.ext hi,
      angularQuantumFamily_zero (by have := i.isLt; omega)]
    exact angularQuantumNumFirst_nonneg _ _ _
  · rw [angularQuantumFamily_of_pos s m (by omega)]
    exact angularQuantumNumHigher_nonneg _ _

theorem two_mul_polarTotalQuantumL {d : ℕ} (hd : 2 ≤ d) (s : Fin d → ℝ) (m : Fin (d - 1) → ℕ) :
    2 * polarTotalQuantumL s m = (twoPartialAngularNat s m (d - 2) : ℝ) := by
  rw [twoPartialAngularNat_eq, polarTotalQuantumL_def, partialAngularSum_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.isLt
  simp [show i.1 ≤ d - 2 by omega]

/-- Total separated wavefunction `U(r) * ∏ k, Θ_k(θ_k)` in polar coordinates `(r, θ)`. -/
def polarTotalEigenfun {d : ℕ} (U : ℝ → ℝ) (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    (r : ℝ) (θ : Fin (d - 1) → ℝ) : ℝ :=
  U r * ∏ k : Fin (d - 1), polarAngularFactor s μ m k (θ k)

theorem polarTotalEigenfun_def {d : ℕ} (U : ℝ → ℝ) (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ)
    (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarTotalEigenfun U s μ m r θ =
      U r * ∏ k : Fin (d - 1), polarAngularFactor s μ m k (θ k) := by rfl

end PolarWavefunction

section PolarCoordinateInverse

theorem polarToCart_params_from_ne {d : ℕ} (hd : 2 ≤ d) {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hx : ∀ j : Fin d, polarToCart d r θ j ≠ 0) :
    r ≠ 0 ∧ (∀ m : Fin (d - 1), Real.cos (θ m) ≠ 0) ∧
      (∀ m : Fin (d - 1), Real.sin (θ m) ≠ 0) := by
  have hx0 := hx ⟨0, by omega⟩
  rw [polarToCart_zero hd] at hx0
  have hx1 := hx ⟨1, by omega⟩
  rw [polarToCart_one hd] at hx1
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hx0), fun m ↦ ?_, fun m ↦ ?_⟩
  · by_cases hm0 : m.1 = 0
    · rw [show m = ⟨0, by omega⟩ from Fin.ext hm0]
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hx0)
    · have hxm := hx ⟨m.1 + 1, by have := m.isLt; omega⟩
      rw [polarToCart_of_two_le r θ (by simp; omega)] at hxm
      simpa [show (⟨m.1 + 1 - 1, by omega⟩ : Fin (d - 1)) = m from by ext; simp] using
        right_ne_zero_of_mul (left_ne_zero_of_mul hxm)
  · by_cases hm0 : m.1 = 0
    · rw [show m = ⟨0, by omega⟩ from Fin.ext hm0]
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hx1)
    · have hne := (prod_ne_zero_iff.mp (right_ne_zero_of_mul hx0)) m (mem_univ m)
      simpa [show 1 ≤ m.1 by omega] using hne

theorem contDiff_euclideanCoord {d : ℕ} (j : Fin d) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) := by
  change ContDiff ℝ ⊤ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  exact ContinuousLinearMap.contDiff _

theorem contDiffAt_finset_prod {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    ContDiffAt ℝ 2 (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert a s ha ih =>
    have heq : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Prefix coordinate sum of squares `∑_{j ≤ k} y_j²` on `EuclideanSpace ℝ (Fin d)`. -/
def polarPrefixSq {d : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, if j.1 ≤ k then (y j) ^ 2 else 0

theorem contDiff_polarPrefixSq {d : ℕ} (k : ℕ) :
    ContDiff ℝ ⊤ (polarPrefixSq (d := d) k) := by
  rw [show polarPrefixSq (d := d) k = fun y ↦ ∑ j : Fin d, if j.1 ≤ k then (y j) ^ 2 else 0
    from rfl]
  refine ContDiff.sum fun j _ ↦ ?_
  by_cases hj : j.1 ≤ k
  · simp only [hj, ↓reduceIte]
    exact ContDiff.pow (contDiff_euclideanCoord j) 2
  · simp only [hj, ↓reduceIte]
    exact contDiff_const

theorem polarPrefixSq_polarToCart {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    polarPrefixSq k (polarToCart d r θ) = (polarScale d r θ ⟨k, hkd⟩) ^ 2 := by
  let θsub : Fin k → ℝ := fun i ↦ θ ⟨i.1, by omega⟩
  let P : ℝ := ∏ l : Fin (d - 1), if k ≤ l.1 then Real.sin (θ l) else 1
  have hsc : polarScale d r θ ⟨k, hkd⟩ = r * P := polarScale_succ r θ (by dsimp; omega)
  have hterm : ∀ j : Fin d, (if j.1 ≤ k then (polarToCart d r θ j) ^ 2 else 0) =
      if hj : j.1 < k + 1 then (r * P) ^ 2 * (polarToCart (k + 1) 1 θsub ⟨j.1, hj⟩) ^ 2
      else 0 := fun j ↦ by
    by_cases hjk : j.1 ≤ k
    · have hjlt : j.1 < k + 1 := by omega
      simp only [hjk, ↓reduceIte, hjlt, ↓reduceDIte]
      have hp := polarToCart_prefix_factor (k₁ := k + 1) (k₂ := d) (by omega) (by omega)
        (θ₁ := θsub) (θ₂ := θ) (fun _ ↦ rfl) ⟨j.1, hjlt⟩
      rw [show k + 1 - 1 = k by omega] at hp
      rw [polarToCart_smul hd r θ j]
      change (r * polarToCart d 1 θ ⟨(⟨j.1, hjlt⟩ : Fin (k + 1)).1, by omega⟩) ^ 2 = _
      rw [hp]
      dsimp only [P]
      ring
    · have hjnot : ¬ j.1 < k + 1 := by omega
      simp [hjk, hjnot]
  rw [polarPrefixSq]
  simp only [hterm]
  let G : ℕ → ℝ := fun n ↦
    if h : n < k + 1 then (r * P) ^ 2 * (polarToCart (k + 1) 1 θsub ⟨n, h⟩) ^ 2 else 0
  change (∑ x : Fin d, G x.1) = polarScale d r θ ⟨k, hkd⟩ ^ 2
  rw [Fin.sum_univ_eq_sum_range]
  have hsub : ∑ x ∈ Finset.range d, G x = ∑ x ∈ Finset.range (k + 1), G x := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ d)) fun x _ hx ↦ ?_
    rw [Finset.mem_range] at hx
    dsimp only [G]
    exact dite_eq_right fun h ↦ absurd h hx
  rw [hsub]
  have hfin : ∑ x ∈ Finset.range (k + 1), G x =
      ∑ j : Fin (k + 1), (r * P) ^ 2 * (polarToCart (k + 1) 1 θsub j) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [G, j.isLt, ↓reduceDIte]
  rw [hfin, ← Finset.mul_sum, sum_sq_polarToCart (d := k + 1) (by omega) 1 θsub,
    one_pow, mul_one, hsc]

theorem polarPrefixSq_coordReflect {d : ℕ} (k : ℕ) (i : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    polarPrefixSq k (coordReflect i y) = polarPrefixSq k y := by
  rw [polarPrefixSq, polarPrefixSq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 ≤ k
  · simp only [hj, ↓reduceIte, coordReflect_apply]
    split_ifs <;> simp
  · simp [hj]

theorem contDiffAt_real_sqrt {y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ ⊤ Real.sqrt y := by
  have hev : Real.sqrt =ᶠ[𝓝 y] fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) := by
    filter_upwards [eventually_gt_nhds hy] with x hx
    exact Real.sqrt_eq_rpow x
  exact (Real.contDiffAt_rpow_const_of_ne hy.ne').congr_of_eventuallyEq hev

/-- Auxiliary two-argument arctangent branch in `(-π/2, 3π/2)`. -/
def branchBase (x y : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x) else Real.arctan (y / x) + Real.pi

/-- Continuous branch of `atan2(y, x)` within `π` of `t₀`. -/
def branchAngle2 (t₀ x y : ℝ) : ℝ :=
  let base := branchBase x y
  let k : ℤ := Int.floor ((t₀ - base + Real.pi) / (2 * Real.pi))
  base + 2 * (k : ℝ) * Real.pi

private lemma branchBase_cos_sin {x y : ℝ} (hx : x ≠ 0) :
    Real.cos (branchBase x y) = x / Real.sqrt (x ^ 2 + y ^ 2) ∧
      Real.sin (branchBase x y) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
  have hsq_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hsqrt_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := hsqrt_pos.ne'
  have hone : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [hx]
  have hsqrt_div : Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / |x| := by
    rw [hone, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  have hcos_atan : Real.cos (Real.arctan (y / x)) = |x| / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Real.cos_arctan, hsqrt_div, one_div, inv_div]
  have hsin_atan : Real.sin (Real.arctan (y / x)) =
      (y / x) * (|x| / Real.sqrt (x ^ 2 + y ^ 2)) := by
    rw [Real.sin_arctan, hsqrt_div]
    field_simp [hsqrt_ne]
  by_cases hxp : 0 < x
  · simp only [branchBase, hxp, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [hcos_atan, abs_of_pos hxp]
    · rw [hsin_atan, abs_of_pos hxp]
      field_simp [hx, hsqrt_ne]
  · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx
    simp only [branchBase, hxp, ↓reduceIte, Real.cos_add_pi, Real.sin_add_pi]
    refine ⟨?_, ?_⟩
    · rw [hcos_atan, abs_of_neg hxn]; ring
    · rw [hsin_atan, abs_of_neg hxn]
      field_simp [hx, hsqrt_ne]

private lemma branchBase_polar {R t : ℝ} (hR : 0 < R) (hcos : Real.cos t ≠ 0) :
    ∃ m : ℤ, t - branchBase (R * Real.cos t) (R * Real.sin t) = 2 * (m : ℝ) * Real.pi := by
  have hx : R * Real.cos t ≠ 0 := mul_ne_zero hR.ne' hcos
  obtain ⟨hc, hs⟩ := branchBase_cos_sin (y := R * Real.sin t) hx
  have hsq : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
    calc (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2
        = R ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = R ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = R ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hR.le] at hc hs
  have hc' : Real.cos (branchBase (R * Real.cos t) (R * Real.sin t)) = Real.cos t := by
    rw [hc]; field_simp [hR.ne']
  have hs' : Real.sin (branchBase (R * Real.cos t) (R * Real.sin t)) = Real.sin t := by
    rw [hs]; field_simp [hR.ne']
  have hsub_sin : Real.sin (t - branchBase (R * Real.cos t) (R * Real.sin t)) = 0 := by
    rw [Real.sin_sub, hs', hc']; ring
  have hsub_cos : Real.cos (t - branchBase (R * Real.cos t) (R * Real.sin t)) = 1 := by
    rw [Real.cos_sub, hc', hs', ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsub_sin
  rw [← hk, Real.cos_int_mul_pi] at hsub_cos
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m, ?_⟩
    push_cast at hk
    linarith
  · exfalso
    rw [zpow_add₀ (by norm_num), zpow_mul] at hsub_cos
    norm_num at hsub_cos

theorem branchAngle2_eq_of_close {t₀ R t : ℝ} (hR : 0 < R) (hcos : Real.cos t ≠ 0)
    (ht_low : t₀ - Real.pi < t) (ht_high : t < t₀ + Real.pi) :
    branchAngle2 t₀ (R * Real.cos t) (R * Real.sin t) = t := by
  obtain ⟨m, hm⟩ := branchBase_polar hR hcos
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hquot_low : (m : ℝ) < (t₀ - branchBase (R * Real.cos t) (R * Real.sin t) + Real.pi) /
      (2 * Real.pi) := by
    rw [lt_div_iff₀ h2pi]
    linarith
  have hquot_high : (t₀ - branchBase (R * Real.cos t) (R * Real.sin t) + Real.pi) /
      (2 * Real.pi) < (m : ℝ) + 1 := by
    rw [div_lt_iff₀ h2pi]
    linarith
  have hfloor : Int.floor ((t₀ - branchBase (R * Real.cos t) (R * Real.sin t) + Real.pi) /
      (2 * Real.pi)) = m :=
    Int.floor_eq_iff.mpr ⟨hquot_low.le, hquot_high⟩
  simp only [branchAngle2, hfloor]
  linarith

theorem branchAngle2_pi_sub {t₀ R t : ℝ} (hR : 0 < R) (hcos : Real.cos t ≠ 0) :
    ∃ n : ℤ, branchAngle2 t₀ (-(R * Real.cos t)) (R * Real.sin t) =
      (Real.pi - t) + 2 * (n : ℝ) * Real.pi := by
  have hcos' : Real.cos (Real.pi - t) ≠ 0 := by rw [Real.cos_pi_sub]; exact neg_ne_zero.mpr hcos
  have hx : -(R * Real.cos t) = R * Real.cos (Real.pi - t) := by rw [Real.cos_pi_sub]; ring
  have hy : R * Real.sin t = R * Real.sin (Real.pi - t) := by rw [Real.sin_pi_sub]
  rw [hx, hy]
  obtain ⟨m, hm⟩ := branchBase_polar hR hcos'
  let k : ℤ := Int.floor ((t₀ - branchBase (R * Real.cos (Real.pi - t))
    (R * Real.sin (Real.pi - t)) + Real.pi) / (2 * Real.pi))
  refine ⟨k - m, ?_⟩
  change branchBase (R * Real.cos (Real.pi - t)) (R * Real.sin (Real.pi - t)) +
    2 * (k : ℝ) * Real.pi = _
  push_cast
  linarith

theorem branchAngle2_neg {t₀ R t : ℝ} (hR : 0 < R) (hcos : Real.cos t ≠ 0) :
    ∃ n : ℤ, branchAngle2 t₀ (R * Real.cos t) (-(R * Real.sin t)) =
      -t + 2 * (n : ℝ) * Real.pi := by
  have hcos' : Real.cos (-t) ≠ 0 := by rwa [Real.cos_neg]
  have hx : R * Real.cos t = R * Real.cos (-t) := by rw [Real.cos_neg]
  have hy : -(R * Real.sin t) = R * Real.sin (-t) := by rw [Real.sin_neg]; ring
  rw [hx, hy]
  obtain ⟨m, hm⟩ := branchBase_polar hR hcos'
  let k : ℤ := Int.floor ((t₀ - branchBase (R * Real.cos (-t))
    (R * Real.sin (-t)) + Real.pi) / (2 * Real.pi))
  refine ⟨k - m, ?_⟩
  change branchBase (R * Real.cos (-t)) (R * Real.sin (-t)) +
    2 * (k : ℝ) * Real.pi = _
  push_cast
  linarith

private lemma contDiffAt_branchBase {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ branchBase p.1 p.2) (x₀, y₀) := by
  have hatan : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.arctan (p.2 / p.1)) (x₀, y₀) :=
    Real.contDiff_arctan.contDiffAt.comp (x₀, y₀)
      (contDiffAt_snd.div contDiffAt_fst hx₀)
  by_cases hxp : 0 < x₀
  · have hev : (fun p : ℝ × ℝ ↦ branchBase p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
        fun p : ℝ × ℝ ↦ Real.arctan (p.2 / p.1) := by
      filter_upwards [continuousAt_fst.tendsto.eventually (eventually_gt_nhds hxp)] with p hp
      simp [branchBase, hp]
    exact hatan.congr_of_eventuallyEq hev
  · have hxn : x₀ < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx₀
    have hev : (fun p : ℝ × ℝ ↦ branchBase p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
        fun p : ℝ × ℝ ↦ Real.arctan (p.2 / p.1) + Real.pi := by
      filter_upwards [continuousAt_fst.tendsto.eventually (eventually_lt_nhds hxn)] with p hp
      simp [branchBase, not_lt.mpr hp.le]
    exact (hatan.add contDiffAt_const).congr_of_eventuallyEq hev

private lemma contDiffAt_branchAngle2 {t₀ x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hnot_half : ∀ m : ℤ, (t₀ - branchBase x₀ y₀ + Real.pi) / (2 * Real.pi) ≠ (m : ℝ)) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ branchAngle2 t₀ p.1 p.2) (x₀, y₀) := by
  let q₀ : ℝ := (t₀ - branchBase x₀ y₀ + Real.pi) / (2 * Real.pi)
  let k : ℤ := Int.floor q₀
  have hk_lt : (k : ℝ) < q₀ := lt_of_le_of_ne (Int.floor_le q₀) (hnot_half k).symm
  have hlt_k1 : q₀ < (k : ℝ) + 1 := Int.lt_floor_add_one q₀
  have hbase_cd := contDiffAt_branchBase (y₀ := y₀) hx₀
  have hq_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (t₀ - branchBase p.1 p.2 + Real.pi) / (2 * Real.pi))
      (x₀, y₀) := by
    have hb_cont := hbase_cd.continuousAt
    fun_prop
  have hev : (fun p : ℝ × ℝ ↦ branchAngle2 t₀ p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
      fun p : ℝ × ℝ ↦ branchBase p.1 p.2 + 2 * (k : ℝ) * Real.pi := by
    filter_upwards [hq_cont.tendsto.eventually ((eventually_gt_nhds hk_lt).and
      (eventually_lt_nhds hlt_k1))] with p ⟨hp1, hp2⟩
    have hfl : Int.floor ((t₀ - branchBase p.1 p.2 + Real.pi) / (2 * Real.pi)) = k :=
      Int.floor_eq_iff.mpr ⟨hp1.le, hp2⟩
    simp only [branchAngle2, hfl]
  exact (hbase_cd.add contDiffAt_const).congr_of_eventuallyEq hev

theorem branchBase_not_half_of_polar {t₀ R t : ℝ} (hR : 0 < R) (hcos : Real.cos t ≠ 0)
    (ht_low : t₀ - Real.pi < t) (ht_high : t < t₀ + Real.pi) :
    ∀ m : ℤ, (t₀ - branchBase (R * Real.cos t) (R * Real.sin t) + Real.pi) /
      (2 * Real.pi) ≠ (m : ℝ) := by
  obtain ⟨k, hk⟩ := branchBase_polar hR hcos
  intro m hm
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h1 : t₀ - branchBase (R * Real.cos t) (R * Real.sin t) + Real.pi =
      (m : ℝ) * (2 * Real.pi) := (div_eq_iff h2pi).mp hm
  have hkm : (2 * ((k - m : ℤ) : ℝ) + 1) * Real.pi = t - t₀ := by
    calc (2 * ((k - m : ℤ) : ℝ) + 1) * Real.pi
        = (2 * (k : ℝ) * Real.pi) - ((m : ℝ) * (2 * Real.pi)) + Real.pi := by push_cast; ring
      _ = (t - branchBase (R * Real.cos t) (R * Real.sin t)) -
            (t₀ - branchBase (R * Real.cos t) (R * Real.sin t) + Real.pi) + Real.pi := by
          rw [← hk, ← h1]
      _ = t - t₀ := by ring
  have habs : |t - t₀| < Real.pi :=
    abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [← hkm, abs_mul, abs_of_pos Real.pi_pos] at habs
  have hlt1 : |2 * ((k - m : ℤ) : ℝ) + 1| < 1 := by nlinarith [Real.pi_pos]
  rcases le_or_gt (k - m) (-1) with hle | hgt
  · have : ((k - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
    have : 1 ≤ |2 * ((k - m : ℤ) : ℝ) + 1| := by
      rw [abs_of_neg (by linarith)]; linarith
    linarith
  · have : (0 : ℝ) ≤ ((k - m : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ k - m)
    have : 1 ≤ |2 * ((k - m : ℤ) : ℝ) + 1| := by
      rw [abs_of_pos (by linarith)]; linarith
    linarith

theorem branchBase_not_half_pi_sub_self {t₀ R : ℝ} (hR : 0 < R)
    (hcos : Real.cos t₀ ≠ 0) (hsin : Real.sin t₀ ≠ 0) :
    ∀ m : ℤ, (t₀ - branchBase (-(R * Real.cos t₀)) (R * Real.sin t₀) + Real.pi) /
      (2 * Real.pi) ≠ (m : ℝ) := by
  have hcos' : Real.cos (Real.pi - t₀) ≠ 0 := by rw [Real.cos_pi_sub]; exact neg_ne_zero.mpr hcos
  have hx : -(R * Real.cos t₀) = R * Real.cos (Real.pi - t₀) := by rw [Real.cos_pi_sub]; ring
  have hy : R * Real.sin t₀ = R * Real.sin (Real.pi - t₀) := by rw [Real.sin_pi_sub]
  rw [hx, hy]
  obtain ⟨k, hk⟩ := branchBase_polar hR hcos'
  intro m hm
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h1 : t₀ - branchBase (R * Real.cos (Real.pi - t₀)) (R * Real.sin (Real.pi - t₀)) + Real.pi =
      (m : ℝ) * (2 * Real.pi) := (div_eq_iff h2pi).mp hm
  have h2t : 2 * (t₀ - ((m - k : ℤ) : ℝ) * Real.pi) = 0 := by
    calc 2 * (t₀ - ((m - k : ℤ) : ℝ) * Real.pi)
        = 2 * t₀ - (m : ℝ) * (2 * Real.pi) + 2 * (k : ℝ) * Real.pi := by push_cast; ring
      _ = 2 * t₀ -
            (t₀ - branchBase (R * Real.cos (Real.pi - t₀)) (R * Real.sin (Real.pi - t₀)) +
              Real.pi) +
            (Real.pi - t₀ - branchBase (R * Real.cos (Real.pi - t₀))
              (R * Real.sin (Real.pi - t₀))) := by
          rw [← h1, ← hk]
      _ = 0 := by ring
  have ht0 : t₀ = ((m - k : ℤ) : ℝ) * Real.pi := by linarith
  exact hsin (by rw [ht0, Real.sin_int_mul_pi])

theorem branchBase_not_half_neg_self {t₀ R : ℝ} (hR : 0 < R) (hcos : Real.cos t₀ ≠ 0) :
    ∀ m : ℤ, (t₀ - branchBase (R * Real.cos t₀) (-(R * Real.sin t₀)) + Real.pi) /
      (2 * Real.pi) ≠ (m : ℝ) := by
  have hcos' : Real.cos (-t₀) ≠ 0 := by rwa [Real.cos_neg]
  have hx : R * Real.cos t₀ = R * Real.cos (-t₀) := by rw [Real.cos_neg]
  have hy : -(R * Real.sin t₀) = R * Real.sin (-t₀) := by rw [Real.sin_neg]; ring
  rw [hx, hy]
  intro m hm
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h1 : t₀ - branchBase (R * Real.cos (-t₀)) (R * Real.sin (-t₀)) + Real.pi =
      (m : ℝ) * (2 * Real.pi) := (div_eq_iff h2pi).mp hm
  obtain ⟨hc_b, _⟩ := branchBase_cos_sin (y := R * Real.sin (-t₀)) (mul_ne_zero hR.ne' hcos')
  have hsq : (R * Real.cos (-t₀)) ^ 2 + (R * Real.sin (-t₀)) ^ 2 = R ^ 2 := by
    calc (R * Real.cos (-t₀)) ^ 2 + (R * Real.sin (-t₀)) ^ 2
        = R ^ 2 * (Real.cos (-t₀) ^ 2 + Real.sin (-t₀) ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hR.le] at hc_b
  have hc_b' : Real.cos (branchBase (R * Real.cos (-t₀)) (R * Real.sin (-t₀))) = Real.cos t₀ := by
    rw [hc_b, Real.cos_neg]; field_simp [hR.ne']
  have hshift : branchBase (R * Real.cos (-t₀)) (R * Real.sin (-t₀)) =
      (t₀ + Real.pi) + (-m : ℤ) * (2 * Real.pi) := by push_cast; linarith [Real.pi_pos]
  have hc_m : Real.cos (branchBase (R * Real.cos (-t₀)) (R * Real.sin (-t₀))) = -Real.cos t₀ := by
    rw [hshift, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  exact hcos (by linarith [hc_b', hc_m])

/-- Smooth local polar angle coordinate `θ_loc(y)` near `polarToCart d r₀ θ₀`. -/
def polarLocalAngle {d : ℕ} (hd : 2 ≤ d) (θ₀ : Fin (d - 1) → ℝ)
    (k : Fin (d - 1)) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if k.1 = 0 then
    branchAngle2 (θ₀ k) (y ⟨0, by omega⟩) (y ⟨1, by omega⟩)
  else
    branchAngle2 (θ₀ k) (y ⟨k.1 + 1, by omega⟩) (Real.sqrt (polarPrefixSq k.1 y))

@[simp]
theorem polarLocalAngle_zero {d : ℕ} (hd : 2 ≤ d) (θ₀ : Fin (d - 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    polarLocalAngle hd θ₀ ⟨0, by omega⟩ y =
      branchAngle2 (θ₀ ⟨0, by omega⟩) (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) := by
  simp [polarLocalAngle]

@[simp]
theorem polarLocalAngle_of_pos {d : ℕ} (hd : 2 ≤ d) (θ₀ : Fin (d - 1) → ℝ)
    {k : Fin (d - 1)} (hk : 1 ≤ k.1) (y : EuclideanSpace ℝ (Fin d)) :
    polarLocalAngle hd θ₀ k y =
      branchAngle2 (θ₀ k) (y ⟨k.1 + 1, by omega⟩) (Real.sqrt (polarPrefixSq k.1 y)) := by
  have hne : k.1 ≠ 0 := by omega
  simp [polarLocalAngle, hne]

private lemma polarLocalAngle_polarToCart_of_close {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {θ₀ θ : Fin (d - 1) → ℝ} (hr : 0 < r)
    (hcos : ∀ m : Fin (d - 1), Real.cos (θ m) ≠ 0)
    (hsin_pos : ∀ m : Fin (d - 1), 1 ≤ m.1 → 0 < Real.sin (θ m))
    (hlow : ∀ m : Fin (d - 1), θ₀ m - Real.pi < θ m)
    (hhigh : ∀ m : Fin (d - 1), θ m < θ₀ m + Real.pi)
    (k : Fin (d - 1)) :
    polarLocalAngle hd θ₀ k (polarToCart d r θ) = θ k := by
  by_cases hk0 : k.1 = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
    simp only [polarLocalAngle, ↓reduceIte,
      polarToCart_zero_eq_scale hd r θ, polarToCart_one_eq_scale hd r θ]
    have hs1 : 0 < polarScale d r θ ⟨1, by omega⟩ := by
      rw [polarScale_succ r θ (by decide : 1 ≤ (1 : ℕ))]
      refine mul_pos hr (Finset.prod_pos fun m _ ↦ ?_)
      by_cases hm1 : 1 ≤ m.1
      · simp only [hm1, ↓reduceIte]; exact hsin_pos m hm1
      · simp [hm1]
    exact branchAngle2_eq_of_close hs1 (hcos ⟨0, by omega⟩)
      (hlow ⟨0, by omega⟩) (hhigh ⟨0, by omega⟩)
  · have hk1 : 1 ≤ k.1 := by omega
    simp only [polarLocalAngle, hk0, ↓reduceIte,
      polarPrefixSq_polarToCart hd r θ hk1 (by omega),
      polarToCart_pos_eq_scale r θ hk1]
    have hsc_pos : 0 < polarScale d r θ ⟨k.1, by omega⟩ := by
      rw [polarScale_succ r θ hk1]
      refine mul_pos hr (Finset.prod_pos fun m _ ↦ ?_)
      by_cases hkm : k.1 ≤ m.1
      · simp only [hkm, ↓reduceIte]; exact hsin_pos m (by omega)
      · simp [hkm]
    rw [Real.sqrt_sq hsc_pos.le, polarScale_succ_eq_sin_mul r θ hk1,
      mul_comm (Real.sin (θ k))]
    have hsc1_pos : 0 < polarScale d r θ ⟨k.1 + 1, by omega⟩ := by
      by_cases hk2 : k.1 + 1 < d
      · rw [polarScale_succ r θ (by omega : 1 ≤ k.1 + 1)]
        refine mul_pos hr (Finset.prod_pos fun m _ ↦ ?_)
        by_cases hkm : k.1 + 1 ≤ m.1
        · simp only [hkm, ↓reduceIte]; exact hsin_pos m (by omega)
        · simp [hkm]
      · have heq : (⟨k.1 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := by ext; simp; omega
        rw [heq, polarScale_last hd]
        exact hr
    exact branchAngle2_eq_of_close hsc1_pos (hcos k) (hlow k) (hhigh k)

theorem polarLocalAngle_polarToCart_nhds {d : ℕ} (hd : 2 ≤ d) {r₀ : ℝ}
    {θ₀ : Fin (d - 1) → ℝ} (hr₀ : 0 < r₀)
    (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ m : Fin (d - 1), 1 ≤ m.1 → 0 < Real.sin (θ₀ m)) :
    ∀ᶠ p : ℝ × (Fin (d - 1) → ℝ) in 𝓝 (r₀, θ₀),
      0 < p.1 ∧ (∀ m : Fin (d - 1), Real.sin (p.2 m) ≠ 0) ∧
      (∀ m : Fin (d - 1), 1 ≤ m.1 → 0 < Real.sin (p.2 m)) ∧
      (∀ k : Fin (d - 1), polarLocalAngle hd θ₀ k (polarToCart d p.1 p.2) = p.2 k) := by
  obtain ⟨_, hcos₀, hsin₀⟩ := polarToCart_params_from_ne hd hx₀
  have hr_ev : ∀ᶠ p : ℝ × (Fin (d - 1) → ℝ) in 𝓝 (r₀, θ₀), 0 < p.1 :=
    continuousAt_fst.tendsto.eventually (eventually_gt_nhds hr₀)
  have hk_ev : ∀ k : Fin (d - 1), ∀ᶠ p : ℝ × (Fin (d - 1) → ℝ) in 𝓝 (r₀, θ₀),
      Real.cos (p.2 k) ≠ 0 ∧ Real.sin (p.2 k) ≠ 0 ∧ (1 ≤ k.1 → 0 < Real.sin (p.2 k)) ∧
      θ₀ k - Real.pi < p.2 k ∧ p.2 k < θ₀ k + Real.pi := by
    intro k
    have hcont_k : ContinuousAt (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ p.2 k) (r₀, θ₀) :=
      (continuous_apply k).continuousAt.comp continuousAt_snd
    have hcos_ev : ∀ᶠ t in 𝓝 (θ₀ k), Real.cos t ≠ 0 :=
      (isOpen_ne.preimage Real.continuous_cos).mem_nhds (hcos₀ k)
    have hsin_ev : ∀ᶠ t in 𝓝 (θ₀ k), Real.sin t ≠ 0 :=
      (isOpen_ne.preimage Real.continuous_sin).mem_nhds (hsin₀ k)
    have hsin_pos_ev : ∀ᶠ t in 𝓝 (θ₀ k), 1 ≤ k.1 → 0 < Real.sin t := by
      by_cases hk1 : 1 ≤ k.1
      · filter_upwards [Real.continuous_sin.continuousAt.tendsto.eventually
          (eventually_gt_nhds (hsin_pos k hk1))] with t ht _
        exact ht
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hk1
    have hmem_ev : ∀ᶠ t in 𝓝 (θ₀ k), θ₀ k - Real.pi < t ∧ t < θ₀ k + Real.pi :=
      (eventually_gt_nhds (by linarith [Real.pi_pos])).and
        (eventually_lt_nhds (by linarith [Real.pi_pos]))
    exact hcont_k.tendsto.eventually (hcos_ev.and (hsin_ev.and (hsin_pos_ev.and hmem_ev)))
  have hall_ev := eventually_all.mpr hk_ev
  filter_upwards [hr_ev, hall_ev] with p hpr hpk
  refine ⟨hpr, fun k ↦ (hpk k).2.1, fun k hk1 ↦ (hpk k).2.2.1 hk1, fun k ↦ ?_⟩
  exact polarLocalAngle_polarToCart_of_close hd hpr (fun m ↦ (hpk m).1)
    (fun m hm1 ↦ (hpk m).2.2.1 hm1) (fun m ↦ (hpk m).2.2.2.1) (fun m ↦ (hpk m).2.2.2.2) k

theorem contDiffAt_polarLocalAngle_of_polar {d : ℕ} (hd : 2 ≤ d)
    (θ₀ : Fin (d - 1) → ℝ) (k : Fin (d - 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin d, x j ≠ 0)
    (hnot_half : if k.1 = 0 then
      ∀ m : ℤ, (θ₀ k - branchBase (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) + Real.pi) /
        (2 * Real.pi) ≠ (m : ℝ)
    else
      ∀ m : ℤ, (θ₀ k - branchBase (x ⟨k.1 + 1, by omega⟩)
        (Real.sqrt (polarPrefixSq k.1 x)) + Real.pi) / (2 * Real.pi) ≠ (m : ℝ)) :
    ContDiffAt ℝ ⊤ (polarLocalAngle hd θ₀ k) x := by
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte] at hnot_half
    have hfn : polarLocalAngle hd θ₀ k =
        fun y ↦ branchAngle2 (θ₀ k) (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) := by
      ext y; simp [polarLocalAngle, hk0]
    rw [hfn]
    exact (contDiffAt_branchAngle2 (hx ⟨0, by omega⟩) hnot_half).comp x
      ((contDiff_euclideanCoord ⟨0, by omega⟩).contDiffAt.prodMk
        (contDiff_euclideanCoord ⟨1, by omega⟩).contDiffAt)
  · simp only [hk0, ↓reduceIte] at hnot_half
    have hfn : polarLocalAngle hd θ₀ k =
        fun y ↦ branchAngle2 (θ₀ k) (y ⟨k.1 + 1, by omega⟩) (Real.sqrt (polarPrefixSq k.1 y)) := by
      ext y; simp [polarLocalAngle, hk0]
    rw [hfn]
    have hsq_pos : 0 < polarPrefixSq k.1 x := by
      rw [polarPrefixSq]
      refine Finset.sum_pos' (fun j _ ↦ by split_ifs <;> positivity) ?_
      refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [Nat.zero_le, ↓reduceIte]
      exact sq_pos_of_ne_zero (hx ⟨0, by omega⟩)
    have hnum : ContDiffAt ℝ ⊤ (fun y ↦ Real.sqrt (polarPrefixSq k.1 y)) x :=
      (contDiffAt_real_sqrt hsq_pos).comp x (contDiff_polarPrefixSq k.1).contDiffAt
    exact (contDiffAt_branchAngle2 (hx ⟨k.1 + 1, by omega⟩) hnot_half).comp x
      ((contDiff_euclideanCoord ⟨k.1 + 1, by omega⟩).contDiffAt.prodMk hnum)

theorem polarScale_pos_of_sin_pos {d : ℕ} {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hr : 0 < r) (hsin_pos : ∀ m : Fin (d - 1), 1 ≤ m.1 → 0 < Real.sin (θ m))
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    0 < polarScale d r θ ⟨k, hkd⟩ := by
  rw [polarScale_succ r θ hk1]
  refine mul_pos hr (Finset.prod_pos fun l _ ↦ ?_)
  by_cases hlk : k ≤ l.1
  · simp only [hlk, ↓reduceIte]; exact hsin_pos l (by omega)
  · simp [hlk]

theorem polarScale_succ_pos_of_sin_pos {d : ℕ} (hd : 2 ≤ d) {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hr : 0 < r) (hsin_pos : ∀ m : Fin (d - 1), 1 ≤ m.1 → 0 < Real.sin (θ m))
    (k : Fin (d - 1)) :
    0 < polarScale d r θ ⟨k.1 + 1, by omega⟩ := by
  by_cases hk2 : k.1 + 1 < d
  · exact polarScale_pos_of_sin_pos hr hsin_pos (by omega) hk2
  · have heq : (⟨k.1 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := by ext; simp; omega
    rw [heq, polarScale_last hd]
    exact hr

end PolarCoordinateInverse

end Papers.arxiv_2409_12653
