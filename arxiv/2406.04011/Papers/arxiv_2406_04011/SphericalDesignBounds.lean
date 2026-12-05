module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "The spanning number and the
   independence number of a subset of an abelian group", arXiv:2406.04011 (v1),
   https://arxiv.org/abs/2406.04011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Euclidean.Circle

import PaperLib.Analysis.MvPolynomial.CircleZonal
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Spherical `t`-Designs, the Delsarte–Goethals–Seidel Bound, and Low-Size Obstructions

Formalization of Section 4 Part 1 (`\label{designs}` through `\label{d=1}`) and the odd-size
$3$-design obstructions supporting Example 2 (`main.tex:66–71, 587`) of Béla Bajnok, *"The spanning
number and the independence number of a subset of an abelian group"* (`arXiv:2406.04011v1`), under
standard Lean axioms:

1. **Set-based spherical `t`-designs**: `IsSphericalDesignSet` and canonical bridges
   (`isSphericalDesignSet_iff_isSphericalDesign`, `isSphericalDesignSet_image_of_equal_fibers`).
2. **Spherical harmonic characterization**: `integral_sphereEval_eq_zero_of_harmonicSubmodule`,
   `isSphericalDesign_iff_sum_harmonicSubmodule_eq_zero`,
   `isSphericalDesignSet_iff_sum_harmonicSubmodule_eq_zero`.
3. **Delsarte–Goethals–Seidel bound**: `dgsBound`, `card_ge_dgsBound_of_isSphericalDesign`,
   `card_ge_dgsBound_of_isSphericalDesignSet` for all $t \in \mathbb{N}$.
4. **Circle designs (`d = 1`)**: `circleDesignPoint`, `circleDesignSet`,
   `no_isSphericalDesign_circle_of_le`, `isSphericalDesign_circleDesignPoint`, and
   `isSphericalDesignSet_circleDesignSet`.
5. **Odd-size $3$-design obstructions**: `no_odd_three_design_of_poly_witness`,
   `no_three_design_s9_twenty_one`, `no_three_design_s10_twenty_five`, and
   `no_three_design_s11_twenty_five`.

## Main declarations

* `Papers.«arxiv-2406.04011».IsSphericalDesignSet`,
  `Papers.«arxiv-2406.04011».isSphericalDesignSet_iff_sum_harmonicSubmodule_eq_zero`: set-based
  spherical $t$-designs and harmonic sum characterization.
* `Papers.«arxiv-2406.04011».dgsBound`,
  `Papers.«arxiv-2406.04011».card_ge_dgsBound_of_isSphericalDesignSet`: Delsarte–Goethals–Seidel
  lower bound $N_t^d \le |X|$.
* `Papers.«arxiv-2406.04011».circleDesignSet`,
  `Papers.«arxiv-2406.04011».isSphericalDesignSet_circleDesignSet`: regular $n$-gon $t$-designs on
  $S^1$.
* `Papers.«arxiv-2406.04011».no_odd_three_design_of_poly_witness`: polynomial-inequality and parity
  obstruction for odd-cardinality spherical $3$-designs.

## Source correspondence

* Definition 15 (`\label{designs}`) and equation (`\label{eq:quad}`): `IsSphericalDesignSet`,
  `isSphericalDesignSet_iff_isSphericalDesign`.
* Equation (`\label{eq:lower}`): `dgsBound`, `card_ge_dgsBound_of_isSphericalDesign`,
  `card_ge_dgsBound_of_isSphericalDesignSet`.
* Proposition 16 (`\label{d=1}`) and equation (`\label{z_n^j}`): `circleDesignPoint`,
  `circleDesignSet`, `no_isSphericalDesign_circle_of_le`, `isSphericalDesign_circleDesignPoint`,
  `isSphericalDesignSet_circleDesignSet`, `isSphericalDesign_iff_sum_harmonicSubmodule_eq_zero`.
* Section 1 Example 2 (`main.tex:69–70, 587`): `no_three_design_s9_twenty_one`,
  `no_three_design_s10_twenty_five`, `no_three_design_s11_twenty_five`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2406_04011

/-! ### 1. Set-Based Spherical `t`-Designs and Canonical Carrier Bridges -/

/-- **Set-based spherical $t$-design**: a nonempty finite subset $X \subseteq S^d$ whose
arithmetic average equals the normalized sphere integral for all polynomials of degree `≤ t`. -/
def IsSphericalDesignSet (d t : ℕ) (X : Finset (Quadrature.UnitSphere d)) : Prop :=
  X.Nonempty ∧ ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ t →
    ∫ y, sphereEval P y ∂(Quadrature.sphereProbMeasure d) = (#X : ℝ)⁻¹ * ∑ x ∈ X, sphereEval P x

/-- Propositional unfolding of `IsSphericalDesignSet`. -/
theorem isSphericalDesignSet_def (d t : ℕ) (X : Finset (Quadrature.UnitSphere d)) :
    IsSphericalDesignSet d t X =
      (X.Nonempty ∧ ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ t →
        ∫ y, sphereEval P y ∂(Quadrature.sphereProbMeasure d) =
          (#X : ℝ)⁻¹ * ∑ x ∈ X, sphereEval P x) := rfl

/-- Equivalence characterization of `IsSphericalDesignSet`. -/
@[grind =]
theorem isSphericalDesignSet_iff (d t : ℕ) (X : Finset (Quadrature.UnitSphere d)) :
    IsSphericalDesignSet d t X ↔
      X.Nonempty ∧ ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ t →
        ∫ y, sphereEval P y ∂(Quadrature.sphereProbMeasure d) =
          (#X : ℝ)⁻¹ * ∑ x ∈ X, sphereEval P x := Iff.rfl

/-- Every spherical $t$-design set is nonempty. -/
theorem IsSphericalDesignSet.nonempty {d t : ℕ} {X : Finset (Quadrature.UnitSphere d)}
    (h : IsSphericalDesignSet d t X) : X.Nonempty := h.1

/-- Degree monotonicity for set-based spherical $t$-designs. -/
theorem IsSphericalDesignSet.mono {d t₁ t₂ : ℕ} {X : Finset (Quadrature.UnitSphere d)}
    (h : IsSphericalDesignSet d t₂ X) (hle : t₁ ≤ t₂) : IsSphericalDesignSet d t₁ X :=
  ⟨h.1, fun P hP ↦ h.2 P (hP.trans hle)⟩

/-- Any nonempty finite subset of $S^d$ is a spherical $0$-design. -/
theorem isSphericalDesignSet_zero (d : ℕ) {X : Finset (Quadrature.UnitSphere d)}
    (hX : X.Nonempty) : IsSphericalDesignSet d 0 X := by
  refine ⟨hX, fun P hP ↦ ?_⟩
  have hP_eq : P = C (constantCoeff P) :=
    totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
  have hX_ne : (#X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_pos.ne'
  rw [hP_eq]; simp [integral_const, hX_ne]

/-- Bridge between set-based spherical $t$-designs and `Quadrature.IsSphericalDesign` via
canonical indexing `X.equivFin.symm`. -/
theorem isSphericalDesignSet_iff_isSphericalDesign (d t : ℕ)
    {X : Finset (Quadrature.UnitSphere d)} :
    IsSphericalDesignSet d t X ↔
      Quadrature.IsSphericalDesign d t
        (fun i : Fin #X ↦ (X.equivFin.symm i : Quadrature.UnitSphere d)) := by
  rw [isSphericalDesignSet_iff, Quadrature.isSphericalDesign_iff]
  have hcard : X.Nonempty ↔ 1 ≤ #X := by rw [← Finset.card_pos, Nat.succ_le_iff]
  have hsum (P : MvPolynomial (Fin (d + 1)) ℝ) :
      ∑ i : Fin #X, sphereEval P (X.equivFin.symm i : Quadrature.UnitSphere d) =
        ∑ x ∈ X, sphereEval P x := by
    rw [X.equivFin.symm.sum_comp (fun x : X ↦ sphereEval P (x : Quadrature.UnitSphere d)),
      Finset.sum_coe_sort X (fun x ↦ sphereEval P x)]
  simp only [hcard, hsum]

/-- Bridge between an indexed family `x : Fin N → UnitSphere d` with constant fiber
cardinalities `k ≥ 1` and its image `Finset.univ.image x`. -/
theorem isSphericalDesignSet_image_of_equal_fibers (d t N k : ℕ)
    [DecidableEq (Quadrature.UnitSphere d)] (hN : 1 ≤ N) (hk : 1 ≤ k)
    (x : Fin N → Quadrature.UnitSphere d)
    (hfib : ∀ z ∈ Finset.univ.image x, #(Finset.univ.filter (fun j : Fin N ↦ x j = z)) = k) :
    IsSphericalDesignSet d t (Finset.univ.image x) ↔ Quadrature.IsSphericalDesign d t x := by
  set X := Finset.univ.image x
  have hX : X.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_eq (f : Quadrature.UnitSphere d → ℝ) :
      ∑ i : Fin N, f (x i) = (k : ℝ) * ∑ z ∈ X, f z := by
    have hmap : Set.MapsTo x (Finset.univ : Finset (Fin N)) X :=
      fun i _ ↦ Finset.mem_image_of_mem x (mem_univ i)
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ congrArg f (Finset.mem_filter.mp hj).2,
      Finset.sum_const, nsmul_eq_mul, hfib z hz]
  have hN_eq : (N : ℝ) = (k : ℝ) * (#X : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_eq (fun _ ↦ 1)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have havg (f : Quadrature.UnitSphere d → ℝ) :
      (#X : ℝ)⁻¹ * ∑ z ∈ X, f z = (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) := by
    rw [hsum_eq f, hN_eq]; field_simp [hk_ne]
  rw [isSphericalDesignSet_iff, Quadrature.isSphericalDesign_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hN, fun P hP ↦ (h P hP).trans (havg _)⟩,
    fun ⟨_, h⟩ ↦ ⟨hX, fun P hP ↦ (h P hP).trans (havg _).symm⟩⟩

/-! ### 2. Spherical Harmonic Characterization -/

/-- Every homogeneous harmonic polynomial of positive degree has zero integral on `S^d`. -/
theorem integral_sphereEval_eq_zero_of_harmonicSubmodule {d k : ℕ} (hk : 1 ≤ k)
    {p : MvPolynomial (Fin (d + 1)) ℝ} (hp : p ∈ harmonicSubmodule (Fin (d + 1)) ℝ k) :
    ∫ y, sphereEval p y ∂(Quadrature.sphereProbMeasure d) = 0 := by
  have h1 : (1 : MvPolynomial (Fin (d + 1)) ℝ) ∈ harmonicSubmodule (Fin (d + 1)) ℝ 0 :=
    mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one _ _, laplacian_C 1⟩
  rw [Quadrature.sphereProbMeasure_def]
  simpa only [map_one, ContinuousMap.one_apply, one_mul] using
    integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne h1 hp (by omega : 0 ≠ k)

/-- **Harmonic characterization of spherical $t$-designs**: for `1 ≤ N`, `x : Fin N → S^d` is a
$t$-design iff every homogeneous harmonic polynomial of degree `1 ≤ k ≤ t` sums to `0` over `x`. -/
theorem isSphericalDesign_iff_sum_harmonicSubmodule_eq_zero (d t : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Quadrature.UnitSphere d) :
    Quadrature.IsSphericalDesign d t x ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ t → ∀ p : MvPolynomial (Fin (d + 1)) ℝ,
        p ∈ harmonicSubmodule (Fin (d + 1)) ℝ k → ∑ i : Fin N, sphereEval p (x i) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hx k hk hkt p hp
    have hdes := (Quadrature.isSphericalDesign_iff d t x).mp hx |>.2 p
      ((mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le.trans hkt)
    rw [integral_sphereEval_eq_zero_of_harmonicSubmodule hk hp] at hdes
    exact (mul_eq_zero.mp hdes.symm).resolve_left (inv_ne_zero hN_ne)
  · intro hsum; rw [Quadrature.isSphericalDesign_iff]; refine ⟨hN, fun P hP ↦ ?_⟩
    let Φ : C(Quadrature.UnitSphere d, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦
          ∫ y, f y ∂(Quadrature.sphereProbMeasure d) - (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i)
        map_add' := fun f g ↦ by
          have hi (h : C(Quadrature.UnitSphere d, ℝ)) :
              Integrable h (Quadrature.sphereProbMeasure d) :=
            h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          simp only [ContinuousMap.coe_add, Pi.add_apply, integral_add (hi f) (hi g),
            Finset.sum_add_distrib]; ring
        map_smul' := fun c f ↦ by
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul,
            ← Finset.mul_sum, RingHom.id_apply]; ring }
    have hle : (⨆ (k : ℕ) (_ : k ≤ t), sphericalHarmonicSubmodule (Fin (d + 1)) k) ≤
        LinearMap.ker Φ := by
      refine iSup_le fun k ↦ iSup_le fun hkt f hf ↦ ?_
      rw [LinearMap.mem_ker]; obtain ⟨p, hp, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hf
      rcases eq_or_ne k 0 with rfl | hk0
      · have hp0 : p = C (constantCoeff p) := totalDegree_eq_zero_iff_eq_C.mp
          (Nat.eq_zero_of_le_zero (mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le)
        have hc y : sphereEval p y = constantCoeff p := by rw [hp0]; simp
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hc, integral_const, probReal_univ,
          one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul, sub_self]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        change ∫ y, sphereEval p y ∂(Quadrature.sphereProbMeasure d) -
          (N : ℝ)⁻¹ * ∑ i : Fin N, sphereEval p (x i) = 0
        rw [integral_sphereEval_eq_zero_of_harmonicSubmodule hk1 hp, hsum k hk1 hkt p hp,
          mul_zero, sub_zero]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp
      (hle (sphereEval_mem_biSup_sphericalHarmonicSubmodule hP)))

/-- **Harmonic characterization of set-based spherical $t$-designs**. -/
theorem isSphericalDesignSet_iff_sum_harmonicSubmodule_eq_zero (d t : ℕ)
    {X : Finset (Quadrature.UnitSphere d)} (hX : X.Nonempty) :
    IsSphericalDesignSet d t X ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ t → ∀ p : MvPolynomial (Fin (d + 1)) ℝ,
        p ∈ harmonicSubmodule (Fin (d + 1)) ℝ k → ∑ x ∈ X, sphereEval p x = 0 := by
  rw [isSphericalDesignSet_iff_isSphericalDesign,
    isSphericalDesign_iff_sum_harmonicSubmodule_eq_zero d t hX.card_pos]
  have hsum (p : MvPolynomial (Fin (d + 1)) ℝ) :
      ∑ i : Fin #X, sphereEval p (X.equivFin.symm i : Quadrature.UnitSphere d) =
        ∑ x ∈ X, sphereEval p x := by
    rw [X.equivFin.symm.sum_comp (fun x : X ↦ sphereEval p (x : Quadrature.UnitSphere d)),
      Finset.sum_coe_sort X (fun x ↦ sphereEval p x)]
  simp_rw [hsum]

/-! ### 3. Full Delsarte–Goethals–Seidel Lower Bound -/

/-- **Delsarte–Goethals–Seidel (DGS) lower bound** $N_t^d$: $N_0^d = 1$ and
$N_t^d = \binom{d + \lfloor t/2 \rfloor}{\lfloor t/2 \rfloor} +
\binom{d + \lfloor (t-1)/2 \rfloor}{\lfloor (t-1)/2 \rfloor}$ for $t \ge 1$. -/
def dgsBound (d t : ℕ) : ℕ :=
  if t = 0 then 1 else (d + t / 2).choose (t / 2) + (d + (t - 1) / 2).choose ((t - 1) / 2)

/-- Definitional unfolding of `dgsBound`. -/
theorem dgsBound_def (d t : ℕ) :
    dgsBound d t =
      if t = 0 then 1
      else (d + t / 2).choose (t / 2) + (d + (t - 1) / 2).choose ((t - 1) / 2) := rfl

/-- At degree `t = 0`, the DGS bound is `1`. -/
@[simp] theorem dgsBound_zero_right (d : ℕ) : dgsBound d 0 = 1 := by rw [dgsBound_def]; simp

/-- Even-degree evaluation of `dgsBound` ($k \ge 1$). -/
theorem dgsBound_even (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    dgsBound d (2 * k) = (d + k).choose k + (d + k - 1).choose (k - 1) := by
  have h2k : 2 * k ≠ 0 := by omega
  rw [dgsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h2k),
    Nat.mul_div_right k two_pos, show (2 * k - 1) / 2 = k - 1 by omega,
    show d + (k - 1) = d + k - 1 by omega]

/-- Odd-degree evaluation of `dgsBound`: $N_{2k+1}^d = 2 \binom{d+k}{k}$. -/
theorem dgsBound_odd (d k : ℕ) : dgsBound d (2 * k + 1) = 2 * (d + k).choose k := by
  have hne : 2 * k + 1 ≠ 0 := by omega
  rw [dgsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega, two_mul]

/-- Circle specialization (`d = 1`): for $t \ge 1$, $N_t^1 = t + 1$. -/
@[simp] theorem dgsBound_one_left {t : ℕ} (ht : 1 ≤ t) : dgsBound 1 t = t + 1 := by
  have hne : t ≠ 0 := by omega
  rw [dgsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_comm 1 (t / 2),
    add_comm 1 ((t - 1) / 2), Nat.choose_succ_self_right, Nat.choose_succ_self_right]; omega

private lemma choose_add_le_choose_add {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    (d₁ + n₁).choose n₁ ≤ (d₂ + n₂).choose n₂ := by
  have step (a b : ℕ) (hab : a ≤ b) : (d₂ + a).choose a ≤ (d₂ + b).choose b := by
    induction b with
    | zero => rw [Nat.eq_zero_of_le_zero hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
        rw [show d₂ + (b + 1) = (d₂ + b) + 1 by omega, Nat.choose_succ_succ]; omega
  exact (Nat.choose_le_choose n₁ (Nat.add_le_add_right hd n₁)).trans (step n₁ n₂ hn)

/-- Monotonicity of `dgsBound` in the degree `t`. -/
theorem dgsBound_mono_right {d t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) : dgsBound d t₁ ≤ dgsBound d t₂ := by
  rcases eq_or_ne t₁ 0 with rfl | ht1
  · rcases eq_or_ne t₂ 0 with rfl | ht2
    · exact le_rfl
    · rw [dgsBound_zero_right, dgsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht2)]
      have hpos := Nat.choose_pos (Nat.le_add_left (t₂ / 2) d); omega
  · have ht2 : t₂ ≠ 0 := by omega
    rw [dgsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht1),
      dgsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht2)]
    exact Nat.add_le_add (choose_add_le_choose_add le_rfl (Nat.div_le_div_right hle))
      (choose_add_le_choose_add le_rfl (Nat.div_le_div_right (Nat.sub_le_sub_right hle 1)))

/-- Monotonicity of `dgsBound` in the sphere dimension `d`. -/
theorem dgsBound_mono_left {d₁ d₂ t : ℕ} (hle : d₁ ≤ d₂) : dgsBound d₁ t ≤ dgsBound d₂ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [dgsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
      dgsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    exact Nat.add_le_add (choose_add_le_choose_add hle le_rfl)
      (choose_add_le_choose_add hle le_rfl)

/-- Exact evaluation `dgsBound d 1 = 2`. -/
theorem dgsBound_one (d : ℕ) : dgsBound d 1 = 2 := by simpa using dgsBound_odd d 0

/-- Exact evaluation `dgsBound d 2 = d + 2`. -/
theorem dgsBound_two (d : ℕ) : dgsBound d 2 = d + 2 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, dgsBound_even d le_rfl]; simp

/-- Exact evaluation `dgsBound d 3 = 2 * d + 2`. -/
theorem dgsBound_three (d : ℕ) : dgsBound d 3 = 2 * d + 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, dgsBound_odd d 1]; simp [Nat.choose_one_right]; omega

private lemma sum_finrank_harmonic_even_eq_choose (d k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (if Even (k - j) then Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ j) else 0) =
      (d + k).choose k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hmult (n : ℕ) :
      Module.finrank ℝ (homogeneousSubmodule (Fin (d + 1)) ℝ n) = (d + n).choose n := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
      show d + 1 + n - 1 = d + n by omega]
  rcases k with _ | _ | e
  · rw [Finset.sum_range_one, Nat.sub_zero, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
      harmonicSubmodule_eq_of_le_one (Nat.zero_le 1), hmult 0]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), zero_add,
      harmonicSubmodule_eq_of_le_one le_rfl, hmult 1]
  · rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
      Finset.sum_range_succ, show e + 2 - (e + 1) = 1 by omega,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), add_zero]
    have hcongr : ∑ j ∈ Finset.range (e + 1),
        (if Even (e + 2 - j) then
          Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ j) else 0) =
        ∑ j ∈ Finset.range (e + 1), (if Even (e - j) then
          Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ j) else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hev : Even (e + 2 - j) ↔ Even (e - j) := by
          rw [show e + 2 - j = (e - j) + 2 by omega]; exact Nat.even_add.trans (by simp)
        simp_rw [hev]
    rw [hcongr, ih e (by omega), ← hmult e, add_comm _ (Module.finrank ℝ _),
      finrank_harmonicSubmodule_add_finrank e, hmult (e + 2)]

private lemma sphere_neg_integral_odd {d : ℕ} {g : Quadrature.UnitSphere d → ℝ}
    (hg_cont : Continuous g)
    (hg_neg : ∀ y : Quadrature.UnitSphere d,
      g ⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
        mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩ = -g y) :
    ∫ y, g y ∂(Quadrature.sphereProbMeasure d) = 0 := by
  let negS : Quadrature.UnitSphere d → Quadrature.UnitSphere d := fun y ↦
    ⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
      mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩
  have hmap : (Quadrature.sphereProbMeasure d).map negS = Quadrature.sphereProbMeasure d := by
    rw [Quadrature.sphereProbMeasure_def]
    exact (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin (d + 1)))).map_uniformSphereMeasure
  have hmeas : AEMeasurable negS (Quadrature.sphereProbMeasure d) :=
    (continuous_subtype_val.neg.subtype_mk _).measurable.aemeasurable
  have hint : Integrable g ((Quadrature.sphereProbMeasure d).map negS) := by
    rw [hmap]; exact hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : ∫ y, g y ∂(Quadrature.sphereProbMeasure d) =
      ∫ y, g (negS y) ∂(Quadrature.sphereProbMeasure d) := by
    have hm := integral_map hmeas hint.aestronglyMeasurable; rwa [hmap] at hm
  have hneg : ∫ y, g (negS y) ∂(Quadrature.sphereProbMeasure d) =
      -∫ y, g y ∂(Quadrature.sphereProbMeasure d) := by
    dsimp only [negS]; simp_rw [hg_neg, integral_neg]
  linarith

private def innerLinearPoly {d : ℕ} (u : Quadrature.UnitSphere d) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ r : Fin (d + 1), C ((u : EuclideanSpace ℝ (Fin (d + 1))) r) * X r

private lemma isHomogeneous_innerLinearPoly {d : ℕ} (u : Quadrature.UnitSphere d) :
    (innerLinearPoly u).IsHomogeneous 1 :=
  IsHomogeneous.sum Finset.univ _ 1 fun r _ ↦
    (isHomogeneous_X ℝ r).C_mul ((u : EuclideanSpace ℝ (Fin (d + 1))) r)

private lemma sphereEval_innerLinearPoly {d : ℕ} (u y : Quadrature.UnitSphere d) :
    sphereEval (innerLinearPoly u) y =
      ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  dsimp only [innerLinearPoly]; rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  simp_rw [map_mul, ContinuousMap.coe_mul, Pi.mul_apply, sphereEval_apply, eval_C, eval_X]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]

/-- **Delsarte–Goethals–Seidel Lower Bound**: for every $d, t \in \mathbb{N}$, any spherical
$t$-design on $S^d$ has cardinality at least `dgsBound d t`. -/
theorem card_ge_dgsBound_of_isSphericalDesign (d t N : ℕ)
    {x : Fin N → Quadrature.UnitSphere d} (hx : Quadrature.IsSphericalDesign d t x) :
    dgsBound d t ≤ N := by
  classical
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [dgsBound_zero_right]; exact hx.one_le_card
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [dgsBound_even d hk]
    have hdgs := Quadrature.card_ge_choose_add_choose_of_even_design d hk hx
    rwa [Nat.choose_symm_add, show d + k - 1 = d + (k - 1) by omega, Nat.choose_symm_add,
      ← show d + k - 1 = d + (k - 1) by omega] at hdgs
  rw [dgsBound_odd d k]
  have hN1 : 1 ≤ N := hx.one_le_card
  let x₀ : Quadrature.UnitSphere d := x ⟨0, hN1⟩
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let piece (j : ℕ) : MvPolynomial (Fin (d + 1)) ℝ :=
    if hj : j ≤ k ∧ Even (k - j) then
      normSq (Fin (d + 1)) ℝ ^ ((k - j) / 2) *
        Classical.choose (mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic j x₀).2)
    else 0
  have hpiece_hom (j : ℕ) : (piece j).IsHomogeneous k := by
    by_cases hj : j ≤ k ∧ Even (k - j)
    · dsimp only [piece]; rw [dite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      have hspec := Classical.choose_spec
        (mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic j x₀).2)
      have hdeg : 2 * ((k - j) / 2) + j = k := by rcases hj.2 with ⟨m, hm⟩; omega
      simpa only [hdeg] using ((isHomogeneous_normSq (Fin (d + 1)) ℝ).pow ((k - j) / 2)).mul
        (mem_harmonicSubmodule_iff.mp hspec.1).1
    · dsimp only [piece]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      exact isHomogeneous_zero _ _ k
  let P : MvPolynomial (Fin (d + 1)) ℝ := ∑ j ∈ Finset.range (k + 1), piece j
  have hP_hom : P.IsHomogeneous k :=
    IsHomogeneous.sum (Finset.range (k + 1)) piece k (fun j _ ↦ hpiece_hom j)
  let Z : C(Quadrature.UnitSphere d, ℝ) := sphereEval P
  have hZ_eq : Z = ∑ j ∈ Finset.range (k + 1),
      if Even (k - j) then (zonalHarmonic j x₀ : C(Quadrature.UnitSphere d, ℝ)) else 0 := by
    change sphereEval P = _; rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hev : Even (k - j) <;> dsimp only [piece]
    · rw [dite_eq_left_iff.mpr (fun h ↦ absurd ⟨hjk, hev⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hev h), map_mul, map_pow, sphereEval_normSq,
        one_pow, one_mul]
      exact (Classical.choose_spec
        (mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic j x₀).2)).2
    · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h.2 hev),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hev), map_zero]
  let M : ℝ := ((d + k).choose k : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left k d))
  have hZx0 : Z x₀ = M := by
    rw [hZ_eq, ContinuousMap.coe_sum, Finset.sum_apply]
    have hterm : ∑ j ∈ Finset.range (k + 1),
        (if Even (k - j) then (zonalHarmonic j x₀ : C(Quadrature.UnitSphere d, ℝ)) else 0) x₀ =
        ∑ j ∈ Finset.range (k + 1), ((if Even (k - j) then
          Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ j) else 0 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hev : Even (k - j) <;> simp [hev, zonalHarmonic_apply_self]
    rw [hterm, ← Nat.cast_sum, sum_finrank_harmonic_even_eq_choose d k]
  have hZ_sq_int : ∫ y, Z y ^ 2 ∂(Quadrature.sphereProbMeasure d) = M := by
    rw [Quadrature.sphereProbMeasure_def]
    let Zp (j : ℕ) : Lp ℝ 2 (uniformSphereMeasure E) :=
      if Even (k - j) then
        (sphericalHarmonicEquivLp j (zonalHarmonic j x₀) : Lp ℝ 2 (uniformSphereMeasure E))
      else 0
    have hZp_mem (j : ℕ) : Zp j ∈ sphericalHarmonicLpSubmodule (Fin (d + 1)) j := by
      by_cases hev : Even (k - j) <;> simp only [Zp, hev, ↓reduceIte]
      · exact (sphericalHarmonicEquivLp j (zonalHarmonic j x₀)).2
      · exact Submodule.zero_mem _
    have htoLp : ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ Z =
        ∑ j ∈ Finset.range (k + 1), Zp j := by
      rw [hZ_eq, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [Zp, E]
      by_cases hev : Even (k - j) <;> simp [hev, coe_sphericalHarmonicEquivLp_apply]
    have hint_inner : ∫ y, Z y ^ 2 ∂(uniformSphereMeasure E) =
        ⟪ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ Z,
          ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ Z⟫ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Z.coeFn_toAEEqFun (uniformSphereMeasure E)] with y hy; simp [hy, sq]
    rw [hint_inner, htoLp, sum_inner]
    have horth : ∀ j ∈ Finset.range (k + 1),
        ⟪Zp j, ∑ m ∈ Finset.range (k + 1), Zp m⟫ = ‖Zp j‖ ^ 2 := fun j _ ↦ by
      rw [inner_sum, Finset.sum_eq_single j]
      · exact real_inner_self_eq_norm_sq _
      · intro m _ hmj
        exact orthogonalFamily_sphericalHarmonicLpSubmodule hmj.symm
          ⟨Zp j, hZp_mem j⟩ ⟨Zp m, hZp_mem m⟩
      · intro hj_not; exact absurd (by assumption) hj_not
    rw [Finset.sum_congr rfl horth]
    have hnorm_sum : ∑ j ∈ Finset.range (k + 1), ‖Zp j‖ ^ 2 =
        ∑ j ∈ Finset.range (k + 1), ((if Even (k - j) then
          Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ j) else 0 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hev : Even (k - j)
        · simp only [Zp, hev, ↓reduceIte, Submodule.norm_coe]
          rw [norm_sphericalHarmonicEquivLp_zonalHarmonic, Real.sq_sqrt (Nat.cast_nonneg _)]
        · simp [Zp, hev]
    rw [hnorm_sum, ← Nat.cast_sum, sum_finrank_harmonic_even_eq_choose d k]
  let P' : MvPolynomial (Fin (d + 1)) ℝ := (1 + innerLinearPoly x₀) * P ^ 2
  have hP'_deg : P'.totalDegree ≤ 2 * k + 1 := by
    have h1L : (1 + innerLinearPoly x₀).totalDegree ≤ 1 := (totalDegree_add 1 _).trans
      (max_le (by simp) (isHomogeneous_innerLinearPoly x₀).totalDegree_le)
    have hP2 := (totalDegree_pow P 2).trans (Nat.mul_le_mul_left 2 hP_hom.totalDegree_le)
    exact (totalDegree_mul _ _).trans (by omega)
  have hP'_eval (y : Quadrature.UnitSphere d) :
      sphereEval P' y = (1 + ⟪(x₀ : E), (y : E)⟫) * Z y ^ 2 := by
    dsimp only [P', Z]
    simp only [map_mul, map_add, map_one, map_pow, ContinuousMap.coe_mul, ContinuousMap.coe_add,
      ContinuousMap.coe_one, ContinuousMap.coe_pow, Pi.mul_apply, Pi.add_apply, Pi.one_apply,
      Pi.pow_apply, sphereEval_innerLinearPoly]
  have h_odd_int :
      ∫ y, ⟪(x₀ : E), (y : E)⟫ * Z y ^ 2 ∂(Quadrature.sphereProbMeasure d) = 0 := by
    refine sphere_neg_integral_odd
      ((continuous_const.inner continuous_subtype_val).mul (Z.continuous.pow 2)) fun y ↦ ?_
    have hZneg : Z ⟨-(y : E), mem_sphere_zero_iff_norm.mpr
        (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩ = (-1 : ℝ) ^ k * Z y := by
      change sphereEval P _ = _; rw [sphereEval_apply, sphereEval_apply]
      have hs : (fun i : Fin (d + 1) ↦ (-(y : E)) i) = (-1 : ℝ) • fun i ↦ (y : E) i := by
        ext i; simp
      rw [hs]; exact hP_hom.eval_smul (-1 : ℝ) (fun i ↦ (y : E) i)
    change ⟪(x₀ : E), -(y : E)⟫ * (Z _) ^ 2 = -(⟪(x₀ : E), (y : E)⟫ * Z y ^ 2)
    rw [inner_neg_right, hZneg, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq,
      one_pow, one_mul]; ring
  have hP'_int : ∫ y, sphereEval P' y ∂(Quadrature.sphereProbMeasure d) = M := by
    have hcongr : (fun y : Quadrature.UnitSphere d ↦ sphereEval P' y) =
        fun y ↦ Z y ^ 2 + ⟪(x₀ : E), (y : E)⟫ * Z y ^ 2 := funext fun y ↦ by rw [hP'_eval y]; ring
    have hi1 : Integrable (fun y : Quadrature.UnitSphere d ↦ Z y ^ 2)
        (Quadrature.sphereProbMeasure d) :=
      (Z.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y : Quadrature.UnitSphere d ↦ ⟪(x₀ : E), (y : E)⟫ * Z y ^ 2)
        (Quadrature.sphereProbMeasure d) :=
      ((continuous_const.inner continuous_subtype_val).mul
        (Z.continuous.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hcongr, integral_add hi1 hi2, hZ_sq_int, h_odd_int, add_zero]
  have hdes := (Quadrature.isSphericalDesign_iff d (2 * k + 1) x).mp hx |>.2 P' hP'_deg
  rw [hP'_int] at hdes
  have hsum_nonneg (i : Fin N) : 0 ≤ (1 + ⟪(x₀ : E), (x i : E)⟫) * Z (x i) ^ 2 := by
    have habs := abs_real_inner_le_norm (x₀ : E) (x i : E)
    rw [norm_eq_of_mem_sphere x₀, norm_eq_of_mem_sphere (x i), mul_one] at habs
    exact mul_nonneg (by linarith [(abs_le.mp habs).1]) (sq_nonneg _)
  have hterm0 : 2 * M ^ 2 ≤ ∑ i : Fin N, (1 + ⟪(x₀ : E), (x i : E)⟫) * Z (x i) ^ 2 := by
    have hle := Finset.single_le_sum (fun i _ ↦ hsum_nonneg i) (Finset.mem_univ (⟨0, hN1⟩ : Fin N))
    have hx0_self : ⟪(x₀ : E), (x ⟨0, hN1⟩ : E)⟫ = 1 := by
      change ⟪(x₀ : E), (x₀ : E)⟫ = 1
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀, one_pow]
    rwa [hx0_self, show Z (x ⟨0, hN1⟩) = M from hZx0, show (1 : ℝ) + 1 = 2 by norm_num] at hle
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_val : ∑ i : Fin N, (1 + ⟪(x₀ : E), (x i : E)⟫) * Z (x i) ^ 2 = (N : ℝ) * M := by
    rw [Finset.sum_congr rfl fun i _ ↦ (hP'_eval (x i)).symm]
    have hdes' := congrArg ((N : ℝ) * ·) hdes
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hdes'; exact hdes'.symm
  rw [hsum_val] at hterm0
  have hreal : 2 * M ≤ (N : ℝ) := by nlinarith
  dsimp only [M] at hreal; exact_mod_cast hreal

/-- **Delsarte–Goethals–Seidel Lower Bound** for set-based spherical $t$-designs. -/
theorem card_ge_dgsBound_of_isSphericalDesignSet (d t : ℕ)
    {X : Finset (Quadrature.UnitSphere d)} (hX : IsSphericalDesignSet d t X) :
    dgsBound d t ≤ #X :=
  card_ge_dgsBound_of_isSphericalDesign d t #X
    ((isSphericalDesignSet_iff_isSphericalDesign d t).mp hX)

/-! ### 4. Regular Polygons and Circle Designs (`d = 1`, `\label{d=1}`) -/

/-- The $j$-th vertex of the regular $n$-gon on $S^1$:
$\mathbf{z}_n^j = (\cos(2\pi j / n), \sin(2\pi j / n))$. -/
def circleDesignPoint (n : ℕ) (j : Fin n) : Quadrature.UnitSphere 1 :=
  TauCeti.circleSphereHomeomorph ((2 * Real.pi * (j : ℝ) / n : ℝ) : AddCircle (2 * Real.pi))

/-- Definitional unfolding of `circleDesignPoint`. -/
theorem circleDesignPoint_def (n : ℕ) (j : Fin n) :
    circleDesignPoint n j =
      TauCeti.circleSphereHomeomorph
        ((2 * Real.pi * (j : ℝ) / n : ℝ) : AddCircle (2 * Real.pi)) := rfl

/-- Distinct indices `j : Fin n` map to distinct points on $S^1$. -/
theorem circleDesignPoint_injective (n : ℕ) :
    Function.Injective (circleDesignPoint n) := by
  intro i j hij; dsimp only [circleDesignPoint] at hij
  have hinj := TauCeti.circleSphereHomeomorph.injective hij
  rw [QuotientAddGroup.eq] at hinj
  rcases AddSubgroup.mem_zmultiples_iff.mp hinj with ⟨m, hm⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have ha0 : (0 : ℝ) ≤ 2 * Real.pi * (i : ℝ) / n := by positivity
  have hb0 : (0 : ℝ) ≤ 2 * Real.pi * (j : ℝ) / n := by positivity
  have ha_lt : 2 * Real.pi * (i : ℝ) / n < 2 * Real.pi :=
    (div_lt_iff₀ hn_pos).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr i.isLt) hpi)
  have hb_lt : 2 * Real.pi * (j : ℝ) / n < 2 * Real.pi :=
    (div_lt_iff₀ hn_pos).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr j.isLt) hpi)
  have hm_eq : (m : ℝ) * (2 * Real.pi) =
      2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n := by
    simpa [zsmul_eq_mul, neg_add_eq_sub] using hm
  have hm_lt : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
  have hm_gt : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
  have hm0 : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hm_lt hpi.le
    have h2 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right hm_gt hpi.le
    omega
  rw [hm0, Int.cast_zero, zero_mul] at hm_eq
  have hmul : 2 * Real.pi * (i : ℝ) = 2 * Real.pi * (j : ℝ) := by
    have hmul_n := congrArg (· * (n : ℝ)) hm_eq
    field_simp [hn_pos.ne'] at hmul_n; linarith
  exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hpi.ne' hmul))

/-- Vertex set $X_n = \{\mathbf{z}_n^j \mid 0 \le j < n\}$ of the regular $n$-gon on $S^1$. -/
def circleDesignSet (n : ℕ) : Finset (Quadrature.UnitSphere 1) :=
  Finset.univ.map ⟨circleDesignPoint n, circleDesignPoint_injective n⟩

/-- Definitional unfolding of `circleDesignSet`. -/
theorem circleDesignSet_def (n : ℕ) :
    circleDesignSet n = Finset.univ.map ⟨circleDesignPoint n, circleDesignPoint_injective n⟩ := rfl

/-- Cardinality of the regular $n$-gon on $S^1$ is `n`. -/
theorem card_circleDesignSet (n : ℕ) : #(circleDesignSet n) = n := by
  rw [circleDesignSet_def, Finset.card_map, Finset.card_fin]

private lemma sum_exp_two_pi_div_eq (n : ℕ) (hn : 1 ≤ n) (k : ℤ) :
    ∑ j : Fin n,
      Complex.exp (((2 * Real.pi * (k : ℤ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I) =
      if ((k : ℤ) : ZMod n) = 0 then (n : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (j : Fin n) :
      Complex.exp (((2 * Real.pi * (k : ℤ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I) = ζ ^ (j : ℕ) := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  by_cases hk : ((k : ℤ) : ZMod n) = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mp hk with ⟨m, rfl⟩
    have hζ : ζ = 1 := by
      dsimp only [ζ]; rw [show 2 * Real.pi * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) / n =
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn_ne],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp [hζ]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    have hndvd : ¬ (n : ℤ) ∣ k := fun hd ↦ hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k n).mpr hd)
    have hζ : ζ ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (k : ℂ) / n = m := mul_left_cancel₀ h2piI <| by
        calc (2 * Real.pi * Complex.I) * ((k : ℂ) / n)
            = 2 * Real.pi * Complex.I * (k : ℂ) / n := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hmul : (k : ℂ) = ((m * n : ℤ) : ℂ) := by push_cast; exact (div_eq_iff hn_ne).mp hdiv
      exact hndvd ⟨m, by linarith [Int.cast_injective hmul]⟩
    have hζn : ζ ^ n = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul,
        show (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / n) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hn_ne],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [geom_sum_eq hζ n, hζn, sub_self, zero_div]

/-- Root-of-unity cosine sum over the vertices of a regular $n$-gon. -/
theorem sum_cos_two_pi_div_eq_zero (n : ℕ) (hn : 1 ≤ n) (k : ℤ) :
    ∑ j : Fin n, Real.cos (2 * Real.pi * (k : ℤ) * (j : ℝ) / n) =
      if ((k : ℤ) : ZMod n) = 0 then (n : ℝ) else 0 := by
  have hre := congrArg Complex.re (sum_exp_two_pi_div_eq n hn k)
  rw [Complex.re_sum] at hre
  have hcongr : ∑ j : Fin n,
      (Complex.exp (((2 * Real.pi * (k : ℤ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I)).re =
      ∑ j : Fin n, Real.cos (2 * Real.pi * (k : ℤ) * (j : ℝ) / n) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Complex.exp_mul_I]; simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero]
  rw [hcongr] at hre; rw [hre]; split_ifs <;> simp

/-- Root-of-unity sine sum over the vertices of a regular $n$-gon always vanishes. -/
theorem sum_sin_two_pi_div_eq_zero (n : ℕ) (hn : 1 ≤ n) (k : ℤ) :
    ∑ j : Fin n, Real.sin (2 * Real.pi * (k : ℤ) * (j : ℝ) / n) = 0 := by
  have him := congrArg Complex.im (sum_exp_two_pi_div_eq n hn k)
  rw [Complex.im_sum] at him
  have hcongr : ∑ j : Fin n,
      (Complex.exp (((2 * Real.pi * (k : ℤ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I)).im =
      ∑ j : Fin n, Real.sin (2 * Real.pi * (k : ℤ) * (j : ℝ) / n) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Complex.exp_mul_I]; simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
        Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re,
        mul_zero, add_zero, zero_add]
  rw [hcongr] at him; rw [him]; split_ifs <;> simp

/-- For $1 \le t$ and $n \le t$, there is no $n$-point spherical $t$-design on $S^1$. -/
theorem no_isSphericalDesign_circle_of_le {t n : ℕ} (ht : 1 ≤ t) (hn : n ≤ t) :
    (¬ ∃ x : Fin n → Quadrature.UnitSphere 1, Quadrature.IsSphericalDesign 1 t x) ∧
      (¬ ∃ X : Finset (Quadrature.UnitSphere 1), IsSphericalDesignSet 1 t X ∧ #X = n) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hdgs := card_ge_dgsBound_of_isSphericalDesign 1 t n hx
    rw [dgsBound_one_left ht] at hdgs; omega
  · rintro ⟨X, hX, hcard⟩
    have hdgs := card_ge_dgsBound_of_isSphericalDesignSet 1 t hX
    rw [dgsBound_one_left ht, hcard] at hdgs; omega

/-- For $n \ge t + 1$, the regular $n$-gon points `circleDesignPoint n` form an indexed spherical
$t$-design on $S^1$. -/
theorem isSphericalDesign_circleDesignPoint {t n : ℕ} (hn : t + 1 ≤ n) :
    Quadrature.IsSphericalDesign 1 t (circleDesignPoint n) := by
  have hn1 : 1 ≤ n := by omega
  rw [isSphericalDesign_iff_sum_harmonicSubmodule_eq_zero 1 t hn1]
  intro k hk hkt p hp
  obtain ⟨a, b, hab⟩ := mem_sphericalHarmonicSubmodule_fin_two_iff.mp
    (sphereEval_mem_sphericalHarmonicSubmodule hp)
  have hval (j : Fin n) : sphereEval p (circleDesignPoint n j) =
      a * Real.cos (2 * Real.pi * (k : ℤ) * (j : ℝ) / n) +
        b * Real.sin (2 * Real.pi * (k : ℤ) * (j : ℝ) / n) := by
    rw [hab, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, smul_eq_mul, circleDesignPoint_def, circularCosHarmonic_circleSphereHomeomorph,
      circularSinHarmonic_circleSphereHomeomorph,
      show (k : ℝ) * (2 * Real.pi * (j : ℝ) / n) = 2 * Real.pi * (k : ℤ) * (j : ℝ) / n by
        push_cast; ring]
  simp_rw [hval, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hk_ne : ((k : ℤ) : ZMod n) ≠ 0 := fun h0 ↦ by
    have hle := Nat.le_of_dvd (by omega)
      (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (k : ℤ) n).mp h0))
    omega
  rw [sum_cos_two_pi_div_eq_zero n hn1 (k : ℤ), ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne),
    sum_sin_two_pi_div_eq_zero n hn1 (k : ℤ), mul_zero, mul_zero, add_zero]

/-- For $n \ge t + 1$, the regular $n$-gon `circleDesignSet n` is a set-based spherical $t$-design
on $S^1$. -/
theorem isSphericalDesignSet_circleDesignSet {t n : ℕ} (hn : t + 1 ≤ n) :
    IsSphericalDesignSet 1 t (circleDesignSet n) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hset : circleDesignSet n = Finset.univ.image (circleDesignPoint n) := by
    rw [circleDesignSet_def, Finset.map_eq_image]; rfl
  rw [hset, isSphericalDesignSet_image_of_equal_fibers 1 t n 1 hn1 le_rfl]
  · exact isSphericalDesign_circleDesignPoint hn
  · intro z hz; obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hz
    have hfilt : Finset.univ.filter
        (fun j : Fin n ↦ circleDesignPoint n j = circleDesignPoint n j₀) = {j₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (circleDesignPoint_injective n).eq_iff
    rw [hfilt, Finset.card_singleton]

/-! ### 5. Odd-Size Spherical 3-Design Obstructions (Example 2) -/

private lemma sum_inner_moments_of_three_design {d N : ℕ} {x : Fin N → Quadrature.UnitSphere d}
    (hx : Quadrature.IsSphericalDesign d 3 x) (y : Quadrature.UnitSphere d) :
    (∑ k : Fin N, ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
        (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0) ∧
      (∑ k : Fin N, ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
        (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2 = (N : ℝ) / ((d : ℝ) + 1)) ∧
      (∑ k : Fin N, ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
        (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 3 = 0) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let L : MvPolynomial (Fin (d + 1)) ℝ := innerLinearPoly y
  have hL_deg : L.totalDegree ≤ 1 := (isHomogeneous_innerLinearPoly y).totalDegree_le
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx.one_le_card; omega)
  have hint_neg (m : ℕ) (hm : Odd m) :
      ∫ z : Quadrature.UnitSphere d, ⟪(y : E), (z : E)⟫ ^ m ∂(Quadrature.sphereProbMeasure d) =
        0 := by
    refine sphere_neg_integral_odd ((continuous_const.inner continuous_subtype_val).pow m)
      fun z ↦ ?_
    change ⟪(y : E), -(z : E)⟫ ^ m = -(⟪(y : E), (z : E)⟫ ^ m)
    rw [inner_neg_right, neg_pow, hm.neg_one_pow, neg_one_mul]
  have hsum_eq (Q : MvPolynomial (Fin (d + 1)) ℝ) (hQ : Q.totalDegree ≤ 3) :
      ∑ k : Fin N, sphereEval Q (x k) =
        (N : ℝ) * ∫ z, sphereEval Q z ∂(Quadrature.sphereProbMeasure d) := by
    have hmul := congrArg ((N : ℝ) * ·) ((Quadrature.isSphericalDesign_iff d 3 x).mp hx |>.2 Q hQ)
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hmul; exact hmul.symm
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hsum_eq L (hL_deg.trans (by omega))
    simp only [L, sphereEval_innerLinearPoly] at h1
    rw [h1, show ∫ z : Quadrature.UnitSphere d, ⟪(y : E), (z : E)⟫ ∂(Quadrature.sphereProbMeasure d)
      = 0 by simpa only [pow_one] using hint_neg 1 odd_one, mul_zero]
  · have h2 := hsum_eq (L ^ 2) ((totalDegree_pow L 2).trans (by omega))
    have hev2 (z : Quadrature.UnitSphere d) :
        sphereEval (L ^ 2) z = ⟪(y : E), (z : E)⟫ * ⟪(y : E), (z : E)⟫ := by
      simp only [L, map_pow, ContinuousMap.coe_pow, Pi.pow_apply, sphereEval_innerLinearPoly]; ring
    simp_rw [hev2, ← sq] at h2; rw [h2, Quadrature.sphereProbMeasure_def]
    simp_rw [sq, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow,
      finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]; ring
  · have h3 := hsum_eq (L ^ 3) ((totalDegree_pow L 3).trans (by omega))
    have hev3 (z : Quadrature.UnitSphere d) : sphereEval (L ^ 3) z = ⟪(y : E), (z : E)⟫ ^ 3 := by
      simp only [L, map_pow, ContinuousMap.coe_pow, Pi.pow_apply, sphereEval_innerLinearPoly]
    simp_rw [hev3] at h3; rw [h3, hint_neg 3 (by decide), mul_zero]

private lemma even_sum_card_filter_rel {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R]
    (hR_irrefl : ∀ i, ¬ R i i) (hR_symm : ∀ {i j}, R i j → R j i) :
    Even (∑ i : Fin N, #(Finset.univ.filter (fun j ↦ R i j))) := by
  let Eall := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ R p.1 p.2)
  let Elt := Eall.filter (fun p ↦ p.1 < p.2)
  let Egt := Eall.filter (fun p ↦ p.2 < p.1)
  have hcard_sum : ∑ i : Fin N, #(Finset.univ.filter (fun j ↦ R i j)) = #Eall := by
    rw [show ∑ i : Fin N, #(Finset.univ.filter (fun j ↦ R i j)) =
      #(Finset.univ.sigma fun i : Fin N ↦ Finset.univ.filter (fun j ↦ R i j)) by
        simp [Finset.card_sigma]]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        simp [Eall, hp])
      (fun p q _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp ↦ by
        simp only [Eall, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩)
  have hE_disj : Disjoint Elt Egt := Finset.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hE_union : Eall = Elt ∪ Egt := by
    ext p
    simp only [Elt, Egt, Eall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl ⟨hp, h⟩
    · exact absurd (h ▸ hp) (hR_irrefl p.1)
    · exact Or.inr ⟨hp, h⟩
  have hswap : #Elt = #Egt := Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by
      simp only [Elt, Egt, Eall, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hR_symm hp.1, hp.2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
    (fun p hp ↦ by
      simp only [Egt, Elt, Eall, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨p.swap, ⟨hR_symm hp.1, hp.2⟩, Prod.swap_swap p⟩)
  rw [hcard_sum, hE_union, Finset.card_union_of_disjoint hE_disj, hswap]; exact ⟨#Egt, by ring⟩

/-- **Polynomial witness obstruction for odd-size spherical $3$-designs**: if an odd number
`N ≥ 3` of points on $S^d$ form a spherical $3$-design and parameters `alpha, b, r, u_max` satisfy
the three cubic polynomial inequalities, a contradiction follows via graph degree parity and
Cauchy–Schwarz. -/
theorem no_odd_three_design_of_poly_witness {d N : ℕ} (hN_odd : Odd N) (hN_ge : 3 ≤ N)
    {x : Fin N → Quadrature.UnitSphere d} (hx : Quadrature.IsSphericalDesign d 3 x)
    (alpha b r u_max : ℝ) (hu_pos : 0 < u_max) (hu_lt : u_max < 1)
    (halpha : 0 ≤ alpha) (hr_le : r ≤ alpha)
    (h1 : (N : ℝ) / ((d : ℝ) + 1) - 2 < (1 + u_max) * u_max ^ 2)
    (h2 : ((N : ℝ) - 1) * (alpha * b ^ 2) - (b ^ 2 - 2 * alpha * b) +
      ((N : ℝ) / ((d : ℝ) + 1) - 1) * (alpha - 2 * b) - 1 < 0)
    (h3 : (N : ℝ) * (r ^ 2 + (1 - 2 * r) / ((d : ℝ) + 1)) <
      2 * (1 + alpha) * (alpha - r) ^ 2 + (1 - u_max) *
        (if 0 < ((N : ℝ) - 3) * r + 2 * alpha - 1 then
          (((N : ℝ) - 3) * r + 2 * alpha - 1) ^ 2 / ((N : ℝ) - 3) else 0)) :
    False := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hinner_upper (i k : Fin N) (hki : k ≠ i) : ⟪(x i : E), (x k : E)⟫ ≤ u_max := by
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨_, hsq, hcub⟩ := sum_inner_moments_of_three_design hx (x i)
    let t : Fin N → ℝ := fun m ↦ ⟪(x i : E), (x m : E)⟫
    have hti : t i = 1 := by
      dsimp only [t]; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i), one_pow]
    have hsum_erase : ∑ m ∈ Finset.univ.erase i, (1 + t m) * t m ^ 2 =
        (N : ℝ) / ((d : ℝ) + 1) - 2 := by
      have htot : ∑ m : Fin N, (1 + t m) * t m ^ 2 = (N : ℝ) / ((d : ℝ) + 1) := by
        simp_rw [show ∀ m : Fin N, (1 + t m) * t m ^ 2 = t m ^ 2 + t m ^ 3 from fun m ↦ by ring,
          Finset.sum_add_distrib]
        dsimp only [t]; rw [hsq, hcub, add_zero]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hti] at htot; linarith
    have hnonneg (m : Fin N) (_ : m ∈ Finset.univ.erase i) : 0 ≤ (1 + t m) * t m ^ 2 := by
      have habs := abs_real_inner_le_norm (x i : E) (x m : E)
      rw [norm_eq_of_mem_sphere (x i), norm_eq_of_mem_sphere (x m), mul_one] at habs
      exact mul_nonneg (by linarith [(abs_le.mp habs).1]) (sq_nonneg _)
    have hle := Finset.single_le_sum hnonneg (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
    have hpoly : (1 + u_max) * u_max ^ 2 < (1 + t k) * t k ^ 2 :=
      mul_lt_mul' (by linarith) (by nlinarith) (by positivity) (by linarith)
    linarith
  let R : Fin N → Fin N → Prop := fun i j ↦ i ≠ j ∧ ⟪(x i : E), (x j : E)⟫ ≤ -alpha
  let deg : Fin N → ℕ := fun i ↦ #(Finset.univ.filter (fun j ↦ R i j))
  have hdeg_le (i : Fin N) : deg i ≤ 1 := by
    by_contra hdeg_gt; rw [not_le] at hdeg_gt
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp hdeg_gt
    rw [Finset.mem_filter] at hj₁ hj₂
    have hj₁_ne : j₁ ≠ i := hj₁.2.1.symm; have hj₂_ne : j₂ ≠ i := hj₂.2.1.symm
    let y : Quadrature.UnitSphere d :=
      ⟨-(x i : E), mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp (x i).2])⟩
    obtain ⟨hlin, hsq, hcub⟩ := sum_inner_moments_of_three_design hx y
    let s : Fin N → ℝ := fun m ↦ ⟪(y : E), (x m : E)⟫
    have hs_eq (m : Fin N) : s m = -⟪(x i : E), (x m : E)⟫ := inner_neg_left _ _
    have hsi : s i = -1 := by
      rw [hs_eq i, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i), one_pow]
    have hsj₁ : alpha ≤ s j₁ := by rw [hs_eq]; linarith [hj₁.2.2]
    have hsj₂ : alpha ≤ s j₂ := by rw [hs_eq]; linarith [hj₂.2.2]
    have htot : ∑ m : Fin N, (1 + s m) * (s m - r) ^ 2 =
        (N : ℝ) * (r ^ 2 + (1 - 2 * r) / ((d : ℝ) + 1)) := by
      simp_rw [show ∀ m : Fin N, (1 + s m) * (s m - r) ^ 2 =
          r ^ 2 + (r ^ 2 - 2 * r) * s m + (1 - 2 * r) * s m ^ 2 + s m ^ 3 from fun m ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [s]; rw [hlin, hsq, hcub]; ring
    let T : Finset (Fin N) := {i, j₁, j₂}
    have hi_nmem : i ∉ ({j₁, j₂} : Finset (Fin N)) := by simp [hj₁_ne.symm, hj₂_ne.symm]
    have hT_card : #T = 3 := by
      dsimp only [T]; rw [Finset.card_insert_of_notMem hi_nmem, Finset.card_pair hj₁₂]
    let S : Finset (Fin N) := Finset.univ \ T
    have hS_card : #S = N - 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_fin, hT_card]
    have hsplit (f : Fin N → ℝ) : ∑ m : Fin N, f m = f i + f j₁ + f j₂ + ∑ m ∈ S, f m := by
      have hpart := Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ) (f := f) (Finset.subset_univ T)
      have hT_sum : ∑ m ∈ T, f m = f i + f j₁ + f j₂ := by
        dsimp only [T]; rw [Finset.sum_insert hi_nmem, Finset.sum_pair hj₁₂]; ring
      rw [← hpart, hT_sum]; ring
    have hj₁_lb : (1 + alpha) * (alpha - r) ^ 2 ≤ (1 + s j₁) * (s j₁ - r) ^ 2 :=
      mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (by linarith)
    have hj₂_lb : (1 + alpha) * (alpha - r) ^ 2 ≤ (1 + s j₂) * (s j₂ - r) ^ 2 :=
      mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (by linarith)
    have hS_term_lb : (1 - u_max) * ∑ m ∈ S, (s m - r) ^ 2 ≤
        ∑ m ∈ S, (1 + s m) * (s m - r) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmi : m ≠ i := fun h ↦ (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self i _)
      exact mul_le_mul_of_nonneg_right (by rw [hs_eq m]; linarith [hinner_upper i m hmi])
        (sq_nonneg _)
    have hS_sq_lb :
        (if 0 < ((N : ℝ) - 3) * r + 2 * alpha - 1 then
          (((N : ℝ) - 3) * r + 2 * alpha - 1) ^ 2 / ((N : ℝ) - 3) else 0) ≤
          ∑ m ∈ S, (s m - r) ^ 2 := by
      by_cases hpos : 0 < ((N : ℝ) - 3) * r + 2 * alpha - 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
        have hS_lin : ∑ m ∈ S, s m = 1 - s j₁ - s j₂ := by
          have hs := hsplit s; change ∑ m : Fin N, s m = _ at hs; rw [hlin, hsi] at hs; linarith
        have hN3_gt : (3 : ℕ) < N := by
          by_contra hle3; have hN3 : N = 3 := by omega
          have hS0 : S = ∅ := Finset.card_eq_zero.mp (by rw [hS_card, hN3])
          have hN3_real : (N : ℝ) = 3 := by exact_mod_cast hN3
          rw [hS0, Finset.sum_empty] at hS_lin; rw [hN3_real] at hpos; linarith
        have hN3_pos : (0 : ℝ) < (N : ℝ) - 3 := sub_pos.mpr (by exact_mod_cast hN3_gt)
        have hS_card_real : (#S : ℝ) = (N : ℝ) - 3 := by
          rw [hS_card, Nat.cast_sub hN_ge]; norm_num
        have hsum_mr : ∑ m ∈ S, (s m - r) = (∑ m ∈ S, s m) - ((N : ℝ) - 3) * r := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS_card_real]
        have hsum_neg : ((N : ℝ) - 3) * r + 2 * alpha - 1 ≤ -(∑ m ∈ S, (s m - r)) := by
          rw [hsum_mr, hS_lin]; linarith [hsj₁, hsj₂]
        have hsq_ineq : (((N : ℝ) - 3) * r + 2 * alpha - 1) ^ 2 ≤ (∑ m ∈ S, (s m - r)) ^ 2 := by
          rw [← neg_sq (∑ m ∈ S, (s m - r))]; exact pow_le_pow_left₀ hpos.le hsum_neg 2
        have hcs : (∑ m ∈ S, (s m - r)) ^ 2 ≤ (#S : ℝ) * ∑ m ∈ S, (s m - r) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        rw [hS_card_real] at hcs; rw [div_le_iff₀ hN3_pos]; linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]
        exact Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    have htot_lb := hsplit (fun m ↦ (1 + s m) * (s m - r) ^ 2)
    change ∑ m : Fin N, (1 + s m) * (s m - r) ^ 2 = _ at htot_lb
    rw [htot, show (1 + s i) * (s i - r) ^ 2 = 0 by rw [hsi]; ring, zero_add] at htot_lb
    have hmul_lb := (mul_le_mul_of_nonneg_left hS_sq_lb (by linarith)).trans hS_term_lb
    linarith
  have heven_sum : Even (∑ i : Fin N, deg i) := by
    change Even (∑ i : Fin N, #(Finset.univ.filter (fun j ↦ R i j)))
    exact even_sum_card_filter_rel R (fun i h ↦ h.1 rfl) fun h ↦
      ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩
  have hex_deg0 : ∃ i₀ : Fin N, deg i₀ = 0 := by
    by_contra hall; rw [not_exists] at hall
    have hall1 : ∀ i : Fin N, deg i = 1 := fun i ↦ by have := hdeg_le i; have := hall i; omega
    have hsumN : ∑ i : Fin N, deg i = N := by simp [hall1]
    rw [hsumN] at heven_sum; exact Nat.not_even_iff_odd.mpr hN_odd heven_sum
  obtain ⟨i₀, hi₀⟩ := hex_deg0
  have hisolated (j : Fin N) (hji : j ≠ i₀) : -alpha ≤ ⟪(x i₀ : E), (x j : E)⟫ := by
    by_contra hlt; rw [not_le] at hlt
    have hpos : 0 < deg i₀ := Finset.card_pos.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨hji.symm, hlt.le⟩⟩⟩
    omega
  obtain ⟨hlin, hsq, hcub⟩ := sum_inner_moments_of_three_design hx (x i₀)
  let t : Fin N → ℝ := fun j ↦ ⟪(x i₀ : E), (x j : E)⟫
  have hti : t i₀ = 1 := by
    dsimp only [t]; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i₀), one_pow]
  have herase (f : ℝ → ℝ) (tot : ℝ) (htot : ∑ j : Fin N, f (t j) = tot) :
      ∑ j ∈ Finset.univ.erase i₀, f (t j) = tot - f 1 := by
    have h := Finset.add_sum_erase Finset.univ (fun j ↦ f (t j)) (Finset.mem_univ i₀)
    rw [hti, htot] at h; linarith
  have h0_erase : ∑ _j ∈ Finset.univ.erase i₀, (1 : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, (t j + alpha) * (t j - b) ^ 2 :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (by linarith [hisolated j (Finset.mem_erase.mp hj).1]) (sq_nonneg _)
  have hsum_eval : ∑ j ∈ Finset.univ.erase i₀, (t j + alpha) * (t j - b) ^ 2 =
      ((N : ℝ) - 1) * (alpha * b ^ 2) - (b ^ 2 - 2 * alpha * b) +
        ((N : ℝ) / ((d : ℝ) + 1) - 1) * (alpha - 2 * b) - 1 := by
    simp_rw [show ∀ j : Fin N, (t j + alpha) * (t j - b) ^ 2 =
        (alpha * b ^ 2) * (1 : ℝ) + (b ^ 2 - 2 * alpha * b) * t j +
          (alpha - 2 * b) * t j ^ 2 + t j ^ 3 from fun j ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0_erase, herase (fun u ↦ u) 0 hlin, herase (· ^ 2) _ hsq, herase (· ^ 3) 0 hcub]; ring
  linarith

/-- There is no $21$-point spherical $3$-design on $S^9$. -/
theorem no_three_design_s9_twenty_one :
    ¬ ∃ x : Fin 21 → Quadrature.UnitSphere 9, Quadrature.IsSphericalDesign 9 3 x := by
  rintro ⟨x, hx⟩
  exact no_odd_three_design_of_poly_witness (by decide) (by omega) hx
    (4 / 5) (1 / 50) (-9 / 200) (7 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- There is no $25$-point spherical $3$-design on $S^{10}$. -/
theorem no_three_design_s10_twenty_five :
    ¬ ∃ x : Fin 25 → Quadrature.UnitSphere 10, Quadrature.IsSphericalDesign 10 3 x := by
  rintro ⟨x, hx⟩
  exact no_odd_three_design_of_poly_witness (by decide) (by omega) hx
    (1589 / 2000) (3 / 100) (-27 / 1000) (11 / 25) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- There is no $25$-point spherical $3$-design on $S^{11}$. -/
theorem no_three_design_s11_twenty_five :
    ¬ ∃ x : Fin 25 → Quadrature.UnitSphere 11, Quadrature.IsSphericalDesign 11 3 x := by
  rintro ⟨x, hx⟩
  exact no_odd_three_design_of_poly_witness (by decide) (by omega) hx
    (87 / 100) 0 0 (27 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2406_04011

end
