module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2406_18396.LiftingRetracts

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Complex Ellipsoids and Lifted Affine Euclidean Ball Retracts

This module formalizes Example 3.3 of Section 3 (*"Lifting of retracts"*) of Gargi Ghosh and
Włodzimierz Zwonek, *"Holomorphic retracts in the Lie ball and the tetrablock"*
(`arXiv:2406.18396v1`), under standard Lean axioms:

1. **Proper power projections $\pi : \mathcal{E}(p_1, \dots, p_n) \to \mathbb{B}_n$**:
   Explicit properness, multiplicity $\prod_j p_j$, critical set $\mathcal{J}(\pi)$, and branch
   locus $\pi(\mathcal{J}(\pi))$ for $\pi(z_1, \dots, z_n) = (z_1^{p_1}, \dots, z_n^{p_n})$
   from the complex ellipsoid $\mathcal{E}(p_1, \dots, p_n)$ onto $\mathbb{B}_n$.
2. **Holomorphic retractions onto affine slices of $\mathbb{B}_n$ and lifted retracts**:
   Holomorphic retractions of $\mathbb{B}_n$ onto nonempty affine slices $V \cap \mathbb{B}_n$
   biholomorphic to $\mathbb{B}_k$, lifting via `exists_fin_lifted_holomorphic_retracts` to
   $\prod_j p_j$ pairwise disjoint holomorphic retracts in $\mathcal{E}(p_1, \dots, p_n)$
   biholomorphic to $\mathbb{B}_k$, and a concrete intended-domain witness in $\mathcal{E}(2, 1)$.

## Main declarations

* `Papers.arxiv_2406_18396.unitEuclideanBall`,
  `Papers.arxiv_2406_18396.complexEllipsoid`,
  `Papers.arxiv_2406_18396.ellipsoidProj`.
* `Papers.arxiv_2406_18396.criticalSet_ellipsoidProj`,
  `Papers.arxiv_2406_18396.criticalLocus_ellipsoidProj`,
  `Papers.arxiv_2406_18396.isProperHolomorphicMultiplicity_ellipsoidProj`.
* `Papers.arxiv_2406_18396.isHolomorphicRetract_affine_inter_unitEuclideanBall`,
  `Papers.arxiv_2406_18396.ellipsoid_lifted_affine_retract`,
  `Papers.arxiv_2406_18396.ellipsoid_two_one_lifted_disc_retract_witness`.

## Source correspondence

* `main.tex` (Section 3, Example 3.3, lines 644–646):
  `complexEllipsoid`, `ellipsoidProj`, `criticalSet_ellipsoidProj`, `criticalLocus_ellipsoidProj`,
  `isProperHolomorphicMultiplicity_ellipsoidProj`,
  `isHolomorphicRetract_affine_inter_unitEuclideanBall`, `ellipsoid_lifted_affine_retract`,
  `ellipsoid_two_one_lifted_disc_retract_witness`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ComplexInnerProductSpace

namespace Papers.arxiv_2406_18396

/-! ### 4. Complex Ellipsoids $\mathcal{E}(p_1, \dots, p_n)$ and Lifted Ball Retracts -/

section ComplexEllipsoids

/-- The open Euclidean unit ball $\mathbb{B}_n = \{z \in \mathbb{C}^n : \sum_j |z_j|^2 < 1\}$ in
coordinate space `Fin n → ℂ`. -/
def unitEuclideanBall (n : ℕ) : Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | ∑ j : Fin n, ‖z j‖ ^ 2 < 1}

/-- Definitional unfolding of `unitEuclideanBall`. -/
lemma unitEuclideanBall_def (n : ℕ) :
    unitEuclideanBall n = {z : Fin n → ℂ | ∑ j : Fin n, ‖z j‖ ^ 2 < 1} := rfl

@[simp, grind =]
lemma mem_unitEuclideanBall_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ unitEuclideanBall n ↔ ∑ j : Fin n, ‖z j‖ ^ 2 < 1 := Iff.rfl

/-- The complex ellipsoid
$\mathcal{E}(p_1, \dots, p_n) = \{z \in \mathbb{C}^n : \sum_j |z_j|^{2 p_j} < 1\} \subseteq
\mathbb{C}^n$. -/
def complexEllipsoid {n : ℕ} (p : Fin n → ℕ) : Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | ∑ j : Fin n, ‖z j‖ ^ (2 * p j) < 1}

/-- Definitional unfolding of `complexEllipsoid`. -/
lemma complexEllipsoid_def {n : ℕ} (p : Fin n → ℕ) :
    complexEllipsoid p = {z : Fin n → ℂ | ∑ j : Fin n, ‖z j‖ ^ (2 * p j) < 1} := rfl

@[simp, grind =]
lemma mem_complexEllipsoid_iff {n : ℕ} {p : Fin n → ℕ} {z : Fin n → ℂ} :
    z ∈ complexEllipsoid p ↔ ∑ j : Fin n, ‖z j‖ ^ (2 * p j) < 1 := Iff.rfl

/-- For exponents $p = (1, \dots, 1)$, $\mathcal{E}(1, \dots, 1) = \mathbb{B}_n$. -/
@[simp]
lemma complexEllipsoid_const_one (n : ℕ) :
    complexEllipsoid (fun _ : Fin n ↦ 1) = unitEuclideanBall n := rfl

/-- The coordinatewise power map $\pi(z_1, \dots, z_n) = (z_1^{p_1}, \dots, z_n^{p_n})$ mapping
$\mathcal{E}(p_1, \dots, p_n)$ onto $\mathbb{B}_n$. -/
def ellipsoidProj {n : ℕ} (p : Fin n → ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ (z j) ^ (p j)

/-- Definitional unfolding of `ellipsoidProj`. -/
lemma ellipsoidProj_def {n : ℕ} (p : Fin n → ℕ) (z : Fin n → ℂ) :
    ellipsoidProj p z = fun j ↦ (z j) ^ (p j) := rfl

@[simp, grind =]
lemma ellipsoidProj_apply {n : ℕ} (p : Fin n → ℕ) (z : Fin n → ℂ) (j : Fin n) :
    ellipsoidProj p z j = (z j) ^ (p j) := rfl

/-- Every complex ellipsoid $\mathcal{E}(p_1, \dots, p_n)$ is open in $\mathbb{C}^n$. -/
theorem isOpen_complexEllipsoid {n : ℕ} (p : Fin n → ℕ) : IsOpen (complexEllipsoid p) :=
  isOpen_Iio.preimage
    (by fun_prop : Continuous fun z : Fin n → ℂ ↦ ∑ j : Fin n, ‖z j‖ ^ (2 * p j))

/-- The open Euclidean unit ball `unitEuclideanBall n` is open in $\mathbb{C}^n$. -/
theorem isOpen_unitEuclideanBall (n : ℕ) : IsOpen (unitEuclideanBall n) :=
  isOpen_complexEllipsoid (fun _ ↦ 1)

/-- For positive integer exponents $p_j \ge 1$, the origin lies in
$\mathcal{E}(p_1, \dots, p_n)$. -/
theorem zero_mem_complexEllipsoid {n : ℕ} {p : Fin n → ℕ} (hp : ∀ j : Fin n, 1 ≤ p j) :
    (0 : Fin n → ℂ) ∈ complexEllipsoid p := by
  simp only [mem_complexEllipsoid_iff, Pi.zero_apply, norm_zero]
  rw [Finset.sum_eq_zero fun j _ ↦ zero_pow (by have := hp j; omega)]
  exact zero_lt_one

/-- The origin lies in `unitEuclideanBall n`. -/
theorem zero_mem_unitEuclideanBall (n : ℕ) : (0 : Fin n → ℂ) ∈ unitEuclideanBall n :=
  zero_mem_complexEllipsoid (fun _ ↦ le_rfl)

/-- Every complex ellipsoid $\mathcal{E}(p_1, \dots, p_n)$ is balanced: if $|c| \le 1$ and
$z \in \mathcal{E}(p_1, \dots, p_n)$, then $c \cdot z \in \mathcal{E}(p_1, \dots, p_n)$. -/
theorem smul_mem_complexEllipsoid {n : ℕ} {p : Fin n → ℕ} {c : ℂ} (hc : ‖c‖ ≤ 1)
    {z : Fin n → ℂ} (hz : z ∈ complexEllipsoid p) : c • z ∈ complexEllipsoid p := by
  rw [mem_complexEllipsoid_iff] at hz ⊢
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ ?_) hz
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg c) hc)

/-- Every complex ellipsoid $\mathcal{E}(p_1, \dots, p_n)$ is star-convex with respect to $0$. -/
theorem starConvex_complexEllipsoid {n : ℕ} (p : Fin n → ℕ) :
    StarConvex ℝ (0 : Fin n → ℂ) (complexEllipsoid p) := by
  intro z hz a b _ hb hab
  have hnorm : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    linarith
  have hsmul : a • (0 : Fin n → ℂ) + b • z = (b : ℂ) • z := by
    ext j; simp [Complex.real_smul]
  rw [hsmul]
  exact smul_mem_complexEllipsoid hnorm hz

/-- `unitEuclideanBall n` is star-convex with respect to $0$. -/
theorem starConvex_unitEuclideanBall (n : ℕ) :
    StarConvex ℝ (0 : Fin n → ℂ) (unitEuclideanBall n) :=
  starConvex_complexEllipsoid (fun _ ↦ 1)

/-- For $p_j \ge 1$, $\mathcal{E}(p_1, \dots, p_n)$ is connected. -/
theorem isConnected_complexEllipsoid {n : ℕ} {p : Fin n → ℕ} (hp : ∀ j : Fin n, 1 ≤ p j) :
    IsConnected (complexEllipsoid p) :=
  ((starConvex_complexEllipsoid p).isPathConnected (zero_mem_complexEllipsoid hp)).isConnected

/-- `unitEuclideanBall n` is connected. -/
theorem isConnected_unitEuclideanBall (n : ℕ) : IsConnected (unitEuclideanBall n) :=
  isConnected_complexEllipsoid (fun _ ↦ le_rfl)

/-- For $p_j \ge 1$, $\mathcal{E}(p_1, \dots, p_n)$ is simply connected. -/
theorem isSimplyConnected_complexEllipsoid {n : ℕ} {p : Fin n → ℕ} (hp : ∀ j : Fin n, 1 ≤ p j) :
    IsSimplyConnected (complexEllipsoid p) := by
  have hne : (complexEllipsoid p).Nonempty := ⟨0, zero_mem_complexEllipsoid hp⟩
  exact (starConvex_complexEllipsoid p).isSimplyConnected hne

/-- `unitEuclideanBall n` is simply connected. -/
theorem isSimplyConnected_unitEuclideanBall (n : ℕ) :
    IsSimplyConnected (unitEuclideanBall n) :=
  isSimplyConnected_complexEllipsoid (fun _ ↦ le_rfl)

/-- Every point of $\mathcal{E}(p_1, \dots, p_n)$ has coordinate norms strictly less than $1$, so
$\mathcal{E}(p_1, \dots, p_n) \subseteq B_{\infty}(0, 1)$. -/
theorem complexEllipsoid_subset_ball {n : ℕ} (p : Fin n → ℕ) :
    complexEllipsoid p ⊆ ball (0 : Fin n → ℂ) 1 := by
  intro z hz
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  intro j
  have hle : ‖z j‖ ^ (2 * p j) ≤ ∑ i : Fin n, ‖z i‖ ^ (2 * p i) :=
    Finset.single_le_sum (f := fun i : Fin n ↦ ‖z i‖ ^ (2 * p i))
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have hlt : ‖z j‖ ^ (2 * p j) < 1 := lt_of_le_of_lt hle hz
  by_contra hge
  push Not at hge
  exact not_le_of_gt hlt (one_le_pow₀ hge)

/-- Every complex ellipsoid $\mathcal{E}(p_1, \dots, p_n)$ is bounded in $\mathbb{C}^n$. -/
theorem isBounded_complexEllipsoid {n : ℕ} (p : Fin n → ℕ) :
    Bornology.IsBounded (complexEllipsoid p) :=
  isBounded_ball.subset (complexEllipsoid_subset_ball p)

/-- The complex ellipsoid $\mathcal{E}(p_1, \dots, p_n)$ is the exact preimage of
`unitEuclideanBall n` under `ellipsoidProj p`. -/
@[simp]
theorem preimage_ellipsoidProj_unitEuclideanBall {n : ℕ} (p : Fin n → ℕ) :
    ellipsoidProj p ⁻¹' unitEuclideanBall n = complexEllipsoid p := by
  ext z
  simp only [mem_preimage, mem_unitEuclideanBall_iff, mem_complexEllipsoid_iff,
    ellipsoidProj_apply, norm_pow, ← pow_mul, mul_comm 2]

/-- The map `ellipsoidProj p` is globally complex differentiable on `Fin n → ℂ`. -/
theorem differentiable_ellipsoidProj {n : ℕ} (p : Fin n → ℕ) :
    Differentiable ℂ (ellipsoidProj p) :=
  differentiable_pi.mpr fun j ↦ (differentiable_apply j).pow (p j)

private noncomputable def ellipsoidDiagCLM {n : ℕ} (d : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin n ↦ d j • ContinuousLinearMap.proj (R := ℂ) j

private lemma ellipsoidDiagCLM_apply {n : ℕ} (d : Fin n → ℂ) (v : Fin n → ℂ) (j : Fin n) :
    ellipsoidDiagCLM d v j = d j * v j := by
  simp [ellipsoidDiagCLM]

private lemma isInvertible_ellipsoidDiagCLM_iff {n : ℕ} (d : Fin n → ℂ) :
    (ellipsoidDiagCLM d).IsInvertible ↔ ∀ j : Fin n, d j ≠ 0 := by
  constructor
  · rintro ⟨e, he⟩ j hdj
    classical
    have hev : e (Pi.single j (1 : ℂ)) = 0 := by
      change (e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (Pi.single j (1 : ℂ)) = 0
      rw [he]
      ext i
      rw [ellipsoidDiagCLM_apply, Pi.zero_apply]
      by_cases hij : i = j
      · subst hij; simp [hdj]
      · simp [Pi.single_eq_of_ne hij]
    have h0 : Pi.single j (1 : ℂ) = 0 := e.injective (hev.trans (map_zero e).symm)
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 j)
  · intro hd
    let invCLM : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := ellipsoidDiagCLM (fun j ↦ (d j)⁻¹)
    let e : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
      ContinuousLinearEquiv.equivOfInverse (ellipsoidDiagCLM d) invCLM
        (fun v ↦ by
          ext j
          simp only [invCLM, ellipsoidDiagCLM_apply]
          rw [← mul_assoc, inv_mul_cancel₀ (hd j), one_mul])
        (fun w ↦ by
          ext j
          simp only [invCLM, ellipsoidDiagCLM_apply]
          rw [← mul_assoc, mul_inv_cancel₀ (hd j), one_mul])
    exact ⟨e, rfl⟩

private lemma hasFDerivAt_ellipsoidProj {n : ℕ} (p : Fin n → ℕ) (z : Fin n → ℂ) :
    HasFDerivAt (ellipsoidProj p)
      (ellipsoidDiagCLM (fun j ↦ (p j : ℂ) * z j ^ (p j - 1))) z := by
  change HasFDerivAt (fun x j ↦ (x j) ^ (p j))
    (ContinuousLinearMap.pi fun j : Fin n ↦
      ((p j : ℂ) * z j ^ (p j - 1)) • ContinuousLinearMap.proj (R := ℂ) j) z
  rw [hasFDerivAt_pi]
  intro j
  have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).hasFDerivAt (x := z)
  convert (hasDerivAt_pow (p j) (z j)).comp_hasFDerivAt z h1 using 1
  ext v
  simp

/-- Explicit description of the critical set $\mathcal{J}(\pi)$ of `ellipsoidProj p` on
$\mathcal{E}(p_1, \dots, p_n)$ for positive integers $p_j \ge 1$:
$$\mathcal{J}(\pi) = \{z \in \mathcal{E}(p_1, \dots, p_n) :
\exists i,\; 2 \le p_i \wedge z_i = 0\}.$$ -/
theorem criticalSet_ellipsoidProj {n : ℕ} {p : Fin n → ℕ} (hp : ∀ j : Fin n, 1 ≤ p j) :
    criticalSet (complexEllipsoid p) (ellipsoidProj p) =
      {z ∈ complexEllipsoid p | ∃ i : Fin n, 2 ≤ p i ∧ z i = 0} := by
  ext z
  simp only [mem_criticalSet_iff, mem_ofPred_eq, (hasFDerivAt_ellipsoidProj p z).fderiv,
    isInvertible_ellipsoidDiagCLM_iff]
  push Not
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    have hpi0 : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp i; omega)
    have hpow : z i ^ (p i - 1) = 0 := (mul_eq_zero.mp hi).resolve_left hpi0
    by_cases h2 : 2 ≤ p i
    · exact ⟨i, h2, (pow_eq_zero_iff (by omega : p i - 1 ≠ 0)).mp hpow⟩
    · have hp1 : p i = 1 := by have := hp i; omega
      simp [hp1] at hpow
  · rintro ⟨i, h2, hzi⟩
    have hexp : p i - 1 ≠ 0 := by omega
    exact ⟨i, by simp [hzi, zero_pow hexp]⟩

/-- Explicit description of the branch locus $\pi(\mathcal{J}(\pi))$ of `ellipsoidProj p` in
`unitEuclideanBall n` for $p_j \ge 1$:
$$\pi(\mathcal{J}(\pi)) = \{w \in \mathbb{B}_n : \exists i,\; 2 \le p_i \wedge w_i = 0\}.$$ -/
theorem criticalLocus_ellipsoidProj {n : ℕ} {p : Fin n → ℕ} (hp : ∀ j : Fin n, 1 ≤ p j) :
    criticalLocus (complexEllipsoid p) (ellipsoidProj p) =
      {w ∈ unitEuclideanBall n | ∃ i : Fin n, 2 ≤ p i ∧ w i = 0} := by
  rw [criticalLocus_def, criticalSet_ellipsoidProj hp]
  ext w
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz, i, h2, hzi⟩, rfl⟩
    have hw : ellipsoidProj p z ∈ unitEuclideanBall n := by
      rwa [← mem_preimage, preimage_ellipsoidProj_unitEuclideanBall]
    have hpi : p i ≠ 0 := by omega
    exact ⟨hw, i, h2, by simp [ellipsoidProj_apply, hzi, zero_pow hpi]⟩
  · rintro ⟨hw, i, h2, hwi⟩
    classical
    let z : Fin n → ℂ := fun j ↦ if j = i then 0 else (w j) ^ ((p j : ℂ)⁻¹)
    have hπz : ellipsoidProj p z = w := by
      ext j
      simp only [ellipsoidProj_apply, z]
      split_ifs with hji
      · subst hji
        rw [zero_pow (by omega : p j ≠ 0), hwi]
      · exact Complex.cpow_nat_inv_pow (w j) (by have := hp j; omega)
    have hz : z ∈ complexEllipsoid p := by
      rw [← preimage_ellipsoidProj_unitEuclideanBall, mem_preimage, hπz]
      exact hw
    exact ⟨z, ⟨hz, i, h2, by simp [z]⟩, hπz⟩

private lemma encard_pow_fiber_eq {m : ℕ} (hm : 1 ≤ m) {a : ℂ} (ha : 2 ≤ m → a ≠ 0) :
    {c : ℂ | c ^ m = a}.encard = (m : ℕ∞) := by
  by_cases h2 : 2 ≤ m
  · have ha0 : a ≠ 0 := ha h2
    have hm0 : m ≠ 0 := by omega
    have : NeZero m := ⟨hm0⟩
    let c₀ : ℂ := a ^ ((m : ℂ)⁻¹)
    have hc₀_pow : c₀ ^ m = a := Complex.cpow_nat_inv_pow a hm0
    have hc₀_ne : c₀ ≠ 0 := fun h ↦ ha0 (by rw [← hc₀_pow, h, zero_pow hm0])
    let ζMap : ZMod m → rootsOfUnity m ℂ :=
      rootsOfUnityCircleEquiv m ∘ ZMod.rootsOfUnityAddChar m
    have hζ_bij : Bijective ζMap :=
      (rootsOfUnityCircleEquiv m).bijective.comp (bijective_rootsOfUnityAddChar m)
    let φ : ZMod m → {c : ℂ // c ^ m = a} := fun r ↦
      ⟨c₀ * (((ζMap r : rootsOfUnity m ℂ) : ℂˣ) : ℂ), by
        rw [mul_pow, hc₀_pow, (mem_rootsOfUnity' m _).mp (ζMap r).2, mul_one]⟩
    have hφ_bij : Bijective φ := by
      refine ⟨fun r₁ r₂ h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · have hval : c₀ * (((ζMap r₁ : rootsOfUnity m ℂ) : ℂˣ) : ℂ) =
            c₀ * (((ζMap r₂ : rootsOfUnity m ℂ) : ℂˣ) : ℂ) := congr_arg Subtype.val h
        exact hζ_bij.1 (rootsOfUnity.coe_injective (mul_left_cancel₀ hc₀_ne hval))
      · have hdiv : (c / c₀) ^ m = 1 := by rw [div_pow, hc, hc₀_pow, div_self ha0]
        obtain ⟨r, hr⟩ := hζ_bij.2 (rootsOfUnity.mkOfPowEq (c / c₀) hdiv)
        refine ⟨r, Subtype.ext ?_⟩
        change c₀ * (((ζMap r : rootsOfUnity m ℂ) : ℂˣ) : ℂ) = c
        rw [hr, rootsOfUnity.coe_mkOfPowEq, mul_div_cancel₀ _ hc₀_ne]
    rw [Set.encard_ofPred, ← ENat.card_congr (Equiv.ofBijective φ hφ_bij),
      ENat.card_eq_coe_fintype_card, ZMod.card]
  · have hm1 : m = 1 := by omega
    subst hm1
    have heq : {c : ℂ | c ^ 1 = a} = {a} := by ext c; simp
    rw [heq]
    simp

/-- **Properness and multiplicity $\prod_{j=1}^n p_j$ of `ellipsoidProj p`**: for any positive
integers $p_1, \dots, p_n \ge 1$, the map $\pi(z_1, \dots, z_n) = (z_1^{p_1}, \dots, z_n^{p_n})$
is a proper holomorphic map of multiplicity $\prod_{j=1}^n p_j$ from
$\mathcal{E}(p_1, \dots, p_n)$ onto $\mathbb{B}_n$. -/
theorem isProperHolomorphicMultiplicity_ellipsoidProj {n : ℕ} {p : Fin n → ℕ}
    (hp : ∀ j : Fin n, 1 ≤ p j) :
    IsProperHolomorphicMultiplicity (∏ j : Fin n, p j) (complexEllipsoid p)
      (unitEuclideanBall n) (ellipsoidProj p) := by
  refine ⟨Finset.one_le_prod fun j _ ↦ hp j,
    isOpen_complexEllipsoid p, isConnected_complexEllipsoid hp,
    isOpen_unitEuclideanBall n, isConnected_unitEuclideanBall n,
    (differentiable_ellipsoidProj p).differentiableOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    let z : Fin n → ℂ := fun j ↦ (w j) ^ ((p j : ℂ)⁻¹)
    have hπz : ellipsoidProj p z = w :=
      funext fun j ↦ Complex.cpow_nat_inv_pow (w j) (by have := hp j; omega)
    have hz : z ∈ complexEllipsoid p := by
      rw [← preimage_ellipsoidProj_unitEuclideanBall, mem_preimage, hπz]; exact hw
    exact ⟨z, hz, hπz⟩
  · intro z hz
    rwa [← preimage_ellipsoidProj_unitEuclideanBall, mem_preimage] at hz
  · intro K hKsub hKcomp
    have hsub' : ellipsoidProj p ⁻¹' K ⊆ complexEllipsoid p := by
      rw [← preimage_ellipsoidProj_unitEuclideanBall]; exact preimage_mono hKsub
    rw [inter_eq_right.mpr hsub']
    exact Metric.isCompact_of_isClosed_isBounded
      (hKcomp.isClosed.preimage (differentiable_ellipsoidProj p).continuous)
      ((isBounded_complexEllipsoid p).subset hsub')
  · rw [criticalLocus_ellipsoidProj hp]
    let C : Set (Fin n → ℂ) := ⋃ i : Fin n, {w : Fin n → ℂ | 2 ≤ p i ∧ w i = 0}
    have hC : IsClosed C :=
      isClosed_iUnion_of_finite fun i ↦ isClosed_const.inter (isClosed_eq (continuous_apply i)
        continuous_const)
    have heq : (Subtype.val ⁻¹' {w ∈ unitEuclideanBall n | ∃ i : Fin n, 2 ≤ p i ∧ w i = 0} :
        Set (unitEuclideanBall n)) = Subtype.val ⁻¹' C := by
      ext ⟨w, hw⟩
      exact ⟨fun ⟨_, i, h2, h0⟩ ↦ mem_iUnion.mpr ⟨i, h2, h0⟩,
        fun h ↦ let ⟨i, h2, h0⟩ := mem_iUnion.mp h; ⟨hw, i, h2, h0⟩⟩
    rw [heq]
    exact hC.preimage continuous_subtype_val
  · rw [criticalLocus_ellipsoidProj hp]
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, zero_mem_unitEuclideanBall 0, fun ⟨_, i, _⟩ ↦ Fin.elim0 i⟩
    · let w₀ : Fin n → ℂ := fun _ ↦ (1 : ℂ) / (2 * n : ℂ)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hw₀_ball : w₀ ∈ unitEuclideanBall n := by
        rw [mem_unitEuclideanBall_iff]
        have hnorm : ∀ j : Fin n, ‖w₀ j‖ ^ 2 = 1 / (4 * (n : ℝ) ^ 2) := fun _ ↦ by
          simp only [w₀, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
          ring
        simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hle : (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) = 1 / (4 * (n : ℝ)) := by field_simp
        rw [hle]
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        exact (div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (show (4 : ℝ) ≤ 4 * (n : ℝ) by linarith)).trans_lt (by norm_num)
      have hw₀_ne : ∀ i : Fin n, w₀ i ≠ 0 := fun _ ↦
        div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn0))
      exact ⟨w₀, hw₀_ball, fun ⟨_, i, _, h0⟩ ↦ hw₀_ne i h0⟩
  · rw [criticalLocus_ellipsoidProj hp]
    intro w ⟨hw_ball, hw_reg⟩
    let S : Fin n → Set ℂ := fun j ↦ {c : ℂ | c ^ p j = w j}
    have hfib : complexEllipsoid p ∩ ellipsoidProj p ⁻¹' {w} = Set.pi univ S := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_univ_pi, S, mem_ofPred_eq]
      refine ⟨fun ⟨_, hπz⟩ j ↦ by simpa [ellipsoidProj_apply] using congr_fun hπz j, fun h ↦ ?_⟩
      have hπz : ellipsoidProj p z = w := funext h
      have hz : z ∈ complexEllipsoid p := by
        rw [← preimage_ellipsoidProj_unitEuclideanBall, mem_preimage, hπz]; exact hw_ball
      exact ⟨hz, hπz⟩
    rw [hfib]
    have hencard : (Set.pi univ S).encard = ((∏ j : Fin n, p j : ℕ) : ℕ∞) := by
      rw [Set.encard_pi_eq_prod_encard, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j _ ↦
        encard_pow_fiber_eq (hp j) fun h2 h0 ↦ hw_reg ⟨hw_ball, j, h2, h0⟩
    have hfin : (Set.pi univ S).Finite := Set.finite_of_encard_eq_coe hencard
    exact Nat.cast_injective (R := ℕ∞) (by rw [hfin.cast_ncard_eq, hencard])

/-! #### Holomorphic Retractions onto Affine Slices of `unitEuclideanBall n` -/

private noncomputable def piToEuclideanCLE (n : ℕ) :
    (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv

private lemma norm_sq_piToEuclideanCLE {n : ℕ} (z : Fin n → ℂ) :
    ‖piToEuclideanCLE n z‖ ^ 2 = ∑ j : Fin n, ‖z j‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (piToEuclideanCLE n z)

private lemma norm_lt_one_of_sq_lt_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 < 1) : ‖x‖ < 1 := by
  by_contra hge
  push Not at hge
  exact not_le_of_gt h (one_le_pow₀ hge)

private lemma norm_add_sq_of_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : H) (h : ⟪a, b⟫ = 0) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b h

private lemma mem_unitEuclideanBall_iff_norm_piToEuclideanCLE {n : ℕ} (z : Fin n → ℂ) :
    z ∈ unitEuclideanBall n ↔ ‖piToEuclideanCLE n z‖ < 1 := by
  rw [mem_unitEuclideanBall_iff, ← norm_sq_piToEuclideanCLE]
  exact ⟨norm_lt_one_of_sq_lt_one, fun h ↦ pow_lt_one₀ (norm_nonneg _) h two_ne_zero⟩

/-- The open Euclidean unit ball `unitEuclideanBall n` in `Fin n → ℂ` is biholomorphically
equivalent to the metric open unit ball `ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem unitEuclideanBall_isBiholomorphicEquiv_euclideanBall (n : ℕ) :
    Complex.IsBiholomorphicEquiv (unitEuclideanBall n)
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have himg : piToEuclideanCLE n '' unitEuclideanBall n =
      ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [mem_ball_zero_iff, ← mem_unitEuclideanBall_iff_norm_piToEuclideanCLE]
    · intro hx
      refine ⟨(piToEuclideanCLE n).symm x, ?_, (piToEuclideanCLE n).apply_symm_apply x⟩
      rw [mem_unitEuclideanBall_iff_norm_piToEuclideanCLE,
        (piToEuclideanCLE n).apply_symm_apply, ← mem_ball_zero_iff]
      exact hx
  rw [← himg]
  exact (piToEuclideanCLE n).isBiholomorphicEquiv_image (unitEuclideanBall n)

private lemma bergman_proj_ineq {n : ℕ} (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    [S.HasOrthogonalProjection] {c x : EuclideanSpace ℂ (Fin n)}
    (hc_orth : c ∈ Sᗮ) (hc_lt : ‖c‖ < 1) (hx : ‖x‖ < 1) :
    (1 - ‖c‖ ^ 2) * ‖S.starProjection x‖ ^ 2 < ‖(1 : ℂ) - ⟪c, x⟫‖ ^ 2 := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      one_mul, inner_zero_left, norm_one, one_pow]
    have horth : ⟪S.starProjection x, x - S.starProjection x⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem x)
        (S.sub_starProjection_mem_orthogonal x)
    have hpyth : ‖x‖ ^ 2 = ‖S.starProjection x‖ ^ 2 + ‖x - S.starProjection x‖ ^ 2 := by
      conv_lhs => rw [(add_sub_cancel (S.starProjection x) x).symm]
      exact norm_add_sq_of_orth _ _ horth
    linarith [pow_lt_one₀ (norm_nonneg x) hx two_ne_zero, sq_nonneg ‖x - S.starProjection x‖]
  · let α : ℝ := ‖c‖
    have hα_pos : 0 < α := norm_pos_iff.mpr hc0
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    have h1α : 0 < 1 - α ^ 2 := by linarith [pow_lt_one₀ hα_pos.le hc_lt two_ne_zero]
    let u : EuclideanSpace ℂ (Fin n) := ((α : ℂ)⁻¹) • c
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
      exact inv_mul_cancel₀ hα_pos.ne'
    have hc_eq : (α : ℂ) • u = c := by simp [u, smul_smul, mul_inv_cancel₀ hα_ne]
    have hu_orth : u ∈ Sᗮ := Submodule.smul_mem _ _ hc_orth
    let p : EuclideanSpace ℂ (Fin n) := S.starProjection x
    let lam : ℂ := ⟪u, x⟫
    let r : EuclideanSpace ℂ (Fin n) := x - p - lam • u
    have hpu : ⟪p, u⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem x) hu_orth
    have hup : ⟪u, p⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (S.starProjection_apply_mem x) hu_orth
    have hpxp : ⟪p, x - p⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem x)
        (S.sub_starProjection_mem_orthogonal x)
    have huu : ⟪u, u⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
    have hpr : ⟪p, r⟫ = 0 := by
      change ⟪p, (x - p) - lam • u⟫ = 0
      rw [inner_sub_right, inner_smul_right, hpxp, hpu, mul_zero, sub_zero]
    have hur : ⟪u, r⟫ = 0 := by
      change ⟪u, x - p - lam • u⟫ = 0
      rw [inner_sub_right, inner_sub_right, inner_smul_right, hup, huu, sub_zero, mul_one]
      exact sub_self lam
    have h_orth1 : ⟪p, lam • u⟫ = 0 := by rw [inner_smul_right, hpu, mul_zero]
    have h_orth2 : ⟪p + lam • u, r⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, hpr, hur, mul_zero, add_zero]
    have hx_decomp : x = (p + lam • u) + r := by simp [r]
    have hpyth2 : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖lam‖ ^ 2 + ‖r‖ ^ 2 := by
      conv_lhs => rw [hx_decomp]
      rw [norm_add_sq_of_orth _ _ h_orth2, norm_add_sq_of_orth _ _ h_orth1, norm_smul, hu_norm,
        mul_one]
    have hp_lt : ‖p‖ ^ 2 < 1 - ‖lam‖ ^ 2 := by
      linarith [pow_lt_one₀ (norm_nonneg x) hx two_ne_zero, sq_nonneg ‖r‖]
    have hcx : ⟪c, x⟫ = (α : ℂ) * lam := by
      rw [← hc_eq, inner_smul_left, Complex.conj_ofReal]
    have halg : ‖(1 : ℂ) - (α : ℂ) * lam‖ ^ 2 - (1 - α ^ 2) * (1 - ‖lam‖ ^ 2) =
        (lam.re - α) ^ 2 + lam.im ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im]
      ring
    have hle_alg : (1 - α ^ 2) * (1 - ‖lam‖ ^ 2) ≤ ‖(1 : ℂ) - ⟪c, x⟫‖ ^ 2 := by
      rw [hcx]
      linarith [sq_nonneg (lam.re - α), sq_nonneg lam.im]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hp_lt h1α) hle_alg

/-- Every nonempty intersection $M = V \cap \mathbb{B}_n$ of a complex affine subspace
$V \subseteq \mathbb{C}^n$ (`Fin n → ℂ`) with `unitEuclideanBall n` is a simply connected
holomorphic retract of `unitEuclideanBall n`; moreover, if $\dim_{\mathbb{C}} V = k$, then $M$ is
biholomorphically equivalent to `unitEuclideanBall k` (and hence to
`ball (0 : EuclideanSpace ℂ (Fin k)) 1`). -/
theorem isHolomorphicRetract_affine_inter_unitEuclideanBall {n k : ℕ}
    (V : AffineSubspace ℂ (Fin n → ℂ)) (hk : Module.finrank ℂ V.direction = k)
    (hne : ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n).Nonempty) :
    (∃ r : (Fin n → ℂ) → (Fin n → ℂ),
      IsHolomorphicRetraction (unitEuclideanBall n) r ∧
      r '' unitEuclideanBall n = (V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) ∧
    IsHolomorphicRetract (unitEuclideanBall n)
      ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) ∧
    IsSimplyConnected ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) ∧
    Complex.IsBiholomorphicEquiv ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n)
      (unitEuclideanBall k) ∧
    Complex.IsBiholomorphicEquiv ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n)
      (ball (0 : EuclideanSpace ℂ (Fin k)) 1) := by
  obtain ⟨z₀, hz₀V, hz₀B⟩ := hne
  let x₀ : EuclideanSpace ℂ (Fin n) := piToEuclideanCLE n z₀
  have hx₀ : ‖x₀‖ < 1 := (mem_unitEuclideanBall_iff_norm_piToEuclideanCLE z₀).mp hz₀B
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    V.direction.map (piToEuclideanCLE n).toLinearEquiv.toLinearMap
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  let c : EuclideanSpace ℂ (Fin n) := x₀ - S.starProjection x₀
  have hc_orth : c ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x₀
  have hc_proj : S.starProjection c = 0 :=
    S.eq_starProjection_of_mem_orthogonal (zero_mem S) (by simpa using hc_orth)
  have hc_lt : ‖c‖ < 1 := norm_lt_one_of_sq_lt_one <| by
    have horth : ⟪S.starProjection x₀, c⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem x₀) hc_orth
    have hpyth : ‖x₀‖ ^ 2 = ‖S.starProjection x₀‖ ^ 2 + ‖c‖ ^ 2 := by
      conv_lhs => rw [(add_sub_cancel (S.starProjection x₀) x₀).symm]
      exact norm_add_sq_of_orth _ _ horth
    linarith [pow_lt_one₀ (norm_nonneg x₀) hx₀ two_ne_zero, sq_nonneg ‖S.starProjection x₀‖]
  have hc2_pos : 0 < 1 - ‖c‖ ^ 2 := by
    linarith [pow_lt_one₀ (norm_nonneg c) hc_lt two_ne_zero]
  have hmem_V_iff : ∀ z : Fin n → ℂ,
      z ∈ (V : Set (Fin n → ℂ)) ↔ piToEuclideanCLE n z - c ∈ S := fun z ↦ by
    have h1 : z ∈ (V : Set (Fin n → ℂ)) ↔ z - z₀ ∈ V.direction := by
      simpa [vsub_eq_sub] using (AffineSubspace.vsub_right_mem_direction_iff_mem hz₀V z).symm
    have h2 : z - z₀ ∈ V.direction ↔ piToEuclideanCLE n z - x₀ ∈ S := by
      refine ⟨fun hz ↦ ⟨z - z₀, hz, by simp [x₀, map_sub]⟩, fun ⟨u, hu, heq⟩ ↦ ?_⟩
      have hLu : piToEuclideanCLE n u = piToEuclideanCLE n (z - z₀) := by
        rw [map_sub]; exact heq
      exact (piToEuclideanCLE n).injective hLu ▸ hu
    have hdiff : (piToEuclideanCLE n z - c) - (piToEuclideanCLE n z - x₀) =
        S.starProjection x₀ := by simp [c]
    have h3 : piToEuclideanCLE n z - x₀ ∈ S ↔ piToEuclideanCLE n z - c ∈ S :=
      ⟨fun h ↦ by simpa [← hdiff] using S.add_mem h (S.starProjection_apply_mem x₀),
        fun h ↦ by simpa [← hdiff] using S.sub_mem h (S.starProjection_apply_mem x₀)⟩
    exact h1.trans (h2.trans h3)
  let RE : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun x ↦
    c + (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) / ((1 : ℂ) - ⟪c, x⟫)) • S.starProjection x
  let r : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦
    (piToEuclideanCLE n).symm (RE (piToEuclideanCLE n z))
  have hdenom_ne : ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ < 1 → (1 : ℂ) - ⟪c, x⟫ ≠ 0 := by
    intro x hx h0
    have h1 : (⟪c, x⟫ : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖(⟪c, x⟫ : ℂ)‖ = 1 := by rw [h1, norm_one]
    have hlt : ‖c‖ * ‖x‖ < 1 * 1 := mul_lt_mul'' hc_lt hx (norm_nonneg c) (norm_nonneg x)
    linarith [norm_inner_le_norm (𝕜 := ℂ) c x]
  have hRE_diff : DifferentiableOn ℂ RE (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    let ballE : Set (EuclideanSpace ℂ (Fin n)) := ball 0 1
    have hnum : DifferentiableOn ℂ
        (fun _ : EuclideanSpace ℂ (Fin n) ↦ ((1 - ‖c‖ ^ 2 : ℝ) : ℂ)) ballE :=
      differentiableOn_const _
    have hden : DifferentiableOn ℂ (fun x : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ) - ⟪c, x⟫) ballE :=
      ((differentiable_const (1 : ℂ)).sub
        (innerSL ℂ c : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiable).differentiableOn
    have hcoef : DifferentiableOn ℂ
        (fun x : EuclideanSpace ℂ (Fin n) ↦
          ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) / ((1 : ℂ) - ⟪c, x⟫)) ballE :=
      (hnum.mul (hden.inv fun x hx ↦ hdenom_ne x (mem_ball_zero_iff.mp hx))).congr
        fun _ _ ↦ div_eq_mul_inv _ _
    exact (hcoef.smul S.starProjection.differentiable.differentiableOn).const_add c
  have hr_diff : DifferentiableOn ℂ r (unitEuclideanBall n) :=
    (piToEuclideanCLE n).symm.differentiable.comp_differentiableOn
      (hRE_diff.comp (piToEuclideanCLE n).differentiable.differentiableOn fun z hz ↦
        mem_ball_zero_iff.mpr ((mem_unitEuclideanBall_iff_norm_piToEuclideanCLE z).mp hz))
  have hr_maps : MapsTo r (unitEuclideanBall n)
      ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) := fun z hz ↦ by
    have hx : ‖piToEuclideanCLE n z‖ < 1 :=
      (mem_unitEuclideanBall_iff_norm_piToEuclideanCLE z).mp hz
    refine ⟨(hmem_V_iff _).mpr (by
      simp only [r, ContinuousLinearEquiv.apply_symm_apply, RE, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (S.starProjection_apply_mem _)), ?_⟩
    rw [mem_unitEuclideanBall_iff_norm_piToEuclideanCLE]
    simp only [r, ContinuousLinearEquiv.apply_symm_apply]
    set q : ℂ := ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) / ((1 : ℂ) - ⟪c, piToEuclideanCLE n z⟫)
    have horth : ⟪c, q • S.starProjection (piToEuclideanCLE n z)⟫ = 0 := by
      rw [inner_smul_right, Submodule.inner_left_of_mem_orthogonal
        (S.starProjection_apply_mem _) hc_orth, mul_zero]
    have hpyth : ‖RE (piToEuclideanCLE n z)‖ ^ 2 =
        ‖c‖ ^ 2 + ‖q • S.starProjection (piToEuclideanCLE n z)‖ ^ 2 :=
      norm_add_sq_of_orth _ _ horth
    have hden_pos : 0 < ‖(1 : ℂ) - ⟪c, piToEuclideanCLE n z⟫‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hdenom_ne _ hx))
    have hq_norm : ‖q • S.starProjection (piToEuclideanCLE n z)‖ ^ 2 =
        ((1 - ‖c‖ ^ 2) ^ 2 * ‖S.starProjection (piToEuclideanCLE n z)‖ ^ 2) /
          ‖(1 : ℂ) - ⟪c, piToEuclideanCLE n z⟫‖ ^ 2 := by
      rw [norm_smul, mul_pow, ← div_mul_eq_mul_div]
      simp only [q, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc2_pos, div_pow]
    have hterm_lt : ‖q • S.starProjection (piToEuclideanCLE n z)‖ ^ 2 < 1 - ‖c‖ ^ 2 := by
      rw [hq_norm, div_lt_iff₀ hden_pos]
      have hberg := mul_lt_mul_of_pos_left (bergman_proj_ineq S hc_orth hc_lt hx) hc2_pos
      linarith
    exact norm_lt_one_of_sq_lt_one (by linarith)
  have hr_fix : ∀ z ∈ (V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n, r z = z := by
    rintro z ⟨hzV, _⟩
    have hs : piToEuclideanCLE n z - c ∈ S := (hmem_V_iff z).mp hzV
    set s : EuclideanSpace ℂ (Fin n) := piToEuclideanCLE n z - c
    have hLz : piToEuclideanCLE n z = c + s := (add_sub_cancel c _).symm
    have hproj : S.starProjection (piToEuclideanCLE n z) = s := by
      rw [hLz, map_add, hc_proj, zero_add]
      exact S.eq_starProjection_of_mem_orthogonal hs (by simp)
    have hinner : ⟪c, piToEuclideanCLE n z⟫ = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [hLz, inner_add_right, Submodule.inner_left_of_mem_orthogonal hs hc_orth, add_zero,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    have hc2_ne : ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc2_pos.ne'
    have hsub : (1 : ℂ) - ((‖c‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hRE_eq : RE (piToEuclideanCLE n z) = piToEuclideanCLE n z := by
      dsimp only [RE]
      rw [hproj, hinner, hsub, div_self hc2_ne, one_smul, ← hLz]
    dsimp only [r]
    rw [hRE_eq, ContinuousLinearEquiv.symm_apply_apply]
  have hr_retraction : IsHolomorphicRetraction (unitEuclideanBall n) r :=
    ⟨hr_diff, hr_maps.mono_right inter_subset_right, fun z hz ↦ hr_fix (r z) (hr_maps hz)⟩
  have hr_img : r '' unitEuclideanBall n = (V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n :=
    Subset.antisymm hr_maps.image_subset fun z hz ↦ ⟨z, hz.2, hr_fix z hz⟩
  have hretract : IsHolomorphicRetract (unitEuclideanBall n)
      ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) := ⟨r, hr_retraction, hr_img⟩
  have hS_dim : Module.finrank ℂ S = k :=
    (V.direction.equivMapOfInjective (piToEuclideanCLE n).toLinearEquiv.toLinearMap
      (piToEuclideanCLE n).injective).finrank_eq.symm.trans hk
  let b : OrthonormalBasis (Fin k) ℂ S := (stdOrthonormalBasis ℂ S).reindex (finCongr hS_dim)
  let eS : (Fin k → ℂ) ≃L[ℂ] S :=
    (piToEuclideanCLE k).trans b.repr.symm.toContinuousLinearEquiv
  have heS_norm : ∀ u : Fin k → ℂ,
      ‖(eS u : EuclideanSpace ℂ (Fin n))‖ ^ 2 = ∑ j : Fin k, ‖u j‖ ^ 2 := fun u ↦ by
    change ‖(b.repr.symm (piToEuclideanCLE k u) : S)‖ ^ 2 = ∑ j : Fin k, ‖u j‖ ^ 2
    rw [LinearIsometryEquiv.norm_map, norm_sq_piToEuclideanCLE]
  let rad : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr hc2_pos
  have hrad_sq : rad ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt hc2_pos.le
  have hrad_ne : (rad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrad_pos.ne'
  let Φ_ball : (Fin k → ℂ) → (Fin n → ℂ) := fun u ↦
    (piToEuclideanCLE n).symm (c + (rad : ℂ) • (eS u : EuclideanSpace ℂ (Fin n)))
  let projS : EuclideanSpace ℂ (Fin n) →L[ℂ] S := S.orthogonalProjectionOnto
  let Ψ_ball : (Fin n → ℂ) → (Fin k → ℂ) := fun z ↦
    eS.symm (((rad : ℂ)⁻¹) • projS (piToEuclideanCLE n z - c))
  have hΦ_diff : Differentiable ℂ Φ_ball :=
    (piToEuclideanCLE n).symm.differentiable.comp
      ((((S.subtypeL.comp eS.toContinuousLinearMap).differentiable).const_smul
        (rad : ℂ)).const_add c)
  have hΨ_diff : Differentiable ℂ Ψ_ball :=
    eS.symm.differentiable.comp ((projS.differentiable.comp
      ((piToEuclideanCLE n).differentiable.sub_const c)).const_smul ((rad : ℂ)⁻¹))
  have hΦ_maps : MapsTo Φ_ball (unitEuclideanBall k)
      ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) := fun u hu ↦ by
    refine ⟨(hmem_V_iff _).mpr (by
      simp only [Φ_ball, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (eS u).2), ?_⟩
    rw [mem_unitEuclideanBall_iff_norm_piToEuclideanCLE]
    simp only [Φ_ball, ContinuousLinearEquiv.apply_symm_apply]
    have horth : ⟪c, (rad : ℂ) • (eS u : EuclideanSpace ℂ (Fin n))⟫ = 0 := by
      rw [inner_smul_right, Submodule.inner_left_of_mem_orthogonal (eS u).2 hc_orth, mul_zero]
    have hpyth : ‖c + (rad : ℂ) • (eS u : EuclideanSpace ℂ (Fin n))‖ ^ 2 =
        ‖c‖ ^ 2 + (1 - ‖c‖ ^ 2) * (∑ j : Fin k, ‖u j‖ ^ 2) := by
      rw [norm_add_sq_of_orth _ _ horth, norm_smul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hrad_pos, hrad_sq, heS_norm]
    have hu' : ∑ j : Fin k, ‖u j‖ ^ 2 < 1 := hu
    exact norm_lt_one_of_sq_lt_one (by nlinarith)
  have hΨ_maps : MapsTo Ψ_ball ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n)
      (unitEuclideanBall k) := by
    rintro z ⟨hzV, hzB⟩
    have hs : piToEuclideanCLE n z - c ∈ S := (hmem_V_iff z).mp hzV
    have hproj : (projS (piToEuclideanCLE n z - c) : EuclideanSpace ℂ (Fin n)) =
        piToEuclideanCLE n z - c :=
      S.eq_starProjection_of_mem_orthogonal hs (by simp)
    rw [mem_unitEuclideanBall_iff, ← heS_norm]
    simp only [Ψ_ball, ContinuousLinearEquiv.apply_symm_apply, Submodule.coe_smul, hproj]
    rw [norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrad_pos,
      inv_pow, hrad_sq]
    have horth : ⟪c, piToEuclideanCLE n z - c⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hs hc_orth
    have hpyth : ‖piToEuclideanCLE n z‖ ^ 2 = ‖c‖ ^ 2 + ‖piToEuclideanCLE n z - c‖ ^ 2 := by
      conv_lhs => rw [(add_sub_cancel c (piToEuclideanCLE n z)).symm]
      exact norm_add_sq_of_orth _ _ horth
    have hLz_lt := pow_lt_one₀ (norm_nonneg _)
      ((mem_unitEuclideanBall_iff_norm_piToEuclideanCLE z).mp hzB) two_ne_zero
    exact (inv_mul_lt_iff₀ hc2_pos).mpr (by linarith)
  have hleft : LeftInvOn Ψ_ball Φ_ball (unitEuclideanBall k) := fun u _ ↦ by
    have hproj : projS ((rad : ℂ) • (eS u : EuclideanSpace ℂ (Fin n))) = (rad : ℂ) • eS u :=
      Subtype.ext (S.eq_starProjection_of_mem_orthogonal
        (Submodule.smul_mem _ _ (eS u).2) (by simp))
    dsimp only [Ψ_ball, Φ_ball]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_left, hproj, smul_smul,
      inv_mul_cancel₀ hrad_ne, one_smul, ContinuousLinearEquiv.symm_apply_apply]
  have hright : RightInvOn Ψ_ball Φ_ball ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) := by
    rintro z ⟨hzV, _⟩
    have hs : piToEuclideanCLE n z - c ∈ S := (hmem_V_iff z).mp hzV
    have hproj : (projS (piToEuclideanCLE n z - c) : EuclideanSpace ℂ (Fin n)) =
        piToEuclideanCLE n z - c :=
      S.eq_starProjection_of_mem_orthogonal hs (by simp)
    dsimp only [Φ_ball, Ψ_ball]
    rw [ContinuousLinearEquiv.apply_symm_apply, Submodule.coe_smul, hproj, smul_smul,
      mul_inv_cancel₀ hrad_ne, one_smul, add_sub_cancel,
      ContinuousLinearEquiv.symm_apply_apply]
  have hbihol_k : Complex.IsBiholomorphicEquiv
      ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) (unitEuclideanBall k) :=
    (Complex.IsBiholomorphicOn.of_inv hΦ_diff.differentiableOn hΨ_diff.differentiableOn
      hΦ_maps hΨ_maps hleft hright).isBiholomorphicEquiv.symm
  exact ⟨⟨r, hr_retraction, hr_img⟩, hretract,
    hretract.isSimplyConnected (isSimplyConnected_unitEuclideanBall n), hbihol_k,
    hbihol_k.trans (unitEuclideanBall_isBiholomorphicEquiv_euclideanBall k)⟩

/-- **Lifting $k$-dimensional affine ball slices into complex ellipsoids**: let
$p_1, \dots, p_n \ge 1$ be positive integers with $p_i \ge 2$ for at least one index $i$, let
$k < n$, and let $V \subseteq \mathbb{C}^n$ be a $k$-dimensional complex affine subspace such that
$M := V \cap \mathbb{B}_n$ is nonempty and disjoint from the branch locus $\pi(\mathcal{J}(\pi))$
of $\pi = \mathrm{ellipsoidProj}\,p$. Then there exist a holomorphic retraction
$r : \mathbb{B}_n \to M$ and $\prod_{j=1}^n p_j$ holomorphic root branches
$\Phi_m : \mathbb{B}_n \to \mathbb{C}^n$ (satisfying $(\Phi_m(z)_j)^{p_j} = z_j$ on $M$) whose
images $N_m := \Phi_m(M) \subseteq \mathcal{E}(p_1, \dots, p_n)$ are pairwise disjoint holomorphic
retracts of $\mathcal{E}(p_1, \dots, p_n)$ with retractions
$R_m = \Phi_m \circ r \circ \pi$, each biholomorphically equivalent via $\pi|_{N_m}$ to $M$ and
hence biholomorphically equivalent to $\mathbb{B}_k$. -/
theorem ellipsoid_lifted_affine_retract {n k : ℕ} {p : Fin n → ℕ}
    (hp : ∀ j : Fin n, 1 ≤ p j) (hp2 : ∃ i : Fin n, 2 ≤ p i) (hkn : k < n)
    (V : AffineSubspace ℂ (Fin n → ℂ)) (hk : Module.finrank ℂ V.direction = k)
    (hne : ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n).Nonempty)
    (hdisj : Disjoint ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n)
      (criticalLocus (complexEllipsoid p) (ellipsoidProj p))) :
    2 ≤ ∏ j : Fin n, p j ∧
    k < Module.finrank ℂ (Fin n → ℂ) ∧
    ∃ (r : (Fin n → ℂ) → (Fin n → ℂ))
      (Φ : Fin (∏ j : Fin n, p j) → (Fin n → ℂ) → (Fin n → ℂ))
      (N : Fin (∏ j : Fin n, p j) → Set (Fin n → ℂ)),
      IsHolomorphicRetraction (unitEuclideanBall n) r ∧
      r '' unitEuclideanBall n = (V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n ∧
      Pairwise (Disjoint on N) ∧
      ∀ m : Fin (∏ j : Fin n, p j),
        N m = Φ m '' ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) ∧
        DifferentiableOn ℂ (Φ m) (unitEuclideanBall n) ∧
        (∀ z ∈ (V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n,
          ∀ j : Fin n, (Φ m z j) ^ (p j) = z j) ∧
        N m ⊆ complexEllipsoid p ∧
        IsHolomorphicRetraction (complexEllipsoid p) (Φ m ∘ r ∘ ellipsoidProj p) ∧
        (Φ m ∘ r ∘ ellipsoidProj p) '' complexEllipsoid p = N m ∧
        IsHolomorphicRetract (complexEllipsoid p) (N m) ∧
        Complex.IsBiholomorphicOn (ellipsoidProj p) (N m)
          ((V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n) ∧
        Complex.IsBiholomorphicEquiv (N m) (unitEuclideanBall k) ∧
        Complex.IsBiholomorphicEquiv (N m) (ball (0 : EuclideanSpace ℂ (Fin k)) 1) := by
  obtain ⟨i₀, hi₀⟩ := hp2
  have hprod_ge2 : 2 ≤ ∏ j : Fin n, p j :=
    le_trans hi₀ (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ hp j)
      (Finset.dvd_prod_of_mem p (Finset.mem_univ i₀)))
  have hdim_ambient : k < Module.finrank ℂ (Fin n → ℂ) := by
    simpa [Module.finrank_fin_fun] using hkn
  obtain ⟨⟨r, hr, hr_img⟩, -, hsc, hbihol_k, hbihol_euc⟩ :=
    isHolomorphicRetract_affine_inter_unitEuclideanBall V hk hne
  obtain ⟨w, hwM⟩ := hne
  have hπ := isProperHolomorphicMultiplicity_ellipsoidProj hp
  obtain ⟨_, Φ, N, -, hpair, -, hprops⟩ :=
    exists_fin_lifted_holomorphic_retracts hπ hr hr_img hsc hdisj hwM
  refine ⟨hprod_ge2, hdim_ambient, r, Φ, N, hr, hr_img, hpair, fun m ↦ ?_⟩
  obtain ⟨hNm_eq, hΦ_diff, hπΦ, -, -, hNm_sub, -, hR_lift, hR_img, hNm_retract, _, hbihol_π⟩ :=
    hprops m
  have hpow : ∀ u ∈ (V : Set (Fin n → ℂ)) ∩ unitEuclideanBall n,
      ∀ j : Fin n, (Φ m u j) ^ (p j) = u j := fun u hu j ↦
    congr_fun (hπΦ u hu) j
  exact ⟨hNm_eq, hΦ_diff, hpow, hNm_sub, hR_lift, hR_img, hNm_retract, hbihol_π,
    hbihol_π.isBiholomorphicEquiv.trans hbihol_k,
    hbihol_π.isBiholomorphicEquiv.trans hbihol_euc⟩

/-- One-dimensional `unitEuclideanBall 1` is biholomorphically equivalent to the planar open unit
disc $\mathbb{D} = \mathrm{ball}(0, 1) \subseteq \mathbb{C}$. -/
theorem unitEuclideanBall_one_isBiholomorphicEquiv_disc :
    Complex.IsBiholomorphicEquiv (unitEuclideanBall 1) (ball (0 : ℂ) 1) :=
  (Complex.IsBiholomorphicOn.of_inv (f := fun u : Fin 1 → ℂ ↦ u 0) (g := fun z _ ↦ z)
    (differentiable_apply 0).differentiableOn
    (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
    (fun u hu ↦ by
      rw [mem_unitEuclideanBall_iff, Fin.sum_univ_one] at hu
      exact mem_ball_zero_iff.mpr (norm_lt_one_of_sq_lt_one hu))
    (fun z hz ↦ by
      rw [mem_unitEuclideanBall_iff, Fin.sum_univ_one]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero)
    (fun u _ ↦ by ext i; rw [Fin.eq_zero i]) (fun _ _ ↦ rfl)).isBiholomorphicEquiv

/-- The concrete $1$-dimensional complex affine line
$V = \{(1/2, z_2) : z_2 \in \mathbb{C}\} \subseteq \mathbb{C}^2$. -/
noncomputable def ellipsoidExampleLine : AffineSubspace ℂ (Fin 2 → ℂ) :=
  AffineSubspace.mk' (![(1 / 2 : ℂ), 0]) (ℂ ∙ (![(0 : ℂ), 1]))

/-- Definitional unfolding of `ellipsoidExampleLine`. -/
lemma ellipsoidExampleLine_def :
    ellipsoidExampleLine =
      AffineSubspace.mk' (![(1 / 2 : ℂ), 0]) (ℂ ∙ (![(0 : ℂ), 1])) := rfl

/-- **Concrete intended-domain witness in $\mathcal{E}(2, 1)$**: the $1$-dimensional affine line
$V = \{(1/2, z_2) : z_2 \in \mathbb{C}\} \subseteq \mathbb{C}^2$ intersects $\mathbb{B}_2$ in the
nonempty disc $\{(1/2, z_2) : |z_2|^2 < 3/4\}$, omits the branch locus
$\pi(\mathcal{J}(\pi)) = \{w \in \mathbb{B}_2 : w_0 = 0\}$ of $\pi(z_1, z_2) = (z_1^2, z_2)$ on
$\mathcal{E}(2, 1)$, and lifts to two disjoint non-trivial holomorphic retracts $N_0, N_1 \subseteq
\mathcal{E}(2, 1)$, each biholomorphically equivalent to the open unit disc $\mathbb{D}$. -/
theorem ellipsoid_two_one_lifted_disc_retract_witness :
    let p : Fin 2 → ℕ := ![2, 1]
    (∀ j : Fin 2, 1 ≤ p j) ∧
    (∃ i : Fin 2, 2 ≤ p i) ∧
    Module.finrank ℂ ellipsoidExampleLine.direction = 1 ∧
    ((ellipsoidExampleLine : Set (Fin 2 → ℂ)) ∩ unitEuclideanBall 2).Nonempty ∧
    Disjoint ((ellipsoidExampleLine : Set (Fin 2 → ℂ)) ∩ unitEuclideanBall 2)
      (criticalLocus (complexEllipsoid p) (ellipsoidProj p)) ∧
    ∃ N₀ N₁ : Set (Fin 2 → ℂ),
      Disjoint N₀ N₁ ∧
      N₀.Nontrivial ∧
      N₁.Nontrivial ∧
      N₀ ⊂ complexEllipsoid p ∧
      N₁ ⊂ complexEllipsoid p ∧
      IsHolomorphicRetract (complexEllipsoid p) N₀ ∧
      IsHolomorphicRetract (complexEllipsoid p) N₁ ∧
      Complex.IsBiholomorphicEquiv N₀ (ball (0 : ℂ) 1) ∧
      Complex.IsBiholomorphicEquiv N₁ (ball (0 : ℂ) 1) := by
  dsimp only
  have hp : ∀ j : Fin 2, 1 ≤ (![2, 1] : Fin 2 → ℕ) j :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hp2 : ∃ i : Fin 2, 2 ≤ (![2, 1] : Fin 2 → ℕ) i := ⟨0, le_rfl⟩
  have hv_ne : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (1 : Fin 2))
  have hdim : Module.finrank ℂ ellipsoidExampleLine.direction = 1 := by
    rw [ellipsoidExampleLine_def, AffineSubspace.direction_mk']
    exact finrank_span_singleton hv_ne
  let w₀ : Fin 2 → ℂ := ![(1 / 2 : ℂ), 0]
  have hw₀_mem : w₀ ∈ (ellipsoidExampleLine : Set (Fin 2 → ℂ)) ∩ unitEuclideanBall 2 := by
    refine ⟨AffineSubspace.self_mem_mk' w₀ _, ?_⟩
    rw [mem_unitEuclideanBall_iff, Fin.sum_univ_two]
    simp only [w₀, Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, norm_one,
      Complex.norm_ofNat, norm_zero]
    norm_num
  have hne : ((ellipsoidExampleLine : Set (Fin 2 → ℂ)) ∩ unitEuclideanBall 2).Nonempty :=
    ⟨w₀, hw₀_mem⟩
  have hdisj : Disjoint ((ellipsoidExampleLine : Set (Fin 2 → ℂ)) ∩ unitEuclideanBall 2)
      (criticalLocus (complexEllipsoid ![2, 1]) (ellipsoidProj ![2, 1])) := by
    rw [criticalLocus_ellipsoidProj hp]
    refine disjoint_left.mpr ?_
    rintro w ⟨hwV, _⟩ ⟨_, i, h2i, hwi0⟩
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · simp at h2i
    subst hi0
    rw [ellipsoidExampleLine_def, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_span_singleton] at hwV
    obtain ⟨t, ht⟩ := hwV
    have hw0_eq : w 0 = 1 / 2 := by
      have h0 := congr_fun ht 0
      simp only [Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero, smul_zero] at h0
      exact sub_eq_zero.mp h0.symm
    rw [hw0_eq] at hwi0
    norm_num at hwi0
  obtain ⟨_, _, _, _, N, -, -, hpair, hprops⟩ :=
    ellipsoid_lifted_affine_retract hp hp2 (by decide : 1 < 2)
      ellipsoidExampleLine hdim hne hdisj
  have hprod : ∏ j : Fin 2, (![2, 1] : Fin 2 → ℕ) j = 2 := by decide
  let idx0 : Fin (∏ j : Fin 2, (![2, 1] : Fin 2 → ℕ) j) := ⟨0, by omega⟩
  let idx1 : Fin (∏ j : Fin 2, (![2, 1] : Fin 2 → ℕ) j) := ⟨1, by omega⟩
  have hidx_ne : idx0 ≠ idx1 := fun h ↦ by simpa [idx0, idx1] using congr_arg Fin.val h
  have heq0 : Complex.IsBiholomorphicEquiv (N idx0) (ball (0 : ℂ) 1) :=
    (hprops idx0).2.2.2.2.2.2.2.2.1.trans unitEuclideanBall_one_isBiholomorphicEquiv_disc
  have heq1 : Complex.IsBiholomorphicEquiv (N idx1) (ball (0 : ℂ) 1) :=
    (hprops idx1).2.2.2.2.2.2.2.2.1.trans unitEuclideanBall_one_isBiholomorphicEquiv_disc
  let w₁ : Fin 2 → ℂ := ![(1 / 2 : ℂ), (1 / 2 : ℂ)]
  have hw₁_mem : w₁ ∈ (ellipsoidExampleLine : Set (Fin 2 → ℂ)) ∩ unitEuclideanBall 2 := by
    refine ⟨?_, ?_⟩
    · rw [ellipsoidExampleLine_def, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_span_singleton]
      refine ⟨1 / 2, ?_⟩
      ext i; fin_cases i <;> simp [w₁]
    · rw [mem_unitEuclideanBall_iff, Fin.sum_univ_two]
      simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, norm_one,
        Complex.norm_ofNat]
      norm_num
  have hw_ne : w₀ ≠ w₁ := fun h ↦ by
    have h1 := congr_fun h (1 : Fin 2)
    simp only [w₀, w₁, Matrix.cons_val_one] at h1
    norm_num at h1
  have hnt_of_bihol : ∀ idx, (N idx).Nontrivial := fun idx ↦ by
    have hbij := (Complex.isBiholomorphicOn_iff.mp (hprops idx).2.2.2.2.2.2.2.1).2.1
    have hx0 : w₀ ∈ ellipsoidProj ![2, 1] '' N idx := hbij.surjOn hw₀_mem
    have hx1 : w₁ ∈ ellipsoidProj ![2, 1] '' N idx := hbij.surjOn hw₁_mem
    obtain ⟨x₀, hx₀N, hx₀π⟩ := hx0
    obtain ⟨x₁, hx₁N, hx₁π⟩ := hx1
    exact ⟨x₀, hx₀N, x₁, hx₁N, fun h ↦ hw_ne (hx₀π.symm.trans ((congr_arg _ h).trans hx₁π))⟩
  have hnt0 : (N idx0).Nontrivial := hnt_of_bihol idx0
  have hnt1 : (N idx1).Nontrivial := hnt_of_bihol idx1
  have hdisj01 : Disjoint (N idx0) (N idx1) := hpair hidx_ne
  have hsub0 : N idx0 ⊆ complexEllipsoid ![2, 1] := (hprops idx0).2.2.2.1
  have hsub1 : N idx1 ⊆ complexEllipsoid ![2, 1] := (hprops idx1).2.2.2.1
  have hssub0 : N idx0 ⊂ complexEllipsoid ![2, 1] :=
    ssubset_of_ne_of_subset (fun h ↦ by
      obtain ⟨x, hx⟩ := hnt1.nonempty
      exact disjoint_left.mp hdisj01 (h.symm ▸ hsub1 hx) hx) hsub0
  have hssub1 : N idx1 ⊂ complexEllipsoid ![2, 1] :=
    ssubset_of_ne_of_subset (fun h ↦ by
      obtain ⟨x, hx⟩ := hnt0.nonempty
      exact disjoint_left.mp hdisj01 hx (h.symm ▸ hsub0 hx)) hsub1
  exact ⟨hp, hp2, hdim, hne, hdisj, N idx0, N idx1, hdisj01, hnt0, hnt1, hssub0, hssub1,
    (hprops idx0).2.2.2.2.2.2.1, (hprops idx1).2.2.2.2.2.2.1, heq0, heq1⟩

end ComplexEllipsoids

end Papers.arxiv_2406_18396
