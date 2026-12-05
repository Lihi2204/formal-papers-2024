module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongmin Kim, "Inhomogeneous
   Khintchine–Groshev theorem without monotonicity", arXiv:2411.07932,
   https://arxiv.org/abs/2411.07932, DOI: https://doi.org/10.1112/blms.70114. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Inhomogeneous

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Preliminaries for the Inhomogeneous Khintchine–Groshev Theorem Without Monotonicity

This module formalizes Section 2 (Preliminaries) of Seongmin Kim, *Inhomogeneous
Khintchine–Groshev theorem without monotonicity* (`KG.tex`):

1. **Coprime-coordinate target sets (`\label{def}`)**: `coprimeCoordCond`, `coprimeTargetSet`,
   `finOneVec`, measurability, monotonicity, and empty-set API.
2. **Dimension reduction to one row (`\label{onedimension}`, `\label{intersection}`)**:
   preimage identification along
   `DiophantineApproximation.torusLinearForm k ∘ DiophantineApproximation.toUnitAddTorus`, yielding
   one-row volume equalities for single sets and parallel pairs `(d • k, e • k)`.
3. **Exact Lebesgue measure via Möbius inversion (`\label{measure}`)**: finite residue-class count
   `card_coprime_residue_classes` and exact volume `(2 * δ)^m * ∏_{p ∣ gcd(q), p ∤ b} (1 - p⁻ᵐ)`.
4. **Comparability of cumulative shell volumes (`\label{comparable}`)**: explicit dimension-only
   lower and upper bounds comparing `∑ |\tilde{A}_q|`, `∑ |A_q|`, and `∑ q^{n - 1} ψ(q)^m` when
   `2 ≤ n * m`.
5. **Pairwise overlap bounds (`\label{notparallel}`, `\label{basicineq}`)**: non-parallel overlap
   bound and the one-dimensional bound `4 * δ₁ * δ₂ + 2 * δ₁ * gcd(|d|, |e|) / |d|`.
6. **Non-vacuity witnesses**: positive and negative membership witnesses on `Fin 2 × Fin 1 → ℝ`.

## Main declarations

- `Papers.«arxiv-2411.07932».coprimeCoordCond`,
  `Papers.«arxiv-2411.07932».coprimeTargetSet`,
  `Papers.«arxiv-2411.07932».finOneVec`
- `Papers.«arxiv-2411.07932».coprimeTargetSet_eq_preimage_one_dim`,
  `Papers.«arxiv-2411.07932».volume_coprimeTargetSet_eq_one_dim`,
  `Papers.«arxiv-2411.07932».volume_real_coprimeTargetSet_eq_one_dim`,
  `Papers.«arxiv-2411.07932».volume_coprimeTargetSet_inter_eq_one_dim`,
  `Papers.«arxiv-2411.07932».volume_real_coprimeTargetSet_inter_eq_one_dim`
- `Papers.«arxiv-2411.07932».card_coprime_residue_classes`,
  `Papers.«arxiv-2411.07932».volume_coprimeTargetSet`,
  `Papers.«arxiv-2411.07932».volume_real_coprimeTargetSet`
- `Papers.«arxiv-2411.07932».sum_volume_coprimeTargetSet_comparable`,
  `Papers.«arxiv-2411.07932».sum_volume_inhomLinearFormSet_comparable`,
  `Papers.«arxiv-2411.07932».sum_volume_coprimeTargetSet_comparable_inhom`
- `Papers.«arxiv-2411.07932».volume_coprimeTargetSet_inter_le_of_not_areParallel`,
  `Papers.«arxiv-2411.07932».volume_real_coprimeTargetSet_inter_le_of_not_areParallel`
- `Papers.«arxiv-2411.07932».volume_inhomLinearFormSet_one_one_inter_le`,
  `Papers.«arxiv-2411.07932».volume_coprimeTargetSet_one_one_inter_le`
- `Papers.«arxiv-2411.07932».zero_mem_coprimeTargetSet_fin_two_one`,
  `Papers.«arxiv-2411.07932».zero_notMem_coprimeTargetSet_fin_two_one`

## Source correspondence

Corresponds to Section 2 of `KG.tex`:
- `\label{def}`: `coprimeCoordCond`, `coprimeTargetSet`, `finOneVec`,
  `coprimeTargetSet_subset_inhomLinearFormSet`, `measurableSet_coprimeTargetSet`.
- `\label{measure}`: `card_coprime_residue_classes`, `volume_coprimeTargetSet`,
  `volume_real_coprimeTargetSet`.
- `\label{comparable}`: `sum_volume_coprimeTargetSet_comparable`,
  `sum_volume_inhomLinearFormSet_comparable`, `sum_volume_coprimeTargetSet_comparable_inhom`.
- `\label{notparallel}`: `volume_coprimeTargetSet_inter_le_of_not_areParallel`,
  `volume_real_coprimeTargetSet_inter_le_of_not_areParallel`.
- `\label{onedimension}`: `coprimeTargetSet_eq_preimage_one_dim`,
  `volume_coprimeTargetSet_eq_one_dim`, `volume_real_coprimeTargetSet_eq_one_dim`.
- `\label{intersection}`: `volume_coprimeTargetSet_inter_eq_one_dim`,
  `volume_real_coprimeTargetSet_inter_eq_one_dim`.
- `\label{basicineq}`: `volume_inhomLinearFormSet_one_one_inter_le`,
  `volume_coprimeTargetSet_one_one_inter_le`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Measure Set
open scoped ENNReal

namespace Papers.arxiv_2411_07932

open DiophantineApproximation

/-! ### Section 1: Definition of Coprime-Coordinate Target Sets (`\label{def}`) -/

section Defs

/-- The coprimality condition $\gcd(\mathbf{q}, b\mathbf{p} + \mathbf{a}) = 1$ between an integer
row vector `q : Fin n → ℤ` and the shifted vector `b • p + a : Fin m → ℤ`. -/
def coprimeCoordCond {n m : ℕ} (q : Fin n → ℤ) (a : Fin m → ℤ) (b : ℕ) (p : Fin m → ℤ) : Prop :=
  Nat.gcd (Int.vecGcd q) (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1

lemma coprimeCoordCond_def {n m : ℕ} (q : Fin n → ℤ) (a : Fin m → ℤ) (b : ℕ) (p : Fin m → ℤ) :
    coprimeCoordCond q a b p =
      (Nat.gcd (Int.vecGcd q) (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1) := rfl

@[simp, grind =] lemma coprimeCoordCond_iff {n m : ℕ} {q : Fin n → ℤ} {a : Fin m → ℤ} {b : ℕ}
    {p : Fin m → ℤ} :
    coprimeCoordCond q a b p ↔
      Nat.gcd (Int.vecGcd q) (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1 := Iff.rfl

/-- For a scalar multiple `d • k` of a primitive vector `k` (`Int.vecGcd k = 1`),
`coprimeCoordCond (d • k) a b p` depends only on `d.natAbs`. -/
theorem coprimeCoordCond_smul_primVec {n m : ℕ} {d : ℤ} {k : Fin n → ℤ}
    (hk : Int.vecGcd k = 1) (a : Fin m → ℤ) (b : ℕ) (p : Fin m → ℤ) :
    coprimeCoordCond (d • k) a b p ↔
      Nat.gcd d.natAbs (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1 := by
  rw [coprimeCoordCond_iff, Int.vecGcd_smul_int, hk, mul_one]

private lemma gcd_vecGcd_add_smul {m : ℕ} (d : ℕ) (u w : Fin m → ℤ) :
    Nat.gcd d (Int.vecGcd fun j ↦ u j + (d : ℤ) * w j) = Nat.gcd d (Int.vecGcd u) := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Int.dvd_vecGcd_iff.mpr fun j ↦ ?_)
    have h1 := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d
      (Int.vecGcd fun j ↦ u j + (d : ℤ) * w j))
    have h2 := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right d
      (Int.vecGcd fun j ↦ u j + (d : ℤ) * w j)).trans (Int.vecGcd_dvd_natAbs _ j))
    exact Int.natCast_dvd.mp ((dvd_add_left (h1.mul_right (w j))).mp h2)
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Int.dvd_vecGcd_iff.mpr fun j ↦ ?_)
    have h1 := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d (Int.vecGcd u))
    have h2 := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right d (Int.vecGcd u)).trans
      (Int.vecGcd_dvd_natAbs _ j))
    exact Int.natCast_dvd.mp (dvd_add h2 (h1.mul_right (w j)))

/-- Periodicity of `coprimeCoordCond`: shifting `p` by a multiple of `Int.vecGcd q` leaves
`coprimeCoordCond q a b p` unchanged. -/
theorem coprimeCoordCond_add_vecGcd_mul {n m : ℕ} (q : Fin n → ℤ) (a : Fin m → ℤ) (b : ℕ)
    (p t : Fin m → ℤ) :
    coprimeCoordCond q a b (fun j ↦ p j + (Int.vecGcd q : ℤ) * t j) ↔
      coprimeCoordCond q a b p := by
  simp only [coprimeCoordCond_iff]
  rw [show (fun j ↦ (b : ℤ) * (p j + (Int.vecGcd q : ℤ) * t j) + a j) =
      fun j ↦ ((b : ℤ) * p j + a j) + (Int.vecGcd q : ℤ) * ((b : ℤ) * t j) from
    funext fun j ↦ by ring, gcd_vecGcd_add_smul]

/-- The 1-row integer vector `Fin 1 → ℤ` with sole entry `d`. -/
def finOneVec (d : ℤ) : Fin 1 → ℤ := fun _ ↦ d
lemma finOneVec_def (d : ℤ) : finOneVec d = fun _ ↦ d := rfl
@[simp, grind =] lemma finOneVec_apply (d : ℤ) (i : Fin 1) : finOneVec d i = d := rfl

@[simp, grind =] theorem vecGcd_finOneVec (d : ℤ) : Int.vecGcd (finOneVec d) = d.natAbs :=
  Nat.dvd_antisymm (Int.vecGcd_dvd_natAbs (finOneVec d) 0)
    (Int.dvd_vecGcd_iff.mpr fun i ↦ by fin_cases i; exact dvd_rfl)

@[simp, grind =] theorem supNorm_finOneVec (d : ℤ) : Int.supNorm (finOneVec d) = d.natAbs := by
  rw [Int.supNorm_fin_one, finOneVec_apply]

@[simp] theorem finOneVec_eq_zero_iff {d : ℤ} : finOneVec d = 0 ↔ d = 0 :=
  ⟨fun h ↦ by simpa [finOneVec_apply] using congrFun h 0, fun h ↦ by ext i; simp [h]⟩

/-- The coprime-coordinate inhomogeneous target set $\tilde{A}_{n,m}(\mathbf{q}, \delta)$ inside
`[0, 1)^{n × m}`, consisting of matrices `x ∈ DiophantineApproximation.unitCube (Fin n × Fin m)`
admitting `p : Fin m → ℤ` with `|DiophantineApproximation.realLinearForm q x j - p j - y j| < δ`
for all `j` and `coprimeCoordCond q a b p`. -/
def coprimeTargetSet (n m : ℕ) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ) (δ : ℝ) :
    Set (Fin n × Fin m → ℝ) :=
  {x | x ∈ unitCube (Fin n × Fin m) ∧
    ∃ p : Fin m → ℤ,
      (∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < δ) ∧
      coprimeCoordCond q a b p}

lemma coprimeTargetSet_def (n m : ℕ) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ)
    (δ : ℝ) :
    coprimeTargetSet n m a b y q δ =
      {x | x ∈ unitCube (Fin n × Fin m) ∧
        ∃ p : Fin m → ℤ,
          (∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < δ) ∧
          coprimeCoordCond q a b p} := rfl

@[simp, grind =] lemma mem_coprimeTargetSet {n m : ℕ} {a : Fin m → ℤ} {b : ℕ} {y : Fin m → ℝ}
    {q : Fin n → ℤ} {δ : ℝ} {x : Fin n × Fin m → ℝ} :
    x ∈ coprimeTargetSet n m a b y q δ ↔
      x ∈ unitCube (Fin n × Fin m) ∧
        ∃ p : Fin m → ℤ,
          (∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < δ) ∧
          coprimeCoordCond q a b p := Iff.rfl

/-- Every coprime target set is a subset of
`DiophantineApproximation.inhomLinearFormSet n m y q δ`. -/
theorem coprimeTargetSet_subset_inhomLinearFormSet (n m : ℕ) (a : Fin m → ℤ) (b : ℕ)
    (y : Fin m → ℝ) (q : Fin n → ℤ) (δ : ℝ) :
    coprimeTargetSet n m a b y q δ ⊆ inhomLinearFormSet n m y q δ :=
  fun _ ⟨hx, p, hp, _⟩ ↦ ⟨hx, p, hp⟩

/-- Every coprime target set lies inside `DiophantineApproximation.unitCube (Fin n × Fin m)`. -/
theorem coprimeTargetSet_subset_unitCube (n m : ℕ) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ)
    (q : Fin n → ℤ) (δ : ℝ) :
    coprimeTargetSet n m a b y q δ ⊆ unitCube (Fin n × Fin m) := fun _ hx ↦ hx.1

/-- Monotonicity of `coprimeTargetSet` in the tolerance `δ`. -/
theorem coprimeTargetSet_mono {n m : ℕ} (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    coprimeTargetSet n m a b y q δ₁ ⊆ coprimeTargetSet n m a b y q δ₂ :=
  fun _ ⟨hx, p, hp, hcop⟩ ↦ ⟨hx, p, fun j ↦ (hp j).trans_le hδ, hcop⟩

/-- When `0 < m` and `δ ≤ 0`, `coprimeTargetSet n m a b y q δ` is empty. -/
theorem coprimeTargetSet_eq_empty_of_nonpos {n m : ℕ} (hm : 0 < m) (a : Fin m → ℤ) (b : ℕ)
    (y : Fin m → ℝ) (q : Fin n → ℤ) {δ : ℝ} (hδ : δ ≤ 0) :
    coprimeTargetSet n m a b y q δ = ∅ :=
  Set.subset_empty_iff.mp ((coprimeTargetSet_subset_inhomLinearFormSet n m a b y q δ).trans
    (inhomLinearFormSet_eq_empty_of_nonpos hm y q hδ).subset)

/-- Every coprime target set is measurable. -/
theorem measurableSet_coprimeTargetSet (n m : ℕ) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ)
    (q : Fin n → ℤ) (δ : ℝ) : MeasurableSet (coprimeTargetSet n m a b y q δ) := by
  have heq : coprimeTargetSet n m a b y q δ = unitCube (Fin n × Fin m) ∩
      ⋃ p : Fin m → ℤ, ⋃ (_ : coprimeCoordCond q a b p),
        ⋂ j : Fin m, {x : Fin n × Fin m → ℝ |
          |realLinearForm q x j - (p j : ℝ) - y j| < δ} := by
    ext x; simp only [mem_coprimeTargetSet, mem_inter_iff, mem_iUnion, mem_iInter, mem_ofPred_eq,
      exists_prop]
    exact and_congr_right fun _ ↦ ⟨fun ⟨p, hp, hc⟩ ↦ ⟨p, hc, hp⟩, fun ⟨p, hc, hp⟩ ↦ ⟨p, hp, hc⟩⟩
  rw [heq]
  exact measurableSet_unitCube.inter (MeasurableSet.iUnion fun p ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦ measurableSet_lt
      (continuous_abs.measurable.comp ((((measurable_pi_apply j).comp
        (measurable_realLinearForm q)).sub measurable_const).sub measurable_const))
      measurable_const)

end Defs

/-! ### Section 2: Reduction to One Dimension (`\label{onedimension}`, `\label{intersection}`) -/

section OneDimReduction

private def coprimeTorusTarget (m : ℕ) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (d : ℤ) (δ : ℝ) :
    Set (UnitAddTorus (Fin m)) :=
  {z | ∃ u : Fin m → ℝ, toUnitAddTorus (Fin m) u = z ∧
    ∃ p : Fin m → ℤ, (∀ j : Fin m, |(d : ℝ) * u j - (p j : ℝ) - y j| < δ) ∧
      Nat.gcd d.natAbs (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1}

private lemma mem_coprimeTorusTarget_coe {m : ℕ} {a : Fin m → ℤ} {b : ℕ} {y : Fin m → ℝ}
    {d : ℤ} {δ : ℝ} {v : Fin m → ℝ} :
    toUnitAddTorus (Fin m) v ∈ coprimeTorusTarget m a b y d δ ↔
      ∃ p : Fin m → ℤ, (∀ j : Fin m, |(d : ℝ) * v j - (p j : ℝ) - y j| < δ) ∧
        Nat.gcd d.natAbs (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1 := by
  refine ⟨fun ⟨u, huv, p, hp, hcop⟩ ↦ ?_, fun ⟨p, hp, hcop⟩ ↦ ⟨v, rfl, p, hp, hcop⟩⟩
  obtain ⟨t, ht⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp huv
  refine ⟨fun j ↦ p j + d * t j, fun j ↦ ?_, ?_⟩
  · have hvj : v j = u j + (t j : ℝ) := congrFun ht j
    rw [show (d : ℝ) * v j - ((p j + d * t j : ℤ) : ℝ) - y j = (d : ℝ) * u j - (p j : ℝ) - y j by
      rw [hvj]; push_cast; ring]
    exact hp j
  · obtain ⟨s, hs⟩ : ∃ s : ℤ, d = (d.natAbs : ℤ) * s :=
      ⟨d.sign, by rw [mul_comm, Int.sign_mul_natAbs]⟩
    have hfun : (fun j ↦ (b : ℤ) * (p j + d * t j) + a j) =
        fun j ↦ ((b : ℤ) * p j + a j) + (d.natAbs : ℤ) * ((b : ℤ) * (s * t j)) := funext fun j ↦ by
      calc (b : ℤ) * (p j + d * t j) + a j
          = (b : ℤ) * (p j + (d.natAbs : ℤ) * s * t j) + a j := by rw [← hs]
        _ = ((b : ℤ) * p j + a j) + (d.natAbs : ℤ) * ((b : ℤ) * (s * t j)) := by ring
    rwa [hfun, gcd_vecGcd_add_smul]

private lemma measurableSet_coprimeTorusTarget (m : ℕ) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ)
    (d : ℤ) (δ : ℝ) : MeasurableSet (coprimeTorusTarget m a b y d δ) := by
  have hopen : IsOpen (coprimeTorusTarget m a b y d δ) := by
    rw [← (TauCeti.UnitAddTorus.isOpenQuotientMap_coe (d := Fin m)).isQuotientMap.isOpen_preimage]
    have hpre : (fun v : Fin m → ℝ ↦ (fun j ↦ (v j : UnitAddCircle) : UnitAddTorus (Fin m))) ⁻¹'
        coprimeTorusTarget m a b y d δ =
        ⋃ p : Fin m → ℤ, ⋃ (_ : Nat.gcd d.natAbs (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1),
          ⋂ j : Fin m, {v : Fin m → ℝ | |(d : ℝ) * v j - (p j : ℝ) - y j| < δ} := by
      ext v
      have hcoe : (fun j : Fin m ↦ (v j : UnitAddCircle)) = toUnitAddTorus (Fin m) v := rfl
      simp only [Set.mem_preimage, hcoe, mem_coprimeTorusTarget_coe, mem_iUnion, mem_iInter,
        mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨p, hp, hc⟩ ↦ ⟨p, hc, hp⟩, fun ⟨p, hc, hp⟩ ↦ ⟨p, hp, hc⟩⟩
    rw [hpre]
    exact isOpen_iUnion fun p ↦ isOpen_iUnion fun _ ↦ isOpen_iInter_of_finite fun j ↦ isOpen_lt
      (((continuous_const.mul (continuous_apply j)).sub continuous_const).sub continuous_const).abs
      continuous_const
  exact hopen.measurableSet

private lemma realLinearForm_smul {n m : ℕ} (d : ℤ) (k : Fin n → ℤ) (x : Fin n × Fin m → ℝ)
    (j : Fin m) :
    realLinearForm (d • k) x j = (d : ℝ) * realLinearForm k x j := by
  simp only [realLinearForm_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
    Finset.mul_sum, mul_assoc]

private lemma coprimeTargetSet_smul_eq_preimage {n m : ℕ} {d : ℤ} {k : Fin n → ℤ}
    (hk : Int.vecGcd k = 1) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (δ : ℝ) :
    coprimeTargetSet n m a b y (d • k) δ =
      unitCube (Fin n × Fin m) ∩
        (fun x ↦ toUnitAddTorus (Fin m) (realLinearForm k x)) ⁻¹'
          coprimeTorusTarget m a b y d δ := by
  ext x
  simp only [mem_coprimeTargetSet, Set.mem_inter_iff, Set.mem_preimage, mem_coprimeTorusTarget_coe,
    coprimeCoordCond_smul_primVec hk, realLinearForm_smul]

/-- Exact preimage factorization of `coprimeTargetSet n m a b y (d • k) δ` through the
measure-preserving toral linear form
`DiophantineApproximation.torusLinearForm k ∘ DiophantineApproximation.toUnitAddTorus`. -/
theorem coprimeTargetSet_eq_preimage_one_dim {n m : ℕ} {d : ℤ} {k : Fin n → ℤ}
    (hk : Int.vecGcd k = 1) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (δ : ℝ) :
    coprimeTargetSet n m a b y (d • k) δ =
      unitCube (Fin n × Fin m) ∩
        (fun x ↦ torusLinearForm k (toUnitAddTorus (Fin n × Fin m) x)) ⁻¹'
          (toUnitAddTorus (Fin m) '' {u : Fin m → ℝ |
            ∃ p : Fin m → ℤ, (∀ j : Fin m, |(d : ℝ) * u j - (p j : ℝ) - y j| < δ) ∧
              Nat.gcd d.natAbs (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1}) := by
  have himg : coprimeTorusTarget m a b y d δ =
      toUnitAddTorus (Fin m) '' {u : Fin m → ℝ |
        ∃ p : Fin m → ℤ, (∀ j : Fin m, |(d : ℝ) * u j - (p j : ℝ) - y j| < δ) ∧
          Nat.gcd d.natAbs (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1} := by
    ext z; simp only [coprimeTorusTarget, mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨u, hu, hp⟩ ↦ ⟨u, hp, hu⟩, fun ⟨u, hp, hu⟩ ↦ ⟨u, hu, hp⟩⟩
  rw [← himg, coprimeTargetSet_smul_eq_preimage hk]
  ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, toUnitAddTorus_realLinearForm]

private lemma volume_preimage_torusLinearForm_unitCube {n m : ℕ} {k : Fin n → ℤ} (hk0 : k ≠ 0)
    {T : Set (UnitAddTorus (Fin m))} (hT : MeasurableSet T) :
    volume (((fun x : Fin n × Fin m → ℝ ↦
        toUnitAddTorus (Fin m) (realLinearForm k x)) ⁻¹' T) ∩
        unitCube (Fin n × Fin m)) =
      (volume : Measure (UnitAddTorus (Fin m))) T := by
  have hpre : MeasurableSet
      ((fun x : Fin n × Fin m → ℝ ↦
        toUnitAddTorus (Fin m) (realLinearForm k x)) ⁻¹' T) :=
    hT.preimage ((measurable_toUnitAddTorus (Fin m)).comp
      (measurable_realLinearForm k))
  rw [← Measure.restrict_apply hpre,
    (measurePreserving_torusLinearForm_unitCube (m := m) hk0).measure_preimage
      hT.nullMeasurableSet]

private lemma volume_coprimeTargetSet_smul_eq_torus {n m : ℕ} {d : ℤ} {k : Fin n → ℤ}
    (hk : Int.vecGcd k = 1) (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (δ : ℝ) :
    volume (coprimeTargetSet n m a b y (d • k) δ) =
      (volume : Measure (UnitAddTorus (Fin m))) (coprimeTorusTarget m a b y d δ) := by
  rw [coprimeTargetSet_smul_eq_preimage hk, Set.inter_comm]
  exact volume_preimage_torusLinearForm_unitCube (Int.vecGcd_pos_iff.mp (hk ▸ Nat.zero_lt_one))
    (measurableSet_coprimeTorusTarget m a b y d δ)

/-- For every nonzero integer vector `q : Fin n → ℤ`, `a : Fin m → ℤ`, `b : ℕ`, `y : Fin m → ℝ`,
and `δ : ℝ`, the Lebesgue measure of `coprimeTargetSet n m a b y q δ` equals that of the one-row
set `coprimeTargetSet 1 m a b y (finOneVec (Int.vecGcd q : ℤ)) δ`. -/
theorem volume_coprimeTargetSet_eq_one_dim {n m : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0)
    (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (δ : ℝ) :
    volume (coprimeTargetSet n m a b y q δ) =
      volume (coprimeTargetSet 1 m a b y (finOneVec (Int.vecGcd q : ℤ)) δ) := by
  have hk : Int.vecGcd (Int.primVec q) = 1 :=
    (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (Int.isUnimodular_primVec_of_ne_zero hq)
  have hsmul1 : ((Int.vecGcd q : ℤ) • finOneVec (1 : ℤ)) = finOneVec (Int.vecGcd q : ℤ) := by
    ext i; simp
  conv_lhs => rw [← Int.vecGcd_smul_primVec q]
  rw [volume_coprimeTargetSet_smul_eq_torus hk, ← hsmul1,
    volume_coprimeTargetSet_smul_eq_torus (by simp : Int.vecGcd (finOneVec (1 : ℤ)) = 1)]

/-- Real-valued form of `volume_coprimeTargetSet_eq_one_dim`. -/
theorem volume_real_coprimeTargetSet_eq_one_dim {n m : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0)
    (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (δ : ℝ) :
    volume.real (coprimeTargetSet n m a b y q δ) =
      volume.real (coprimeTargetSet 1 m a b y (finOneVec (Int.vecGcd q : ℤ)) δ) := by
  simp only [Measure.real, volume_coprimeTargetSet_eq_one_dim hq]

/-- For any primitive vector `k : Fin n → ℤ` (`Int.vecGcd k = 1`), integers `d, e : ℤ`, moving-row
parameters `(a₁, b₁, y₁)` and `(a₂, b₂, y₂)`, and tolerances `δ₁, δ₂ : ℝ`, the intersection
volume of `coprimeTargetSet n m a₁ b₁ y₁ (d • k) δ₁` and
`coprimeTargetSet n m a₂ b₂ y₂ (e • k) δ₂` equals the corresponding one-row intersection volume
for `(finOneVec d, finOneVec e)`. -/
theorem volume_coprimeTargetSet_inter_eq_one_dim {n m : ℕ} {k : Fin n → ℤ}
    (hk : Int.vecGcd k = 1) (d e : ℤ) (a₁ a₂ : Fin m → ℤ) (b₁ b₂ : ℕ) (y₁ y₂ : Fin m → ℝ)
    (δ₁ δ₂ : ℝ) :
    volume (coprimeTargetSet n m a₁ b₁ y₁ (d • k) δ₁ ∩
        coprimeTargetSet n m a₂ b₂ y₂ (e • k) δ₂) =
      volume (coprimeTargetSet 1 m a₁ b₁ y₁ (finOneVec d) δ₁ ∩
        coprimeTargetSet 1 m a₂ b₂ y₂ (finOneVec e) δ₂) := by
  have hinter (n' : ℕ) (k' : Fin n' → ℤ) (hk' : Int.vecGcd k' = 1) :
      volume (coprimeTargetSet n' m a₁ b₁ y₁ (d • k') δ₁ ∩
          coprimeTargetSet n' m a₂ b₂ y₂ (e • k') δ₂) =
        (volume : Measure (UnitAddTorus (Fin m)))
          (coprimeTorusTarget m a₁ b₁ y₁ d δ₁ ∩ coprimeTorusTarget m a₂ b₂ y₂ e δ₂) := by
    have hset : coprimeTargetSet n' m a₁ b₁ y₁ (d • k') δ₁ ∩
        coprimeTargetSet n' m a₂ b₂ y₂ (e • k') δ₂ =
        ((fun x : Fin n' × Fin m → ℝ ↦
            toUnitAddTorus (Fin m) (realLinearForm k' x)) ⁻¹'
          (coprimeTorusTarget m a₁ b₁ y₁ d δ₁ ∩ coprimeTorusTarget m a₂ b₂ y₂ e δ₂)) ∩
        unitCube (Fin n' × Fin m) := by
      rw [coprimeTargetSet_smul_eq_preimage hk', coprimeTargetSet_smul_eq_preimage hk']
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hset]
    exact volume_preimage_torusLinearForm_unitCube (Int.vecGcd_pos_iff.mp (hk' ▸ Nat.zero_lt_one))
      ((measurableSet_coprimeTorusTarget m a₁ b₁ y₁ d δ₁).inter
        (measurableSet_coprimeTorusTarget m a₂ b₂ y₂ e δ₂))
  have hd1 : d • finOneVec (1 : ℤ) = finOneVec d := by ext i; simp
  have he1 : e • finOneVec (1 : ℤ) = finOneVec e := by ext i; simp
  rw [hinter n k hk, ← hd1, ← he1, hinter 1 (finOneVec 1) (by simp)]

/-- Real-valued form of `volume_coprimeTargetSet_inter_eq_one_dim`. -/
theorem volume_real_coprimeTargetSet_inter_eq_one_dim {n m : ℕ} {k : Fin n → ℤ}
    (hk : Int.vecGcd k = 1) (d e : ℤ) (a₁ a₂ : Fin m → ℤ) (b₁ b₂ : ℕ) (y₁ y₂ : Fin m → ℝ)
    (δ₁ δ₂ : ℝ) :
    volume.real (coprimeTargetSet n m a₁ b₁ y₁ (d • k) δ₁ ∩
        coprimeTargetSet n m a₂ b₂ y₂ (e • k) δ₂) =
      volume.real (coprimeTargetSet 1 m a₁ b₁ y₁ (finOneVec d) δ₁ ∩
        coprimeTargetSet 1 m a₂ b₂ y₂ (finOneVec e) δ₂) := by
  simp only [Measure.real, volume_coprimeTargetSet_inter_eq_one_dim hk]

end OneDimReduction

/-! ### Section 3: Exact Lebesgue Measure via Möbius Inversion (`\label{measure}`) -/

section ExactVolume

private lemma sum_moebius_divisors_eq_ite {k : ℕ} :
    ∑ l ∈ k.divisors, (ArithmeticFunction.moebius l : ℝ) = if k = 1 then 1 else 0 := by
  have hz : (∑ l ∈ k.divisors, ArithmeticFunction.moebius l : ℤ) = if k = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ ↦ f k)
      ArithmeticFunction.moebius_mul_coe_zeta
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmul
  have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) hz
  push_cast at hcast; split_ifs at hcast ⊢ <;> simpa using hcast

private lemma count_zmod_congr_zero {d l : ℕ} [NeZero d] (hld : l ∣ d) (hl : 0 < l)
    {b : ℕ} (hlb : Nat.Coprime l b) (a : ℤ) :
    ((Finset.univ.filter fun r : ZMod d ↦ (l : ℤ) ∣ (b : ℤ) * (r.val : ℤ) + a).card : ℕ) =
      d / l := by
  have : NeZero l := ⟨hl.ne'⟩
  have hunit : IsUnit (b : ZMod l) := (ZMod.isUnit_iff_coprime b l).mpr hlb.symm
  let c0 : ℕ := (-(a : ZMod l) * ((hunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l)).val
  have hc0_lt : c0 < l := ZMod.val_lt _
  have hc0_mod : (l : ℤ) ∣ (b : ℤ) * (c0 : ℤ) + a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [c0]; rw [ZMod.natCast_zmod_val]
    have hmul : (b : ZMod l) * ((hunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) = 1 := hunit.mul_val_inv
    calc (b : ZMod l) * (-(a : ZMod l) * ((hunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l)) + (a : ZMod l)
        = -((a : ZMod l) * ((b : ZMod l) * ((hunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l))) +
            (a : ZMod l) := by ring
      _ = 0 := by rw [hmul, mul_one, neg_add_cancel]
  have hiff (r : ZMod d) : ((l : ℤ) ∣ (b : ℤ) * (r.val : ℤ) + a) ↔ r.val % l = c0 := by
    have h1 : ((l : ℤ) ∣ (b : ℤ) * (r.val : ℤ) + a) ↔ (l : ℤ) ∣ (r.val : ℤ) - (c0 : ℤ) := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hsub : (l : ℤ) ∣ (b : ℤ) * ((r.val : ℤ) - (c0 : ℤ)) := by
          have h' := dvd_sub h hc0_mod
          rwa [show (b : ℤ) * (r.val : ℤ) + a - ((b : ℤ) * (c0 : ℤ) + a) =
            (b : ℤ) * ((r.val : ℤ) - (c0 : ℤ)) by ring] at h'
        exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hlb)).dvd_of_dvd_mul_left hsub
      · have h' := dvd_add (dvd_mul_of_dvd_right h (b : ℤ)) hc0_mod
        rwa [show (b : ℤ) * ((r.val : ℤ) - (c0 : ℤ)) + ((b : ℤ) * (c0 : ℤ) + a) =
          (b : ℤ) * (r.val : ℤ) + a by ring] at h'
    rw [h1, ← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp only [Int.cast_natCast]
    refine ⟨fun heq ↦ ?_, fun hmod ↦ ZMod.val_injective l (by
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hc0_lt, hmod])⟩
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hc0_lt] at hv; exact hv.symm
  let e : Fin (d / l) → ZMod d := fun k ↦ ((k.val * l + c0 : ℕ) : ZMod d)
  have he_lt (k : Fin (d / l)) : k.val * l + c0 < d := by
    have hmul := (Nat.mul_le_mul_right l k.isLt).trans_eq (Nat.div_mul_cancel hld); linarith
  have he_val (k : Fin (d / l)) : (e k).val = k.val * l + c0 := by
    dsimp [e]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (he_lt k)]
  have himg : (Finset.univ.filter fun r : ZMod d ↦ (l : ℤ) ∣ (b : ℤ) * (r.val : ℤ) + a) =
      Finset.univ.image e := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hiff]
    refine ⟨fun hmod ↦ ?_, fun ⟨k, hk⟩ ↦ by
      rw [← hk, he_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc0_lt]⟩
    have hq_lt : r.val / l < d / l := by
      rw [Nat.lt_div_iff_mul_lt' hld, mul_comm]
      exact (Nat.div_mul_le_self r.val l).trans_lt r.val_lt
    refine ⟨⟨r.val / l, hq_lt⟩, ZMod.val_injective d ?_⟩
    rw [he_val]; have hdiv := Nat.div_add_mod r.val l; rw [hmod] at hdiv; linarith
  rw [himg, Finset.card_image_of_injective _ fun k₁ k₂ h ↦ by
    have hv := congrArg ZMod.val h; rw [he_val, he_val] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hl (by omega)), Finset.card_univ, Fintype.card_fin]

private lemma count_zmod_pi_congr_zero {d m l : ℕ} [NeZero d] (hld : l ∣ d) (hl : 0 < l)
    {b : ℕ} (hlb : Nat.Coprime l b) (a : Fin m → ℤ) :
    ((Finset.univ.filter fun r : Fin m → ZMod d ↦
        l ∣ Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j).card : ℕ) = (d / l) ^ m := by
  have hset : (Finset.univ.filter fun r : Fin m → ZMod d ↦
        l ∣ Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j) =
      Fintype.piFinset fun j : Fin m ↦
        Finset.univ.filter fun z : ZMod d ↦ (l : ℤ) ∣ (b : ℤ) * (z.val : ℤ) + a j := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Int.dvd_vecGcd_iff, Int.natCast_dvd]
  rw [hset, Fintype.card_piFinset]
  simp only [count_zmod_congr_zero hld hl hlb, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma sum_moebius_coprime_inv_pow {d m b : ℕ} (hd : d ≠ 0) :
    ∑ l ∈ d.divisors.filter (fun l ↦ Nat.Coprime l b),
        (ArithmeticFunction.moebius l : ℝ) / ((l : ℝ) ^ m) =
      ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun l ↦ if l = 0 then 0 else if Nat.Coprime l b then ((l : ℝ) ^ m)⁻¹ else 0, by simp⟩
  have hf_apply (l : ℕ) :
      f l = if l = 0 then 0 else if Nat.Coprime l b then ((l : ℝ) ^ m)⁻¹ else 0 := rfl
  have hf_mult : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {x y} _ ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx; · simp [f]
    rcases eq_or_ne y 0 with rfl | hy; · simp [f]
    simp only [hf_apply, mul_eq_zero, hx, hy, or_self, ↓reduceIte, Nat.coprime_mul_iff_left]
    by_cases hxb : Nat.Coprime x b <;> by_cases hyb : Nat.Coprime y b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hxb, hyb⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hxb h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hyb h), Nat.cast_mul, mul_pow, mul_inv]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hyb),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hyb), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hxb),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxb), zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hxb),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxb), zero_mul]
  have hLHS : ∏ p ∈ d.primeFactors, (1 - f p) =
      ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
    rw [← Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun p ↦ ¬ p ∣ b)]
    have h1 : ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - f p) =
        ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) :=
      Finset.prod_congr rfl fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        rw [hf_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hpr.ne_zero),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hpr.coprime_iff_not_dvd.mpr
            (Finset.mem_filter.mp hp).2) h)]
    have h2 : ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ ¬ p ∣ b), (1 - f p) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        rw [hf_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hpr.ne_zero),
          ite_eq_right_iff.mpr (fun hc ↦ absurd (not_not.mp (Finset.mem_filter.mp hp).2)
            (hpr.coprime_iff_not_dvd.mp hc)), sub_zero]
    rw [h1, h2, mul_one]
  have hRHS : ∑ l ∈ d.divisors, (ArithmeticFunction.moebius l : ℝ) * f l =
      ∑ l ∈ d.divisors.filter (fun l ↦ Nat.Coprime l b),
        (ArithmeticFunction.moebius l : ℝ) / ((l : ℝ) ^ m) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hf_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.pos_of_mem_divisors hl).ne')]
    split_ifs <;> simp [div_eq_mul_inv]
  exact hRHS.symm.trans ((hf_mult.prodPrimeFactors_one_sub f hd).symm.trans hLHS)

/-- **Finite residue-class counting formula**: for `d ≥ 1` (`[NeZero d]`), `b : ℕ`, and
`Nat.gcd (Int.vecGcd a) b = 1`, the number of residue vectors `r : Fin m → ZMod d` satisfying
`Nat.gcd d (Int.vecGcd (b * r + a)) = 1` equals
`d^m * ∏_{p ∣ d, p ∤ b} (1 - p⁻ᵐ)`. -/
theorem card_coprime_residue_classes {d m b : ℕ} [NeZero d]
    (a : Fin m → ℤ) (hab : Nat.gcd (Int.vecGcd a) b = 1) :
    ((Finset.univ.filter fun r : Fin m → ZMod d ↦
        Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j) = 1).card : ℝ) =
      (d : ℝ) ^ m * ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
  have hd : 1 ≤ d := NeZero.pos d
  have hd0 : d ≠ 0 := NeZero.ne d
  have hcard :
      ((Finset.univ.filter fun r : Fin m → ZMod d ↦
          Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j) = 1).card : ℝ) =
        ∑ r : Fin m → ZMod d,
          ∑ l ∈ (Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j)).divisors,
            (ArithmeticFunction.moebius l : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [sum_moebius_divisors_eq_ite]; split_ifs <;> simp
  have hswap :
      ∑ r : Fin m → ZMod d,
        ∑ l ∈ (Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j)).divisors,
          (ArithmeticFunction.moebius l : ℝ) =
      ∑ l ∈ d.divisors, (ArithmeticFunction.moebius l : ℝ) *
        ((Finset.univ.filter fun r : Fin m → ZMod d ↦
          l ∣ Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j).card : ℝ) := by
    have hinner (r : Fin m → ZMod d) :
        ∑ l ∈ (Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j)).divisors,
            (ArithmeticFunction.moebius l : ℝ) =
          ∑ l ∈ d.divisors, if l ∣ Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j
            then (ArithmeticFunction.moebius l : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨⟨h1, hd0⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left _ hd).ne'⟩⟩
    simp_rw [hinner]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hzero_not_cop : ∀ l ∈ d.divisors, ¬ Nat.Coprime l b →
      ((Finset.univ.filter fun r : Fin m → ZMod d ↦
          l ∣ Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j).card : ℝ) = 0 := by
    intro l _ hnc
    suffices h : (Finset.univ.filter fun r : Fin m → ZMod d ↦
        l ∣ Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j) = ∅ by rw [h]; simp
    rw [Finset.filter_eq_empty_iff]; intro r _ hdiv
    set g := Nat.gcd l b
    have hga : g ∣ Int.vecGcd a := Int.dvd_vecGcd_iff.mpr fun j ↦ by
      have h1 := Int.natCast_dvd.mpr ((Nat.gcd_dvd_left l b).trans
        (hdiv.trans (Int.vecGcd_dvd_natAbs _ j)))
      have h2 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right l b)).mul_right ((r j).val : ℤ)
      exact Int.natCast_dvd.mp ((dvd_add_right h2).mp h1)
    exact hnc (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd hga (Nat.gcd_dvd_right l b)))
  rw [hcard, hswap, ← Finset.sum_filter_add_sum_filter_not d.divisors (fun l ↦ Nat.Coprime l b)]
  have h0 : ∑ l ∈ d.divisors.filter (fun l ↦ ¬ Nat.Coprime l b),
      (ArithmeticFunction.moebius l : ℝ) *
        ((Finset.univ.filter fun r : Fin m → ZMod d ↦
          l ∣ Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j).card : ℝ) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [hzero_not_cop l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2, mul_zero]
  rw [h0, add_zero, ← sum_moebius_coprime_inv_pow (m := m) (b := b) hd0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hld : l ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
  have hl_pos : 0 < l := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hl).1
  rw [count_zmod_pi_congr_zero hld hl_pos (Finset.mem_filter.mp hl).2 a, Nat.cast_pow,
    Nat.cast_div hld (Nat.cast_ne_zero.mpr hl_pos.ne'), div_pow]; ring

private lemma volume_unitAddCircle_ball_eq (c : UnitAddCircle) {r : ℝ} (hr : r ≤ 1 / 2) :
    (volume : Measure UnitAddCircle) (Metric.ball c r) = ENNReal.ofReal (2 * r) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← measure_congr (AddCircle.closedBall_ae_eq_ball (T := (1 : ℝ)) (x := c) (ε := r)),
    AddCircle.volume_closedBall, min_eq_right (by linarith)]

private lemma dist_unitAddCircle_lt_iff' {u v δ : ℝ} :
    dist (u : UnitAddCircle) (v : UnitAddCircle) < δ ↔ ∃ k : ℤ, |u - (k : ℝ) - v| < δ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  refine ⟨fun h ↦ ⟨round (u - v), by
      rwa [show u - (round (u - v) : ℝ) - v = (u - v) - round (u - v) by ring]⟩, fun ⟨k, hk⟩ ↦
    (round_le (u - v) k).trans_lt (by rwa [show (u - v) - (k : ℝ) = u - (k : ℝ) - v by ring])⟩

private lemma volume_coprimeTorusTarget {d m b : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℤ) (hab : Nat.gcd (Int.vecGcd a) b = 1) (y : Fin m → ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    (volume : Measure (UnitAddTorus (Fin m))) (coprimeTorusTarget m a b y (d : ℤ) δ) =
      ENNReal.ofReal ((2 * δ) ^ m *
        ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹)) := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let S : Finset (Fin m → ZMod d) := Finset.univ.filter fun r ↦
    Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * ((r j).val : ℤ) + a j) = 1
  let B (r : Fin m → ZMod d) : Set (UnitAddTorus (Fin m)) :=
    Set.univ.pi fun j : Fin m ↦
      Metric.ball ((((r j).val : ℝ) + y j) / (d : ℝ) : UnitAddCircle) (δ / (d : ℝ))
  have hscale (u yj : ℝ) (r : ZMod d) (k : ℤ) :
      (d : ℝ) * u - (((r.val : ℤ) + (d : ℤ) * k : ℤ) : ℝ) - yj =
        (d : ℝ) * (u - (k : ℝ) - (((r.val : ℝ) + yj) / (d : ℝ))) := by
    push_cast; field_simp [hd_pos.ne']; ring
  have hB_vol (r : Fin m → ZMod d) :
      (volume : Measure (UnitAddTorus (Fin m))) (B r) = ENNReal.ofReal ((2 * δ / (d : ℝ)) ^ m) := by
    rw [MeasureTheory.volume_pi_pi]
    have hr_le : δ / (d : ℝ) ≤ 1 / 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [div_le_iff₀ hd_pos]; linarith
    simp only [volume_unitAddCircle_ball_eq _ hr_le, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * (δ / (d : ℝ)))]
    congr 2; ring
  have hB_disj : Set.PairwiseDisjoint (S : Set (Fin m → ZMod d)) B := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    apply hne; funext j
    obtain ⟨k₁, hk₁⟩ := dist_unitAddCircle_lt_iff'.mp (hz₁ j (Set.mem_univ j))
    obtain ⟨k₂, hk₂⟩ := dist_unitAddCircle_lt_iff'.mp (hz₂ j (Set.mem_univ j))
    have hm1 : |(d : ℝ) * u j - (((r₁ j).val + d * k₁ : ℤ) : ℝ) - y j| < δ := by
      rw [hscale, abs_mul, abs_of_pos hd_pos]
      exact (mul_lt_mul_of_pos_left hk₁ hd_pos).trans_eq (mul_div_cancel₀ δ hd_pos.ne')
    have hm2 : |(d : ℝ) * u j - (((r₂ j).val + d * k₂ : ℤ) : ℝ) - y j| < δ := by
      rw [hscale, abs_mul, abs_of_pos hd_pos]
      exact (mul_lt_mul_of_pos_left hk₂ hd_pos).trans_eq (mul_div_cancel₀ δ hd_pos.ne')
    have hdiff_lt : |(((r₁ j).val + d * k₁ : ℤ) - ((r₂ j).val + d * k₂ : ℤ) : ℝ)| < 1 := by
      rw [show (((r₁ j).val + d * k₁ : ℤ) - ((r₂ j).val + d * k₂ : ℤ) : ℝ) =
        ((d : ℝ) * u j - (((r₂ j).val + d * k₂ : ℤ) : ℝ) - y j) -
        ((d : ℝ) * u j - (((r₁ j).val + d * k₁ : ℤ) : ℝ) - y j) by push_cast; ring]
      exact (abs_sub _ _).trans_lt (by linarith)
    have hdiff_zero : (((r₁ j).val : ℤ) + (d : ℤ) * k₁) -
        (((r₂ j).val : ℤ) + (d : ℤ) * k₂) = 0 := by
      rcases abs_lt.mp (by exact_mod_cast hdiff_lt :
        |(((r₁ j).val : ℤ) + (d : ℤ) * k₁) - (((r₂ j).val : ℤ) + (d : ℤ) * k₂)| < 1) with ⟨_, _⟩
      omega
    have hmod : (((r₁ j).val : ℤ) : ZMod d) = (((r₂ j).val : ℤ) : ZMod d) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨k₁ - k₂, by linarith⟩
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hmod
  have hunion : coprimeTorusTarget m a b y (d : ℤ) δ = ⋃ r ∈ S, B r := by
    ext z; obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    change toUnitAddTorus (Fin m) u ∈ coprimeTorusTarget m a b y (d : ℤ) δ ↔
      toUnitAddTorus (Fin m) u ∈ ⋃ r ∈ S, B r
    rw [mem_coprimeTorusTarget_coe, mem_iUnion₂]; constructor
    · rintro ⟨p, hp, hcop⟩
      let r : Fin m → ZMod d := fun j ↦ (p j : ZMod d)
      have hr_mod (j : Fin m) : ∃ k : ℤ, p j = ((r j).val : ℤ) + (d : ℤ) * k := by
        obtain ⟨k, hk⟩ : (d : ℤ) ∣ p j - ((r j).val : ℤ) := by
          rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [r]
        exact ⟨k, by linarith⟩
      choose k hk using hr_mod
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun j _ ↦ ?_⟩
      · have hfun : (fun j ↦ (b : ℤ) * p j + a j) =
            fun j ↦ ((b : ℤ) * ((r j).val : ℤ) + a j) + (d : ℤ) * ((b : ℤ) * k j) :=
          funext fun j ↦ by rw [hk j]; ring
        rwa [Int.natAbs_natCast, hfun, gcd_vecGcd_add_smul] at hcop
      · rw [Metric.mem_ball, toUnitAddTorus_apply, dist_unitAddCircle_lt_iff']
        refine ⟨k j, ?_⟩
        rw [show u j - (k j : ℝ) - (((r j).val : ℝ) + y j) / (d : ℝ) =
            ((d : ℝ) * u j - (p j : ℝ) - y j) / (d : ℝ) by
          rw [hk j]; push_cast; field_simp [hd_pos.ne']; ring, abs_div, abs_of_pos hd_pos]
        exact div_lt_div_of_pos_right (by simpa using hp j) hd_pos
    · rintro ⟨r, hrS, hzB⟩
      choose k hk using fun j : Fin m ↦ dist_unitAddCircle_lt_iff'.mp (hzB j (Set.mem_univ j))
      refine ⟨fun j ↦ ((r j).val : ℤ) + (d : ℤ) * k j, fun j ↦ ?_, ?_⟩
      · rw [Int.cast_natCast, hscale, abs_mul, abs_of_pos hd_pos]
        exact (mul_lt_mul_of_pos_left (hk j) hd_pos).trans_eq (mul_div_cancel₀ δ hd_pos.ne')
      · have hfun : (fun j ↦ (b : ℤ) * (((r j).val : ℤ) + (d : ℤ) * k j) + a j) =
            fun j ↦ ((b : ℤ) * ((r j).val : ℤ) + a j) + (d : ℤ) * ((b : ℤ) * k j) :=
          funext fun j ↦ by ring
        rw [Int.natAbs_natCast, hfun, gcd_vecGcd_add_smul]; exact (Finset.mem_filter.mp hrS).2
  rw [hunion, measure_biUnion_finset hB_disj
    (fun r _ ↦ MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet)]
  simp only [hB_vol, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; rw [card_coprime_residue_classes a hab, div_pow]
  field_simp [pow_ne_zero m hd_pos.ne']

/-- Exact `ENNReal` Lebesgue volume of `coprimeTargetSet`: for `q ≠ 0`, `a : Fin m → ℤ`, `b : ℕ`,
`Nat.gcd (Int.vecGcd a) b = 1`, `y : Fin m → ℝ`, and `0 ≤ δ < 1 / 2`, the volume equals
`ENNReal.ofReal ((2 * δ)^m * ∏_{p ∣ gcd(q), p ∤ b} (1 - p⁻ᵐ))`. -/
theorem volume_coprimeTargetSet {n m b : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0)
    (a : Fin m → ℤ) (hab : Nat.gcd (Int.vecGcd a) b = 1) (y : Fin m → ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    volume (coprimeTargetSet n m a b y q δ) =
      ENNReal.ofReal ((2 * δ) ^ m *
        ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹)) := by
  have hk : Int.vecGcd (Int.primVec q) = 1 :=
    (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (Int.isUnimodular_primVec_of_ne_zero hq)
  conv_lhs => rw [← Int.vecGcd_smul_primVec q]
  rw [volume_coprimeTargetSet_smul_eq_torus hk]
  exact volume_coprimeTorusTarget (Int.vecGcd_pos_iff.mpr hq) a hab y hδ0 hδ

/-- Exact real-valued Lebesgue volume of `coprimeTargetSet n m a b y q δ` for `q ≠ 0`,
`Nat.gcd (Int.vecGcd a) b = 1`, and `0 ≤ δ < 1 / 2`. -/
theorem volume_real_coprimeTargetSet {n m b : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0)
    (a : Fin m → ℤ) (hab : Nat.gcd (Int.vecGcd a) b = 1) (y : Fin m → ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    volume.real (coprimeTargetSet n m a b y q δ) =
      (2 * δ) ^ m *
        ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
  rw [Measure.real, volume_coprimeTargetSet hq a hab y hδ0 hδ, ENNReal.toReal_ofReal]
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp ↦ ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (p : ℝ)) (n := m))]

end ExactVolume

/-! ### Section 4: Comparability of Cumulative Shell Volumes (`\label{comparable}`) -/

section Comparability

private lemma prod_one_sub_inv_pow_anti {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂)
    (hS₂ : ∀ p ∈ S₂, p.Prime) (m : ℕ) :
    ∏ p ∈ S₂, (1 - ((p : ℝ) ^ m)⁻¹) ≤ ∏ p ∈ S₁, (1 - ((p : ℝ) ^ m)⁻¹) := by
  have hnn : ∀ p ∈ S₂, (0 : ℝ) ≤ 1 - ((p : ℝ) ^ m)⁻¹ := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS₂ p hp).two_le
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (p : ℝ)) (n := m))]
  rw [← Finset.prod_sdiff hsub]
  exact (mul_le_mul_of_nonneg_right
    (Finset.prod_le_one₀ (fun p hp ↦ hnn p (Finset.mem_sdiff.mp hp).1)
      (fun p _ ↦ by linarith [show (0 : ℝ) ≤ ((p : ℝ) ^ m)⁻¹ by positivity]))
    (Finset.prod_nonneg fun p hp ↦ hnn p (hsub hp))).trans_eq (one_mul _)

private lemma prod_one_sub_inv_pow_ge_quarter {d m b : ℕ} (hm : 2 ≤ m) :
    (1 / 4 : ℝ) ≤ ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
  refine (Nat.prod_primeFactors_one_sub_inv_sq_ge (S := d.primeFactors)
    fun p hp ↦ Nat.prime_of_mem_primeFactors hp).trans ?_
  refine (Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)).trans
    (prod_one_sub_inv_pow_anti (Finset.filter_subset _ _)
      (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) m)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)]
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith [inv_anti₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (p : ℝ)) hm)]

private lemma totient_div_eq_prod_primeFactors {d : ℕ} (hd : d ≠ 0) :
    (d.totient : ℝ) / (d : ℝ) = ∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hprod_real := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors d).symm
  push_cast at hprod_real; rw [← hprod_real, mul_div_cancel_left₀ _ hd_pos.ne']

private lemma card_Icc_gcd_eq {k d : ℕ} (hk : 1 ≤ k) (hdk : d ∣ k) :
    ((Finset.Icc 1 k).filter (fun j ↦ Nat.gcd k j = d)).card = (k / d).totient := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk
  have hkd_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd_pos
  have himg : (Finset.Icc 1 k).filter (fun j ↦ Nat.gcd k j = d) =
      ((Finset.Icc 1 (k / d)).filter (fun t ↦ Nat.Coprime (k / d) t)).image (d * ·) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun ⟨⟨hj1, hjk⟩, hgcd⟩ ↦ ?_, fun ⟨t, ⟨⟨ht1, htkd⟩, htcop⟩, hj⟩ ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := hgcd ▸ Nat.gcd_dvd_right k j
      exact ⟨t, ⟨⟨Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hj1,
        (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hjk)⟩,
        Nat.eq_of_mul_eq_mul_left hd_pos (by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hdk, hgcd, mul_one])⟩, rfl⟩
    · rw [← hj]
      refine ⟨⟨Nat.mul_pos hd_pos ht1,
        (Nat.mul_le_mul_left d htkd).trans_eq (Nat.mul_div_cancel' hdk)⟩, ?_⟩
      conv_lhs => rw [← Nat.mul_div_cancel' hdk]
      rw [Nat.gcd_mul_left, htcop.gcd_eq_one, mul_one]
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne')]
  rcases eq_or_lt_of_le hkd_pos with h1 | h2
  · rw [← h1]; decide
  · rw [Nat.totient]; congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨⟨_, htle⟩, hcop⟩ ↦ ⟨lt_of_le_of_ne htle fun heq ↦ by
        rw [heq, Nat.coprime_self] at hcop; omega, hcop⟩,
      fun ⟨htlt, hcop⟩ ↦ ⟨⟨Nat.pos_of_ne_zero fun ht0 ↦ by
        rw [ht0, Nat.coprime_zero_right] at hcop; omega, htlt.le⟩, hcop⟩⟩

private lemma sum_shell_totient_div_ge {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (1 / 4 : ℝ) * (k : ℝ) ^ (n - 1) ≤
      ∑ q ∈ Int.shellFinset (Fin n) k,
        ((Int.vecGcd q).totient : ℝ) / ((Int.vecGcd q : ℕ) : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  let emb : ℕ × (Fin (n - 2) → ℕ) → (Fin n → ℤ) := fun p i ↦
    if h0 : i.val = 0 then (k : ℤ)
    else if h1 : i.val = 1 then (p.1 : ℤ) else (p.2 ⟨i.val - 2, by omega⟩ : ℤ)
  let dom : Finset (ℕ × (Fin (n - 2) → ℕ)) :=
    Finset.Icc 1 k ×ˢ (Fintype.piFinset fun _ : Fin (n - 2) ↦ Finset.range k)
  have hemb_mem : ∀ p ∈ dom, emb p ∈ Int.shellFinset (Fin n) k := fun ⟨j, v⟩ hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hj, hv⟩
    rw [Int.mem_shellFinset]
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_)
      (by simpa [emb] using Int.natAbs_le_supNorm (emb (j, v)) ⟨0, by omega⟩)
    dsimp only [emb]; split_ifs
    · simp
    · simpa using (Finset.mem_Icc.mp hj).2
    · simpa using (Finset.mem_range.mp (Fintype.mem_piFinset.mp hv _)).le
  have hemb_inj : Set.InjOn emb (dom : Set _) := fun ⟨j₁, v₁⟩ _ ⟨j₂, v₂⟩ _ heq ↦ by
    refine Prod.ext (by simpa [emb] using congrFun heq ⟨1, by omega⟩) (funext fun r ↦ ?_)
    have hr := congrFun heq ⟨r.val + 2, by omega⟩
    simp only [emb, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte,
      show r.val + 2 ≠ 1 by omega, Nat.add_sub_cancel, Int.ofNat_inj] at hr; exact hr
  have hsub_sum :
      ∑ p ∈ dom, ((Int.vecGcd (emb p)).totient : ℝ) / ((Int.vecGcd (emb p) : ℕ) : ℝ) ≤
        ∑ q ∈ Int.shellFinset (Fin n) k,
          ((Int.vecGcd q).totient : ℝ) / ((Int.vecGcd q : ℕ) : ℝ) := by
    rw [← Finset.sum_image (f := fun q ↦ ((Int.vecGcd q).totient : ℝ) / ((Int.vecGcd q : ℕ) : ℝ))
      hemb_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hemb_mem)
      fun _ _ _ ↦ by positivity
  have hpt : ∀ p ∈ dom,
      (((Nat.gcd k p.1).totient : ℝ) / ((Nat.gcd k p.1 : ℕ) : ℝ)) ≤
        ((Int.vecGcd (emb p)).totient : ℝ) / ((Int.vecGcd (emb p) : ℕ) : ℝ) := fun ⟨j, v⟩ hp ↦ by
    have hdvd : Int.vecGcd (emb (j, v)) ∣ Nat.gcd k j := Nat.dvd_gcd
      (by simpa [emb] using Int.vecGcd_dvd_natAbs (emb (j, v)) ⟨0, by omega⟩)
      (by simpa [emb] using Int.vecGcd_dvd_natAbs (emb (j, v)) ⟨1, by omega⟩)
    have hq0 : Int.vecGcd (emb (j, v)) ≠ 0 := fun h0 ↦ by
      have hsup := Int.mem_shellFinset.mp (hemb_mem _ hp)
      rw [Int.vecGcd_eq_zero_iff.mp h0, Int.supNorm_zero] at hsup; omega
    have hgj0 : Nat.gcd k j ≠ 0 := (Nat.gcd_pos_of_pos_left j hk).ne'
    rw [totient_div_eq_prod_primeFactors hq0, totient_div_eq_prod_primeFactors hgj0]
    simpa only [pow_one] using prod_one_sub_inv_pow_anti (Nat.primeFactors_mono hdvd hgj0)
      (fun _ hp' ↦ Nat.prime_of_mem_primeFactors hp') 1
  have hsum_dom :
      ∑ p ∈ dom, (((Nat.gcd k p.1).totient : ℝ) / ((Nat.gcd k p.1 : ℕ) : ℝ)) =
        ((k : ℝ) ^ (n - 2)) *
          ∑ j ∈ Finset.Icc 1 k, ((Nat.gcd k j).totient : ℝ) / ((Nat.gcd k j : ℕ) : ℝ) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_range, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Finset.mul_sum]
  have hsum_gcd :
      ∑ j ∈ Finset.Icc 1 k, ((Nat.gcd k j).totient : ℝ) / ((Nat.gcd k j : ℕ) : ℝ) =
        ∑ d ∈ k.divisors, ((d.totient : ℝ) / (d : ℝ)) * ((k / d).totient : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ Nat.gcd k j) (t := k.divisors)
      (fun j _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left k j, hk0⟩)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm, card_Icc_gcd_eq hk (Nat.dvd_of_mem_divisors hd)]
  have hlower_k : (1 / 4 : ℝ) * (k : ℝ) ^ (n - 1) ≤
      (k : ℝ) ^ (n - 2) *
        ∑ d ∈ k.divisors, ((d.totient : ℝ) / (d : ℝ)) * ((k / d).totient : ℝ) := by
    rw [show (k : ℝ) ^ (n - 1) = (k : ℝ) ^ (n - 2) * (k : ℝ) by
        rw [← pow_succ, show n - 2 + 1 = n - 1 by omega],
      show (1 / 4 : ℝ) * ((k : ℝ) ^ (n - 2) * (k : ℝ)) =
        (k : ℝ) ^ (n - 2) * ((1 / 4 : ℝ) * (k : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (Nat.quarter_mul_le_sum_divisors_totient_div_mul_totient k)
      (by positivity)
  calc (1 / 4 : ℝ) * (k : ℝ) ^ (n - 1)
      ≤ (k : ℝ) ^ (n - 2) *
          ∑ d ∈ k.divisors, ((d.totient : ℝ) / (d : ℝ)) * ((k / d).totient : ℝ) := hlower_k
    _ = ∑ p ∈ dom, (((Nat.gcd k p.1).totient : ℝ) / ((Nat.gcd k p.1 : ℕ) : ℝ)) := by
          rw [← hsum_gcd, ← hsum_dom]
    _ ≤ ∑ p ∈ dom, ((Int.vecGcd (emb p)).totient : ℝ) / ((Int.vecGcd (emb p) : ℕ) : ℝ) :=
          Finset.sum_le_sum hpt
    _ ≤ ∑ q ∈ Int.shellFinset (Fin n) k,
          ((Int.vecGcd q).totient : ℝ) / ((Int.vecGcd q : ℕ) : ℝ) := hsub_sum

private lemma sum_shellIndexBall_eq_sum_Icc {n : ℕ} (f : (Fin n → ℤ) → ℝ) (Q : ℕ) :
    ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q, f q =
      ∑ k ∈ Finset.Icc 1 Q, ∑ q ∈ Int.shellFinset (Fin n) k, f q := by
  rw [ProbabilityTheory.shellIndexBall_def]
  exact Finset.sum_biUnion fun i _ j _ hij ↦ Int.pairwise_disjoint_shellFinset (Fin n) hij

/-- Comparability of cumulative shell volumes for `coprimeTargetSet`: for `0 < n`, `0 < m`,
`2 ≤ n * m`, `ψ : ℕ → ℝ` with `0 ≤ ψ q < 1 / 2` for `1 ≤ q`, and moving-target data `(a, b, y)`
satisfying `Nat.gcd (Int.vecGcd (a q)) (b q) = 1` for `q ≠ 0`, the cumulative volume sum over
`1 ≤ Int.supNorm q ≤ Q` satisfies explicit dimension-only lower and upper bounds against
`∑_{q = 1}^Q q^{n - 1} ψ(q)^m`. -/
theorem sum_volume_coprimeTargetSet_comparable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : 2 ≤ n * m) {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q < 1 / 2)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ) (y : (Fin n → ℤ) → (Fin m → ℝ))
    (hab : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1) (Q : ℕ) :
    ((1 / 4 : ℝ) * (2 : ℝ) ^ m) * ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (n - 1) * (ψ q) ^ m ≤
        ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (ψ (Int.supNorm q))) ∧
      ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (ψ (Int.supNorm q))) ≤
        ((2 * n * 3 ^ (n - 1) * 2 ^ m : ℕ) : ℝ) *
          ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (n - 1) * (ψ q) ^ m := by
  rw [sum_shellIndexBall_eq_sum_Icc, Finset.mul_sum, Finset.mul_sum]; constructor
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hψk := hψ k hk1
    have hterm : ∀ q ∈ Int.shellFinset (Fin n) k,
        volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (ψ (Int.supNorm q))) =
          (2 * ψ k) ^ m * ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b q),
            (1 - ((p : ℝ) ^ m)⁻¹) := fun q hq ↦ by
      have hsup := Int.mem_shellFinset.mp hq
      have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Int.supNorm_zero] at hsup; omega
      rw [hsup, volume_real_coprimeTargetSet hq0 (a q) (hab q hq0) (y q) hψk.1 hψk.2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_ge : (1 / 4 : ℝ) * (k : ℝ) ^ (n - 1) ≤
        ∑ q ∈ Int.shellFinset (Fin n) k,
          ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b q), (1 - ((p : ℝ) ^ m)⁻¹) := by
      rcases le_or_gt 2 m with hm2 | hm1
      · have hcard : ((k : ℝ) ^ (n - 1)) ≤ ((Int.shellFinset (Fin n) k).card : ℝ) := by
          exact_mod_cast Int.card_shellFinset_ge (k := k) hn
        calc (1 / 4 : ℝ) * (k : ℝ) ^ (n - 1)
            ≤ (1 / 4 : ℝ) * ((Int.shellFinset (Fin n) k).card : ℝ) := by gcongr
          _ = ∑ _ ∈ Int.shellFinset (Fin n) k, (1 / 4 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ prod_one_sub_inv_pow_ge_quarter hm2
      · have hm_eq : m = 1 := by omega
        have hn2 : 2 ≤ n := by rw [hm_eq, mul_one] at hnm; exact hnm
        refine (sum_shell_totient_div_ge hn2 hk1).trans (Finset.sum_le_sum fun q hq ↦ ?_)
        have hsup := Int.mem_shellFinset.mp hq
        have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Int.supNorm_zero] at hsup; omega
        rw [totient_div_eq_prod_primeFactors (Int.vecGcd_pos_iff.mpr hq0).ne', hm_eq]
        simpa only [pow_one] using prod_one_sub_inv_pow_anti (Finset.filter_subset _ _)
          (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) 1
    calc (1 / 4 : ℝ) * (2 : ℝ) ^ m * ((k : ℝ) ^ (n - 1) * (ψ k) ^ m)
        = (2 * ψ k) ^ m * ((1 / 4 : ℝ) * (k : ℝ) ^ (n - 1)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity [hψk.1])
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hψk := hψ k hk1
    have hle_each : ∀ q ∈ Int.shellFinset (Fin n) k,
        volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (ψ (Int.supNorm q))) ≤
          (2 * ψ k) ^ m := fun q hq ↦ by
      have hsup := Int.mem_shellFinset.mp hq
      have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Int.supNorm_zero] at hsup; omega
      rw [hsup, volume_real_coprimeTargetSet hq0 (a q) (hab q hq0) (y q) hψk.1 hψk.2]
      have hle1 : ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b q),
          (1 - ((p : ℝ) ^ m)⁻¹) ≤ 1 := by
        simpa using prod_one_sub_inv_pow_anti (Finset.empty_subset _)
          (fun _ hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) m
      exact (mul_le_mul_of_nonneg_left hle1 (by positivity [hψk.1])).trans_eq (mul_one _)
    have hcard : ((Int.shellFinset (Fin n) k).card : ℝ) ≤
        ((2 * n * 3 ^ (n - 1) : ℕ) : ℝ) * (k : ℝ) ^ (n - 1) := by
      exact_mod_cast Int.card_shellFinset_le hn hk1
    calc ∑ q ∈ Int.shellFinset (Fin n) k,
            volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (ψ (Int.supNorm q)))
        ≤ ((Int.shellFinset (Fin n) k).card : ℝ) * (2 * ψ k) ^ m :=
            (Finset.sum_le_sum hle_each).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (((2 * n * 3 ^ (n - 1) : ℕ) : ℝ) * (k : ℝ) ^ (n - 1)) * (2 * ψ k) ^ m :=
            mul_le_mul_of_nonneg_right hcard (by positivity [hψk.1])
      _ = ((2 * n * 3 ^ (n - 1) * 2 ^ m : ℕ) : ℝ) * ((k : ℝ) ^ (n - 1) * (ψ k) ^ m) := by
            rw [mul_pow]; push_cast; ring

/-- Cumulative shell volume comparability for `DiophantineApproximation.inhomLinearFormSet`. -/
theorem sum_volume_inhomLinearFormSet_comparable {n m : ℕ} (hn : 0 < n)
    {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q ≤ 1 / 2)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Q : ℕ) :
    ((2 : ℝ) ^ m) * ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (n - 1) * (ψ q) ^ m ≤
        ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (inhomLinearFormSet n m (y q) q (ψ (Int.supNorm q))) ∧
      ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (inhomLinearFormSet n m (y q) q (ψ (Int.supNorm q))) ≤
        ((2 * n * 3 ^ (n - 1) * 2 ^ m : ℕ) : ℝ) *
          ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (n - 1) * (ψ q) ^ m := by
  rw [sum_shellIndexBall_eq_sum_Icc, Finset.mul_sum, Finset.mul_sum]
  have hshell (k : ℕ) (hk : k ∈ Finset.Icc 1 Q) :
      ∑ q ∈ Int.shellFinset (Fin n) k,
          volume.real (inhomLinearFormSet n m (y q) q (ψ (Int.supNorm q))) =
        ((Int.shellFinset (Fin n) k).card : ℝ) * (2 * ψ k) ^ m := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hψk := hψ k hk1
    rw [Finset.sum_congr rfl fun q hq ↦ by
      have hsup := Int.mem_shellFinset.mp hq
      have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Int.supNorm_zero] at hsup; omega
      rw [hsup, volume_real_inhomLinearFormSet (y q) hq0 hψk.1 hψk.2],
      Finset.sum_const, nsmul_eq_mul]
  constructor
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    have hψk := hψ k (Finset.mem_Icc.mp hk).1; rw [hshell k hk]
    have hcard : ((k : ℝ) ^ (n - 1)) ≤ ((Int.shellFinset (Fin n) k).card : ℝ) := by
      exact_mod_cast Int.card_shellFinset_ge (k := k) hn
    calc (2 : ℝ) ^ m * ((k : ℝ) ^ (n - 1) * (ψ k) ^ m)
        = (k : ℝ) ^ (n - 1) * (2 * ψ k) ^ m := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity [hψk.1])
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hψk := hψ k hk1; rw [hshell k hk]
    have hcard : ((Int.shellFinset (Fin n) k).card : ℝ) ≤
        ((2 * n * 3 ^ (n - 1) : ℕ) : ℝ) * (k : ℝ) ^ (n - 1) := by
      exact_mod_cast Int.card_shellFinset_le hn hk1
    calc ((Int.shellFinset (Fin n) k).card : ℝ) * (2 * ψ k) ^ m
        ≤ (((2 * n * 3 ^ (n - 1) : ℕ) : ℝ) * (k : ℝ) ^ (n - 1)) * (2 * ψ k) ^ m :=
            mul_le_mul_of_nonneg_right hcard (by positivity [hψk.1])
      _ = ((2 * n * 3 ^ (n - 1) * 2 ^ m : ℕ) : ℝ) * ((k : ℝ) ^ (n - 1) * (ψ k) ^ m) := by
            rw [mul_pow]; push_cast; ring

/-- Direct comparability between cumulative shell volumes of `coprimeTargetSet` and
`DiophantineApproximation.inhomLinearFormSet` when `0 < n`, `0 < m`, and `2 ≤ n * m`. -/
theorem sum_volume_coprimeTargetSet_comparable_inhom {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : 2 ≤ n * m) {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q < 1 / 2)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ) (y : (Fin n → ℤ) → (Fin m → ℝ))
    (hab : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1) (Q : ℕ) :
    (1 / ((8 * n * 3 ^ (n - 1) : ℕ) : ℝ)) *
        ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (inhomLinearFormSet n m (y q) q (ψ (Int.supNorm q))) ≤
        ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (ψ (Int.supNorm q))) ∧
      ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (ψ (Int.supNorm q))) ≤
        ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (inhomLinearFormSet n m (y q) q (ψ (Int.supNorm q))) := by
  have h1 := sum_volume_coprimeTargetSet_comparable hn hm hnm hψ a b y hab Q
  have h2 := sum_volume_inhomLinearFormSet_comparable (m := m) hn
    (fun q hq ↦ ⟨(hψ q hq).1, (hψ q hq).2.le⟩) y Q
  constructor
  · have hpos : (0 : ℝ) < ((8 * n * 3 ^ (n - 1) : ℕ) : ℝ) := by positivity
    rw [one_div, inv_mul_le_iff₀ hpos]
    calc ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
            volume.real (inhomLinearFormSet n m (y q) q (ψ (Int.supNorm q)))
        ≤ ((2 * n * 3 ^ (n - 1) * 2 ^ m : ℕ) : ℝ) *
            ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (n - 1) * (ψ q) ^ m := h2.2
      _ = ((8 * n * 3 ^ (n - 1) : ℕ) : ℝ) * (((1 / 4 : ℝ) * (2 : ℝ) ^ m) *
            ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (n - 1) * (ψ q) ^ m) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1.1 hpos.le
  · refine Finset.sum_le_sum fun q _ ↦ measureReal_mono
      (coprimeTargetSet_subset_inhomLinearFormSet _ _ _ _ _ _ _)
      (ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
        (measure_mono (inhomLinearFormSet_subset_unitCube _ _ _ _ _)))

end Comparability

/-! ### Section 5: Non-Parallel Overlap Bound (`\label{notparallel}`) -/

section NonParallel

/-- Non-parallel pairwise overlap bound (`ENNReal` form): for any non-parallel `q, r : Fin n → ℤ`,
the intersection volume of `coprimeTargetSet` at `q` and `r` is bounded above by the product of
the corresponding `DiophantineApproximation.inhomLinearFormSet` volumes. -/
theorem volume_coprimeTargetSet_inter_le_of_not_areParallel {n m : ℕ}
    (a₁ a₂ : Fin m → ℤ) (b₁ b₂ : ℕ) (y₁ y₂ : Fin m → ℝ)
    {q r : Fin n → ℤ} (hqr : ¬ Int.AreParallel q r) (δ₁ δ₂ : ℝ) :
    volume (coprimeTargetSet n m a₁ b₁ y₁ q δ₁ ∩ coprimeTargetSet n m a₂ b₂ y₂ r δ₂) ≤
      volume (inhomLinearFormSet n m y₁ q δ₁) *
        volume (inhomLinearFormSet n m y₂ r δ₂) :=
  (measure_mono (Set.inter_subset_inter
    (coprimeTargetSet_subset_inhomLinearFormSet n m a₁ b₁ y₁ q δ₁)
    (coprimeTargetSet_subset_inhomLinearFormSet n m a₂ b₂ y₂ r δ₂))).trans_eq
    (volume_inhomLinearFormSet_inter_of_not_areParallel y₁ y₂ hqr δ₁ δ₂)

/-- Non-parallel pairwise overlap bound (`volume.real` form): for any non-parallel
`q, r : Fin n → ℤ`, the real intersection volume of `coprimeTargetSet` at `q` and `r` is at most
the product of the corresponding `DiophantineApproximation.inhomLinearFormSet` real volumes. -/
theorem volume_real_coprimeTargetSet_inter_le_of_not_areParallel {n m : ℕ}
    (a₁ a₂ : Fin m → ℤ) (b₁ b₂ : ℕ) (y₁ y₂ : Fin m → ℝ)
    {q r : Fin n → ℤ} (hqr : ¬ Int.AreParallel q r) (δ₁ δ₂ : ℝ) :
    volume.real (coprimeTargetSet n m a₁ b₁ y₁ q δ₁ ∩ coprimeTargetSet n m a₂ b₂ y₂ r δ₂) ≤
      volume.real (inhomLinearFormSet n m y₁ q δ₁) *
        volume.real (inhomLinearFormSet n m y₂ r δ₂) :=
  (measureReal_mono (Set.inter_subset_inter
    (coprimeTargetSet_subset_inhomLinearFormSet n m a₁ b₁ y₁ q δ₁)
    (coprimeTargetSet_subset_inhomLinearFormSet n m a₂ b₂ y₂ r δ₂))
    (ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
      (measure_mono (Set.inter_subset_left.trans
        (inhomLinearFormSet_subset_unitCube n m y₁ q δ₁))))).trans_eq
    (volume_real_inhomLinearFormSet_inter_of_not_areParallel y₁ y₂ hqr δ₁ δ₂)

end NonParallel

/-! ### Section 6: One-Dimensional Overlap Inequality (`\label{basicineq}`) -/

section OneDimOverlap

private lemma volume_Ioo_inter_shifted_tsum_le {R₁ R₂ : ℝ} (hR₂ : 0 ≤ R₂) (β : ℝ) :
    ∑' m : ℤ, (volume : Measure ℝ)
        (Set.Ioo (-R₁) R₁ ∩ Set.Ioo ((m : ℝ) + β - R₂) ((m : ℝ) + β + R₂)) ≤
      ENNReal.ofReal (2 * R₁ * (2 * R₂ + 1)) := by
  have hterm (m : ℤ) :
      (volume : Measure ℝ) (Set.Ioo (-R₁) R₁ ∩ Set.Ioo ((m : ℝ) + β - R₂) ((m : ℝ) + β + R₂)) =
        ∫⁻ x in Set.Ioo (-R₁) R₁, Set.indicator
          (Set.Ioo ((m : ℝ) + β - R₂) ((m : ℝ) + β + R₂)) (fun _ ↦ (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_comm]
  simp_rw [hterm]
  rw [← lintegral_tsum fun m ↦ (measurable_const.indicator measurableSet_Ioo).aemeasurable]
  have hpt (x : ℝ) :
      (∑' m : ℤ, Set.indicator (Set.Ioo ((m : ℝ) + β - R₂) ((m : ℝ) + β + R₂))
          (fun _ ↦ (1 : ℝ≥0∞)) x) ≤ ENNReal.ofReal (2 * R₂ + 1) := by
    let Sx : Set ℤ := {m : ℤ | (m : ℝ) ∈ Set.Ioo (x - β - R₂) (x - β + R₂)}
    have hSx := Int.card_int_mem_Ioo_sub_le (x - β - R₂) (show (0 : ℝ) ≤ 2 * R₂ by linarith)
    rw [show {m : ℤ | (m : ℝ) ∈ Set.Ioo (x - β - R₂) (x - β - R₂ + 2 * R₂)} = Sx by
      ext m; simp [Sx, show x - β - R₂ + 2 * R₂ = x - β + R₂ by ring]] at hSx
    have hind (m : ℤ) : Set.indicator (Set.Ioo ((m : ℝ) + β - R₂) ((m : ℝ) + β + R₂))
        (fun _ ↦ (1 : ℝ≥0∞)) x = if m ∈ hSx.1.toFinset then 1 else 0 := by
      by_cases hm : m ∈ hSx.1.toFinset
      · have hmem : x ∈ Set.Ioo ((m : ℝ) + β - R₂) ((m : ℝ) + β + R₂) := by
          rw [Set.Finite.mem_toFinset] at hm; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
        simp [hm, hmem]
      · have hnmem : x ∉ Set.Ioo ((m : ℝ) + β - R₂) ((m : ℝ) + β + R₂) := fun hmem ↦ hm (by
          rw [Set.Finite.mem_toFinset]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
        simp [hm, hnmem]
    simp_rw [hind]
    rw [tsum_eq_sum (s := hSx.1.toFinset) fun m hm ↦ by simp [hm],
      Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun m hm ↦ by simp [hm],
      Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card _ hSx.1, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hSx.2).2])
  exact (lintegral_mono hpt).trans_eq (by
    rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)

private lemma card_fiber_congr_le {D g D' E' : ℕ} (hD_eq : D = g * D') (hD'_pos : 0 < D')
    (hDE'_cop : Nat.Coprime D' E') (m : ℤ) [DecidablePred fun p : ℕ ↦
      ∃ s : ℤ, (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m] :
    ((Finset.range D).filter fun p : ℕ ↦
        ∃ s : ℤ, (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m).card ≤ g := by
  let F : Finset ℕ := (Finset.range D).filter fun p : ℕ ↦
    ∃ s : ℤ, (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m
  change F.card ≤ g
  rcases F.eq_empty_or_nonempty with hF | ⟨p₀, hp₀⟩
  · rw [hF]; simp
  · obtain ⟨s₀, hs₀⟩ := (Finset.mem_filter.mp hp₀).2
    have hmod : ∀ p ∈ F, p % D' = p₀ % D' := fun p hp ↦ by
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp).2
      have hdvd : (D' : ℤ) ∣ (E' : ℤ) * ((p : ℤ) - (p₀ : ℤ)) := ⟨s - s₀, by linarith⟩
      have hdvd' : (D' : ℤ) ∣ (p : ℤ) - (p₀ : ℤ) :=
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hDE'_cop)).dvd_of_dvd_mul_left hdvd
      have : NeZero D' := ⟨hD'_pos.ne'⟩
      have hz : ((p₀ : ℕ) : ZMod D') = ((p : ℕ) : ZMod D') := by
        simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (p₀ : ℤ) (p : ℤ) D').mpr hdvd'
      have hv := congrArg ZMod.val hz; rw [ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv.symm
    refine (Finset.card_le_card_of_injOn (fun p ↦ p / D') (t := Finset.range g) ?_ ?_).trans_eq
      (Finset.card_range g)
    · intro p hp
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD'_pos).mpr
        (hD_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp hp).1))
    · intro p₁ hp₁ p₂ hp₂ hdiv; dsimp only at hdiv
      have h1 := Nat.div_add_mod p₁ D'; have h2 := Nat.div_add_mod p₂ D'
      rw [hdiv, hmod p₁ hp₁, ← hmod p₂ hp₂] at h1; omega

private lemma volume_Ioo_inter_affine_eq {L α a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) :
    (volume : Measure ℝ) (Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂) =
      ENNReal.ofReal L⁻¹ *
        (volume : Measure ℝ) (Set.Ioo (L * a₁ - α) (L * b₁ - α) ∩
          Set.Ioo (L * a₂ - α) (L * b₂ - α)) := by
  let S : Set ℝ := Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂
  let T : Set ℝ := Set.Ioo (L * a₁ - α) (L * b₁ - α) ∩ Set.Ioo (L * a₂ - α) (L * b₂ - α)
  have hpre : (L * ·) ⁻¹' ((· + (-α)) ⁻¹' T) = S := by
    ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, S, T]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
        ⟨⟨(mul_lt_mul_iff_right₀ hL).mp (by linarith),
          (mul_lt_mul_iff_right₀ hL).mp (by linarith)⟩,
         ⟨(mul_lt_mul_iff_right₀ hL).mp (by linarith),
          (mul_lt_mul_iff_right₀ hL).mp (by linarith)⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩⟩
  rw [show (volume : Measure ℝ) S = (volume : Measure ℝ) ((L * ·) ⁻¹' ((· + (-α)) ⁻¹' T)) from
      congrArg volume hpre.symm,
    Real.volume_preimage_mul_left hL.ne', measure_preimage_add_right volume (-α) T,
    abs_of_pos (inv_pos.mpr hL)]

private lemma sum_tsum_fiber_le {D g D' E' : ℕ} (hD_eq : D = g * D') (hD'_pos : 0 < D')
    (hDE'_cop : Nat.Coprime D' E') (φ : ℤ → ℝ≥0∞) :
    ∑ p ∈ Finset.range D, ∑' s : ℤ, φ ((D' : ℤ) * s - (E' : ℤ) * (p : ℤ)) ≤
      (g : ℝ≥0∞) * ∑' m : ℤ, φ m := by
  classical
  have hfiber (m : ℤ) :
      ∑ p ∈ Finset.range D, ∑' s : ℤ,
        (if (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m then φ m else 0) ≤ (g : ℝ≥0∞) * φ m := by
    let F : Finset ℕ := (Finset.range D).filter fun p : ℕ ↦
      ∃ s : ℤ, (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m
    have hinner : ∀ p ∈ Finset.range D,
        ∑' s : ℤ, (if (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m then φ m else 0) =
          if p ∈ F then φ m else 0 := fun p hpD ↦ by
      by_cases hp : p ∈ F
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        obtain ⟨s₀, hs₀⟩ := (Finset.mem_filter.mp hp).2
        rw [tsum_eq_single s₀]
        · exact ite_eq_left_iff.mpr (fun h ↦ absurd hs₀ h)
        · intro s hs; refine ite_eq_right_iff.mpr fun hsm ↦ False.elim (hs ?_)
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hD'_pos.ne') (by linarith)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        exact tsum_eq_zero_iff.mpr fun s ↦
          ite_eq_right_iff.mpr fun hsm ↦ False.elim (hp (Finset.mem_filter.mpr ⟨hpD, s, hsm⟩))
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr (card_fiber_congr_le hD_eq hD'_pos hDE'_cop m)) (φ m)
  have hdecomp (p : ℕ) (s : ℤ) :
      φ ((D' : ℤ) * s - (E' : ℤ) * (p : ℤ)) =
        ∑' m : ℤ, if (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m then φ m else 0 := by
    rw [tsum_eq_single ((D' : ℤ) * s - (E' : ℤ) * (p : ℤ))]
    · simp
    · intro m hm; exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm)
  simp_rw [hdecomp]
  calc ∑ p ∈ Finset.range D, ∑' s : ℤ, ∑' m : ℤ,
          (if (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m then φ m else 0)
      = ∑ p ∈ Finset.range D, ∑' m : ℤ, ∑' s : ℤ,
          (if (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m then φ m else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ tsum_comm
    _ = ∑' m : ℤ, ∑ p ∈ Finset.range D, ∑' s : ℤ,
          (if (D' : ℤ) * s - (E' : ℤ) * (p : ℤ) = m then φ m else 0) :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' m : ℤ, (g : ℝ≥0∞) * φ m := tsum_le_tsum hfiber
    _ = (g : ℝ≥0∞) * ∑' m : ℤ, φ m := ENNReal.tsum_mul_left

private lemma volume_unitAddCircle_inter_nat_le {D E : ℕ} (hD : 1 ≤ D) (hE : 1 ≤ E)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ < 1 / 2) (hδ₂0 : 0 ≤ δ₂) (y₁ y₂ : ℝ) :
    (volume : Measure UnitAddCircle)
        ({z : UnitAddCircle | dist ((D : ℤ) • z) (y₁ : UnitAddCircle) < δ₁} ∩
         {z : UnitAddCircle | dist ((E : ℤ) • z) (y₂ : UnitAddCircle) < δ₂}) ≤
      ENNReal.ofReal (4 * δ₁ * δ₂ + 2 * δ₁ * (Nat.gcd D E : ℝ) / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  set g : ℕ := Nat.gcd D E; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left E hD
  have hgD : g ∣ D := Nat.gcd_dvd_left D E; have hgE : g ∣ E := Nat.gcd_dvd_right D E
  set D' : ℕ := D / g; set E' : ℕ := E / g
  have hD'_pos : 0 < D' := Nat.div_pos (Nat.le_of_dvd hD hgD) hg_pos
  have hDE'_cop : Nat.Coprime D' E' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hD_eq : D = g * D' := (Nat.mul_div_cancel' hgD).symm
  have hE_eq : E = g * E' := (Nat.mul_div_cancel' hgE).symm
  let c : ℝ := (y₁ - δ₁) / (D : ℝ)
  let A : Set ℝ := {x : ℝ | ∃ p : ℤ, |(D : ℝ) * x - (p : ℝ) - y₁| < δ₁}
  let B : Set ℝ := {x : ℝ | ∃ s : ℤ, |(E : ℝ) * x - (s : ℝ) - y₂| < δ₂}
  have hpre : ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹'
      ({z : UnitAddCircle | dist ((D : ℤ) • z) (y₁ : UnitAddCircle) < δ₁} ∩
       {z : UnitAddCircle | dist ((E : ℤ) • z) (y₂ : UnitAddCircle) < δ₂})) = A ∩ B := by
    ext x
    have hcoe (N : ℕ) (y δ : ℝ) : dist ((N : ℤ) • (x : UnitAddCircle)) (y : UnitAddCircle) < δ ↔
        ∃ p : ℤ, |(N : ℝ) * x - (p : ℝ) - y| < δ := by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast, dist_unitAddCircle_lt_iff']
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_ofPred_eq, hcoe, A, B]
  have hmeas_AB : MeasurableSet
      ({z : UnitAddCircle | dist ((D : ℤ) • z) (y₁ : UnitAddCircle) < δ₁} ∩
       {z : UnitAddCircle | dist ((E : ℤ) • z) (y₂ : UnitAddCircle) < δ₂}) :=
    (isOpen_lt ((continuous_zsmul (D : ℤ)).dist continuous_const)
      continuous_const).measurableSet.inter
      (isOpen_lt ((continuous_zsmul (E : ℤ)).dist continuous_const) continuous_const).measurableSet
  rw [← (UnitAddCircle.measurePreserving_mk c).measure_preimage hmeas_AB.nullMeasurableSet,
    Measure.restrict_apply (hmeas_AB.preimage AddCircle.measurable_mk'), hpre]
  let I (p : ℕ) : Set ℝ := Set.Ioo (((p : ℝ) + y₁ - δ₁) / (D : ℝ)) (((p : ℝ) + y₁ + δ₁) / (D : ℝ))
  let J (s : ℤ) : Set ℝ := Set.Ioo (((s : ℝ) + y₂ - δ₂) / (E : ℝ)) (((s : ℝ) + y₂ + δ₂) / (E : ℝ))
  have hsub_union : (A ∩ B) ∩ Set.Ioc c (c + 1) ⊆
      ⋃ p ∈ Finset.range D, ⋃ s : ℤ, (I p ∩ J s) := by
    rintro x ⟨⟨⟨p, hp⟩, ⟨s, hs⟩⟩, ⟨hxc1, hxc2⟩⟩
    have hp_abs := abs_lt.mp hp; have hs_abs := abs_lt.mp hs
    have hDx_lo : y₁ - δ₁ < (D : ℝ) * x := by have := (div_lt_iff₀ hD_pos).mp hxc1; linarith
    have hDx_hi : (D : ℝ) * x ≤ y₁ - δ₁ + (D : ℝ) := by
      have hc1 : c + 1 = (y₁ - δ₁ + (D : ℝ)) / (D : ℝ) := by dsimp [c]; field_simp [hD_pos.ne']
      rw [hc1, le_div_iff₀ hD_pos] at hxc2; linarith
    have hp_nn : 0 ≤ p := by
      have : (-1 : ℤ) < p := by exact_mod_cast (show (-1 : ℝ) < (p : ℝ) by linarith)
      omega
    have hp_ltD : p.toNat < D := by
      have : p < (D : ℤ) := by exact_mod_cast (show (p : ℝ) < (D : ℝ) by linarith)
      omega
    refine mem_iUnion₂.mpr ⟨p.toNat, Finset.mem_range.mpr hp_ltD, mem_iUnion.mpr ⟨s, ?_, ?_⟩⟩
    · change x ∈ Set.Ioo (((p.toNat : ℝ) + y₁ - δ₁) / (D : ℝ)) (((p.toNat : ℝ) + y₁ + δ₁) / (D : ℝ))
      rw [show ((p.toNat : ℕ) : ℝ) = (p : ℝ) by exact_mod_cast Int.toNat_of_nonneg hp_nn]
      exact ⟨(div_lt_iff₀ hD_pos).mpr (by linarith), (lt_div_iff₀ hD_pos).mpr (by linarith)⟩
    · exact ⟨(div_lt_iff₀ hE_pos).mpr (by linarith), (lt_div_iff₀ hE_pos).mpr (by linarith)⟩
  set L : ℝ := ((D : ℝ) * (E : ℝ)) / (g : ℝ)
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  have hL_pos : 0 < L := by positivity
  set R₁ : ℝ := (E' : ℝ) * δ₁; set R₂ : ℝ := (D' : ℝ) * δ₂
  set β : ℝ := (D' : ℝ) * y₂ - (E' : ℝ) * y₁
  let φ (m : ℤ) : ℝ≥0∞ := (volume : Measure ℝ)
    (Set.Ioo (-R₁) R₁ ∩ Set.Ioo ((m : ℝ) + β - R₂) ((m : ℝ) + β + R₂))
  have hDc : (D : ℝ) = (g : ℝ) * (D' : ℝ) := by exact_mod_cast hD_eq
  have hEc : (E : ℝ) = (g : ℝ) * (E' : ℝ) := by exact_mod_cast hE_eq
  have hvol_IJ (p : ℕ) (s : ℤ) :
      (volume : Measure ℝ) (I p ∩ J s) =
        ENNReal.ofReal L⁻¹ * φ ((D' : ℤ) * s - (E' : ℤ) * (p : ℤ)) := by
    let α : ℝ := (E' : ℝ) * ((p : ℝ) + y₁)
    rw [volume_Ioo_inter_affine_eq (α := α) hL_pos]; congr 2; congr 1
    · congr 1
      · dsimp [L, α, R₁]; rw [hEc]; field_simp [hD_pos.ne', hg_pos_r.ne']; ring
      · dsimp [L, α, R₁]; rw [hEc]; field_simp [hD_pos.ne', hg_pos_r.ne']; ring
    · congr 1
      · dsimp [L, α, R₂, β]; rw [hDc]; push_cast; field_simp [hE_pos.ne', hg_pos_r.ne']; ring
      · dsimp [L, α, R₂, β]; rw [hDc]; push_cast; field_simp [hE_pos.ne', hg_pos_r.ne']; ring
  have halg : L⁻¹ * (g : ℝ) * (2 * R₁ * (2 * R₂ + 1)) =
      4 * δ₁ * δ₂ + 2 * δ₁ * (g : ℝ) / (D : ℝ) := by
    dsimp [L, R₁, R₂]; rw [hDc, hEc]
    have hD'_ne : (D' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
    have hE'_ne : (E' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.div_pos (Nat.le_of_dvd hE hgE) hg_pos).ne'
    field_simp [hg_pos_r.ne', hD'_ne, hE'_ne]; ring
  calc (volume : Measure ℝ) ((A ∩ B) ∩ Set.Ioc c (c + 1))
      ≤ (volume : Measure ℝ) (⋃ p ∈ Finset.range D, ⋃ s : ℤ, (I p ∩ J s)) :=
          measure_mono hsub_union
    _ ≤ ∑ p ∈ Finset.range D, (volume : Measure ℝ) (⋃ s : ℤ, (I p ∩ J s)) :=
          measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ Finset.range D, ∑' s : ℤ, (volume : Measure ℝ) (I p ∩ J s) :=
          Finset.sum_le_sum fun _ _ ↦ measure_iUnion_le _
    _ = ENNReal.ofReal L⁻¹ *
          ∑ p ∈ Finset.range D, ∑' s : ℤ, φ ((D' : ℤ) * s - (E' : ℤ) * (p : ℤ)) := by
          simp_rw [hvol_IJ, ENNReal.tsum_mul_left, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal L⁻¹ * ((g : ℝ≥0∞) * ∑' m : ℤ, φ m) := by
          gcongr; exact sum_tsum_fiber_le hD_eq hD'_pos hDE'_cop φ
    _ ≤ ENNReal.ofReal L⁻¹ * ((g : ℝ≥0∞) * ENNReal.ofReal (2 * R₁ * (2 * R₂ + 1))) := by
          gcongr; exact volume_Ioo_inter_shifted_tsum_le (by positivity) β
    _ = ENNReal.ofReal (L⁻¹ * (g : ℝ) * (2 * R₁ * (2 * R₂ + 1))) := by
          rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (4 * δ₁ * δ₂ + 2 * δ₁ * (g : ℝ) / (D : ℝ)) := by rw [halg]

private lemma volume_unitAddCircle_inter_int_le {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ < 1 / 2) (hδ₂0 : 0 ≤ δ₂) (y₁ y₂ : ℝ) :
    (volume : Measure UnitAddCircle)
        ({z : UnitAddCircle | dist (d • z) (y₁ : UnitAddCircle) < δ₁} ∩
         {z : UnitAddCircle | dist (e • z) (y₂ : UnitAddCircle) < δ₂}) ≤
      ENNReal.ofReal (4 * δ₁ * δ₂ + 2 * δ₁ * (Nat.gcd d.natAbs e.natAbs : ℝ) / (d.natAbs : ℝ)) := by
  have hflip (k : ℤ) (y δ : ℝ) :
      ∃ y' : ℝ, {z : UnitAddCircle | dist (k • z) (y : UnitAddCircle) < δ} =
        {z : UnitAddCircle | dist ((k.natAbs : ℤ) • z) (y' : UnitAddCircle) < δ} := by
    rcases le_or_gt 0 k with hk | hk
    · exact ⟨y, by rw [Int.natAbs_of_nonneg hk]⟩
    · exact ⟨-y, by ext z; simp only [mem_ofPred_eq, Int.ofNat_natAbs_of_nonpos hk.le, neg_zsmul,
        QuotientAddGroup.mk_neg, dist_neg_neg]⟩
  obtain ⟨y₁', hy₁'⟩ := hflip d y₁ δ₁; obtain ⟨y₂', hy₂'⟩ := hflip e y₂ δ₂
  rw [hy₁', hy₂']
  exact volume_unitAddCircle_inter_nat_le (Int.natAbs_pos.mpr hd) (Int.natAbs_pos.mpr he)
    hδ₁ hδ₂0 y₁' y₂'

/-- One-dimensional overlap inequality for `DiophantineApproximation.inhomLinearFormSet`: for
nonzero `d, e : ℤ`, `0 ≤ δ₁ < 1 / 2`, `0 ≤ δ₂`, and arbitrary shifts `y₁, y₂ : Fin 1 → ℝ`,
`volume.real (inhomLinearFormSet 1 1 y₁ (finOneVec d) δ₁ ∩`
`inhomLinearFormSet 1 1 y₂ (finOneVec e) δ₂)` is at most
`4 * δ₁ * δ₂ + 2 * δ₁ * gcd(|d|, |e|) / |d|`. -/
theorem volume_inhomLinearFormSet_one_one_inter_le {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0)
    {δ₁ δ₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁ : δ₁ < 1 / 2) (hδ₂0 : 0 ≤ δ₂) (y₁ y₂ : Fin 1 → ℝ) :
    volume.real (inhomLinearFormSet 1 1 y₁ (finOneVec d) δ₁ ∩
        inhomLinearFormSet 1 1 y₂ (finOneVec e) δ₂) ≤
      4 * δ₁ * δ₂ + 2 * δ₁ * (Nat.gcd d.natAbs e.natAbs : ℝ) / (d.natAbs : ℝ) := by
  let S : Set (UnitAddTorus (Fin 1)) :=
    {z | dist (d • z 0) (y₁ 0 : UnitAddCircle) < δ₁} ∩
    {z | dist (e • z 0) (y₂ 0 : UnitAddCircle) < δ₂}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt (((continuous_zsmul d).comp (continuous_apply 0)).dist continuous_const)
      continuous_const).measurableSet.inter
      (isOpen_lt (((continuous_zsmul e).comp (continuous_apply 0)).dist continuous_const)
        continuous_const).measurableSet
  have hset : inhomLinearFormSet 1 1 y₁ (finOneVec d) δ₁ ∩
        inhomLinearFormSet 1 1 y₂ (finOneVec e) δ₂ =
      ((fun x : Fin 1 × Fin 1 → ℝ ↦
          toUnitAddTorus (Fin 1) (realLinearForm (finOneVec 1) x)) ⁻¹' S) ∩
      unitCube (Fin 1 × Fin 1) := by
    rw [inhomLinearFormSet_eq_preimage_torusBall,
      inhomLinearFormSet_eq_preimage_torusBall]
    ext x
    have hmul (c : ℤ) : toUnitAddTorus (Fin 1) (realLinearForm (finOneVec c) x) 0 =
        c • toUnitAddTorus (Fin 1) (realLinearForm (finOneVec 1) x) 0 := by
      rw [show finOneVec c = c • finOneVec (1 : ℤ) by ext i; simp,
        toUnitAddTorus_realLinearForm, torusLinearForm_smul,
        toUnitAddTorus_realLinearForm, Pi.smul_apply]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi, Metric.mem_ball,
      Fin.forall_fin_one, S, mem_ofPred_eq]; rw [hmul d, hmul e]; tauto
  have hvol_torus : volume (inhomLinearFormSet 1 1 y₁ (finOneVec d) δ₁ ∩
        inhomLinearFormSet 1 1 y₂ (finOneVec e) δ₂) =
      (volume : Measure (UnitAddTorus (Fin 1))) S := by
    rw [hset]; exact volume_preimage_torusLinearForm_unitCube (by simp) hS_meas
  have hvol_circle : (volume : Measure (UnitAddTorus (Fin 1))) S =
      (volume : Measure UnitAddCircle)
        ({z : UnitAddCircle | dist (d • z) (y₁ 0 : UnitAddCircle) < δ₁} ∩
         {z : UnitAddCircle | dist (e • z) (y₂ 0 : UnitAddCircle) < δ₂}) := by
    let T : Set UnitAddCircle :=
      {z : UnitAddCircle | dist (d • z) (y₁ 0 : UnitAddCircle) < δ₁} ∩
      {z : UnitAddCircle | dist (e • z) (y₂ 0 : UnitAddCircle) < δ₂}
    have hS_pi : S = Set.univ.pi (fun _ : Fin 1 ↦ T) := by
      ext z; simp only [S, T, Set.mem_inter_iff, mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_one]
    rw [hS_pi, MeasureTheory.volume_pi_pi, Fin.prod_univ_one]
  rw [Measure.real, hvol_torus, hvol_circle]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (volume_unitAddCircle_inter_int_le hd he hδ₁ hδ₂0 (y₁ 0) (y₂ 0))

/-- One-dimensional overlap inequality for `coprimeTargetSet`: for nonzero `d, e : ℤ`,
`0 ≤ δ₁ < 1 / 2`, `0 ≤ δ₂`, and arbitrary `a₁, a₂, b₁, b₂, y₁, y₂`,
`volume.real (coprimeTargetSet 1 1 a₁ b₁ y₁ (finOneVec d) δ₁ ∩`
`coprimeTargetSet 1 1 a₂ b₂ y₂ (finOneVec e) δ₂)` is at most
`4 * δ₁ * δ₂ + 2 * δ₁ * gcd(|d|, |e|) / |d|`. -/
theorem volume_coprimeTargetSet_one_one_inter_le {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0)
    (a₁ a₂ : Fin 1 → ℤ) (b₁ b₂ : ℕ) (y₁ y₂ : Fin 1 → ℝ)
    {δ₁ δ₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁ : δ₁ < 1 / 2) (hδ₂0 : 0 ≤ δ₂) :
    volume.real (coprimeTargetSet 1 1 a₁ b₁ y₁ (finOneVec d) δ₁ ∩
        coprimeTargetSet 1 1 a₂ b₂ y₂ (finOneVec e) δ₂) ≤
      4 * δ₁ * δ₂ + 2 * δ₁ * (Nat.gcd d.natAbs e.natAbs : ℝ) / (d.natAbs : ℝ) :=
  (measureReal_mono (Set.inter_subset_inter
    (coprimeTargetSet_subset_inhomLinearFormSet 1 1 a₁ b₁ y₁ (finOneVec d) δ₁)
    (coprimeTargetSet_subset_inhomLinearFormSet 1 1 a₂ b₂ y₂ (finOneVec e) δ₂))
    (ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
      (measure_mono (Set.inter_subset_left.trans
        (inhomLinearFormSet_subset_unitCube 1 1 y₁ (finOneVec d) δ₁))))).trans
    (volume_inhomLinearFormSet_one_one_inter_le hd he hδ₁0 hδ₁ hδ₂0 y₁ y₂)

end OneDimOverlap

/-! ### Section 7: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` membership witness for `coprimeTargetSet` on `Fin 2 × Fin 1 → ℝ`:
at `q = ![2, 0]`, `a = finOneVec 1`, `b = 1`, `y = 0`, `δ = 1 / 4`, the origin belongs to the
target set via `p = 0` since `gcd(2, 1) = 1`. -/
theorem zero_mem_coprimeTargetSet_fin_two_one :
    (0 : Fin 2 × Fin 1 → ℝ) ∈ coprimeTargetSet 2 1 (finOneVec 1) 1 0 ![2, 0] (1 / 4) := by
  refine ⟨by simp, 0, fun _ ↦ ?_, ?_⟩
  · simp only [realLinearForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      Int.cast_zero, sub_zero, abs_zero]; norm_num
  · rw [coprimeCoordCond_iff,
      show (fun j : Fin 1 ↦ ((1 : ℕ) : ℤ) * (0 : Fin 1 → ℤ) j + finOneVec 1 j) = finOneVec 1 by
        ext j; simp, vecGcd_finOneVec]; simp

/-- Negative `[Nontrivial]` membership witness for `coprimeTargetSet` on `Fin 2 × Fin 1 → ℝ`:
at `q = ![2, 0]`, `a = 0`, `b = 1`, `y = 0`, `δ = 1 / 4`, the origin is excluded because the only
integer `p 0` within `1 / 4` of `0` is `0`, and `gcd(2, 0) = 2 ≠ 1`. -/
theorem zero_notMem_coprimeTargetSet_fin_two_one :
    (0 : Fin 2 × Fin 1 → ℝ) ∉ coprimeTargetSet 2 1 0 1 0 ![2, 0] (1 / 4) := by
  rintro ⟨_, p, hp, hcop⟩
  have h0 := hp 0
  simp only [realLinearForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    zero_sub, sub_zero, abs_neg] at h0
  have hp0 : p 0 = 0 := by
    rcases abs_lt.mp (by exact_mod_cast (h0.trans (by norm_num : (1 / 4 : ℝ) < 1)) : |p 0| < 1)
      with ⟨_, _⟩; omega
  rw [coprimeCoordCond_iff] at hcop
  have hq : Int.vecGcd (![2, 0] : Fin 2 → ℤ) = 2 := Nat.dvd_antisymm
    (by simpa using Int.vecGcd_dvd_natAbs (![2, 0] : Fin 2 → ℤ) 0)
    (Int.dvd_vecGcd_iff.mpr fun i ↦ by fin_cases i <;> decide)
  have hbp : (fun j : Fin 1 ↦ ((1 : ℕ) : ℤ) * p j + (0 : Fin 1 → ℤ) j) = 0 := by
    ext j; fin_cases j; simp [hp0]
  rw [hq, hbp, Int.vecGcd_zero, Nat.gcd_zero_right] at hcop; omega

end Witnesses

end Papers.arxiv_2411_07932
