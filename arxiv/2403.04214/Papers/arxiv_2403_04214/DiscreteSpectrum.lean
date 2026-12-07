module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Wada, "Exponential decay property
   for eigenfunctions of quantum walks", arXiv:2403.04214 (v2),
   https://arxiv.org/abs/2403.04214. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04214.QuantumWalk
public import Papers.arxiv_2403_04214.SpectralMapping
public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic

import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Existence of Discrete Spectrum for Multi-Dimensional Quantum Walks with One Defect

Formalizes the existence of discrete spectrum for the multi-dimensional split-step quantum walk
with a single-site coin defect (`arXiv:2403.04214v2`, Section 3):

* Parameter domains `UnitShiftDomain` (`D`) and `DirUnitShiftDomain` (`D_l`), Pauli actions
  `sigma1`, `sigmaPlus`, `sigma3`, local defect coin `defectCoinFn`, and assumptions
  `IsCoinAssump`, `IsFFS2Assump`, `IsFFS3Assump` together with `siteSpinExpect`.
* Self-adjoint unitary reflection `walkCell_selfAdjoint_unitary_eq_two_proj_sub_one`, coisometry
  `coinCoiso`, `coinCoiso_adjoint_apply`, `coinCoiso_comp_adjoint`, and
  `coinReflection_coinCoiso_eq_coinOp` linking `walkOp` to `walkUnitary`.
* Absence of `±1` eigenvalues for `T = reducedOp (shiftOp d p q) (coinCoiso χ hχ)`
  (`notMem_pointSpectrum_reducedOp_one_and_neg_one`).
* Finite-rank compactness of `T - T₀`, essential-spectrum localization near `siteSpinExpect Φ p`,
  Rayleigh evaluation at `0` (`siteSpinExpect Ω p`), and minimax existence of discrete spectrum
  (`exists_discreteSpectrum_near_unperturbed`, `exists_discreteSpectrum_near_unperturbed_euclid`),
  proved unconditionally under standard Lean axioms.

## Source correspondence

Corresponds to `ExpdecayQW2.tex` (`arXiv:2403.04214v2`,
Section 3, lines 384–450): `D`, `D_l`, `\label{Ass:coin}`, `\label{Ass:FFS2}`, `a_\Omega`,
`a_\Phi`, `\label{Ass:FFS3}`, and `\label{Thm:FFS}`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace

namespace Papers.arxiv_2403_04214

section ParametersAndAssumptions

/-- Unit-circle shift parameter domain `D := {(p, q) | ∀ j, p j ^ 2 + ‖q j‖ ^ 2 = 1}`. -/
def UnitShiftDomain (d : ℕ) : Set ((Fin d → ℝ) × (Fin d → ℂ)) :=
  {pq | ∀ j : Fin d, pq.1 j ^ 2 + ‖pq.2 j‖ ^ 2 = 1}
/-- Definitional unfolding of `UnitShiftDomain`. -/
theorem unitShiftDomain_def (d : ℕ) : UnitShiftDomain d =
    {pq : (Fin d → ℝ) × (Fin d → ℂ) | ∀ j : Fin d, pq.1 j ^ 2 + ‖pq.2 j‖ ^ 2 = 1} := (rfl)
/-- Membership characterization for `UnitShiftDomain`. -/
@[simp, grind =] theorem mem_unitShiftDomain_iff {d : ℕ} {pq : (Fin d → ℝ) × (Fin d → ℂ)} :
    pq ∈ UnitShiftDomain d ↔ ∀ j : Fin d, pq.1 j ^ 2 + ‖pq.2 j‖ ^ 2 = 1 := Iff.rfl

/-- Directional nondegenerate shift domain `D_l := {(p, q) ∈ D | p l ≠ 0 ∧ q l ≠ 0}`. -/
def DirUnitShiftDomain (d : ℕ) (l : Fin d) : Set ((Fin d → ℝ) × (Fin d → ℂ)) :=
  {pq ∈ UnitShiftDomain d | pq.1 l ≠ 0 ∧ pq.2 l ≠ 0}
/-- Definitional unfolding of `DirUnitShiftDomain`. -/
theorem dirUnitShiftDomain_def (d : ℕ) (l : Fin d) : DirUnitShiftDomain d l =
    {pq : (Fin d → ℝ) × (Fin d → ℂ) | pq ∈ UnitShiftDomain d ∧ pq.1 l ≠ 0 ∧ pq.2 l ≠ 0} := (rfl)
/-- Membership characterization for `DirUnitShiftDomain`. -/
@[simp, grind =] theorem mem_dirUnitShiftDomain_iff {d : ℕ} {l : Fin d}
    {pq : (Fin d → ℝ) × (Fin d → ℂ)} :
    pq ∈ DirUnitShiftDomain d l ↔ pq ∈ UnitShiftDomain d ∧ pq.1 l ≠ 0 ∧ pq.2 l ≠ 0 := Iff.rfl
/-- Any element of `DirUnitShiftDomain d l` lies in `UnitShiftDomain d`. -/
theorem mem_unitShiftDomain_of_mem_dirUnitShiftDomain {d : ℕ} {l : Fin d}
    {pq : (Fin d → ℝ) × (Fin d → ℂ)} (hpq : pq ∈ DirUnitShiftDomain d l) :
    pq ∈ UnitShiftDomain d := hpq.1

/-- First Pauli matrix action `σ₁ ![v₀, v₁] = ![v₁, v₀]` on `ℂ²`. -/
def sigma1 (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![v 1, v 0]
/-- Definitional unfolding of `sigma1`. -/
theorem sigma1_def : sigma1 = fun v : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![v 1, v 0] := (rfl)
/-- Coordinate evaluation of `sigma1`. -/
@[simp, grind =] theorem sigma1_apply (v : EuclideanSpace ℂ (Fin 2)) (a : Fin 2) :
    sigma1 v a = if a = 0 then v 1 else v 0 := by fin_cases a <;> rfl

/-- Raising Pauli matrix action `σ₊ ![v₀, v₁] = ![v₁, 0]` on `ℂ²`. -/
def sigmaPlus (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![v 1, 0]
/-- Definitional unfolding of `sigmaPlus`. -/
theorem sigmaPlus_def : sigmaPlus = fun v : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![v 1, 0] :=
  (rfl)
/-- Coordinate evaluation of `sigmaPlus`. -/
@[simp, grind =] theorem sigmaPlus_apply (v : EuclideanSpace ℂ (Fin 2)) (a : Fin 2) :
    sigmaPlus v a = if a = 0 then v 1 else 0 := by fin_cases a <;> rfl

/-- Third Pauli matrix action `σ₃ ![v₀, v₁] = ![v₀, -v₁]` on `ℂ²`. -/
def sigma3 (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![v 0, -v 1]
/-- Definitional unfolding of `sigma3`. -/
theorem sigma3_def : sigma3 = fun v : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![v 0, -v 1] := (rfl)
/-- Coordinate evaluation of `sigma3`. -/
@[simp, grind =] theorem sigma3_apply (v : EuclideanSpace ℂ (Fin 2)) (a : Fin 2) :
    sigma3 v a = if a = 0 then v 0 else -v 1 := by fin_cases a <;> rfl

/-- Inner product formula `⟪u, sigmaPlus v⟫_ℂ = star (u 0) * v 1`. -/
theorem inner_sigmaPlus_eq (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, sigmaPlus v⟫_ℂ = star (u 0) * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, starRingEnd_apply]; simp [mul_comm]

/-- Inner product formula `⟪u, sigma3 u⟫_ℂ = (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 : ℝ)`. -/
theorem inner_sigma3_eq (u : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, sigma3 u⟫_ℂ = ((‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
    show sigma3 u 0 = u 0 from rfl, show sigma3 u 1 = -u 1 from rfl, neg_mul]
  have hsq (a : Fin 2) : u a * (starRingEnd ℂ) (u a) = ((‖u a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hsq 0, hsq 1, Complex.ofReal_sub]; ring

/-- Single-site defect coin assignment: `C₀` at the origin `0`, and `C₁` away from `0`. -/
def defectCoinFn {d : ℕ} (C₀ C₁ : WalkCell d →L[ℂ] WalkCell d) (x : Fin d → ℤ) :
    WalkCell d →L[ℂ] WalkCell d := if x = 0 then C₀ else C₁
/-- Definitional unfolding of `defectCoinFn`. -/
theorem defectCoinFn_def {d : ℕ} (C₀ C₁ : WalkCell d →L[ℂ] WalkCell d) :
    defectCoinFn C₀ C₁ = fun x : Fin d → ℤ ↦ if x = 0 then C₀ else C₁ := (rfl)
/-- Pointwise value of `defectCoinFn`. -/
@[simp, grind =] theorem defectCoinFn_apply {d : ℕ} (C₀ C₁ : WalkCell d →L[ℂ] WalkCell d)
    (x : Fin d → ℤ) : defectCoinFn C₀ C₁ x = if x = 0 then C₀ else C₁ := (rfl)
/-- Value of `defectCoinFn` at the origin. -/
theorem defectCoinFn_zero {d : ℕ} (C₀ C₁ : WalkCell d →L[ℂ] WalkCell d) :
    defectCoinFn C₀ C₁ 0 = C₀ := by simp
/-- Value of `defectCoinFn` away from the origin. -/
theorem defectCoinFn_of_ne_zero {d : ℕ} (C₀ C₁ : WalkCell d →L[ℂ] WalkCell d)
    {x : Fin d → ℤ} (hx : x ≠ 0) : defectCoinFn C₀ C₁ x = C₁ := by simp [hx]

/-- Coin assumption `\label{Ass:coin}`: `C₀` and `C₁` are self-adjoint unitary operators on
`WalkCell d` each having `1` as a simple eigenvalue. -/
def IsCoinAssump {d : ℕ} (C₀ C₁ : WalkCell d →L[ℂ] WalkCell d) : Prop :=
  C₀ ∈ unitary (WalkCell d →L[ℂ] WalkCell d) ∧ IsSelfAdjoint C₀ ∧
    Module.finrank ℂ (C₀ - 1).ker = 1 ∧
  C₁ ∈ unitary (WalkCell d →L[ℂ] WalkCell d) ∧ IsSelfAdjoint C₁ ∧
    Module.finrank ℂ (C₁ - 1).ker = 1
/-- Definitional unfolding of `IsCoinAssump`. -/
theorem isCoinAssump_def {d : ℕ} (C₀ C₁ : WalkCell d →L[ℂ] WalkCell d) : IsCoinAssump C₀ C₁ ↔
    C₀ ∈ unitary (WalkCell d →L[ℂ] WalkCell d) ∧ IsSelfAdjoint C₀ ∧
      Module.finrank ℂ (C₀ - 1).ker = 1 ∧
    C₁ ∈ unitary (WalkCell d →L[ℂ] WalkCell d) ∧ IsSelfAdjoint C₁ ∧
      Module.finrank ℂ (C₁ - 1).ker = 1 := Iff.rfl
/-- Characterization of `IsCoinAssump`. -/
@[simp, grind =] theorem isCoinAssump_iff {d : ℕ} {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d} :
    IsCoinAssump C₀ C₁ ↔
      C₀ ∈ unitary (WalkCell d →L[ℂ] WalkCell d) ∧ IsSelfAdjoint C₀ ∧
        Module.finrank ℂ (C₀ - 1).ker = 1 ∧
      C₁ ∈ unitary (WalkCell d →L[ℂ] WalkCell d) ∧ IsSelfAdjoint C₁ ∧
        Module.finrank ℂ (C₁ - 1).ker = 1 := Iff.rfl

/-- Under `IsCoinAssump`, `defectCoinFn` takes values of operator norm at most `1`. -/
theorem defectCoinFn_norm_le_one {d : ℕ} {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d}
    (hcoin : IsCoinAssump C₀ C₁) (x : Fin d → ℤ) : ‖defectCoinFn C₀ C₁ x‖ ≤ 1 := by
  have hnorm_of_u {K : WalkCell d →L[ℂ] WalkCell d}
      (hK : K ∈ unitary (WalkCell d →L[ℂ] WalkCell d)) : ‖K‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v ↦ by rw [norm_map_of_mem_unitary hK, one_mul]
  rw [defectCoinFn_apply]; split_ifs; exacts [hnorm_of_u hcoin.1, hnorm_of_u hcoin.2.2.2.1]

/-- Any operator whose `1`-eigenspace has dimension `1` admits a unit `1`-eigenvector. -/
theorem exists_unit_ker_one_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {K : E →L[ℂ] E} (hdim : Module.finrank ℂ (K - 1).ker = 1) :
    ∃ v : E, v ∈ (K - 1).ker ∧ ‖v‖ = 1 := by
  have hne : (K - (1 : E →L[ℂ] E)).ker ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hdim; exact one_ne_zero hdim.symm
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hu_pos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, (K - 1).ker.smul_mem _ hu_mem, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
    inv_mul_cancel₀ hu_pos.ne']

/-- Non-orthogonality coin assumption `\label{Ass:FFS2}` relative to direction `l`. -/
def IsFFS2Assump {d : ℕ} (Φ Ω : WalkCell d) (l : Fin d) : Prop :=
  (∀ j : Fin d, Φ j 0 * Ω j 1 + Φ j 1 * Ω j 0 ≠ 0) ∧ ⟪Φ l, sigmaPlus (Ω l)⟫_ℂ ≠ 0
/-- Definitional unfolding of `IsFFS2Assump`. -/
theorem isFFS2Assump_def {d : ℕ} (Φ Ω : WalkCell d) (l : Fin d) : IsFFS2Assump Φ Ω l ↔
    (∀ j : Fin d, Φ j 0 * Ω j 1 + Φ j 1 * Ω j 0 ≠ 0) ∧ ⟪Φ l, sigmaPlus (Ω l)⟫_ℂ ≠ 0 := Iff.rfl
/-- Characterization of `IsFFS2Assump`. -/
@[simp, grind =] theorem isFFS2Assump_iff {d : ℕ} {Φ Ω : WalkCell d} {l : Fin d} :
    IsFFS2Assump Φ Ω l ↔
      (∀ j : Fin d, Φ j 0 * Ω j 1 + Φ j 1 * Ω j 0 ≠ 0) ∧ ⟪Φ l, sigmaPlus (Ω l)⟫_ℂ ≠ 0 := Iff.rfl
/-- From `IsFFS2Assump Φ Ω l`, both `Φ l 0` and `Ω l 1` are nonzero. -/
theorem phi_zero_ne_zero_and_omega_one_ne_zero_of_isFFS2Assump {d : ℕ} {Φ Ω : WalkCell d}
    {l : Fin d} (hffs2 : IsFFS2Assump Φ Ω l) : Φ l 0 ≠ 0 ∧ Ω l 1 ≠ 0 := by
  have hne : star (Φ l 0) * Ω l 1 ≠ 0 := by simpa only [inner_sigmaPlus_eq] using hffs2.2
  exact ⟨star_ne_zero.mp (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩

/-- Site spin expectation `a_v(p) := ∑ j, p j * Re ⟪v j, σ₃ v j⟫_ℂ`. -/
def siteSpinExpect {d : ℕ} (v : WalkCell d) (p : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, p j * (⟪v j, sigma3 (v j)⟫_ℂ).re
/-- Definitional unfolding of `siteSpinExpect`. -/
theorem siteSpinExpect_def {d : ℕ} (v : WalkCell d) (p : Fin d → ℝ) :
    siteSpinExpect v p = ∑ j : Fin d, p j * (⟪v j, sigma3 (v j)⟫_ℂ).re := (rfl)
/-- Coordinate norm-squared formula for `siteSpinExpect`. -/
theorem siteSpinExpect_eq_sum_norm_sq {d : ℕ} (v : WalkCell d) (p : Fin d → ℝ) :
    siteSpinExpect v p = ∑ j : Fin d, p j * (‖v j 0‖ ^ 2 - ‖v j 1‖ ^ 2) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [inner_sigma3_eq, Complex.ofReal_re]

/-- Assumption `\label{Ass:FFS3}`: at some sign vector `p₀ ∈ {-1, 1}ᵈ`, `a_Ω(p₀) ≠ a_Φ(p₀)`. -/
def IsFFS3Assump {d : ℕ} (Φ Ω : WalkCell d) (p₀ : Fin d → ℝ) : Prop :=
  (∀ j : Fin d, p₀ j = 1 ∨ p₀ j = -1) ∧ siteSpinExpect Ω p₀ ≠ siteSpinExpect Φ p₀
/-- Definitional unfolding of `IsFFS3Assump`. -/
theorem isFFS3Assump_def {d : ℕ} (Φ Ω : WalkCell d) (p₀ : Fin d → ℝ) : IsFFS3Assump Φ Ω p₀ ↔
    (∀ j : Fin d, p₀ j = 1 ∨ p₀ j = -1) ∧ siteSpinExpect Ω p₀ ≠ siteSpinExpect Φ p₀ := Iff.rfl
/-- Characterization of `IsFFS3Assump`. -/
@[simp, grind =] theorem isFFS3Assump_iff {d : ℕ} {Φ Ω : WalkCell d} {p₀ : Fin d → ℝ} :
    IsFFS3Assump Φ Ω p₀ ↔
      (∀ j : Fin d, p₀ j = 1 ∨ p₀ j = -1) ∧ siteSpinExpect Ω p₀ ≠ siteSpinExpect Φ p₀ := Iff.rfl

end ParametersAndAssumptions

section CoinReflectionAndCoisometry

/-- Any self-adjoint unitary operator `K` on `WalkCell d` with simple `1`-eigenspace
`ℂ • v` (`‖v‖ = 1`) equals `2 |v⟩⟨v| - 1`. -/
theorem walkCell_selfAdjoint_unitary_eq_two_proj_sub_one {d : ℕ}
    {K : WalkCell d →L[ℂ] WalkCell d} (hK_u : K ∈ unitary (WalkCell d →L[ℂ] WalkCell d))
    (hK_sa : IsSelfAdjoint K) (hK_dim : Module.finrank ℂ (K - 1).ker = 1)
    {v : WalkCell d} (hv_ker : v ∈ (K - 1).ker) (hv_norm : ‖v‖ = 1) (u : WalkCell d) :
    K u = (2 : ℂ) • (⟪v, u⟫_ℂ • v) - u := by
  have hKK : K * K = 1 := by have h := (Unitary.mem_iff.mp hK_u).1; rwa [hK_sa.star_eq] at h
  have hKv : K v = v := sub_eq_zero.mp (by simpa [_root_.sub_apply] using hv_ker)
  let P : WalkCell d →L[ℂ] WalkCell d := (1 / 2 : ℂ) • (K + 1)
  have hP_sa : IsSelfAdjoint P := by
    rw [isSelfAdjoint_iff, star_smul, star_add, hK_sa.star_eq, star_one,
      show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]
  have hP_apply (x : WalkCell d) : P x = (1 / 2 : ℂ) • (K x + x) := by simp [P]
  have hPv : P v = v := by rw [hP_apply, hKv, ← two_smul ℂ v, smul_smul]; norm_num
  have hPu_mem : P u ∈ (K - 1).ker := by
    change (K - (1 : WalkCell d →L[ℂ] WalkCell d)) (P u) = 0
    rw [_root_.sub_apply, one_apply_eq_self, hP_apply, map_smul, map_add,
      show K (K u) = u from congrArg (fun M : WalkCell d →L[ℂ] WalkCell d ↦ M u) hKK,
      add_comm u, sub_self]
  have hv_ne : (⟨v, hv_ker⟩ : (K - (1 : WalkCell d →L[ℂ] WalkCell d)).ker) ≠ 0 := fun h ↦ by
    have hv0 : v = 0 := congrArg Subtype.val h; rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
  have hspan_top : Submodule.span ℂ ({⟨v, hv_ker⟩} : Set (K - 1).ker) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv_ne, hK_dim])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((hspan_top ▸ Submodule.mem_top : (⟨P u, hPu_mem⟩ : (K - 1).ker) ∈ _))
  have hPu_eq : P u = c • v := congrArg Subtype.val hc.symm
  have hc_val : c = ⟪v, u⟫_ℂ := by
    have hinner : ⟪v, P u⟫_ℂ = ⟪v, c • v⟫_ℂ := congrArg (⟪v, ·⟫_ℂ) hPu_eq
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm] at hinner
    simp only [Complex.coe_algebraMap, one_pow, Complex.ofReal_one, mul_one] at hinner
    rw [← hinner, ← hP_sa.adjoint_eq, adjoint_inner_right, hPv]
  rw [show K u = (2 : ℂ) • P u - u by rw [hP_apply, smul_smul]; norm_num, hPu_eq, hc_val]

/-- Defect state field `χ(0) = Ω`, `χ(x) = Φ` (`x ≠ 0`). -/
def defectChi {d : ℕ} (Φ Ω : WalkCell d) (x : Fin d → ℤ) : WalkCell d := if x = 0 then Ω else Φ
/-- Definitional unfolding of `defectChi`. -/
theorem defectChi_def {d : ℕ} (Φ Ω : WalkCell d) :
    defectChi Φ Ω = fun x : Fin d → ℤ ↦ if x = 0 then Ω else Φ := (rfl)
/-- Pointwise evaluation of `defectChi`. -/
@[simp, grind =] theorem defectChi_apply {d : ℕ} (Φ Ω : WalkCell d) (x : Fin d → ℤ) :
    defectChi Φ Ω x = if x = 0 then Ω else Φ := (rfl)
/-- `defectChi Φ Ω x` has norm `1` everywhere when `‖Φ‖ = 1` and `‖Ω‖ = 1`. -/
theorem defectChi_norm_eq_one {d : ℕ} {Φ Ω : WalkCell d} (hΦ : ‖Φ‖ = 1) (hΩ : ‖Ω‖ = 1)
    (x : Fin d → ℤ) : ‖defectChi Φ Ω x‖ = 1 := by rw [defectChi_apply]; split_ifs <;> assumption

private lemma coinCoiso_coord_sq_le {d : ℕ} (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1)
    (u : WalkHilbert d) (x : Fin d → ℤ) : ‖⟪χ x, u x⟫_ℂ‖ ^ 2 ≤ ‖u x‖ ^ 2 := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (χ x) (u x)
  rw [hχ x, one_mul] at hcs; exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

private lemma coinCoiso_memℓp {d : ℕ} (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1)
    (u : WalkHilbert d) : (fun x : Fin d → ℤ ↦ ⟪χ x, u x⟫_ℂ) ∈ lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  (mem_scalarLatticeHilbert_iff _).mpr <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (coinCoiso_coord_sq_le χ hχ u) (walkHilbert_summable_norm_sq u)

/-- Coisometry `d_χ : WalkHilbert d →L[ℂ] ScalarLatticeHilbert d` sending `u` to
`x ↦ ⟪χ x, u x⟫_ℂ`. -/
def coinCoiso {d : ℕ} (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1) :
    WalkHilbert d →L[ℂ] ScalarLatticeHilbert d :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x ↦ ⟪χ x, u x⟫_ℂ, coinCoiso_memℓp χ hχ u⟩
      map_add' := fun u v ↦ by ext x; change ⟪χ x, u x + v x⟫_ℂ = _; rw [inner_add_right]; rfl
      map_smul' := fun c u ↦ by ext x; change ⟪χ x, c • u x⟫_ℂ = _; rw [inner_smul_right]; rfl }
    1 fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        scalarLatticeHilbert_norm_sq, walkHilbert_norm_sq]
      exact ((mem_scalarLatticeHilbert_iff _).mp (coinCoiso_memℓp χ hχ u)).tsum_le_tsum
        (coinCoiso_coord_sq_le χ hχ u) (walkHilbert_summable_norm_sq u)

/-- Pointwise evaluation of `coinCoiso`. -/
@[simp, grind =] theorem coinCoiso_apply {d : ℕ} (χ : (Fin d → ℤ) → WalkCell d)
    (hχ : ∀ x, ‖χ x‖ = 1) (u : WalkHilbert d) (x : Fin d → ℤ) :
    coinCoiso χ hχ u x = ⟪χ x, u x⟫_ℂ := (rfl)
/-- Operator norm bound `‖coinCoiso χ hχ‖ ≤ 1`. -/
theorem coinCoiso_norm_le_one {d : ℕ} (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1) :
    ‖coinCoiso χ hχ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise action of `adjoint (coinCoiso χ hχ)`: `(d_χ^* w) x = w x • χ x`. -/
theorem coinCoiso_adjoint_apply {d : ℕ} (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1)
    (w : ScalarLatticeHilbert d) (x : Fin d → ℤ) :
    (adjoint (coinCoiso χ hχ) w) x = w x • χ x := by
  have hmem : (fun y : Fin d → ℤ ↦ w y • χ y) ∈ lp (fun _ : Fin d → ℤ ↦ WalkCell d) 2 :=
    (mem_walkHilbert_iff _).mpr <|
      (scalarLatticeHilbert_summable_norm_sq w).congr fun y ↦ by rw [norm_smul, hχ y, mul_one]
  suffices adjoint (coinCoiso χ hχ) w = (⟨fun y ↦ w y • χ y, hmem⟩ : WalkHilbert d) by rw [this]
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun y ↦ ?_
  change ⟪⟪χ y, u y⟫_ℂ, (w y : ℂ)⟫_ℂ = ⟪u y, (w y : ℂ) • χ y⟫_ℂ
  rw [RCLike.inner_apply, inner_conj_symm, inner_smul_right, mul_comm]

/-- `coinCoiso χ hχ` is a coisometry: `(coinCoiso χ hχ).comp (adjoint (coinCoiso χ hχ)) = 1`. -/
theorem coinCoiso_comp_adjoint {d : ℕ} (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1) :
    (coinCoiso χ hχ).comp (adjoint (coinCoiso χ hχ)) = 1 := by
  ext w x
  rw [comp_apply, coinCoiso_apply, coinCoiso_adjoint_apply, one_apply_eq_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hχ x]; simp

/-- Reflection identity: `coinReflection (coinCoiso χ hχ) = coinOp (defectCoinFn C₀ C₁) ...`. -/
theorem coinReflection_coinCoiso_eq_coinOp {d : ℕ}
    {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d} (hcoin : IsCoinAssump C₀ C₁)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1) (hΦ_ker : Φ ∈ (C₁ - 1).ker)
    (hΩ_unit : ‖Ω‖ = 1) (hΩ_ker : Ω ∈ (C₀ - 1).ker)
    (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    coinReflection (coinCoiso χ hχ) =
      coinOp (defectCoinFn C₀ C₁) (defectCoinFn_norm_le_one hcoin) := by
  ext u x j a; rw [coinReflection_apply, coinOp_apply]
  refine congrArg (fun v : WalkCell d ↦ v j a) ?_
  have hsub : ((2 : ℂ) • adjoint (coinCoiso χ hχ) (coinCoiso χ hχ u) - u) x =
      (2 : ℂ) • (⟪χ x, u x⟫_ℂ • χ x) - u x := by
    change (2 : ℂ) • (adjoint (coinCoiso χ hχ) (coinCoiso χ hχ u) x) - u x = _
    rw [coinCoiso_adjoint_apply, coinCoiso_apply]
  rw [hsub, defectCoinFn_apply]; by_cases hx : x = 0
  · simp only [hx, ↓reduceIte, hχ0]
    exact (walkCell_selfAdjoint_unitary_eq_two_proj_sub_one hcoin.1 hcoin.2.1 hcoin.2.2.1
      hΩ_ker hΩ_unit (u 0)).symm
  · simp only [hx, ↓reduceIte, hχne x hx]
    exact (walkCell_selfAdjoint_unitary_eq_two_proj_sub_one hcoin.2.2.2.1 hcoin.2.2.2.2.1
      hcoin.2.2.2.2.2 hΦ_ker hΦ_unit (u x)).symm

/-- Quantum walk evolution with defect coin equals `walkUnitary (shiftOp d p q) (coinCoiso χ hχ)`.
-/
theorem walkOp_defectCoin_eq_walkUnitary {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d} (hcoin : IsCoinAssump C₀ C₁)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1) (hΦ_ker : Φ ∈ (C₁ - 1).ker)
    (hΩ_unit : ‖Ω‖ = 1) (hΩ_ker : Ω ∈ (C₀ - 1).ker)
    (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    walkOp (shiftOp d p q) (coinOp (defectCoinFn C₀ C₁) (defectCoinFn_norm_le_one hcoin)) =
      walkUnitary (shiftOp d p q) (coinCoiso χ hχ) := by
  rw [walkOp_def, walkUnitary_def,
    coinReflection_coinCoiso_eq_coinOp hcoin hΦ_unit hΦ_ker hΩ_unit hΩ_ker χ hχ hχ0 hχne]

end CoinReflectionAndCoisometry

section AbsenceOfPlusMinusOne

/-- If `w` is an eigenvector of `reducedOp (shiftOp d p q) (coinCoiso χ hχ)` with eigenvalue
`σ ∈ {-1, 1}`, then `adjoint (coinCoiso χ hχ) w` is a `σ`-eigenvector of `shiftOp d p q`. -/
theorem shiftOp_adjoint_coinCoiso_eq {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    (hpq : (p, q) ∈ UnitShiftDomain d) (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ScalarLatticeHilbert d}
    (hw : reducedOp (shiftOp d p q) (coinCoiso χ hχ) w = (σ : ℂ) • w) :
    shiftOp d p q (adjoint (coinCoiso χ hχ) w) = (σ : ℂ) • adjoint (coinCoiso χ hχ) w := by
  let D := coinCoiso χ hχ; let S := shiftOp d p q; let v := adjoint D w
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hv_norm : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_pow]
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] using
      calc ⟪v, v⟫_ℂ = ⟪D (adjoint D w), w⟫_ℂ := adjoint_inner_right D (adjoint D w) w
        _ = ⟪w, w⟫_ℂ := by rw [show D (adjoint D w) = w from
          congrArg (fun M ↦ M w) (coinCoiso_comp_adjoint χ hχ)]
  have hSv_norm : ‖S v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_map_of_mem_unitary (shiftOp_mem_unitary d p q hpq) v, hv_norm]
  have hinner : ⟪S v, (σ : ℂ) • v⟫_ℂ = ((σ ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    have hred : ⟪v, S v⟫_ℂ = ⟪w, reducedOp S D w⟫_ℂ := by
      rw [reducedOp_apply]; exact adjoint_inner_left D (S v) w
    have hSv_v : ⟪S v, v⟫_ℂ = ⟪v, S v⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (shiftOp_isSelfAdjoint d p q) v v
    rw [inner_smul_right, hSv_v, hred, hw, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap]; push_cast; ring
  have hdiff_sq : ‖S v - (σ : ℂ) • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ) (S v) ((σ : ℂ) • v), RCLike.re_eq_complex_re, hSv_norm, hinner,
      Complex.ofReal_re, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      hv_norm, hσ_sq]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

private lemma reducedOp_eq_smul_coord_eqs {d : ℕ} {p : Fin d → ℝ} {q : Fin d → ℂ}
    {χ : (Fin d → ℤ) → WalkCell d} {hχ : ∀ x, ‖χ x‖ = 1} {σ : ℝ} {w : ScalarLatticeHilbert d}
    (hS : shiftOp d p q (adjoint (coinCoiso χ hχ) w) = (σ : ℂ) • adjoint (coinCoiso χ hχ) w)
    (x : Fin d → ℤ) (j : Fin d) :
    (q j * χ (x + unitBasisVec d j) j 1 * w (x + unitBasisVec d j) =
        ((σ : ℂ) - (p j : ℂ)) * χ x j 0 * w x) ∧
      (star (q j) * χ (x - unitBasisVec d j) j 0 * w (x - unitBasisVec d j) =
        ((σ : ℂ) + (p j : ℂ)) * χ x j 1 * w x) := by
  let v := adjoint (coinCoiso χ hχ) w
  have hv (y : Fin d → ℤ) (a : Fin 2) : v y j a = w y * χ y j a := by
    change ((adjoint (coinCoiso χ hχ) w) y) j a = _; rw [coinCoiso_adjoint_apply]; rfl
  have h0 := congrArg (fun u : WalkHilbert d ↦ u x j 0) hS
  have h1 := congrArg (fun u : WalkHilbert d ↦ u x j 1) hS
  change shiftOp d p q v x j 0 = (σ : ℂ) * v x j 0 at h0
  change shiftOp d p q v x j 1 = (σ : ℂ) * v x j 1 at h1
  rw [shiftOp_apply_zero, hv x 0, hv (x + unitBasisVec d j) 1] at h0
  rw [shiftOp_apply_one, hv x 1, hv (x - unitBasisVec d j) 0] at h1
  exact ⟨by linear_combination h0, by linear_combination h1⟩

private lemma eq_zero_of_doubly_inf_geom_lp {d : ℕ} (w : ScalarLatticeHilbert d)
    (e : Fin d → ℤ) (he : e ≠ 0) (x : Fin d → ℤ) {r : ℂ} (hr0 : r ≠ 0)
    (hstep : ∀ n : ℤ, w (x + (n + 1) • e) = r * w (x + n • e)) : w x = 0 := by
  have hinj : Function.Injective (fun n : ℤ ↦ x + n • e) := fun m n hmn ↦ by
    by_contra hne; obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    have hj' := congrArg (fun v : Fin d → ℤ ↦ v j)
      (show (m - n) • e = 0 by rw [sub_smul, add_left_cancel hmn, sub_self])
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      sub_ne_zero.mpr hne, false_or] at hj'; exact hj hj'
  have hsum := (scalarLatticeHilbert_summable_norm_sq w).comp_injective hinj
  have hlim {f : ℕ → ℤ} (hf_inj : Function.Injective f) {s : ℂ} (hs : 1 ≤ ‖s‖)
      (hpow : ∀ k : ℕ, w (x + f k • e) = s ^ k * w x) : w x = 0 := by
    have hle_lim : ‖w x‖ ^ 2 ≤ 0 := by
      refine ge_of_tendsto (hsum.comp_injective hf_inj).tendsto_atTop_zero
        (Eventually.of_forall fun k ↦ ?_); dsimp only [Function.comp_apply]
      have hk : ‖w x‖ ≤ ‖s‖ ^ k * ‖w x‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hs) (norm_nonneg (w x))
      rw [hpow k, norm_mul, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hk 2
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle_lim (sq_nonneg _)))
  by_cases hr_ge : 1 ≤ ‖r‖
  · exact hlim Nat.cast_injective hr_ge fun k ↦ by
      induction k with
      | zero => simp | succ k ih => rw [Nat.cast_succ, hstep (k : ℤ), ih, pow_succ']; ring
  · refine hlim (fun _ _ hmn ↦ Nat.cast_injective (neg_inj.mp hmn))
      (by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hr0)).mpr (lt_of_not_ge hr_ge).le)
      fun k ↦ ?_
    induction k with
    | zero => simp
    | succ k ih =>
      have h' := congrArg (r⁻¹ * ·) (hstep (-(k + 1 : ℤ)))
      rw [show -(k + 1 : ℤ) + 1 = -(k : ℤ) by ring, ih] at h'
      rw [← mul_assoc r⁻¹ r, inv_mul_cancel₀ hr0, one_mul] at h'
      rw [Nat.cast_succ, show -((k : ℤ) + 1) = -(k + 1 : ℤ) from rfl, ← h', pow_succ']; ring

private lemma eq_zero_of_reducedOp_eq_pm_one {d : ℕ} (hd : 2 ≤ d)
    {p : Fin d → ℝ} {q : Fin d → ℂ} {l : Fin d} (hpq : (p, q) ∈ DirUnitShiftDomain d l)
    {Φ Ω : WalkCell d} (hffs2 : IsFFS2Assump Φ Ω l)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ScalarLatticeHilbert d}
    (hw : reducedOp (shiftOp d p q) (coinCoiso χ hχ) w = (σ : ℂ) • w) : w = 0 := by
  let e := unitBasisVec d
  have heq := shiftOp_adjoint_coinCoiso_eq p q (mem_unitShiftDomain_of_mem_dirUnitShiftDomain hpq)
    χ hχ hσ hw
  obtain ⟨hΦ0, hΩ1⟩ := phi_zero_ne_zero_and_omega_one_ne_zero_of_isFFS2Assump hffs2
  have hql : q l ≠ 0 := hpq.2.2
  have hpl_abs : |p l| < 1 := abs_lt.mpr <| by
    have h1 := hpq.1 l; have hq_pos : 0 < ‖q l‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hql)
    constructor <;> nlinarith
  have hσ_sub_pl : (σ : ℂ) - (p l : ℂ) ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hr
    rcases hσ with rfl | rfl <;> linarith [abs_lt.mp hpl_abs]
  have hnot_line {x : Fin d → ℤ} (hx : x ∉ Set.range (fun n : ℤ ↦ n • e l)) : w x = 0 := by
    have hne_zero (n : ℤ) : x + n • e l ≠ 0 := fun h0 ↦ hx ⟨-n, by
      dsimp only; rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
    have heq_line (n : ℤ) :
        q l * Φ l 1 * w (x + (n + 1) • e l) = ((σ : ℂ) - (p l : ℂ)) * Φ l 0 * w (x + n • e l) := by
      have hcoord := (reducedOp_eq_smul_coord_eqs (hχ := hχ) heq (x + n • e l) l).1
      rw [show x + n • e l + e l = x + (n + 1) • e l by rw [add_assoc, add_smul, one_smul],
        hχne _ (hne_zero n), hχne _ (hne_zero (n + 1))] at hcoord; exact hcoord
    by_cases hΦ1 : Φ l 1 = 0
    · have h0 := heq_line 0; rw [hΦ1, mul_zero, zero_mul, zero_smul, add_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hσ_sub_pl hΦ0)
    · have hden : q l * Φ l 1 ≠ 0 := mul_ne_zero hql hΦ1
      refine eq_zero_of_doubly_inf_geom_lp w (e l) (unitBasisVec_ne_zero d l) x
        (div_ne_zero (mul_ne_zero hσ_sub_pl hΦ0) hden) fun n ↦ ?_
      rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm (w _)]; exact heq_line n
  obtain ⟨j, hjl⟩ : ∃ j : Fin d, j ≠ l := by
    by_cases hl : l = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hl, Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hl⟩
  have hnot_off (n s : ℤ) (hs : s ≠ 0) : w (n • e l + s • e j) = 0 := hnot_line fun ⟨m, hm⟩ ↦
    hs <| by simpa [e, hjl] using (congrArg (fun v : Fin d → ℤ ↦ v j) hm).symm
  have heq0 := reducedOp_eq_smul_coord_eqs (hχ := hχ) heq 0 j
  have heq_neg := reducedOp_eq_smul_coord_eqs (hχ := hχ) heq (-e l) j
  rw [zero_add, zero_sub, show w (e j) = 0 from by simpa using hnot_off 0 1 one_ne_zero,
    show w (-e j) = 0 from by simpa using hnot_off 0 (-1) (by omega),
    mul_zero, mul_zero, hχ0] at heq0
  rw [show w (-e l + e j) = 0 from by simpa [neg_smul] using hnot_off (-1) 1 one_ne_zero,
    show w (-e l - e j) = 0 from by
      simpa [neg_smul, sub_eq_add_neg] using hnot_off (-1) (-1) (by omega),
    mul_zero, mul_zero, hχne (-e l) (neg_ne_zero.mpr (unitBasisVec_ne_zero d l))] at heq_neg
  have hw0_or_neg : w 0 = 0 ∨ w (-e l) = 0 := by
    by_contra hboth; push Not at hboth
    have hsum_ne : ((σ : ℂ) - (p j : ℂ)) + ((σ : ℂ) + (p j : ℂ)) ≠ 0 := by
      rw [show ((σ : ℂ) - (p j : ℂ)) + ((σ : ℂ) + (p j : ℂ)) = 2 * (σ : ℂ) by ring]
      rcases hσ with rfl | rfl <;> norm_num
    have hΩ0' := (mul_eq_zero.mp heq0.1.symm).resolve_right hboth.1
    have hΩ1' := (mul_eq_zero.mp heq0.2.symm).resolve_right hboth.1
    have hΦ0' := (mul_eq_zero.mp heq_neg.1.symm).resolve_right hboth.2
    have hΦ1' := (mul_eq_zero.mp heq_neg.2.symm).resolve_right hboth.2
    refine hffs2.1 j ?_; by_cases hsub0 : (σ : ℂ) - (p j : ℂ) = 0
    · have hadd0 : (σ : ℂ) + (p j : ℂ) ≠ 0 := fun hadd ↦ hsum_ne (by rw [hsub0, hadd, zero_add])
      rw [(mul_eq_zero.mp hΩ1').resolve_left hadd0, (mul_eq_zero.mp hΦ1').resolve_left hadd0,
        mul_zero, zero_mul, add_zero]
    · rw [(mul_eq_zero.mp hΩ0').resolve_left hsub0, (mul_eq_zero.mp hΦ0').resolve_left hsub0,
        zero_mul, mul_zero, add_zero]
  have heq_neg_l := (reducedOp_eq_smul_coord_eqs (hχ := hχ) heq (-e l) l).1
  rw [neg_add_cancel, hχ0, hχne (-e l) (neg_ne_zero.mpr (unitBasisVec_ne_zero d l))] at heq_neg_l
  have hw0 : w 0 = 0 := hw0_or_neg.elim id fun h ↦ by
    rw [h, mul_zero] at heq_neg_l
    exact (mul_eq_zero.mp heq_neg_l).resolve_left (mul_ne_zero hql hΩ1)
  have hw_neg_el : w (-e l) = 0 := by
    rw [hw0, mul_zero] at heq_neg_l
    exact (mul_eq_zero.mp heq_neg_l.symm).resolve_left (mul_ne_zero hσ_sub_pl hΦ0)
  have hne_z (n : ℤ) (hn : n ≠ 0) : n • e l ≠ 0 := fun h0 ↦ hn <| by
    have hl' := congrArg (fun v : Fin d → ℤ ↦ v l) h0; simpa [e] using hl'
  have hw_neg_nat (k : ℕ) : w (-(k + 1 : ℤ) • e l) = 0 := by
    induction k with
    | zero => simpa using hw_neg_el
    | succ k ih =>
      have hcoord := (reducedOp_eq_smul_coord_eqs (hχ := hχ) heq (-(k + 2 : ℤ) • e l) l).1
      rw [show -(k + 2 : ℤ) • e l + e l = -(k + 1 : ℤ) • e l by ext m; simp; ring,
        hχne _ (hne_z (-(k + 2 : ℤ)) (by omega)), hχne _ (hne_z (-(k + 1 : ℤ)) (by omega)),
        ih, mul_zero] at hcoord
      exact (mul_eq_zero.mp hcoord.symm).resolve_left (mul_ne_zero hσ_sub_pl hΦ0)
  have hw_pos_nat (k : ℕ) : w ((k : ℤ) • e l) = 0 := by
    by_cases hΦ1 : Φ l 1 = 0
    · cases k with
      | zero => simpa using hw0
      | succ k =>
        have hcoord := (reducedOp_eq_smul_coord_eqs (hχ := hχ) heq ((k + 1 : ℤ) • e l) l).1
        rw [show (k + 1 : ℤ) • e l + e l = (k + 2 : ℤ) • e l by ext m; simp; ring,
          hχne _ (hne_z (k + 1 : ℤ) (by omega)), hχne _ (hne_z (k + 2 : ℤ) (by omega)),
          hΦ1, mul_zero, zero_mul] at hcoord
        exact (mul_eq_zero.mp hcoord.symm).resolve_left (mul_ne_zero hσ_sub_pl hΦ0)
    · induction k with
      | zero => simpa using hw0
      | succ k ih =>
        have hcoord := (reducedOp_eq_smul_coord_eqs (hχ := hχ) heq ((k : ℤ) • e l) l).1
        rw [show (k : ℤ) • e l + e l = ((k + 1 : ℕ) : ℤ) • e l by ext m; simp; ring,
          hχne _ (hne_z (((k + 1 : ℕ) : ℤ)) (by omega)), ih, mul_zero] at hcoord
        exact (mul_eq_zero.mp hcoord).resolve_left (mul_ne_zero hql hΦ1)
  ext x; by_cases hx : x ∈ Set.range (fun n : ℤ ↦ n • e l)
  · obtain ⟨n, rfl⟩ := hx; dsimp only; rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hw_pos_nat k
    · cases k with | zero => simpa using hw0 | succ k => simpa [neg_smul] using hw_neg_nat k
  · exact hnot_line hx

private lemma ker_reducedOp_pm_one_eq_bot {d : ℕ} (hd : 2 ≤ d)
    {p : Fin d → ℝ} {q : Fin d → ℂ} {l : Fin d} (hpq : (p, q) ∈ DirUnitShiftDomain d l)
    {Φ Ω : WalkCell d} (hffs2 : IsFFS2Assump Φ Ω l)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (reducedOp (shiftOp d p q) (coinCoiso χ hχ) - (σ : ℂ) • 1).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw
  change (reducedOp (shiftOp d p q) (coinCoiso χ hχ) - (σ : ℂ) • 1) w = 0 at hw
  rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, sub_eq_zero] at hw
  exact eq_zero_of_reducedOp_eq_pm_one hd hpq hffs2 hχ hχ0 hχne hσ hw

/-- The kernel `(reducedOp (shiftOp d p q) (coinCoiso χ hχ) - 1).ker` is trivial under
`2 ≤ d`, `(p, q) ∈ DirUnitShiftDomain d l`, and `IsFFS2Assump Φ Ω l`. -/
theorem ker_reducedOp_sub_one_eq_bot {d : ℕ} (hd : 2 ≤ d)
    {p : Fin d → ℝ} {q : Fin d → ℂ} {l : Fin d} (hpq : (p, q) ∈ DirUnitShiftDomain d l)
    {Φ Ω : WalkCell d} (hffs2 : IsFFS2Assump Φ Ω l)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    (reducedOp (shiftOp d p q) (coinCoiso χ hχ) - 1).ker = ⊥ := by
  simpa using ker_reducedOp_pm_one_eq_bot hd hpq hffs2 hχ hχ0 hχne (Or.inl rfl)

/-- The kernel `(reducedOp (shiftOp d p q) (coinCoiso χ hχ) + 1).ker` is trivial under
`2 ≤ d`, `(p, q) ∈ DirUnitShiftDomain d l`, and `IsFFS2Assump Φ Ω l`. -/
theorem ker_reducedOp_add_one_eq_bot {d : ℕ} (hd : 2 ≤ d)
    {p : Fin d → ℝ} {q : Fin d → ℂ} {l : Fin d} (hpq : (p, q) ∈ DirUnitShiftDomain d l)
    {Φ Ω : WalkCell d} (hffs2 : IsFFS2Assump Φ Ω l)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    (reducedOp (shiftOp d p q) (coinCoiso χ hχ) + 1).ker = ⊥ := by
  simpa [sub_neg_eq_add] using ker_reducedOp_pm_one_eq_bot hd hpq hffs2 hχ hχ0 hχne (Or.inr rfl)

/-- Absence of `±1` eigenvalues: `1 ∉ pointSpectrum ℂ T` and `-1 ∉ pointSpectrum ℂ T`. -/
theorem notMem_pointSpectrum_reducedOp_one_and_neg_one {d : ℕ} (hd : 2 ≤ d)
    {p : Fin d → ℝ} {q : Fin d → ℂ} {l : Fin d} (hpq : (p, q) ∈ DirUnitShiftDomain d l)
    {Φ Ω : WalkCell d} (hffs2 : IsFFS2Assump Φ Ω l)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    (1 : ℂ) ∉ ContinuousLinearMap.pointSpectrum ℂ (reducedOp (shiftOp d p q) (coinCoiso χ hχ)) ∧
      (-1 : ℂ) ∉
        ContinuousLinearMap.pointSpectrum ℂ (reducedOp (shiftOp d p q) (coinCoiso χ hχ)) := by
  rw [ContinuousLinearMap.mem_pointSpectrum_iff, ContinuousLinearMap.mem_pointSpectrum_iff,
    one_smul, neg_one_smul, sub_neg_eq_add]
  exact ⟨not_not.mpr (ker_reducedOp_sub_one_eq_bot hd hpq hffs2 hχ hχ0 hχne),
    not_not.mpr (ker_reducedOp_add_one_eq_bot hd hpq hffs2 hχ hχ0 hχne)⟩

end AbsenceOfPlusMinusOne

section CompactPerturbationAndMinimax

private def scalarShift (d : ℕ) (z : Fin d → ℤ) :
    ScalarLatticeHilbert d →L[ℂ] ScalarLatticeHilbert d :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun x ↦ w (x + z), (mem_scalarLatticeHilbert_iff _).mpr <|
        (Equiv.addRight z).summable_iff.mpr (scalarLatticeHilbert_summable_norm_sq w)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun w ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        scalarLatticeHilbert_norm_sq, scalarLatticeHilbert_norm_sq]
      exact le_of_eq ((Equiv.addRight z).tsum_eq fun x ↦ ‖w x‖ ^ 2)

@[simp] private lemma scalarShift_apply (d : ℕ) (z : Fin d → ℤ) (w : ScalarLatticeHilbert d)
    (x : Fin d → ℤ) : scalarShift d z w x = w (x + z) := (rfl)

private lemma ofReal_norm_sq_eq_star_mul (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma hasFiniteRange_of_span_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E →L[ℂ] E) (v : E) (hv : ∀ x, ∃ c : ℂ, f x = c • v) :
    (f : E →ₗ[ℂ] E).HasFiniteRange :=
  Module.Finite.iff_fg.mp <| Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {v})
    fun _ ⟨x, hy⟩ ↦ Submodule.mem_span_singleton.mpr
      (let ⟨c, hc⟩ := hv x; ⟨c, by rw [← hy, ← hc]; rfl⟩)

/-- The defect reduced operator differs from the unperturbed reduced operator by a compact
operator (in fact a finite-rank operator). -/
theorem isCompactOperator_reducedOp_sub_unperturbed {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    IsCompactOperator
      ((reducedOp (shiftOp d p q) (coinCoiso χ hχ) -
        reducedOp (shiftOp d p q) (coinCoiso (fun _ ↦ Φ) (fun _ ↦ hΦ_unit))) :
        ScalarLatticeHilbert d → ScalarLatticeHilbert d) := by
  let S := shiftOp d p q; let D := coinCoiso χ hχ
  let D₀ := coinCoiso (fun _ : Fin d → ℤ ↦ Φ) (fun _ ↦ hΦ_unit)
  let A := (D - D₀).comp (S.comp (adjoint D)); let B := D₀.comp (S.comp (adjoint D - adjoint D₀))
  have hdiff : reducedOp S D - reducedOp S D₀ = A + B := by
    ext w x; change (reducedOp S D w - reducedOp S D₀ w) x = (A w + B w) x
    simp only [A, B, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, comp_apply,
      sub_apply, reducedOp_apply, map_sub]; ring
  have hA_fin : (A : ScalarLatticeHilbert d →ₗ[ℂ] ScalarLatticeHilbert d).HasFiniteRange := by
    refine hasFiniteRange_of_span_singleton A (lp.single 2 (0 : Fin d → ℤ) (1 : ℂ)) fun w ↦
      ⟨⟪Ω - Φ, (S (adjoint D w)) 0⟫_ℂ, ?_⟩
    ext x; change (D (S (adjoint D w)) - D₀ (S (adjoint D w))) x = (⟪Ω - Φ, (S (adjoint D w)) 0⟫_ℂ
      • (lp.single 2 (0 : Fin d → ℤ) (1 : ℂ) : ScalarLatticeHilbert d)) x
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, coinCoiso_apply,
      coinCoiso_apply, lp.single_apply, smul_eq_mul]
    by_cases hx : x = 0
    · subst hx; rw [Pi.single_eq_same, hχ0, inner_sub_left, mul_one]
    · rw [Pi.single_eq_of_ne hx, hχne x hx, sub_self, mul_zero]
  have hB_fin : (B : ScalarLatticeHilbert d →ₗ[ℂ] ScalarLatticeHilbert d).HasFiniteRange := by
    refine hasFiniteRange_of_span_singleton B (D₀ (S (lp.single 2 (0 : Fin d → ℤ) (Ω - Φ))))
      fun w ↦ ⟨w 0, ?_⟩
    have hadj : (adjoint D - adjoint D₀) w =
        w 0 • (lp.single 2 (0 : Fin d → ℤ) (Ω - Φ) : WalkHilbert d) := by
      ext x j a; refine congrArg (fun v : WalkCell d ↦ v j a) ?_
      change (adjoint D w - adjoint D₀ w) x =
        (w 0 • (lp.single 2 (0 : Fin d → ℤ) (Ω - Φ) : WalkHilbert d)) x
      rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, coinCoiso_adjoint_apply,
        coinCoiso_adjoint_apply, lp.single_apply]
      by_cases hx : x = 0
      · subst hx; rw [hχ0, Pi.single_eq_same, ← smul_sub]
      · rw [hχne x hx, sub_self, Pi.single_eq_of_ne hx, smul_zero]
    change D₀ (S ((adjoint D - adjoint D₀) w)) =
      w 0 • D₀ (S (lp.single 2 (0 : Fin d → ℤ) (Ω - Φ)))
    rw [hadj, map_smul, map_smul]
  rw [show (⇑(reducedOp S D) - ⇑(reducedOp S D₀)) = ⇑A + ⇑B from
    funext fun w ↦ congrArg (fun M : ScalarLatticeHilbert d →L[ℂ] ScalarLatticeHilbert d ↦ M w)
      hdiff]
  exact (LinearMap.HasFiniteRange.isCompactOperator hA_fin).add
    (LinearMap.HasFiniteRange.isCompactOperator hB_fin)

/-- Real essential spectrum of `reducedOp (shiftOp d p q) (coinCoiso χ hχ)` equals that of the
unperturbed reduced operator. -/
theorem realEssentialSpectrum_reducedOp_eq_unperturbed {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    realEssentialSpectrum (reducedOp (shiftOp d p q) (coinCoiso χ hχ)) =
      realEssentialSpectrum
        (reducedOp (shiftOp d p q) (coinCoiso (fun _ ↦ Φ) (fun _ ↦ hΦ_unit))) := by
  let T := reducedOp (shiftOp d p q) (coinCoiso χ hχ)
  let T₀ := reducedOp (shiftOp d p q) (coinCoiso (fun _ : Fin d → ℤ ↦ Φ) (fun _ ↦ hΦ_unit))
  change realEssentialSpectrum T = realEssentialSpectrum T₀
  rw [show T = T₀ + (T - T₀) from (add_sub_cancel T₀ T).symm]
  exact realEssentialSpectrum_add_of_isCompactOperator T₀
    (isCompactOperator_reducedOp_sub_unperturbed p q hΦ_unit hχ hχ0 hχne)

/-- Bottom of the essential spectrum of `reducedOp (shiftOp d p q) (coinCoiso χ hχ)` equals that
of the unperturbed reduced operator. -/
theorem essentialInf_reducedOp_eq_unperturbed {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    essentialInf (reducedOp (shiftOp d p q) (coinCoiso χ hχ)) =
      essentialInf (reducedOp (shiftOp d p q) (coinCoiso (fun _ ↦ Φ) (fun _ ↦ hΦ_unit))) := by
  rw [essentialInf_def, essentialInf_def,
    realEssentialSpectrum_reducedOp_eq_unperturbed p q hΦ_unit hχ hχ0 hχne]

/-- Top of the essential spectrum of `reducedOp (shiftOp d p q) (coinCoiso χ hχ)` equals that of
the unperturbed reduced operator. -/
theorem essentialSup_reducedOp_eq_unperturbed {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    essentialSup (reducedOp (shiftOp d p q) (coinCoiso χ hχ)) =
      essentialSup (reducedOp (shiftOp d p q) (coinCoiso (fun _ ↦ Φ) (fun _ ↦ hΦ_unit))) := by
  rw [essentialSup_def, essentialSup_def,
    realEssentialSpectrum_reducedOp_eq_unperturbed p q hΦ_unit hχ hχ0 hχne]

/-- Operator-norm deviation of the unperturbed reduced operator `T₀` from `siteSpinExpect Φ p • 1`.
-/
theorem norm_reducedOp_unperturbed_sub_siteSpinExpect_le {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    {Φ : WalkCell d} (hΦ_unit : ‖Φ‖ = 1) :
    ‖reducedOp (shiftOp d p q) (coinCoiso (fun _ ↦ Φ) (fun _ ↦ hΦ_unit)) -
        (siteSpinExpect Φ p : ℂ) •
          (1 : ScalarLatticeHilbert d →L[ℂ] ScalarLatticeHilbert d)‖ ≤
      2 * ∑ j : Fin d, ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖ := by
  let D₀ := coinCoiso (fun _ : Fin d → ℤ ↦ Φ) (fun _ ↦ hΦ_unit)
  let T₀ := reducedOp (shiftOp d p q) D₀
  have hΔ_eq : T₀ - (siteSpinExpect Φ p : ℂ) • 1 = ∑ j : Fin d,
      ((q j * star (Φ j 0) * Φ j 1) • scalarShift d (unitBasisVec d j) +
        (star (q j) * star (Φ j 1) * Φ j 0) • scalarShift d (-unitBasisVec d j)) := by
    ext w x; change (T₀ w - (siteSpinExpect Φ p : ℂ) • w) x = _
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_apply,
      lp.coeFn_sum, Finset.sum_apply, reducedOp_apply, coinCoiso_apply, walkCell_inner_eq]
    have hj_term (j : Fin d) : ⟪Φ j 0, shiftOp d p q (adjoint D₀ w) x j 0⟫_ℂ +
          ⟪Φ j 1, shiftOp d p q (adjoint D₀ w) x j 1⟫_ℂ =
        (p j : ℂ) * ((⟪Φ j, sigma3 (Φ j)⟫_ℂ).re : ℂ) * w x +
          ((q j * star (Φ j 0) * Φ j 1) * w (x + unitBasisVec d j) +
            (star (q j) * star (Φ j 1) * Φ j 0) * w (x - unitBasisVec d j)) := by
      have hadj (y : Fin d → ℤ) (a : Fin 2) : (adjoint D₀ w) y j a = w y * Φ j a := by
        rw [coinCoiso_adjoint_apply]; rfl
      rw [shiftOp_apply_zero, shiftOp_apply_one, hadj x 0, hadj (x + unitBasisVec d j) 1,
        hadj (x - unitBasisVec d j) 0, hadj x 1, RCLike.inner_apply, RCLike.inner_apply,
        starRingEnd_apply, starRingEnd_apply,
        show ((⟪Φ j, sigma3 (Φ j)⟫_ℂ).re : ℂ) = star (Φ j 0) * Φ j 0 - star (Φ j 1) * Φ j 1 by
          rw [inner_sigma3_eq, Complex.ofReal_re, Complex.ofReal_sub,
            ofReal_norm_sq_eq_star_mul, ofReal_norm_sq_eq_star_mul]]; ring
    simp_rw [hj_term]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, siteSpinExpect_def]
    push_cast; rw [add_sub_cancel_left]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = ((q j * star (Φ j 0) * Φ j 1) • scalarShift d (unitBasisVec d j) w +
      (star (q j) * star (Φ j 1) * Φ j 0) • scalarShift d (-unitBasisVec d j) w) x
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, scalarShift_apply, scalarShift_apply, ← sub_eq_add_neg]
  change ‖T₀ - (siteSpinExpect Φ p : ℂ) • 1‖ ≤ _; rw [hΔ_eq]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_star, norm_mul, norm_mul, norm_star, norm_star]
  have hs (z : Fin d → ℤ) : ‖scalarShift d z‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖)
    (hs (unitBasisVec d j)), mul_le_of_le_one_right
    (by positivity : 0 ≤ ‖q j‖ * ‖Φ j 1‖ * ‖Φ j 0‖) (hs (-unitBasisVec d j))]

private lemma abs_sub_siteSpinExpect_le_of_mem_realEssentialSpectrum {d : ℕ}
    (p : Fin d → ℝ) (q : Fin d → ℂ) {Φ : WalkCell d} (hΦ_unit : ‖Φ‖ = 1)
    {μ : ℝ} (hμ : μ ∈ realEssentialSpectrum
      (reducedOp (shiftOp d p q) (coinCoiso (fun _ ↦ Φ) (fun _ ↦ hΦ_unit)))) :
    |μ - siteSpinExpect Φ p| ≤ 2 * ∑ j : Fin d, ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖ := by
  let T₀ := reducedOp (shiftOp d p q) (coinCoiso (fun _ : Fin d → ℤ ↦ Φ) (fun _ ↦ hΦ_unit))
  have hmem_spec : ((μ - siteSpinExpect Φ p : ℝ) : ℂ) ∈
      spectrum ℂ (T₀ - (siteSpinExpect Φ p : ℂ) • 1) := by
    have hspec := essentialSpectrum_subset_spectrum T₀ (mem_realEssentialSpectrum_iff.mp hμ)
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hspec ⊢
    rwa [show ((μ - siteSpinExpect Φ p : ℝ) : ℂ) •
        (1 : ScalarLatticeHilbert d →L[ℂ] ScalarLatticeHilbert d) -
        (T₀ - (siteSpinExpect Φ p : ℂ) • 1) = (μ : ℂ) • 1 - T₀ by push_cast; rw [sub_smul]; abel]
  have hnontriv : Nontrivial (ScalarLatticeHilbert d) := ⟨⟨lp.single 2 (0 : Fin d → ℤ) (1 : ℂ), 0,
    fun h ↦ by simpa using congrArg (fun w : ScalarLatticeHilbert d ↦ w 0) h⟩⟩
  have hbd := (spectrum.norm_le_norm_of_mem hmem_spec).trans
    (norm_reducedOp_unperturbed_sub_siteSpinExpect_le p q hΦ_unit)
  rwa [Complex.norm_real, Real.norm_eq_abs] at hbd

/-- Essential spectrum lower bound:
`siteSpinExpect Φ p - 2 * ∑ j, ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖ ≤ essentialInf T`. -/
theorem siteSpinExpect_sub_le_essentialInf_reducedOp {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → ℝ) (q : Fin d → ℂ) {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    siteSpinExpect Φ p - 2 * ∑ j : Fin d, ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖ ≤
      essentialInf (reducedOp (shiftOp d p q) (coinCoiso χ hχ)) := by
  have hmem := (isLeast_realEssentialSpectrum_essentialInf
    (infiniteDimensional_scalarLatticeHilbert hd)
    (reducedOp_isSelfAdjoint (shiftOp_isSelfAdjoint d p q)
      (coinCoiso (fun _ : Fin d → ℤ ↦ Φ) (fun _ ↦ hΦ_unit)))).1
  rw [essentialInf_reducedOp_eq_unperturbed p q hΦ_unit hχ hχ0 hχne]
  linarith [(abs_le.mp (abs_sub_siteSpinExpect_le_of_mem_realEssentialSpectrum p q hΦ_unit hmem)).1]

/-- Essential spectrum upper bound:
`essentialSup T ≤ siteSpinExpect Φ p + 2 * ∑ j, ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖`. -/
theorem essentialSup_reducedOp_le_siteSpinExpect_add {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → ℝ) (q : Fin d → ℂ) {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ) :
    essentialSup (reducedOp (shiftOp d p q) (coinCoiso χ hχ)) ≤
      siteSpinExpect Φ p + 2 * ∑ j : Fin d, ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖ := by
  have hmem := (isGreatest_realEssentialSpectrum_essentialSup
    (infiniteDimensional_scalarLatticeHilbert hd)
    (reducedOp_isSelfAdjoint (shiftOp_isSelfAdjoint d p q)
      (coinCoiso (fun _ : Fin d → ℤ ↦ Φ) (fun _ ↦ hΦ_unit)))).1
  rw [essentialSup_reducedOp_eq_unperturbed p q hΦ_unit hχ hχ0 hχne]
  linarith [(abs_le.mp (abs_sub_siteSpinExpect_le_of_mem_realEssentialSpectrum p q hΦ_unit hmem)).2]

/-- Matrix element evaluation at the origin: `Re ⟪T δ₀, δ₀⟫_ℂ = siteSpinExpect Ω p`. -/
theorem re_inner_reducedOp_single_zero {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    {Ω : WalkCell d} {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) :
    (⟪reducedOp (shiftOp d p q) (coinCoiso χ hχ) (lp.single 2 (0 : Fin d → ℤ) (1 : ℂ)),
        lp.single 2 (0 : Fin d → ℤ) (1 : ℂ)⟫_ℂ).re = siteSpinExpect Ω p := by
  let D := coinCoiso χ hχ; let e₀ : ScalarLatticeHilbert d := lp.single 2 (0 : Fin d → ℤ) (1 : ℂ)
  have hinner : ⟪reducedOp (shiftOp d p q) D e₀, e₀⟫_ℂ =
      star ((reducedOp (shiftOp d p q) D e₀) 0) := by
    change ⟪reducedOp (shiftOp d p q) D e₀, lp.single 2 (0 : Fin d → ℤ) (1 : ℂ)⟫_ℂ = _
    rw [lp.inner_single_right, RCLike.inner_apply, starRingEnd_apply, one_mul]
  have h0_val : (reducedOp (shiftOp d p q) D e₀) 0 =
      ∑ j : Fin d, (p j : ℂ) * ⟪Ω j, sigma3 (Ω j)⟫_ℂ := by
    rw [reducedOp_apply, coinCoiso_apply, hχ0, walkCell_inner_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadj (y : Fin d → ℤ) (a : Fin 2) : (adjoint D e₀) y j a = if y = 0 then Ω j a else 0 := by
      rw [coinCoiso_adjoint_apply]; by_cases hy : y = 0 <;> simp [e₀, hy, hχ0]
    have hadd_ne : (0 : Fin d → ℤ) + unitBasisVec d j ≠ 0 := by
      simpa using unitBasisVec_ne_zero d j
    have hsub_ne : -(unitBasisVec d j) ≠ 0 := neg_ne_zero.mpr (unitBasisVec_ne_zero d j)
    rw [shiftOp_apply_zero, shiftOp_apply_one, hadj 0 0, hadj 0 1, hadj (0 + unitBasisVec d j) 1,
      hadj (0 - unitBasisVec d j) 0, zero_sub]
    simp only [↓reduceIte, hadd_ne, hsub_ne, mul_zero, add_zero]
    rw [RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
      inner_sigma3_eq, Complex.ofReal_sub, ofReal_norm_sq_eq_star_mul, ofReal_norm_sq_eq_star_mul]
    ring
  rw [hinner, Complex.star_def, Complex.conj_re, h0_val, Complex.re_sum, siteSpinExpect_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Upper bound on `rayleighInf T`: `rayleighInf T ≤ siteSpinExpect Ω p`. -/
theorem rayleighInf_reducedOp_le_siteSpinExpect_Omega {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    {Ω : WalkCell d} {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) :
    rayleighInf (reducedOp (shiftOp d p q) (coinCoiso χ hχ)) ≤ siteSpinExpect Ω p := by
  rw [← re_inner_reducedOp_single_zero p q hχ hχ0]; exact rayleighInf_le_re_inner _ (by simp)

/-- Lower bound on `-rayleighInf (-T)`: `siteSpinExpect Ω p ≤ -rayleighInf (-T)`. -/
theorem siteSpinExpect_Omega_le_neg_rayleighInf_neg_reducedOp {d : ℕ} (p : Fin d → ℝ)
    (q : Fin d → ℂ) {Ω : WalkCell d} {χ : (Fin d → ℤ) → WalkCell d}
    (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) :
    siteSpinExpect Ω p ≤ -rayleighInf (-reducedOp (shiftOp d p q) (coinCoiso χ hχ)) := by
  let e₀ : ScalarLatticeHilbert d := lp.single 2 (0 : Fin d → ℤ) (1 : ℂ)
  have hre := re_inner_reducedOp_single_zero p q hχ hχ0
  have hle := rayleighInf_le_re_inner (-reducedOp (shiftOp d p q) (coinCoiso χ hχ))
    (x := e₀) (by simp [e₀])
  rw [neg_apply, inner_neg_left, Complex.neg_re, hre] at hle; linarith

end CompactPerturbationAndMinimax

section MainExistenceTheorem

private lemma walkCell_coord_norm_sq_le {d : ℕ} {v : WalkCell d} (hv : ‖v‖ = 1) (j : Fin d) :
    ‖v j 0‖ ^ 2 + ‖v j 1‖ ^ 2 ≤ 1 := by
  have hle := Finset.single_le_sum (f := fun k : Fin d ↦ ‖v k 0‖ ^ 2 + ‖v k 1‖ ^ 2)
    (fun k _ ↦ by positivity) (Finset.mem_univ j)
  rwa [← walkCell_norm_sq, hv, one_pow] at hle

private lemma abs_siteSpinExpect_sub_lt {d : ℕ} (hd : 1 ≤ d) {v : WalkCell d} (hv : ‖v‖ = 1)
    {p p₀ : Fin d → ℝ} {δ : ℝ} (hp : ∀ j : Fin d, |p j - p₀ j| < δ) :
    |siteSpinExpect v p - siteSpinExpect v p₀| < (d : ℝ) * δ := by
  rw [siteSpinExpect_def, siteSpinExpect_def, ← Finset.sum_sub_distrib]
  have hre (j : Fin d) : |(⟪v j, sigma3 (v j)⟫_ℂ).re| ≤ 1 := by
    rw [inner_sigma3_eq, Complex.ofReal_re, abs_le]
    have hsq := walkCell_coord_norm_sq_le hv j
    constructor <;> nlinarith [sq_nonneg (‖v j 0‖), sq_nonneg (‖v j 1‖)]
  calc |∑ j : Fin d, (p j * (⟪v j, sigma3 (v j)⟫_ℂ).re - p₀ j * (⟪v j, sigma3 (v j)⟫_ℂ).re)|
      ≤ ∑ j : Fin d, |p j - p₀ j| := (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun j _ ↦ by
          rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hre j)
    _ < (d : ℝ) * δ := by
        simpa using Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j _ ↦ hp j

private lemma offDiag_sum_lt {d : ℕ} (hd : 1 ≤ d) {Φ : WalkCell d} (hΦ : ‖Φ‖ = 1)
    {q : Fin d → ℂ} {δ : ℝ} (hq : ∀ j : Fin d, ‖q j‖ < δ) :
    2 * ∑ j : Fin d, ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖ < 2 * ((d : ℝ) * δ) := by
  refine mul_lt_mul_of_pos_left ?_ zero_lt_two
  calc ∑ j : Fin d, ‖q j‖ * ‖Φ j 0‖ * ‖Φ j 1‖
      ≤ ∑ j : Fin d, ‖q j‖ := Finset.sum_le_sum fun j _ ↦ by
        have hsq := walkCell_coord_norm_sq_le hΦ j; rw [mul_assoc]
        exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [sq_nonneg (‖Φ j 0‖ - ‖Φ j 1‖)])
    _ < (d : ℝ) * δ := by
        simpa using Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j _ ↦ hq j

private lemma reducedOp_norm_le_one {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    (hpq : (p, q) ∈ UnitShiftDomain d) (χ : (Fin d → ℤ) → WalkCell d) (hχ : ∀ x, ‖χ x‖ = 1) :
    ‖reducedOp (shiftOp d p q) (coinCoiso χ hχ)‖ ≤ 1 := by
  have hS : ‖shiftOp d p q‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [norm_map_of_mem_unitary (shiftOp_mem_unitary d p q hpq), one_mul]
  have hD := coinCoiso_norm_le_one χ hχ
  have hD' : ‖adjoint (coinCoiso χ hχ)‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  rw [reducedOp_def]
  exact (opNorm_comp_le _ _).trans <| by
    simpa using mul_le_mul ((opNorm_comp_le _ _).trans <| by
      simpa using mul_le_mul hD hS (norm_nonneg _) zero_le_one) hD' (norm_nonneg _) zero_le_one

private lemma mem_realDiscreteSpectrum_of_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {ν : ℝ} (hν : ν ∈ realDiscreteSpectrum (-T)) :
    (-ν) ∈ realDiscreteSpectrum T := by
  rw [mem_realDiscreteSpectrum_iff, mem_discreteSpectrum_iff] at hν ⊢; refine ⟨?_, ?_⟩
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hν ⊢; intro hunit; apply hν.1
    rwa [show ((ν : ℂ) • (1 : E →L[ℂ] E) - (-T)) = -(((-ν : ℝ) : ℂ) • 1 - T) by
      push_cast; rw [neg_smul]; abel, IsUnit.neg_iff]
  · intro hess; apply hν.2
    rw [show ((-ν : ℝ) : ℂ) = -((ν : ℝ) : ℂ) by push_cast; rfl] at hess
    rw [essentialSpectrum_neg]; exact ⟨-((ν : ℝ) : ℂ), hess, neg_neg _⟩

private lemma abs_lt_one_of_mem_realDiscreteSpectrum_reducedOp {d : ℕ} (hd : 2 ≤ d)
    {p : Fin d → ℝ} {q : Fin d → ℂ} {l : Fin d} (hpq : (p, q) ∈ DirUnitShiftDomain d l)
    {Φ Ω : WalkCell d} (hffs2 : IsFFS2Assump Φ Ω l)
    {χ : (Fin d → ℤ) → WalkCell d} (hχ : ∀ x, ‖χ x‖ = 1) (hχ0 : χ 0 = Ω) (hχne : ∀ x ≠ 0, χ x = Φ)
    {μ : ℝ} (hμ : μ ∈ realDiscreteSpectrum (reducedOp (shiftOp d p q) (coinCoiso χ hχ))) :
    |μ| < 1 := by
  let T := reducedOp (shiftOp d p q) (coinCoiso χ hχ)
  have hT_sa := reducedOp_isSelfAdjoint (shiftOp_isSelfAdjoint d p q) (coinCoiso χ hχ)
  have hnontriv : Nontrivial (ScalarLatticeHilbert d) := ⟨⟨lp.single 2 (0 : Fin d → ℤ) (1 : ℂ), 0,
    fun h ↦ by simpa using congrArg (fun w : ScalarLatticeHilbert d ↦ w 0) h⟩⟩
  have hμ_disc := mem_realDiscreteSpectrum_iff.mp hμ
  have hμ_le : |μ| ≤ 1 := by
    simpa [Complex.norm_real] using (spectrum.norm_le_norm_of_mem
      (mem_discreteSpectrum_iff.mp hμ_disc).1).trans
      (reducedOp_norm_le_one p q (mem_unitShiftDomain_of_mem_dirUnitShiftDomain hpq) χ hχ)
  have hker_nt := nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hT_sa
    (mem_discreteSpectrum_iff.mp hμ_disc)
  refine lt_of_le_of_ne hμ_le fun habs ↦ ?_
  rcases (abs_eq zero_le_one).mp habs with rfl | rfl
  · simp only [Complex.ofReal_one, one_smul] at hker_nt
    rw [ker_reducedOp_sub_one_eq_bot hd hpq hffs2 hχ hχ0 hχne] at hker_nt
    exact not_nontrivial _ hker_nt
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_neg_eq_add] at hker_nt
    rw [ker_reducedOp_add_one_eq_bot hd hpq hffs2 hχ hχ0 hχne] at hker_nt
    exact not_nontrivial _ hker_nt

/-- Existence of discrete spectrum near unperturbed parameters (`\label{Thm:FFS}`): under
`2 ≤ d`, `IsCoinAssump C₀ C₁`, `IsFFS2Assump Φ Ω l`, and `IsFFS3Assump Φ Ω p₀`, there exists
`δ > 0` such that for all `(p, q) ∈ DirUnitShiftDomain d l` with `|p j - p₀ j| < δ` and
`‖q j‖ < δ`, the discrete spectrum `discreteSpectrum ℂ (walkOp ...)` is nonempty. -/
theorem exists_discreteSpectrum_near_unperturbed {d : ℕ} (hd : 2 ≤ d)
    {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d} (hcoin : IsCoinAssump C₀ C₁)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1) (hΦ_ker : Φ ∈ (C₁ - 1).ker)
    (hΩ_unit : ‖Ω‖ = 1) (hΩ_ker : Ω ∈ (C₀ - 1).ker)
    {l : Fin d} (hffs2 : IsFFS2Assump Φ Ω l) {p₀ : Fin d → ℝ} (hffs3 : IsFFS3Assump Φ Ω p₀) :
    ∃ δ > 0, ∀ (p : Fin d → ℝ) (q : Fin d → ℂ),
      (p, q) ∈ DirUnitShiftDomain d l → (∀ j : Fin d, |p j - p₀ j| < δ ∧ ‖q j‖ < δ) →
      (discreteSpectrum ℂ
        (walkOp (shiftOp d p q)
          (coinOp (defectCoinFn C₀ C₁) (defectCoinFn_norm_le_one hcoin)))).Nonempty := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  let δ : ℝ := |siteSpinExpect Ω p₀ - siteSpinExpect Φ p₀| / (4 * (d : ℝ))
  refine ⟨δ, div_pos (abs_pos.mpr (sub_ne_zero.mpr hffs3.2)) (mul_pos (by norm_num) hd_pos),
    fun p q hpq hball ↦ ?_⟩
  let χ := defectChi Φ Ω
  have hχ : ∀ x, ‖χ x‖ = 1 := defectChi_norm_eq_one hΦ_unit hΩ_unit
  have hχ0 : χ 0 = Ω := by simp [χ]
  have hχne : ∀ x ≠ 0, χ x = Φ := fun x hx ↦ by simp [χ, hx]
  let T := reducedOp (shiftOp d p q) (coinCoiso χ hχ)
  have hT_sa := reducedOp_isSelfAdjoint (shiftOp_isSelfAdjoint d p q) (coinCoiso χ hχ)
  have hΩ_err := abs_siteSpinExpect_sub_lt hd1 hΩ_unit (fun j ↦ (hball j).1)
  have hΦ_err := abs_siteSpinExpect_sub_lt hd1 hΦ_unit (fun j ↦ (hball j).1)
  have hq_err := offDiag_sum_lt hd1 hΦ_unit (fun j ↦ (hball j).2)
  have h4dδ : 4 * ((d : ℝ) * δ) = |siteSpinExpect Ω p₀ - siteSpinExpect Φ p₀| := by
    dsimp only [δ]; field_simp [hd_pos.ne']
  have hμ_real : ∃ μ : ℝ, μ ∈ realDiscreteSpectrum T := by
    rcases lt_trichotomy (siteSpinExpect Ω p₀) (siteSpinExpect Φ p₀) with hlt | heq | hgt
    · have hbelow : T.courantMinimax 0 < T.essentialInf := by
        rw [courantMinimax_zero]
        linarith [rayleighInf_reducedOp_le_siteSpinExpect_Omega p q hχ hχ0,
          siteSpinExpect_sub_le_essentialInf_reducedOp hd1 p q hΦ_unit hχ hχ0 hχne,
          (abs_lt.mp hΩ_err).2, (abs_lt.mp hΦ_err).1, hq_err, h4dδ,
          abs_of_neg (sub_neg.mpr hlt)]
      exact ⟨courantMinimax T 0, (mem_discreteEigenvaluesBelow_iff.mp <|
        courantMinimax_mem_discreteEigenvaluesBelow (infiniteDimensional_scalarLatticeHilbert hd1)
          hT_sa hbelow).1⟩
    · exact absurd heq hffs3.2
    · have hbelow : (-T).courantMinimax 0 < (-T).essentialInf := by
        rw [courantMinimax_zero, essentialInf_neg T]
        linarith [siteSpinExpect_Omega_le_neg_rayleighInf_neg_reducedOp p q hχ hχ0,
          essentialSup_reducedOp_le_siteSpinExpect_add hd1 p q hΦ_unit hχ hχ0 hχne,
          (abs_lt.mp hΩ_err).1, (abs_lt.mp hΦ_err).2, hq_err, h4dδ,
          abs_of_pos (sub_pos.mpr hgt)]
      exact ⟨-courantMinimax (-T) 0, mem_realDiscreteSpectrum_of_neg
        (mem_discreteEigenvaluesBelow_iff.mp <|
          courantMinimax_mem_discreteEigenvaluesBelow (infiniteDimensional_scalarLatticeHilbert hd1)
            hT_sa.neg hbelow).1⟩
  obtain ⟨μ, hμ⟩ := hμ_real
  rw [walkOp_defectCoin_eq_walkUnitary p q hcoin hΦ_unit hΦ_ker hΩ_unit hΩ_ker χ hχ hχ0 hχne]
  exact ⟨_, mem_discreteSpectrum_walkUnitary_of_mem_realDiscreteSpectrum
    (shiftOp_isSelfAdjoint d p q)
    (shiftOp_mul_self d p q (mem_unitShiftDomain_of_mem_dirUnitShiftDomain hpq))
    (coinCoiso_comp_adjoint χ hχ)
    (abs_lt_one_of_mem_realDiscreteSpectrum_reducedOp hd hpq hffs2 hχ hχ0 hχne hμ) hμ⟩

/-- Euclidean norm-ball variant of `\label{Thm:FFS}` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℂ (Fin d)`. -/
theorem exists_discreteSpectrum_near_unperturbed_euclid {d : ℕ} (hd : 2 ≤ d)
    {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d} (hcoin : IsCoinAssump C₀ C₁)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1) (hΦ_ker : Φ ∈ (C₁ - 1).ker)
    (hΩ_unit : ‖Ω‖ = 1) (hΩ_ker : Ω ∈ (C₀ - 1).ker)
    {l : Fin d} (hffs2 : IsFFS2Assump Φ Ω l) {p₀ : Fin d → ℝ} (hffs3 : IsFFS3Assump Φ Ω p₀) :
    ∃ δ > 0, ∀ (p : Fin d → ℝ) (q : Fin d → ℂ), (p, q) ∈ DirUnitShiftDomain d l →
      ‖((WithLp.toLp 2 p, WithLp.toLp 2 q) :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℂ (Fin d)) -
        (WithLp.toLp 2 p₀, (0 : EuclideanSpace ℂ (Fin d)))‖ < δ →
      (discreteSpectrum ℂ
        (walkOp (shiftOp d p q)
          (coinOp (defectCoinFn C₀ C₁) (defectCoinFn_norm_le_one hcoin)))).Nonempty := by
  obtain ⟨δ, hδ_pos, hmain⟩ :=
    exists_discreteSpectrum_near_unperturbed hd hcoin hΦ_unit hΦ_ker hΩ_unit hΩ_ker hffs2 hffs3
  refine ⟨δ, hδ_pos, fun p q hpq hnorm ↦ hmain p q hpq fun j ↦ ⟨?_, ?_⟩⟩
  · simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (WithLp.toLp 2 p - WithLp.toLp 2 p₀) j).trans_lt
        ((le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using hnorm))
  · exact (PiLp.norm_apply_le (WithLp.toLp 2 q) j).trans_lt
      ((le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using hnorm))

end MainExistenceTheorem

end Papers.arxiv_2403_04214

end
