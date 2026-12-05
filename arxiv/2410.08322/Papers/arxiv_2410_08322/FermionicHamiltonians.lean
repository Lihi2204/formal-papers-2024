module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08322.FermionicAlgebra
public import Papers.arxiv_2410_08322.FermionicMonogamy
public import Papers.arxiv_2410_08322.FermionicTwoSite
public import Papers.arxiv_2410_08322.QuantumDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Two-Local Fermionic Hamiltonians and Ground State Energy

Formalizes the Hamiltonian and mode-product state foundations for Section 5 of
Krumnow–Zimborás–Eisert, `arXiv:2410.08322v1`:
- Trace-norm contractivity of `parityChannel` and `twoSiteParityChannel`, the spin–fermion
  two-site reduced density matrix bridge, and fermionic mode-product states
  (`IsFermionicModeProductState`);
- Oriented graph edges (`orientedEdges`), two-local fermionic Hamiltonians
  (`twoLocalHamiltonian`, `IsValidTwoLocalTerms`), energy expectations (`energyExpectation`),
  fermionic ground state energy (`groundStateEnergy`), minimum mode-product energy
  (`minModeProductEnergy`), and attainment of `groundStateEnergy` by a physical fermionic state.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2410_08322

/-! ### Section 1: Parity Channel Contractivity and Fermionic Mode-Product States -/

section ModeProductStates

private def diagParityUnitary {V : Type*} [Fintype V] {p : ℕ} (s : V → Bool) :
    Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  Matrix.diagonal fun x ↦ ∏ j : V, if s j then siteParitySign (x j) else 1

private lemma diagParityUnitary_mem_unitary {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : V → Bool) : diagParityUnitary (p := p) s ∈ Matrix.unitaryGroup (FockConfig V p) ℂ := by
  have hH : (diagParityUnitary (V := V) (p := p) s).IsHermitian := by
    rw [diagParityUnitary, Matrix.isHermitian_diagonal_iff]
    intro x; rw [IsSelfAdjoint, star_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by cases s j <;> simp
  have hsq : diagParityUnitary (V := V) (p := p) s * diagParityUnitary s = 1 := by
    ext x y
    simp only [diagParityUnitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with h
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ by cases s j <;> simp
    · rfl
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hH.eq, hsq]

private lemma parityChannel_eq_real_avg_diagParity {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    parityChannel X = ((2 ^ Fintype.card V : ℝ)⁻¹) •
      ∑ s : V → Bool, diagParityUnitary s * X * diagParityUnitary s := by
  ext x y
  simp only [parityChannel_apply, Matrix.smul_apply, Matrix.sum_apply, diagParityUnitary,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.real_smul]
  have hsum : (∑ s : V → Bool, (∏ j : V, if s j then siteParitySign (x j) else 1) * X x y *
        (∏ j : V, if s j then siteParitySign (y j) else 1)) =
      (∏ j : V, (1 + siteParitySign (x j) * siteParitySign (y j))) * X x y := by
    have hprod : (∏ j : V, (1 + siteParitySign (x j) * siteParitySign (y j))) =
        ∑ s : V → Bool, ∏ j : V,
          if s j then siteParitySign (x j) * siteParitySign (y j) else 1 := by
      simpa [Fintype.sum_bool, add_comm] using Fintype.prod_sum
        (fun j (b : Bool) ↦ if b then siteParitySign (x j) * siteParitySign (y j) else (1 : ℂ))
    rw [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hp : (∏ j : V, if s j then siteParitySign (x j) else 1) *
        (∏ j : V, if s j then siteParitySign (y j) else 1) =
        ∏ j : V, if s j then siteParitySign (x j) * siteParitySign (y j) else 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by cases s j <;> simp
    rw [← hp]; ring
  rw [hsum]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]
  push_cast; ring

/-- Global parity dephasing `parityChannel` is contractive in the trace norm (`schattenNorm 1`). -/
theorem schattenNorm_one_parityChannel_le {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    Matrix.schattenNorm 1 (parityChannel X) ≤ Matrix.schattenNorm 1 X := by
  let w : ℝ := (2 ^ Fintype.card V : ℝ)⁻¹
  have hw : 0 ≤ w := by positivity
  rw [parityChannel_eq_real_avg_diagParity, Finset.smul_sum]
  refine (schattenNorm_one_sum_smul_le Finset.univ (fun _ ↦ w)
    (fun s ↦ diagParityUnitary s * X * diagParityUnitary s)).trans ?_
  have hunit (s : V → Bool) :
      Matrix.schattenNorm 1 (diagParityUnitary s * X * diagParityUnitary s) =
        Matrix.schattenNorm 1 X :=
    (Matrix.schattenNorm_mul_unitary 1 _
      ⟨diagParityUnitary s, diagParityUnitary_mem_unitary s⟩).trans
      (Matrix.schattenNorm_unitary_mul 1
        ⟨diagParityUnitary s, diagParityUnitary_mem_unitary s⟩ X)
  simp only [abs_of_nonneg hw, hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ Fintype.card V ≠ 0), one_mul]

/-- Two-site RDM difference under `parityChannel` is contractive in Schatten `1`-norm. -/
theorem schattenNorm_one_twoSiteRdm_parityChannel_sub_le {V : Type*} [Fintype V]
    [LinearOrder V] {p : ℕ} (X Y : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    (i j : V) (hij : i ≠ j) :
    Matrix.schattenNorm 1
        (twoSiteRdm (parityChannel X) i j hij - twoSiteRdm (parityChannel Y) i j hij) ≤
      Matrix.schattenNorm 1 (twoSiteRdm X i j hij - twoSiteRdm Y i j hij) := by
  let P0 : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
    Matrix.diagonal fun a ↦ siteParitySign a.1
  let P1 : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
    Matrix.diagonal fun a ↦ siteParitySign a.2
  have hP0_H : P0.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro a; exact star_siteParitySign a.1
  have hP1_H : P1.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro a; exact star_siteParitySign a.2
  have hP0_sq : P0 * P0 = 1 := by
    ext a b; simp only [P0, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact siteParitySign_mul_self _
    · rfl
  have hP1_sq : P1 * P1 = 1 := by
    ext a b; simp only [P1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact siteParitySign_mul_self _
    · rfl
  have hP0_mem : P0 ∈ Matrix.unitaryGroup (SiteConfig p × SiteConfig p) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hP0_H.eq, hP0_sq]
  have hP1_mem : P1 ∈ Matrix.unitaryGroup (SiteConfig p × SiteConfig p) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hP1_H.eq, hP1_sq]
  have hP01_mem : P0 * P1 ∈ Matrix.unitaryGroup (SiteConfig p × SiteConfig p) ℂ :=
    Submonoid.mul_mem _ hP0_mem hP1_mem
  have hP0_mul (M : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) (a b) :
      (P0 * M * P0) a b = siteParitySign a.1 * siteParitySign b.1 * M a b := by
    simp only [P0, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have hP1_mul (M : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) (a b) :
      (P1 * M * P1) a b = siteParitySign a.2 * siteParitySign b.2 * M a b := by
    simp only [P1, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have hP01_mul (M : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) (a b) :
      (P0 * P1 * M * (P0 * P1)) a b =
        (siteParitySign a.1 * siteParitySign b.1) *
          (siteParitySign a.2 * siteParitySign b.2) * M a b := by
    simp only [P0, P1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have hlocal : ∀ Z : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      twoSiteRdm (parityChannel Z) i j hij = (1 / 4 : ℝ) •
        (twoSiteRdm Z i j hij + P0 * twoSiteRdm Z i j hij * P0 +
          P1 * twoSiteRdm Z i j hij * P1 + P0 * P1 * twoSiteRdm Z i j hij * (P0 * P1)) := by
    intro Z; ext a b
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      hP0_mul, hP1_mul, hP01_mul, Complex.real_smul, twoSiteRdm_apply]
    have hexp : ∀ ζ : {v : V // v ∉ ({i, j} : Finset V)} → SiteConfig p,
        parityChannel Z
          (fun v ↦ if h₁ : v = i then a.1 else if h₂ : v = j then a.2
            else ζ ⟨v, by simp [h₁, h₂]⟩)
          (fun v ↦ if h₁ : v = i then b.1 else if h₂ : v = j then b.2
            else ζ ⟨v, by simp [h₁, h₂]⟩) =
        ((1 + siteParitySign a.1 * siteParitySign b.1) / 2) *
          ((1 + siteParitySign a.2 * siteParitySign b.2) / 2) *
          Z (fun v ↦ if h₁ : v = i then a.1 else if h₂ : v = j then a.2
              else ζ ⟨v, by simp [h₁, h₂]⟩)
            (fun v ↦ if h₁ : v = i then b.1 else if h₂ : v = j then b.2
              else ζ ⟨v, by simp [h₁, h₂]⟩) := fun ζ ↦ by
      rw [parityChannel_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∏ v ∈ (Finset.univ.erase i).erase j,
          ((1 + siteParitySign (if h₁ : v = i then a.1 else if h₂ : v = j then a.2
              else ζ ⟨v, by simp [h₁, h₂]⟩) *
            siteParitySign (if h₁ : v = i then b.1 else if h₂ : v = j then b.2
              else ζ ⟨v, by simp [h₁, h₂]⟩)) / 2) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by
          have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
          have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp only [hvi, hvj, ↓reduceDIte, siteParitySign_mul_self]; norm_num
      rw [hrest, mul_one]; simp only [hij.symm, ↓reduceDIte]
    rw [Finset.sum_congr rfl fun ζ _ ↦ hexp ζ, ← Finset.mul_sum, ← twoSiteRdm_apply Z i j hij]
    push_cast; ring
  let Δ := twoSiteRdm X i j hij - twoSiteRdm Y i j hij
  rw [hlocal X, hlocal Y, show
      (1 / 4 : ℝ) • (twoSiteRdm X i j hij + P0 * twoSiteRdm X i j hij * P0 +
          P1 * twoSiteRdm X i j hij * P1 + P0 * P1 * twoSiteRdm X i j hij * (P0 * P1)) -
        (1 / 4 : ℝ) • (twoSiteRdm Y i j hij + P0 * twoSiteRdm Y i j hij * P0 +
          P1 * twoSiteRdm Y i j hij * P1 + P0 * P1 * twoSiteRdm Y i j hij * (P0 * P1)) =
      (1 / 4 : ℝ) • Δ + (1 / 4 : ℝ) • (P0 * Δ * P0) + (1 / 4 : ℝ) • (P1 * Δ * P1) +
        (1 / 4 : ℝ) • (P0 * P1 * Δ * (P0 * P1)) by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      ext a b; simp [Δ, Complex.real_smul]; ring]
  have hU0 : Matrix.schattenNorm 1 (P0 * Δ * P0) = Matrix.schattenNorm 1 Δ :=
    (Matrix.schattenNorm_mul_unitary 1 _ ⟨P0, hP0_mem⟩).trans
      (Matrix.schattenNorm_unitary_mul 1 ⟨P0, hP0_mem⟩ Δ)
  have hU1 : Matrix.schattenNorm 1 (P1 * Δ * P1) = Matrix.schattenNorm 1 Δ :=
    (Matrix.schattenNorm_mul_unitary 1 _ ⟨P1, hP1_mem⟩).trans
      (Matrix.schattenNorm_unitary_mul 1 ⟨P1, hP1_mem⟩ Δ)
  have hU01 : Matrix.schattenNorm 1 (P0 * P1 * Δ * (P0 * P1)) = Matrix.schattenNorm 1 Δ :=
    (Matrix.schattenNorm_mul_unitary 1 _ ⟨P0 * P1, hP01_mem⟩).trans
      (Matrix.schattenNorm_unitary_mul 1 ⟨P0 * P1, hP01_mem⟩ Δ)
  have hadd1 := Matrix.schattenNorm_add_le (le_refl (1 : ℝ))
    ((1 / 4 : ℝ) • Δ + (1 / 4 : ℝ) • (P0 * Δ * P0) + (1 / 4 : ℝ) • (P1 * Δ * P1))
    ((1 / 4 : ℝ) • (P0 * P1 * Δ * (P0 * P1)))
  have hadd2 := Matrix.schattenNorm_add_le (le_refl (1 : ℝ))
    ((1 / 4 : ℝ) • Δ + (1 / 4 : ℝ) • (P0 * Δ * P0)) ((1 / 4 : ℝ) • (P1 * Δ * P1))
  have hadd3 := Matrix.schattenNorm_add_le (le_refl (1 : ℝ))
    ((1 / 4 : ℝ) • Δ) ((1 / 4 : ℝ) • (P0 * Δ * P0))
  simp only [schattenNorm_one_real_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    hU0, hU1, hU01] at hadd1 hadd2 hadd3
  linarith

private lemma parityChannelSiteSingle_apply {p : ℕ}
    (A : Matrix (SiteConfig p) (SiteConfig p) ℂ) (a b : SiteConfig p) :
    parityChannelSiteSingle A a b =
      ((1 + siteParitySign a * siteParitySign b) / 2) * A a b := by
  have h := congrFun (congrFun
    (parityChannel_piKronecker (V := Fin 1) (p := p) (fun _ ↦ A)) (fun _ ↦ a)) (fun _ ↦ b)
  simpa only [parityChannel_apply, Matrix.piKronecker_apply, Fin.prod_univ_one] using h.symm

private lemma parityChannelSiteSingle_idem {p : ℕ}
    (A : Matrix (SiteConfig p) (SiteConfig p) ℂ) :
    parityChannelSiteSingle (parityChannelSiteSingle A) = parityChannelSiteSingle A := by
  ext a b; simp only [parityChannelSiteSingle_apply, ← mul_assoc]; congr 1
  rcases siteParitySign_eq_one_or_neg_one a with ha | ha <;>
    rcases siteParitySign_eq_one_or_neg_one b with hb | hb <;> rw [ha, hb] <;> norm_num

private lemma parityChannelSiteSingle_isDensityMatrix {p : ℕ}
    {A : Matrix (SiteConfig p) (SiteConfig p) ℂ} (hA : A.IsDensityMatrix) :
    (parityChannelSiteSingle A).IsDensityMatrix := by
  have hp := parityChannel_isFermionicState (V := Fin 1) (p := p)
    (Matrix.isDensityMatrix_iff.mpr ⟨(Matrix.PosSemidef.piKronecker
        (fun _ : Fin 1 ↦ hA.posSemidef)),
      by rw [Matrix.trace_piKronecker, Fin.prod_univ_one, hA.trace]⟩)
  rw [parityChannel_piKronecker] at hp
  let P : Matrix (SiteConfig p) (SiteConfig p) ℂ := Matrix.diagonal (siteParitySign (p := p))
  have hPH : P.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro a; exact star_siteParitySign a
  have hPsq : P * P = 1 := by
    ext a b; simp only [P, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact siteParitySign_mul_self _
    · rfl
  have heq : parityChannelSiteSingle A = (1 / 2 : ℝ) • (A + P * A * Pᴴ) := by
    ext a b
    simp only [parityChannelSiteSingle_apply, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul, hPH.eq, P, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast; ring
  have hpos : (parityChannelSiteSingle A).PosSemidef := by
    rw [heq]
    exact (hA.posSemidef.add (hA.posSemidef.mul_mul_conjTranspose_same P)).smul (by norm_num)
  have htr : (parityChannelSiteSingle A).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, parityChannelSiteSingle_apply,
      siteParitySign_mul_self]
    convert hA.trace using 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_; norm_num
  exact Matrix.isDensityMatrix_iff.mpr ⟨hpos, htr⟩

/-- A fermionic mode-product state is a tensor product `ω_1 ⊗ ... ⊗ ω_N` of parity-invariant
single-site density matrices on `FockConfig V p`. -/
def IsFermionicModeProductState {V : Type*} [Fintype V] {p : ℕ}
    (σ : Matrix (FockConfig V p) (FockConfig V p) ℂ) : Prop :=
  ∃ ω : V → Matrix (SiteConfig p) (SiteConfig p) ℂ,
    (∀ v, (ω v).IsDensityMatrix ∧ parityChannelSiteSingle (ω v) = ω v) ∧
    σ = Matrix.piKronecker ω

/-- Definitional characterization of `IsFermionicModeProductState`. -/
theorem isFermionicModeProductState_iff {V : Type*} [Fintype V] {p : ℕ}
    (σ : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    IsFermionicModeProductState σ ↔ ∃ ω : V → Matrix (SiteConfig p) (SiteConfig p) ℂ,
      (∀ v, (ω v).IsDensityMatrix ∧ parityChannelSiteSingle (ω v) = ω v) ∧
      σ = Matrix.piKronecker ω := Iff.rfl

/-- Every fermionic mode-product state is a distinguishable product state. -/
theorem IsFermionicModeProductState.isProductState {V : Type*} [Fintype V] {p : ℕ}
    {σ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hσ : IsFermionicModeProductState σ) :
    IsProductState σ := by
  obtain ⟨ω, hω, rfl⟩ := hσ
  exact ⟨ω, fun v ↦ (hω v).1, rfl⟩

/-- Every fermionic mode-product state is totally even (`parityChannel σ = σ`). -/
theorem IsFermionicModeProductState.isTotallyEven {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {σ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hσ : IsFermionicModeProductState σ) :
    IsTotallyEven σ := by
  obtain ⟨ω, hω, rfl⟩ := hσ
  change parityChannel (Matrix.piKronecker ω) = Matrix.piKronecker ω
  rw [parityChannel_piKronecker]
  congr 1; funext v; exact (hω v).2

/-- Every fermionic mode-product state is a physical fermionic state. -/
theorem IsFermionicModeProductState.isFermionicState {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} {σ : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hσ : IsFermionicModeProductState σ) : IsFermionicState σ := by
  have hd : σ.IsDensityMatrix := by
    let _ := LinearOrder.toDecidableEq (α := V)
    exact hσ.isProductState.isDensityMatrix
  have hp := parityChannel_isFermionicState hd
  rwa [show parityChannel σ = σ from hσ.isTotallyEven] at hp

/-- Applying `parityChannel` to any product density matrix yields a fermionic mode-product
state. -/
theorem parityChannel_piKronecker_isFermionicModeProductState {V : Type*} [Fintype V]
    [LinearOrder V] {p : ℕ} {τ : V → Matrix (SiteConfig p) (SiteConfig p) ℂ}
    (hτ : ∀ v, (τ v).IsDensityMatrix) :
    IsFermionicModeProductState (parityChannel (Matrix.piKronecker τ)) :=
  ⟨fun v ↦ parityChannelSiteSingle (τ v),
    fun v ↦ ⟨parityChannelSiteSingle_isDensityMatrix (hτ v), parityChannelSiteSingle_idem (τ v)⟩,
    parityChannel_piKronecker τ⟩

/-- The maximally mixed state is a fermionic mode-product state on any site index type `V`. -/
theorem exists_isFermionicModeProductState (V : Type*) [Fintype V] (p : ℕ) :
    ∃ σ : Matrix (FockConfig V p) (FockConfig V p) ℂ, IsFermionicModeProductState σ := by
  let _ : Nonempty (SiteConfig p) := ⟨fun _ ↦ false⟩
  let ω₀ : Matrix (SiteConfig p) (SiteConfig p) ℂ :=
    ((Fintype.card (SiteConfig p) : ℝ)⁻¹) • (1 : Matrix (SiteConfig p) (SiteConfig p) ℂ)
  have hω₀ : ω₀.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hp₀ : parityChannelSiteSingle ω₀ = ω₀ := by
    ext a b; simp only [parityChannelSiteSingle_apply, ω₀, Matrix.smul_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp only [siteParitySign_mul_self]; norm_num
    · simp [h]
  exact ⟨Matrix.piKronecker (fun _ : V ↦ ω₀), fun _ ↦ ω₀, fun _ ↦ ⟨hω₀, hp₀⟩, rfl⟩

end ModeProductStates

/-! ### Section 2: Two-Local Fermionic Hamiltonians and Ground State Energy -/

section TwoLocalHamiltonians

/-- Canonical oriented edge set `{(i, j) ∈ V × V | i < j ∧ G.Adj i j}` of a graph `G`. -/
def orientedEdges {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter fun q ↦ q.1 < q.2 ∧ G.Adj q.1 q.2

/-- Definitional expansion of `orientedEdges`. -/
theorem orientedEdges_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    orientedEdges G = (Finset.univ ×ˢ Finset.univ).filter fun q ↦ q.1 < q.2 ∧ G.Adj q.1 q.2 := by
  rfl

/-- Membership criterion for `orientedEdges G`. -/
@[simp] theorem mem_orientedEdges {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : V × V} :
    q ∈ orientedEdges G ↔ q.1 < q.2 ∧ G.Adj q.1 q.2 := by
  simp [orientedEdges_def]

private lemma image_mk_orientedEdges {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (orientedEdges G).image (fun q : V × V ↦ s(q.1, q.2)) = G.edgeFinset := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_image, mem_orientedEdges, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Sym2.eq_iff]
    refine ⟨by rintro ⟨⟨a, b⟩, ⟨_, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [hab, hab.symm],
      fun huv ↦ ?_⟩
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact ⟨(u, v), ⟨hlt, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd huv (G.loopless.irrefl u)
    · exact ⟨(v, u), ⟨hgt, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

private lemma injOn_mk_orientedEdges {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Set.InjOn (fun q : V × V ↦ s(q.1, q.2)) ↑(orientedEdges G) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  simp only [Finset.mem_coe, mem_orientedEdges] at h₁ h₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (lt_trans h₁.1 h₂.1) (lt_irrefl _)

/-- `orientedEdges G` has the same cardinality as `G.edgeFinset`. -/
theorem card_orientedEdges {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (orientedEdges G).card = G.edgeFinset.card := by
  rw [← image_mk_orientedEdges G, Finset.card_image_of_injOn (injOn_mk_orientedEdges G)]

private lemma sum_orientedEdges_eq_sum_edgeFinset {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : Sym2 V → ℝ} :
    ∑ q ∈ orientedEdges G, f s(q.1, q.2) = ∑ e ∈ G.edgeFinset, f e := by
  conv_rhs => rw [← image_mk_orientedEdges G]
  exact (Finset.sum_image (injOn_mk_orientedEdges G)).symm

/-- Two-local fermionic Hamiltonian `H = ∑_{(i,j) ∈ orientedEdges G} h_{i,j}` lifted via
`fermionicTwoSiteLift`. -/
def twoLocalHamiltonian {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  ∑ q ∈ (orientedEdges G).attach,
    fermionicTwoSiteLift q.1.1 q.1.2 (ne_of_lt ((mem_orientedEdges G).mp q.2).1) (h q.1.1 q.1.2)

/-- Definitional expansion of `twoLocalHamiltonian`. -/
theorem twoLocalHamiltonian_def {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    twoLocalHamiltonian G h = ∑ q ∈ (orientedEdges G).attach,
      fermionicTwoSiteLift q.1.1 q.1.2 (ne_of_lt ((mem_orientedEdges G).mp q.2).1)
        (h q.1.1 q.1.2) := by
  rfl

/-- Admissibility condition for two-site Hamiltonian terms `h i j` on oriented edges `i < j`:
each term is Hermitian and parity-preserving (commutes with `twoSiteTotalParity`). -/
def IsValidTwoLocalTerms {V : Type*} [Preorder V] {p : ℕ} (G : SimpleGraph V)
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) : Prop :=
  ∀ i j, i < j → G.Adj i j → (h i j).IsHermitian ∧ Commute (h i j) twoSiteTotalParity

/-- Characterization of `IsValidTwoLocalTerms`. -/
theorem isValidTwoLocalTerms_iff {V : Type*} [Preorder V] {p : ℕ} (G : SimpleGraph V)
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    IsValidTwoLocalTerms G h ↔
      ∀ i j, i < j → G.Adj i j → (h i j).IsHermitian ∧ Commute (h i j) twoSiteTotalParity :=
  Iff.rfl

/-- Every two-local Hamiltonian with valid interaction terms is Hermitian. -/
theorem twoLocalHamiltonian_isHermitian {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hvalid : IsValidTwoLocalTerms G h) : (twoLocalHamiltonian G h).IsHermitian := by
  rw [twoLocalHamiltonian_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq := (mem_orientedEdges G).mp q.2
  have hH : (h q.1.1 q.1.2).IsHermitian := (hvalid q.1.1 q.1.2 hq.1 hq.2).1
  rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, hH.eq]

/-- Every two-local Hamiltonian with parity-preserving terms commutes with `totalParity`. -/
theorem commute_twoLocalHamiltonian_totalParity {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hvalid : IsValidTwoLocalTerms G h) :
    Commute (twoLocalHamiltonian G h) totalParity := by
  rw [twoLocalHamiltonian_def]
  refine Commute.sum_left _ _ _ fun q _ ↦ ?_
  have hq := (mem_orientedEdges G).mp q.2
  exact fermionicTwoSiteLift_commute_totalParity q.1.1 q.1.2 (ne_of_lt hq.1)
    (hvalid q.1.1 q.1.2 hq.1 hq.2).2

/-- Real energy expectation value `Re(Tr(H * ρ))` of observable `H` in state `ρ`. -/
def energyExpectation {n : Type*} [Fintype n] (H ρ : Matrix n n ℂ) : ℝ :=
  Complex.re (H * ρ).trace

/-- Definitional expansion of `energyExpectation`. -/
theorem energyExpectation_def {n : Type*} [Fintype n] (H ρ : Matrix n n ℂ) :
    energyExpectation H ρ = Complex.re (H * ρ).trace := by rfl

/-- Evaluation of `energyExpectation` on `H` and `ρ`. -/
@[simp] theorem energyExpectation_apply {n : Type*} [Fintype n] (H ρ : Matrix n n ℂ) :
    energyExpectation H ρ = Complex.re (H * ρ).trace := by rfl

/-- `energyExpectation` is additive in the state argument. -/
theorem energyExpectation_add_right {n : Type*} [Fintype n] (H ρ₁ ρ₂ : Matrix n n ℂ) :
    energyExpectation H (ρ₁ + ρ₂) = energyExpectation H ρ₁ + energyExpectation H ρ₂ := by
  simp [Matrix.mul_add]

/-- `energyExpectation` scales linearly in the state argument under real scalar multiplication. -/
theorem energyExpectation_smul_right {n : Type*} [Fintype n] (H : Matrix n n ℂ)
    (c : ℝ) (ρ : Matrix n n ℂ) :
    energyExpectation H (c • ρ) = c * energyExpectation H ρ := by
  simp [Matrix.mul_smul, Complex.real_smul]

/-- `energyExpectation` distributes over real linear combinations of states. -/
theorem energyExpectation_sum_smul_right {n ι : Type*} [Fintype n] (H : Matrix n n ℂ)
    (s : Finset ι) (w : ι → ℝ) (ρ : ι → Matrix n n ℂ) :
    energyExpectation H (∑ i ∈ s, w i • ρ i) = ∑ i ∈ s, w i * energyExpectation H (ρ i) := by
  simp only [energyExpectation_def, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul]

private lemma abs_energyExpectation_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    |energyExpectation H ρ| ≤ ‖H‖ := by
  rw [energyExpectation_def]
  have h := re_trace_mul_le_opNorm_mul_schattenNorm_one H ρ
  rwa [schattenNorm_one_of_isDensityMatrix hρ, mul_one] at h

/-- Energy expectation of a two-local fermionic Hamiltonian decomposes into a sum over two-site
reduced density matrices. -/
theorem energyExpectation_twoLocalHamiltonian {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    energyExpectation (twoLocalHamiltonian G h) ρ =
      ∑ q ∈ (orientedEdges G).attach,
        Complex.re (h q.1.1 q.1.2 *
          fermionicTwoSiteRdm ρ q.1.1 q.1.2 (ne_of_lt ((mem_orientedEdges G).mp q.2).1)).trace := by
  simp only [energyExpectation_def, twoLocalHamiltonian_def, Finset.sum_mul, Matrix.trace_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.trace_mul_comm, ← trace_fermionicTwoSiteRdm_mul, Matrix.trace_mul_comm]

/-- Fermionic ground state energy `inf { Tr(H ρ) | IsFermionicState ρ }` (Eq. `E_GS`). -/
def groundStateEnergy {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) : ℝ :=
  sInf (energyExpectation H '' {ρ | IsFermionicState ρ})

/-- Definitional expansion of `groundStateEnergy`. -/
theorem groundStateEnergy_def {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    groundStateEnergy H = sInf (energyExpectation H '' {ρ | IsFermionicState ρ}) := by rfl

/-- Minimum mode-product state energy `inf { Tr(H σ) | IsFermionicModeProductState σ }`. -/
def minModeProductEnergy {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) : ℝ :=
  sInf (energyExpectation H '' {σ | IsFermionicModeProductState σ})

/-- Definitional expansion of `minModeProductEnergy`. -/
theorem minModeProductEnergy_def {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    minModeProductEnergy H = sInf (energyExpectation H '' {σ | IsFermionicModeProductState σ}) := by
  rfl

private lemma nonempty_setOf_isFermionicModeProductState (V : Type*) [Fintype V]
    (p : ℕ) : ({σ : Matrix (FockConfig V p) (FockConfig V p) ℂ |
      IsFermionicModeProductState σ}).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_isFermionicModeProductState V p; exact ⟨σ, hσ⟩

private lemma nonempty_setOf_isFermionicState (V : Type*) [Fintype V] [LinearOrder V]
    (p : ℕ) : ({ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ |
      IsFermionicState ρ}).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_isFermionicModeProductState V p; exact ⟨σ, hσ.isFermionicState⟩

private lemma bddBelow_image_isDensityMatrix {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    BddBelow (energyExpectation H '' {ρ | ρ.IsDensityMatrix}) :=
  ⟨-‖H‖, by
    rintro _ ⟨ρ, hρ, rfl⟩
    have h := (abs_le.mp (abs_energyExpectation_le_opNorm H hρ)).1
    linarith⟩

private lemma bddBelow_image_isFermionicState {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    BddBelow (energyExpectation H '' {ρ | IsFermionicState ρ}) :=
  (bddBelow_image_isDensityMatrix H).mono (Set.image_mono fun _ h ↦ h.1)

private lemma bddBelow_image_isFermionicModeProductState {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    BddBelow (energyExpectation H '' {σ | IsFermionicModeProductState σ}) :=
  (bddBelow_image_isFermionicState H).mono (Set.image_mono fun _ h ↦ h.isFermionicState)

/-- Any physical fermionic state has energy at least `groundStateEnergy H`. -/
theorem groundStateEnergy_le_energyExpectation {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) :
    groundStateEnergy H ≤ energyExpectation H ρ :=
  csInf_le (bddBelow_image_isFermionicState H) ⟨ρ, hρ, rfl⟩

/-- Any fermionic mode-product state has energy at least `minModeProductEnergy H`. -/
theorem minModeProductEnergy_le_energyExpectation {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    {σ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hσ : IsFermionicModeProductState σ) :
    minModeProductEnergy H ≤ energyExpectation H σ :=
  csInf_le (bddBelow_image_isFermionicModeProductState H) ⟨σ, hσ, rfl⟩

/-- `groundStateEnergy H ≤ minModeProductEnergy H`. -/
theorem groundStateEnergy_le_minModeProductEnergy {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (H : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    groundStateEnergy H ≤ minModeProductEnergy H :=
  le_csInf ((nonempty_setOf_isFermionicModeProductState V p).image _) <| by
    rintro _ ⟨σ, hσ, rfl⟩; exact groundStateEnergy_le_energyExpectation H hσ.isFermionicState

private lemma paritySymmetrize_props {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {H : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hP : Commute H totalParity)
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : ρ.IsDensityMatrix) :
    let ρs : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
      (1 / 2 : ℝ) • (ρ + totalParity * ρ * totalParity)
    IsFermionicState ρs ∧ energyExpectation H ρs = energyExpectation H ρ := by
  intro ρs
  have hPconj : (totalParity (V := V) (p := p) * ρ * totalParity).PosSemidef := by
    simpa [totalParity_isHermitian.eq] using hρ.posSemidef.mul_mul_conjTranspose_same totalParity
  have hPtr : (totalParity (V := V) (p := p) * ρ * totalParity).trace = 1 := by
    rw [Matrix.trace_mul_cycle, totalParity_mul_self, Matrix.one_mul, hρ.trace]
  have hρsd : ρs.IsDensityMatrix := by
    change ((1 / 2 : ℝ) • (ρ + totalParity * ρ * totalParity)).IsDensityMatrix
    rw [smul_add]
    exact Matrix.convex_setOf_isDensityMatrix hρ
      (Matrix.isDensityMatrix_iff.mpr ⟨hPconj, hPtr⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomm : Commute ρs totalParity := by
    change ρs * totalParity = totalParity * ρs
    dsimp only [ρs]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      totalParity_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc totalParity totalParity, totalParity_mul_self, Matrix.one_mul,
      add_comm]
  have heq : energyExpectation H ρs = energyExpectation H ρ := by
    dsimp only [ρs]
    rw [energyExpectation_smul_right, energyExpectation_add_right, energyExpectation_def,
      energyExpectation_def]
    have htr2 : (H * (totalParity * ρ * totalParity)).trace = (H * ρ).trace := by
      calc (H * (totalParity * ρ * totalParity)).trace
          = (H * totalParity * (ρ * totalParity)).trace := by simp only [Matrix.mul_assoc]
        _ = (totalParity * H * (ρ * totalParity)).trace := by rw [hP.eq]
        _ = (totalParity * ((H * ρ) * totalParity)).trace := by simp only [Matrix.mul_assoc]
        _ = (((H * ρ) * totalParity) * totalParity).trace := Matrix.trace_mul_comm totalParity _
        _ = (H * ρ * (totalParity * totalParity)).trace := by simp only [Matrix.mul_assoc]
        _ = (H * ρ).trace := by rw [totalParity_mul_self, Matrix.mul_one]
    rw [htr2]; ring
  exact ⟨⟨hρsd, hcomm⟩, heq⟩

/-- Every Hermitian, parity-preserving operator `H` attains its `groundStateEnergy` at a physical
fermionic state `ρ₀`, and its fermionic ground state energy coincides with the unconstrained
ground state energy over all density matrices. -/
theorem exists_isFermionicState_groundState {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {H : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hH : H.IsHermitian) (hP : Commute H totalParity) :
    (∃ ρ₀ : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      IsFermionicState ρ₀ ∧ energyExpectation H ρ₀ = groundStateEnergy H) ∧
      groundStateEnergy H = sInf (energyExpectation H '' {ρ | ρ.IsDensityMatrix}) := by
  let S := FockConfig V p
  have _hne : Nonempty S := ⟨fun _ _ ↦ false⟩
  obtain ⟨i₀, hi₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  let v : S → ℂ := ⇑(hH.eigenvectorBasis i₀)
  let ρ_eig : Matrix S S ℂ := Matrix.vecMulVec v (star v)
  have hvnorm : ∑ x : S, star (v x) * v x = 1 := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 i₀
    have h1' : ⟪hH.eigenvectorBasis i₀, hH.eigenvectorBasis i₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h1]; norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1'
    simpa [v, mul_comm] using h1'
  have hρ_pos : ρ_eig.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hρ_tr : ρ_eig.trace = 1 := by
    simpa [ρ_eig, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      mul_comm] using hvnorm
  have hρ_dm : ρ_eig.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hρ_pos, hρ_tr⟩
  have hH_mul_v : H *ᵥ v = (hH.eigenvalues i₀ : ℂ) • v := by
    simpa [v, Complex.coe_algebraMap] using hH.mulVec_eigenvectorBasis i₀
  have hE_eig : energyExpectation H ρ_eig = hH.eigenvalues i₀ := by
    rw [energyExpectation_def]
    have hmul : H * ρ_eig = ((hH.eigenvalues i₀ : ℂ)) • ρ_eig := by
      ext x y
      simp only [Matrix.mul_apply, ρ_eig, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ z : S, H x z * (v z * star (v) y)
          = (∑ z : S, H x z * v z) * star (v) y := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ((hH.eigenvalues i₀ : ℂ) * v x) * star (v) y := by
              have hx := congrFun hH_mul_v x
              simpa [Matrix.mulVec, dotProduct] using congrArg (· * star (v) y) hx
        _ = (hH.eigenvalues i₀ : ℂ) * (v x * star (v) y) := by ring
    rw [hmul, Matrix.trace_smul, hρ_tr, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hlb : ∀ ρ : Matrix S S ℂ, ρ.IsDensityMatrix →
      hH.eigenvalues i₀ ≤ energyExpectation H ρ := fun ρ hρ ↦ by
    let U : Matrix S S ℂ := (hH.eigenvectorUnitary : Matrix S S ℂ)
    let ρ' : Matrix S S ℂ := Uᴴ * ρ * U
    have hρ'pos : ρ'.PosSemidef := hρ.posSemidef.conjTranspose_mul_mul_same U
    have hU1 : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
    have hρ'tr : ρ'.trace = 1 := by
      rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul, hρ.trace]
    have hUconj : Uᴴ * H * U = Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) := by
      have hc := hH.conjStarAlgAut_star_eigenvectorUnitary
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hc
    have htr : (H * ρ).trace = (Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * ρ').trace := by
      have hρ_eq : U * ρ' * Uᴴ = ρ := by
        calc U * ρ' * Uᴴ = (U * Uᴴ) * ρ * (U * Uᴴ) := by simp only [ρ', Matrix.mul_assoc]
          _ = ρ := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      calc (H * ρ).trace = (H * (U * ρ' * Uᴴ)).trace := by rw [hρ_eq]
        _ = (Uᴴ * (H * (U * ρ'))).trace := by
            rw [← Matrix.mul_assoc H (U * ρ') Uᴴ, Matrix.trace_mul_comm]
        _ = ((Uᴴ * H * U) * ρ').trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * ρ').trace := by rw [hUconj]
    have hsum : energyExpectation H ρ =
        ∑ i : S, hH.eigenvalues i * Complex.re (ρ' i i) := by
      rw [energyExpectation_def, htr]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply,
        Complex.re_sum, Complex.re_ofReal_mul]
      rfl
    have hdiag_nn : ∀ i : S, 0 ≤ Complex.re (ρ' i i) := fun i ↦
      (Complex.le_def.mp hρ'pos.diag_nonneg).1
    have hdiag_sum : ∑ i : S, Complex.re (ρ' i i) = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using congrArg Complex.re hρ'tr
    calc hH.eigenvalues i₀ = ∑ i : S, hH.eigenvalues i₀ * Complex.re (ρ' i i) := by
          rw [← Finset.mul_sum, hdiag_sum, mul_one]
      _ ≤ ∑ i : S, hH.eigenvalues i * Complex.re (ρ' i i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi₀.2 i (Finset.mem_univ _))
            (hdiag_nn i)
      _ = energyExpectation H ρ := hsum.symm
  have hsym := paritySymmetrize_props hP hρ_dm
  let ρ₀ := (1 / 2 : ℝ) • (ρ_eig + totalParity * ρ_eig * totalParity)
  have hρ₀_ferm : IsFermionicState ρ₀ := hsym.1
  have hρ₀_eq : energyExpectation H ρ₀ = energyExpectation H ρ_eig := hsym.2
  have hgs_eq : groundStateEnergy H = hH.eigenvalues i₀ := by
    refine le_antisymm ?_ (le_csInf ((nonempty_setOf_isFermionicState V p).image _) ?_)
    · exact (groundStateEnergy_le_energyExpectation H hρ₀_ferm).trans_eq (hρ₀_eq.trans hE_eig)
    · rintro _ ⟨ρ, hρ, rfl⟩; exact hlb ρ hρ.1
  have hall_eq : sInf (energyExpectation H '' {ρ | ρ.IsDensityMatrix}) = hH.eigenvalues i₀ := by
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨ρ_eig, hρ_dm, rfl⟩⟩ ?_)
    · exact (csInf_le (bddBelow_image_isDensityMatrix H) ⟨ρ_eig, hρ_dm, rfl⟩).trans_eq hE_eig
    · rintro _ ⟨ρ, hρ, rfl⟩; exact hlb ρ hρ
  exact ⟨⟨ρ₀, hρ₀_ferm, hρ₀_eq.trans (hE_eig.trans hgs_eq.symm)⟩, hgs_eq.trans hall_eq.symm⟩

end TwoLocalHamiltonians

end Papers.arxiv_2410_08322
