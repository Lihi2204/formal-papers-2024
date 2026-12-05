module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aloïs Duguet, Margarida Carvalho, Gabriele
   Dragotto, Sandra Ulrich Ngueveu, "Computing Approximate Nash Equilibria for Integer
   Programming Games", arXiv:2402.04250, https://arxiv.org/abs/2402.04250, DOI:
   https://doi.org/10.1007/s11590-025-02221-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.MixedExtension
public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.Defs
public import PaperLib.Optimization.PiecewiseLinear.Approximation

/-!
# Integer Programming Games, Absolute Approximations, and Mixed Equilibria

Foundational definitions of Duguet, Carvalho, Dragotto, and Ngueveu, *Computing Approximate Nash
Equilibria for Integer Programming Games* (`arXiv:2402.04250`):

1. **Games & coordinates**: `MixedIntLinearGame`, `IntegerProgrammingGame`,
   `IntegerProgrammingGame.toMixedIntLinearGame`, `contIntEquiv`, strategy/profile/mixed-strategy
   sets, and expected payoffs.
2. **Regularity & rationality**: closedness, Borel measurability, box compactness,
   `Matrix.IsRational`, and `TauCeti.IsRationalPolyhedron`.
3. **Strict absolute approximations**: `HasStrictAbsApproxOn`.
4. **Mixed $\delta$-Nash and exact Nash equilibria**: `IsMixedEpsNashEquilibrium` and
   `IsMixedNashEquilibrium` with zero-error, monotonicity, pure-deviation
   (`Eq. \eqref{eq:equilibrium}`), and Dirac bridges.
5. **Concrete IPG witness**: `twoPlayerMixedIntGame` and `twoPlayerMixedIntGame_witness`.

## Main declarations

Inside `namespace Papers.arxiv_2402_04250`:
- `MixedIntLinearGame`, `IntegerProgrammingGame`, `IntegerProgrammingGame.toMixedIntLinearGame`,
  `contIntEquiv`, `contIntEquiv_apply`, `contIntEquiv_symm_apply`.
- `MixedIntLinearGame.strategySet`, `MixedIntLinearGame.profileSet`,
  `MixedIntLinearGame.mixedStrategySet`, `MixedIntLinearGame.expectedPayoff`,
  `MixedIntLinearGame.isClosed_strategySet`, `MixedIntLinearGame.measurableSet_strategySet`,
  `MixedIntLinearGame.isCompact_strategySet_of_subset_box`.
- `IntegerProgrammingGame.strategySet`, `IntegerProgrammingGame.profileSet`,
  `IntegerProgrammingGame.mixedStrategySet`, `IntegerProgrammingGame.expectedPayoff`,
  `IntegerProgrammingGame.isClosed_strategySet`, `IntegerProgrammingGame.measurableSet_strategySet`,
  `IntegerProgrammingGame.isCompact_strategySet_of_subset_box`,
  `IntegerProgrammingGame.isRational_matrix_toMixedIntLinearGame`,
  `IntegerProgrammingGame.isRationalPolyhedron_halfspace_ipg`.
- `HasStrictAbsApproxOn`, `hasStrictAbsApproxOn_def`, `hasStrictAbsApproxOn_iff`,
  `HasStrictAbsApproxOn.isAbsApproxOn`.
- `MixedIntLinearGame.IsMixedEpsNashEquilibrium`, `MixedIntLinearGame.IsMixedNashEquilibrium`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_zero_iff`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_mono_eps`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_iff_eq_equilibrium_of_integrable`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_iff_eq_equilibrium`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_diracProba_iff`, and matching
  `IntegerProgrammingGame.*` declarations.
- `twoPlayerMixedIntGame`, `twoPlayerMixedIntGame_witness`.

## Source correspondence

Formalizes `main.tex` lines 129–204:
- Definition 1 (`\label{def:IPG}`, `\eqref{Player_p_problem}`): `MixedIntLinearGame`,
  `IntegerProgrammingGame`, `toMixedIntLinearGame`, `contIntEquiv`, `strategySet`, `profileSet`,
  `mixedStrategySet`, `expectedPayoff`, `isClosed_strategySet`, `measurableSet_strategySet`,
  `isCompact_strategySet_of_subset_box`, `isRational_matrix_toMixedIntLinearGame`,
  `isRationalPolyhedron_halfspace_ipg`.
- Definition 2: `HasStrictAbsApproxOn`, `hasStrictAbsApproxOn_def`,
  `hasStrictAbsApproxOn_iff`, `HasStrictAbsApproxOn.isAbsApproxOn`.
- Definition 3 (`\label{def:NE}`, `\eqref{eq:equilibrium}`): `IsMixedEpsNashEquilibrium`,
  `IsMixedNashEquilibrium`, `isMixedEpsNashEquilibrium_zero_iff`,
  `isMixedEpsNashEquilibrium_mono_eps`,
  `isMixedEpsNashEquilibrium_iff_eq_equilibrium_of_integrable`,
  `isMixedEpsNashEquilibrium_iff_eq_equilibrium`, `isMixedEpsNashEquilibrium_diracProba_iff`.

## Formalization Notes

- **Eq. `\eqref{eq:equilibrium}` (`main.tex` line 194)**: The left-hand side prints
  $\Pi^p(\hat{\sigma}^i; \hat{\sigma}^{-i})$ with superscript $i$ instead of $p$; the formalized
  statement uses player index $p$ matching "for any player $p \in M$".
-/

@[expose] public section

namespace Papers.arxiv_2402_04250

open MeasureTheory
open GameTheory (prodMixedMeasure)
open scoped Matrix

/-! ### Continuous-integer coordinate equivalence -/

section CoordinateEquiv

/-- Equivalence between continuous-integer pairs `(x_c, x_i) ∈ ℝ^{nCont} × ℤ^{nInt}` and
mixed-integer vectors in `(Fin nCont ⊕ Fin nInt) → ℝ` integral on `Sum.inr` coordinates. -/
noncomputable def contIntEquiv (nCont nInt : ℕ) :
    (Fin nCont → ℝ) × (Fin nInt → ℤ) ≃
      {x : Fin nCont ⊕ Fin nInt → ℝ //
        x ∈ mixedIntPoints (Set.range (Sum.inr : Fin nInt → Fin nCont ⊕ Fin nInt))} where
  toFun p := ⟨Sum.elim p.1 (fun j ↦ (p.2 j : ℝ)), fun i hi ↦ by
    rcases hi with ⟨j, rfl⟩; exact ⟨p.2 j, rfl⟩⟩
  invFun x := (fun i ↦ x.1 (Sum.inl i), fun j ↦ ⌊x.1 (Sum.inr j)⌋)
  left_inv p := by ext i <;> simp
  right_inv x := by
    ext i
    cases i with
    | inl j => rfl
    | inr j => obtain ⟨z, hz⟩ := x.2 (Sum.inr j) ⟨j, rfl⟩; simp [← hz]

/-- Pointwise evaluation of `contIntEquiv` in `(Fin nCont ⊕ Fin nInt) → ℝ`. -/
@[simp, grind =] theorem contIntEquiv_apply (nCont nInt : ℕ)
    (p : (Fin nCont → ℝ) × (Fin nInt → ℤ)) :
    ((contIntEquiv nCont nInt p : Fin nCont ⊕ Fin nInt → ℝ)) =
      Sum.elim p.1 (fun j ↦ (p.2 j : ℝ)) := rfl

/-- Explicit inverse formula for `contIntEquiv.symm`. -/
@[simp, grind =] theorem contIntEquiv_symm_apply (nCont nInt : ℕ)
    (x : {x : Fin nCont ⊕ Fin nInt → ℝ //
      x ∈ mixedIntPoints (Set.range (Sum.inr : Fin nInt → Fin nCont ⊕ Fin nInt))}) :
    (contIntEquiv nCont nInt).symm x = (fun i ↦ x.1 (Sum.inl i), fun j ↦ ⌊x.1 (Sum.inr j)⌋) :=
  rfl

/-- Casting integer coordinates of `(contIntEquiv nCont nInt).symm x` to `ℝ` recovers `x.1`. -/
theorem contIntEquiv_symm_snd_cast (nCont nInt : ℕ)
    (x : {x : Fin nCont ⊕ Fin nInt → ℝ //
      x ∈ mixedIntPoints (Set.range (Sum.inr : Fin nInt → Fin nCont ⊕ Fin nInt))})
    (j : Fin nInt) : (((contIntEquiv nCont nInt).symm x).2 j : ℝ) = x.1 (Sum.inr j) := by
  obtain ⟨z, hz⟩ := x.2 (Sum.inr j) ⟨j, rfl⟩; simp [← hz]

end CoordinateEquiv

/-! ### Mixed-integer linear games and integer programming games -/

section GameStructures

/-- Simultaneous complete-information game among a finite player set `M` with real linear
constraints `A p *ᵥ x ≤ b p`, `Sum.inr` integrality, and payoffs `payoff p`. -/
structure MixedIntLinearGame (M : Type*) [Fintype M] where
  /-- Number of continuous decision variables for each player `p`. -/
  nCont : M → ℕ
  /-- Number of integer decision variables for each player `p`. -/
  nInt : M → ℕ
  /-- Number of linear inequality constraints for each player `p`. -/
  nCons : M → ℕ
  /-- Real constraint matrix `A^p` for each player `p`. -/
  A : ∀ p, Matrix (Fin (nCons p)) (Fin (nCont p) ⊕ Fin (nInt p)) ℝ
  /-- Real right-hand side vector `b^p` for each player `p`. -/
  b : ∀ p, Fin (nCons p) → ℝ
  /-- Payoff function `Π^p` of each player `p` evaluated on strategy profiles. -/
  payoff : M → (∀ q, Fin (nCont q) ⊕ Fin (nInt q) → ℝ) → ℝ

/-- Integer programming game (IPG) among a finite player set `M` with rational constraint matrices
`A p` and rational right-hand sides `b p`. -/
structure IntegerProgrammingGame (M : Type*) [Fintype M] where
  /-- Number of continuous decision variables for each player `p`. -/
  nCont : M → ℕ
  /-- Number of integer decision variables for each player `p`. -/
  nInt : M → ℕ
  /-- Number of linear inequality constraints for each player `p`. -/
  nCons : M → ℕ
  /-- Rational constraint matrix `A^p` for each player `p`. -/
  A : ∀ p, Matrix (Fin (nCons p)) (Fin (nCont p) ⊕ Fin (nInt p)) ℚ
  /-- Rational right-hand side vector `b^p` for each player `p`. -/
  b : ∀ p, Fin (nCons p) → ℚ
  /-- Payoff function `Π^p` of each player `p` evaluated on strategy profiles. -/
  payoff : M → (∀ q, Fin (nCont q) ⊕ Fin (nInt q) → ℝ) → ℝ

namespace IntegerProgrammingGame

variable {M : Type*} [Fintype M]

/-- View an `IntegerProgrammingGame` as a `MixedIntLinearGame` by casting `A p` and `b p` to
`ℝ`. -/
def toMixedIntLinearGame (G : IntegerProgrammingGame M) : MixedIntLinearGame M where
  nCont := G.nCont; nInt := G.nInt; nCons := G.nCons
  A p := (G.A p).map (Rat.cast : ℚ → ℝ); b p i := (G.b p i : ℝ); payoff := G.payoff

/-- Definitional equality for `IntegerProgrammingGame.toMixedIntLinearGame`. -/
theorem toMixedIntLinearGame_def (G : IntegerProgrammingGame M) :
    G.toMixedIntLinearGame =
      { nCont := G.nCont, nInt := G.nInt, nCons := G.nCons,
        A := fun p ↦ (G.A p).map (Rat.cast : ℚ → ℝ),
        b := fun p i ↦ (G.b p i : ℝ), payoff := G.payoff } := rfl

/-- Every constraint matrix of `G.toMixedIntLinearGame` is rational (`Matrix.IsRational`). -/
theorem isRational_matrix_toMixedIntLinearGame (G : IntegerProgrammingGame M) (p : M) :
    PaperLib.Matrix.IsRational (G.toMixedIntLinearGame.A p) :=
  PaperLib.Matrix.isRational_map_ratCast (G.A p)

/-- The half-space polyhedron `{x | A^p x ≤ b^p}` of player `p` in an `IntegerProgrammingGame`
is a `TauCeti.IsRationalPolyhedron` for `Pi.isIntegralLatticeInt`. -/
theorem isRationalPolyhedron_halfspace_ipg (G : IntegerProgrammingGame M) (p : M) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin (G.nCont p) ⊕ Fin (G.nInt p)))
      ((G.toMixedIntLinearGame.A p).halfspacePolyhedron (G.toMixedIntLinearGame.b p)) :=
  isRationalPolyhedron_rat_halfspacePolyhedron (G.A p) (G.b p)

end IntegerProgrammingGame

end GameStructures

/-! ### Strategy sets, mixed strategies, and expected payoffs -/

namespace MixedIntLinearGame

variable {M : Type*} [Fintype M]

/-- Feasible pure strategy set `X^p` of player `p` in `G`. -/
def strategySet (G : MixedIntLinearGame M) (p : M) :
    Set (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) :=
  PaperLib.Optimization.mixedIntFeasibleSet (G.A p) (Set.range Sum.inr) (G.b p)
/-- Definitional equality for `MixedIntLinearGame.strategySet`. -/
theorem strategySet_def (G : MixedIntLinearGame M) (p : M) :
    G.strategySet p =
      PaperLib.Optimization.mixedIntFeasibleSet (G.A p) (Set.range Sum.inr) (G.b p) := rfl
/-- Membership characterization for `MixedIntLinearGame.strategySet`. -/
@[simp, grind =] theorem mem_strategySet_iff (G : MixedIntLinearGame M) (p : M)
    {x : Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ} : x ∈ G.strategySet p ↔
      G.A p *ᵥ x ≤ G.b p ∧ ∀ j : Fin (G.nInt p), ∃ z : ℤ, (z : ℝ) = x (Sum.inr j) := by
  rw [strategySet_def, PaperLib.Optimization.mixedIntFeasibleSet_def]
  simp only [Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff, mixedIntPoints,
    Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Cartesian product `X = ∏ p, X^p` of feasible pure strategy profiles in `G`. -/
def profileSet (G : MixedIntLinearGame M) :
    Set (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) := Set.pi Set.univ G.strategySet
/-- Definitional equality for `MixedIntLinearGame.profileSet`. -/
theorem profileSet_def (G : MixedIntLinearGame M) :
    G.profileSet = Set.pi Set.univ G.strategySet := rfl
/-- Membership characterization for `MixedIntLinearGame.profileSet`. -/
@[grind =] theorem mem_profileSet_iff (G : MixedIntLinearGame M)
    {x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ} :
    x ∈ G.profileSet ↔ ∀ p, x p ∈ G.strategySet p := by
  simp only [profileSet_def, Set.mem_pi, Set.mem_univ, forall_const]

/-- Mixed strategy space `Δ^p` of probability measures supported on `G.strategySet p`. -/
def mixedStrategySet (G : MixedIntLinearGame M) (p : M) :
    Set (ProbabilityMeasure (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ)) :=
  ProbabilityMeasure.SupportedOn (G.strategySet p)
/-- Definitional equality for `MixedIntLinearGame.mixedStrategySet`. -/
theorem mixedStrategySet_def (G : MixedIntLinearGame M) (p : M) :
    G.mixedStrategySet p = ProbabilityMeasure.SupportedOn (G.strategySet p) := rfl
/-- Membership characterization for `MixedIntLinearGame.mixedStrategySet`. -/
@[simp, grind =] theorem mem_mixedStrategySet_iff (G : MixedIntLinearGame M) (p : M)
    {μ : ProbabilityMeasure (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ)} :
    μ ∈ G.mixedStrategySet p ↔ (μ : Measure _) (G.strategySet p)ᶜ = 0 :=
  ProbabilityMeasure.mem_supportedOn_iff

/-- Expected payoff `Π^p(σ^p; σ^{-p})` of player `p` under mixed strategy profile `σ`. -/
noncomputable def expectedPayoff (G : MixedIntLinearGame M) (p : M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) : ℝ :=
  GameTheory.expectedPayoff G.payoff p σ
/-- Definitional equality for `MixedIntLinearGame.expectedPayoff`. -/
theorem expectedPayoff_def (G : MixedIntLinearGame M) (p : M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.expectedPayoff p σ = GameTheory.expectedPayoff G.payoff p σ := rfl
/-- Pointwise evaluation of `MixedIntLinearGame.expectedPayoff`. -/
@[grind =] theorem expectedPayoff_apply (G : MixedIntLinearGame M) (p : M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.expectedPayoff p σ = GameTheory.expectedPayoff G.payoff p σ := rfl
/-- Expected payoff at a profile of Dirac point masses equals the pure payoff. -/
@[simp] theorem expectedPayoff_diracProba (G : MixedIntLinearGame M) (p : M)
    (x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) :
    G.expectedPayoff p (fun q ↦ diracProba (x q)) = G.payoff p x :=
  GameTheory.expectedPayoff_diracProba G.payoff p x

/-- Every strategy set `G.strategySet p` is closed in the product topology. -/
theorem isClosed_strategySet (G : MixedIntLinearGame M) (p : M) : IsClosed (G.strategySet p) :=
  PaperLib.Optimization.isClosed_mixedIntFeasibleSet (G.A p) (Set.range Sum.inr) (G.b p)
/-- Every strategy set `G.strategySet p` is Borel measurable. -/
theorem measurableSet_strategySet (G : MixedIntLinearGame M) (p : M) :
    MeasurableSet (G.strategySet p) := (G.isClosed_strategySet p).measurableSet
/-- Every strategy set `G.strategySet p` contained in a compact coordinate box is compact. -/
theorem isCompact_strategySet_of_subset_box (G : MixedIntLinearGame M) (p : M)
    {ℓ u : Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hsub : G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ j) (u j)) :
    IsCompact (G.strategySet p) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (G.isClosed_strategySet p) hsub

end MixedIntLinearGame

namespace IntegerProgrammingGame

variable {M : Type*} [Fintype M]

/-- Feasible pure strategy set `X^p` of player `p` in an `IntegerProgrammingGame`. -/
def strategySet (G : IntegerProgrammingGame M) (p : M) :
    Set (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) := G.toMixedIntLinearGame.strategySet p
/-- Definitional equality for `IntegerProgrammingGame.strategySet`. -/
theorem strategySet_def (G : IntegerProgrammingGame M) (p : M) :
    G.strategySet p = G.toMixedIntLinearGame.strategySet p := rfl
/-- Membership characterization for `IntegerProgrammingGame.strategySet`. -/
@[simp, grind =] theorem mem_strategySet_iff (G : IntegerProgrammingGame M) (p : M)
    {x : Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ} : x ∈ G.strategySet p ↔
      (G.A p).map (Rat.cast : ℚ → ℝ) *ᵥ x ≤ (fun i ↦ (G.b p i : ℝ)) ∧
        ∀ j : Fin (G.nInt p), ∃ z : ℤ, (z : ℝ) = x (Sum.inr j) :=
  G.toMixedIntLinearGame.mem_strategySet_iff p

/-- Cartesian product `X = ∏ p, X^p` of feasible pure strategy profiles in `G`. -/
def profileSet (G : IntegerProgrammingGame M) :
    Set (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) := G.toMixedIntLinearGame.profileSet
/-- Definitional equality for `IntegerProgrammingGame.profileSet`. -/
theorem profileSet_def (G : IntegerProgrammingGame M) :
    G.profileSet = G.toMixedIntLinearGame.profileSet := rfl
/-- Membership characterization for `IntegerProgrammingGame.profileSet`. -/
@[grind =] theorem mem_profileSet_iff (G : IntegerProgrammingGame M)
    {x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ} :
    x ∈ G.profileSet ↔ ∀ p, x p ∈ G.strategySet p := G.toMixedIntLinearGame.mem_profileSet_iff

/-- Mixed strategy space `Δ^p` of probability measures supported on `G.strategySet p`. -/
def mixedStrategySet (G : IntegerProgrammingGame M) (p : M) :
    Set (ProbabilityMeasure (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ)) :=
  G.toMixedIntLinearGame.mixedStrategySet p
/-- Definitional equality for `IntegerProgrammingGame.mixedStrategySet`. -/
theorem mixedStrategySet_def (G : IntegerProgrammingGame M) (p : M) :
    G.mixedStrategySet p = G.toMixedIntLinearGame.mixedStrategySet p := rfl
/-- Membership characterization for `IntegerProgrammingGame.mixedStrategySet`. -/
@[simp, grind =] theorem mem_mixedStrategySet_iff (G : IntegerProgrammingGame M) (p : M)
    {μ : ProbabilityMeasure (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ)} :
    μ ∈ G.mixedStrategySet p ↔ (μ : Measure _) (G.strategySet p)ᶜ = 0 :=
  G.toMixedIntLinearGame.mem_mixedStrategySet_iff p

/-- Expected payoff `Π^p(σ^p; σ^{-p})` of player `p` under mixed strategy profile `σ`. -/
noncomputable def expectedPayoff (G : IntegerProgrammingGame M) (p : M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) : ℝ :=
  G.toMixedIntLinearGame.expectedPayoff p σ
/-- Definitional equality for `IntegerProgrammingGame.expectedPayoff`. -/
theorem expectedPayoff_def (G : IntegerProgrammingGame M) (p : M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.expectedPayoff p σ = G.toMixedIntLinearGame.expectedPayoff p σ := rfl
/-- Pointwise evaluation of `IntegerProgrammingGame.expectedPayoff`. -/
@[grind =] theorem expectedPayoff_apply (G : IntegerProgrammingGame M) (p : M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.expectedPayoff p σ = GameTheory.expectedPayoff G.payoff p σ := rfl
/-- Expected payoff at a profile of Dirac point masses equals the pure payoff. -/
@[simp] theorem expectedPayoff_diracProba (G : IntegerProgrammingGame M) (p : M)
    (x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) :
    G.expectedPayoff p (fun q ↦ diracProba (x q)) = G.payoff p x :=
  G.toMixedIntLinearGame.expectedPayoff_diracProba p x

/-- Every strategy set `G.strategySet p` of an integer programming game is closed. -/
theorem isClosed_strategySet (G : IntegerProgrammingGame M) (p : M) :
    IsClosed (G.strategySet p) := G.toMixedIntLinearGame.isClosed_strategySet p
/-- Every strategy set `G.strategySet p` of an integer programming game is Borel measurable. -/
theorem measurableSet_strategySet (G : IntegerProgrammingGame M) (p : M) :
    MeasurableSet (G.strategySet p) := G.toMixedIntLinearGame.measurableSet_strategySet p
/-- Every strategy set `G.strategySet p` contained in a compact coordinate box is compact. -/
theorem isCompact_strategySet_of_subset_box (G : IntegerProgrammingGame M) (p : M)
    {ℓ u : Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hsub : G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ j) (u j)) :
    IsCompact (G.strategySet p) := G.toMixedIntLinearGame.isCompact_strategySet_of_subset_box p hsub

end IntegerProgrammingGame

/-! ### Strict absolute approximation -/

section StrictAbsApprox

variable {α : Type*}

/-- Function `fHat` strictly `δ`-absolutely approximates `f` on `X` (`0 < δ` and
`∀ x ∈ X, |f x - fHat x| ≤ δ`). -/
def HasStrictAbsApproxOn (f fHat : α → ℝ) (X : Set α) (δ : ℝ) : Prop :=
  0 < δ ∧ Optimization.IsAbsApproxOn f fHat X δ
/-- Definitional equality for `HasStrictAbsApproxOn`. -/
theorem hasStrictAbsApproxOn_def (f fHat : α → ℝ) (X : Set α) (δ : ℝ) :
    HasStrictAbsApproxOn f fHat X δ = (0 < δ ∧ Optimization.IsAbsApproxOn f fHat X δ) := rfl
/-- Pointwise characterization of `HasStrictAbsApproxOn`. -/
@[simp, grind =] theorem hasStrictAbsApproxOn_iff (f fHat : α → ℝ) (X : Set α) (δ : ℝ) :
    HasStrictAbsApproxOn f fHat X δ ↔ 0 < δ ∧ ∀ x ∈ X, |f x - fHat x| ≤ δ := by
  rw [hasStrictAbsApproxOn_def, Optimization.isAbsApproxOn_iff]
/-- Every strict `δ`-absolute approximation satisfies `Optimization.IsAbsApproxOn`. -/
theorem HasStrictAbsApproxOn.isAbsApproxOn {f fHat : α → ℝ} {X : Set α} {δ : ℝ}
    (h : HasStrictAbsApproxOn f fHat X δ) : Optimization.IsAbsApproxOn f fHat X δ := h.2
/-- Every strict `δ`-absolute approximation has strictly positive tolerance `0 < δ`. -/
theorem HasStrictAbsApproxOn.pos {f fHat : α → ℝ} {X : Set α} {δ : ℝ}
    (h : HasStrictAbsApproxOn f fHat X δ) : 0 < δ := h.1

end StrictAbsApprox

/-! ### Mixed δ-Nash and exact Nash equilibria -/

namespace MixedIntLinearGame

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Mixed `δ`-Nash equilibrium of `G`. -/
def IsMixedEpsNashEquilibrium (G : MixedIntLinearGame M) (δ : ℝ)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) : Prop :=
  GameTheory.IsMixedEpsNashEquilibriumOn G.strategySet G.payoff δ σ
/-- Definitional equality for `MixedIntLinearGame.IsMixedEpsNashEquilibrium`. -/
theorem isMixedEpsNashEquilibrium_def (G : MixedIntLinearGame M) (δ : ℝ)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedEpsNashEquilibrium δ σ =
      GameTheory.IsMixedEpsNashEquilibriumOn G.strategySet G.payoff δ σ := rfl
/-- Logical characterization of `MixedIntLinearGame.IsMixedEpsNashEquilibrium`. -/
@[grind =] theorem isMixedEpsNashEquilibrium_iff (G : MixedIntLinearGame M) (δ : ℝ)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedEpsNashEquilibrium δ σ ↔ (∀ p, σ p ∈ G.mixedStrategySet p) ∧
      ∀ p, ∀ τ ∈ G.mixedStrategySet p,
        G.expectedPayoff p (Function.update σ p τ) ≤ G.expectedPayoff p σ + δ :=
  GameTheory.isMixedEpsNashEquilibriumOn_iff

/-- Exact mixed Nash equilibrium of `G`. -/
def IsMixedNashEquilibrium (G : MixedIntLinearGame M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) : Prop :=
  GameTheory.IsMixedNashEquilibriumOn G.strategySet G.payoff σ
/-- Definitional equality for `MixedIntLinearGame.IsMixedNashEquilibrium`. -/
theorem isMixedNashEquilibrium_def (G : MixedIntLinearGame M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedNashEquilibrium σ = GameTheory.IsMixedNashEquilibriumOn G.strategySet G.payoff σ := rfl
/-- Logical characterization of `MixedIntLinearGame.IsMixedNashEquilibrium`. -/
theorem isMixedNashEquilibrium_iff (G : MixedIntLinearGame M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedNashEquilibrium σ ↔ (∀ p, σ p ∈ G.mixedStrategySet p) ∧
      ∀ p, ∀ τ ∈ G.mixedStrategySet p,
        G.expectedPayoff p (Function.update σ p τ) ≤ G.expectedPayoff p σ := by
  simp only [isMixedNashEquilibrium_def, GameTheory.isMixedNashEquilibriumOn_iff,
    mixedStrategySet_def, expectedPayoff_def, GameTheory.expectedPayoff_def,
    GameTheory.prodMixedMeasure_def]

/-- A mixed `0`-Nash equilibrium coincides with an exact mixed Nash equilibrium. -/
@[simp] theorem isMixedEpsNashEquilibrium_zero_iff (G : MixedIntLinearGame M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedEpsNashEquilibrium 0 σ ↔ G.IsMixedNashEquilibrium σ :=
  GameTheory.isMixedEpsNashEquilibriumOn_zero_iff
/-- Monotonicity of `IsMixedEpsNashEquilibrium` in the approximation tolerance `δ`. -/
theorem isMixedEpsNashEquilibrium_mono_eps (G : MixedIntLinearGame M) {δ₁ δ₂ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (h : G.IsMixedEpsNashEquilibrium δ₁ σ) (hδ : δ₁ ≤ δ₂) :
    G.IsMixedEpsNashEquilibrium δ₂ σ := GameTheory.IsMixedEpsNashEquilibriumOn.mono_eps h hδ
/-- Pure-deviation characterization of `IsMixedEpsNashEquilibrium` under explicit integrability. -/
theorem isMixedEpsNashEquilibrium_iff_eq_equilibrium_of_integrable (G : MixedIntLinearGame M)
    {δ : ℝ} {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hint : ∀ p, ∀ τ ∈ G.mixedStrategySet p,
      Integrable (G.payoff p) (prodMixedMeasure (Function.update σ p τ))) :
    G.IsMixedEpsNashEquilibrium δ σ ↔ (∀ p, σ p ∈ G.mixedStrategySet p) ∧
      ∀ p, ∀ xbar ∈ G.strategySet p,
        G.expectedPayoff p (Function.update σ p (diracProba xbar)) ≤ G.expectedPayoff p σ + δ :=
  GameTheory.isMixedEpsNashEquilibriumOn_iff_pure_of_integrable hint
/-- Pure-deviation characterization of `IsMixedEpsNashEquilibrium` when payoffs are strongly
measurable and bounded on `G.profileSet`. -/
theorem isMixedEpsNashEquilibrium_iff_eq_equilibrium (G : MixedIntLinearGame M) {δ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |G.payoff p x| ≤ C) :
    G.IsMixedEpsNashEquilibrium δ σ ↔ (∀ p, σ p ∈ G.mixedStrategySet p) ∧
      ∀ p, ∀ xbar ∈ G.strategySet p,
        G.expectedPayoff p (Function.update σ p (diracProba xbar)) ≤ G.expectedPayoff p σ + δ :=
  GameTheory.isMixedEpsNashEquilibriumOn_iff_pure hmeas hbdd
/-- Bridge between pure `δ`-Nash equilibria and Dirac mixed `δ`-Nash equilibria. -/
theorem isMixedEpsNashEquilibrium_diracProba_iff (G : MixedIntLinearGame M) {δ : ℝ}
    {x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ}
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ z ∈ G.profileSet, |G.payoff p z| ≤ C) :
    G.IsMixedEpsNashEquilibrium δ (fun q ↦ diracProba (x q)) ↔
      GameTheory.IsEpsNashEquilibriumOn G.strategySet G.payoff δ x :=
  GameTheory.isMixedEpsNashEquilibriumOn_diracProba_iff hmeas hbdd
/-- Bridge between pure Nash equilibria and Dirac exact mixed Nash equilibria. -/
theorem isMixedNashEquilibrium_diracProba_iff (G : MixedIntLinearGame M)
    {x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ}
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ z ∈ G.profileSet, |G.payoff p z| ≤ C) :
    G.IsMixedNashEquilibrium (fun q ↦ diracProba (x q)) ↔
      GameTheory.IsNashEquilibriumOn G.strategySet G.payoff x :=
  GameTheory.isMixedNashEquilibriumOn_diracProba_iff hmeas hbdd

end MixedIntLinearGame

namespace IntegerProgrammingGame

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Mixed `δ`-Nash equilibrium of an `IntegerProgrammingGame`. -/
def IsMixedEpsNashEquilibrium (G : IntegerProgrammingGame M) (δ : ℝ)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) : Prop :=
  G.toMixedIntLinearGame.IsMixedEpsNashEquilibrium δ σ
/-- Definitional equality for `IntegerProgrammingGame.IsMixedEpsNashEquilibrium`. -/
theorem isMixedEpsNashEquilibrium_def (G : IntegerProgrammingGame M) (δ : ℝ)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedEpsNashEquilibrium δ σ = G.toMixedIntLinearGame.IsMixedEpsNashEquilibrium δ σ := rfl
/-- Logical characterization of `IntegerProgrammingGame.IsMixedEpsNashEquilibrium`. -/
@[grind =] theorem isMixedEpsNashEquilibrium_iff (G : IntegerProgrammingGame M) (δ : ℝ)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedEpsNashEquilibrium δ σ ↔ (∀ p, σ p ∈ G.mixedStrategySet p) ∧
      ∀ p, ∀ τ ∈ G.mixedStrategySet p,
        G.expectedPayoff p (Function.update σ p τ) ≤ G.expectedPayoff p σ + δ :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_iff δ σ

/-- Exact mixed Nash equilibrium of an `IntegerProgrammingGame`. -/
def IsMixedNashEquilibrium (G : IntegerProgrammingGame M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) : Prop :=
  G.toMixedIntLinearGame.IsMixedNashEquilibrium σ
/-- Definitional equality for `IntegerProgrammingGame.IsMixedNashEquilibrium`. -/
theorem isMixedNashEquilibrium_def (G : IntegerProgrammingGame M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedNashEquilibrium σ = G.toMixedIntLinearGame.IsMixedNashEquilibrium σ := rfl
/-- Logical characterization of `IntegerProgrammingGame.IsMixedNashEquilibrium`. -/
theorem isMixedNashEquilibrium_iff (G : IntegerProgrammingGame M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedNashEquilibrium σ ↔ (∀ p, σ p ∈ G.mixedStrategySet p) ∧
      ∀ p, ∀ τ ∈ G.mixedStrategySet p,
        G.expectedPayoff p (Function.update σ p τ) ≤ G.expectedPayoff p σ :=
  G.toMixedIntLinearGame.isMixedNashEquilibrium_iff σ

/-- A mixed `0`-Nash equilibrium of an `IntegerProgrammingGame` is an exact Nash equilibrium. -/
@[simp] theorem isMixedEpsNashEquilibrium_zero_iff (G : IntegerProgrammingGame M)
    (σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)) :
    G.IsMixedEpsNashEquilibrium 0 σ ↔ G.IsMixedNashEquilibrium σ :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_zero_iff σ
/-- Monotonicity of `IntegerProgrammingGame.IsMixedEpsNashEquilibrium` in `δ`. -/
theorem isMixedEpsNashEquilibrium_mono_eps (G : IntegerProgrammingGame M) {δ₁ δ₂ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (h : G.IsMixedEpsNashEquilibrium δ₁ σ) (hδ : δ₁ ≤ δ₂) : G.IsMixedEpsNashEquilibrium δ₂ σ :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_mono_eps h hδ
/-- Pure-deviation characterization of `IntegerProgrammingGame.IsMixedEpsNashEquilibrium` under
explicit integrability. -/
theorem isMixedEpsNashEquilibrium_iff_eq_equilibrium_of_integrable (G : IntegerProgrammingGame M)
    {δ : ℝ} {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hint : ∀ p, ∀ τ ∈ G.mixedStrategySet p,
      Integrable (G.payoff p) (prodMixedMeasure (Function.update σ p τ))) :
    G.IsMixedEpsNashEquilibrium δ σ ↔ (∀ p, σ p ∈ G.mixedStrategySet p) ∧
      ∀ p, ∀ xbar ∈ G.strategySet p,
        G.expectedPayoff p (Function.update σ p (diracProba xbar)) ≤ G.expectedPayoff p σ + δ :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_iff_eq_equilibrium_of_integrable hint
/-- Pure-deviation characterization of `IntegerProgrammingGame.IsMixedEpsNashEquilibrium` when
payoffs are strongly measurable and bounded on `G.profileSet`. -/
theorem isMixedEpsNashEquilibrium_iff_eq_equilibrium (G : IntegerProgrammingGame M) {δ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |G.payoff p x| ≤ C) :
    G.IsMixedEpsNashEquilibrium δ σ ↔ (∀ p, σ p ∈ G.mixedStrategySet p) ∧
      ∀ p, ∀ xbar ∈ G.strategySet p,
        G.expectedPayoff p (Function.update σ p (diracProba xbar)) ≤ G.expectedPayoff p σ + δ :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_iff_eq_equilibrium hmeas hbdd
/-- Bridge between pure `δ`-Nash equilibria and Dirac mixed `δ`-Nash equilibria for an
`IntegerProgrammingGame`. -/
theorem isMixedEpsNashEquilibrium_diracProba_iff (G : IntegerProgrammingGame M) {δ : ℝ}
    {x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ}
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ z ∈ G.profileSet, |G.payoff p z| ≤ C) :
    G.IsMixedEpsNashEquilibrium δ (fun q ↦ diracProba (x q)) ↔
      GameTheory.IsEpsNashEquilibriumOn G.strategySet G.payoff δ x :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_diracProba_iff hmeas hbdd
/-- Bridge between pure Nash equilibria and Dirac exact mixed Nash equilibria for an
`IntegerProgrammingGame`. -/
theorem isMixedNashEquilibrium_diracProba_iff (G : IntegerProgrammingGame M)
    {x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ}
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ z ∈ G.profileSet, |G.payoff p z| ≤ C) :
    G.IsMixedNashEquilibrium (fun q ↦ diracProba (x q)) ↔
      GameTheory.IsNashEquilibriumOn G.strategySet G.payoff x :=
  G.toMixedIntLinearGame.isMixedNashEquilibrium_diracProba_iff hmeas hbdd

end IntegerProgrammingGame

/-! ### Concrete mixed-integer IPG non-vacuity and separation witness -/

section Witness

/-- Concrete nontrivial two-player mixed-integer `IntegerProgrammingGame (Fin 2)` with one
continuous variable `x_c`, one integer variable `x_i`, rational coupling constraint
`x_c + (1 / 2) * x_i ≤ 3 / 2` alongside `0 ≤ x_c ≤ 3 / 2` and `0 ≤ x_i ≤ 1`, and coupled
quadratic-bilinear payoffs. -/
noncomputable abbrev twoPlayerMixedIntGame : IntegerProgrammingGame (Fin 2) where
  nCont _ := 1; nInt _ := 1; nCons _ := 5
  A _ := Matrix.of fun i j ↦ match i, j with
    | 0, Sum.inl _ => -1 | 1, Sum.inl _ => 1 | 2, Sum.inr _ => -1
    | 3, Sum.inr _ => 1 | 4, Sum.inl _ => 1 | 4, Sum.inr _ => 1 / 2 | _, _ => 0
  b _ i :=
    if i = 0 then 0 else if i = 1 then 3 / 2 else if i = 2 then 0 else if i = 3 then 1 else 3 / 2
  payoff p x :=
    let q : Fin 2 := if p = 0 then 1 else 0;
    (-(x p (Sum.inl 0) - (1 / 4 + (1 / 2) * x q (Sum.inl 0))) ^ 2 +
      x p (Sum.inr 0) * (1 + x q (Sum.inl 0) - (1 / 2) * x q (Sum.inr 0)))

private lemma twoPlayerMixedIntGame_poly_of (p : Fin 2) {y : Fin 1 ⊕ Fin 1 → ℝ}
    (h0 : 0 ≤ y (Sum.inl 0)) (h1 : y (Sum.inl 0) ≤ 3 / 2) (h2 : 0 ≤ y (Sum.inr 0))
    (h3 : y (Sum.inr 0) ≤ 1) (h4 : y (Sum.inl 0) + (1 / 2 : ℝ) * y (Sum.inr 0) ≤ 3 / 2) :
    (twoPlayerMixedIntGame.A p).map (Rat.cast : ℚ → ℝ) *ᵥ y ≤
      fun i ↦ (twoPlayerMixedIntGame.b p i : ℝ) := by
  intro i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;> linarith

private lemma twoPlayerMixedIntGame_mem_of (p : Fin 2) (c : ℝ) (z : ℤ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 3 / 2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hcz : c + (1 / 2 : ℝ) * z ≤ 3 / 2) :
    Sum.elim (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ (z : ℝ)) ∈
      twoPlayerMixedIntGame.strategySet p := by
  have hz0' : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
  have hz1' : (z : ℝ) ≤ 1 := by exact_mod_cast hz1
  rw [IntegerProgrammingGame.mem_strategySet_iff]
  refine ⟨twoPlayerMixedIntGame_poly_of p hc0 hc1 hz0' hz1' hcz, fun j ↦ ⟨z, rfl⟩⟩

private lemma twoPlayerMixedIntGame_stronglyMeasurable (p : Fin 2) :
    StronglyMeasurable (twoPlayerMixedIntGame.payoff p) := by
  have hcont : Continuous (twoPlayerMixedIntGame.payoff p) := by
    dsimp only [twoPlayerMixedIntGame]
    fun_prop
  exact hcont.measurable.stronglyMeasurable

private lemma twoPlayerMixedIntGame_bounds {p : Fin 2} {y : Fin 1 ⊕ Fin 1 → ℝ}
    (hy : y ∈ twoPlayerMixedIntGame.strategySet p) :
    0 ≤ y (Sum.inl 0) ∧ y (Sum.inl 0) ≤ 3 / 2 ∧
      0 ≤ y (Sum.inr 0) ∧ y (Sum.inr 0) ≤ 1 := by
  rw [IntegerProgrammingGame.mem_strategySet_iff] at hy
  have hb0 : -y (Sum.inl 0) ≤ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hy.1 0
  have hb1 : y (Sum.inl 0) ≤ 3 / 2 := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hy.1 1
  have hb2 : -y (Sum.inr 0) ≤ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hy.1 2
  have hb3 : y (Sum.inr 0) ≤ 1 := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hy.1 3
  exact ⟨by linarith, hb1, by linarith, hb3⟩

private lemma twoPlayerMixedIntGame_bounded (p : Fin 2) :
    ∃ C : ℝ, ∀ x ∈ twoPlayerMixedIntGame.profileSet, |twoPlayerMixedIntGame.payoff p x| ≤ C := by
  refine ⟨10, fun x hx ↦ ?_⟩
  rw [IntegerProgrammingGame.mem_profileSet_iff] at hx
  have hp := twoPlayerMixedIntGame_bounds (hx p)
  have hq := twoPlayerMixedIntGame_bounds (hx (if p = 0 then 1 else 0))
  rw [abs_le]
  fin_cases p <;> dsimp only <;> constructor <;>
    nlinarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]

/-- Comprehensive non-vacuity and separation witness for `twoPlayerMixedIntGame`: exhibits
nontrivial player/variable dimensions, matrix rationality, rational polyhedrality, compactness of
strategy sets, feasible strategy membership, half-integer continuous relaxation vs. integrality
separation, strict absolute approximation, an explicit Dirac exact mixed Nash equilibrium, and a
feasible non-equilibrium profile. -/
theorem twoPlayerMixedIntGame_witness :
    let xStar : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1)
    let xCorner : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 3 / 2) (fun _ ↦ 0)
    let xHalf : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    let xZero : Fin 1 ⊕ Fin 1 → ℝ := 0
    Nontrivial (Fin 2) ∧
      (∀ p, twoPlayerMixedIntGame.nCont p = 1 ∧ twoPlayerMixedIntGame.nInt p = 1) ∧
      (∀ p, PaperLib.Matrix.IsRational (twoPlayerMixedIntGame.toMixedIntLinearGame.A p)) ∧
      (∀ p, TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 1 ⊕ Fin 1))
        ((twoPlayerMixedIntGame.toMixedIntLinearGame.A p).halfspacePolyhedron
          (twoPlayerMixedIntGame.toMixedIntLinearGame.b p))) ∧
      (∀ p, IsCompact (twoPlayerMixedIntGame.strategySet p)) ∧
      (∀ p, xStar ∈ twoPlayerMixedIntGame.strategySet p) ∧
      (∀ p, xCorner ∈ twoPlayerMixedIntGame.strategySet p) ∧
      (∀ p, xHalf ∈ (twoPlayerMixedIntGame.toMixedIntLinearGame.A p).halfspacePolyhedron
        (twoPlayerMixedIntGame.toMixedIntLinearGame.b p)) ∧
      (∀ p, xHalf ∉ twoPlayerMixedIntGame.strategySet p) ∧
      HasStrictAbsApproxOn (fun y : Fin 1 ⊕ Fin 1 → ℝ ↦ y (Sum.inl 0))
        (fun _ ↦ (3 / 4 : ℝ)) (twoPlayerMixedIntGame.strategySet 0) (3 / 4) ∧
      twoPlayerMixedIntGame.IsMixedNashEquilibrium (fun _ ↦ diracProba xStar) ∧
      (∀ p, xZero ∈ twoPlayerMixedIntGame.strategySet p) ∧
      ¬ twoPlayerMixedIntGame.IsMixedEpsNashEquilibrium (1 / 2) (fun _ ↦ diracProba xZero) := by
  intro xStar xCorner xHalf xZero
  have hxStar_mem : ∀ p, xStar ∈ twoPlayerMixedIntGame.strategySet p := fun p ↦ by
    simpa [xStar] using twoPlayerMixedIntGame_mem_of p (1 / 2) 1 (by norm_num) (by norm_num)
      zero_le_one le_rfl (by norm_num)
  have hxCorner_mem : ∀ p, xCorner ∈ twoPlayerMixedIntGame.strategySet p := fun p ↦ by
    simpa [xCorner] using twoPlayerMixedIntGame_mem_of p (3 / 2) 0 (by norm_num) le_rfl le_rfl
      zero_le_one (by norm_num)
  have hxHalf_poly : ∀ p, xHalf ∈
      (twoPlayerMixedIntGame.toMixedIntLinearGame.A p).halfspacePolyhedron
        (twoPlayerMixedIntGame.toMixedIntLinearGame.b p) := fun p ↦
    (Matrix.mem_halfspacePolyhedron_iff).mpr (twoPlayerMixedIntGame_poly_of p (by simp [xHalf])
      (by simp [xHalf]; norm_num) (by simp [xHalf]) (by simp [xHalf]; norm_num)
      (by simp [xHalf]; norm_num))
  have hxHalf_notMem : ∀ p, xHalf ∉ twoPlayerMixedIntGame.strategySet p := by
    intro p hx; rw [IntegerProgrammingGame.mem_strategySet_iff] at hx
    obtain ⟨z, hz⟩ := hx.2 0
    have hz' : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      have hx0 : (z : ℝ) = 1 / 2 := by simpa [xHalf] using hz
      push_cast; linarith
    have hz_int : 2 * z = 1 := Int.cast_injective hz'; omega
  have hcomp : ∀ p, IsCompact (twoPlayerMixedIntGame.strategySet p) := fun p ↦ by
    refine twoPlayerMixedIntGame.isCompact_strategySet_of_subset_box p
      (ℓ := 0) (u := Sum.elim (fun _ ↦ 3 / 2) (fun _ ↦ 1)) fun y hy j _ ↦ ?_
    have hb := twoPlayerMixedIntGame_bounds hy
    cases j with
    | inl i => fin_cases i; exact ⟨hb.1, hb.2.1⟩
    | inr i => fin_cases i; exact ⟨hb.2.2.1, hb.2.2.2⟩
  have happrox : HasStrictAbsApproxOn (fun y : Fin 1 ⊕ Fin 1 → ℝ ↦ y (Sum.inl 0))
      (fun _ ↦ (3 / 4 : ℝ)) (twoPlayerMixedIntGame.strategySet 0) (3 / 4) := by
    rw [hasStrictAbsApproxOn_iff]; refine ⟨by norm_num, fun y hy ↦ ?_⟩
    have hb := twoPlayerMixedIntGame_bounds hy
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2.1]⟩
  have hne_star : twoPlayerMixedIntGame.IsMixedNashEquilibrium (fun _ ↦ diracProba xStar) := by
    rw [twoPlayerMixedIntGame.isMixedNashEquilibrium_diracProba_iff
      twoPlayerMixedIntGame_stronglyMeasurable twoPlayerMixedIntGame_bounded,
      GameTheory.isNashEquilibriumOn_iff]
    refine ⟨hxStar_mem, fun p y hy ↦ ?_⟩
    have hb := twoPlayerMixedIntGame_bounds hy
    have hq_ne : (if p = 0 then (1 : Fin 2) else 0) ≠ p := by fin_cases p <;> decide
    fin_cases p <;>
      · simp only [Function.update_self, Function.update_of_ne hq_ne, xStar, Sum.elim_inl,
          Sum.elim_inr]
        nlinarith [sq_nonneg (y (Sum.inl 0) - 1 / 2), hb.2.2.2]
  have hxZero_mem : ∀ p, xZero ∈ twoPlayerMixedIntGame.strategySet p := fun p ↦ by
    have hz : xZero = Sum.elim (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ ((0 : ℤ) : ℝ)) := by
      ext j; cases j <;> simp [xZero]
    rw [hz]
    exact twoPlayerMixedIntGame_mem_of p 0 0 le_rfl (by norm_num) le_rfl zero_le_one (by norm_num)
  have hnot_zero :
      ¬ twoPlayerMixedIntGame.IsMixedEpsNashEquilibrium (1 / 2) (fun _ ↦ diracProba xZero) := by
    rw [twoPlayerMixedIntGame.isMixedEpsNashEquilibrium_diracProba_iff
      twoPlayerMixedIntGame_stronglyMeasurable twoPlayerMixedIntGame_bounded,
      GameTheory.isEpsNashEquilibriumOn_iff]
    intro hbad
    let xDev : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 4) (fun _ ↦ 1)
    have hxDev_mem : xDev ∈ twoPlayerMixedIntGame.strategySet 0 := by
      simpa [xDev] using twoPlayerMixedIntGame_mem_of 0 (1 / 4) 1 (by norm_num) (by norm_num)
        zero_le_one le_rfl (by norm_num)
    have hle : (1 : ℝ) ≤ -(1 / 4 : ℝ) ^ 2 + 1 / 2 := by
      simpa [xZero, xDev] using hbad.2 0 xDev hxDev_mem
    norm_num at hle
  exact ⟨inferInstance, fun _ ↦ ⟨rfl, rfl⟩,
    twoPlayerMixedIntGame.isRational_matrix_toMixedIntLinearGame,
    twoPlayerMixedIntGame.isRationalPolyhedron_halfspace_ipg,
    hcomp, hxStar_mem, hxCorner_mem, hxHalf_poly, hxHalf_notMem, happrox,
    hne_star, hxZero_mem, hnot_zero⟩

end Witness

end Papers.arxiv_2402_04250
