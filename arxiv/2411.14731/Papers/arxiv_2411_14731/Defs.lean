module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majidkhan Azizov, "Anti-Rota-Baxter
   operators on Witt and Virasoro algebras", arXiv:2411.14731v1,
   https://arxiv.org/abs/2411.14731. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Data.Complex.Basic
public import PaperLib.RingTheory.LaurentSeries.Virasoro
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Definitions and Canonical Carriers for Anti-Rota-Baxter Operators

Defines anti-Rota-Baxter and strong anti-Rota-Baxter operators on Lie algebras, constructs the
algebraic Witt and Virasoro Lie subalgebras inside the canonical upstream carriers
`FormalWitt ℂ` and `VirasoroLieAlgebra ℂ` with their $\mathbb{Z}$-gradings and homogeneous
operators, and equips `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` with the basis $\{e_1, e_2, e_3\}$
and row-matrix correspondence used in the $\mathfrak{sl}_2(\mathbb{C})$ classification.

## Main declarations

* `IsAntiRotaBaxterOp`, `IsStrongAntiRotaBaxterOp`: anti-Rota-Baxter and strong anti-Rota-Baxter
  operator predicates on a Lie algebra.
* `wittSubalgebra`, `wittGen`, `wittBasis`, `wittGrade`, `IsHomogeneousWittOp`, `wittHomogOp`:
  the algebraic Witt Lie algebra $W \le \mathrm{FormalWitt}\,\mathbb{C}$, its basis $\{L_n\}$,
  $\mathbb{Z}$-grading, and homogeneous degree-$k$ linear operators.
* `virasoroSubalgebra`, `virGen`, `virCenter`, `virBasis`, `virGrade`, `IsHomogeneousVirasoroOp`,
  `virHomogOp`: the algebraic Virasoro Lie algebra $V \le \mathrm{VirasoroLieAlgebra}\,\mathbb{C}$,
  its basis $\{L_m, C\}$, $\mathbb{Z}$-grading, and homogeneous degree-$k$ linear operators.
* `sl2Basis`, `rowMatrixOfEnd`, `endOfRowMatrix`: basis $\{e_1, e_2, e_3\}$ of
  `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` and its row-convention endomorphism-matrix equivalence.

## Source correspondence

From `main.tex` (`arXiv:2411.14731v1`):

* `\label{RB-lambda}`, `\label{Rb-strong}`: `IsAntiRotaBaxterOp`, `IsStrongAntiRotaBaxterOp`.
* `\label{Witt}`, `\label{def:homoWitt}`, `\label{eq:HRB}`: `wittSubalgebra`, `wittGen`,
  `wittBasis`, `wittGrade`, `IsHomogeneousWittOp`, `wittHomogOp`.
* `\label{Virasoro_1}`, `\label{eq:RBV1}`, `\label{eq:RBV2}`: `virasoroSubalgebra`, `virGen`,
  `virCenter`, `virBasis`, `virGrade`, `IsHomogeneousVirasoroOp`, `virHomogOp`.
* `\label{sl2}`: `sl2Basis`, `rowMatrixOfEnd`, `endOfRowMatrix`.
-/

public section

namespace Papers.arxiv_2411_14731

open LieAlgebra Module

/-! ### Anti-Rota-Baxter and strong anti-Rota-Baxter operators -/

section AntiRotaBaxter

variable {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]

/-- An `F`-linear endomorphism `R : L →ₗ[F] L` of a Lie `F`-algebra `L` is an
*anti-Rota-Baxter operator* if `⁅R x, R y⁆ = -R (⁅R x, y⁆ + ⁅x, R y⁆)` for all `x, y : L`. -/
def IsAntiRotaBaxterOp (R : L →ₗ[F] L) : Prop :=
  ∀ x y : L, ⁅R x, R y⁆ = -R (⁅R x, y⁆ + ⁅x, R y⁆)

/-- Definitional characterization of `IsAntiRotaBaxterOp`. -/
theorem isAntiRotaBaxterOp_def (R : L →ₗ[F] L) :
    IsAntiRotaBaxterOp R ↔ ∀ x y : L, ⁅R x, R y⁆ = -R (⁅R x, y⁆ + ⁅x, R y⁆) :=
  Iff.rfl

/-- Simplification characterization of `IsAntiRotaBaxterOp R`. -/
@[simp, grind =]
theorem isAntiRotaBaxterOp_iff {R : L →ₗ[F] L} :
    IsAntiRotaBaxterOp R ↔ ∀ x y : L, ⁅R x, R y⁆ = -R (⁅R x, y⁆ + ⁅x, R y⁆) :=
  Iff.rfl

/-- Applying an anti-Rota-Baxter operator identity on `(x, y)`. -/
theorem IsAntiRotaBaxterOp.map_lie {R : L →ₗ[F] L} (hR : IsAntiRotaBaxterOp R) (x y : L) :
    ⁅R x, R y⁆ = -R (⁅R x, y⁆ + ⁅x, R y⁆) :=
  hR x y

/-- The zero operator is an anti-Rota-Baxter operator. -/
theorem isAntiRotaBaxterOp_zero : IsAntiRotaBaxterOp (0 : L →ₗ[F] L) := by
  intro x y; simp

/-- Negation preserves the anti-Rota-Baxter property. -/
theorem IsAntiRotaBaxterOp.neg {R : L →ₗ[F] L} (hR : IsAntiRotaBaxterOp R) :
    IsAntiRotaBaxterOp (-R) := by
  intro x y
  simp only [LinearMap.neg_apply, neg_lie, lie_neg, neg_neg]
  rw [hR.map_lie x y, ← neg_add, map_neg]

/-- An anti-Rota-Baxter operator `R : L →ₗ[F] L` is *strong* if
`⁅⁅R x, R y⁆, z⁆ + ⁅⁅R y, R z⁆, x⁆ + ⁅⁅R z, R x⁆, y⁆ = 0` for all `x, y, z : L`. -/
def IsStrongAntiRotaBaxterOp (R : L →ₗ[F] L) : Prop :=
  IsAntiRotaBaxterOp R ∧
    ∀ x y z : L, ⁅⁅R x, R y⁆, z⁆ + ⁅⁅R y, R z⁆, x⁆ + ⁅⁅R z, R x⁆, y⁆ = 0

/-- Definitional characterization of `IsStrongAntiRotaBaxterOp`. -/
theorem isStrongAntiRotaBaxterOp_def (R : L →ₗ[F] L) :
    IsStrongAntiRotaBaxterOp R ↔
      IsAntiRotaBaxterOp R ∧
        ∀ x y z : L, ⁅⁅R x, R y⁆, z⁆ + ⁅⁅R y, R z⁆, x⁆ + ⁅⁅R z, R x⁆, y⁆ = 0 :=
  Iff.rfl

/-- Simplification characterization of `IsStrongAntiRotaBaxterOp R`. -/
@[simp, grind =]
theorem isStrongAntiRotaBaxterOp_iff {R : L →ₗ[F] L} :
    IsStrongAntiRotaBaxterOp R ↔
      IsAntiRotaBaxterOp R ∧
        ∀ x y z : L, ⁅⁅R x, R y⁆, z⁆ + ⁅⁅R y, R z⁆, x⁆ + ⁅⁅R z, R x⁆, y⁆ = 0 :=
  Iff.rfl

/-- Checking the anti-Rota-Baxter identity on a basis `b : Basis ι F L` suffices. -/
theorem isAntiRotaBaxterOp_of_basis {ι : Type*} (b : Basis ι F L) (R : L →ₗ[F] L)
    (h : ∀ i j : ι, ⁅R (b i), R (b j)⁆ = -R (⁅R (b i), b j⁆ + ⁅b i, R (b j)⁆)) :
    IsAntiRotaBaxterOp R := by
  have key : ∀ x ∈ Submodule.span F (Set.range b), ∀ y ∈ Submodule.span F (Set.range b),
      ⁅R x, R y⁆ = -R (⁅R x, y⁆ + ⁅x, R y⁆) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, rfl⟩ := hv
        exact h i j
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ =>
        simp only [map_add, lie_add, ih₁, ih₂, ← neg_add]
        abel
      | smul c _ _ ih =>
        simp only [map_smul, lie_smul, ih, ← smul_add, smul_neg]
    | zero => intro y _; simp
    | add _ _ _ _ ih₁ ih₂ =>
      intro y hy
      simp only [map_add, add_lie, ih₁ y hy, ih₂ y hy, ← neg_add]
      abel
    | smul c _ _ ih =>
      intro y hy
      simp only [map_smul, smul_lie, ih y hy, ← smul_add, smul_neg]
  intro x y
  exact key x (b.span_eq ▸ Submodule.mem_top) y (b.span_eq ▸ Submodule.mem_top)

/-- Checking the strong anti-Rota-Baxter cyclic identity on a basis `b : Basis ι F L` suffices. -/
theorem isStrongAntiRotaBaxterOp_of_basis {ι : Type*} (b : Basis ι F L) {R : L →ₗ[F] L}
    (hR : IsAntiRotaBaxterOp R)
    (h : ∀ i j k : ι,
      ⁅⁅R (b i), R (b j)⁆, b k⁆ + ⁅⁅R (b j), R (b k)⁆, b i⁆ +
        ⁅⁅R (b k), R (b i)⁆, b j⁆ = 0) :
    IsStrongAntiRotaBaxterOp R := by
  have key : ∀ x ∈ Submodule.span F (Set.range b), ∀ y ∈ Submodule.span F (Set.range b),
      ∀ z ∈ Submodule.span F (Set.range b),
        ⁅⁅R x, R y⁆, z⁆ + ⁅⁅R y, R z⁆, x⁆ + ⁅⁅R z, R x⁆, y⁆ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, rfl⟩ := hv
        intro z hz
        induction hz using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨k, rfl⟩ := hw
          exact h i j k
        | zero => simp
        | add z₁ z₂ _ _ ih₁ ih₂ =>
          simp only [map_add, add_lie, lie_add]
          calc
            ⁅⁅R (b i), R (b j)⁆, z₁⁆ + ⁅⁅R (b i), R (b j)⁆, z₂⁆ +
              (⁅⁅R (b j), R z₁⁆, b i⁆ + ⁅⁅R (b j), R z₂⁆, b i⁆) +
              (⁅⁅R z₁, R (b i)⁆, b j⁆ + ⁅⁅R z₂, R (b i)⁆, b j⁆)
                = (⁅⁅R (b i), R (b j)⁆, z₁⁆ + ⁅⁅R (b j), R z₁⁆, b i⁆ +
                    ⁅⁅R z₁, R (b i)⁆, b j⁆) +
                  (⁅⁅R (b i), R (b j)⁆, z₂⁆ + ⁅⁅R (b j), R z₂⁆, b i⁆ +
                    ⁅⁅R z₂, R (b i)⁆, b j⁆) := by abel
            _ = 0 + 0 := by rw [ih₁, ih₂]
            _ = 0 := zero_add 0
        | smul c _ _ ih =>
          simp only [map_smul, lie_smul, smul_lie, ← smul_add, ih, smul_zero]
      | zero => intro z _; simp
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        intro z hz
        simp only [map_add, lie_add, add_lie]
        calc
          ⁅⁅R (b i), R y₁⁆, z⁆ + ⁅⁅R (b i), R y₂⁆, z⁆ +
            (⁅⁅R y₁, R z⁆, b i⁆ + ⁅⁅R y₂, R z⁆, b i⁆) +
            (⁅⁅R z, R (b i)⁆, y₁⁆ + ⁅⁅R z, R (b i)⁆, y₂⁆)
              = (⁅⁅R (b i), R y₁⁆, z⁆ + ⁅⁅R y₁, R z⁆, b i⁆ +
                  ⁅⁅R z, R (b i)⁆, y₁⁆) +
                (⁅⁅R (b i), R y₂⁆, z⁆ + ⁅⁅R y₂, R z⁆, b i⁆ +
                  ⁅⁅R z, R (b i)⁆, y₂⁆) := by abel
          _ = 0 + 0 := by rw [ih₁ z hz, ih₂ z hz]
          _ = 0 := zero_add 0
      | smul c _ _ ih =>
        intro z hz
        simp only [map_smul, lie_smul, smul_lie, ← smul_add, ih z hz, smul_zero]
    | zero => intro y _ z _; simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro y hy z hz
      simp only [map_add, add_lie, lie_add]
      calc
        ⁅⁅R x₁, R y⁆, z⁆ + ⁅⁅R x₂, R y⁆, z⁆ +
          (⁅⁅R y, R z⁆, x₁⁆ + ⁅⁅R y, R z⁆, x₂⁆) +
          (⁅⁅R z, R x₁⁆, y⁆ + ⁅⁅R z, R x₂⁆, y⁆)
            = (⁅⁅R x₁, R y⁆, z⁆ + ⁅⁅R y, R z⁆, x₁⁆ + ⁅⁅R z, R x₁⁆, y⁆) +
              (⁅⁅R x₂, R y⁆, z⁆ + ⁅⁅R y, R z⁆, x₂⁆ + ⁅⁅R z, R x₂⁆, y⁆) := by abel
        _ = 0 + 0 := by rw [ih₁ y hy z hz, ih₂ y hy z hz]
        _ = 0 := zero_add 0
    | smul c _ _ ih =>
      intro y hy z hz
      simp only [map_smul, smul_lie, lie_smul, ← smul_add, ih y hy z hz, smul_zero]
  refine ⟨hR, fun x y z ↦ ?_⟩
  exact key x (b.span_eq ▸ Submodule.mem_top) y (b.span_eq ▸ Submodule.mem_top)
    z (b.span_eq ▸ Submodule.mem_top)

end AntiRotaBaxter

/-! ### Algebraic Witt algebra inside `FormalWitt ℂ` -/

section WittAlgebra

private lemma formalWitt_gen_linearIndependent :
    LinearIndependent ℂ (FormalWitt.gen ℂ) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let evalCoeff : FormalWitt ℂ →ₗ[ℂ] ℂ :=
    (HahnSeries.coeff.linearMap (i + 1)).comp
      (FormalWitt.ofLaurentLinearEquiv ℂ ℂ).symm.toLinearMap
  have hc := congrArg evalCoeff hg
  rw [map_zero, map_sum] at hc
  have hsum : ∑ j ∈ s, evalCoeff (g j • FormalWitt.gen ℂ j) = -g i := by
    rw [Finset.sum_eq_single i]
    · simp [evalCoeff]
    · intro j _ hji
      simp [evalCoeff, HahnSeries.coeff_single_of_ne (by omega : i + 1 ≠ j + 1)]
    · intro hnot; exact (hnot hi).elim
  rw [hsum, neg_eq_zero] at hc
  exact hc

private lemma formalWitt_span_lie_mem {x y : FormalWitt ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range (FormalWitt.gen ℂ)))
    (hy : y ∈ Submodule.span ℂ (Set.range (FormalWitt.gen ℂ))) :
    ⁅x, y⁆ ∈ Submodule.span ℂ (Set.range (FormalWitt.gen ℂ)) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨m, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, rfl⟩ := hv
      rw [FormalWitt.lie_gen, ← Int.cast_smul_eq_zsmul ℂ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + n, rfl⟩)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_lie]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h

/-- The algebraic complex Witt algebra `W`, realized as the `ℂ`-Lie subalgebra of
`FormalWitt ℂ` spanned by the mode generators `{FormalWitt.gen ℂ n | n : ℤ}`. -/
noncomputable def wittSubalgebra : LieSubalgebra ℂ (FormalWitt ℂ) where
  __ := Submodule.span ℂ (Set.range (FormalWitt.gen ℂ))
  lie_mem' := formalWitt_span_lie_mem

/-- Membership characterization for `wittSubalgebra`. -/
@[simp, grind =]
theorem mem_wittSubalgebra_iff {x : FormalWitt ℂ} :
    x ∈ wittSubalgebra ↔ x ∈ Submodule.span ℂ (Set.range (FormalWitt.gen ℂ)) := by
  rfl

/-- The `n`-th Witt basis generator `L_n` in `wittSubalgebra`. -/
noncomputable def wittGen (n : ℤ) : wittSubalgebra :=
  ⟨FormalWitt.gen ℂ n, Submodule.subset_span ⟨n, rfl⟩⟩

/-- Underlying element in `FormalWitt ℂ` of `wittGen n`. -/
@[simp, grind =]
theorem coe_wittGen (n : ℤ) : (wittGen n : FormalWitt ℂ) = FormalWitt.gen ℂ n := by
  rfl

/-- The Witt basis `{L_n | n ∈ ℤ}` of `wittSubalgebra`. -/
noncomputable def wittBasis : Basis ℤ ℂ wittSubalgebra :=
  Basis.mk (v := wittGen)
    (by
      refine LinearIndependent.of_comp wittSubalgebra.toSubmodule.subtype ?_
      convert formalWitt_gen_linearIndependent using 1
      funext n; rfl)
    (by
      rintro ⟨u, hu⟩ -
      change u ∈ Submodule.span ℂ (Set.range (FormalWitt.gen ℂ)) at hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨n, rfl⟩ := hv
        exact Submodule.subset_span ⟨n, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
        change (⟨u₁, hu₁⟩ : wittSubalgebra) + ⟨u₂, hu₂⟩ ∈ _
        exact Submodule.add_mem _ ih₁ ih₂
      | smul c u₁ hu₁ ih =>
        change c • (⟨u₁, hu₁⟩ : wittSubalgebra) ∈ _
        exact Submodule.smul_mem _ c ih)

/-- Evaluating `wittBasis` at `n` yields `wittGen n`. -/
@[simp, grind =]
theorem wittBasis_apply (n : ℤ) : wittBasis n = wittGen n := by
  rw [wittBasis, Basis.mk_apply]

/-- Commutation relation on the algebraic Witt algebra:
`⁅wittGen m, wittGen n⁆ = ((m - n : ℤ) : ℂ) • wittGen (m + n)`. -/
@[simp, grind =]
theorem lie_wittGen (m n : ℤ) :
    ⁅wittGen m, wittGen n⁆ = ((m - n : ℤ) : ℂ) • wittGen (m + n) := by
  ext
  rw [LieSubalgebra.coe_bracket, coe_wittGen, coe_wittGen, FormalWitt.lie_gen,
    SetLike.val_smul, coe_wittGen, Int.cast_smul_eq_zsmul]

/-- Degree-`n` homogeneous subspace `W_n = span {L_n}` of the Witt algebra. -/
noncomputable def wittGrade (n : ℤ) : Submodule ℂ wittSubalgebra :=
  Submodule.span ℂ {wittGen n}

/-- Membership in `wittGrade n`. -/
@[simp, grind =]
theorem mem_wittGrade_iff {n : ℤ} {x : wittSubalgebra} :
    x ∈ wittGrade n ↔ ∃ c : ℂ, x = c • wittGen n := by
  simp only [wittGrade, Submodule.mem_span_singleton, eq_comm]

/-- A linear operator `R : wittSubalgebra →ₗ[ℂ] wittSubalgebra` is homogeneous of degree `k : ℤ`
if `R(W_m) ⊆ W_{m + k}` for every `m : ℤ`. -/
def IsHomogeneousWittOp (k : ℤ) (R : wittSubalgebra →ₗ[ℂ] wittSubalgebra) : Prop :=
  ∀ m : ℤ, ∀ x ∈ wittGrade m, R x ∈ wittGrade (m + k)

/-- Definitional characterization of `IsHomogeneousWittOp`. -/
theorem isHomogeneousWittOp_def (k : ℤ) (R : wittSubalgebra →ₗ[ℂ] wittSubalgebra) :
    IsHomogeneousWittOp k R ↔ ∀ m : ℤ, ∀ x ∈ wittGrade m, R x ∈ wittGrade (m + k) :=
  Iff.rfl

/-- Characterization of degree-`k` homogeneous operators on `wittSubalgebra` by a coefficient
function `f : ℤ → ℂ` satisfying `R (wittGen m) = f (m + k) • wittGen (m + k)`. -/
theorem isHomogeneousWittOp_iff {k : ℤ} {R : wittSubalgebra →ₗ[ℂ] wittSubalgebra} :
    IsHomogeneousWittOp k R ↔
      ∃ f : ℤ → ℂ, ∀ m : ℤ, R (wittGen m) = f (m + k) • wittGen (m + k) := by
  constructor
  · intro hR
    have hmem : ∀ r : ℤ, ∃ c : ℂ, R (wittGen (r - k)) = c • wittGen r := fun r ↦ by
      have hm := hR (r - k) (wittGen (r - k)) (mem_wittGrade_iff.mpr ⟨1, (one_smul _ _).symm⟩)
      rw [sub_add_cancel] at hm
      exact mem_wittGrade_iff.mp hm
    choose f hf using hmem
    refine ⟨f, fun m ↦ ?_⟩
    simpa [add_sub_cancel_right] using hf (m + k)
  · rintro ⟨f, hf⟩ m x hx
    obtain ⟨c, rfl⟩ := mem_wittGrade_iff.mp hx
    refine mem_wittGrade_iff.mpr ⟨c * f (m + k), ?_⟩
    rw [map_smul, hf m, smul_smul]

/-- The homogeneous degree-`k` linear operator on `wittSubalgebra` determined by `f : ℤ → ℂ`
via `L_m ↦ f (m + k) • L_{m + k}`. -/
noncomputable def wittHomogOp (k : ℤ) (f : ℤ → ℂ) : wittSubalgebra →ₗ[ℂ] wittSubalgebra :=
  wittBasis.constr ℂ fun m ↦ f (m + k) • wittGen (m + k)

/-- Evaluation of `wittHomogOp k f` on `wittGen m`. -/
@[simp, grind =]
theorem wittHomogOp_apply_gen (k : ℤ) (f : ℤ → ℂ) (m : ℤ) :
    wittHomogOp k f (wittGen m) = f (m + k) • wittGen (m + k) := by
  rw [wittHomogOp, ← wittBasis_apply m, Basis.constr_basis]

/-- Every `wittHomogOp k f` is homogeneous of degree `k`. -/
theorem isHomogeneousWittOp_wittHomogOp (k : ℤ) (f : ℤ → ℂ) :
    IsHomogeneousWittOp k (wittHomogOp k f) :=
  isHomogeneousWittOp_iff.mpr ⟨f, wittHomogOp_apply_gen k f⟩

/-- A homogeneous degree-`k` operator on `wittSubalgebra` equals `wittHomogOp k f` for some
`f : ℤ → ℂ`. -/
theorem exists_eq_wittHomogOp_of_isHomogeneousWittOp {k : ℤ}
    {R : wittSubalgebra →ₗ[ℂ] wittSubalgebra} (hR : IsHomogeneousWittOp k R) :
    ∃ f : ℤ → ℂ, R = wittHomogOp k f := by
  obtain ⟨f, hf⟩ := isHomogeneousWittOp_iff.mp hR
  refine ⟨f, wittBasis.ext fun m ↦ ?_⟩
  rw [wittBasis_apply, hf m, wittHomogOp_apply_gen]

/-- Two `wittHomogOp k f` operators agree iff their defining functions agree on `ℤ`. -/
theorem wittHomogOp_inj {k : ℤ} {f g : ℤ → ℂ} :
    wittHomogOp k f = wittHomogOp k g ↔ f = g := by
  constructor
  · intro h
    funext r
    have heq := LinearMap.congr_fun h (wittGen (r - k))
    rw [wittHomogOp_apply_gen, wittHomogOp_apply_gen, sub_add_cancel] at heq
    have h1 : (wittBasis.coord r) (f r • wittGen r) = (wittBasis.coord r) (g r • wittGen r) :=
      congrArg (wittBasis.coord r) heq
    simpa [← wittBasis_apply] using h1
  · rintro rfl; rfl

end WittAlgebra

/-! ### Algebraic Virasoro algebra inside `VirasoroLieAlgebra ℂ` -/

section VirasoroAlgebra

private noncomputable def virAtomVal : Option ℤ → VirasoroLieAlgebra ℂ
  | none => (-2 : ℂ) • LieAlgebra.ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle ℂ)
  | some m => LieAlgebra.ofProd (FormalWitt.gelfandFuksTwoCocycle ℂ) (FormalWitt.gen ℂ m, 0)

private lemma virAtomVal_linearIndependent : LinearIndependent ℂ virAtomVal := by
  rw [linearIndependent_iff']
  intro s g hg x hx
  have hproj := congrArg (LieAlgebra.ofTwoCocycle.proj (FormalWitt.gelfandFuksTwoCocycle ℂ)) hg
  simp only [map_sum, map_smul, map_zero] at hproj
  have hz : LieAlgebra.ofTwoCocycle.proj (FormalWitt.gelfandFuksTwoCocycle ℂ)
      (virAtomVal none) = 0 := by
    rw [virAtomVal, map_smul, LieAlgebra.ofTwoCocycle.proj_apply,
      LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement]
    simp
  have hgen : ∑ i ∈ s.erase none, g i •
      (match i with | none => (0 : FormalWitt ℂ) | some m => FormalWitt.gen ℂ m) = 0 := by
    rw [← hproj]
    by_cases hnone : none ∈ s
    · rw [← Finset.add_sum_erase s _ hnone, hz, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases j with _ | m
      · exact (Finset.ne_of_mem_erase hj rfl).elim
      · simp [virAtomVal]
    · rw [Finset.erase_eq_of_notMem hnone]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases j with _ | m
      · exact (hnone hj).elim
      · simp [virAtomVal]
  have hsome : ∀ m : ℤ, some m ∈ s → g (some m) = 0 := by
    intro m hm
    let sInt : Finset ℤ := (s.erase none).preimage some (fun _ _ _ _ h ↦ Option.some.inj h)
    have hsInt : ∑ n ∈ sInt, g (some n) • FormalWitt.gen ℂ n = 0 := by
      rw [← hgen]
      refine Finset.sum_bij (fun n _ ↦ some n) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_preimage.mp hn
      · intro _ _ _ _ h; exact Option.some.inj h
      · intro j hj
        rcases j with _ | n
        · exact (Finset.ne_of_mem_erase hj rfl).elim
        · exact ⟨n, Finset.mem_preimage.mpr hj, rfl⟩
      · intro _ _; rfl
    have hmInt : m ∈ sInt :=
      Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Option.some_ne_none m, hm⟩)
    exact (linearIndependent_iff'.mp formalWitt_gen_linearIndependent) sInt (fun n ↦ g (some n))
      hsInt m hmInt
  rcases x with _ | m
  · have hrem : g none • virAtomVal none = 0 := by
      rw [← hg, ← Finset.add_sum_erase s _ hx]
      have hzeros : ∑ i ∈ s.erase none, g i • virAtomVal i = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rcases j with _ | m
        · exact (Finset.ne_of_mem_erase hj rfl).elim
        · rw [hsome m (Finset.mem_of_mem_erase hj), zero_smul]
      rw [hzeros, add_zero]
    have h2 := congrArg
      (fun v : VirasoroLieAlgebra ℂ ↦
        TrivialLieModule.equiv ℂ (FormalWitt ℂ) ℂ
          ((LieAlgebra.ofProd (FormalWitt.gelfandFuksTwoCocycle ℂ)).symm v).2) hrem
    have hnone_eq : (LieAlgebra.ofProd (FormalWitt.gelfandFuksTwoCocycle ℂ)).symm
        (virAtomVal none) = (0, (TrivialLieModule.equiv ℂ (FormalWitt ℂ) ℂ).symm (-2)) := by
      rw [virAtomVal, LieAlgebra.of_symm_smul, LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement]
      apply Prod.ext
      · simp
      · apply (TrivialLieModule.equiv ℂ (FormalWitt ℂ) ℂ).injective; simp
    have h0_eq : (LieAlgebra.ofProd (FormalWitt.gelfandFuksTwoCocycle ℂ)).symm 0 = (0, 0) :=
      LieAlgebra.of_symm_zero _
    rw [LieAlgebra.of_symm_smul, hnone_eq, h0_eq] at h2
    simp only [Prod.smul_snd, map_smul, map_zero, LinearEquiv.apply_symm_apply, smul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_right (by norm_num)
  · exact hsome m hx

private lemma ofProd_symm_virAtomVal_none :
    (LieAlgebra.ofProd (FormalWitt.gelfandFuksTwoCocycle ℂ)).symm (virAtomVal none) =
      (0, (TrivialLieModule.equiv ℂ (FormalWitt ℂ) ℂ).symm (-2)) := by
  rw [virAtomVal, LieAlgebra.of_symm_smul, LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement]
  apply Prod.ext
  · simp
  · apply (TrivialLieModule.equiv ℂ (FormalWitt ℂ) ℂ).injective; simp

private lemma virAtomVal_lie_some_some (m n : ℤ) :
    ⁅virAtomVal (some m), virAtomVal (some n)⁆ =
      ((m - n : ℤ) : ℂ) • virAtomVal (some (m + n)) +
        (if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) / 12) • virAtomVal none else 0) := by
  apply (LieAlgebra.ofProd (FormalWitt.gelfandFuksTwoCocycle ℂ)).symm.injective
  rw [LieAlgebra.bracket_ofTwoCocycle]
  simp only [virAtomVal, Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero,
    FormalWitt.lie_gen, ← Int.cast_smul_eq_zsmul ℂ]
  rw [LieAlgebra.of_symm_add, LieAlgebra.of_symm_smul]
  have he1 : (LieAlgebra.ofProd (FormalWitt.gelfandFuksTwoCocycle ℂ)).symm
      (LieAlgebra.ofProd (FormalWitt.gelfandFuksTwoCocycle ℂ)
        (FormalWitt.gen ℂ (m + n), 0)) = (FormalWitt.gen ℂ (m + n), 0) :=
    Equiv.symm_apply_apply _ _
  rw [he1]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst]
    split_ifs
    · rw [LieAlgebra.of_symm_smul, LieAlgebra.of_symm_smul,
        LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement]
      simp
    · simp [LieAlgebra.of_symm_zero]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
    apply (TrivialLieModule.equiv ℂ (FormalWitt ℂ) ℂ).injective
    rw [LieModule.Cohomology.twoCochain_val_apply, FormalWitt.gelfandFuksTwoCocycle_apply,
      LinearEquiv.apply_symm_apply]
    split_ifs with hmn
    · have h6 : (6 : ℤ) * Ring.choose (m + 1) 3 = (m + 1) * m * (m - 1) := by
        have h := (Ring.descPochhammer_eq_factorial_smul_choose (m + 1) 3).symm
        rw [descPochhammer_succ_right ℤ 2, descPochhammer_succ_right ℤ 1,
          descPochhammer_succ_right ℤ 0, descPochhammer_zero,
          show (Nat.factorial 3 : ℕ) = 6 by rfl] at h
        simp only [nsmul_eq_mul, Nat.cast_ofNat, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, pow_one, one_mul] at h
        have h2 : (2 : Polynomial ℤ).smeval (m + 1) = 2 := by
          rw [show (2 : Polynomial ℤ) = 1 + 1 by norm_num, Polynomial.smeval_add,
            Polynomial.smeval_one]
          norm_num
        rw [h2] at h; push_cast at h; linarith
      have h6C : (6 : ℂ) * ((Ring.choose (m + 1) 3 : ℤ) : ℂ) =
          (((m : ℂ) + 1) * (m : ℂ) * ((m : ℂ) - 1)) := by
        exact_mod_cast h6
      have hchoose : ((Ring.choose (m + 1) 3 : ℤ) : ℂ) =
          ((m : ℂ) + 1) * (m : ℂ) * ((m : ℂ) - 1) / 6 := by
        linear_combination h6C / 6
      rw [FormalWitt.gelfandFuksForm_gen_of_add_eq_zero hmn, hchoose,
        LieAlgebra.of_symm_smul, LieAlgebra.of_symm_smul,
        LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement]
      simp only [Prod.smul_snd, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
      push_cast; ring
    · rw [FormalWitt.gelfandFuksForm_gen, ite_eq_right_iff.mpr (fun h ↦ absurd h hmn),
        LieAlgebra.of_symm_zero, Prod.snd_zero, map_zero]

private lemma virAtomVal_lie_none (x : Option ℤ) :
    ⁅virAtomVal none, virAtomVal x⁆ = 0 := by
  have hc : LieAlgebra.ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle ℂ) ∈
      LieAlgebra.center ℂ (VirasoroLieAlgebra ℂ) :=
    LieAlgebra.ofTwoCocycle.centralElement_mem_center _
  rw [LieModule.mem_maxTrivSubmodule] at hc
  rw [virAtomVal, smul_lie, ← lie_skew, hc (virAtomVal x), neg_zero, smul_zero]

private lemma virAtomVal_span_lie_mem {x y : VirasoroLieAlgebra ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range virAtomVal))
    (hy : y ∈ Submodule.span ℂ (Set.range virAtomVal)) :
    ⁅x, y⁆ ∈ Submodule.span ℂ (Set.range virAtomVal) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, rfl⟩ := hv
      rcases a with _ | m
      · rw [virAtomVal_lie_none]; exact Submodule.zero_mem _
      · rcases b with _ | n
        · rw [← lie_skew, virAtomVal_lie_none, neg_zero]; exact Submodule.zero_mem _
        · rw [virAtomVal_lie_some_some]
          refine Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (m + n), rfl⟩)) ?_
          split_ifs
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
          · exact Submodule.zero_mem _
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_lie]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h

/-- The algebraic complex Virasoro algebra `V`, realized as the `ℂ`-Lie subalgebra of
`VirasoroLieAlgebra ℂ` spanned by the mode elements `{L_m | m ∈ ℤ}` and central element `C`. -/
noncomputable def virasoroSubalgebra : LieSubalgebra ℂ (VirasoroLieAlgebra ℂ) where
  __ := Submodule.span ℂ (Set.range virAtomVal)
  lie_mem' := virAtomVal_span_lie_mem

/-- The `m`-th Virasoro mode generator `L_m` in `virasoroSubalgebra`. -/
noncomputable def virGen (m : ℤ) : virasoroSubalgebra :=
  ⟨virAtomVal (some m), Submodule.subset_span ⟨some m, rfl⟩⟩

/-- The canonical central element `C` in `virasoroSubalgebra`. -/
noncomputable def virCenter : virasoroSubalgebra :=
  ⟨virAtomVal none, Submodule.subset_span ⟨none, rfl⟩⟩

private lemma coe_virGen (m : ℤ) : (virGen m : VirasoroLieAlgebra ℂ) = virAtomVal (some m) := by
  rfl

private lemma coe_virCenter : (virCenter : VirasoroLieAlgebra ℂ) = virAtomVal none := by
  rfl

private noncomputable def virAtom : Option ℤ → virasoroSubalgebra
  | none => virCenter
  | some m => virGen m

/-- Basis `{C} ∪ {L_m | m ∈ ℤ}` of `virasoroSubalgebra` indexed by `Option ℤ`
(`none ↦ C`, `some m ↦ L_m`). -/
noncomputable def virBasis : Basis (Option ℤ) ℂ virasoroSubalgebra :=
  Basis.mk (v := virAtom)
    (by
      refine LinearIndependent.of_comp virasoroSubalgebra.toSubmodule.subtype ?_
      convert virAtomVal_linearIndependent using 1
      funext i; rcases i with _ | m <;> rfl)
    (by
      rintro ⟨u, hu⟩ -
      change u ∈ Submodule.span ℂ (Set.range virAtomVal) at hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        exact Submodule.subset_span ⟨i, by rcases i with _ | m <;> rfl⟩
      | zero => exact Submodule.zero_mem _
      | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
        change (⟨u₁, hu₁⟩ : virasoroSubalgebra) + ⟨u₂, hu₂⟩ ∈ _
        exact Submodule.add_mem _ ih₁ ih₂
      | smul c u₁ hu₁ ih =>
        change c • (⟨u₁, hu₁⟩ : virasoroSubalgebra) ∈ _
        exact Submodule.smul_mem _ c ih)

/-- Evaluating `virBasis` at `none` gives `virCenter`. -/
@[simp, grind =]
theorem virBasis_none : virBasis none = virCenter := by
  rw [virBasis, Basis.mk_apply]; rfl

/-- Evaluating `virBasis` at `some m` gives `virGen m`. -/
@[simp, grind =]
theorem virBasis_some (m : ℤ) : virBasis (some m) = virGen m := by
  rw [virBasis, Basis.mk_apply]; rfl

/-- Virasoro commutation relation:
`⁅virGen m, virGen n⁆ = (m - n) • virGen (m + n) + δ_{m+n,0} ((m^3 - m) / 12) • virCenter`. -/
@[simp, grind =]
theorem lie_virGen_virGen (m n : ℤ) :
    ⁅virGen m, virGen n⁆ = ((m - n : ℤ) : ℂ) • virGen (m + n) +
      (if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) / 12) • virCenter else 0) := by
  ext
  rw [LieSubalgebra.coe_bracket, coe_virGen, coe_virGen, virAtomVal_lie_some_some]
  simp only [AddMemClass.coe_add, SetLike.val_smul, coe_virGen]
  split_ifs
  · simp [coe_virCenter]
  · simp

/-- `virCenter` commutes with every generator `virGen m`. -/
theorem lie_virCenter_virGen (m : ℤ) : ⁅virCenter, virGen m⁆ = 0 := by
  ext
  rw [LieSubalgebra.coe_bracket, coe_virCenter, coe_virGen, virAtomVal_lie_none,
    ZeroMemClass.coe_zero]

/-- Every generator `virGen m` commutes with `virCenter`. -/
theorem lie_virGen_virCenter (m : ℤ) : ⁅virGen m, virCenter⁆ = 0 := by
  rw [← lie_skew, lie_virCenter_virGen, neg_zero]

/-- `virCenter` is central in `virasoroSubalgebra`. -/
@[simp, grind =]
theorem lie_virCenter_left (x : virasoroSubalgebra) : ⁅virCenter, x⁆ = 0 := by
  have hx : x ∈ Submodule.span ℂ (Set.range virBasis) := virBasis.span_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    rcases i with _ | m
    · rw [virBasis_none, lie_self]
    · rw [virBasis_some, lie_virCenter_virGen]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, add_zero]
  | smul c _ _ ih => rw [lie_smul, ih, smul_zero]

/-- `virCenter` is central on the right in `virasoroSubalgebra`. -/
@[simp, grind =]
theorem lie_virCenter_right (x : virasoroSubalgebra) : ⁅x, virCenter⁆ = 0 := by
  rw [← lie_skew, lie_virCenter_left, neg_zero]

/-- Degree-`n` homogeneous subspace `V_n` of `virasoroSubalgebra` (`span {L_0, C}` for `n = 0`
and `span {L_n}` for `n ≠ 0`). -/
noncomputable def virGrade (n : ℤ) : Submodule ℂ virasoroSubalgebra :=
  if n = 0 then Submodule.span ℂ {virGen 0, virCenter} else Submodule.span ℂ {virGen n}

/-- Characterization of membership in `virGrade n`. -/
@[simp, grind =]
theorem mem_virGrade_iff {n : ℤ} {x : virasoroSubalgebra} :
    x ∈ virGrade n ↔
      ∃ f θ : ℂ, x = f • virGen n + (if n = 0 then θ • virCenter else 0) := by
  by_cases hn : n = 0
  · subst hn
    simp only [virGrade, ↓reduceIte, Submodule.mem_span_pair, eq_comm]
  · simp only [virGrade, ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
      Submodule.mem_span_singleton, add_zero, eq_comm]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨f, 0, rfl⟩
    · rintro ⟨f, _, rfl⟩; exact ⟨f, rfl⟩

/-- A linear operator `R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra` is homogeneous of
degree `k : ℤ` if `R(V_m) ⊆ V_{m + k}` for all `m : ℤ`. -/
def IsHomogeneousVirasoroOp (k : ℤ) (R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra) : Prop :=
  ∀ m : ℤ, ∀ x ∈ virGrade m, R x ∈ virGrade (m + k)

/-- Definitional characterization of `IsHomogeneousVirasoroOp`. -/
theorem isHomogeneousVirasoroOp_def (k : ℤ) (R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra) :
    IsHomogeneousVirasoroOp k R ↔ ∀ m : ℤ, ∀ x ∈ virGrade m, R x ∈ virGrade (m + k) :=
  Iff.rfl

/-- Characterization of degree-`k` homogeneous operators on `virasoroSubalgebra` by
`f : ℤ → ℂ` and `θ, μ, ν : ℂ`. -/
theorem isHomogeneousVirasoroOp_iff {k : ℤ}
    {R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra} :
    IsHomogeneousVirasoroOp k R ↔
      ∃ (f : ℤ → ℂ) (θ μ ν : ℂ),
        (∀ m : ℤ, R (virGen m) =
          f (m + k) • virGen (m + k) + (if m + k = 0 then θ • virCenter else 0)) ∧
        R virCenter = μ • virGen k + (if k = 0 then ν • virCenter else 0) := by
  constructor
  · intro hR
    have hgen : ∀ r : ℤ, ∃ a b : ℂ,
        R (virGen (r - k)) = a • virGen r + (if r = 0 then b • virCenter else 0) := fun r ↦ by
      have hm : virGen (r - k) ∈ virGrade (r - k) :=
        mem_virGrade_iff.mpr ⟨1, 0, by split_ifs <;> simp⟩
      have hr := hR (r - k) (virGen (r - k)) hm
      rw [sub_add_cancel] at hr
      exact mem_virGrade_iff.mp hr
    choose f b hf using hgen
    have hc : virCenter ∈ virGrade 0 :=
      mem_virGrade_iff.mpr ⟨0, 1, by simp⟩
    have hRc := hR 0 virCenter hc
    rw [zero_add] at hRc
    obtain ⟨μ, ν, hμν⟩ := mem_virGrade_iff.mp hRc
    refine ⟨f, b 0, μ, ν, fun m ↦ ?_, hμν⟩
    have hm := hf (m + k)
    rw [add_sub_cancel_right] at hm
    rw [hm]
    split_ifs with h0
    · rw [h0]
    · rfl
  · rintro ⟨f, θ, μ, ν, hgen, hc⟩ m x hx
    obtain ⟨a, b, rfl⟩ := mem_virGrade_iff.mp hx
    rw [map_add, map_smul, hgen m]
    by_cases hm0 : m = 0
    · subst hm0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add, map_smul, hc]
      refine mem_virGrade_iff.mpr ⟨a * f k + b * μ, a * θ + b * ν, ?_⟩
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte]; module
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), add_zero]; module
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), map_zero, add_zero]
      refine mem_virGrade_iff.mpr ⟨a * f (m + k), a * θ, ?_⟩
      by_cases hmk : m + k = 0
      · simp only [hmk, ↓reduceIte]; module
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hmk), add_zero]; module

/-- The homogeneous degree-`k` linear operator on `virasoroSubalgebra` determined by
`(f, θ, μ, ν)`. -/
noncomputable def virHomogOp (k : ℤ) (f : ℤ → ℂ) (θ μ ν : ℂ) :
    virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra :=
  virBasis.constr ℂ fun i ↦ match i with
    | none => μ • virGen k + (if k = 0 then ν • virCenter else 0)
    | some m => f (m + k) • virGen (m + k) + (if m + k = 0 then θ • virCenter else 0)

/-- Evaluating `virHomogOp k f θ μ ν` on `virGen m`. -/
@[simp, grind =]
theorem virHomogOp_apply_gen (k : ℤ) (f : ℤ → ℂ) (θ μ ν : ℂ) (m : ℤ) :
    virHomogOp k f θ μ ν (virGen m) =
      f (m + k) • virGen (m + k) + (if m + k = 0 then θ • virCenter else 0) := by
  rw [virHomogOp, ← virBasis_some m, Basis.constr_basis]

/-- Evaluating `virHomogOp k f θ μ ν` on `virCenter`. -/
@[simp, grind =]
theorem virHomogOp_apply_center (k : ℤ) (f : ℤ → ℂ) (θ μ ν : ℂ) :
    virHomogOp k f θ μ ν virCenter =
      μ • virGen k + (if k = 0 then ν • virCenter else 0) := by
  rw [virHomogOp, ← virBasis_none, Basis.constr_basis]

/-- Every `virHomogOp k f θ μ ν` is homogeneous of degree `k`. -/
theorem isHomogeneousVirasoroOp_virHomogOp (k : ℤ) (f : ℤ → ℂ) (θ μ ν : ℂ) :
    IsHomogeneousVirasoroOp k (virHomogOp k f θ μ ν) :=
  isHomogeneousVirasoroOp_iff.mpr ⟨f, θ, μ, ν, virHomogOp_apply_gen k f θ μ ν,
    virHomogOp_apply_center k f θ μ ν⟩

/-- Every degree-`k` homogeneous operator on `virasoroSubalgebra` has the form
`virHomogOp k f θ μ ν`. -/
theorem exists_eq_virHomogOp_of_isHomogeneousVirasoroOp {k : ℤ}
    {R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra} (hR : IsHomogeneousVirasoroOp k R) :
    ∃ (f : ℤ → ℂ) (θ μ ν : ℂ), R = virHomogOp k f θ μ ν := by
  obtain ⟨f, θ, μ, ν, hgen, hc⟩ := isHomogeneousVirasoroOp_iff.mp hR
  refine ⟨f, θ, μ, ν, virBasis.ext fun i ↦ ?_⟩
  rcases i with _ | m
  · rw [virBasis_none, hc, virHomogOp_apply_center]
  · rw [virBasis_some, hgen m, virHomogOp_apply_gen]

end VirasoroAlgebra

/-! ### Standard basis `{e₁, e₂, e₃}` and row-matrix correspondence on `sl (Fin 2) ℂ` -/

section Sl2

private noncomputable def sl2CoordEquiv :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.val 1 0, -x.val 0 1, x.val 0 0]
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun v := ⟨Matrix.of ![![v 2, -v 1], ![v 0, -v 2]], by
    simp [Matrix.trace_fin_two]⟩
  left_inv x := by
    apply Subtype.ext
    ext i j
    have htr : x.val 1 1 = -x.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero x
    fin_cases i <;> fin_cases j <;> simp [htr]
  right_inv v := by ext i; fin_cases i <;> simp

/-- The basis `{e₁, e₂, e₃}` of `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` satisfying
`⁅e₁, e₂⁆ = e₃`, `⁅e₁, e₃⁆ = 2 • e₁`, and `⁅e₂, e₃⁆ = -2 • e₂`, realized as
`e₁ = E₁₀`, `e₂ = -E₀₁`, and `e₃ = E₀₀ - E₁₁`. -/
noncomputable def sl2Basis : Basis (Fin 3) ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  Basis.ofEquivFun sl2CoordEquiv

/-- Explicit matrix value of `sl2Basis 0` (`e₁ = E₁₀`). -/
theorem sl2Basis_zero :
    sl2Basis 0 = SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ) := by
  apply Subtype.ext; ext i j
  rw [sl2Basis, Basis.coe_ofEquivFun]
  fin_cases i <;> fin_cases j <;> simp [sl2CoordEquiv]

/-- Explicit matrix value of `sl2Basis 1` (`e₂ = -E₀₁`). -/
theorem sl2Basis_one :
    sl2Basis 1 = -SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ) := by
  apply Subtype.ext; ext i j
  rw [sl2Basis, Basis.coe_ofEquivFun]
  fin_cases i <;> fin_cases j <;> simp [sl2CoordEquiv]

/-- Explicit matrix value of `sl2Basis 2` (`e₃ = E₀₀ - E₁₁`). -/
theorem sl2Basis_two :
    sl2Basis 2 = SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) := by
  apply Subtype.ext; ext i j
  rw [sl2Basis, Basis.coe_ofEquivFun]
  fin_cases i <;> fin_cases j <;> simp [sl2CoordEquiv]

/-- `[e₁, e₂] = e₃` in `sl (Fin 2) ℂ`. -/
@[simp, grind =]
theorem lie_sl2Basis_zero_one : ⁅sl2Basis 0, sl2Basis 1⁆ = sl2Basis 2 := by
  rw [sl2Basis_zero, sl2Basis_one, sl2Basis_two, lie_neg, ← lie_skew, neg_neg]
  simp

/-- `[e₁, e₃] = 2 • e₁` in `sl (Fin 2) ℂ`. -/
@[simp, grind =]
theorem lie_sl2Basis_zero_two : ⁅sl2Basis 0, sl2Basis 2⁆ = (2 : ℂ) • sl2Basis 0 := by
  rw [sl2Basis_zero, sl2Basis_two, ← lie_skew,
    TauCeti.lie_singleSubSingle_single_swap (R := ℂ) zero_ne_one 1, neg_neg]

/-- `[e₂, e₃] = -2 • e₂` in `sl (Fin 2) ℂ`. -/
@[simp, grind =]
theorem lie_sl2Basis_one_two : ⁅sl2Basis 1, sl2Basis 2⁆ = -(2 : ℂ) • sl2Basis 1 := by
  rw [sl2Basis_one, sl2Basis_two, neg_lie, ← lie_skew,
    TauCeti.lie_singleSubSingle_single (R := ℂ) zero_ne_one 1, neg_neg, smul_neg, neg_smul,
    neg_neg]

/-- `[e₂, e₁] = -e₃` in `sl (Fin 2) ℂ`. -/
@[simp, grind =]
theorem lie_sl2Basis_one_zero : ⁅sl2Basis 1, sl2Basis 0⁆ = -sl2Basis 2 := by
  rw [← lie_skew, lie_sl2Basis_zero_one]

/-- `[e₃, e₁] = -2 • e₁` in `sl (Fin 2) ℂ`. -/
@[simp, grind =]
theorem lie_sl2Basis_two_zero : ⁅sl2Basis 2, sl2Basis 0⁆ = -(2 : ℂ) • sl2Basis 0 := by
  rw [← lie_skew, lie_sl2Basis_zero_two, neg_smul]

/-- `[e₃, e₂] = 2 • e₂` in `sl (Fin 2) ℂ`. -/
@[simp, grind =]
theorem lie_sl2Basis_two_one : ⁅sl2Basis 2, sl2Basis 1⁆ = (2 : ℂ) • sl2Basis 1 := by
  rw [← lie_skew, lie_sl2Basis_one_two, neg_smul, neg_neg]

/-- Representation coordinate extraction for `sl2Basis`: `(sl2Basis.repr x) 0 = x.val 1 0`. -/
@[simp, grind =]
theorem sl2Basis_repr_zero (x : SpecialLinear.sl (Fin 2) ℂ) :
    (sl2Basis.repr x) 0 = x.val 1 0 := by
  simp [sl2Basis, sl2CoordEquiv]

/-- Representation coordinate extraction for `sl2Basis`: `(sl2Basis.repr x) 1 = -x.val 0 1`. -/
@[simp, grind =]
theorem sl2Basis_repr_one (x : SpecialLinear.sl (Fin 2) ℂ) :
    (sl2Basis.repr x) 1 = -x.val 0 1 := by
  simp [sl2Basis, sl2CoordEquiv]

/-- Representation coordinate extraction for `sl2Basis`: `(sl2Basis.repr x) 2 = x.val 0 0`. -/
@[simp, grind =]
theorem sl2Basis_repr_two (x : SpecialLinear.sl (Fin 2) ℂ) :
    (sl2Basis.repr x) 2 = x.val 0 0 := by
  simp [sl2Basis, sl2CoordEquiv]

/-- Coordinate extraction for `sl2Basis`: `sl2Basis.coord 0 x = x.val 1 0`. -/
theorem sl2Basis_coord_zero (x : SpecialLinear.sl (Fin 2) ℂ) :
    sl2Basis.coord 0 x = x.val 1 0 := by
  simp [Basis.coord_apply]

/-- Coordinate extraction for `sl2Basis`: `sl2Basis.coord 1 x = -x.val 0 1`. -/
theorem sl2Basis_coord_one (x : SpecialLinear.sl (Fin 2) ℂ) :
    sl2Basis.coord 1 x = -x.val 0 1 := by
  simp [Basis.coord_apply]

/-- Coordinate extraction for `sl2Basis`: `sl2Basis.coord 2 x = x.val 0 0`. -/
theorem sl2Basis_coord_two (x : SpecialLinear.sl (Fin 2) ℂ) :
    sl2Basis.coord 2 x = x.val 0 0 := by
  simp [Basis.coord_apply]

/-- Row-convention matrix of a linear operator `R : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ`,
so that `R (sl2Basis i) = ∑ j, M i j • sl2Basis j`. -/
noncomputable def rowMatrixOfEnd (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (LinearMap.toMatrix sl2Basis sl2Basis R).transpose

/-- Operator `sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ` associated to a row-convention `3 × 3` matrix. -/
noncomputable def endOfRowMatrix (M : Matrix (Fin 3) (Fin 3) ℂ) :
    SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
  Matrix.toLin sl2Basis sl2Basis M.transpose

/-- Action of `endOfRowMatrix M` on the basis vectors `sl2Basis i`. -/
@[simp, grind =]
theorem endOfRowMatrix_apply_basis (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    endOfRowMatrix M (sl2Basis i) = ∑ j : Fin 3, M i j • sl2Basis j := by
  rw [endOfRowMatrix, Matrix.toLin_self]
  simp

/-- Entrywise formula for `rowMatrixOfEnd R`. -/
@[simp, grind =]
theorem rowMatrixOfEnd_apply
    (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) (i j : Fin 3) :
    rowMatrixOfEnd R i j = sl2Basis.coord j (R (sl2Basis i)) := by
  simp [rowMatrixOfEnd, LinearMap.toMatrix_apply, Basis.coord_apply]

/-- `endOfRowMatrix` is left inverse to `rowMatrixOfEnd`. -/
@[simp, grind =]
theorem endOfRowMatrix_rowMatrixOfEnd
    (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    endOfRowMatrix (rowMatrixOfEnd R) = R := by
  apply sl2Basis.ext
  intro i
  rw [endOfRowMatrix_apply_basis]
  conv_rhs => rw [← sl2Basis.sum_repr (R (sl2Basis i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowMatrixOfEnd_apply, Basis.coord_apply]

/-- `rowMatrixOfEnd` is left inverse to `endOfRowMatrix`. -/
@[simp, grind =]
theorem rowMatrixOfEnd_endOfRowMatrix (M : Matrix (Fin 3) (Fin 3) ℂ) :
    rowMatrixOfEnd (endOfRowMatrix M) = M := by
  ext i j
  rw [rowMatrixOfEnd_apply, endOfRowMatrix_apply_basis, map_sum]
  simp [Finsupp.single_apply]

/-- `rowMatrixOfEnd` reverses multiplication:
`rowMatrixOfEnd (S ∘ₗ R) = rowMatrixOfEnd R * rowMatrixOfEnd S`. -/
theorem rowMatrixOfEnd_comp
    (S R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    rowMatrixOfEnd (S.comp R) = rowMatrixOfEnd R * rowMatrixOfEnd S := by
  rw [rowMatrixOfEnd, rowMatrixOfEnd, rowMatrixOfEnd,
    LinearMap.toMatrix_comp sl2Basis sl2Basis sl2Basis S R, Matrix.transpose_mul]

/-- `rowMatrixOfEnd LinearMap.id = 1`. -/
@[simp, grind =]
theorem rowMatrixOfEnd_id :
    rowMatrixOfEnd (LinearMap.id : Module.End ℂ (SpecialLinear.sl (Fin 2) ℂ)) = 1 := by
  simp [rowMatrixOfEnd]

/-- `endOfRowMatrix` reverses multiplication:
`endOfRowMatrix (M * N) = (endOfRowMatrix N).comp (endOfRowMatrix M)`. -/
theorem endOfRowMatrix_mul (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    endOfRowMatrix (M * N) = (endOfRowMatrix N).comp (endOfRowMatrix M) := by
  apply (show Function.Injective rowMatrixOfEnd from
    fun _ _ h ↦ by simpa using congrArg endOfRowMatrix h)
  rw [rowMatrixOfEnd_comp, rowMatrixOfEnd_endOfRowMatrix, rowMatrixOfEnd_endOfRowMatrix,
    rowMatrixOfEnd_endOfRowMatrix]

/-- `endOfRowMatrix M` is bijective iff `M.det ≠ 0`. -/
theorem bijective_endOfRowMatrix_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Function.Bijective (endOfRowMatrix M) ↔ M.det ≠ 0 := by
  constructor
  · intro hbij
    let e := LinearEquiv.ofBijective (endOfRowMatrix M) hbij
    have hinv : rowMatrixOfEnd e.symm.toLinearMap * M = 1 := by
      rw [← rowMatrixOfEnd_endOfRowMatrix M, ← rowMatrixOfEnd_comp]
      have hid : (endOfRowMatrix M).comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ e.apply_symm_apply x
      rw [hid, rowMatrixOfEnd_id]
    have hdet : (rowMatrixOfEnd e.symm.toLinearMap).det * M.det = 1 := by
      rw [← Matrix.det_mul, hinv, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one hdet
  · intro hdet
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    obtain ⟨u, hu⟩ := hunit
    let U : Matrix (Fin 3) (Fin 3) ℂ := ↑u⁻¹
    refine ⟨Function.HasLeftInverse.injective ⟨endOfRowMatrix U, fun x ↦ ?_⟩,
      Function.HasRightInverse.surjective ⟨endOfRowMatrix U, fun x ↦ ?_⟩⟩
    · calc endOfRowMatrix U (endOfRowMatrix M x)
          = ((endOfRowMatrix U).comp (endOfRowMatrix M)) x := rfl
        _ = endOfRowMatrix (M * U) x := by rw [← endOfRowMatrix_mul]
        _ = endOfRowMatrix (1 : Matrix (Fin 3) (Fin 3) ℂ) x := by
          rw [show M * U = 1 from by rw [← hu]; exact u.mul_inv]
        _ = x := by rw [← rowMatrixOfEnd_id, endOfRowMatrix_rowMatrixOfEnd]; rfl
    · calc endOfRowMatrix M (endOfRowMatrix U x)
          = ((endOfRowMatrix M).comp (endOfRowMatrix U)) x := rfl
        _ = endOfRowMatrix (U * M) x := by rw [← endOfRowMatrix_mul]
        _ = endOfRowMatrix (1 : Matrix (Fin 3) (Fin 3) ℂ) x := by
          rw [show U * M = 1 from by rw [← hu]; exact u.inv_mul]
        _ = x := by rw [← rowMatrixOfEnd_id, endOfRowMatrix_rowMatrixOfEnd]; rfl

/-- `R : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ` is bijective iff `(rowMatrixOfEnd R).det ≠ 0`. -/
theorem bijective_iff_det_rowMatrixOfEnd_ne_zero
    (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    Function.Bijective R ↔ (rowMatrixOfEnd R).det ≠ 0 := by
  conv_lhs => rw [← endOfRowMatrix_rowMatrixOfEnd R]
  exact bijective_endOfRowMatrix_iff (rowMatrixOfEnd R)

end Sl2

end Papers.arxiv_2411_14731
