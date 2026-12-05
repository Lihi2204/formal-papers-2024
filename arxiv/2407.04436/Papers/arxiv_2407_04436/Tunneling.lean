module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bikram Adhikary and Md Abu Talhamainuddin Ansary, "A Tunneling Method for Nonlinear Multi-objective
Optimization Problems", arXiv:2407.04436 (2025-10-03 revision; formatted for Annals of Mathematical
Sciences and Applications, 2026), https://arxiv.org/abs/2407.04436. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_04436.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multi-Objective Tunneling Function, Feasible Set, and First-Order Criticality

This module formalizes the tunneling problem `(TP)`, the multi-objective auxiliary tunneling
function, its calculus, and KKT criticality for `(TP)` in Section 3 (lines 193–226) of Bikram
Adhikary and Md Abu Talhamainuddin Ansary, *A Tunneling Method for Nonlinear Multi-objective
Optimization Problems* (`arXiv:2407.04436`, `2025-10-03` revision `tunnel_amsa_final.tex`,
formatted for *Annals of Mathematical Sciences and Applications*, 2026):

- **Multi-objective tunneling function and feasible set**: `Papers.arxiv_2407_04436.tunnelingFun`
  (the finite real expression `(ψ_k(z) - ψ_k(z^*)) / ‖z - z^*‖^{2η}` away from the anchor `z^*`),
  `Papers.arxiv_2407_04436.tunnelingFunEReal` (extended by `⊤` at `z = z^*`), and
  `Papers.arxiv_2407_04436.tunnelingFeasibleSet`
  (`{z ∈ boxSet lb ub | ∀ k, tunnelingFunEReal ψ z^* η z k ≤ 0}`).
- **Algebraic decomposition and Fréchet calculus**: equivalence between
  `tunnelingFun ψ z^* η z k ≤ 0` and `ψ z k ≤ ψ z^* k` for `z ≠ z^*`, exact difference identity
  `Papers.arxiv_2407_04436.tunnelingFun_sub_eq`, finite-step monotonicity
  `Papers.arxiv_2407_04436.tunnelingFun_sub_lt_zero_of_closer`, and exact gradient
  `Papers.arxiv_2407_04436.gradient_tunnelingFun`.
- **KKT criticality of `(TP)` and global weak efficiency transfer**:
  `Papers.arxiv_2407_04436.IsTunnelingCriticalPoint` (proved equivalent to box criticality of
  `tunnelingFun` on `tunnelingFeasibleSet` and satisfied by every locally weakly efficient point of
  `(TP)` via `Papers.arxiv_2407_04436.isTunnelingCriticalPoint_of_isLocallyWeaklyEfficient`), plus
  unconditional weak-efficiency and criticality transfer whenever the anchor `z^*` is globally
  weakly efficient for `(MOP_BC)` (`isWeaklyEfficient_of_mem_tunnelingFeasibleSet`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_mem_tunnelingFeasibleSet_of_isWeaklyEfficient`).

Criticality transfer from local efficient anchors and Theorem 3.1 are developed in
`Papers.arxiv_2407_04436.CriticalityTransfer` (see also `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2407_04436.tunnelingFun`, `Papers.arxiv_2407_04436.tunnelingFunEReal`,
  `Papers.arxiv_2407_04436.tunnelingFeasibleSet`,
  `Papers.arxiv_2407_04436.mem_tunnelingFeasibleSet_ereal_iff`,
  `Papers.arxiv_2407_04436.mem_tunnelingFeasibleSet_iff`,
  `Papers.arxiv_2407_04436.tunnelingFun_le_zero_iff`,
  `Papers.arxiv_2407_04436.tunnelingFun_lt_zero_iff`,
  `Papers.arxiv_2407_04436.isLocallyEfficient_tunneling_imp_le_anchor`.
- `Papers.arxiv_2407_04436.tunnelingFun_sub_eq`,
  `Papers.arxiv_2407_04436.tunnelingFun_sub_lt_zero_of_closer`,
  `Papers.arxiv_2407_04436.hasGradientAt_tunnelingFun`,
  `Papers.arxiv_2407_04436.gradient_tunnelingFun`,
  `Papers.arxiv_2407_04436.differentiableAt_tunnelingFun`,
  `Papers.arxiv_2407_04436.inner_gradient_tunnelingFun`.
- `Papers.arxiv_2407_04436.IsTunnelingCriticalPoint`,
  `Papers.arxiv_2407_04436.isTunnelingCriticalPoint_iff_boxCritical`,
  `Papers.arxiv_2407_04436.isTunnelingCriticalPoint_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_2407_04436.isWeaklyEfficient_of_mem_tunnelingFeasibleSet`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_mem_tunnelingFeasibleSet_of_isWeaklyEfficient`.

## Source correspondence

Anchored to `tunnel_amsa_final.tex` (Section 3):

- Tunneling problem `(TP)` and auxiliary function `𝕋_k(z)` (lines 202–221):
  `Papers.arxiv_2407_04436.tunnelingFun`, `Papers.arxiv_2407_04436.tunnelingFunEReal`,
  `Papers.arxiv_2407_04436.tunnelingFeasibleSet`,
  `Papers.arxiv_2407_04436.isLocallyEfficient_tunneling_imp_le_anchor`,
  `Papers.arxiv_2407_04436.isWeaklyEfficient_of_mem_tunnelingFeasibleSet`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_mem_tunnelingFeasibleSet_of_isWeaklyEfficient`.
- Difference decomposition and descent inequality from the proof of Theorem 3.1 (lines 247–307):
  `Papers.arxiv_2407_04436.tunnelingFun_sub_eq`,
  `Papers.arxiv_2407_04436.tunnelingFun_sub_lt_zero_of_closer`.
- First-order criticality of `(TP)` (lines 227–231, 350–351):
  `Papers.arxiv_2407_04436.IsTunnelingCriticalPoint`,
  `Papers.arxiv_2407_04436.isTunnelingCriticalPoint_of_isLocallyWeaklyEfficient`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2407_04436

section TunnelingDef

variable {n m : ℕ}

/-- Real-valued multi-objective tunneling function
`(ψ z k - ψ zStar k) / (⟪z - zStar, z - zStar⟫) ^ η` away from the anchor `zStar` (use
`tunnelingFunEReal` for the extended value `⊤` at `z = zStar`). -/
noncomputable def tunnelingFun (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : Fin m) : ℝ :=
  (ψ z k - ψ zStar k) / (inner ℝ (z - zStar) (z - zStar)) ^ η

/-- Definitional unfolding of `Papers.arxiv_2407_04436.tunnelingFun`. -/
theorem tunnelingFun_def (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    tunnelingFun ψ zStar η z k =
      (ψ z k - ψ zStar k) / (inner ℝ (z - zStar) (z - zStar)) ^ η := rfl

/-- Equivalent norm-power expression `(ψ z k - ψ zStar k) / ‖z - zStar‖ ^ (2 * η)`. -/
theorem tunnelingFun_eq_div_norm_rpow (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    tunnelingFun ψ zStar η z k = (ψ z k - ψ zStar k) / ‖z - zStar‖ ^ (2 * η) := by
  rw [tunnelingFun_def, real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖z - zStar‖ 2,
    ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]

/-- Extended-real tunneling function taking `⊤` at the anchor `z = zStar` and
`(tunnelingFun ψ zStar η z k : EReal)` for `z ≠ zStar`. -/
noncomputable def tunnelingFunEReal (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    EReal :=
  by classical exact if z = zStar then ⊤ else (tunnelingFun ψ zStar η z k : EReal)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.tunnelingFunEReal`. -/
theorem tunnelingFunEReal_def (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    tunnelingFunEReal ψ zStar η z k =
      by classical exact if z = zStar then ⊤ else (tunnelingFun ψ zStar η z k : EReal) := rfl

/-- Value of `tunnelingFunEReal` at the anchor `zStar`. -/
@[simp]
theorem tunnelingFunEReal_self (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) (k : Fin m) :
    tunnelingFunEReal ψ zStar η zStar k = ⊤ := by
  simp [tunnelingFunEReal]

/-- Value of `tunnelingFunEReal` away from the anchor `zStar`. -/
theorem tunnelingFunEReal_of_ne (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) {z : EuclideanSpace ℝ (Fin n)} (hne : z ≠ zStar)
    (k : Fin m) :
    tunnelingFunEReal ψ zStar η z k = (tunnelingFun ψ zStar η z k : EReal) := by
  simp [tunnelingFunEReal, hne]

private lemma norm_sub_rpow_pos {z zStar : EuclideanSpace ℝ (Fin n)} (hne : z ≠ zStar) (η : ℝ) :
    0 < ‖z - zStar‖ ^ (2 * η) :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (2 * η)

/-- For `z ≠ zStar`, `tunnelingFun ψ zStar η z k ≤ 0` holds iff `ψ z k ≤ ψ zStar k`. -/
theorem tunnelingFun_le_zero_iff {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zStar z : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hne : z ≠ zStar) (k : Fin m) :
    tunnelingFun ψ zStar η z k ≤ 0 ↔ ψ z k ≤ ψ zStar k := by
  rw [tunnelingFun_eq_div_norm_rpow, div_nonpos_iff]
  have hpos := norm_sub_rpow_pos hne η
  constructor
  · rintro (⟨_, hden⟩ | ⟨hnum, _⟩) <;> linarith
  · intro hle
    exact Or.inr ⟨sub_nonpos.mpr hle, hpos.le⟩

/-- For `z ≠ zStar`, `tunnelingFun ψ zStar η z k < 0` holds iff `ψ z k < ψ zStar k`. -/
theorem tunnelingFun_lt_zero_iff {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zStar z : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hne : z ≠ zStar) (k : Fin m) :
    tunnelingFun ψ zStar η z k < 0 ↔ ψ z k < ψ zStar k := by
  rw [tunnelingFun_eq_div_norm_rpow, div_neg_iff]
  have hpos := norm_sub_rpow_pos hne η
  constructor
  · rintro (⟨_, hden⟩ | ⟨hnum, _⟩) <;> linarith
  · intro hlt
    exact Or.inr ⟨sub_neg.mpr hlt, hpos⟩

/-- Feasible set of the tunneling problem `(TP)`: box-feasible points `z` satisfying
`tunnelingFunEReal ψ zStar η z k ≤ 0` for all `k : Fin m`. -/
def tunnelingFeasibleSet (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | z ∈ boxSet lb ub ∧ ∀ k : Fin m, tunnelingFunEReal ψ zStar η z k ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2407_04436.tunnelingFeasibleSet`. -/
theorem tunnelingFeasibleSet_def (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    tunnelingFeasibleSet lb ub ψ zStar η =
      {z | z ∈ boxSet lb ub ∧ ∀ k : Fin m, tunnelingFunEReal ψ zStar η z k ≤ 0} := rfl

/-- Extended-real membership characterization for `Papers.arxiv_2407_04436.tunnelingFeasibleSet`. -/
@[simp, grind =]
theorem mem_tunnelingFeasibleSet_ereal_iff {lb ub zStar z : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ} :
    z ∈ tunnelingFeasibleSet lb ub ψ zStar η ↔
      z ∈ boxSet lb ub ∧ ∀ k : Fin m, tunnelingFunEReal ψ zStar η z k ≤ 0 := Iff.rfl

/-- Membership in `tunnelingFeasibleSet` when `m ≥ 1` is equivalent to `z ∈ boxSet lb ub`,
`z ≠ zStar`, and `∀ k, ψ z k ≤ ψ zStar k`. -/
theorem mem_tunnelingFeasibleSet_iff [NeZero m] {lb ub zStar z : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ} :
    z ∈ tunnelingFeasibleSet lb ub ψ zStar η ↔
      z ∈ boxSet lb ub ∧ z ≠ zStar ∧ ∀ k : Fin m, ψ z k ≤ ψ zStar k := by
  constructor
  · rintro ⟨hbox, hT⟩
    have hne : z ≠ zStar := by
      intro heq
      subst heq
      have h0 := hT (0 : Fin m)
      simp at h0
    refine ⟨hbox, hne, fun k ↦ ?_⟩
    have hk := hT k
    rw [tunnelingFunEReal_of_ne ψ zStar η hne k] at hk
    have hk' : tunnelingFun ψ zStar η z k ≤ 0 := by exact_mod_cast hk
    exact (tunnelingFun_le_zero_iff hne k).mp hk'
  · rintro ⟨hbox, hne, hψ⟩
    refine ⟨hbox, fun k ↦ ?_⟩
    rw [tunnelingFunEReal_of_ne ψ zStar η hne k]
    have hk : tunnelingFun ψ zStar η z k ≤ 0 := (tunnelingFun_le_zero_iff hne k).mpr (hψ k)
    exact_mod_cast hk

/-- Every locally Pareto-efficient point `zBar` of `(TP)` with `m ≥ 1` lies in `boxSet lb ub`,
differs from `zStar`, and satisfies `ψ zBar k ≤ ψ zStar k` for every objective `k : Fin m`. -/
theorem isLocallyEfficient_tunneling_imp_le_anchor [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ}
    (hloc : Multiobjective.IsLocallyEfficient
      (tunnelingFeasibleSet lb ub ψ zStar η) (tunnelingFun ψ zStar η) zBar) :
    zBar ∈ boxSet lb ub ∧ zBar ≠ zStar ∧ ∀ k : Fin m, ψ zBar k ≤ ψ zStar k :=
  mem_tunnelingFeasibleSet_iff.mp hloc.mem

/-- If the anchor `zStar` is globally weakly efficient for `(MOP_BC)` (`m ≥ 1`), then every
feasible point `zBar` of `(TP)` is also globally weakly efficient for `(MOP_BC)`. -/
theorem isWeaklyEfficient_of_mem_tunnelingFeasibleSet [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ}
    (hW : Multiobjective.IsWeaklyEfficient (boxSet lb ub) ψ zStar)
    (hmem : zBar ∈ tunnelingFeasibleSet lb ub ψ zStar η) :
    Multiobjective.IsWeaklyEfficient (boxSet lb ub) ψ zBar := by
  obtain ⟨hbox, -, hle⟩ := mem_tunnelingFeasibleSet_iff.mp hmem
  rw [Multiobjective.isWeaklyEfficient_iff]
  refine ⟨hbox, fun z hz hdom ↦ hW.not_stronglyDominates hz fun k ↦ ?_⟩
  exact (hdom k).trans_le (hle k)

/-- If the anchor `zStar` is globally weakly efficient for `(MOP_BC)` (`m ≥ 1`), then every
feasible point `zBar` of `(TP)` at which each `ψ · k` is Fréchet differentiable is automatically a
critical point of `(MOP_BC)`. -/
theorem isCriticalPoint_of_mem_tunnelingFeasibleSet_of_isWeaklyEfficient [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ}
    (hW : Multiobjective.IsWeaklyEfficient (boxSet lb ub) ψ zStar)
    (hmem : zBar ∈ tunnelingFeasibleSet lb ub ψ zStar η)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zBar) :
    IsCriticalPoint lb ub ψ zBar :=
  isCriticalPoint_of_isWeaklyEfficient (isWeaklyEfficient_of_mem_tunnelingFeasibleSet hW hmem)
    hdiff

end TunnelingDef

/-! ### Algebraic decomposition and gradient of the tunneling function -/

section TunnelingCalculus

variable {n m : ℕ}

/-- Exact two-term algebraic decomposition of tunneling-function differences for `zBar ≠ zStar`
and `z' ≠ zStar`:
`T_k(z') - T_k(zBar) = (ψ_k(z') - ψ_k(zBar)) / ‖z' - z^*‖^{2η} +
(ψ_k(zBar) - ψ_k(z^*)) * (‖zBar - z^*‖^{2η} - ‖z' - z^*‖^{2η}) /
(‖z' - z^*‖^{2η} * ‖zBar - z^*‖^{2η})`. -/
theorem tunnelingFun_sub_eq {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zStar zBar z' : EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (hBar : zBar ≠ zStar) (hz' : z' ≠ zStar) (k : Fin m) :
    tunnelingFun ψ zStar η z' k - tunnelingFun ψ zStar η zBar k =
      (ψ z' k - ψ zBar k) / ‖z' - zStar‖ ^ (2 * η) +
      ((ψ zBar k - ψ zStar k) * (‖zBar - zStar‖ ^ (2 * η) - ‖z' - zStar‖ ^ (2 * η))) /
        (‖z' - zStar‖ ^ (2 * η) * ‖zBar - zStar‖ ^ (2 * η)) := by
  rw [tunnelingFun_eq_div_norm_rpow, tunnelingFun_eq_div_norm_rpow]
  have h1 : ‖z' - zStar‖ ^ (2 * η) ≠ 0 := (norm_sub_rpow_pos hz' η).ne'
  have h2 : ‖zBar - zStar‖ ^ (2 * η) ≠ 0 := (norm_sub_rpow_pos hBar η).ne'
  field_simp [h1, h2]
  ring

/-- Strict tunneling decrease along any step closer to the anchor: if `zBar ≠ zStar`,
`zBar + α • d ≠ zStar`, `η > 0`, `ψ zBar k ≤ ψ zStar k`, `ψ (zBar + α • d) k < ψ zBar k`, and
`‖zBar + α • d - zStar‖ ≤ ‖zBar - zStar‖`, then
`tunnelingFun ψ zStar η (zBar + α • d) k < tunnelingFun ψ zStar η zBar k`. -/
theorem tunnelingFun_sub_lt_zero_of_closer {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zStar zBar d : EuclideanSpace ℝ (Fin n)} {η α : ℝ} (hη : 0 < η)
    (hBar : zBar ≠ zStar) (hstep : zBar + α • d ≠ zStar)
    {k : Fin m} (hfeas : ψ zBar k ≤ ψ zStar k)
    (hdesc : ψ (zBar + α • d) k < ψ zBar k)
    (hcloser : ‖zBar + α • d - zStar‖ ≤ ‖zBar - zStar‖) :
    tunnelingFun ψ zStar η (zBar + α • d) k < tunnelingFun ψ zStar η zBar k := by
  rw [← sub_neg, tunnelingFun_sub_eq hBar hstep k]
  have hpos1 : 0 < ‖zBar + α • d - zStar‖ ^ (2 * η) := norm_sub_rpow_pos hstep η
  have hpos2 : 0 < ‖zBar - zStar‖ ^ (2 * η) := norm_sub_rpow_pos hBar η
  have hterm1 : (ψ (zBar + α • d) k - ψ zBar k) / ‖zBar + α • d - zStar‖ ^ (2 * η) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hdesc) hpos1
  have hrpow_le : ‖zBar + α • d - zStar‖ ^ (2 * η) ≤ ‖zBar - zStar‖ ^ (2 * η) :=
    Real.rpow_le_rpow (norm_nonneg _) hcloser (by linarith)
  have hterm2 :
      ((ψ zBar k - ψ zStar k) *
        (‖zBar - zStar‖ ^ (2 * η) - ‖zBar + α • d - zStar‖ ^ (2 * η))) /
        (‖zBar + α • d - zStar‖ ^ (2 * η) * ‖zBar - zStar‖ ^ (2 * η)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfeas) (sub_nonneg.mpr hrpow_le))
      (mul_pos hpos1 hpos2).le
  linarith

/-- Exact gradient of `tunnelingFun ψ zStar η · k` at any point `z ≠ zStar` where `ψ · k` is
Fréchet differentiable:
`∇ T_k(z) = ‖z - z^*‖^{-2η} • (∇ ψ_k(z) - (2η (ψ_k(z) - ψ_k(z^*)) / ‖z - z^*‖²) • (z - z^*))`. -/
theorem hasGradientAt_tunnelingFun {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zStar z : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hne : z ≠ zStar) (k : Fin m)
    (hdiff : DifferentiableAt ℝ (fun y ↦ ψ y k) z) :
    HasGradientAt (fun y ↦ tunnelingFun ψ zStar η y k)
      ((‖z - zStar‖ ^ (2 * η))⁻¹ •
        (∇ (fun y ↦ ψ y k) z -
          ((2 * η * (ψ z k - ψ zStar k)) / ‖z - zStar‖ ^ 2) • (z - zStar))) z := by
  have hsub_ne : z - zStar ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖z - zStar‖ := norm_pos_iff.mpr hsub_ne
  have hsq_pos : 0 < ‖z - zStar‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hfun_eq : (fun y ↦ tunnelingFun ψ zStar η y k) =
      fun y ↦ (ψ y k - ψ zStar k) * (‖y - zStar‖ ^ 2) ^ (-η) := by
    ext y
    rw [tunnelingFun_def, real_inner_self_eq_norm_sq, div_eq_mul_inv,
      ← Real.rpow_neg (sq_nonneg _)]
  rw [hfun_eq]
  have hnum : HasFDerivAt (fun y ↦ ψ y k - ψ zStar k)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (fun y ↦ ψ y k) z)) z := by
    refine ((hdiff.hasGradientAt.hasFDerivAt).sub
      (hasFDerivAt_const (ψ zStar k) z)).congr_fderiv ?_
    ext v
    simp
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - zStar‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (z - zStar)) z := by
    have h1 := (hasStrictFDerivAt_norm_sq (z - zStar)).hasFDerivAt
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const zStar z)
    refine (h1.comp z h2).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-η)) ((-η) * (‖z - zStar‖ ^ 2) ^ (-η - 1))
      (‖z - zStar‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hsq_pos.ne')
  have hden : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y - zStar‖ ^ 2) ^ (-η))
      (((-η) * (‖z - zStar‖ ^ 2) ^ (-η - 1)) •
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (z - zStar))) z := by
    refine (hpow.hasFDerivAt.comp z hsq).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hnum.mul hden).congr_fderiv ?_
  ext v
  simp only [map_smul, map_sub, smul_apply, sub_apply, add_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hpow1 : (‖z - zStar‖ ^ 2) ^ (-η) = (‖z - zStar‖ ^ (2 * η))⁻¹ := by
    rw [← Real.rpow_natCast ‖z - zStar‖ 2, ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat,
      mul_neg, Real.rpow_neg hnorm_pos.le]
  have hpow2 : (‖z - zStar‖ ^ 2) ^ (-η - 1) = (‖z - zStar‖ ^ (2 * η))⁻¹ / ‖z - zStar‖ ^ 2 := by
    rw [Real.rpow_sub hsq_pos, Real.rpow_one, hpow1]
  rw [hpow1, hpow2]
  ring

/-- Gradient formula for `tunnelingFun ψ zStar η · k` at `z ≠ zStar`. -/
theorem gradient_tunnelingFun {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zStar z : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hne : z ≠ zStar) (k : Fin m)
    (hdiff : DifferentiableAt ℝ (fun y ↦ ψ y k) z) :
    ∇ (fun y ↦ tunnelingFun ψ zStar η y k) z =
      (‖z - zStar‖ ^ (2 * η))⁻¹ •
        (∇ (fun y ↦ ψ y k) z -
          ((2 * η * (ψ z k - ψ zStar k)) / ‖z - zStar‖ ^ 2) • (z - zStar)) :=
  (hasGradientAt_tunnelingFun hne k hdiff).gradient

/-- Differentiability of `tunnelingFun ψ zStar η · k` at `z ≠ zStar`. -/
theorem differentiableAt_tunnelingFun {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zStar z : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hne : z ≠ zStar) (k : Fin m)
    (hdiff : DifferentiableAt ℝ (fun y ↦ ψ y k) z) :
    DifferentiableAt ℝ (fun y ↦ tunnelingFun ψ zStar η y k) z :=
  (hasGradientAt_tunnelingFun hne k hdiff).differentiableAt

/-- Directional derivative of `tunnelingFun ψ zStar η · k` along `d`:
`⟪∇ T_k(z), d⟫ = ‖z - z^*‖^{-2η} * (⟪∇ ψ_k(z), d⟫ - (2η (ψ_k(z) - ψ_k(z^*)) / ‖z - z^*‖²) *
⟪z - z^*, d⟫)`. -/
theorem inner_gradient_tunnelingFun {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zStar z d : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hne : z ≠ zStar) (k : Fin m)
    (hdiff : DifferentiableAt ℝ (fun y ↦ ψ y k) z) :
    inner ℝ (∇ (fun y ↦ tunnelingFun ψ zStar η y k) z) d =
      (‖z - zStar‖ ^ (2 * η))⁻¹ *
        (inner ℝ (∇ (fun y ↦ ψ y k) z) d -
          ((2 * η * (ψ z k - ψ zStar k)) / ‖z - zStar‖ ^ 2) * inner ℝ (z - zStar) d) := by
  rw [gradient_tunnelingFun hne k hdiff, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real]

end TunnelingCalculus

/-! ### Critical points of the tunneling problem `(TP)` -/

section TunnelingCriticality

variable {n m : ℕ}

/-- A point `zBar` is a critical point of the tunneling problem `(TP)` if `zBar` is feasible for
`(TP)` (`zBar ∈ boxSet lb ub`, `zBar ≠ zStar`, `∀ k, ψ zBar k ≤ ψ zStar k`) and satisfies the
KKT criticality condition for the multi-objective tunneling problem with box constraints and
inequality constraints `tunnelingFun ψ zStar η z k ≤ 0`: there exist nonnegative multipliers
`lam, ν : Fin m → ℝ` and `μUpper, μLower : Fin n → ℝ` with `lam ≠ 0`, complementary slackness
`ν k * tunnelingFun ψ zStar η zBar k = 0`, `μUpper i * (zBar i - ub i) = 0`,
`μLower i * (lb i - zBar i) = 0`, and stationarity
`∑ k, (lam k + ν k) • ∇ T_k(zBar) + ∑ i, μUpper i • e_i - ∑ i, μLower i • e_i = 0`. -/
def IsTunnelingCriticalPoint (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (zBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  zBar ∈ boxSet lb ub ∧ zBar ≠ zStar ∧ (∀ k : Fin m, ψ zBar k ≤ ψ zStar k) ∧
    ∃ (lam ν : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
      lam ≠ 0 ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, 0 ≤ ν k) ∧
      (∀ i, 0 ≤ μUpper i) ∧ (∀ i, 0 ≤ μLower i) ∧
      (∀ k, ν k * tunnelingFun ψ zStar η zBar k = 0) ∧
      (∀ i, μUpper i * (zBar i - ub i) = 0) ∧
      (∀ i, μLower i * (lb i - zBar i) = 0) ∧
      (∑ k : Fin m, (lam k + ν k) • ∇ (fun y ↦ tunnelingFun ψ zStar η y k) zBar) +
        (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
        (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ)) = 0

/-- Definitional unfolding of `Papers.arxiv_2407_04436.IsTunnelingCriticalPoint`. -/
theorem isTunnelingCriticalPoint_def (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (zBar : EuclideanSpace ℝ (Fin n)) :
    IsTunnelingCriticalPoint lb ub ψ zStar η zBar =
      (zBar ∈ boxSet lb ub ∧ zBar ≠ zStar ∧ (∀ k : Fin m, ψ zBar k ≤ ψ zStar k) ∧
        ∃ (lam ν : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
          lam ≠ 0 ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, 0 ≤ ν k) ∧
          (∀ i, 0 ≤ μUpper i) ∧ (∀ i, 0 ≤ μLower i) ∧
          (∀ k, ν k * tunnelingFun ψ zStar η zBar k = 0) ∧
          (∀ i, μUpper i * (zBar i - ub i) = 0) ∧
          (∀ i, μLower i * (lb i - zBar i) = 0) ∧
          (∑ k : Fin m, (lam k + ν k) • ∇ (fun y ↦ tunnelingFun ψ zStar η y k) zBar) +
            (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
            (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ)) = 0) := rfl

/-- Characterization of `Papers.arxiv_2407_04436.IsTunnelingCriticalPoint`. -/
@[simp, grind =]
theorem isTunnelingCriticalPoint_iff {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ} :
    IsTunnelingCriticalPoint lb ub ψ zStar η zBar ↔
      zBar ∈ boxSet lb ub ∧ zBar ≠ zStar ∧ (∀ k : Fin m, ψ zBar k ≤ ψ zStar k) ∧
        ∃ (lam ν : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
          lam ≠ 0 ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, 0 ≤ ν k) ∧
          (∀ i, 0 ≤ μUpper i) ∧ (∀ i, 0 ≤ μLower i) ∧
          (∀ k, ν k * tunnelingFun ψ zStar η zBar k = 0) ∧
          (∀ i, μUpper i * (zBar i - ub i) = 0) ∧
          (∀ i, μLower i * (lb i - zBar i) = 0) ∧
          (∑ k : Fin m, (lam k + ν k) • ∇ (fun y ↦ tunnelingFun ψ zStar η y k) zBar) +
            (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
            (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ)) = 0 := Iff.rfl

/-- Every box-critical point of `tunnelingFun ψ zStar η` that is feasible for `(TP)` is a
tunneling critical point (taking `ν = 0`). -/
theorem isTunnelingCriticalPoint_of_boxCritical {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ}
    (hne : zBar ≠ zStar) (hψ : ∀ k, ψ zBar k ≤ ψ zStar k)
    (hcrit : IsCriticalPoint lb ub (tunnelingFun ψ zStar η) zBar) :
    IsTunnelingCriticalPoint lb ub ψ zStar η zBar := by
  obtain ⟨lam, μU, μL, hlam_ne, hFJ⟩ := hcrit
  refine ⟨hFJ.mem, hne, hψ, lam, 0, μU, μL, hlam_ne, hFJ.lam_nonneg, fun _ ↦ le_rfl,
    hFJ.μUpper_nonneg, hFJ.μLower_nonneg, fun _ ↦ by simp, hFJ.compl_upper, hFJ.compl_lower, ?_⟩
  simpa using hFJ.stationarity

/-- Every tunneling critical point satisfies the box-criticality condition for `tunnelingFun`
(combining `lam + ν` into a single nonnegative nonzero objective multiplier vector). -/
theorem IsTunnelingCriticalPoint.toBoxCritical {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ}
    (h : IsTunnelingCriticalPoint lb ub ψ zStar η zBar) :
    IsCriticalPoint lb ub (tunnelingFun ψ zStar η) zBar := by
  obtain ⟨hbox, -, -, lam, ν, μU, μL, hlam_ne, hlam_nn, hν_nn, hU_nn, hL_nn, -, hU_cs, hL_cs,
    hstat⟩ := h
  refine ⟨fun k ↦ lam k + ν k, μU, μL, ?_, hbox,
    fun k ↦ add_nonneg (hlam_nn k) (hν_nn k), hU_nn, hL_nn, hstat, hU_cs, hL_cs⟩
  intro h0
  apply hlam_ne
  ext k
  change lam k = 0
  have hk := congr_fun h0 k
  dsimp only [Pi.zero_apply] at hk
  linarith [hlam_nn k, hν_nn k]

/-- When `m ≥ 1`, `IsTunnelingCriticalPoint` is equivalent to `(TP)`-feasibility together with
box criticality of `tunnelingFun ψ zStar η`. -/
theorem isTunnelingCriticalPoint_iff_boxCritical [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ} :
    IsTunnelingCriticalPoint lb ub ψ zStar η zBar ↔
      zBar ∈ tunnelingFeasibleSet lb ub ψ zStar η ∧
      IsCriticalPoint lb ub (tunnelingFun ψ zStar η) zBar := by
  constructor
  · intro htun
    exact ⟨mem_tunnelingFeasibleSet_iff.mpr ⟨htun.1, htun.2.1, htun.2.2.1⟩, htun.toBoxCritical⟩
  · rintro ⟨hmem, hcrit⟩
    obtain ⟨_, hne, hψ⟩ := mem_tunnelingFeasibleSet_iff.mp hmem
    exact isTunnelingCriticalPoint_of_boxCritical hne hψ hcrit

/-- A tunneling critical point admits no feasible box direction `z - zBar` that is simultaneously
a strict first-order descent direction for all tunneling objectives `tunnelingFun ψ zStar η · k`. -/
theorem IsTunnelingCriticalPoint.not_exists_feasible_descent [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ}
    (h : IsTunnelingCriticalPoint lb ub ψ zStar η zBar) :
    ¬ ∃ z ∈ boxSet lb ub,
      ∀ k : Fin m, inner ℝ (∇ (fun y ↦ tunnelingFun ψ zStar η y k) zBar) (z - zBar) < 0 :=
  (isCriticalPoint_iff_not_exists_feasible_descent h.1).mp h.toBoxCritical

/-- Every locally weakly efficient solution `zBar` of `(TP)` (`m ≥ 1`) with differentiable
objectives `ψ · k` at `zBar` is unconditionally a critical point of `(TP)` (no constraint
qualification is required because strict descent of `tunnelingFun` from a `(TP)`-feasible point
automatically preserves `tunnelingFun ≤ 0`). -/
theorem isTunnelingCriticalPoint_of_isLocallyWeaklyEfficient [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ}
    (hloc : Multiobjective.IsLocallyWeaklyEfficient
      (tunnelingFeasibleSet lb ub ψ zStar η) (tunnelingFun ψ zStar η) zBar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zBar) :
    IsTunnelingCriticalPoint lb ub ψ zStar η zBar := by
  obtain ⟨hbox, hne, hψle⟩ := mem_tunnelingFeasibleSet_iff.mp hloc.mem
  refine isTunnelingCriticalPoint_of_boxCritical hne hψle ?_
  rw [isCriticalPoint_iff_not_exists_feasible_descent hbox]
  rintro ⟨z, hzm, hlt⟩
  obtain ⟨_, N, hN, hWN⟩ := hloc
  let d : EuclideanSpace ℝ (Fin n) := z - zBar
  have hγ_deriv : HasDerivAt (fun t : ℝ ↦ zBar + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add zBar
  have hev_k : ∀ k : Fin m, ∀ᶠ t : ℝ in 𝓝[>] 0,
      tunnelingFun ψ zStar η (zBar + t • d) k < tunnelingFun ψ zStar η zBar k := fun k ↦ by
    have hdiffT := differentiableAt_tunnelingFun (η := η) hne k (hdiff k)
    have hcomp : HasDerivAt (fun t : ℝ ↦ tunnelingFun ψ zStar η (zBar + t • d) k)
        (inner ℝ (∇ (fun y ↦ tunnelingFun ψ zStar η y k) zBar) d) 0 :=
      hdiffT.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp)
    have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (tunnelingFun ψ zStar η (zBar + t • d) k -
          tunnelingFun ψ zStar η zBar k) < 0 := by
      simpa [smul_eq_mul] using hcomp.tendsto_slope_zero_right.eventually (Iio_mem_nhds (hlt k))
    filter_upwards [hneg, self_mem_nhdsWithin] with t ht_neg ht_pos
    nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k : Fin m,
      tunnelingFun ψ zStar η (zBar + t • d) k < tunnelingFun ψ zStar η zBar k :=
    Filter.eventually_all.mpr hev_k
  have hcont : Continuous (fun t : ℝ ↦ zBar + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend0 : Tendsto (fun t : ℝ ↦ zBar + t • d) (𝓝 0) (𝓝 zBar) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hev_N : ∀ᶠ t : ℝ in 𝓝[>] 0, zBar + t • d ∈ N :=
    (htend0.mono_left nhdsWithin_le_nhds).eventually hN
  have hev_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, zBar + t • d ≠ zStar :=
    (htend0.mono_left nhdsWithin_le_nhds).eventually (isOpen_ne.mem_nhds hne)
  have hev_Ioo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ⟨⟨htN, ht_ne⟩, htIoo⟩, htlt⟩ := (((hev_N.and hev_ne).and hev_Ioo).and hev_all).exists
  have ht_box : zBar + t • d ∈ boxSet lb ub := by
    have heq : zBar + t • d = (1 - t) • zBar + t • z := by
      dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact convex_boxSet lb ub hbox hzm (by linarith [htIoo.2]) htIoo.1.le (by ring)
  have ht_feas : zBar + t • d ∈ tunnelingFeasibleSet lb ub ψ zStar η := by
    refine mem_tunnelingFeasibleSet_iff.mpr ⟨ht_box, ht_ne, fun k ↦ ?_⟩
    have hTBar_np : tunnelingFun ψ zStar η zBar k ≤ 0 :=
      (tunnelingFun_le_zero_iff hne k).mpr (hψle k)
    exact (tunnelingFun_le_zero_iff ht_ne k).mp ((htlt k).le.trans hTBar_np)
  exact hWN.not_stronglyDominates ⟨ht_feas, htN⟩ htlt

end TunnelingCriticality

end Papers.arxiv_2407_04436
