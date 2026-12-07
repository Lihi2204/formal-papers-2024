module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Vistnes, Vijay Venu Vadlamudi,
   Oddbjørn Gjerde, "A Fast and Scalable Iterative Solution of a Socio-Economic
   Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control",
   arXiv:2407.14124 (v1), https://arxiv.org/abs/2407.14124. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14124.DCPowerFlow

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sherman–Morrison Contingency Power Flow and Streamlined PTDF Operators

Formalizes the Inverse Matrix Modification Lemma (Sherman–Morrison) contingency power flow and
Power Transfer Distribution Factor (PTDF) algorithms (Methods I and III), their exact equivalence
with direct linear solves (Methods II and IV), and four-way equivalence across direct and
Sherman--Morrison formulations under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_14124.PowerGrid.immlColDiffReduced`, `PowerGrid.immlColDiff`,
  `PowerGrid.immlCapDenom`, `PowerGrid.immlReactanceDenom`: pre-contingency inverse susceptance
  column differences across branch `l`, Sherman–Morrison capacitance denominator, and
  reactance-cleared denominator.
- `PowerGrid.det_contSusceptanceMatrix_eq_mul_immlCapDenom`,
  `PowerGrid.immlCapDenom_ne_zero_iff_isPostRefConnected`,
  `PowerGrid.immlCapDenom_pos_of_isPostRefConnected`,
  `PowerGrid.effectiveResistance_eq_reactance_of_not_isPostRefConnected`: exact characterization of
  post-contingency connectivity and bridge separation via the Sherman–Morrison denominator.
- `PowerGrid.inv_contSusceptanceMatrix_eq_add_vecMulVec`, `PowerGrid.method1IntermediateAngles`,
  `PowerGrid.reducedAngleDiff`, `PowerGrid.method1Angles`, `PowerGrid.method1Flows`,
  `PowerGrid.method1Angles_eq_method2Angles`, `PowerGrid.method1Flows_eq_method2Flows`: rank-one
  post-contingency inverse susceptance update and exact equivalence of Method I and Method II.
- `PowerGrid.method3Alpha`, `PowerGrid.method3PTDFRow`, `PowerGrid.method3FullPTDFRow`,
  `PowerGrid.method3PTDFRow_eq_method4PTDFRow`, `PowerGrid.methods_one_two_three_four_equiv`:
  streamlined vector PTDF row formula (Method III) and four-way agreement across Methods I--IV.
- `PowerGrid.refIslandSusceptanceMatrix`, `PowerGrid.posDef_refIslandSusceptanceMatrix`,
  `PowerGrid.islandedPreSusceptanceMatrix`, `PowerGrid.islandedContSusceptanceMatrix`,
  `PowerGrid.refIslandCapDenom`, `PowerGrid.liftedRefIslandInvSusceptanceMatrix`,
  `PowerGrid.islandedPTDFRow`: zeroed-cut-off-bus reference-island Sherman–Morrison operators and
  exact flow recovery under single-outage radial separation.
- `literalEq13Eq14_counterexample_triangleGrid`, `literalEq18Eq19_counterexample_triangleGrid`,
  `fourBusLoopRadialGrid_meshed_outage_methods_equiv`,
  `fourBusLoopRadialGrid_radial_outage_separation_equiv`: compiling source-errata counterexamples
  and multi-bus benchmark verifications.

## Source correspondence

Formalizes Subsection III-B.2 ("Inverse matrix modification lemma", Eqs. (15)--(21) and Table I)
and the single-outage radial system-separation modification in Subsection III-B.2 (p. 3) and
Subsection III-C (p. 4) of Matias Vistnes, Vijay Venu Vadlamudi, and Oddbjørn Gjerde,
`arXiv:2407.14124v1`.

## Formalization Notes

- **Method IV row solve (`arXiv:2407.14124v1`, Eq. (14))**: $\bm{\Phi}^k[m,:]$ has length $N - 1$
  while $\bm{\Psi}^k$ has size $B \times B$, so $\bm{\Phi}^k[m,:] \cdot \bm{\Psi}^k$ is
  dimensionally incompatible whenever $B \neq N - 1$ (`triangleGrid_method4_dim_mismatch`); using
  $(\bm{\Psi}^k \cdot \bm{\Phi}^k)[m,:]^\mathsf{T}$ in `PowerGrid.method4PTDFRow` matches both
  $\bm{\varphi}^k$ and `PowerGrid.method3PTDFRow`.
- **Method I intermediate vector (`arXiv:2407.14124v1`, Eqs. (15)--(16))**: Eq. (16) writes
  $\bm{\delta} = (x_l / H^0[i,j]) (\bm{X}^0[:,i] - \bm{X}^0[:,j])$, where $x_l$ is branch
  reactance. On a single non-ground branch $l$ between buses $i$ and $j$, $H^0[i,j] = -1 / x_l$, so
  $x_l / H^0[i,j] = -x_l^2$, inverting both sign and reactance scaling in Eq. (15) even at unit
  reactance (`literalEq13Eq14_counterexample_triangleGrid`). Replacing $x_l / H^0[i,j]$ with
  $-1 / (x_l H^0[i,j]) = -b_l / H^0[i,j]$ (`PowerGrid.repairedEq14Delta`, which equals $1$ on a
  unique branch) or expressing the update directly through `PowerGrid.immlReactanceDenom`
  (`PowerGrid.method1Angles`, valid also when an endpoint is the reference bus or parallel branches
  are present) recovers exact agreement with Method II (`PowerGrid.method1Angles_eq_method2Angles`).
- **Method III streamlined row (`arXiv:2407.14124v1`, Eqs. (20)--(21))**: for a monitored branch
  $m \neq l$, Eq. (20) multiplies by $x_m$ instead of susceptance $b_m = 1 / x_m$, and Eq. (21)
  writes $1 / x_l$ instead of reactance $x_l$ as the leading denominator term
  (`literalEq18Eq19_counterexample_triangleGrid`), while for $m = l$ the outaged row of
  $\bm{\varphi}^k$ is zero since $\Psi^k_{l,l} = 0$. Using $b_m = 1 / x_m$ in Eq. (20), $x_l$ in
  Eq. (21), and $0$ at $m = l$ (`PowerGrid.method3Alpha`, `PowerGrid.method3PTDFRow`) yields exact
  agreement with Method IV (`PowerGrid.method3PTDFRow_eq_method4PTDFRow`).
-/

public section

open Matrix

namespace Papers.arxiv_2407_14124

namespace PowerGrid

private lemma sum_univ_eq_sum_nonRef {V E : Type*} [Fintype V] [DecidableEq V]
    (G : PowerGrid V E) (f : V → ℝ) (hf : f G.refBus = 0) :
    ∑ v : V, f v = ∑ u : {v : V // v ≠ G.refBus}, f u.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.refBus), hf, zero_add]
  exact Finset.sum_subtype (Finset.univ.erase G.refBus) (p := (· ≠ G.refBus)) (fun x ↦ by simp) f

private lemma contSusceptanceMatrix_eq_add_neg_smul {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : PowerGrid V E) (l : E) :
    G.contSusceptanceMatrix l = G.susceptanceMatrix +
      (-G.susceptance l) • Matrix.vecMulVec (G.branchIncidenceVec l) (G.branchIncidenceVec l) := by
  rw [G.contSusceptanceMatrix_eq_sub_vecMulVec l, sub_eq_add_neg, neg_smul]

/-! ### 1. Sherman–Morrison Column Differences, Capacitance Denominator, and Non-Islanding -/

section Denominator

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Reduced column-difference vector $\bm{X}^0 \bm{v}_l$ on non-reference buses for branch `l`. -/
@[expose] noncomputable def immlColDiffReduced (G : PowerGrid V E) (l : E) :
    {v : V // v ≠ G.refBus} → ℝ := G.invSusceptanceMatrix *ᵥ G.branchIncidenceVec l
theorem immlColDiffReduced_def (G : PowerGrid V E) (l : E) :
    G.immlColDiffReduced l = G.invSusceptanceMatrix *ᵥ G.branchIncidenceVec l := rfl
@[simp, grind =] theorem immlColDiffReduced_apply (G : PowerGrid V E) (l : E)
    (u : {v : V // v ≠ G.refBus}) :
    G.immlColDiffReduced l u = (G.invSusceptanceMatrix *ᵥ G.branchIncidenceVec l) u := rfl

/-- Full-bus zero-padded column difference $\bm{X}[:,i] - \bm{X}[:,j]$ across branch `l`. -/
@[expose] noncomputable def immlColDiff (G : PowerGrid V E) (l : E) (v : V) : ℝ :=
  G.liftedInvSusceptanceMatrix v (G.fromNode l) - G.liftedInvSusceptanceMatrix v (G.toNode l)
theorem immlColDiff_def (G : PowerGrid V E) (l : E) : G.immlColDiff l = fun v ↦
    G.liftedInvSusceptanceMatrix v (G.fromNode l) -
      G.liftedInvSusceptanceMatrix v (G.toNode l) := rfl
@[simp, grind =] theorem immlColDiff_apply (G : PowerGrid V E) (l : E) (v : V) :
    G.immlColDiff l v = G.liftedInvSusceptanceMatrix v (G.fromNode l) -
      G.liftedInvSusceptanceMatrix v (G.toNode l) := rfl

/-- At the reference bus, `immlColDiff` vanishes identically. -/
theorem immlColDiff_refBus (G : PowerGrid V E) (l : E) :
    G.immlColDiff l G.refBus = 0 := by
  rw [immlColDiff_apply, G.liftedInvSusceptanceMatrix_refBus_left,
    G.liftedInvSusceptanceMatrix_refBus_left, sub_self]

/-- On every non-reference bus `u`, `immlColDiffReduced` equals `immlColDiff` at `u.1`. -/
theorem immlColDiffReduced_eq_immlColDiff (G : PowerGrid V E) (l : E)
    (u : {v : V // v ≠ G.refBus}) : G.immlColDiffReduced l u = G.immlColDiff l u.1 := by
  rw [immlColDiffReduced_apply, G.invSusceptanceMatrix_mulVec_branchIncidenceVec_apply,
    immlColDiff_apply]

/-- Pairing `branchIncidenceVec l` with `immlColDiffReduced l` yields the driving-point effective
resistance `immlColDiff l (fromNode l) - immlColDiff l (toNode l)` across branch `l`. -/
theorem branchIncidenceVec_dotProduct_immlColDiffReduced (G : PowerGrid V E) (l : E) :
    G.branchIncidenceVec l ⬝ᵥ G.immlColDiffReduced l =
      G.immlColDiff l (G.fromNode l) - G.immlColDiff l (G.toNode l) := by
  calc G.branchIncidenceVec l ⬝ᵥ G.immlColDiffReduced l
      = ∑ u : {v : V // v ≠ G.refBus}, G.fullConnectivityMatrix l u.1 * G.immlColDiff l u.1 := by
        simp only [dotProduct, branchIncidenceVec_apply, connectivityMatrix_apply,
          immlColDiffReduced_eq_immlColDiff]
    _ = ∑ v : V, G.fullConnectivityMatrix l v * G.immlColDiff l v := by
        rw [← G.sum_univ_eq_sum_nonRef
          (fun v ↦ G.fullConnectivityMatrix l v * G.immlColDiff l v)
          (by rw [G.immlColDiff_refBus l, mul_zero])]
    _ = G.immlColDiff l (G.fromNode l) - G.immlColDiff l (G.toNode l) := by
        simp [fullConnectivityMatrix_apply, sub_mul, Finset.sum_sub_distrib]

/-- Explicit expansion of `immlColDiff l (fromNode l) - immlColDiff l (toNode l)` as
$X_{ii} + X_{jj} - 2 X_{ij}$. -/
theorem immlColDiff_fromNode_sub_toNode_eq (G : PowerGrid V E) (l : E) :
    G.immlColDiff l (G.fromNode l) - G.immlColDiff l (G.toNode l) =
      G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode l) +
        G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode l) -
        2 * G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode l) := by
  rw [immlColDiff_apply, immlColDiff_apply,
    G.isSymm_liftedInvSusceptanceMatrix.apply (G.fromNode l) (G.toNode l)]; ring

/-- On a connected network, the effective resistance across any branch `l` is nonnegative. -/
theorem immlEffectiveResistance_nonneg_of_isRefConnected {G : PowerGrid V E}
    (hconn : G.IsRefConnected) (l : E) :
    0 ≤ G.immlColDiff l (G.fromNode l) - G.immlColDiff l (G.toNode l) := by
  rw [← G.branchIncidenceVec_dotProduct_immlColDiffReduced l, immlColDiffReduced_def]
  simpa using (G.posDef_invSusceptanceMatrix_of_isRefConnected
    hconn).posSemidef.dotProduct_mulVec_nonneg (G.branchIncidenceVec l)

/-- Dimensionless Sherman–Morrison capacitance denominator
$1 - b_l (\bm{v}_l^\mathsf{T} \bm{X}^0 \bm{v}_l)$ for outaging branch `l`. -/
@[expose] noncomputable def immlCapDenom (G : PowerGrid V E) (l : E) : ℝ :=
  1 - G.susceptance l * (G.branchIncidenceVec l ⬝ᵥ G.immlColDiffReduced l)
theorem immlCapDenom_def (G : PowerGrid V E) : G.immlCapDenom = fun l ↦
    1 - G.susceptance l * (G.branchIncidenceVec l ⬝ᵥ G.immlColDiffReduced l) := rfl
@[simp, grind =] theorem immlCapDenom_apply (G : PowerGrid V E) (l : E) :
    G.immlCapDenom l =
      1 - G.susceptance l * (G.branchIncidenceVec l ⬝ᵥ G.immlColDiffReduced l) := rfl

/-- Reactance-cleared Sherman–Morrison denominator
$x_l - (\mathrm{immlColDiff}_l(i) - \mathrm{immlColDiff}_l(j))$ for outaging branch `l`. -/
@[expose] noncomputable def immlReactanceDenom (G : PowerGrid V E) (l : E) : ℝ :=
  G.reactance l - (G.immlColDiff l (G.fromNode l) - G.immlColDiff l (G.toNode l))
theorem immlReactanceDenom_def (G : PowerGrid V E) : G.immlReactanceDenom = fun l ↦
    G.reactance l - (G.immlColDiff l (G.fromNode l) - G.immlColDiff l (G.toNode l)) := rfl
@[simp, grind =] theorem immlReactanceDenom_apply (G : PowerGrid V E) (l : E) :
    G.immlReactanceDenom l =
      G.reactance l - (G.immlColDiff l (G.fromNode l) - G.immlColDiff l (G.toNode l)) := rfl

/-- Identity equating `immlReactanceDenom` to $x_l + (X_{ij} - X_{ii}) - (X_{jj} - X_{ji})$. -/
theorem immlReactanceDenom_eq_liftedInv_form (G : PowerGrid V E) (l : E) :
    G.immlReactanceDenom l = G.reactance l +
      (G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode l) -
        G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode l)) -
      (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode l) -
        G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode l)) := by
  rw [G.immlReactanceDenom_apply, immlColDiff_apply, immlColDiff_apply]; ring

/-- The reactance-cleared denominator equals `reactance l * immlCapDenom l`. -/
theorem immlReactanceDenom_eq_mul_immlCapDenom (G : PowerGrid V E) (l : E) :
    G.immlReactanceDenom l = G.reactance l * G.immlCapDenom l := by
  rw [immlReactanceDenom_apply, immlCapDenom_apply,
    G.branchIncidenceVec_dotProduct_immlColDiffReduced l, mul_sub, mul_one, ← mul_assoc,
    G.reactance_mul_susceptance l, one_mul]

/-- The dimensionless capacitance denominator equals `susceptance l * immlReactanceDenom l`. -/
theorem immlCapDenom_eq_susceptance_mul_immlReactanceDenom (G : PowerGrid V E) (l : E) :
    G.immlCapDenom l = G.susceptance l * G.immlReactanceDenom l := by
  rw [G.immlReactanceDenom_eq_mul_immlCapDenom l, ← mul_assoc, G.susceptance_mul_reactance l,
    one_mul]

/-- Equivalence of nonvanishing between `immlCapDenom` and `immlReactanceDenom`. -/
theorem immlCapDenom_ne_zero_iff_immlReactanceDenom_ne_zero (G : PowerGrid V E) (l : E) :
    G.immlCapDenom l ≠ 0 ↔ G.immlReactanceDenom l ≠ 0 := by
  rw [G.immlReactanceDenom_eq_mul_immlCapDenom l, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨G.reactance_ne_zero l, h⟩, fun h ↦ h.2⟩

/-- Rank-one determinant identity: when `G.IsRefConnected`,
`det H^k = det H * G.immlCapDenom l`. -/
theorem det_contSusceptanceMatrix_eq_mul_immlCapDenom {G : PowerGrid V E}
    (hconn : G.IsRefConnected) (l : E) :
    (G.contSusceptanceMatrix l).det = G.susceptanceMatrix.det * G.immlCapDenom l := by
  have hA := G.isUnit_susceptanceMatrix_of_isRefConnected hconn
  have hsmul : (-G.susceptance l) •
        Matrix.vecMulVec (G.branchIncidenceVec l) (G.branchIncidenceVec l) =
      Matrix.vecMulVec ((-G.susceptance l) • G.branchIncidenceVec l) (G.branchIncidenceVec l) := by
    ext u w; simp [Matrix.vecMulVec_apply]; ring
  rw [G.contSusceptanceMatrix_eq_add_neg_smul l, hsmul, Matrix.det_add_vecMulVec hA]; congr 1
  rw [← G.invSusceptanceMatrix_def, Matrix.mulVec_smul, ← G.immlColDiffReduced_def l,
    dotProduct_smul, smul_eq_mul, immlCapDenom_apply]; ring

/-- **Sharp Sherman–Morrison Non-Islanding Equivalence**: on a connected network `G`,
`G.immlCapDenom l ≠ 0` if and only if outaging branch `l` preserves connectivity to `G.refBus`. -/
theorem immlCapDenom_ne_zero_iff_isPostRefConnected {G : PowerGrid V E}
    (hconn : G.IsRefConnected) (l : E) :
    G.immlCapDenom l ≠ 0 ↔ G.IsPostRefConnected l := by
  have hsm := Matrix.sherman_morrison_isUnit_add_smul_iff
    (G.isUnit_susceptanceMatrix_of_isRefConnected hconn) (-G.susceptance l)
    (G.branchIncidenceVec l) (G.branchIncidenceVec l)
  rw [← G.contSusceptanceMatrix_eq_add_neg_smul l,
    G.isUnit_contSusceptanceMatrix_iff_isPostRefConnected l, ← G.invSusceptanceMatrix_def,
    ← G.immlColDiffReduced_def l] at hsm
  have hcap : 1 + -G.susceptance l * (G.branchIncidenceVec l ⬝ᵥ G.immlColDiffReduced l) =
      G.immlCapDenom l := by rw [immlCapDenom_apply]; ring
  rw [hcap] at hsm; exact hsm.symm

/-- Equivalence between `G.immlReactanceDenom l ≠ 0` and post-contingency connectivity. -/
theorem immlReactanceDenom_ne_zero_iff_isPostRefConnected {G : PowerGrid V E}
    (hconn : G.IsRefConnected) (l : E) :
    G.immlReactanceDenom l ≠ 0 ↔ G.IsPostRefConnected l := by
  rw [← G.immlCapDenom_ne_zero_iff_immlReactanceDenom_ne_zero l,
    immlCapDenom_ne_zero_iff_isPostRefConnected hconn l]

/-- On any connected network, `G.immlCapDenom l ≤ 1`. -/
theorem immlCapDenom_le_one_of_isRefConnected {G : PowerGrid V E}
    (hconn : G.IsRefConnected) (l : E) : G.immlCapDenom l ≤ 1 := by
  rw [immlCapDenom_apply, G.branchIncidenceVec_dotProduct_immlColDiffReduced l]
  linarith [mul_nonneg (G.susceptance_nonneg l)
    (immlEffectiveResistance_nonneg_of_isRefConnected hconn l)]

/-- Whenever `G.IsPostRefConnected l`, `0 < G.immlCapDenom l`. -/
theorem immlCapDenom_pos_of_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) : 0 < G.immlCapDenom l := by
  have hdetH := (G.posDef_susceptanceMatrix_of_isRefConnected hpost.isRefConnected).det_pos
  have hdetHk := (G.posDef_contSusceptanceMatrix_of_isPostRefConnected hpost).det_pos
  rw [det_contSusceptanceMatrix_eq_mul_immlCapDenom hpost.isRefConnected l] at hdetHk
  exact pos_of_mul_pos_right hdetHk hdetH.le

/-- Whenever `G.IsPostRefConnected l`, `0 < G.immlReactanceDenom l`. -/
theorem immlReactanceDenom_pos_of_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) : 0 < G.immlReactanceDenom l := by
  rw [G.immlReactanceDenom_eq_mul_immlCapDenom l]
  exact mul_pos (G.reactance_pos l) (immlCapDenom_pos_of_isPostRefConnected hpost)

/-- When outaging `l` separates a connected network, `G.immlCapDenom l = 0`. -/
theorem immlCapDenom_eq_zero_of_not_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) : G.immlCapDenom l = 0 :=
  Classical.byContradiction fun hne ↦
    hsep ((immlCapDenom_ne_zero_iff_isPostRefConnected hconn l).mp hne)

/-- When outaging `l` separates a connected network, `G.immlReactanceDenom l = 0`. -/
theorem immlReactanceDenom_eq_zero_of_not_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) : G.immlReactanceDenom l = 0 := by
  rw [G.immlReactanceDenom_eq_mul_immlCapDenom l,
    immlCapDenom_eq_zero_of_not_isPostRefConnected hconn hsep, mul_zero]

/-- Driving-point bridge resistance identity: when outaging branch `l` separates a connected
network, the effective resistance across `l` equals its own series reactance `G.reactance l`. -/
theorem effectiveResistance_eq_reactance_of_not_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) :
    G.immlColDiff l (G.fromNode l) - G.immlColDiff l (G.toNode l) = G.reactance l := by
  have hzero := immlReactanceDenom_eq_zero_of_not_isPostRefConnected hconn hsep
  rw [immlReactanceDenom_apply] at hzero; linarith

end Denominator

/-! ### 2. Rank-One Inverse Susceptance Update and Method I (`Method I = Method II`) -/

section OffDiagAndAngleDiff

variable {V E : Type*}

/-- Reduced voltage angle difference $(\bm{\Phi} \bm{\theta}_{\mathrm{red}})_l$ across branch `l`.
-/
@[expose] def reducedAngleDiff [Fintype V] [DecidableEq V] (G : PowerGrid V E)
    (θ_red : {v : V // v ≠ G.refBus} → ℝ) (l : E) : ℝ := (G.connectivityMatrix *ᵥ θ_red) l
theorem reducedAngleDiff_def [Fintype V] [DecidableEq V] (G : PowerGrid V E)
    (θ_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.reducedAngleDiff θ_red = G.connectivityMatrix *ᵥ θ_red := rfl
@[simp, grind =] theorem reducedAngleDiff_apply [Fintype V] [DecidableEq V] (G : PowerGrid V E)
    (θ_red : {v : V // v ≠ G.refBus} → ℝ) (l : E) :
    G.reducedAngleDiff θ_red l = (G.connectivityMatrix *ᵥ θ_red) l := rfl

/-- `reducedAngleDiff` equals the dot product `branchIncidenceVec l ⬝ᵥ θ_red`. -/
theorem reducedAngleDiff_eq_branchIncidenceVec_dotProduct [Fintype V] [DecidableEq V]
    (G : PowerGrid V E) (θ_red : {v : V // v ≠ G.refBus} → ℝ) (l : E) :
    G.reducedAngleDiff θ_red l = G.branchIncidenceVec l ⬝ᵥ θ_red := rfl

/-- For distinct non-reference endpoints `i, j` of branch `l`, `G.susceptanceMatrix i j < 0`. -/
theorem susceptanceMatrix_offDiag_neg_of_incident [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) {l : E} {i j : {v : V // v ≠ G.refBus}} (hij : i ≠ j)
    (hi : i.1 = G.fromNode l) (hj : j.1 = G.toNode l) : G.susceptanceMatrix i j < 0 := by
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
  rw [susceptanceMatrix_apply, fullSusceptanceMatrix_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hlt_l : G.fullConnectivityMatrix l i.1 *
      (G.susceptance l * G.fullConnectivityMatrix l j.1) < 0 := by
    have hfl : G.fromNode l ≠ G.toNode l := by rw [← hi, ← hj]; exact hij_val
    rw [hi, hj, G.fullConnectivityMatrix_apply_fromNode hfl,
      G.fullConnectivityMatrix_apply_toNode hfl]
    linarith [G.susceptance_pos l]
  have hnonpos : ∑ m ∈ Finset.univ.erase l, G.fullConnectivityMatrix m i.1 *
      (G.susceptance m * G.fullConnectivityMatrix m j.1) ≤ 0 := by
    refine Finset.sum_nonpos fun m _ ↦ ?_
    rw [fullConnectivityMatrix_apply, fullConnectivityMatrix_apply]
    by_cases h1 : i.1 = G.fromNode m <;> by_cases h2 : i.1 = G.toNode m <;>
      by_cases h3 : j.1 = G.fromNode m <;> by_cases h4 : j.1 = G.toNode m
    all_goals try exact absurd (h1.trans h3.symm) hij_val
    all_goals try exact absurd (h2.trans h4.symm) hij_val
    all_goals simp only [h1, h2, h3, h4, ↓reduceIte]
    all_goals try linarith [G.susceptance_pos m]
    · have hne : G.fromNode m ≠ G.toNode m := by rw [← h1, ← h4]; exact hij_val
      simp only [hne, hne.symm, ↓reduceIte]; linarith [G.susceptance_pos m]
    · have hne : G.fromNode m ≠ G.toNode m := by rw [← h3, ← h2]; exact hij_val.symm
      simp only [hne, hne.symm, ↓reduceIte]; linarith [G.susceptance_pos m]
  linarith

/-- When `l` is the unique branch joining distinct non-reference buses `i` and `j`,
`G.susceptanceMatrix i j = -G.susceptance l`. -/
theorem offDiag_susceptanceMatrix_eq_neg_susceptance [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) {l : E} {i j : {v : V // v ≠ G.refBus}} (hij : i ≠ j)
    (hi : i.1 = G.fromNode l) (hj : j.1 = G.toNode l)
    (huniq : ∀ m : E,
      ((G.fromNode m = i.1 ∧ G.toNode m = j.1) ∨ (G.fromNode m = j.1 ∧ G.toNode m = i.1)) →
        m = l) : G.susceptanceMatrix i j = -G.susceptance l := by
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
  rw [susceptanceMatrix_apply, fullSusceptanceMatrix_apply]
  have hterm : ∀ m : E,
      G.fullConnectivityMatrix m i.1 * (G.susceptance m * G.fullConnectivityMatrix m j.1) =
        if m = l then -G.susceptance l else 0 := fun m ↦ by
    split_ifs with hm
    · subst hm
      have hfl : G.fromNode m ≠ G.toNode m := by rw [← hi, ← hj]; exact hij_val
      rw [hi, hj, G.fullConnectivityMatrix_apply_fromNode hfl,
        G.fullConnectivityMatrix_apply_toNode hfl]; ring
    · rw [fullConnectivityMatrix_apply, fullConnectivityMatrix_apply]
      by_cases h1 : i.1 = G.fromNode m <;> by_cases h2 : i.1 = G.toNode m <;>
        by_cases h3 : j.1 = G.fromNode m <;> by_cases h4 : j.1 = G.toNode m
      all_goals try exact absurd (h1.trans h3.symm) hij_val
      all_goals try exact absurd (h2.trans h4.symm) hij_val
      all_goals try exact absurd (huniq m (Or.inl ⟨h1.symm, h4.symm⟩)) hm
      all_goals try exact absurd (huniq m (Or.inr ⟨h3.symm, h2.symm⟩)) hm
      all_goals simp only [h1, h2, h3, h4, ↓reduceIte]; ring
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end OffDiagAndAngleDiff

section Method1

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma vecMul_invSusceptanceMatrix (G : PowerGrid V E)
    (w : {v : V // v ≠ G.refBus} → ℝ) :
    w ᵥ* G.invSusceptanceMatrix = G.invSusceptanceMatrix *ᵥ w := by
  ext u; simp only [vecMul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [G.isSymm_invSusceptanceMatrix.apply u z, mul_comm]

/-- **Sherman–Morrison Inverse Susceptance Update**: when `G.IsPostRefConnected l`,
`(H^k)⁻¹ = X^0 + (b_l / immlCapDenom l) • (X^0 v_l)(X^0 v_l)ᵀ`. -/
theorem inv_contSusceptanceMatrix_eq_add_vecMulVec {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) :
    (G.contSusceptanceMatrix l)⁻¹ = G.invSusceptanceMatrix +
      (G.susceptance l / G.immlCapDenom l) •
        Matrix.vecMulVec (G.immlColDiffReduced l) (G.immlColDiffReduced l) := by
  have hA := G.isUnit_susceptanceMatrix_of_isRefConnected hpost.isRefConnected
  have hden : 1 + -G.susceptance l * (G.branchIncidenceVec l ⬝ᵥ G.immlColDiffReduced l) =
      G.immlCapDenom l := by rw [immlCapDenom_apply]; ring
  have hd : 1 + (-G.susceptance l) *
      (G.branchIncidenceVec l ⬝ᵥ (G.susceptanceMatrix⁻¹ *ᵥ G.branchIncidenceVec l)) ≠ 0 := by
    rw [← G.invSusceptanceMatrix_def, ← G.immlColDiffReduced_def l, hden]
    exact (immlCapDenom_pos_of_isPostRefConnected hpost).ne'
  have hsm := Matrix.sherman_morrison_inv_add_smul_vecMulVec hA (-G.susceptance l) hd
  rw [← G.contSusceptanceMatrix_eq_add_neg_smul l, ← G.invSusceptanceMatrix_def,
    G.vecMul_invSusceptanceMatrix, ← G.immlColDiffReduced_def l, hden] at hsm
  rw [hsm, neg_div, neg_smul, sub_neg_eq_add]

/-- Reactance-cleared Sherman–Morrison inverse susceptance update:
`(H^k)⁻¹ = X^0 + (immlReactanceDenom l)⁻¹ • (X^0 v_l)(X^0 v_l)ᵀ`. -/
theorem inv_contSusceptanceMatrix_eq_add_inv_immlReactanceDenom {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) :
    (G.contSusceptanceMatrix l)⁻¹ = G.invSusceptanceMatrix +
      (G.immlReactanceDenom l)⁻¹ •
        Matrix.vecMulVec (G.immlColDiffReduced l) (G.immlColDiffReduced l) := by
  rw [inv_contSusceptanceMatrix_eq_add_vecMulVec hpost,
    G.immlReactanceDenom_eq_mul_immlCapDenom l, mul_inv, ← G.susceptance_apply l, div_eq_mul_inv]

/-- Entrywise zero-padded Sherman–Morrison update on `V × V` when `G.IsPostRefConnected l`. -/
theorem slackLiftMatrix_inv_contSusceptanceMatrix_apply {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (v w : V) :
    ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ v w =
      G.liftedInvSusceptanceMatrix v w +
        (G.immlReactanceDenom l)⁻¹ * (G.immlColDiff l v * G.immlColDiff l w) := by
  rw [ElectricalNetwork.slackLiftMatrix_apply, G.liftedInvSusceptanceMatrix_apply]
  split_ifs with hv hw
  · rw [inv_contSusceptanceMatrix_eq_add_inv_immlReactanceDenom hpost, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      G.immlColDiffReduced_eq_immlColDiff l ⟨v, hv⟩,
      G.immlColDiffReduced_eq_immlColDiff l ⟨w, hw⟩]
  · push Not at hw; subst hw; rw [G.immlColDiff_refBus l, mul_zero, mul_zero, add_zero]
  · push Not at hv; subst hv; rw [G.immlColDiff_refBus l, zero_mul, mul_zero, add_zero]

/-- Method I intermediate reduced voltage angles $\bm{\theta}' = \bm{X}^0 \bm{P}^k$. -/
@[expose] noncomputable def method1IntermediateAngles (G : PowerGrid V E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : {v : V // v ≠ G.refBus} → ℝ :=
  G.invSusceptanceMatrix *ᵥ P_red
theorem method1IntermediateAngles_def (G : PowerGrid V E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method1IntermediateAngles P_red = G.invSusceptanceMatrix *ᵥ P_red := rfl
@[simp, grind =] theorem method1IntermediateAngles_apply (G : PowerGrid V E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) (u : {v : V // v ≠ G.refBus}) :
    G.method1IntermediateAngles P_red u = (G.invSusceptanceMatrix *ᵥ P_red) u := rfl

/-- On full-bus injections `P`, `reducedAngleDiff` of `method1IntermediateAngles` equals the
difference of `G.liftedInvSusceptanceMatrix *ᵥ P` across the endpoints of `l`. -/
theorem reducedAngleDiff_method1IntermediateAngles (G : PowerGrid V E) (P : V → ℝ) (l : E) :
    G.reducedAngleDiff (G.method1IntermediateAngles (fun u ↦ P u.1)) l =
      (G.liftedInvSusceptanceMatrix *ᵥ P) (G.fromNode l) -
        (G.liftedInvSusceptanceMatrix *ᵥ P) (G.toNode l) := by
  have hsum := G.sum_univ_eq_sum_nonRef
    (fun v ↦ G.fullConnectivityMatrix l v * (G.liftedInvSusceptanceMatrix *ᵥ P) v)
    (by rw [G.liftedInvSusceptanceMatrix_mulVec_refBus P, mul_zero])
  rw [← G.fullConnectivityMatrix_mulVec_apply (G.liftedInvSusceptanceMatrix *ᵥ P) l,
    mulVec, dotProduct, hsum, reducedAngleDiff_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [connectivityMatrix_apply, method1IntermediateAngles_apply,
    G.liftedInvSusceptanceMatrix_mulVec_of_ne P u.2]

/-- Method I post-contingency reduced bus voltage angles via the Sherman–Morrison rank-one update.
-/
@[expose] noncomputable def method1Angles (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : {v : V // v ≠ G.refBus} → ℝ :=
  let θ' := G.method1IntermediateAngles P_red
  θ' + (G.reducedAngleDiff θ' l / G.immlReactanceDenom l) • G.immlColDiffReduced l
theorem method1Angles_def (G : PowerGrid V E) (l : E) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method1Angles l P_red = G.method1IntermediateAngles P_red +
      (G.reducedAngleDiff (G.method1IntermediateAngles P_red) l / G.immlReactanceDenom l) •
        G.immlColDiffReduced l := rfl
@[simp, grind =] theorem method1Angles_apply (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) (u : {v : V // v ≠ G.refBus}) :
    G.method1Angles l P_red u = G.method1IntermediateAngles P_red u +
      (G.reducedAngleDiff (G.method1IntermediateAngles P_red) l / G.immlReactanceDenom l) *
        G.immlColDiffReduced l u := rfl

/-- Method I post-contingency directed branch flows
$\bm{F}^k = \bm{\Psi}^k \bm{\Phi}^k \bm{\theta}^k$. -/
@[expose] noncomputable def method1Flows (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : E → ℝ :=
  G.contDiagSusceptanceMatrix l *ᵥ (G.contConnectivityMatrix l *ᵥ G.method1Angles l P_red)
theorem method1Flows_def (G : PowerGrid V E) (l : E) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method1Flows l P_red =
      G.contDiagSusceptanceMatrix l *ᵥ (G.contConnectivityMatrix l *ᵥ G.method1Angles l P_red) :=
  rfl
@[simp, grind =] theorem method1Flows_apply (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) (m : E) :
    G.method1Flows l P_red m =
      (G.contDiagSusceptanceMatrix l *ᵥ
        (G.contConnectivityMatrix l *ᵥ G.method1Angles l P_red)) m := rfl

/-- Flow on the outaged branch `l` itself vanishes in `method1Flows`. -/
theorem method1Flows_self (G : PowerGrid V E) (l : E) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method1Flows l P_red l = 0 := by
  rw [G.method1Flows_def, contDiagSusceptanceMatrix_def, Matrix.mulVec_diagonal,
    contSusceptance_apply]; simp

/-- **Exact Equivalence of Method I and Method II Angles**: whenever `G.IsPostRefConnected l`,
`G.method1Angles l P_red = G.method2Angles l P_red` for every reduced injection `P_red`. -/
theorem method1Angles_eq_method2Angles {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method1Angles l P_red = G.method2Angles l P_red := by
  rw [method2Angles_def, inv_contSusceptanceMatrix_eq_add_inv_immlReactanceDenom hpost,
    Matrix.add_mulVec, Matrix.smul_mulVec, method1Angles_def, method1IntermediateAngles_def]
  congr 1
  have hdot : G.immlColDiffReduced l ⬝ᵥ P_red =
      G.reducedAngleDiff (G.invSusceptanceMatrix *ᵥ P_red) l := by
    rw [immlColDiffReduced_def, ← G.vecMul_invSusceptanceMatrix, ← Matrix.dotProduct_mulVec,
      G.reducedAngleDiff_eq_branchIncidenceVec_dotProduct]
  ext u
  simp only [Pi.smul_apply, mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc,
    ← Finset.mul_sum, smul_eq_mul]
  change (G.reducedAngleDiff (G.invSusceptanceMatrix *ᵥ P_red) l / G.immlReactanceDenom l) *
      G.immlColDiffReduced l u =
    (G.immlReactanceDenom l)⁻¹ * (G.immlColDiffReduced l u * (G.immlColDiffReduced l ⬝ᵥ P_red))
  rw [hdot, div_eq_mul_inv]; ring

/-- **Exact Equivalence of Method I and Method II Branch Flows**: whenever `G.IsPostRefConnected l`,
`G.method1Flows l P_red = G.method2Flows l P_red` for every reduced injection `P_red`. -/
theorem method1Flows_eq_method2Flows {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method1Flows l P_red = G.method2Flows l P_red := by
  rw [method1Flows_def, method2Flows_def, method1Angles_eq_method2Angles hpost P_red]

/-- Repaired non-ground auxiliary vector $\bm{\delta} = -\frac{b_l}{H^0[i,j]} (\bm{X}^0 \bm{v}_l)$
for branch `l` joining distinct non-reference buses `i` and `j`. -/
@[expose] noncomputable def repairedEq14Delta (G : PowerGrid V E) (l : E)
    (i j : {v : V // v ≠ G.refBus}) : {v : V // v ≠ G.refBus} → ℝ :=
  -(G.susceptance l / G.susceptanceMatrix i j) • G.immlColDiffReduced l
theorem repairedEq14Delta_def (G : PowerGrid V E) (l : E) (i j : {v : V // v ≠ G.refBus}) :
    G.repairedEq14Delta l i j =
      -(G.susceptance l / G.susceptanceMatrix i j) • G.immlColDiffReduced l := rfl
@[simp, grind =] theorem repairedEq14Delta_apply (G : PowerGrid V E) (l : E)
    (i j u : {v : V // v ≠ G.refBus}) : G.repairedEq14Delta l i j u =
      -(G.susceptance l / G.susceptanceMatrix i j) * G.immlColDiffReduced l u := rfl

/-- When `l` is the unique branch between distinct non-reference buses `i` and `j`,
`repairedEq14Delta` simplifies identically to `immlColDiffReduced l`. -/
theorem repairedEq14Delta_eq_immlColDiffReduced_of_unique (G : PowerGrid V E) {l : E}
    {i j : {v : V // v ≠ G.refBus}} (hij : i ≠ j) (hi : i.1 = G.fromNode l)
    (hj : j.1 = G.toNode l)
    (huniq : ∀ m : E,
      ((G.fromNode m = i.1 ∧ G.toNode m = j.1) ∨ (G.fromNode m = j.1 ∧ G.toNode m = i.1)) →
        m = l) : G.repairedEq14Delta l i j = G.immlColDiffReduced l := by
  rw [repairedEq14Delta_def, G.offDiag_susceptanceMatrix_eq_neg_susceptance hij hi hj huniq,
    div_neg, div_self (G.susceptance_ne_zero l), neg_neg, one_smul]

/-- Non-ground endpoint specialization of Method I angles using `repairedEq14Delta`. -/
@[expose]
noncomputable def repairedEq13Angles (G : PowerGrid V E) (l : E) (i j : {v : V // v ≠ G.refBus})
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : {v : V // v ≠ G.refBus} → ℝ :=
  let θ' := G.method1IntermediateAngles P_red
  let δ := G.repairedEq14Delta l i j
  θ' - ((θ' i - θ' j) / ((G.susceptanceMatrix i j)⁻¹ + δ i - δ j)) • δ
theorem repairedEq13Angles_def (G : PowerGrid V E) (l : E) (i j : {v : V // v ≠ G.refBus})
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : G.repairedEq13Angles l i j P_red =
      let θ' := G.method1IntermediateAngles P_red; let δ := G.repairedEq14Delta l i j
      θ' - ((θ' i - θ' j) / ((G.susceptanceMatrix i j)⁻¹ + δ i - δ j)) • δ := rfl
@[simp, grind =] theorem repairedEq13Angles_apply (G : PowerGrid V E) (l : E)
    (i j : {v : V // v ≠ G.refBus}) (P_red : {v : V // v ≠ G.refBus} → ℝ)
    (u : {v : V // v ≠ G.refBus}) : G.repairedEq13Angles l i j P_red u =
      let θ' := G.method1IntermediateAngles P_red; let δ := G.repairedEq14Delta l i j
      θ' u - ((θ' i - θ' j) / ((G.susceptanceMatrix i j)⁻¹ + δ i - δ j)) * δ u := rfl

/-- For any branch `l` joining distinct non-reference buses `i` and `j`, `repairedEq13Angles` has a
strictly nonzero denominator when `G.IsPostRefConnected l` and coincides with `method1Angles`. -/
theorem repairedEq13Angles_eq_method1Angles {G : PowerGrid V E} {l : E}
    {i j : {v : V // v ≠ G.refBus}} (hij : i ≠ j) (hi : i.1 = G.fromNode l)
    (hj : j.1 = G.toNode l) (hpost : G.IsPostRefConnected l)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    (G.susceptanceMatrix i j)⁻¹ + G.repairedEq14Delta l i j i - G.repairedEq14Delta l i j j ≠ 0 ∧
      G.repairedEq13Angles l i j P_red = G.method1Angles l P_red := by
  have hH_ne := (G.susceptanceMatrix_offDiag_neg_of_incident hij hi hj).ne
  have hden_pos := immlReactanceDenom_pos_of_isPostRefConnected hpost
  have hb_ne := G.susceptance_ne_zero l
  have hden_eq : (G.susceptanceMatrix i j)⁻¹ + G.repairedEq14Delta l i j i -
      G.repairedEq14Delta l i j j =
      (G.susceptance l / G.susceptanceMatrix i j) * G.immlReactanceDenom l := by
    rw [repairedEq14Delta_apply, repairedEq14Delta_apply,
      G.immlColDiffReduced_eq_immlColDiff l i, G.immlColDiffReduced_eq_immlColDiff l j,
      hi, hj, immlReactanceDenom_apply]
    have hbr := G.susceptance_mul_reactance l; field_simp; nlinarith
  refine ⟨by rw [hden_eq]; exact mul_ne_zero (div_ne_zero hb_ne hH_ne) hden_pos.ne', ?_⟩
  have hdiff : ∀ θ_red : {v : V // v ≠ G.refBus} → ℝ, G.reducedAngleDiff θ_red l =
      θ_red i - θ_red j := fun θ_red ↦ by
    rw [reducedAngleDiff_apply, mulVec, dotProduct]
    have hterm : ∑ u : {v : V // v ≠ G.refBus}, G.connectivityMatrix l u * θ_red u =
        ∑ u : {v : V // v ≠ G.refBus},
          ((if u = i then θ_red i else 0) - (if u = j then θ_red j else 0)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [connectivityMatrix_apply, fullConnectivityMatrix_apply, ← hi, ← hj]
      have hui : (u.1 = i.1) ↔ (u = i) := ⟨Subtype.ext, fun h ↦ h ▸ rfl⟩
      have huj : (u.1 = j.1) ↔ (u = j) := ⟨Subtype.ext, fun h ↦ h ▸ rfl⟩
      simp only [hui, huj]
      split_ifs <;> simp_all
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
  ext u; rw [repairedEq13Angles_apply, method1Angles_apply]; dsimp only
  rw [hden_eq, hdiff (G.method1IntermediateAngles P_red), repairedEq14Delta_apply]
  have hr_ne := hden_pos.ne'; field_simp; ring

end Method1

/-! ### 3. Method III Streamlined PTDF Row Formula (`Method III = Method IV`) -/

section Method3

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Scalar sensitivity factor $\alpha$ in Method III for outaged branch `l` (`i → j`) and monitored
branch `m` (`n → o`). -/
@[expose] noncomputable def method3Alpha (G : PowerGrid V E) (l m : E) : ℝ :=
  ((G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode m) -
      G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode m)) -
    (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode m) -
      G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode m))) /
    (G.reactance l + (G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode l) -
      G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode l)) -
      (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode l) -
        G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode l)))
theorem method3Alpha_def (G : PowerGrid V E) (l m : E) : G.method3Alpha l m =
    ((G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode m) -
        G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode m)) -
      (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode m) -
        G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode m))) /
      (G.reactance l + (G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode l) -
        G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode l)) -
        (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode l) -
          G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode l))) := rfl
@[simp, grind =] theorem method3Alpha_apply (G : PowerGrid V E) (l m : E) :
    G.method3Alpha l m =
      ((G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode m) -
          G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode m)) -
        (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode m) -
          G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode m))) /
        G.immlReactanceDenom l := by
  rw [method3Alpha_def, ← G.immlReactanceDenom_eq_liftedInv_form l]

/-- Algebraic expression of `method3Alpha` in terms of `immlColDiff` and `immlReactanceDenom`. -/
theorem method3Alpha_eq_neg_immlColDiff_div (G : PowerGrid V E) (l m : E) :
    G.method3Alpha l m = -(G.immlColDiff l (G.fromNode m) - G.immlColDiff l (G.toNode m)) /
      G.immlReactanceDenom l := by
  have hsymm := fun a b ↦ G.isSymm_liftedInvSusceptanceMatrix.apply b a
  rw [method3Alpha_apply, immlColDiff_apply, immlColDiff_apply,
    hsymm (G.fromNode l) (G.toNode m), hsymm (G.fromNode l) (G.fromNode m),
    hsymm (G.toNode l) (G.toNode m), hsymm (G.toNode l) (G.fromNode m)]; ring

/-- Method III streamlined reduced post-contingency PTDF row for branch `m` under outage of `l`. -/
@[expose] noncomputable def method3PTDFRow (G : PowerGrid V E) (l m : E) :
    {v : V // v ≠ G.refBus} → ℝ :=
  if m = l then 0 else fun u ↦ G.susceptance m *
    ((G.liftedInvSusceptanceMatrix u.1 (G.fromNode m) -
        G.liftedInvSusceptanceMatrix u.1 (G.toNode m)) -
      G.method3Alpha l m * (G.liftedInvSusceptanceMatrix u.1 (G.fromNode l) -
        G.liftedInvSusceptanceMatrix u.1 (G.toNode l)))
theorem method3PTDFRow_def (G : PowerGrid V E) (l m : E) : G.method3PTDFRow l m =
    if m = l then 0 else fun u ↦ G.susceptance m *
      ((G.liftedInvSusceptanceMatrix u.1 (G.fromNode m) -
          G.liftedInvSusceptanceMatrix u.1 (G.toNode m)) -
        G.method3Alpha l m * (G.liftedInvSusceptanceMatrix u.1 (G.fromNode l) -
          G.liftedInvSusceptanceMatrix u.1 (G.toNode l))) := rfl
@[simp, grind =] theorem method3PTDFRow_apply (G : PowerGrid V E) (l m : E)
    (u : {v : V // v ≠ G.refBus}) : G.method3PTDFRow l m u = if m = l then 0
      else G.susceptance m * (G.immlColDiff m u.1 - G.method3Alpha l m * G.immlColDiff l u.1) := by
  rw [method3PTDFRow_def]; split_ifs <;> rfl

/-- Full-bus zero-padded Method III post-contingency PTDF row on `V` for branch `m`. -/
@[expose] noncomputable def method3FullPTDFRow (G : PowerGrid V E) (l m : E) : V → ℝ :=
  if m = l then 0 else fun v ↦ G.susceptance m *
    ((G.liftedInvSusceptanceMatrix v (G.fromNode m) -
        G.liftedInvSusceptanceMatrix v (G.toNode m)) -
      G.method3Alpha l m * (G.liftedInvSusceptanceMatrix v (G.fromNode l) -
        G.liftedInvSusceptanceMatrix v (G.toNode l)))
theorem method3FullPTDFRow_def (G : PowerGrid V E) (l m : E) : G.method3FullPTDFRow l m =
    if m = l then 0 else fun v ↦ G.susceptance m *
      ((G.liftedInvSusceptanceMatrix v (G.fromNode m) -
          G.liftedInvSusceptanceMatrix v (G.toNode m)) -
        G.method3Alpha l m * (G.liftedInvSusceptanceMatrix v (G.fromNode l) -
          G.liftedInvSusceptanceMatrix v (G.toNode l))) := rfl
@[simp, grind =] theorem method3FullPTDFRow_apply (G : PowerGrid V E) (l m : E) (v : V) :
    G.method3FullPTDFRow l m v = if m = l then 0
      else G.susceptance m * (G.immlColDiff m v - G.method3Alpha l m * G.immlColDiff l v) := by
  rw [method3FullPTDFRow_def]; split_ifs <;> rfl

/-- On the outaged branch `m = l`, `method3PTDFRow` vanishes identically. -/
@[simp, grind =] theorem method3PTDFRow_self (G : PowerGrid V E) (l : E) :
    G.method3PTDFRow l l = 0 := by simp [method3PTDFRow_def]

/-- On the outaged branch `m = l`, `method3FullPTDFRow` vanishes identically. -/
@[simp, grind =] theorem method3FullPTDFRow_self (G : PowerGrid V E) (l : E) :
    G.method3FullPTDFRow l l = 0 := by simp [method3FullPTDFRow_def]

/-- At `G.refBus`, `method3FullPTDFRow` vanishes for every branch `m`. -/
theorem method3FullPTDFRow_refBus (G : PowerGrid V E) (l m : E) :
    G.method3FullPTDFRow l m G.refBus = 0 := by
  rw [method3FullPTDFRow_apply]; split_ifs
  · rfl
  · rw [G.immlColDiff_refBus m, G.immlColDiff_refBus l]; ring

/-- Restricting `method3FullPTDFRow` to non-reference buses yields `method3PTDFRow`. -/
theorem method3FullPTDFRow_coe (G : PowerGrid V E) (l m : E) (u : {v : V // v ≠ G.refBus}) :
    G.method3FullPTDFRow l m u.1 = G.method3PTDFRow l m u := by
  rw [G.method3FullPTDFRow_apply, method3PTDFRow_apply]

/-- **Full-Bus Method III Exactness**: whenever `G.IsPostRefConnected l`, `method3FullPTDFRow l m`
coincides with row `m` of `G.contPTDFMatrix l` across all buses `V`. -/
theorem method3FullPTDFRow_eq_contPTDFMatrix_row {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (m : E) :
    G.method3FullPTDFRow l m = G.contPTDFMatrix l m := by
  have hsymm_k : (ElectricalNetwork.slackLiftMatrix G.refBus
      (G.contSusceptanceMatrix l)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, ElectricalNetwork.slackLiftMatrix_transpose,
      (G.isSymm_contSusceptanceMatrix l).inv.eq]
  ext v; rw [G.contPTDFMatrix_apply l m v, Matrix.mul_apply]
  have hsum : ∑ w : V, G.contLineSusceptance l m w *
        ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ w v =
      G.contSusceptance l m *
        (ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ v (G.fromNode m) -
          ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹
            v (G.toNode m)) := by
    have hterm : ∀ w : V, G.contLineSusceptance l m w *
        ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ w v =
        (if w = G.fromNode m then G.contSusceptance l m *
          ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ v w else 0) -
        (if w = G.toNode m then G.contSusceptance l m *
          ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ v w else 0) :=
      fun w ↦ by
        rw [contLineSusceptance_apply, fullConnectivityMatrix_apply, hsymm_k.apply v w]
        split_ifs <;> ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [hsum, contSusceptance_apply, method3FullPTDFRow_apply]
  split_ifs with hm
  · ring
  · rw [slackLiftMatrix_inv_contSusceptanceMatrix_apply hpost v (G.fromNode m),
      slackLiftMatrix_inv_contSusceptanceMatrix_apply hpost v (G.toNode m),
      G.method3Alpha_eq_neg_immlColDiff_div l m, immlColDiff_apply, div_eq_mul_inv]; ring

/-- **Reduced Method III Exactness**: whenever `G.IsPostRefConnected l`, `method3PTDFRow l m`
coincides with row `m` of `G.contReducedPTDFMatrix l`. -/
theorem method3PTDFRow_eq_contReducedPTDFMatrix_row {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (m : E) :
    G.method3PTDFRow l m = G.contReducedPTDFMatrix l m := by
  ext u
  rw [← G.method3FullPTDFRow_coe l m u, method3FullPTDFRow_eq_contPTDFMatrix_row hpost m,
    ← G.contPTDFMatrix_submatrix_eq_contReducedPTDFMatrix l, submatrix_apply, id_eq]

/-- **Exact Equivalence of Method III and Method IV**: whenever `G.IsPostRefConnected l`,
`G.method3PTDFRow l m = G.method4PTDFRow l m` for every branch `m`. -/
theorem method3PTDFRow_eq_method4PTDFRow {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (m : E) :
    G.method3PTDFRow l m = G.method4PTDFRow l m := by
  rw [method3PTDFRow_eq_contReducedPTDFMatrix_row hpost m,
    G.method4PTDFRow_eq_contReducedPTDFMatrix_row l m]

/-- Multiplying the Method III PTDF rows by any reduced injection `P_red` produces `method1Flows`
when `G.IsPostRefConnected l`. -/
theorem method3PTDF_mulVec_eq_method1Flows {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    Matrix.of (G.method3PTDFRow l) *ᵥ P_red = G.method1Flows l P_red := by
  have hmat : Matrix.of (G.method3PTDFRow l) = G.contReducedPTDFMatrix l := by
    ext m u; exact congrFun (method3PTDFRow_eq_contReducedPTDFMatrix_row hpost m) u
  rw [hmat, ← G.method2Flows_eq_contReducedPTDFMatrix_mulVec l P_red,
    method1Flows_eq_method2Flows hpost P_red]

/-- **Four-Method Contingency Equivalence**: whenever `G.IsPostRefConnected l`, Methods I, II, III,
and IV produce identical post-contingency angles, PTDF rows, and directed branch flows. -/
theorem methods_one_two_three_four_equiv {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    0 < G.immlReactanceDenom l ∧
      G.method1Angles l P_red = G.method2Angles l P_red ∧
      (∀ m : E, G.method3PTDFRow l m = G.method4PTDFRow l m) ∧
      G.method1Flows l P_red = G.method2Flows l P_red ∧
      Matrix.of (G.method3PTDFRow l) *ᵥ P_red = G.method1Flows l P_red ∧
      Matrix.of (G.method4PTDFRow l) *ᵥ P_red = G.method2Flows l P_red := by
  refine ⟨immlReactanceDenom_pos_of_isPostRefConnected hpost,
    method1Angles_eq_method2Angles hpost P_red, method3PTDFRow_eq_method4PTDFRow hpost,
    method1Flows_eq_method2Flows hpost P_red, method3PTDF_mulVec_eq_method1Flows hpost P_red, ?_⟩
  have hmat4 : Matrix.of (G.method4PTDFRow l) = G.contReducedPTDFMatrix l := by
    ext m u; exact congrFun (G.method4PTDFRow_eq_contReducedPTDFMatrix_row l m) u
  rw [hmat4, G.method2Flows_eq_contReducedPTDFMatrix_mulVec l P_red]

end Method3


end PowerGrid

end Papers.arxiv_2407_14124
