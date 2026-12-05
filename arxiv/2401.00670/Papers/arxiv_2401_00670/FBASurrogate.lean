module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Espinel-Ríos, José L. Avalos,
   "Hybrid physics-informed metabolic cybergenetics: process rates augmented with
   machine-learning surrogates informed by flux balance analysis", arXiv:2401.00670 (v1),
   https://arxiv.org/abs/2401.00670v1, DOI: https://doi.org/10.1021/acs.iecr.4c00001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00670.Defs
public import PaperLib.Optimization.LinearProgramming.BlockAngular
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe
public import PaperLib.Optimization.LinearProgramming.NormalEquations
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.LinearProgramming.RobustFeasibility
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.LinearProgramming.TuckerDuality
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import PaperLib.Optimization.Bilevel.DualReformulation
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Flux Balance Analysis Grid Exploration, LP/Bilevel Duality, and Surrogate Training Loss

Mathematical analysis and structural theorems for Section 1 (bilevel/KKT single-level
reformulation) and Section 2.5 (flux balance analysis grid exploration and neural-network
surrogate mean squared error training) of Espinel-Ríos and Avalos (`arXiv:2401.00670v1`):

1. **Enzyme-capacity relationship and bijection** (Section 2.5, Eq. (11)): nonnegativity,
   reversibility symmetry `enzymeCapacity (-vMan) kCat = enzymeCapacity vMan kCat`, global
   Lipschitz continuity with constant `1 / kCat i`, and the explicit equivalence
   `enzymeCapacityNonnegEquiv` between nonnegative manipulatable fluxes and enzyme concentrations.
2. **Cartesian exploration grid structure** (Section 2.5, Eq. (12)): product cardinality
   `(cartesianGrid V).card = ∏ r, (V r).card` (`n_g = size(𝔾)`) and nonemptiness
   characterization `cartesianGrid_nonempty_iff`.
3. **FBA feasibility, enzyme elimination, convexity, and boundedness** (Section 2.5,
   Eqs. (13)–(17)): reduction of `net.IsFBAFeasible g v e` to flux constraints plus
   `e = enzymeCapacity g net.kCat`, convexity of fixed-grid flux and joint `(v, e)` feasible
   sets, enzyme upper bounds from flux box bounds, and uniqueness of optimal FBA objective
   values.
4. **LP strong duality, single-level bilevel reformulation, and parametric concavity**
   (Section 1 & Section 2.5): explicit slack-augmented standard-form LP `(fbaSlackMatrix net,
   fbaSlackRhs net g)` for nonnegative-flux FBA networks, existence of optimal FBA solutions via
   `LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible`, exact bridge
   `fbaBilevelParamProgram` to `Optimization.Bilevel.ParamProgram` proving
   `certifiableSet = bilevelFeasibleSet` and `mpccProj = bilevelFeasibleSet`, and concavity of
   the parametric FBA optimal value `fbaOptVal net` on feasible grid parameters.
5. **Surrogate mean squared error training loss** (Section 2.5, Eq. (19)): nonnegativity of
   `surrogateMSE`, exact-fit characterization `surrogateMSE yTrue yPred = 0 ↔ yPred = yTrue` for
   `0 < ng` and `0 < nz`, and vanishing training loss for exact `FeedforwardSurrogate` models on
   `cartesianGrid V`.

## Main declarations

- `enzymeCapacity_nonneg`, `enzymeCapacity_neg`, `enzymeCapacity_eq_div_of_nonneg`,
  `enzymeCapacity_sub_le`, `enzymeCapacityNonnegEquiv`.
- `cartesianGrid_card`, `cartesianGrid_nonempty_iff`, `cartesianGrid_eq_empty_iff`.
- `isFBAFeasible_enzyme_elim`, `convex_fbaFluxFeasibleSet`, `convex_fbaJointFeasibleSet`,
  `enzyme_le_of_isFBAFeasible`, `isFBAOptimal_imp_isFBAFeasible`,
  `isFBAOptimal_obj_eq_of_isFBAOptimal`.
- `fbaSlackMatrix`, `fbaSlackRhs`, `fbaSlackCost`, `isFBAFeasible_iff_exists_isPrimalFeasible`,
  `exists_isFBAOptimal_of_feasible`, `fbaBilevelParamProgram`,
  `fbaBilevelParamProgram_certifiableSet_eq_bilevelFeasibleSet`,
  `fbaBilevelParamProgram_mpccProj_eq_bilevelFeasibleSet`,
  `fbaBilevelParamProgram_dualReformulations_eq_bilevelFeasibleSet`,
  `fbaBilevelParamProgram_strongDualSet_eq_upperSet`, `fbaOptVal`,
  `le_fbaOptVal_of_isFBAFeasible`, `IsFBAOptimal.obj_eq_fbaOptVal`,
  `convex_fbaFeasibleParamSet`, `concaveOn_fbaOptVal_of_concaveOn_flux`,
  `concaveOn_fbaOptVal_of_nonneg`, `concaveOn_fbaOptVal_linear`,
  `convex_comb_le_fbaOptVal_linear`.
- `surrogateMSE_nonneg`, `surrogateMSE_eq_zero_iff`, `surrogateMSE_eq_zero_of_exact_fit`,
  `surrogateMSE_eq_zero_of_exact_surrogate`, `surrogateMSE_eq_zero_of_exact_surrogate_grid`.
- `exists_fbaSurrogate_benchmark_witness`.

## Source correspondence

- Compiled source `ms.tex` (`arXiv:2401.00670v1`, up to
  `\end{document}`):
  - Section 1 (bilevel-to-single-level KKT/dual reformulation): `fbaBilevelParamProgram`,
    `fbaBilevelParamProgram_certifiableSet_eq_bilevelFeasibleSet`,
    `fbaBilevelParamProgram_mpccProj_eq_bilevelFeasibleSet`,
    `fbaBilevelParamProgram_strongDualSet_eq_upperSet`.
  - Section 2.5, Eq. (`\ref{eq:e_k_cat}`): `enzymeCapacity_nonneg`, `enzymeCapacity_neg`,
    `enzymeCapacity_eq_div_of_nonneg`, `enzymeCapacity_sub_le`, `enzymeCapacityNonnegEquiv`.
  - Section 2.5, Eq. (`\ref{eq:cartesian_product}`): `cartesianGrid_card`,
    `cartesianGrid_nonempty_iff`, `cartesianGrid_eq_empty_iff`.
  - Section 2.5, Eqs. (`\ref{eq:FBA_cost_k}`)–(`\ref{eq:e_cons_k}`):
    `isFBAFeasible_enzyme_elim`, `convex_fbaFluxFeasibleSet`, `convex_fbaJointFeasibleSet`,
    `enzyme_le_of_isFBAFeasible`, `isFBAOptimal_imp_isFBAFeasible`,
    `isFBAOptimal_obj_eq_of_isFBAOptimal`, `fbaSlackMatrix`, `fbaSlackRhs`,
    `isFBAFeasible_iff_exists_isPrimalFeasible`, `exists_isFBAOptimal_of_feasible`,
    `fbaOptVal`, `convex_fbaFeasibleParamSet`, `concaveOn_fbaOptVal_of_concaveOn_flux`,
    `concaveOn_fbaOptVal_of_nonneg`, `concaveOn_fbaOptVal_linear`.
  - Section 2.5, Eqs. (`\ref{eq:dataset}`)–(`\ref{eq:mse}`): `surrogateMSE_nonneg`,
    `surrogateMSE_eq_zero_iff`, `surrogateMSE_eq_zero_of_exact_fit`,
    `surrogateMSE_eq_zero_of_exact_surrogate`, `surrogateMSE_eq_zero_of_exact_surrogate_grid`.

## Formalization Notes

None.
-/

open scoped BigOperators Matrix

namespace Papers.arxiv_2401_00670

public section

/-! ### 1. Enzyme-Capacity Relationship Properties and Bijection (Eq. (11)) -/

section EnzymeCapacityProps

/-- Every coordinate of `enzymeCapacity vMan kCat` is nonnegative. -/
theorem enzymeCapacity_nonneg {ne : ℕ} (vMan kCat : Fin ne → ℝ) (i : Fin ne) :
    0 ≤ enzymeCapacity vMan kCat i := by
  rw [enzymeCapacity_apply]
  exact abs_nonneg _

/-- Reversibility symmetry of the enzyme-capacity map `e_i = |v_{man,i} / k_{cat,i}|`: negating
all manipulatable fluxes leaves the required enzyme concentrations unchanged. -/
theorem enzymeCapacity_neg {ne : ℕ} (vMan kCat : Fin ne → ℝ) :
    enzymeCapacity (-vMan) kCat = enzymeCapacity vMan kCat := by
  ext i
  rw [enzymeCapacity_apply, enzymeCapacity_apply, Pi.neg_apply, neg_div, abs_neg]

/-- On nonnegative manipulatable fluxes `0 ≤ vMan i` with positive turnover constant `0 < kCat i`,
`enzymeCapacity vMan kCat i` reduces to `vMan i / kCat i`. -/
theorem enzymeCapacity_eq_div_of_nonneg {ne : ℕ} {vMan kCat : Fin ne → ℝ} {i : Fin ne}
    (hv : 0 ≤ vMan i) (hk : 0 < kCat i) :
    enzymeCapacity vMan kCat i = vMan i / kCat i := by
  rw [enzymeCapacity_apply, abs_of_nonneg (div_nonneg hv hk.le)]

/-- Global Lipschitz continuity of `enzymeCapacity` in each coordinate with Lipschitz constant
`1 / kCat i` when `0 < kCat i`. -/
theorem enzymeCapacity_sub_le {ne : ℕ} {vMan wMan kCat : Fin ne → ℝ} {i : Fin ne}
    (hk : 0 < kCat i) :
    |enzymeCapacity vMan kCat i - enzymeCapacity wMan kCat i| ≤
      |vMan i - wMan i| / kCat i := by
  rw [enzymeCapacity_apply, enzymeCapacity_apply]
  calc abs (|vMan i / kCat i| - |wMan i / kCat i|)
      ≤ |vMan i / kCat i - wMan i / kCat i| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(vMan i - wMan i) / kCat i| := by rw [sub_div]
    _ = |vMan i - wMan i| / |kCat i| := abs_div _ _
    _ = |vMan i - wMan i| / kCat i := by rw [abs_of_pos hk]

/-- Explicit bijection between nonnegative manipulatable flux vectors `{v // ∀ i, 0 ≤ v i}` and
nonnegative enzyme concentration vectors `{e // ∀ i, 0 ≤ e i}` when `∀ i, 0 < kCat i`. -/
@[expose]
noncomputable def enzymeCapacityNonnegEquiv {ne : ℕ} (kCat : Fin ne → ℝ)
    (hk : ∀ i, 0 < kCat i) :
    {v : Fin ne → ℝ // ∀ i, 0 ≤ v i} ≃ {e : Fin ne → ℝ // ∀ i, 0 ≤ e i} where
  toFun v := ⟨enzymeCapacity v.1 kCat, fun i ↦ enzymeCapacity_nonneg v.1 kCat i⟩
  invFun e := ⟨fun i ↦ e.1 i * kCat i, fun i ↦ mul_nonneg (e.2 i) (hk i).le⟩
  left_inv v := by
    ext i
    dsimp only
    rw [enzymeCapacity_eq_div_of_nonneg (v.2 i) (hk i), div_mul_cancel₀ _ (hk i).ne']
  right_inv e := by
    ext i
    dsimp only
    rw [enzymeCapacity_eq_div_of_nonneg (mul_nonneg (e.2 i) (hk i).le) (hk i),
      mul_div_cancel_right₀ _ (hk i).ne']

/-- Forward evaluation of `enzymeCapacityNonnegEquiv`. -/
@[simp, grind =]
theorem enzymeCapacityNonnegEquiv_apply {ne : ℕ} (kCat : Fin ne → ℝ)
    (hk : ∀ i, 0 < kCat i) (v : {v : Fin ne → ℝ // ∀ i, 0 ≤ v i}) :
    (enzymeCapacityNonnegEquiv kCat hk v).1 = enzymeCapacity v.1 kCat := rfl

/-- Inverse evaluation of `enzymeCapacityNonnegEquiv`. -/
@[simp, grind =]
theorem enzymeCapacityNonnegEquiv_symm_apply {ne : ℕ} (kCat : Fin ne → ℝ)
    (hk : ∀ i, 0 < kCat i) (e : {e : Fin ne → ℝ // ∀ i, 0 ≤ e i}) (i : Fin ne) :
    ((enzymeCapacityNonnegEquiv kCat hk).symm e).1 i = e.1 i * kCat i := rfl

end EnzymeCapacityProps

/-! ### 2. Cartesian Exploration Grid Cardinality and Structure (Eq. (12)) -/

section CartesianGridProps

/-- Cardinality of the Cartesian exploration grid `𝔾 = ∏_r 𝕍_{man,r}`:
`n_g = size(𝔾) = ∏ r, (V r).card`. -/
theorem cartesianGrid_card {ne : ℕ} (V : Fin ne → Finset ℝ) :
    (cartesianGrid V).card = ∏ r : Fin ne, (V r).card := by
  rw [cartesianGrid_def, Fintype.card_piFinset]

/-- The Cartesian exploration grid `cartesianGrid V` is nonempty if and only if every
per-coordinate discretization `V r` is nonempty. -/
theorem cartesianGrid_nonempty_iff {ne : ℕ} (V : Fin ne → Finset ℝ) :
    (cartesianGrid V).Nonempty ↔ ∀ r, (V r).Nonempty := by
  rw [cartesianGrid_def, Fintype.piFinset_nonempty]

/-- The Cartesian exploration grid `cartesianGrid V` is empty if and only if some coordinate set
`V r` is empty. -/
theorem cartesianGrid_eq_empty_iff {ne : ℕ} (V : Fin ne → Finset ℝ) :
    cartesianGrid V = ∅ ↔ ∃ r, V r = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, cartesianGrid_nonempty_iff, not_forall]
  simp_rw [Finset.not_nonempty_iff_eq_empty]

end CartesianGridProps

/-! ### 3. FBA Feasibility, Enzyme Elimination, Convexity, and Boundedness (Eqs. (13)–(17)) -/

section FBAFeasibilityAndConvexity

/-- Enzyme elimination in FBA feasibility: `(v, e)` is feasible at grid point `g` if and only if
`v` satisfies the stoichiometric, box-bound, and manipulatable-flux constraints and
`e = enzymeCapacity g net.kCat`. -/
theorem isFBAFeasible_enzyme_elim {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (g : Fin ne → ℝ) (v : Fin nv → ℝ) (e : Fin ne → ℝ) :
    net.IsFBAFeasible g v e ↔
      (net.S *ᵥ v = 0 ∧ (∀ r, net.vMin r ≤ v r ∧ v r ≤ net.vMax r) ∧ net.vMan v = g) ∧
        e = enzymeCapacity g net.kCat := by
  rw [FBANetwork.isFBAFeasible_iff, and_assoc, and_assoc]

/-- For fixed grid parameter `g`, the feasible flux set
`{v | net.S *ᵥ v = 0 ∧ (∀ r, net.vMin r ≤ v r ∧ v r ≤ net.vMax r) ∧ net.vMan v = g}` is convex. -/
theorem convex_fbaFluxFeasibleSet {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (g : Fin ne → ℝ) :
    Convex ℝ {v : Fin nv → ℝ |
      net.S *ᵥ v = 0 ∧ (∀ r, net.vMin r ≤ v r ∧ v r ≤ net.vMax r) ∧ net.vMan v = g} := by
  rintro v₁ ⟨hS₁, hb₁, hm₁⟩ v₂ ⟨hS₂, hb₂, hm₂⟩ a b ha hb hab
  refine ⟨?_, fun r ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hS₁, hS₂, smul_zero, smul_zero,
      add_zero]
  · calc net.vMin r
        = (a + b) * net.vMin r := by rw [hab, one_mul]
      _ = a * net.vMin r + b * net.vMin r := add_mul a b _
      _ ≤ a * v₁ r + b * v₂ r :=
          add_le_add (mul_le_mul_of_nonneg_left (hb₁ r).1 ha)
            (mul_le_mul_of_nonneg_left (hb₂ r).1 hb)
  · calc (a • v₁ + b • v₂) r
        = a * v₁ r + b * v₂ r := rfl
      _ ≤ a * net.vMax r + b * net.vMax r :=
          add_le_add (mul_le_mul_of_nonneg_left (hb₁ r).2 ha)
            (mul_le_mul_of_nonneg_left (hb₂ r).2 hb)
      _ = (a + b) * net.vMax r := (add_mul a b _).symm
      _ = net.vMax r := by rw [hab, one_mul]
  · ext i
    have hi₁ := congrFun hm₁ i
    have hi₂ := congrFun hm₂ i
    rw [FBANetwork.vMan_apply] at hi₁ hi₂ ⊢
    calc (a • v₁ + b • v₂) (net.manIdx i)
        = a * v₁ (net.manIdx i) + b * v₂ (net.manIdx i) := rfl
      _ = a * g i + b * g i := by rw [hi₁, hi₂]
      _ = (a + b) * g i := (add_mul a b _).symm
      _ = g i := by rw [hab, one_mul]

/-- For fixed grid parameter `g`, the joint FBA feasible set `{(v, e) | net.IsFBAFeasible g v e}`
is convex. -/
theorem convex_fbaJointFeasibleSet {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (g : Fin ne → ℝ) :
    Convex ℝ {p : (Fin nv → ℝ) × (Fin ne → ℝ) | net.IsFBAFeasible g p.1 p.2} := by
  rintro ⟨v₁, e₁⟩ hp₁ ⟨v₂, e₂⟩ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isFBAFeasible_enzyme_elim] at hp₁ hp₂ ⊢
  dsimp only at hp₁ hp₂ ⊢
  refine ⟨convex_fbaFluxFeasibleSet net g hp₁.1 hp₂.1 ha hb hab, ?_⟩
  change a • e₁ + b • e₂ = enzymeCapacity g net.kCat
  rw [hp₁.2, hp₂.2, ← add_smul, hab, one_smul]

/-- Upper bound on the manipulatable enzyme concentration `e i` for any FBA-feasible `(v, e)`
with `0 < net.kCat i`: `e i ≤ max |net.vMin (net.manIdx i)| |net.vMax (net.manIdx i)| / kCat i`.
-/
theorem enzyme_le_of_isFBAFeasible {nm nv ne nz : ℕ} {net : FBANetwork nm nv ne nz}
    {g : Fin ne → ℝ} {v : Fin nv → ℝ} {e : Fin ne → ℝ} {i : Fin ne}
    (hfeas : net.IsFBAFeasible g v e) (hk : 0 < net.kCat i) :
    e i ≤ max |net.vMin (net.manIdx i)| |net.vMax (net.manIdx i)| / net.kCat i := by
  rw [FBANetwork.isFBAFeasible_iff] at hfeas
  rcases hfeas with ⟨_, hbounds, hvMan, he⟩
  have hgi : g i = v (net.manIdx i) := by rw [← hvMan, FBANetwork.vMan_apply]
  obtain ⟨hmin, hmax⟩ := hbounds (net.manIdx i)
  have habs : |g i| ≤ max |net.vMin (net.manIdx i)| |net.vMax (net.manIdx i)| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -max |net.vMin (net.manIdx i)| |net.vMax (net.manIdx i)| ≤
          -|net.vMin (net.manIdx i)| :=
        neg_le_neg (le_max_left _ _)
      have h2 : -|net.vMin (net.manIdx i)| ≤ net.vMin (net.manIdx i) := neg_abs_le _
      linarith
    · exact (hgi ▸ hmax).trans ((le_abs_self _).trans (le_max_right _ _))
  rw [he, enzymeCapacity_apply, abs_div, abs_of_pos hk]
  exact div_le_div_of_nonneg_right habs hk.le

/-- Every FBA-optimal `(v, e)` is FBA-feasible. -/
theorem isFBAOptimal_imp_isFBAFeasible {nm nv ne nz : ℕ} {net : FBANetwork nm nv ne nz}
    {g : Fin ne → ℝ} {v : Fin nv → ℝ} {e : Fin ne → ℝ}
    (hopt : net.IsFBAOptimal g v e) : net.IsFBAFeasible g v e :=
  ((FBANetwork.isFBAOptimal_iff net g v e).mp hopt).1

/-- Uniqueness of the optimal FBA objective value across all optimal solutions at grid point
`g`. -/
theorem isFBAOptimal_obj_eq_of_isFBAOptimal {nm nv ne nz : ℕ} {net : FBANetwork nm nv ne nz}
    {g : Fin ne → ℝ} {v₁ v₂ : Fin nv → ℝ} {e₁ e₂ : Fin ne → ℝ}
    (h₁ : net.IsFBAOptimal g v₁ e₁) (h₂ : net.IsFBAOptimal g v₂ e₂) :
    net.obj v₁ e₁ = net.obj v₂ e₂ := by
  rw [FBANetwork.isFBAOptimal_iff] at h₁ h₂
  exact le_antisymm (h₂.2 v₁ e₁ h₁.1) (h₁.2 v₂ e₂ h₂.1)

end FBAFeasibilityAndConvexity

/-! ### 4. LP Strong Duality, Bilevel KKT/Dual Reformulation, and Parametric Concavity -/

section LPAndBilevelBridge

/-- Slack-augmented standard-form LP constraint matrix for an FBA network in nonnegative flux
form (`vMin = 0`), encoding:
- `.inl i` (`i : Fin nm`): steady-state stoichiometry `(S *ᵥ v) i = 0`,
- `.inr (.inl r)` (`r : Fin nv`): upper-bound slack `v r + s r = vMax r`,
- `.inr (.inr k)` (`k : Fin ne`): manipulatable flux fixing `v (manIdx k) = g k`,
on concatenated primal variables `Fin.append v s : Fin (nv + nv) → ℝ`. -/
@[expose]
def fbaSlackMatrix {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) :
    Matrix (Fin nm ⊕ Fin nv ⊕ Fin ne) (Fin (nv + nv)) ℝ :=
  Matrix.of fun row col ↦
    match row with
    | .inl i => Fin.addCases (fun j ↦ net.S i j) (fun _ ↦ 0) col
    | .inr (.inl r) =>
        Fin.addCases (fun j ↦ if r = j then 1 else 0) (fun j ↦ if r = j then 1 else 0) col
    | .inr (.inr k) =>
        Fin.addCases (fun j ↦ if net.manIdx k = j then 1 else 0) (fun _ ↦ 0) col

/-- Defining equality for `fbaSlackMatrix`. -/
theorem fbaSlackMatrix_def {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) :
    fbaSlackMatrix net = Matrix.of fun row col ↦
      match row with
      | .inl i => Fin.addCases (fun j ↦ net.S i j) (fun _ ↦ 0) col
      | .inr (.inl r) =>
          Fin.addCases (fun j ↦ if r = j then 1 else 0) (fun j ↦ if r = j then 1 else 0) col
      | .inr (.inr k) =>
          Fin.addCases (fun j ↦ if net.manIdx k = j then 1 else 0) (fun _ ↦ 0) col := rfl

/-- Entry of `fbaSlackMatrix` on stoichiometric row `i` and flux column `j`. -/
@[simp, grind =]
theorem fbaSlackMatrix_inl_castAdd {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (i : Fin nm) (j : Fin nv) :
    fbaSlackMatrix net (.inl i) (Fin.castAdd nv j) = net.S i j := by
  simp [fbaSlackMatrix]

/-- Entry of `fbaSlackMatrix` on stoichiometric row `i` and slack column `j`. -/
@[simp, grind =]
theorem fbaSlackMatrix_inl_natAdd {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (i : Fin nm) (j : Fin nv) :
    fbaSlackMatrix net (.inl i) (j.addNat nv) = 0 := by
  rw [← Fin.natAdd_eq_addNat, fbaSlackMatrix, Matrix.of_apply]
  exact Fin.addCases_right j

/-- Entry of `fbaSlackMatrix` on upper-bound slack row `r` and flux column `j`. -/
@[simp, grind =]
theorem fbaSlackMatrix_inr_inl_castAdd {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (r j : Fin nv) :
    fbaSlackMatrix net (.inr (.inl r)) (Fin.castAdd nv j) = if r = j then 1 else 0 := by
  simp [fbaSlackMatrix]

/-- Entry of `fbaSlackMatrix` on upper-bound slack row `r` and slack column `j`. -/
@[simp, grind =]
theorem fbaSlackMatrix_inr_inl_natAdd {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (r j : Fin nv) :
    fbaSlackMatrix net (.inr (.inl r)) (j.addNat nv) = if r = j then 1 else 0 := by
  rw [← Fin.natAdd_eq_addNat, fbaSlackMatrix, Matrix.of_apply]
  exact Fin.addCases_right j

/-- Entry of `fbaSlackMatrix` on manipulatable-flux row `k` and flux column `j`. -/
@[simp, grind =]
theorem fbaSlackMatrix_inr_inr_castAdd {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (k : Fin ne) (j : Fin nv) :
    fbaSlackMatrix net (.inr (.inr k)) (Fin.castAdd nv j) =
      if net.manIdx k = j then 1 else 0 := by
  simp [fbaSlackMatrix]

/-- Entry of `fbaSlackMatrix` on manipulatable-flux row `k` and slack column `j`. -/
@[simp, grind =]
theorem fbaSlackMatrix_inr_inr_natAdd {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (k : Fin ne) (j : Fin nv) :
    fbaSlackMatrix net (.inr (.inr k)) (j.addNat nv) = 0 := by
  rw [← Fin.natAdd_eq_addNat, fbaSlackMatrix, Matrix.of_apply]
  exact Fin.addCases_right j

/-- Right-hand side vector `[0, vMax, g]` for the slack-augmented standard-form FBA LP. -/
@[expose]
def fbaSlackRhs {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ) :
    Fin nm ⊕ Fin nv ⊕ Fin ne → ℝ
  | .inl _ => 0
  | .inr (.inl r) => net.vMax r
  | .inr (.inr k) => g k

/-- Defining equality for `fbaSlackRhs`. -/
theorem fbaSlackRhs_def {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ) :
    fbaSlackRhs net g = Sum.elim (fun _ ↦ 0) (Sum.elim net.vMax g) := by
  ext row
  rcases row with i | r | k <;> rfl

/-- Evaluation of `fbaSlackRhs` on stoichiometric rows. -/
@[simp, grind =]
theorem fbaSlackRhs_inl {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (i : Fin nm) : fbaSlackRhs net g (.inl i) = 0 := rfl

/-- Evaluation of `fbaSlackRhs` on upper-bound slack rows. -/
@[simp, grind =]
theorem fbaSlackRhs_inr_inl {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (r : Fin nv) : fbaSlackRhs net g (.inr (.inl r)) = net.vMax r := rfl

/-- Evaluation of `fbaSlackRhs` on manipulatable-flux rows. -/
@[simp, grind =]
theorem fbaSlackRhs_inr_inr {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (k : Fin ne) : fbaSlackRhs net g (.inr (.inr k)) = g k := rfl

/-- Cost vector `Fin.append (-c) 0` for writing `max {c ⬝ᵥ v}` in standard-form minimization
`min {(-c) ⬝ᵥ v + 0 ⬝ᵥ s}`. -/
@[expose]
def fbaSlackCost {nv : ℕ} (c : Fin nv → ℝ) : Fin (nv + nv) → ℝ :=
  Fin.append (-c) 0

/-- Defining equality for `fbaSlackCost`. -/
theorem fbaSlackCost_def {nv : ℕ} (c : Fin nv → ℝ) :
    fbaSlackCost c = Fin.append (-c) 0 := rfl

/-- Flux coordinate of `fbaSlackCost`. -/
@[simp, grind =]
theorem fbaSlackCost_castAdd {nv : ℕ} (c : Fin nv → ℝ) (j : Fin nv) :
    fbaSlackCost c (Fin.castAdd nv j) = -c j :=
  Fin.append_left (-c) 0 j

/-- Slack coordinate of `fbaSlackCost`. -/
@[simp, grind =]
theorem fbaSlackCost_natAdd {nv : ℕ} (c : Fin nv → ℝ) (j : Fin nv) :
    fbaSlackCost c (j.addNat nv) = 0 := by
  rw [← Fin.natAdd_eq_addNat, fbaSlackCost_def]
  exact Fin.append_right (-c) 0 j

private lemma append_split {nv : ℕ} (z : Fin (nv + nv) → ℝ) :
    Fin.append (fun j ↦ z (Fin.castAdd nv j)) (fun j ↦ z (Fin.natAdd nv j)) = z := by
  ext col
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) col
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private lemma sum_ite_val {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℝ) :
    (∑ x : ι, if a = x then f x else 0) = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [hx.symm]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma fbaSlackMatrix_mulVec_inl {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (v s : Fin nv → ℝ) (i : Fin nm) :
    (fbaSlackMatrix net *ᵥ Fin.append v s) (.inl i) = (net.S *ᵥ v) i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp only [fbaSlackMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
    Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

private lemma fbaSlackMatrix_mulVec_inr_inl {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (v s : Fin nv → ℝ) (r : Fin nv) :
    (fbaSlackMatrix net *ᵥ Fin.append v s) (.inr (.inl r)) = v r + s r := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp only [fbaSlackMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
    Fin.append_left, Fin.append_right, ite_mul, one_mul, zero_mul]
  rw [sum_ite_val, sum_ite_val]

private lemma fbaSlackMatrix_mulVec_inr_inr {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (v s : Fin nv → ℝ) (k : Fin ne) :
    (fbaSlackMatrix net *ᵥ Fin.append v s) (.inr (.inr k)) = net.vMan v k := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp only [fbaSlackMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
    Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero,
    ite_mul, one_mul]
  rw [sum_ite_val, FBANetwork.vMan_apply]

private lemma fbaSlackCost_dotProduct_append {nv : ℕ} (c v s : Fin nv → ℝ) :
    fbaSlackCost c ⬝ᵥ Fin.append v s = -(c ⬝ᵥ v) := by
  rw [fbaSlackCost_def, dotProduct, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
  rfl

/-- Standard-form LP equivalence for nonnegative-flux FBA networks (`net.vMin = 0`): `v` admits
a feasible enzyme vector `e` at grid point `g` if and only if there exists a nonnegative slack
vector `s : Fin nv → ℝ` such that `Fin.append v s` is primal feasible for
`(fbaSlackMatrix net, fbaSlackRhs net g)`. -/
theorem isFBAFeasible_iff_exists_isPrimalFeasible {nm nv ne nz : ℕ}
    {net : FBANetwork nm nv ne nz} {g : Fin ne → ℝ} {v : Fin nv → ℝ}
    (hvMin : net.vMin = 0) :
    (∃ e, net.IsFBAFeasible g v e) ↔
      ∃ s : Fin nv → ℝ,
        LinearProgramming.IsPrimalFeasible (fbaSlackMatrix net) (fbaSlackRhs net g)
          (Fin.append v s) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, hfeas⟩
    rw [FBANetwork.isFBAFeasible_iff] at hfeas
    rcases hfeas with ⟨hS, hbounds, hvMan, _⟩
    refine ⟨fun r ↦ net.vMax r - v r, ?_, ?_⟩
    · ext row
      rcases row with i | r | k
      · rw [fbaSlackMatrix_mulVec_inl, fbaSlackRhs_inl, congrFun hS i, Pi.zero_apply]
      · rw [fbaSlackMatrix_mulVec_inr_inl, fbaSlackRhs_inr_inl, add_sub_cancel]
      · rw [fbaSlackMatrix_mulVec_inr_inr, fbaSlackRhs_inr_inr, congrFun hvMan k]
    · intro col
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) col
      · rw [Fin.append_left]
        have h0 := (hbounds j).1
        rw [hvMin] at h0
        exact h0
      · rw [Fin.append_right]
        exact sub_nonneg.2 (hbounds j).2
  · rintro ⟨s, hPrimal⟩
    have hEq := hPrimal.mulVec_eq
    have hnn := hPrimal.nonneg
    refine ⟨enzymeCapacity g net.kCat, (FBANetwork.isFBAFeasible_iff net g v _).2 ⟨?_, ?_, ?_, rfl⟩⟩
    · ext i
      have hi := congrFun hEq (.inl i)
      rw [fbaSlackMatrix_mulVec_inl, fbaSlackRhs_inl] at hi
      exact hi
    · intro r
      have hr := congrFun hEq (.inr (.inl r))
      rw [fbaSlackMatrix_mulVec_inr_inl, fbaSlackRhs_inr_inl] at hr
      have hv0 : 0 ≤ v r := by
        have h := hnn (Fin.castAdd nv r)
        rw [Fin.append_left] at h
        exact h
      have hs0 : 0 ≤ s r := by
        have h := hnn (Fin.natAdd nv r)
        rw [Fin.append_right] at h
        exact h
      refine ⟨?_, ?_⟩
      · rw [hvMin]; exact hv0
      · linarith
    · ext k
      have hk := congrFun hEq (.inr (.inr k))
      rw [fbaSlackMatrix_mulVec_inr_inr, fbaSlackRhs_inr_inr] at hk
      exact hk

/-- Attainment of FBA optimality via LP strong duality: for any nonnegative-flux FBA network
(`net.vMin = 0`) with linear objective `net.obj v e = c ⬝ᵥ v`, every feasible grid point `g`
admits an optimal FBA solution `(v*, e*)`. -/
theorem exists_isFBAOptimal_of_feasible {nm nv ne nz : ℕ}
    {net : FBANetwork nm nv ne nz} {g : Fin ne → ℝ} {c : Fin nv → ℝ}
    (hvMin : net.vMin = 0) (hobj : net.obj = fun v _ ↦ c ⬝ᵥ v)
    (hfeas : ∃ v e, net.IsFBAFeasible g v e) :
    ∃ vStar eStar, net.IsFBAOptimal g vStar eStar := by
  obtain ⟨v₀, e₀, hfeas₀⟩ := hfeas
  obtain ⟨s₀, hs₀⟩ := (isFBAFeasible_iff_exists_isPrimalFeasible hvMin).1 ⟨e₀, hfeas₀⟩
  have hP : ∃ z, LinearProgramming.IsPrimalFeasible (fbaSlackMatrix net) (fbaSlackRhs net g) z :=
    ⟨Fin.append v₀ s₀, hs₀⟩
  have hbound : ∀ z,
      LinearProgramming.IsPrimalFeasible (fbaSlackMatrix net) (fbaSlackRhs net g) z →
      -(∑ j : Fin nv, |c j| * net.vMax j) ≤ fbaSlackCost c ⬝ᵥ z := by
    intro z hz
    let v : Fin nv → ℝ := fun j ↦ z (Fin.castAdd nv j)
    let s : Fin nv → ℝ := fun j ↦ z (Fin.natAdd nv j)
    have hz_eq : Fin.append v s = z := append_split z
    rw [← hz_eq, fbaSlackCost_dotProduct_append, neg_le_neg_iff]
    have hEq := hz.mulVec_eq
    have hnn := hz.nonneg
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hv0 : 0 ≤ v j := hnn (Fin.castAdd nv j)
    have hs0 : 0 ≤ s j := hnn (Fin.natAdd nv j)
    have hr := congrFun hEq (.inr (.inl j))
    rw [← hz_eq, fbaSlackMatrix_mulVec_inr_inl, fbaSlackRhs_inr_inl] at hr
    have hv_le : v j ≤ net.vMax j := by linarith
    calc c j * v j
        ≤ |c j| * v j := mul_le_mul_of_nonneg_right (le_abs_self _) hv0
      _ ≤ |c j| * net.vMax j := mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
  obtain ⟨y₀, hy₀, -⟩ :=
    LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hP hbound
  obtain ⟨zStar, _, hzStar, _, _⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP ⟨y₀, hy₀⟩
  let vStar : Fin nv → ℝ := fun j ↦ zStar (Fin.castAdd nv j)
  let sStar : Fin nv → ℝ := fun j ↦ zStar (Fin.natAdd nv j)
  have hzStar_eq : Fin.append vStar sStar = zStar := append_split zStar
  obtain ⟨eStar, heStar⟩ := (isFBAFeasible_iff_exists_isPrimalFeasible hvMin).2
    ⟨sStar, hzStar_eq.symm ▸ hzStar.isPrimalFeasible⟩
  refine ⟨vStar, eStar, (FBANetwork.isFBAOptimal_iff net g vStar eStar).2 ⟨heStar, ?_⟩⟩
  intro v' e' hfeas'
  obtain ⟨s', hs'⟩ := (isFBAFeasible_iff_exists_isPrimalFeasible hvMin).1 ⟨e', hfeas'⟩
  have hle := hzStar.le_dotProduct hs'
  rw [← hzStar_eq, fbaSlackCost_dotProduct_append, fbaSlackCost_dotProduct_append,
    neg_le_neg_iff] at hle
  rw [hobj]
  exact hle

/-- Parametric bilevel program `Optimization.Bilevel.ParamProgram` whose upper-level decision is
the manipulatable flux vector `g ∈ G ⊆ ℝ^{ne}` and whose lower-level program is the linear FBA
problem `max {c ⬝ᵥ v | S v = 0, vMin ≤ v ≤ vMax, vMan v = g}` written in minimization form
`min {-c ⬝ᵥ v | ...}`. -/
@[expose]
def fbaBilevelParamProgram {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) :
    Optimization.Bilevel.ParamProgram
      (Fin ne → ℝ) (Fin nv → ℝ) (Fin nv ⊕ Fin nv) (Fin nm ⊕ Fin ne) where
  upperSet := G
  obj v := -(c ⬝ᵥ v)
  ineqCon j v :=
    match j with
    | .inl r => net.vMin r - v r
    | .inr r => v r - net.vMax r
  eqCon g i v :=
    match i with
    | .inl m => (net.S *ᵥ v) m
    | .inr k => net.vMan v k - g k

/-- Upper-level feasible set projection of `fbaBilevelParamProgram`. -/
@[simp, grind =]
theorem fbaBilevelParamProgram_upperSet {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) :
    (fbaBilevelParamProgram net c G).upperSet = G := rfl

/-- Lower-level objective projection of `fbaBilevelParamProgram`. -/
@[simp, grind =]
theorem fbaBilevelParamProgram_obj {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) (v : Fin nv → ℝ) :
    (fbaBilevelParamProgram net c G).obj v = -(c ⬝ᵥ v) := rfl

/-- Lower-bound inequality constraint projection of `fbaBilevelParamProgram`. -/
@[simp, grind =]
theorem fbaBilevelParamProgram_ineqCon_inl {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) (r : Fin nv) (v : Fin nv → ℝ) :
    (fbaBilevelParamProgram net c G).ineqCon (.inl r) v = net.vMin r - v r := rfl

/-- Upper-bound inequality constraint projection of `fbaBilevelParamProgram`. -/
@[simp, grind =]
theorem fbaBilevelParamProgram_ineqCon_inr {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) (r : Fin nv) (v : Fin nv → ℝ) :
    (fbaBilevelParamProgram net c G).ineqCon (.inr r) v = v r - net.vMax r := rfl

/-- Stoichiometric equality constraint projection of `fbaBilevelParamProgram`. -/
@[simp, grind =]
theorem fbaBilevelParamProgram_eqCon_inl {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) (g : Fin ne → ℝ) (m : Fin nm) (v : Fin nv → ℝ) :
    (fbaBilevelParamProgram net c G).eqCon g (.inl m) v = (net.S *ᵥ v) m := rfl

/-- Manipulatable flux equality constraint projection of `fbaBilevelParamProgram`. -/
@[simp, grind =]
theorem fbaBilevelParamProgram_eqCon_inr {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) (g : Fin ne → ℝ) (k : Fin ne) (v : Fin nv → ℝ) :
    (fbaBilevelParamProgram net c G).eqCon g (.inr k) v = net.vMan v k - g k := rfl

/-- Follower feasibility in `fbaBilevelParamProgram` coincides with FBA feasibility with
eliminated enzyme vector `enzymeCapacity g net.kCat`. -/
theorem fbaBilevelParamProgram_isFollowerFeasible_iff {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz) (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ))
    (g : Fin ne → ℝ) (v : Fin nv → ℝ) :
    (fbaBilevelParamProgram net c G).IsFollowerFeasible g v ↔
      net.IsFBAFeasible g v (enzymeCapacity g net.kCat) := by
  rw [Optimization.Bilevel.ParamProgram.isFollowerFeasible_iff, FBANetwork.isFBAFeasible_iff]
  simp only [Sum.forall, fbaBilevelParamProgram_eqCon_inl, fbaBilevelParamProgram_eqCon_inr,
    fbaBilevelParamProgram_ineqCon_inl, fbaBilevelParamProgram_ineqCon_inr, sub_eq_zero,
    sub_nonpos, and_true]
  refine ⟨fun ⟨⟨hS, hman⟩, hmin, hmax⟩ ↦ ⟨funext hS, fun r ↦ ⟨hmin r, hmax r⟩, funext hman⟩,
    fun ⟨hS, hb, hman⟩ ↦ ⟨⟨fun m ↦ congrFun hS m, fun k ↦ congrFun hman k⟩,
      fun r ↦ (hb r).1, fun r ↦ (hb r).2⟩⟩

/-- Optimal follower response in `fbaBilevelParamProgram` coincides with FBA optimality when
`net.obj v e = c ⬝ᵥ v`. -/
theorem fbaBilevelParamProgram_mem_followerResponse_iff {nm nv ne nz : ℕ}
    {net : FBANetwork nm nv ne nz} {c : Fin nv → ℝ} (G : Set (Fin ne → ℝ))
    (hobj : net.obj = fun v _ ↦ c ⬝ᵥ v) (g : Fin ne → ℝ) (v : Fin nv → ℝ) :
    v ∈ (fbaBilevelParamProgram net c G).followerResponse g ↔
      net.IsFBAOptimal g v (enzymeCapacity g net.kCat) := by
  rw [Optimization.Bilevel.ParamProgram.mem_followerResponse_iff,
    FBANetwork.isFBAOptimal_iff, fbaBilevelParamProgram_isFollowerFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v' e' hfeas' ↦ ?_, fun h v' hfeas' ↦ ?_⟩
  · have he' : e' = enzymeCapacity g net.kCat :=
      ((FBANetwork.isFBAFeasible_iff net g v' e').1 hfeas').2.2.2
    subst he'
    have hle := h v' ((fbaBilevelParamProgram_isFollowerFeasible_iff net c G g v').2 hfeas')
    rw [fbaBilevelParamProgram_obj, fbaBilevelParamProgram_obj, neg_le_neg_iff] at hle
    rw [hobj]
    exact hle
  · have hle := h v' (enzymeCapacity g net.kCat)
      ((fbaBilevelParamProgram_isFollowerFeasible_iff net c G g v').1 hfeas')
    rw [hobj] at hle
    rw [fbaBilevelParamProgram_obj, fbaBilevelParamProgram_obj, neg_le_neg_iff]
    exact hle

private lemma fbaBilevelParamProgram_strongDual_of_response_nonempty {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz) (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ))
    {g : Fin ne → ℝ} (hg : g ∈ G)
    (hresp : ((fbaBilevelParamProgram net c G).followerResponse g).Nonempty) :
    g ∈ (fbaBilevelParamProgram net c G).strongDualSet := by
  let P := fbaBilevelParamProgram net c G
  obtain ⟨vStar, hvStar⟩ := hresp
  let A : Matrix ((Fin nm ⊕ Fin nm) ⊕ (Fin ne ⊕ Fin ne) ⊕ (Fin nv ⊕ Fin nv)) (Fin nv) ℝ :=
    Matrix.of fun row r ↦
      match row with
      | .inl (.inl i) => net.S i r
      | .inl (.inr i) => -net.S i r
      | .inr (.inl (.inl k)) => if net.manIdx k = r then 1 else 0
      | .inr (.inl (.inr k)) => if net.manIdx k = r then -1 else 0
      | .inr (.inr (.inl r')) => if r' = r then 1 else 0
      | .inr (.inr (.inr r')) => if r' = r then -1 else 0
  let b : (Fin nm ⊕ Fin nm) ⊕ (Fin ne ⊕ Fin ne) ⊕ (Fin nv ⊕ Fin nv) → ℝ := fun row ↦
    match row with
    | .inl (.inl _) => 0
    | .inl (.inr _) => 0
    | .inr (.inl (.inl k)) => g k
    | .inr (.inl (.inr k)) => -g k
    | .inr (.inr (.inl r)) => net.vMin r
    | .inr (.inr (.inr r)) => -net.vMax r
  have hFeasIff : ∀ v : Fin nv → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b v ↔ P.IsFollowerFeasible g v := by
    intro v
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
      Optimization.Bilevel.ParamProgram.isFollowerFeasible_iff]
    simp only [P, fbaBilevelParamProgram_eqCon_inl, fbaBilevelParamProgram_eqCon_inr,
      fbaBilevelParamProgram_ineqCon_inl, fbaBilevelParamProgram_ineqCon_inr, sub_eq_zero,
      sub_nonpos, Sum.forall, A, b, Matrix.mulVec, dotProduct, Matrix.of_apply,
      neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, FBANetwork.vMan_apply]
    simp_rw [sum_ite_val]
    refine ⟨fun ⟨⟨hS1, hS2⟩, ⟨hm1, hm2⟩, hb1, hb2⟩ ↦
        ⟨⟨fun i ↦ le_antisymm (neg_le_neg_iff.1 (by simpa using hS2 i)) (hS1 i),
          fun k ↦ le_antisymm (neg_le_neg_iff.1 (by simpa using hm2 k)) (hm1 k)⟩,
        hb1, fun r ↦ neg_le_neg_iff.1 (hb2 r)⟩,
      fun ⟨⟨hS, hm⟩, hb1, hb2⟩ ↦
        ⟨⟨fun i ↦ (hS i).ge, fun i ↦ by simpa using neg_le_neg (hS i).le⟩,
        ⟨fun k ↦ (hm k).ge, fun k ↦ by simpa using neg_le_neg (hm k).le⟩,
        hb1, fun r ↦ neg_le_neg (hb2 r)⟩⟩
  have hvStarOpt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal A b (-c) vStar := by
    rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff]
    refine ⟨(hFeasIff vStar).2 hvStar.1, fun v' hv' ↦ ?_⟩
    have hle := hvStar.2 v' ((hFeasIff v').1 hv')
    simpa [P, neg_dotProduct] using hle
  obtain ⟨y, hyDual, hby⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
      hvStarOpt
  let u : Fin nv ⊕ Fin nv → ℝ :=
    Sum.elim (fun r ↦ y (.inr (.inr (.inl r)))) (fun r ↦ y (.inr (.inr (.inr r))))
  let w : Fin nm ⊕ Fin ne → ℝ :=
    Sum.elim (fun i ↦ y (.inl (.inr i)) - y (.inl (.inl i)))
      (fun k ↦ y (.inr (.inl (.inr k))) - y (.inr (.inl (.inl k))))
  have hu_nn : ∀ j, 0 ≤ u j := by
    rintro (r | r)
    · exact hyDual.nonneg (.inr (.inr (.inl r)))
    · exact hyDual.nonneg (.inr (.inr (.inr r)))
  have hL_const : ∀ v : Fin nv → ℝ, P.lagrangian g v u w = -(c ⬝ᵥ vStar) := by
    intro v
    have hATy := hyDual.transpose_mulVec_eq
    have hc_dot : -(c ⬝ᵥ v) = (Aᵀ *ᵥ y) ⬝ᵥ v := by
      rw [hATy, neg_dotProduct]
    have hATyv : (Aᵀ *ᵥ y) ⬝ᵥ v =
        -(∑ i : Fin nm, w (.inl i) * (net.S *ᵥ v) i) -
        (∑ k : Fin ne, w (.inr k) * net.vMan v k) +
        (∑ r : Fin nv, u (.inl r) * v r) -
        (∑ r : Fin nv, u (.inr r) * v r) := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, A, Matrix.mulVec, Matrix.of_apply,
        neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib,
        FBANetwork.vMan_apply, u, w, Sum.elim_inl, Sum.elim_inr]
      simp_rw [sum_ite_val, mul_neg, Finset.sum_neg_distrib]
      have hS_swap : (∑ i : Fin nm, y (.inl (.inl i)) * ∑ r : Fin nv, net.S i r * v r) -
          (∑ i : Fin nm, y (.inl (.inr i)) * ∑ r : Fin nv, net.S i r * v r) =
          -(∑ i : Fin nm, (y (.inl (.inr i)) - y (.inl (.inl i))) *
            ∑ r : Fin nv, net.S i r * v r) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hm_swap : (∑ k : Fin ne, y (.inr (.inl (.inl k))) * v (net.manIdx k)) -
          (∑ k : Fin ne, y (.inr (.inl (.inr k))) * v (net.manIdx k)) =
          -(∑ k : Fin ne, (y (.inr (.inl (.inr k))) - y (.inr (.inl (.inl k)))) *
            v (net.manIdx k)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      linarith
    have hby_eq : b ⬝ᵥ y =
        (∑ r : Fin nv, u (.inl r) * net.vMin r) -
        (∑ r : Fin nv, u (.inr r) * net.vMax r) -
        (∑ k : Fin ne, w (.inr k) * g k) := by
      simp only [dotProduct, Fintype.sum_sum_type, b, zero_mul, Finset.sum_const_zero, zero_add,
        neg_mul, Finset.sum_neg_distrib, u, w, Sum.elim_inl, Sum.elim_inr]
      have hk_eq : (∑ k : Fin ne, g k * y (.inr (.inl (.inl k)))) +
          -(∑ k : Fin ne, g k * y (.inr (.inl (.inr k)))) =
          -(∑ k : Fin ne, (y (.inr (.inl (.inr k))) - y (.inr (.inl (.inl k)))) * g k) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hr1 : ∑ r : Fin nv, net.vMin r * y (.inr (.inr (.inl r))) =
          ∑ r : Fin nv, y (.inr (.inr (.inl r))) * net.vMin r :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hr2 : ∑ r : Fin nv, net.vMax r * y (.inr (.inr (.inr r))) =
          ∑ r : Fin nv, y (.inr (.inr (.inr r))) * net.vMax r :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hIneq_sum : (∑ j : Fin nv ⊕ Fin nv, u j * P.ineqCon j v) =
        ((∑ r : Fin nv, u (.inl r) * net.vMin r) - ∑ r : Fin nv, u (.inl r) * v r) +
        ((∑ r : Fin nv, u (.inr r) * v r) - ∑ r : Fin nv, u (.inr r) * net.vMax r) := by
      simp only [P, Fintype.sum_sum_type, fbaBilevelParamProgram_ineqCon_inl,
        fbaBilevelParamProgram_ineqCon_inr, mul_sub, Finset.sum_sub_distrib]
    have hEq_sum : (∑ i : Fin nm ⊕ Fin ne, w i * P.eqCon g i v) =
        (∑ i : Fin nm, w (.inl i) * (net.S *ᵥ v) i) +
        ((∑ k : Fin ne, w (.inr k) * net.vMan v k) - ∑ k : Fin ne, w (.inr k) * g k) := by
      simp only [P, Fintype.sum_sum_type, fbaBilevelParamProgram_eqCon_inl,
        fbaBilevelParamProgram_eqCon_inr, mul_sub, Finset.sum_sub_distrib]
    rw [Optimization.Bilevel.ParamProgram.lagrangian_apply, fbaBilevelParamProgram_obj,
      hc_dot, hATyv, hIneq_sum, hEq_sum]
    have hneg_c : (-c) ⬝ᵥ vStar = -(c ⬝ᵥ vStar) := neg_dotProduct c vStar
    linarith
  have hdual_eq : P.dualFun g u w = (-(c ⬝ᵥ vStar) : EReal) := by
    rw [Optimization.Bilevel.ParamProgram.dualFun_def]
    have hrange : (Set.range fun z : Fin nv → ℝ ↦ (P.lagrangian g z u w : EReal)) =
        {(-(c ⬝ᵥ vStar) : EReal)} := by
      ext r
      simp only [Set.mem_range, Set.mem_singleton_iff, hL_const]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [hrange, sInf_singleton]
  have hopt_eq : (-(c ⬝ᵥ vStar) : EReal) = P.followerOptVal g :=
    ((P.mem_followerResponse_iff_followerOptVal_eq).1 hvStar).2
  exact ⟨hg, u, w, hu_nn, hdual_eq.trans hopt_eq⟩

/-- **Bilevel strong-duality certification**: for `fbaBilevelParamProgram net c G`, every upper
decision `g ∈ G` with a nonempty optimal FBA response admits zero-gap Lagrangian multipliers, so
`certifiableSet = bilevelFeasibleSet`. -/
theorem fbaBilevelParamProgram_certifiableSet_eq_bilevelFeasibleSet {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz) (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) :
    (fbaBilevelParamProgram net c G).certifiableSet =
      (fbaBilevelParamProgram net c G).bilevelFeasibleSet :=
  (fbaBilevelParamProgram net c G).certifiableSet_eq_bilevelFeasibleSet_iff.2 fun _ hg hresp ↦
    fbaBilevelParamProgram_strongDual_of_response_nonempty net c G hg hresp

private lemma fbaBilevelParamProgram_regularity {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz) (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) :
    ConvexOn ℝ Set.univ (fbaBilevelParamProgram net c G).obj ∧
    Differentiable ℝ (fbaBilevelParamProgram net c G).obj ∧
    (∀ j, ConvexOn ℝ Set.univ ((fbaBilevelParamProgram net c G).ineqCon j)) ∧
    (∀ j, Differentiable ℝ ((fbaBilevelParamProgram net c G).ineqCon j)) ∧
    (∀ g i, ∃ (L : (Fin nv → ℝ) →L[ℝ] ℝ) (d : ℝ),
      (fbaBilevelParamProgram net c G).eqCon g i = fun v ↦ L v + d) := by
  let pr : Fin nv → (Fin nv → ℝ) →L[ℝ] ℝ := fun r ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nv ↦ ℝ) r
  let Lobj : (Fin nv → ℝ) →L[ℝ] ℝ := ∑ r : Fin nv, (-c r) • pr r
  have hobj_eq : (fbaBilevelParamProgram net c G).obj = fun v ↦ Lobj v := by
    ext v
    simp [Lobj, pr, dotProduct]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hobj_eq]
    exact Lobj.toLinearMap.convexOn convex_univ
  · rw [hobj_eq]
    exact Lobj.differentiable
  · rintro (r | r)
    · have heq : (fbaBilevelParamProgram net c G).ineqCon (.inl r) =
          fun v ↦ (-pr r) v + net.vMin r := by
        ext v; simp [pr, sub_eq_add_neg, add_comm]
      rw [heq]
      exact (-pr r).toLinearMap.convexOn convex_univ |>.add (convexOn_const _ convex_univ)
    · have heq : (fbaBilevelParamProgram net c G).ineqCon (.inr r) =
          fun v ↦ (pr r) v + (-net.vMax r) := by
        ext v; simp [pr, sub_eq_add_neg]
      rw [heq]
      exact (pr r).toLinearMap.convexOn convex_univ |>.add (convexOn_const _ convex_univ)
  · rintro (r | r)
    · have heq : (fbaBilevelParamProgram net c G).ineqCon (.inl r) =
          fun v ↦ (-pr r) v + net.vMin r := by
        ext v; simp [pr, sub_eq_add_neg, add_comm]
      rw [heq]
      exact (-pr r).differentiable.add_const (net.vMin r)
    · have heq : (fbaBilevelParamProgram net c G).ineqCon (.inr r) =
          fun v ↦ (pr r) v + (-net.vMax r) := by
        ext v; simp [pr, sub_eq_add_neg]
      rw [heq]
      exact (pr r).differentiable.add_const (-net.vMax r)
  · rintro g (m | k)
    · refine ⟨∑ j : Fin nv, net.S m j • pr j, 0, ?_⟩
      ext v
      simp [pr, Matrix.mulVec, dotProduct]
    · refine ⟨pr (net.manIdx k), -g k, ?_⟩
      ext v
      simp [pr, FBANetwork.vMan_apply, sub_eq_add_neg]

/-- **Single-level KKT/MPCC reformulation equivalence**: replacing the inner linear FBA
optimization with its KKT conditions yields an exact single-level MPCC projection
`mpccProj = bilevelFeasibleSet`. -/
theorem fbaBilevelParamProgram_mpccProj_eq_bilevelFeasibleSet {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz) (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) :
    (fbaBilevelParamProgram net c G).mpccProj =
      (fbaBilevelParamProgram net c G).bilevelFeasibleSet := by
  obtain ⟨hQc, hQd, hGc, hGd, hHa⟩ := fbaBilevelParamProgram_regularity net c G
  rw [(fbaBilevelParamProgram net c G).mpccProj_eq_certifiableSet hQc hQd hGc hGd hHa,
    fbaBilevelParamProgram_certifiableSet_eq_bilevelFeasibleSet net c G]

/-- Exact single-level Wolfe, Mond–Weir, and Lagrangian dual-reformulation equivalences for the
parametric linear FBA bilevel program: `wdpProj`, `mdpProj`, `emdpProj`, and `ldrProj` all
coincide with `bilevelFeasibleSet`. -/
theorem fbaBilevelParamProgram_dualReformulations_eq_bilevelFeasibleSet {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz) (c : Fin nv → ℝ) (G : Set (Fin ne → ℝ)) :
    (fbaBilevelParamProgram net c G).wdpProj =
        (fbaBilevelParamProgram net c G).bilevelFeasibleSet ∧
      (fbaBilevelParamProgram net c G).mdpProj =
        (fbaBilevelParamProgram net c G).bilevelFeasibleSet ∧
      (fbaBilevelParamProgram net c G).emdpProj =
        (fbaBilevelParamProgram net c G).bilevelFeasibleSet ∧
      (fbaBilevelParamProgram net c G).ldrProj =
        (fbaBilevelParamProgram net c G).bilevelFeasibleSet := by
  obtain ⟨hQc, hQd, hGc, hGd, hHa⟩ := fbaBilevelParamProgram_regularity net c G
  have hcert := fbaBilevelParamProgram_certifiableSet_eq_bilevelFeasibleSet net c G
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(fbaBilevelParamProgram net c G).wdpProj_eq_certifiableSet hQc hQd hGc hGd hHa, hcert]
  · rw [(fbaBilevelParamProgram net c G).mdpProj_eq_certifiableSet hQc hQd hGc hGd hHa, hcert]
  · rw [(fbaBilevelParamProgram net c G).emdpProj_eq_certifiableSet hQc hQd hGc hGd hHa, hcert]
  · rw [(fbaBilevelParamProgram net c G).ldrProj_eq_certifiableSet hQd hGd hHa, hcert]

/-- When every upper decision `g ∈ G` of a nonnegative-flux linear FBA network is feasible, every
`g ∈ G` admits a strong-duality certificate (`strongDualSet = G`). -/
theorem fbaBilevelParamProgram_strongDualSet_eq_upperSet {nm nv ne nz : ℕ}
    {net : FBANetwork nm nv ne nz} {c : Fin nv → ℝ} (G : Set (Fin ne → ℝ))
    (hvMin : net.vMin = 0) (hobj : net.obj = fun v _ ↦ c ⬝ᵥ v)
    (hfeas : ∀ g ∈ G, ∃ v e, net.IsFBAFeasible g v e) :
    (fbaBilevelParamProgram net c G).strongDualSet = G := by
  have hne : ∀ g ∈ (fbaBilevelParamProgram net c G).upperSet,
      ((fbaBilevelParamProgram net c G).followerResponse g).Nonempty := by
    intro g hg
    obtain ⟨vStar, eStar, hopt⟩ := exists_isFBAOptimal_of_feasible hvMin hobj (hfeas g hg)
    have heStar : eStar = enzymeCapacity g net.kCat :=
      ((FBANetwork.isFBAFeasible_iff net g vStar eStar).1
        (isFBAOptimal_imp_isFBAFeasible hopt)).2.2.2
    exact ⟨vStar, (fbaBilevelParamProgram_mem_followerResponse_iff G hobj g vStar).2
      (heStar ▸ hopt)⟩
  change (fbaBilevelParamProgram net c G).strongDualSet =
    (fbaBilevelParamProgram net c G).upperSet
  rw [← (fbaBilevelParamProgram net c G).certifiableSet_eq_bilevelFeasibleSet_iff_strongDualSet hne]
  exact fbaBilevelParamProgram_certifiableSet_eq_bilevelFeasibleSet net c G

/-- Parametric FBA optimal value `fbaOptVal net g` at grid parameter `g`. -/
@[expose]
noncomputable def fbaOptVal {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (g : Fin ne → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v, net.IsFBAFeasible g v (enzymeCapacity g net.kCat) ∧
    net.obj v (enzymeCapacity g net.kCat) = r}

/-- Defining equality for `fbaOptVal`. -/
theorem fbaOptVal_def {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ) :
    fbaOptVal net g =
      sSup {r : ℝ | ∃ v, net.IsFBAFeasible g v (enzymeCapacity g net.kCat) ∧
        net.obj v (enzymeCapacity g net.kCat) = r} := rfl

/-- Any FBA-feasible `(v, e)` has objective value bounded above by `fbaOptVal net g` whenever
the feasible objective image is bounded above. -/
theorem le_fbaOptVal_of_isFBAFeasible {nm nv ne nz : ℕ} {net : FBANetwork nm nv ne nz}
    {g : Fin ne → ℝ} {v : Fin nv → ℝ} {e : Fin ne → ℝ}
    (hfeas : net.IsFBAFeasible g v e)
    (hbdd : BddAbove {r : ℝ | ∃ v', net.IsFBAFeasible g v' (enzymeCapacity g net.kCat) ∧
      net.obj v' (enzymeCapacity g net.kCat) = r}) :
    net.obj v e ≤ fbaOptVal net g := by
  have he : e = enzymeCapacity g net.kCat :=
    ((FBANetwork.isFBAFeasible_iff net g v e).1 hfeas).2.2.2
  subst he
  exact le_csSup hbdd ⟨v, hfeas, rfl⟩

/-- Any FBA-optimal solution `(v, e)` attains `fbaOptVal net g`. -/
theorem IsFBAOptimal.obj_eq_fbaOptVal {nm nv ne nz : ℕ} {net : FBANetwork nm nv ne nz}
    {g : Fin ne → ℝ} {v : Fin nv → ℝ} {e : Fin ne → ℝ}
    (hopt : net.IsFBAOptimal g v e) :
    net.obj v e = fbaOptVal net g := by
  rw [FBANetwork.isFBAOptimal_iff] at hopt
  have he : e = enzymeCapacity g net.kCat :=
    ((FBANetwork.isFBAFeasible_iff net g v e).1 hopt.1).2.2.2
  subst he
  refine IsGreatest.csSup_eq ?_ |>.symm
  refine ⟨⟨v, hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨v', hv', rfl⟩
  exact hopt.2 v' (enzymeCapacity g net.kCat) hv'

private lemma isFBAFeasible_comb {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    {g₁ g₂ : Fin ne → ℝ} {v₁ v₂ : Fin nv → ℝ}
    (h₁ : net.IsFBAFeasible g₁ v₁ (enzymeCapacity g₁ net.kCat))
    (h₂ : net.IsFBAFeasible g₂ v₂ (enzymeCapacity g₂ net.kCat))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    net.IsFBAFeasible (a • g₁ + b • g₂) (a • v₁ + b • v₂)
      (enzymeCapacity (a • g₁ + b • g₂) net.kCat) := by
  rw [FBANetwork.isFBAFeasible_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hS₁, hb₁, hm₁, _⟩
  rcases h₂ with ⟨hS₂, hb₂, hm₂, _⟩
  refine ⟨?_, fun r ↦ ⟨?_, ?_⟩, ?_, rfl⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hS₁, hS₂, smul_zero, smul_zero,
      add_zero]
  · calc net.vMin r
        = (a + b) * net.vMin r := by rw [hab, one_mul]
      _ = a * net.vMin r + b * net.vMin r := add_mul a b _
      _ ≤ a * v₁ r + b * v₂ r :=
          add_le_add (mul_le_mul_of_nonneg_left (hb₁ r).1 ha)
            (mul_le_mul_of_nonneg_left (hb₂ r).1 hb)
  · calc (a • v₁ + b • v₂) r
        = a * v₁ r + b * v₂ r := rfl
      _ ≤ a * net.vMax r + b * net.vMax r :=
          add_le_add (mul_le_mul_of_nonneg_left (hb₁ r).2 ha)
            (mul_le_mul_of_nonneg_left (hb₂ r).2 hb)
      _ = (a + b) * net.vMax r := (add_mul a b _).symm
      _ = net.vMax r := by rw [hab, one_mul]
  · ext i
    have hi₁ := congrFun hm₁ i
    have hi₂ := congrFun hm₂ i
    rw [FBANetwork.vMan_apply] at hi₁ hi₂ ⊢
    calc (a • v₁ + b • v₂) (net.manIdx i)
        = a * v₁ (net.manIdx i) + b * v₂ (net.manIdx i) := rfl
      _ = a * g₁ i + b * g₂ i := by rw [hi₁, hi₂]
      _ = (a • g₁ + b • g₂) i := rfl

/-- The set `{g : Fin ne → ℝ | ∃ v e, net.IsFBAFeasible g v e}` of FBA-feasible manipulatable flux
vectors is convex. -/
theorem convex_fbaFeasibleParamSet {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz) :
    Convex ℝ {g : Fin ne → ℝ | ∃ v e, net.IsFBAFeasible g v e} := by
  rintro g₁ ⟨v₁, e₁, h₁⟩ g₂ ⟨v₂, e₂, h₂⟩ a b ha hb hab
  have he₁ : e₁ = enzymeCapacity g₁ net.kCat :=
    ((FBANetwork.isFBAFeasible_iff net g₁ v₁ e₁).1 h₁).2.2.2
  have he₂ : e₂ = enzymeCapacity g₂ net.kCat :=
    ((FBANetwork.isFBAFeasible_iff net g₂ v₂ e₂).1 h₂).2.2.2
  exact ⟨a • v₁ + b • v₂, enzymeCapacity (a • g₁ + b • g₂) net.kCat,
    isFBAFeasible_comb net (he₁ ▸ h₁) (he₂ ▸ h₂) ha hb hab⟩

private lemma bddAbove_fbaObj_of_continuous {nm nv ne nz : ℕ} (net : FBANetwork nm nv ne nz)
    (g : Fin ne → ℝ)
    (hcont : Continuous (fun v : Fin nv → ℝ ↦ net.obj v (enzymeCapacity g net.kCat))) :
    BddAbove {r : ℝ | ∃ v, net.IsFBAFeasible g v (enzymeCapacity g net.kCat) ∧
      net.obj v (enzymeCapacity g net.kCat) = r} := by
  have hcomp : IsCompact (Set.pi Set.univ fun r : Fin nv ↦ Set.Icc (net.vMin r) (net.vMax r)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine (hcomp.image hcont).bddAbove.mono ?_
  rintro r ⟨v, hv, rfl⟩
  exact ⟨v, fun r' _ ↦ ((FBANetwork.isFBAFeasible_iff net g v _).1 hv).2.1 r', rfl⟩

private lemma add_mul_csSup_le_of_forall (S₁ S₂ : Set ℝ) {M : ℝ}
    (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, a * r₁ + b * r₂ ≤ M) :
    a * sSup S₁ + b * sSup S₂ ≤ M := by
  have h1 : ∀ r₂ ∈ S₂, a * sSup S₁ + b * r₂ ≤ M := by
    intro r₂ hr₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain ⟨r₁, hr₁⟩ := hne₁
      simpa using h r₁ hr₁ r₂ hr₂
    · have hle : sSup S₁ ≤ (M - b * r₂) / a :=
        csSup_le hne₁ fun r₁ hr₁ ↦ (le_div_iff₀ ha_pos).2 (by linarith [h r₁ hr₁ r₂ hr₂])
      linarith [(le_div_iff₀ ha_pos).1 hle]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain ⟨r₂, hr₂⟩ := hne₂
    simpa using h1 r₂ hr₂
  · have hle : sSup S₂ ≤ (M - a * sSup S₁) / b :=
      csSup_le hne₂ fun r₂ hr₂ ↦ (le_div_iff₀ hb_pos).2 (by linarith [h1 r₂ hr₂])
    linarith [(le_div_iff₀ hb_pos).1 hle]

/-- Concavity of the parametric FBA optimal value `fbaOptVal net` on feasible grid parameters when
the FBA objective depends only on fluxes and is concave on `Set.univ`. -/
theorem concaveOn_fbaOptVal_of_concaveOn_flux {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz)
    (hflux : ∀ v e₁ e₂, net.obj v e₁ = net.obj v e₂)
    (hconc : ConcaveOn ℝ Set.univ (fun v ↦ net.obj v 0)) :
    ConcaveOn ℝ {g : Fin ne → ℝ | ∃ v e, net.IsFBAFeasible g v e} (fbaOptVal net) := by
  refine ⟨convex_fbaFeasibleParamSet net, ?_⟩
  rintro g₁ ⟨v₁₀, e₁₀, h₁₀⟩ g₂ ⟨v₂₀, e₂₀, h₂₀⟩ a b ha hb hab
  have he₁₀ : e₁₀ = enzymeCapacity g₁ net.kCat :=
    ((FBANetwork.isFBAFeasible_iff net g₁ v₁₀ e₁₀).1 h₁₀).2.2.2
  have he₂₀ : e₂₀ = enzymeCapacity g₂ net.kCat :=
    ((FBANetwork.isFBAFeasible_iff net g₂ v₂₀ e₂₀).1 h₂₀).2.2.2
  have hcont0 : Continuous (fun v : Fin nv → ℝ ↦ net.obj v 0) := by
    simpa using (continuousOn_univ.1 (hconc.neg.continuousOn isOpen_univ)).neg
  have hcont : Continuous (fun v : Fin nv → ℝ ↦
      net.obj v (enzymeCapacity (a • g₁ + b • g₂) net.kCat)) := by
    simpa only [fun v ↦ hflux v (enzymeCapacity (a • g₁ + b • g₂) net.kCat) 0] using hcont0
  have hbdd := bddAbove_fbaObj_of_continuous net (a • g₁ + b • g₂) hcont
  rw [fbaOptVal_def, fbaOptVal_def, fbaOptVal_def]
  refine add_mul_csSup_le_of_forall
    {r : ℝ | ∃ v, net.IsFBAFeasible g₁ v (enzymeCapacity g₁ net.kCat) ∧
      net.obj v (enzymeCapacity g₁ net.kCat) = r}
    {r : ℝ | ∃ v, net.IsFBAFeasible g₂ v (enzymeCapacity g₂ net.kCat) ∧
      net.obj v (enzymeCapacity g₂ net.kCat) = r}
    ⟨net.obj v₁₀ (enzymeCapacity g₁ net.kCat), v₁₀, he₁₀ ▸ h₁₀, rfl⟩
    ⟨net.obj v₂₀ (enzymeCapacity g₂ net.kCat), v₂₀, he₂₀ ▸ h₂₀, rfl⟩ ha hb ?_
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
  have hcomb := isFBAFeasible_comb net hv₁ hv₂ ha hb hab
  have hconc_ineq := hconc.2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
  simp only [smul_eq_mul] at hconc_ineq
  have hobj1 : net.obj v₁ (enzymeCapacity g₁ net.kCat) = net.obj v₁ 0 := hflux v₁ _ 0
  have hobj2 : net.obj v₂ (enzymeCapacity g₂ net.kCat) = net.obj v₂ 0 := hflux v₂ _ 0
  have hobj12 : net.obj (a • v₁ + b • v₂) (enzymeCapacity (a • g₁ + b • g₂) net.kCat) =
      net.obj (a • v₁ + b • v₂) 0 := hflux _ _ 0
  rw [hobj1, hobj2]
  exact hconc_ineq.trans (hobj12 ▸ le_csSup hbdd ⟨a • v₁ + b • v₂, hcomb, rfl⟩)

/-- Concavity of `fbaOptVal net` on nonnegative feasible manipulatable fluxes when `net.obj` is
jointly concave in `(v, e)` and `0 ≤ net.kCat`. -/
theorem concaveOn_fbaOptVal_of_nonneg {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz) (hk : ∀ i, 0 ≤ net.kCat i)
    (hconc : ConcaveOn ℝ Set.univ (Function.uncurry net.obj)) :
    ConcaveOn ℝ {g : Fin ne → ℝ | (∃ v e, net.IsFBAFeasible g v e) ∧ ∀ i, 0 ≤ g i}
      (fbaOptVal net) := by
  have hconvNonneg : Convex ℝ {g : Fin ne → ℝ | ∀ i, 0 ≤ g i} :=
    fun _ h₁ _ h₂ a b ha hb _ i ↦ add_nonneg (mul_nonneg ha (h₁ i)) (mul_nonneg hb (h₂ i))
  have hconvSet : Convex ℝ {g : Fin ne → ℝ | (∃ v e, net.IsFBAFeasible g v e) ∧ ∀ i, 0 ≤ g i} :=
    (convex_fbaFeasibleParamSet net).inter hconvNonneg
  refine ⟨hconvSet, ?_⟩
  rintro g₁ ⟨⟨v₁₀, e₁₀, h₁₀⟩, hg₁⟩ g₂ ⟨⟨v₂₀, e₂₀, h₂₀⟩, hg₂⟩ a b ha hb hab
  have he₁₀ : e₁₀ = enzymeCapacity g₁ net.kCat :=
    ((FBANetwork.isFBAFeasible_iff net g₁ v₁₀ e₁₀).1 h₁₀).2.2.2
  have he₂₀ : e₂₀ = enzymeCapacity g₂ net.kCat :=
    ((FBANetwork.isFBAFeasible_iff net g₂ v₂₀ e₂₀).1 h₂₀).2.2.2
  have hcontPair : Continuous (Function.uncurry net.obj) := by
    simpa using (continuousOn_univ.1 (hconc.neg.continuousOn isOpen_univ)).neg
  have hcont : Continuous (fun v : Fin nv → ℝ ↦
      net.obj v (enzymeCapacity (a • g₁ + b • g₂) net.kCat)) :=
    hcontPair.comp (Continuous.prodMk_left _)
  have hbdd := bddAbove_fbaObj_of_continuous net (a • g₁ + b • g₂) hcont
  have he_lin : enzymeCapacity (a • g₁ + b • g₂) net.kCat =
      a • enzymeCapacity g₁ net.kCat + b • enzymeCapacity g₂ net.kCat := by
    ext i
    have hnn12 : 0 ≤ (a • g₁ + b • g₂) i :=
      add_nonneg (mul_nonneg ha (hg₁ i)) (mul_nonneg hb (hg₂ i))
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      enzymeCapacity_apply, enzymeCapacity_apply, enzymeCapacity_apply,
      abs_of_nonneg (div_nonneg hnn12 (hk i)),
      abs_of_nonneg (div_nonneg (hg₁ i) (hk i)),
      abs_of_nonneg (div_nonneg (hg₂ i) (hk i))]
    change (a * g₁ i + b * g₂ i) / net.kCat i = a * (g₁ i / net.kCat i) + b * (g₂ i / net.kCat i)
    ring
  rw [fbaOptVal_def, fbaOptVal_def, fbaOptVal_def]
  refine add_mul_csSup_le_of_forall
    {r : ℝ | ∃ v, net.IsFBAFeasible g₁ v (enzymeCapacity g₁ net.kCat) ∧
      net.obj v (enzymeCapacity g₁ net.kCat) = r}
    {r : ℝ | ∃ v, net.IsFBAFeasible g₂ v (enzymeCapacity g₂ net.kCat) ∧
      net.obj v (enzymeCapacity g₂ net.kCat) = r}
    ⟨net.obj v₁₀ (enzymeCapacity g₁ net.kCat), v₁₀, he₁₀ ▸ h₁₀, rfl⟩
    ⟨net.obj v₂₀ (enzymeCapacity g₂ net.kCat), v₂₀, he₂₀ ▸ h₂₀, rfl⟩ ha hb ?_
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
  have hcomb := isFBAFeasible_comb net hv₁ hv₂ ha hb hab
  have hconc_ineq := hconc.2 (Set.mem_univ (v₁, enzymeCapacity g₁ net.kCat))
    (Set.mem_univ (v₂, enzymeCapacity g₂ net.kCat)) ha hb hab
  simp only [Function.uncurry_apply_pair, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconc_ineq
  rw [← he_lin] at hconc_ineq
  exact hconc_ineq.trans (le_csSup hbdd ⟨a • v₁ + b • v₂, hcomb, rfl⟩)

/-- Concavity of `fbaOptVal net` on all feasible grid parameters when `net.obj v e = c ⬝ᵥ v`. -/
theorem concaveOn_fbaOptVal_linear {nm nv ne nz : ℕ}
    (net : FBANetwork nm nv ne nz) {c : Fin nv → ℝ}
    (hobj : net.obj = fun v _ ↦ c ⬝ᵥ v) :
    ConcaveOn ℝ {g : Fin ne → ℝ | ∃ v e, net.IsFBAFeasible g v e} (fbaOptVal net) := by
  refine concaveOn_fbaOptVal_of_concaveOn_flux net
    (fun v e₁ e₂ ↦ by rw [hobj]) ?_
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b _ _ _ ↦ ?_⟩
  rw [hobj]
  simp only [smul_eq_mul, dotProduct_add, dotProduct_smul, le_refl]

/-- Convex-combination concavity inequality for `fbaOptVal net` on linear FBA models:
`a * fbaOptVal net g₁ + b * fbaOptVal net g₂ ≤ fbaOptVal net (a • g₁ + b • g₂)`. -/
theorem convex_comb_le_fbaOptVal_linear {nm nv ne nz : ℕ}
    {net : FBANetwork nm nv ne nz} {c : Fin nv → ℝ}
    (hobj : net.obj = fun v _ ↦ c ⬝ᵥ v)
    {g₁ g₂ : Fin ne → ℝ}
    (h₁ : ∃ v e, net.IsFBAFeasible g₁ v e) (h₂ : ∃ v e, net.IsFBAFeasible g₂ v e)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * fbaOptVal net g₁ + b * fbaOptVal net g₂ ≤ fbaOptVal net (a • g₁ + b • g₂) := by
  have hconc := (concaveOn_fbaOptVal_linear net hobj).2 h₁ h₂ ha hb hab
  simpa only [smul_eq_mul] using hconc

end LPAndBilevelBridge

/-! ### 5. Surrogate Training Loss (MSE) Nonnegativity and Exact-Fit Characterization (Eq. (19)) -/

section SurrogateMSEProps

/-- Nonnegativity of the surrogate mean squared error `surrogateMSE yTrue yPred`. -/
theorem surrogateMSE_nonneg {ng nz : ℕ} (yTrue yPred : Fin ng → Fin nz → ℝ) :
    0 ≤ surrogateMSE yTrue yPred := by
  rw [surrogateMSE_apply]
  refine mul_nonneg (one_div_nonneg.2 (mul_nonneg (Nat.cast_nonneg ng) (Nat.cast_nonneg nz))) ?_
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Exact-fit characterization of the surrogate training loss: for `0 < ng` and `0 < nz`,
`surrogateMSE yTrue yPred = 0` if and only if `yPred = yTrue`. -/
theorem surrogateMSE_eq_zero_iff {ng nz : ℕ} {yTrue yPred : Fin ng → Fin nz → ℝ}
    (hng : 0 < ng) (hnz : 0 < nz) :
    surrogateMSE yTrue yPred = 0 ↔ yPred = yTrue := by
  rw [surrogateMSE_apply, mul_eq_zero]
  have hcoef : (1 / ((ng : ℝ) * (nz : ℝ))) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hng.ne') (Nat.cast_ne_zero.2 hnz.ne'))
  simp only [hcoef, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun j ↦ funext fun i ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := h j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ sq_nonneg _] at hj
    have hi := sq_eq_zero_iff.1 (hj i (Finset.mem_univ i))
    exact (sub_eq_zero.1 hi).symm
  · subst h
    simp

/-- Vanishing of `surrogateMSE` whenever `yPred` agrees pointwise with `yTrue` (including empty
grids or empty exchange dimensions). -/
theorem surrogateMSE_eq_zero_of_exact_fit {ng nz : ℕ} {yTrue yPred : Fin ng → Fin nz → ℝ}
    (hfit : ∀ j i, yPred j i = yTrue j i) :
    surrogateMSE yTrue yPred = 0 := by
  rw [surrogateMSE_apply]
  have hsum : (∑ j : Fin ng, ∑ i : Fin nz, (yTrue j i - yPred j i) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hfit j i, sub_self, sq_eq_zero_iff]
  rw [hsum, mul_zero]

/-- If a `FeedforwardSurrogate` agrees with FBA exchange flux labels `net.vExt (vFBA pt)` on
every grid point `pt ∈ cartesianGrid V` when evaluated at `enzymeCapacity pt net.kCat`, then its
`surrogateMSE` over any indexed sample from `cartesianGrid V` vanishes identically. -/
theorem surrogateMSE_eq_zero_of_exact_surrogate {nm nv ne nz ng L : ℕ}
    (V : Fin ne → Finset ℝ) (net : FBANetwork nm nv ne nz)
    (vFBA : (Fin ne → ℝ) → Fin nv → ℝ) (surr : FeedforwardSurrogate L)
    (hIn : surr.width 0 = ne) (hOut : surr.width (Fin.last L) = nz)
    (g : Fin ng → Fin ne → ℝ) (hg : ∀ j, g j ∈ cartesianGrid V)
    (hexact : ∀ pt ∈ cartesianGrid V, ∀ i : Fin nz,
      surr.eval (fun k ↦ enzymeCapacity pt net.kCat (Fin.cast hIn k))
        (Fin.cast hOut.symm i) = net.vExt (vFBA pt) i) :
    surrogateMSE
      (fun j ↦ net.vExt (vFBA (g j)))
      (fun j i ↦ surr.eval
        (fun k ↦ enzymeCapacity (g j) net.kCat (Fin.cast hIn k))
        (Fin.cast hOut.symm i)) = 0 :=
  surrogateMSE_eq_zero_of_exact_fit fun j i ↦ hexact (g j) (hg j) i

/-- Specialization of `surrogateMSE_eq_zero_of_exact_surrogate` to the canonical enumeration
`(cartesianGrid V).equivFin.symm` of the `n_g = (cartesianGrid V).card` grid points. -/
theorem surrogateMSE_eq_zero_of_exact_surrogate_grid {nm nv ne nz L : ℕ}
    (V : Fin ne → Finset ℝ) (net : FBANetwork nm nv ne nz)
    (vFBA : (Fin ne → ℝ) → Fin nv → ℝ) (surr : FeedforwardSurrogate L)
    (hIn : surr.width 0 = ne) (hOut : surr.width (Fin.last L) = nz)
    (hexact : ∀ pt ∈ cartesianGrid V, ∀ i : Fin nz,
      surr.eval (fun k ↦ enzymeCapacity pt net.kCat (Fin.cast hIn k))
        (Fin.cast hOut.symm i) = net.vExt (vFBA pt) i) :
    let g : Fin (cartesianGrid V).card → Fin ne → ℝ :=
      fun j ↦ ((cartesianGrid V).equivFin.symm j).1
    surrogateMSE
      (fun j ↦ net.vExt (vFBA (g j)))
      (fun j i ↦ surr.eval
        (fun k ↦ enzymeCapacity (g j) net.kCat (Fin.cast hIn k))
        (Fin.cast hOut.symm i)) = 0 :=
  surrogateMSE_eq_zero_of_exact_surrogate V net vFBA surr hIn hOut
    (fun j ↦ ((cartesianGrid V).equivFin.symm j).1)
    (fun j ↦ ((cartesianGrid V).equivFin.symm j).2) hexact

end SurrogateMSEProps

/-! ### 6. Concrete Metabolic Network Benchmark Witness (Joint Non-Vacuity Verification) -/

section BenchmarkWitness

/-- Concrete 1-metabolite, 3-flux branching metabolic network (`v₀ = v₁ + v₂` with substrate
uptake `v₀ ≤ 3.48`, biomass growth `v₁`, manipulatable product flux `v₂`, `kCat = 66240`)
verifying joint non-vacuity of `FBANetwork`, `cartesianGrid`, `fbaSlackMatrix`,
`fbaBilevelParamProgram`, `fbaOptVal`, and `surrogateMSE`. -/
theorem exists_fbaSurrogate_benchmark_witness :
    ∃ (net : FBANetwork 1 3 1 2) (V : Fin 1 → Finset ℝ) (c : Fin 3 → ℝ)
      (vStar sStar : Fin 3 → ℝ) (eStar : Fin 1 → ℝ),
      (cartesianGrid V).card = 2 ∧
      LinearProgramming.IsPrimalFeasible (fbaSlackMatrix net) (fbaSlackRhs net (fun _ ↦ 1))
        (Fin.append vStar sStar) ∧
      net.IsFBAOptimal (fun _ ↦ 1) vStar eStar ∧
      fbaOptVal net (fun _ ↦ 1) = 2.48 ∧
      (fbaBilevelParamProgram net c {fun _ ↦ 1}).mpccProj =
        (fbaBilevelParamProgram net c {fun _ ↦ 1}).bilevelFeasibleSet ∧
      surrogateMSE (fun _ : Fin 1 ↦ net.vExt vStar) (fun _ ↦ net.vExt vStar) = 0 := by
  let net : FBANetwork 1 3 1 2 :=
    { S := Matrix.of ![![1, -1, -1]]
      vMin := 0
      vMax := ![3.48, 3.48, 3.48]
      manIdx := ![2]
      extIdx := ![1, 2]
      kCat := ![66240]
      obj := fun v _ ↦ ![0, 1, 0] ⬝ᵥ v }
  let V : Fin 1 → Finset ℝ := fun _ ↦ {0, 1}
  let c : Fin 3 → ℝ := ![0, 1, 0]
  let vStar : Fin 3 → ℝ := ![3.48, 2.48, 1]
  let eStar : Fin 1 → ℝ := enzymeCapacity (fun _ ↦ 1) net.kCat
  have hFeas : net.IsFBAFeasible (fun _ ↦ 1) vStar eStar := by
    rw [FBANetwork.isFBAFeasible_iff]
    refine ⟨?_, ?_, ?_, rfl⟩
    · ext i
      fin_cases i
      simp [net, vStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · intro r
      fin_cases r <;> simp [net, vStar] <;> norm_num
    · ext k
      fin_cases k
      simp [net, vStar, FBANetwork.vMan_apply]
  obtain ⟨sStar, hsStar⟩ := (isFBAFeasible_iff_exists_isPrimalFeasible rfl).1 ⟨eStar, hFeas⟩
  have hOpt : net.IsFBAOptimal (fun _ ↦ 1) vStar eStar := by
    rw [FBANetwork.isFBAOptimal_iff]
    refine ⟨hFeas, fun v' e' hv' ↦ ?_⟩
    rw [FBANetwork.isFBAFeasible_iff] at hv'
    rcases hv' with ⟨hS', hb', hm', _⟩
    have hS0 : 1 * v' 0 + -1 * v' 1 + -1 * v' 2 = 0 := by
      simpa [net, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hS' 0
    have hm0 : v' 2 = 1 := by
      simpa [net, FBANetwork.vMan_apply] using congrFun hm' 0
    have hv0_max : v' 0 ≤ 3.48 := (hb' 0).2
    simp only [net, dotProduct, Fin.sum_univ_three]
    change 0 * v' 0 + 1 * v' 1 + 0 * v' 2 ≤ 0 * vStar 0 + 1 * vStar 1 + 0 * vStar 2
    have hvStar1 : vStar 1 = 2.48 := rfl
    linarith
  have hCard : (cartesianGrid V).card = 2 := by
    rw [cartesianGrid_card, Fin.prod_univ_one]
    exact Finset.card_pair (by norm_num)
  have hVal : fbaOptVal net (fun _ ↦ 1) = 2.48 := by
    rw [← IsFBAOptimal.obj_eq_fbaOptVal hOpt]
    simp [net, vStar, dotProduct, Fin.sum_univ_three]
  exact ⟨net, V, c, vStar, sStar, eStar, hCard, hsStar, hOpt, hVal,
    fbaBilevelParamProgram_mpccProj_eq_bilevelFeasibleSet net c {fun _ ↦ 1},
    surrogateMSE_eq_zero_of_exact_fit fun _ _ ↦ rfl⟩

end BenchmarkWitness

end

end Papers.arxiv_2401_00670
