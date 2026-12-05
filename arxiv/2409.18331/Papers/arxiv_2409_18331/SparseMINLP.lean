module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Iranpour, Mohammad Rasoul
   Narimani, "Designing Sparse AC False Data Injection Attack", arXiv:2409.18331,
   https://arxiv.org/abs/2409.18331v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.ConditionalBox
public import Papers.arxiv_2409_18331.AttackZone
public import Papers.arxiv_2409_18331.StateEstimation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse AC False Data Injection MINLP Formulation and Sparsity Guarantees

This module formalizes the Mixed-Integer Nonlinear Programming (MINLP) formulation of the sparse
alternating-current False Data Injection (AC FDI) attack problem and its structural sparsity and
stealthiness guarantees from `arXiv:2409.18331`:

1. **MINLP objective and binary PMU selection (`sparseAttackObjective`, `activeAttackBuses`)**:
   models the cardinality objective $\sum_{i \in \mathcal{B}_A} z_i$ (Eq. (2a)) over binary
   measurement selection switches $z_i \in \{0, 1\}$, relating the objective value directly to the
   cardinality of manipulated buses `activeAttackBuses zone z`.
2. **Conditional Big-$M$ bounds and nonlinear AC constraints (`IsSparseAttackFeasible`)**:
   formalizes Eq. (2b)–(2n), coupling conditional voltage magnitude bounds `IsConditionalBox`
   (Eq. (2b)–(2c)), conditional voltage phase-angle Big-$M$ bounds `IsConditionalSymBox`
   (Eq. (2d)–(2e)), branch phase-angle difference bounds $[-\pi/6, \pi/6]$ (Eq. (2f)), nodal
   zero-injection active and reactive AC power balance (Eq. (2g)–(2l)), and target line-overload
   constraints (Eq. (2m)–(2n)).
3. **Regime switching, discrete global minimum attainment, and arbitrary-vs.-sparse comparison**:
   proves that every MINLP-feasible solution locks all boundary and exterior states
   (`IsOutsideInteriorFixed`), attains a global integer minimum over the nonconvex AC feasible
   region (`exists_isMinOn_sparseAttackObjective`), embeds every arbitrary attack as a feasible
   point with objective $|\mathcal{B}_A \setminus \partial \mathcal{B}_A|$
   (`isSparseAttackFeasible_of_isArbitraryAttackFeasible`), and induces a well-formed effective
   sub-zone (`effectiveAttackZone`) where unselected interior buses and incident branches vanish
   from the stealthy AC attack vector (`acAttackVector`).
4. **Non-vacuous passive $\Pi$-circuit sparse vs. arbitrary attack witness**: constructs an explicit
   five-bus (`Fin 5`), four-branch (`Fin 4`) passive inductive $\Pi$-circuit network with an
   interior zero-injection transit bus (`bus 2`) and target overload factor $W = \sqrt{3}$ on
   branch `2`, proving both arbitrary-attack feasibility (`3` manipulated interior buses) and
   strictly sparser AC FDI feasibility (`2` manipulated buses), alongside the Section IV `21`-bus
   zone cardinality reduction from `17` manipulated interior buses to `4`.

## Main declarations

- `Papers.arxiv_2409_18331.sparseAttackObjective`,
  `Papers.arxiv_2409_18331.activeAttackBuses`,
  `Papers.arxiv_2409_18331.sparseAttackObjective_eq_card_activeAttackBuses`.
- `Papers.arxiv_2409_18331.IsSparseAttackFeasible`,
  `Papers.arxiv_2409_18331.IsSparseAttackReactiveFeasible`,
  `Papers.arxiv_2409_18331.isOutsideInteriorFixed_of_isSparseAttackFeasible`,
  `Papers.arxiv_2409_18331.exists_isMinOn_sparseAttackObjective`.
- `Papers.arxiv_2409_18331.IsArbitraryAttackFeasible`,
  `Papers.arxiv_2409_18331.isSparseAttackFeasible_of_isArbitraryAttackFeasible`,
  `Papers.arxiv_2409_18331.sparseAttackObjective_le_card_interiorBuses`,
  `Papers.arxiv_2409_18331.sparseAttackObjective_lt_card_interiorBuses_of_exists_zero`.
- `Papers.arxiv_2409_18331.effectiveAttackZone`,
  `Papers.arxiv_2409_18331.effectiveAttackZone_isWellFormed`,
  `Papers.arxiv_2409_18331.isOutsideInteriorFixed_effectiveAttackZone`,
  `Papers.arxiv_2409_18331.stealthy_acAttackVector_of_isSparseAttackFeasible`.
- `Papers.arxiv_2409_18331.sparseVsArbitraryOverload_witness`,
  `Papers.arxiv_2409_18331.ieee57ZoneCardinalityReduction_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.18331`):
- Section III (`\label{sec:sparse AC design}`, lines 186–255), Equation (2a),
  Equations (2b)–(2c), Equations (2d)–(2e), Equation (2f),
  Equations (2g)–(2h),
  Equations (2i)–(2l), and
  Equations (2m)–(2n):
  `sparseAttackObjective`, `activeAttackBuses`, `IsSparseAttackFeasible`,
  `IsSparseAttackReactiveFeasible`, `isOutsideInteriorFixed_of_isSparseAttackFeasible`,
  `exists_isMinOn_sparseAttackObjective`.
- Section IV (`\label{sec:results}`, lines 286–473), Arbitrary Attack vs. Sparse Attack, and
  Tables I–II: `IsArbitraryAttackFeasible`,
  `isSparseAttackFeasible_of_isArbitraryAttackFeasible`,
  `sparseAttackObjective_le_card_interiorBuses`,
  `sparseAttackObjective_lt_card_interiorBuses_of_exists_zero`, `effectiveAttackZone`,
  `effectiveAttackZone_isWellFormed`, `isOutsideInteriorFixed_effectiveAttackZone`,
  `stealthy_acAttackVector_of_isSparseAttackFeasible`, `sparseVsArbitraryOverload_witness`,
  `ieee57ZoneCardinalityReduction_witness`.

## Formalization Notes

- **Section III, Equations (2i)–(2l) (`main.tex` lines 221–229)**: in the displayed branch flow
  equations for line $(l, m)$, the source prints $V_m$ and $\theta_m$ without tildes while printing
  $\tilde{V}_l$ and $\tilde{\theta}_l$ with tildes, whereas line 247 explicitly defines
  $\tilde{V}_l(\tilde{V}_m)$ and $\tilde{\theta}_l(\tilde{\theta}_m)$ as the post-attack voltage
  magnitudes and angles at both endpoints $l$ and $m$. `IsSparseAttackFeasible` evaluates
  `grid.branchActiveFrom vTilde θTilde` and `grid.branchReactiveFrom vTilde θTilde` using the
  post-attack voltage profile `(vTilde, θTilde)` at both endpoints.
-/

@[expose] public section

namespace Papers.arxiv_2409_18331

open Optimization Optimization.PolarPowerFlow

/-! ### 1. MINLP cardinality objective and active bus selection -/

section ObjectiveAndActiveSet

variable {Bus Branch : Type*}

/-- MINLP objective `∑ i ∈ zone.zoneBuses, z i` counting the number of manipulated PMU bus
measurements in the attack zone (Eq. (2a)). -/
def sparseAttackObjective (zone : AttackZone Bus Branch) (z : Bus → ℝ) : ℝ :=
  binarySelectionSum zone.zoneBuses z
lemma sparseAttackObjective_def (zone : AttackZone Bus Branch) (z : Bus → ℝ) :
    sparseAttackObjective zone z = binarySelectionSum zone.zoneBuses z := rfl
@[simp, grind =] lemma sparseAttackObjective_apply (zone : AttackZone Bus Branch) (z : Bus → ℝ) :
    sparseAttackObjective zone z = ∑ i ∈ zone.zoneBuses, z i := rfl

/-- Finite subset `{i ∈ zone.zoneBuses | z i = 1}` of attack-zone buses selected for PMU
manipulation. -/
noncomputable def activeAttackBuses (zone : AttackZone Bus Branch) (z : Bus → ℝ) : Finset Bus :=
  binaryActiveSet zone.zoneBuses z
lemma activeAttackBuses_def (zone : AttackZone Bus Branch) (z : Bus → ℝ) :
    activeAttackBuses zone z = binaryActiveSet zone.zoneBuses z := rfl
@[simp, grind =] lemma mem_activeAttackBuses_iff {zone : AttackZone Bus Branch} {z : Bus → ℝ}
    {i : Bus} : i ∈ activeAttackBuses zone z ↔ i ∈ zone.zoneBuses ∧ z i = 1 :=
  mem_binaryActiveSet_iff

/-- Every active attack bus belongs to `zone.zoneBuses`. -/
theorem activeAttackBuses_subset_zoneBuses (zone : AttackZone Bus Branch) (z : Bus → ℝ) :
    activeAttackBuses zone z ⊆ zone.zoneBuses :=
  binaryActiveSet_subset zone.zoneBuses z

/-- On binary selection vectors `z`, `sparseAttackObjective zone z` equals the cardinality of
`activeAttackBuses zone z`. -/
theorem sparseAttackObjective_eq_card_activeAttackBuses {zone : AttackZone Bus Branch}
    {z : Bus → ℝ} (hz : ∀ i ∈ zone.zoneBuses, IsBinary (z i)) :
    sparseAttackObjective zone z = ((activeAttackBuses zone z).card : ℝ) :=
  binarySelectionSum_eq_card_binaryActiveSet hz

/-- On binary selection vectors `z`, `sparseAttackObjective zone z` is a natural number at most
`zone.zoneBuses.card`. -/
theorem sparseAttackObjective_nat_val {zone : AttackZone Bus Branch} {z : Bus → ℝ}
    (hz : ∀ i ∈ zone.zoneBuses, IsBinary (z i)) :
    ∃ k : ℕ, k ≤ zone.zoneBuses.card ∧ sparseAttackObjective zone z = (k : ℝ) :=
  binarySelectionSum_nat_val hz

end ObjectiveAndActiveSet

/-! ### 2. Sparse AC FDI MINLP feasibility (Equations (2b)–(2n)) and global attainment -/

section SparseMINLPFeasibility

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

/-- Feasibility predicate for the sparse AC FDI MINLP problem (Equations (2b)–(2m)):
1. binary switch variables `z i ∈ {0, 1}` on `zone.zoneBuses`, with `z i = 0` outside
   `zone.interiorBuses` (pinning boundary and exterior buses);
2. conditional voltage-magnitude box bounds
   `IsConditionalBox (vLo i) (vHi i) (vFix i) (vTilde i) (z i)` on `zone.zoneBuses` and
   `vTilde i = vFix i` outside `zone.zoneBuses` (Eq. (2b)–(2c));
3. conditional voltage-angle Big-`M` bounds `IsConditionalSymBox M (θFix i) (θTilde i) (z i)` on
   `zone.zoneBuses` and `θTilde i = θFix i` outside `zone.zoneBuses` (Eq. (2d)–(2e));
4. branch phase-angle difference limits `-(π / 6) ≤ θTilde (src e) - θTilde (dst e) ≤ π / 6` on
   `zone.zoneBranches` (Eq. (2f));
5. zero-injection nodal active and reactive AC power balance on `zone.zeroInjBuses`
   (Eq. (2g)–(2l));
6. target active-power line overload
   `branchActiveFrom vTilde θTilde targetBranch = W * branchActiveFrom vFix θFix targetBranch`
   (Eq. (2m)). -/
def IsSparseAttackFeasible (grid : PiCircuitGrid Bus Branch) (zone : AttackZone Bus Branch)
    (vLo vHi : Bus → ℝ) (M W : ℝ) (targetBranch : Branch)
    (vFix θFix vTilde θTilde z : Bus → ℝ) : Prop :=
  (∀ i ∈ zone.zoneBuses, IsBinary (z i)) ∧
  (∀ i : Bus, i ∉ zone.interiorBuses → z i = 0) ∧
  (∀ i ∈ zone.zoneBuses, IsConditionalBox (vLo i) (vHi i) (vFix i) (vTilde i) (z i)) ∧
  (∀ i : Bus, i ∉ zone.zoneBuses → vTilde i = vFix i) ∧
  (∀ i ∈ zone.zoneBuses, IsConditionalSymBox M (θFix i) (θTilde i) (z i)) ∧
  (∀ i : Bus, i ∉ zone.zoneBuses → θTilde i = θFix i) ∧
  (∀ e ∈ zone.zoneBranches,
    -(Real.pi / 6) ≤ θTilde (grid.src e) - θTilde (grid.dst e) ∧
      θTilde (grid.src e) - θTilde (grid.dst e) ≤ Real.pi / 6) ∧
  (∀ i ∈ zone.zeroInjBuses,
    grid.nodalActiveInj vTilde θTilde i = 0 ∧ grid.nodalReactiveInj vTilde θTilde i = 0) ∧
  grid.branchActiveFrom vTilde θTilde targetBranch =
    W * grid.branchActiveFrom vFix θFix targetBranch

lemma isSparseAttackFeasible_def (grid : PiCircuitGrid Bus Branch) (zone : AttackZone Bus Branch)
    (vLo vHi : Bus → ℝ) (M W : ℝ) (targetBranch : Branch)
    (vFix θFix vTilde θTilde z : Bus → ℝ) :
    IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z =
      ((∀ i ∈ zone.zoneBuses, IsBinary (z i)) ∧
      (∀ i : Bus, i ∉ zone.interiorBuses → z i = 0) ∧
      (∀ i ∈ zone.zoneBuses, IsConditionalBox (vLo i) (vHi i) (vFix i) (vTilde i) (z i)) ∧
      (∀ i : Bus, i ∉ zone.zoneBuses → vTilde i = vFix i) ∧
      (∀ i ∈ zone.zoneBuses, IsConditionalSymBox M (θFix i) (θTilde i) (z i)) ∧
      (∀ i : Bus, i ∉ zone.zoneBuses → θTilde i = θFix i) ∧
      (∀ e ∈ zone.zoneBranches,
        -(Real.pi / 6) ≤ θTilde (grid.src e) - θTilde (grid.dst e) ∧
          θTilde (grid.src e) - θTilde (grid.dst e) ≤ Real.pi / 6) ∧
      (∀ i ∈ zone.zeroInjBuses,
        grid.nodalActiveInj vTilde θTilde i = 0 ∧ grid.nodalReactiveInj vTilde θTilde i = 0) ∧
      grid.branchActiveFrom vTilde θTilde targetBranch =
        W * grid.branchActiveFrom vFix θFix targetBranch) := rfl

/-- Extended sparse AC FDI MINLP feasibility also enforcing the reactive line-overload constraint
`branchReactiveFrom vTilde θTilde targetBranch = W * branchReactiveFrom vFix θFix targetBranch`
(Eq. (2n)). -/
def IsSparseAttackReactiveFeasible (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (vLo vHi : Bus → ℝ) (M W : ℝ) (targetBranch : Branch)
    (vFix θFix vTilde θTilde z : Bus → ℝ) : Prop :=
  IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z ∧
    grid.branchReactiveFrom vTilde θTilde targetBranch =
      W * grid.branchReactiveFrom vFix θFix targetBranch

/-- Every active bus in `activeAttackBuses zone z` of a feasible sparse attack belongs to
`zone.interiorBuses`. -/
theorem IsSparseAttackFeasible.activeAttackBuses_subset_interiorBuses
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde z : Bus → ℝ}
    (hFeas : IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z) :
    activeAttackBuses zone z ⊆ zone.interiorBuses := by
  intro i hi
  obtain ⟨_, hz1⟩ := mem_activeAttackBuses_iff.mp hi
  by_contra hNotInt
  have hz0 := hFeas.2.1 i hNotInt
  linarith

/-- At any unselected bus (`z i = 0`), a feasible sparse attack fixes `(vTilde i, θTilde i)` to
`(vFix i, θFix i)`. -/
theorem IsSparseAttackFeasible.eq_fix_of_z_eq_zero
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde z : Bus → ℝ}
    (hFeas : IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z)
    {i : Bus} (hz : z i = 0) :
    vTilde i = vFix i ∧ θTilde i = θFix i := by
  by_cases hi : i ∈ zone.zoneBuses
  · have hvBox := hFeas.2.2.1 i hi
    have hθBox := hFeas.2.2.2.2.1 i hi
    rw [hz] at hvBox hθBox
    exact ⟨hvBox.eq_of_zero, hθBox.eq_of_zero⟩
  · exact ⟨hFeas.2.2.2.1 i hi, hFeas.2.2.2.2.2.1 i hi⟩

/-- At any selected bus (`i ∈ zone.zoneBuses` and `z i = 1`), a feasible sparse attack enforces
`vTilde i ∈ Set.Icc (vLo i) (vHi i)` and `|θTilde i| ≤ M`. -/
theorem IsSparseAttackFeasible.bounds_of_z_eq_one
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde z : Bus → ℝ}
    (hFeas : IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z)
    {i : Bus} (hi : i ∈ zone.zoneBuses) (hz : z i = 1) :
    vTilde i ∈ Set.Icc (vLo i) (vHi i) ∧ |θTilde i| ≤ M := by
  have hvBox := hFeas.2.2.1 i hi
  have hθBox := hFeas.2.2.2.2.1 i hi
  rw [hz] at hvBox hθBox
  exact ⟨hvBox.mem_Icc_of_one, hθBox.abs_le_of_one⟩

/-- **Automatic exterior and boundary locking**: every feasible sparse AC FDI attack satisfies
`IsOutsideInteriorFixed zone vFix θFix vTilde θTilde`. -/
theorem isOutsideInteriorFixed_of_isSparseAttackFeasible
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde z : Bus → ℝ}
    (hFeas : IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z) :
    IsOutsideInteriorFixed zone vFix θFix vTilde θTilde :=
  fun i hNotInt ↦ hFeas.eq_fix_of_z_eq_zero (hFeas.2.1 i hNotInt)

/-- If a bus `i` has altered voltage magnitude or phase angle in a feasible sparse attack, then `i`
must belong to `zone.interiorBuses` and have switch `z i = 1`. -/
theorem IsSparseAttackFeasible.mem_interiorBuses_and_z_eq_one_of_ne
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde z : Bus → ℝ}
    (hFeas : IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z)
    {i : Bus} (hne : vTilde i ≠ vFix i ∨ θTilde i ≠ θFix i) :
    i ∈ zone.interiorBuses ∧ z i = 1 := by
  have hint : i ∈ zone.interiorBuses := by
    by_contra hNotInt
    have hFix := isOutsideInteriorFixed_of_isSparseAttackFeasible hFeas i hNotInt
    exact hne.elim (fun h ↦ h hFix.1) (fun h ↦ h hFix.2)
  have hBin := hFeas.1 i (zone.interiorBuses_subset_zoneBuses hint)
  refine ⟨hint, hBin.eq_one_of_ne_zero fun hz0 ↦ ?_⟩
  have hFix := hFeas.eq_fix_of_z_eq_zero hz0
  exact hne.elim (fun h ↦ h hFix.1) (fun h ↦ h hFix.2)

/-- **Discrete Global Minimum Attainment for Sparse AC FDI MINLP**: whenever at least one
feasible sparse attack exists, `sparseAttackObjective zone` attains its global minimum over the
nonconvex MINLP feasible set. -/
theorem exists_isMinOn_sparseAttackObjective (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (vLo vHi : Bus → ℝ) (M W : ℝ) (targetBranch : Branch)
    (vFix θFix : Bus → ℝ)
    (hEx : ∃ z vTilde θTilde,
      IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z) :
    ∃ zOpt vOpt θOpt,
      IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vOpt θOpt zOpt ∧
      IsMinOn (fun p : (Bus → ℝ) × (Bus → ℝ) × (Bus → ℝ) ↦ sparseAttackObjective zone p.1)
        {p | IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix p.2.1 p.2.2 p.1}
        (zOpt, vOpt, θOpt) := by
  let Feas : (Bus → ℝ) → (Bus → ℝ) × (Bus → ℝ) → Prop := fun z y ↦
    IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix y.1 y.2 z
  have hFeas : ∃ z y, (∀ i ∈ zone.zoneBuses, IsBinary (z i)) ∧ Feas z y := by
    obtain ⟨z₀, v₀, θ₀, hF₀⟩ := hEx
    exact ⟨z₀, (v₀, θ₀), hF₀.1, hF₀⟩
  obtain ⟨zOpt, ⟨vOpt, θOpt⟩, _, hFOpt, hMin⟩ :=
    exists_isMinOn_binarySelectionSum zone.zoneBuses Feas hFeas
  refine ⟨zOpt, vOpt, θOpt, hFOpt, ?_⟩
  rw [isMinOn_iff] at hMin ⊢
  rintro ⟨z, vT, θT⟩ hFz
  exact hMin (z, (vT, θT)) ⟨hFz.1, hFz⟩

end SparseMINLPFeasibility

/-! ### 3. Arbitrary vs. sparse attack comparison and effective sub-zone reduction -/

section ArbitraryVsSparse

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

/-- Feasibility predicate for the benchmark **arbitrary AC FDI attack** (Section IV), in which all
interior buses `zone.interiorBuses` are simultaneously unlocked (`[vLo i, vHi i]`, `|θTilde i| ≤ M`)
while all boundary and exterior buses remain fixed (`IsOutsideInteriorFixed`). -/
def IsArbitraryAttackFeasible (grid : PiCircuitGrid Bus Branch) (zone : AttackZone Bus Branch)
    (vLo vHi : Bus → ℝ) (M W : ℝ) (targetBranch : Branch)
    (vFix θFix vTilde θTilde : Bus → ℝ) : Prop :=
  IsOutsideInteriorFixed zone vFix θFix vTilde θTilde ∧
  (∀ i ∈ zone.interiorBuses, vTilde i ∈ Set.Icc (vLo i) (vHi i) ∧ |θTilde i| ≤ M) ∧
  (∀ e ∈ zone.zoneBranches,
    -(Real.pi / 6) ≤ θTilde (grid.src e) - θTilde (grid.dst e) ∧
      θTilde (grid.src e) - θTilde (grid.dst e) ≤ Real.pi / 6) ∧
  (∀ i ∈ zone.zeroInjBuses,
    grid.nodalActiveInj vTilde θTilde i = 0 ∧ grid.nodalReactiveInj vTilde θTilde i = 0) ∧
  grid.branchActiveFrom vTilde θTilde targetBranch =
    W * grid.branchActiveFrom vFix θFix targetBranch

/-- Indicator switch vector selecting every bus in `zone.interiorBuses` (`1` on
`zone.interiorBuses`, `0` elsewhere). -/
noncomputable def arbitraryAttackSwitch (zone : AttackZone Bus Branch) : Bus → ℝ := by
  classical
  exact fun i ↦ if i ∈ zone.interiorBuses then 1 else 0

/-- Every feasible arbitrary attack embeds into the sparse AC FDI MINLP via
`arbitraryAttackSwitch zone`, achieving objective value `(zone.interiorBuses.card : ℝ)`. -/
theorem isSparseAttackFeasible_of_isArbitraryAttackFeasible
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde : Bus → ℝ}
    (hArb : IsArbitraryAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde) :
    IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde
      (arbitraryAttackSwitch zone) ∧
      sparseAttackObjective zone (arbitraryAttackSwitch zone) = (zone.interiorBuses.card : ℝ) := by
  classical
  have hzDef : arbitraryAttackSwitch zone = fun i ↦ if i ∈ zone.interiorBuses then 1 else 0 := rfl
  refine ⟨⟨fun i _ ↦ by rw [hzDef]; exact isBinary_ite _,
    fun i hNotInt ↦ by rw [hzDef]; exact ite_eq_right hNotInt,
    fun i hi ↦ ?_,
    fun i hi ↦ (hArb.1.eq_outside_zone hi).1,
    fun i hi ↦ ?_,
    fun i hi ↦ (hArb.1.eq_outside_zone hi).2,
    hArb.2.2.1, hArb.2.2.2.1, hArb.2.2.2.2⟩, ?_⟩
  · by_cases hint : i ∈ zone.interiorBuses
    · have hz1 : arbitraryAttackSwitch zone i = 1 := by rw [hzDef]; exact ite_eq_left hint
      rw [hz1]; exact isConditionalBox_of_mem_Icc_one (hArb.2.1 i hint).1
    · have hz0 : arbitraryAttackSwitch zone i = 0 := by rw [hzDef]; exact ite_eq_right hint
      rw [hz0, (hArb.1 i hint).1]; exact isConditionalBox_self_zero _ _ _
  · by_cases hint : i ∈ zone.interiorBuses
    · have hz1 : arbitraryAttackSwitch zone i = 1 := by rw [hzDef]; exact ite_eq_left hint
      rw [hz1, isConditionalSymBox_one_iff]; exact (hArb.2.1 i hint).2
    · have hz0 : arbitraryAttackSwitch zone i = 0 := by rw [hzDef]; exact ite_eq_right hint
      rw [hz0, (hArb.1 i hint).2]; exact isConditionalSymBox_self_zero _ _
  · rw [sparseAttackObjective_apply, hzDef, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr zone.interiorBuses_subset_zoneBuses]
    simp

/-- **Upper bound on optimal sparse attack cardinality**: any optimal solution `(zOpt, vOpt, θOpt)`
of the sparse AC FDI MINLP manipulates at most `zone.interiorBuses.card` buses. -/
theorem sparseAttackObjective_le_card_interiorBuses
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vArb θArb zOpt vOpt θOpt : Bus → ℝ}
    (hArb : IsArbitraryAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vArb θArb)
    (hMin : IsMinOn (fun p : (Bus → ℝ) × (Bus → ℝ) × (Bus → ℝ) ↦ sparseAttackObjective zone p.1)
      {p | IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix p.2.1 p.2.2 p.1}
      (zOpt, vOpt, θOpt)) :
    sparseAttackObjective zone zOpt ≤ (zone.interiorBuses.card : ℝ) := by
  obtain ⟨hSparseArb, hObjArb⟩ := isSparseAttackFeasible_of_isArbitraryAttackFeasible hArb
  have hLe := isMinOn_iff.mp hMin (arbitraryAttackSwitch zone, vArb, θArb) hSparseArb
  dsimp only at hLe
  linarith

/-- **Strict sparsity improvement**: whenever a feasible sparse attack leaves at least one interior
bus unselected (`∃ i₀ ∈ zone.interiorBuses, z i₀ = 0`), its objective is strictly smaller than the
arbitrary-attack count `zone.interiorBuses.card`. -/
theorem sparseAttackObjective_lt_card_interiorBuses_of_exists_zero
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde z : Bus → ℝ}
    (hFeas : IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z)
    {i₀ : Bus} (hi₀ : i₀ ∈ zone.interiorBuses) (hz₀ : z i₀ = 0) :
    sparseAttackObjective zone z < (zone.interiorBuses.card : ℝ) := by
  rw [sparseAttackObjective_eq_card_activeAttackBuses hFeas.1]
  have hSub := hFeas.activeAttackBuses_subset_interiorBuses
  have hNotMem : i₀ ∉ activeAttackBuses zone z := by
    rw [mem_activeAttackBuses_iff]; intro ⟨_, h1⟩; linarith
  have hStrict : (activeAttackBuses zone z).card < zone.interiorBuses.card :=
    Finset.card_lt_card ⟨hSub, fun hSup ↦ hNotMem (hSup hi₀)⟩
  exact_mod_cast hStrict

end ArbitraryVsSparse

section EffectiveSubzone

variable {Bus Branch : Type*} [DecidableEq Bus]

/-- Induced effective attack zone (Section IV, line 411) obtained by promoting all unselected
interior buses (`z i = 0`) into the fixed boundary `zone.zoneBuses \ activeAttackBuses zone z`
and restricting active zonal branches to those incident to at least one active bus. -/
noncomputable def effectiveAttackZone (zone : AttackZone Bus Branch)
    (grid : PiCircuitGrid Bus Branch) (z : Bus → ℝ) : AttackZone Bus Branch where
  zoneBuses := zone.zoneBuses
  boundaryBuses := zone.zoneBuses \ activeAttackBuses zone z
  zeroInjBuses := zone.zeroInjBuses ∩ activeAttackBuses zone z
  zoneBranches := @Finset.filter Branch
    (fun e ↦ grid.src e ∈ activeAttackBuses zone z ∨ grid.dst e ∈ activeAttackBuses zone z)
    (Classical.decPred _) zone.zoneBranches

/-- The interior buses of `effectiveAttackZone zone grid z` coincide with
`activeAttackBuses zone z`. -/
theorem interiorBuses_effectiveAttackZone (zone : AttackZone Bus Branch)
    (grid : PiCircuitGrid Bus Branch) (z : Bus → ℝ) :
    (effectiveAttackZone zone grid z).interiorBuses = activeAttackBuses zone z := by
  rw [AttackZone.interiorBuses_def]
  exact Finset.sdiff_sdiff_eq_self (activeAttackBuses_subset_zoneBuses zone z)

/-- Whenever `zone` is well-formed on `grid` and `activeAttackBuses zone z ⊆ zone.interiorBuses`,
`effectiveAttackZone zone grid z` is also well-formed on `grid`. -/
theorem effectiveAttackZone_isWellFormed {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid) {z : Bus → ℝ}
    (hSub : activeAttackBuses zone z ⊆ zone.interiorBuses) :
    (effectiveAttackZone zone grid z).IsWellFormed grid := by
  rw [AttackZone.isWellFormed_iff]
  refine ⟨Finset.sdiff_subset, ?_, ?_, ?_⟩
  · intro i hi
    rw [interiorBuses_effectiveAttackZone]
    exact (Finset.mem_inter.mp hi).2
  · intro e he
    have heZone : e ∈ zone.zoneBranches := (@Finset.mem_filter Branch _ (Classical.decPred _)
      zone.zoneBranches e).mp he |>.1
    exact ⟨hWF.src_mem_zoneBuses heZone, hWF.dst_mem_zoneBuses heZone⟩
  · intro e heNot
    rw [interiorBuses_effectiveAttackZone]
    by_cases heZone : e ∈ zone.zoneBranches
    · have hNotAct : ¬ (grid.src e ∈ activeAttackBuses zone z ∨
          grid.dst e ∈ activeAttackBuses zone z) := fun hOr ↦
        heNot ((@Finset.mem_filter Branch _ (Classical.decPred _) zone.zoneBranches e).mpr
          ⟨heZone, hOr⟩)
      push Not at hNotAct
      exact hNotAct
    · exact ⟨fun hSrc ↦ hWF.src_notMem_interiorBuses heZone (hSub hSrc),
        fun hDst ↦ hWF.dst_notMem_interiorBuses heZone (hSub hDst)⟩

end EffectiveSubzone

section SubzoneInvarianceAndStealth

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

/-- Every feasible sparse attack satisfies `IsOutsideInteriorFixed` on
`effectiveAttackZone zone grid z`. -/
theorem isOutsideInteriorFixed_effectiveAttackZone
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde z : Bus → ℝ}
    (hFeas : IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z) :
    IsOutsideInteriorFixed (effectiveAttackZone zone grid z) vFix θFix vTilde θTilde := by
  intro i hi
  rw [interiorBuses_effectiveAttackZone, mem_activeAttackBuses_iff, not_and] at hi
  by_cases hzMem : i ∈ zone.zoneBuses
  · exact hFeas.eq_fix_of_z_eq_zero ((hFeas.1 i hzMem).eq_zero_of_ne_one (hi hzMem))
  · exact ⟨hFeas.2.2.2.1 i hzMem, hFeas.2.2.2.2.2.1 i hzMem⟩

/-- **Stealthy AC attack vector from a feasible sparse MINLP solution**: combining any feasible
sparse attack `(vTilde, θTilde, z)` with the shunt-complete post-attack nodal injection updates
`repairedPostAttackActiveInj` and `repairedPostAttackReactiveInj` yields an `ACMeasurementSpace`
attack vector that preserves the nonlinear AC state-estimation residual identically and passes
residue-based Bad Data Detection (`PassesBDD`) at every threshold `τ`. -/
theorem stealthy_acAttackVector_of_isSparseAttackFeasible [Fintype Bus]
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {vLo vHi : Bus → ℝ} {M W : ℝ} {targetBranch : Branch}
    {vFix θFix vTilde θTilde z : Bus → ℝ}
    (hWF : zone.IsWellFormed grid)
    (hFeas : IsSparseAttackFeasible grid zone vLo vHi M W targetBranch vFix θFix vTilde θTilde z)
    (obs : ACMeasurementSpace Bus Branch) (τ : ℝ) :
    let pPre := grid.nodalActiveInj vFix θFix
    let qPre := grid.nodalReactiveInj vFix θFix
    let pPost := repairedPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde
    let qPost := repairedPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde
    let a := acAttackVector grid vFix θFix vTilde θTilde pPre qPre pPost qPost
    attackedResidual obs a (acMeasurementMap grid) (vTilde, θTilde) =
      measurementResidual obs (acMeasurementMap grid) (vFix, θFix) ∧
    (PassesBDD τ (attackedMeasurement obs a) (acMeasurementMap grid) (vTilde, θTilde) ↔
      PassesBDD τ obs (acMeasurementMap grid) (vFix, θFix)) := by
  intro pPre qPre pPost qPost a
  have hFix := isOutsideInteriorFixed_of_isSparseAttackFeasible hFeas
  have hp : ∀ m : Bus, pPost m - pPre m =
      grid.nodalActiveInj vTilde θTilde m - grid.nodalActiveInj vFix θFix m := fun m ↦ by
    rw [show pPost m = grid.nodalActiveInj vTilde θTilde m from
      repairedPostAttackActiveInj_eq_nodalActiveInj hWF hFix rfl]
  have hq : ∀ m : Bus, qPost m - qPre m =
      grid.nodalReactiveInj vTilde θTilde m - grid.nodalReactiveInj vFix θFix m := fun m ↦ by
    rw [show qPost m = grid.nodalReactiveInj vTilde θTilde m from
      repairedPostAttackReactiveInj_eq_nodalReactiveInj hWF hFix rfl]
  refine ⟨attackedResidual_acAttackVector grid obs vFix θFix vTilde θTilde pPre qPre pPost qPost
    hp hq, ?_⟩
  rw [passesBDD_def, passesBDD_def, ← attackedResidual_apply,
    attackedResidual_acAttackVector grid obs vFix θFix vTilde θTilde pPre qPre pPost qPost hp hq]

end SubzoneInvarianceAndStealth

/-! ### 4. Non-vacuous sparse vs. arbitrary attack witnesses -/

section SparseWitnesses

/-- Five-bus (`Fin 5`), four-branch (`Fin 4`) lossless inductive $\Pi$-circuit path
(`0 → 1 → 2 → 3 → 4`) with exterior normal bus `0`, boundary bus `1`, interior zero-injection
transit bus `2`, and interior non-zero injection buses `3, 4`. -/
def fiveBusPathGrid : PiCircuitGrid (Fin 5) (Fin 4) where
  src e := if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else 3
  dst e := if e = 0 then 1 else if e = 1 then 2 else if e = 2 then 3 else 4
  g _ := 0; b _ := -4; bc _ := 0; gShunt _ := 0; bShunt _ := 0

/-- Attack zone on `fiveBusPathGrid` with `zoneBuses = {1, 2, 3, 4}`, `boundaryBuses = {1}`,
`zeroInjBuses = {2}`, `zoneBranches = {1, 2, 3}`, and three interior buses `{2, 3, 4}`. -/
def fiveBusPathZone : AttackZone (Fin 5) (Fin 4) where
  zoneBuses := {1, 2, 3, 4}; boundaryBuses := {1}; zeroInjBuses := {2}; zoneBranches := {1, 2, 3}

/-- **Non-vacuous passive $\Pi$-circuit sparse vs. arbitrary AC FDI overload witness**: on
`fiveBusPathGrid` and `fiveBusPathZone` (`interiorBuses = {2, 3, 4}`, cardinality `3`) with target
branch `2` (`2 → 3`) and overload factor `W = √3 > 1`:
1. there exists a feasible **arbitrary attack** (`sparseAttackObjective = 3`);
2. there exists a strictly sparser feasible **sparse attack** (`z = (0, 0, 1, 1, 0)`) manipulating
   only `2` buses (`{2, 3}`), keeping bus `4` fixed at its pre-attack state, achieving exact
   `W = √3` active power overload on branch `2`, zero active and reactive injection at
   zero-injection bus `2`, exact BDD stealthiness (`PassesBDD`), and strict sparsity reduction
   `2 < 3`. -/
theorem sparseVsArbitraryOverload_witness :
    let grid := fiveBusPathGrid
    let zone := fiveBusPathZone
    let vLo : Fin 5 → ℝ := fun _ ↦ 4 / 5
    let vHi : Fin 5 → ℝ := fun _ ↦ 6 / 5
    let M : ℝ := Real.pi / 2
    let W : ℝ := Real.sqrt 3
    let vFix : Fin 5 → ℝ := fun i ↦ if i = 2 then Real.cos (Real.pi / 12) else 1
    let θFix : Fin 5 → ℝ :=
      fun i ↦ if i = 2 then -(Real.pi / 12) else if i = 3 then -(Real.pi / 6) else
        if i = 4 then -(Real.pi / 6) else 0
    (∃ vArb θArb : Fin 5 → ℝ,
      IsArbitraryAttackFeasible grid zone vLo vHi M W 2 vFix θFix vArb θArb) ∧
    (∃ (vSp θSp zSp : Fin 5 → ℝ),
      IsSparseAttackFeasible grid zone vLo vHi M W 2 vFix θFix vSp θSp zSp ∧
      sparseAttackObjective zone zSp = 2 ∧
      sparseAttackObjective zone zSp < (zone.interiorBuses.card : ℝ) ∧
      PassesBDD (1 / 100)
        (attackedMeasurement (acMeasurementMap grid (vFix, θFix))
          (acAttackVector grid vFix θFix vSp θSp
            (grid.nodalActiveInj vFix θFix) (grid.nodalReactiveInj vFix θFix)
            (repairedPostAttackActiveInj grid zone (grid.nodalActiveInj vFix θFix)
              vFix θFix vSp θSp)
            (repairedPostAttackReactiveInj grid zone (grid.nodalReactiveInj vFix θFix)
              vFix θFix vSp θSp)))
        (acMeasurementMap grid) (vSp, θSp)) := by
  intro grid zone vLo vHi M W vFix θFix
  have hPiPos : 0 < Real.pi := Real.pi_pos
  have hSqrt3Lo : (8 / 5 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hSqrt3Hi : Real.sqrt 3 ≤ 12 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hCosPi12Bounds : 4 / 5 ≤ Real.cos (Real.pi / 12) ∧ Real.cos (Real.pi / 12) ≤ 6 / 5 := by
    have hLe1 : Real.cos (Real.pi / 12) ≤ 1 := Real.cos_le_one _
    have hGe : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / 12) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_div_six] at hGe
    exact ⟨by linarith, by linarith⟩
  have hPreFlow2 : grid.branchActiveFrom vFix θFix 2 = 1 := by
    rw [PiCircuitGrid.branchActiveFrom_apply, polarActiveFlow_def]
    have hEq : grid.g 2 * vFix (grid.src 2) ^ 2 -
        grid.g 2 * vFix (grid.src 2) * vFix (grid.dst 2) *
          Real.cos (θFix (grid.src 2) - θFix (grid.dst 2)) -
        grid.b 2 * vFix (grid.src 2) * vFix (grid.dst 2) *
          Real.sin (θFix (grid.src 2) - θFix (grid.dst 2)) =
        2 * (2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12)) := by
      dsimp [grid, fiveBusPathGrid, vFix, θFix]
      norm_num [show -(Real.pi / 12) - -(Real.pi / 6) = Real.pi / 12 by ring]
      ring
    rw [hEq, ← Real.sin_two_mul, show 2 * (Real.pi / 12) = Real.pi / 6 by ring,
      Real.sin_pi_div_six]
    norm_num
  let vSp : Fin 5 → ℝ := fun i ↦ if i = 2 then Real.cos (Real.pi / 6) else 1
  let θSp : Fin 5 → ℝ :=
    fun i ↦ if i = 2 then -(Real.pi / 6) else if i = 3 then -(Real.pi / 3) else
      if i = 4 then -(Real.pi / 6) else 0
  let zSp : Fin 5 → ℝ := fun i ↦ if i = 2 ∨ i = 3 then 1 else 0
  have hOutFix : IsOutsideInteriorFixed zone vFix θFix vSp θSp := by
    intro i hi
    fin_cases i
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
  have hZero2 : grid.nodalActiveInj vSp θSp 2 = 0 ∧ grid.nodalReactiveInj vSp θSp 2 = 0 := by
    refine ⟨?_, ?_⟩
    · simp only [PiCircuitGrid.nodalActiveInj_apply, Fin.sum_univ_four,
        PiCircuitGrid.branchActiveFrom_apply, PiCircuitGrid.branchActiveTo_apply,
        polarActiveFlow_def, grid, fiveBusPathGrid, vSp, θSp]
      norm_num [show -(Real.pi / 6) - 0 = -(Real.pi / 6) by ring,
        show -(Real.pi / 6) - -(Real.pi / 3) = Real.pi / 6 by ring, Real.sin_neg]
    · simp only [PiCircuitGrid.nodalReactiveInj_apply, Fin.sum_univ_four,
        PiCircuitGrid.branchReactiveFrom_apply, PiCircuitGrid.branchReactiveTo_apply,
        polarReactiveFlow_def, grid, fiveBusPathGrid, vSp, θSp]
      norm_num [show -(Real.pi / 6) - 0 = -(Real.pi / 6) by ring,
        show -(Real.pi / 6) - -(Real.pi / 3) = Real.pi / 6 by ring, Real.cos_neg]; ring
  have hPostFlow2 : grid.branchActiveFrom vSp θSp 2 = W * grid.branchActiveFrom vFix θFix 2 := by
    rw [hPreFlow2, PiCircuitGrid.branchActiveFrom_apply, polarActiveFlow_def]
    have hEq : grid.g 2 * vSp (grid.src 2) ^ 2 -
        grid.g 2 * vSp (grid.src 2) * vSp (grid.dst 2) *
          Real.cos (θSp (grid.src 2) - θSp (grid.dst 2)) -
        grid.b 2 * vSp (grid.src 2) * vSp (grid.dst 2) *
          Real.sin (θSp (grid.src 2) - θSp (grid.dst 2)) =
        4 * Real.cos (Real.pi / 6) * Real.sin (Real.pi / 6) := by
      dsimp [grid, fiveBusPathGrid, vSp, θSp]
      norm_num [show -(Real.pi / 6) - -(Real.pi / 3) = Real.pi / 6 by ring]
    rw [hEq, Real.cos_pi_div_six, Real.sin_pi_div_six]
    dsimp [W]
    ring
  have hAngBds : ∀ e ∈ zone.zoneBranches,
      -(Real.pi / 6) ≤ θSp (grid.src e) - θSp (grid.dst e) ∧
        θSp (grid.src e) - θSp (grid.dst e) ≤ Real.pi / 6 := by
    intro e he
    fin_cases e
    · exact absurd he (by decide)
    · change -(Real.pi / 6) ≤ (0 : ℝ) - -(Real.pi / 6) ∧
        (0 : ℝ) - -(Real.pi / 6) ≤ Real.pi / 6
      constructor <;> linarith
    · change -(Real.pi / 6) ≤ -(Real.pi / 6) - -(Real.pi / 3) ∧
        -(Real.pi / 6) - -(Real.pi / 3) ≤ Real.pi / 6
      constructor <;> linarith
    · change -(Real.pi / 6) ≤ -(Real.pi / 3) - -(Real.pi / 6) ∧
        -(Real.pi / 3) - -(Real.pi / 6) ≤ Real.pi / 6
      constructor <;> linarith
  have hArb : IsArbitraryAttackFeasible grid zone vLo vHi M W 2 vFix θFix vSp θSp := by
    refine ⟨hOutFix, ?_, hAngBds, ?_, hPostFlow2⟩
    · intro i _
      refine ⟨?_, ?_⟩
      · fin_cases i
        · change 4 / 5 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 6 / 5; norm_num
        · change 4 / 5 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 6 / 5; norm_num
        · change 4 / 5 ≤ Real.cos (Real.pi / 6) ∧ Real.cos (Real.pi / 6) ≤ 6 / 5
          rw [Real.cos_pi_div_six]; exact ⟨by linarith, by linarith⟩
        · change 4 / 5 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 6 / 5; norm_num
        · change 4 / 5 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 6 / 5; norm_num
      · fin_cases i
        · change |(0 : ℝ)| ≤ M; simp [M]; linarith
        · change |(0 : ℝ)| ≤ M; simp [M]; linarith
        · change |-(Real.pi / 6)| ≤ M
          rw [abs_neg, abs_of_pos (by linarith)]; dsimp [M]; linarith
        · change |-(Real.pi / 3)| ≤ M
          rw [abs_neg, abs_of_pos (by linarith)]; dsimp [M]; linarith
        · change |-(Real.pi / 6)| ≤ M
          rw [abs_neg, abs_of_pos (by linarith)]; dsimp [M]; linarith
    · intro i hi
      rw [Finset.mem_singleton.mp hi]
      exact hZero2
  have hSparse : IsSparseAttackFeasible grid zone vLo vHi M W 2 vFix θFix vSp θSp zSp := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hAngBds, hArb.2.2.2.1, hPostFlow2⟩
    · intro i _; fin_cases i
      · exact isBinary_zero
      · exact isBinary_zero
      · exact isBinary_one
      · exact isBinary_one
      · exact isBinary_zero
    · intro i hi; fin_cases i
      · rfl
      · rfl
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
    · intro i _
      fin_cases i
      · change IsConditionalBox (4 / 5) (6 / 5) 1 1 0
        rw [isConditionalBox_iff]; norm_num
      · change IsConditionalBox (4 / 5) (6 / 5) 1 1 0
        rw [isConditionalBox_iff]; norm_num
      · change IsConditionalBox (4 / 5) (6 / 5) (Real.cos (Real.pi / 12))
          (Real.cos (Real.pi / 6)) 1
        rw [isConditionalBox_iff, Real.cos_pi_div_six]; constructor <;> linarith
      · change IsConditionalBox (4 / 5) (6 / 5) 1 1 1
        rw [isConditionalBox_iff]; norm_num
      · change IsConditionalBox (4 / 5) (6 / 5) 1 1 0
        rw [isConditionalBox_iff]; norm_num
    · intro i hi; fin_cases i
      · rfl
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
    · intro i _
      fin_cases i
      · change IsConditionalSymBox M 0 0 0; exact isConditionalSymBox_self_zero M 0
      · change IsConditionalSymBox M 0 0 0; exact isConditionalSymBox_self_zero M 0
      · change IsConditionalSymBox M (-(Real.pi / 12)) (-(Real.pi / 6)) 1
        rw [isConditionalSymBox_iff]; dsimp [M]; constructor <;> linarith
      · change IsConditionalSymBox M (-(Real.pi / 6)) (-(Real.pi / 3)) 1
        rw [isConditionalSymBox_iff]; dsimp [M]; constructor <;> linarith
      · change IsConditionalSymBox M (-(Real.pi / 6)) (-(Real.pi / 6)) 0
        exact isConditionalSymBox_self_zero M (-(Real.pi / 6))
    · intro i hi; fin_cases i
      · rfl
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
  have hObj2 : sparseAttackObjective zone zSp = 2 := by
    change ∑ i ∈ ({1, 2, 3, 4} : Finset (Fin 5)), zSp i = 2
    simp [zSp]; norm_cast
  have hWF : zone.IsWellFormed grid := by
    rw [AttackZone.isWellFormed_iff]
    refine ⟨by decide, by decide, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · fin_cases e
      · exact absurd he (by decide)
      · decide
      · decide
      · decide
    · fin_cases e
      · decide
      · exact absurd (by decide) he
      · exact absurd (by decide) he
      · exact absurd (by decide) he
  have hStealth := (stealthy_acAttackVector_of_isSparseAttackFeasible hWF hSparse
    (acMeasurementMap grid (vFix, θFix)) (1 / 100)).2.mpr
    (passesBDD_self (by norm_num) (acMeasurementMap grid) (vFix, θFix))
  refine ⟨⟨vSp, θSp, hArb⟩, vSp, θSp, zSp, hSparse, hObj2,
    sparseAttackObjective_lt_card_interiorBuses_of_exists_zero hSparse (i₀ := (4 : Fin 5))
      (by decide) rfl,
    hStealth⟩

/-- **IEEE 57-bus Section IV attack-zone cardinality reduction witness**: for the `21`-bus attack
zone `{20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 56, 57}` with
`4` boundary buses `{20, 27, 38, 56}` and sparse selection `{21, 22, 23, 25}`, the arbitrary
attack manipulates `17` interior buses whereas the sparse attack manipulates `4` buses
(`4 < 17`). -/
theorem ieee57ZoneCardinalityReduction_witness :
    let zoneBuses : Finset ℕ :=
      {20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 56, 57}
    let boundaryBuses : Finset ℕ := {20, 27, 38, 56}
    let sparseSelected : Finset ℕ := {21, 22, 23, 25}
    zoneBuses.card = 21 ∧
    boundaryBuses ⊆ zoneBuses ∧
    boundaryBuses.card = 4 ∧
    (zoneBuses \ boundaryBuses).card = 17 ∧
    sparseSelected ⊆ zoneBuses \ boundaryBuses ∧
    sparseSelected.card = 4 ∧
    sparseSelected.card < (zoneBuses \ boundaryBuses).card := by
  decide

end SparseWitnesses

end Papers.arxiv_2409_18331
