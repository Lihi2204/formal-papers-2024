module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaike van Twiller, Agnieszka Sivertsen,
   Rune M. Jensen, Kent H. Andersen, "An Efficient Integer Programming Model for Solving the
   Master Planning Problem of Container Vessel Stowage", arXiv:2408.08224,
   https://arxiv.org/abs/2408.08224v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Sets, and Parameters of the Master Planning Problem (MPP)

Formalizes the domain sets, vessel geometry, cargo demand parameters, capacity limits, crane
makespan limits, and hydrostatic trim and bending-moment bounds for the multi-port Master Planning
Problem (MPP) of container vessel stowage from `arXiv:2408.08224v1` (Section 4.1).

## Main declarations

- `Papers.arxiv_2408_08224.CargoLength`: container lengths $20'$ and $40'$ (`CL`) and TEU volumes
  `teuVolume` ($V_{20'} = 1$, $V_{40'} = 2$).
- `Papers.arxiv_2408_08224.Transport`, `onboardTransports`, `dischargeTransports`,
  `loadTransports`, `moveTransports`: origin-destination port pairs $(i, j)$ with $i < j$ (`TR`),
  onboard transports $\mathrm{TR}^{\mathrm{OB}}_p$, discharge transports
  $\mathrm{TR}^{\mathrm{D}}_p$, load transports $\mathrm{TR}^{\mathrm{L}}_p$, and combined move
  transports $\mathrm{TR}^{\mathrm{M}}_p$.
- `Papers.arxiv_2408_08224.Block`, `adjacentBayPairs`, `foreBays`: stowage blocks
  $(b, k)$ with $k \in \mathrm{BL}_b = \{1, \dots, \mathrm{HC}_b - 1\}$, adjacent bay pairs $B'$,
  and fore-side bay sets $B^{\mathrm{fore}}_b$.
- `Papers.arxiv_2408_08224.MPPInstance`, `estCraneOps`, `estMaxMoves`, `maxCraneMakespan`,
  `loadPorts`, `lcgLowerFromHydro`, `lcgUpperFromHydro`, `bmLowerFromHydro`, `bmUpperFromHydro`,
  `bmLowerFromHydroLiteral`, `bmUpperFromHydroLiteral`, `bmLowerFromHydro_ne_literal`:
  problem parameters, crane workload approximations, and hydrostatic bound formulas.
- `Papers.arxiv_2408_08224.sum_onboardTransports_eq_sum_legSpan`: exact double-counting identity
  relating total onboard block-legs across ports to voyage leg spans $j - i$.

## Source correspondence

- `sections/04_model.tex`: MPP sets, parameters, and hydrostatic limits (Section 4.1
  and Section 4.2, p. 6; Section 4.3, p. 7 for `\hat{O}^k`).

## Formalization Notes

- Section 4.2: the displayed equations print
  $(W^{\mathrm{tw}}_b + W^{\mathrm{lsw}}_b)$ indexed by the target bay $b$ inside
  $\sum_{b' \in B^{\mathrm{fore}}_b} \mathrm{LD}^{b'}_b (\dots)$, whereas the prose and physics
  require each fore-side bay $b'$'s tank and lightship weights
  $(W^{\mathrm{tw}}_{b'} + W^{\mathrm{lsw}}_{b'})$. `bmLowerFromHydro` / `bmUpperFromHydro` use
  `b'` while `bmLowerFromHydroLiteral` / `bmUpperFromHydroLiteral` record the literal printed
  expression and `bmLowerFromHydro_ne_literal` exhibits their divergence (`-10 ≠ 0`).
-/

@[expose] public section

namespace Papers.arxiv_2408_08224

/-! ### Container Lengths and TEU Volumes -/

/-- Standard container lengths $\mathrm{CL} = \{20', 40'\}$ considered in the master planning
problem. -/
inductive CargoLength : Type
  | ft20
  | ft40
  deriving DecidableEq, Repr

namespace CargoLength

/-- Fintype instance enumerating `{20', 40'}`. -/
instance instFintype : Fintype CargoLength where
  elems := {.ft20, .ft40}
  complete l := by cases l <;> simp

/-- Twenty-foot equivalent unit (TEU) volume $V_l \in \mathbb{R}$ ($1$ TEU for $20'$, $2$ TEUs for
$40'$). -/
def teuVolume : CargoLength → ℝ
  | .ft20 => 1
  | .ft40 => 2

/-- Natural-number TEU volume $V_l \in \mathbb{N}$ ($1$ for $20'$, $2$ for $40'$). -/
def teuVolumeNat : CargoLength → ℕ
  | .ft20 => 1
  | .ft40 => 2

/-- Definitional unfolding of `CargoLength.teuVolume`. -/
lemma teuVolume_def (l : CargoLength) :
    teuVolume l = match l with | .ft20 => 1 | .ft40 => 2 := by
  cases l <;> rfl

/-- TEU volume of a $20'$ container is $1$. -/
@[simp, grind =]
lemma teuVolume_ft20 : teuVolume .ft20 = 1 := rfl

/-- TEU volume of a $40'$ container is $2$. -/
@[simp, grind =]
lemma teuVolume_ft40 : teuVolume .ft40 = 2 := rfl

/-- Natural-number TEU volume of a $20'$ container is $1$. -/
@[simp, grind =]
lemma teuVolumeNat_ft20 : teuVolumeNat .ft20 = 1 := rfl

/-- Natural-number TEU volume of a $40'$ container is $2$. -/
@[simp, grind =]
lemma teuVolumeNat_ft40 : teuVolumeNat .ft40 = 2 := rfl

/-- Casting `teuVolumeNat` to `ℝ` recovers `teuVolume`. -/
@[simp, grind =]
lemma natCast_teuVolumeNat (l : CargoLength) : (teuVolumeNat l : ℝ) = teuVolume l := by
  cases l <;> norm_num

/-- Every container length has non-negative TEU volume. -/
lemma teuVolume_nonneg (l : CargoLength) : 0 ≤ teuVolume l := by
  cases l <;> norm_num

/-- Every container length has strictly positive TEU volume. -/
lemma teuVolume_pos (l : CargoLength) : 0 < teuVolume l := by
  cases l <;> norm_num

end CargoLength

/-! ### Boolean Indicator Casts -/

/-- Real indicator value (`1` for `true`, `0` for `false`) of a binary decision variable. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Definitional unfolding of `boolToReal`. -/
lemma boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := rfl

/-- `boolToReal true = 1`. -/
@[simp, grind =]
lemma boolToReal_true : boolToReal true = 1 := rfl

/-- `boolToReal false = 0`. -/
@[simp, grind =]
lemma boolToReal_false : boolToReal false = 0 := rfl

/-- Every binary indicator has non-negative real value. -/
lemma boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num

/-- Every binary indicator has real value at most `1`. -/
lemma boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num

/-! ### Port Sets, Transports, Bays, and Blocks (`tab:sets`) -/

/-- Origin-destination transport pair $(i, j) \in \mathrm{TR} = \{(i, j) \in P^2 \mid i < j\}$ on a
voyage with ports $P = \{0, 1, \dots, n\}$. -/
abbrev Transport (n : ℕ) : Type :=
  {tr : Fin (n + 1) × Fin (n + 1) // tr.1 < tr.2}

/-- Origin port of load (POL) of a transport pair. -/
def Transport.pol {n : ℕ} (tr : Transport n) : Fin (n + 1) := tr.1.1

/-- Destination port of discharge (POD) of a transport pair. -/
def Transport.pod {n : ℕ} (tr : Transport n) : Fin (n + 1) := tr.1.2

/-- Every transport pair satisfies `tr.pol < tr.pod`. -/
lemma Transport.pol_lt_pod {n : ℕ} (tr : Transport n) : tr.pol < tr.pod := tr.2

/-- Ports $P^j_i = \{p \in P \mid i \le p \le j\}$ between ports $i$ and $j$. -/
def portsBetween (n : ℕ) (i j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun p ↦ i ≤ p ∧ p ≤ j

/-- Membership characterization for `portsBetween`. -/
@[simp, grind =]
lemma mem_portsBetween_iff {n : ℕ} {i j p : Fin (n + 1)} :
    p ∈ portsBetween n i j ↔ i ≤ p ∧ p ≤ j := by
  simp [portsBetween]

/-- Onboard transports $\mathrm{TR}^{\mathrm{OB}}_p = \{(i, j) \in \mathrm{TR} \mid i \le p < j\}$
upon departure from port $p$. -/
def onboardTransports (n : ℕ) (p : Fin (n + 1)) : Finset (Transport n) :=
  Finset.univ.filter fun tr ↦ tr.1.1 ≤ p ∧ p < tr.1.2

/-- Membership characterization for `onboardTransports`. -/
@[simp, grind =]
lemma mem_onboardTransports_iff {n : ℕ} {p : Fin (n + 1)} {tr : Transport n} :
    tr ∈ onboardTransports n p ↔ tr.1.1 ≤ p ∧ p < tr.1.2 := by
  simp [onboardTransports]

/-- Discharge transports $\mathrm{TR}^{\mathrm{D}}_p = \{(i, p) \in \mathrm{TR} \mid i < p\}$ at
port $p$. -/
def dischargeTransports (n : ℕ) (p : Fin (n + 1)) : Finset (Transport n) :=
  Finset.univ.filter fun tr ↦ tr.1.2 = p

/-- Membership characterization for `dischargeTransports`. -/
@[simp, grind =]
lemma mem_dischargeTransports_iff {n : ℕ} {p : Fin (n + 1)} {tr : Transport n} :
    tr ∈ dischargeTransports n p ↔ tr.1.2 = p := by
  simp [dischargeTransports]

/-- Load transports $\mathrm{TR}^{\mathrm{L}}_p = \{(p, j) \in \mathrm{TR} \mid p < j\}$ at port
$p$. -/
def loadTransports (n : ℕ) (p : Fin (n + 1)) : Finset (Transport n) :=
  Finset.univ.filter fun tr ↦ tr.1.1 = p

/-- Membership characterization for `loadTransports`. -/
@[simp, grind =]
lemma mem_loadTransports_iff {n : ℕ} {p : Fin (n + 1)} {tr : Transport n} :
    tr ∈ loadTransports n p ↔ tr.1.1 = p := by
  simp [loadTransports]

/-- Load or discharge transports $\mathrm{TR}^{\mathrm{M}}_p = \mathrm{TR}^{\mathrm{L}}_p \cup
\mathrm{TR}^{\mathrm{D}}_p$ handled at port $p$. -/
def moveTransports (n : ℕ) (p : Fin (n + 1)) : Finset (Transport n) :=
  loadTransports n p ∪ dischargeTransports n p

/-- Membership characterization for `moveTransports`. -/
@[simp, grind =]
lemma mem_moveTransports_iff {n : ℕ} {p : Fin (n + 1)} {tr : Transport n} :
    tr ∈ moveTransports n p ↔ tr.1.1 = p ∨ tr.1.2 = p := by
  simp [moveTransports]

/-- Load and discharge transports at a fixed port $p$ are disjoint. -/
lemma disjoint_loadTransports_dischargeTransports (n : ℕ) (p : Fin (n + 1)) :
    Disjoint (loadTransports n p) (dischargeTransports n p) := by
  rw [Finset.disjoint_left]
  intro tr hL hD
  have h1 : tr.1.1 = p := mem_loadTransports_iff.mp hL
  have h2 : tr.1.2 = p := mem_dischargeTransports_iff.mp hD
  have hlt : tr.1.1 < tr.1.2 := tr.2
  omega

/-- Vessel stowage block $(b, k)$ where $b \in B$ is a bay and
$k \in \mathrm{BL}_b = \{1, \dots, \mathrm{HC}_b - 1\}$ is a block index in bay $b$. -/
abbrev Block (m : ℕ) (hc : Fin m → ℕ) : Type :=
  (b : Fin m) × Fin (hc b - 1)

/-- Adjacent bay pairs $B' = \{(b_1, b_2) \in B^2 \mid b_1 + 1 = b_2\}$ where two quay cranes
cannot operate simultaneously. -/
def adjacentBayPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun bp ↦ bp.1.1 + 1 = bp.2.1

/-- Membership characterization for `adjacentBayPairs`. -/
@[simp, grind =]
lemma mem_adjacentBayPairs_iff {m : ℕ} {bp : Fin m × Fin m} :
    bp ∈ adjacentBayPairs m ↔ bp.1.1 + 1 = bp.2.1 := by
  simp [adjacentBayPairs]

/-- Bays positioned on the fore side of bay $b$, $B^{\mathrm{fore}}_b = \{b' \in B \mid b' \le b\}$.
-/
def foreBays (m : ℕ) (b : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun b' ↦ b' ≤ b

/-- Membership characterization for `foreBays`. -/
@[simp, grind =]
lemma mem_foreBays_iff {m : ℕ} {b b' : Fin m} :
    b' ∈ foreBays m b ↔ b' ≤ b := by
  simp [foreBays]

/-- Double-counting identity for onboard transports: summing any weight `f tr` over all ports
$p \in P$ and onboard transports $tr = (i, j) \in \mathrm{TR}^{\mathrm{OB}}_p$ equals summing
$(j - i) \cdot f(i, j)$ over all transport pairs $(i, j) \in \mathrm{TR}$. -/
theorem sum_onboardTransports_eq_sum_legSpan {α : Type*} [AddCommMonoid α]
    (n : ℕ) (f : Transport n → α) :
    ∑ p : Fin (n + 1), ∑ tr ∈ onboardTransports n p, f tr =
      ∑ tr : Transport n, (tr.1.2.1 - tr.1.1.1) • f tr := by
  classical
  have hswap :
      ∑ p : Fin (n + 1), ∑ tr ∈ onboardTransports n p, f tr =
        ∑ tr : Transport n,
          ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ tr.1.1 ≤ p ∧ p < tr.1.2), f tr := by
    simp only [onboardTransports, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  rw [Finset.sum_const]
  congr 1
  have hbij :
      (Finset.univ.filter (fun p : Fin (n + 1) ↦ tr.1.1 ≤ p ∧ p < tr.1.2)).card =
        (Finset.range (tr.1.2.1 - tr.1.1.1)).card := by
    refine Finset.card_bij (fun p _ ↦ p.1 - tr.1.1.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hp
      exact Finset.mem_range.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hp₁ hp₂
      exact Fin.ext (by omega)
    · intro d hd
      have hdt : d < tr.1.2.1 - tr.1.1.1 := Finset.mem_range.mp hd
      have hkn : tr.1.1.1 + d < n + 1 := by have := tr.1.2.2; omega
      refine ⟨⟨tr.1.1.1 + d, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨show tr.1.1.1 ≤ tr.1.1.1 + d by omega, show tr.1.1.1 + d < tr.1.2.1 by omega⟩⟩,
        Nat.add_sub_cancel_left _ _⟩
  rw [hbij, Finset.card_range]

/-! ### Master Planning Problem Parameters (`tab:params`) -/

/-- Instance data and parameters for the multi-port Master Planning Problem on a voyage with
ports $P = \{0, 1, \dots, n\}$ and $m$ bays. -/
structure MPPInstance (n m : ℕ) : Type where
  /-- Number of hatch covers $\mathrm{HC}_b$ in bay $b$. -/
  hatchCovers : Fin m → ℕ
  /-- Regular cargo demand $D^l_{i,j}$ (number of containers) for transport $(i, j)$ and length $l$.
  -/
  regDemand : Transport n → CargoLength → ℕ
  /-- Reefer cargo demand $R^l_{i,j}$ (number of containers) for transport $(i, j)$ and length $l$.
  -/
  reeferDemand : Transport n → CargoLength → ℕ
  /-- Average container weight $\bar{W}_{i,j}$ (tonnes) for transport $(i, j)$. -/
  avgWeight : Transport n → ℝ
  /-- Average longitudinal position $L_b$ (meters) of bay $b$. -/
  bayMidPos : Fin m → ℝ
  /-- Fore longitudinal position $F_b$ (meters) of bay $b$. -/
  bayForePos : Fin m → ℝ
  /-- Longitudinal distance $\mathrm{LD}^{b'}_b$ (meters) between $L_{b'}$ and $F_b$. -/
  longDist : Fin m → Fin m → ℝ
  /-- Centre of buoyancy / buoyancy force $Z_{p,b}$ at departure from port $p$ in bay $b$. -/
  buoyancy : Fin (n + 1) → Fin m → ℝ
  /-- Slot capacity $C^k_V$ (TEU) of block $k$. -/
  volCap : Block m hatchCovers → ℝ
  /-- Reefer plug capacity $C^k_R$ (containers) of block $k$. -/
  reeferCap : Block m hatchCovers → ℝ
  /-- Weight capacity $C^k_W$ (tonnes) of block $k$. -/
  weightCap : Block m hatchCovers → ℝ
  /-- Data-provided maximum crane makespan $Y_p$ (moves) at port $p$. -/
  maxLongCrane : Fin (n + 1) → ℝ
  /-- Lower bound $\underline{\mathrm{LCG}}_p$ on longitudinal centre of gravity moment at port $p$.
  -/
  lcgLower : Fin (n + 1) → ℝ
  /-- Upper bound $\overline{\mathrm{LCG}}_p$ on longitudinal centre of gravity moment at port $p$.
  -/
  lcgUpper : Fin (n + 1) → ℝ
  /-- Lower bound $\underline{\mathrm{BM}}_b$ on bending moment at bay $b$. -/
  bmLower : Fin m → ℝ
  /-- Upper bound $\overline{\mathrm{BM}}_b$ on bending moment at bay $b$. -/
  bmUpper : Fin m → ℝ
  /-- Big-$M$ linking constant for indicator constraints. -/
  bigM : ℝ

namespace MPPInstance

variable {n m : ℕ}

/-- Estimated crane operations $\hat{O}^k = C^k_V / 1.5$ for block $k$, assuming an equal mix of
$20'$ and $40'$ containers. -/
noncomputable def estCraneOps (inst : MPPInstance n m) (bk : Block m inst.hatchCovers) : ℝ :=
  inst.volCap bk / 1.5

/-- Definitional unfolding of `estCraneOps`. -/
lemma estCraneOps_def (inst : MPPInstance n m) (bk : Block m inst.hatchCovers) :
    inst.estCraneOps bk = inst.volCap bk / 1.5 := rfl

/-- Expected number of container moves $\hat{Y}_p = \max_k (C^k_V / 1.5)$ of the largest block
(floored at `0` when no blocks are present). -/
noncomputable def estMaxMoves (inst : MPPInstance n m) : ℝ :=
  Finset.univ.fold max 0 inst.estCraneOps

/-- Every block satisfies `estCraneOps bk ≤ estMaxMoves`. -/
lemma estCraneOps_le_estMaxMoves (inst : MPPInstance n m) (bk : Block m inst.hatchCovers) :
    inst.estCraneOps bk ≤ inst.estMaxMoves :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨bk, Finset.mem_univ bk, le_rfl⟩)

/-- Maximum crane makespan $\overline{Y}_p = \max(Y_p, \hat{Y}_p)$ at port $p$. -/
noncomputable def maxCraneMakespan (inst : MPPInstance n m) (p : Fin (n + 1)) : ℝ :=
  max (inst.maxLongCrane p) inst.estMaxMoves

/-- Definitional unfolding of `maxCraneMakespan`. -/
lemma maxCraneMakespan_def (inst : MPPInstance n m) (p : Fin (n + 1)) :
    inst.maxCraneMakespan p = max (inst.maxLongCrane p) inst.estMaxMoves := rfl

/-- Data crane bound is dominated by `maxCraneMakespan`. -/
lemma maxLongCrane_le_maxCraneMakespan (inst : MPPInstance n m) (p : Fin (n + 1)) :
    inst.maxLongCrane p ≤ inst.maxCraneMakespan p :=
  le_max_left _ _

/-- Estimated single-block crane workload is dominated by `maxCraneMakespan`. -/
lemma estCraneOps_le_maxCraneMakespan (inst : MPPInstance n m) (p : Fin (n + 1))
    (bk : Block m inst.hatchCovers) :
    inst.estCraneOps bk ≤ inst.maxCraneMakespan p :=
  (inst.estCraneOps_le_estMaxMoves bk).trans (le_max_right _ _)

/-- Load ports $\mathrm{LP}^{n-1}_1 = \{p \in P^{n-1}_1 \mid \sum_{tr \in \mathrm{TR}^L_p}
\sum_{l \in \mathrm{CL}} (D^l_{tr} + R^l_{tr}) > 0\}$ where cargo is loaded. -/
def loadPorts (inst : MPPInstance n m) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun p ↦
    1 ≤ p.1 ∧ p.1 ≤ n - 1 ∧
      0 < ∑ tr ∈ loadTransports n p, ∑ l : CargoLength,
        (inst.regDemand tr l + inst.reeferDemand tr l)

/-- Membership characterization for `loadPorts`. -/
@[simp, grind =]
lemma mem_loadPorts_iff (inst : MPPInstance n m) {p : Fin (n + 1)} :
    p ∈ inst.loadPorts ↔
      1 ≤ p.1 ∧ p.1 ≤ n - 1 ∧
        0 < ∑ tr ∈ loadTransports n p, ∑ l : CargoLength,
          (inst.regDemand tr l + inst.reeferDemand tr l) := by
  simp [loadPorts]

end MPPInstance

/-! ### Hydrostatic Trim and Bending Moment Bound Formulas (`for:trim_lb`–`bm_ub`) -/

/-- Lower LCG bound $\underline{\mathrm{LCG}}_p = d_p (\mathrm{lcb}(d_p) -
\overline{t}/\mathrm{trf}(d_p)) - \sum_{b \in B} L_b (W^{\mathrm{tw}}_b + W^{\mathrm{lsw}}_b)$.
-/
noncomputable def lcgLowerFromHydro {m : ℕ} (d lcb trf trimUpper : ℝ)
    (bayMid tankWt lightshipWt : Fin m → ℝ) : ℝ :=
  d * (lcb - trimUpper / trf) - ∑ b : Fin m, bayMid b * (tankWt b + lightshipWt b)

/-- Upper LCG bound $\overline{\mathrm{LCG}}_p = d_p (\mathrm{lcb}(d_p) -
\underline{t}/\mathrm{trf}(d_p)) - \sum_{b \in B} L_b (W^{\mathrm{tw}}_b + W^{\mathrm{lsw}}_b)$.
-/
noncomputable def lcgUpperFromHydro {m : ℕ} (d lcb trf trimLower : ℝ)
    (bayMid tankWt lightshipWt : Fin m → ℝ) : ℝ :=
  d * (lcb - trimLower / trf) - ∑ b : Fin m, bayMid b * (tankWt b + lightshipWt b)

/-- When displacement $d \ge 0$, trim factor $\mathrm{trf} > 0$, and
$\underline{t} \le \overline{t}$, the hydrostatic LCG interval is non-empty:
$\underline{\mathrm{LCG}}_p \le \overline{\mathrm{LCG}}_p$. -/
theorem lcgLowerFromHydro_le_lcgUpperFromHydro {m : ℕ} {d lcb trf trimLower trimUpper : ℝ}
    (hd : 0 ≤ d) (htrf : 0 < trf) (htrim : trimLower ≤ trimUpper)
    (bayMid tankWt lightshipWt : Fin m → ℝ) :
    lcgLowerFromHydro d lcb trf trimUpper bayMid tankWt lightshipWt ≤
      lcgUpperFromHydro d lcb trf trimLower bayMid tankWt lightshipWt := by
  unfold lcgLowerFromHydro lcgUpperFromHydro
  have hdiv : trimLower / trf ≤ trimUpper / trf := div_le_div_of_nonneg_right htrim htrf.le
  have hmul : d * (lcb - trimUpper / trf) ≤ d * (lcb - trimLower / trf) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  linarith

/-- Lower bending moment bound $\underline{\mathrm{BM}}_b = \underline{\mathrm{bm}}_b -
\sum_{b' \in B^{\mathrm{fore}}_b} \mathrm{LD}^{b'}_b (W^{\mathrm{tw}}_{b'} + W^{\mathrm{lsw}}_{b'})$
using each fore-side bay $b'$'s tank and lightship weights. -/
def bmLowerFromHydro {m : ℕ} (bmRaw : Fin m → ℝ) (longDist : Fin m → Fin m → ℝ)
    (tankWt lightshipWt : Fin m → ℝ) (b : Fin m) : ℝ :=
  bmRaw b - ∑ b' ∈ foreBays m b, longDist b' b * (tankWt b' + lightshipWt b')

/-- Upper bending moment bound $\overline{\mathrm{BM}}_b = \overline{\mathrm{bm}}_b -
\sum_{b' \in B^{\mathrm{fore}}_b} \mathrm{LD}^{b'}_b (W^{\mathrm{tw}}_{b'} + W^{\mathrm{lsw}}_{b'})$
using each fore-side bay $b'$'s tank and lightship weights. -/
def bmUpperFromHydro {m : ℕ} (bmRaw : Fin m → ℝ) (longDist : Fin m → Fin m → ℝ)
    (tankWt lightshipWt : Fin m → ℝ) (b : Fin m) : ℝ :=
  bmRaw b - ∑ b' ∈ foreBays m b, longDist b' b * (tankWt b' + lightshipWt b')

/-- Literal displayed form of the lower bending moment bound using target bay index $b$ for the
constant weights: $\underline{\mathrm{bm}}_b -
\sum_{b' \in B^{\mathrm{fore}}_b} \mathrm{LD}^{b'}_b (W^{\mathrm{tw}}_b + W^{\mathrm{lsw}}_b)$.
-/
def bmLowerFromHydroLiteral {m : ℕ} (bmRaw : Fin m → ℝ) (longDist : Fin m → Fin m → ℝ)
    (tankWt lightshipWt : Fin m → ℝ) (b : Fin m) : ℝ :=
  bmRaw b - ∑ b' ∈ foreBays m b, longDist b' b * (tankWt b + lightshipWt b)

/-- Literal displayed form of the upper bending moment bound using target bay index $b$ for the
constant weights: $\overline{\mathrm{bm}}_b -
\sum_{b' \in B^{\mathrm{fore}}_b} \mathrm{LD}^{b'}_b (W^{\mathrm{tw}}_b + W^{\mathrm{lsw}}_b)$.
-/
def bmUpperFromHydroLiteral {m : ℕ} (bmRaw : Fin m → ℝ) (longDist : Fin m → Fin m → ℝ)
    (tankWt lightshipWt : Fin m → ℝ) (b : Fin m) : ℝ :=
  bmRaw b - ∑ b' ∈ foreBays m b, longDist b' b * (tankWt b + lightshipWt b)

/-- Concrete 2-bay divergence witness: when bay `0` has tank weight `10`, bay `1` has tank weight
`0`, and `longDist 0 1 = 1`, `bmLowerFromHydro` gives `-10` whereas `bmLowerFromHydroLiteral` gives
`0`. -/
theorem bmLowerFromHydro_ne_literal :
    let bmRaw : Fin 2 → ℝ := fun _ ↦ 0
    let longDist : Fin 2 → Fin 2 → ℝ := fun b' b ↦ if b'.1 = 0 ∧ b.1 = 1 then 1 else 0
    let tankWt : Fin 2 → ℝ := fun b ↦ if b.1 = 0 then 10 else 0
    let lightshipWt : Fin 2 → ℝ := fun _ ↦ 0
    bmLowerFromHydro bmRaw longDist tankWt lightshipWt ⟨1, by decide⟩ = -10 ∧
    bmLowerFromHydroLiteral bmRaw longDist tankWt lightshipWt ⟨1, by decide⟩ = 0 ∧
    bmLowerFromHydro bmRaw longDist tankWt lightshipWt ⟨1, by decide⟩ ≠
      bmLowerFromHydroLiteral bmRaw longDist tankWt lightshipWt ⟨1, by decide⟩ := by
  dsimp only [bmLowerFromHydro, bmLowerFromHydroLiteral]
  have hf : foreBays 2 ⟨1, by decide⟩ = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext u
    rcases u with ⟨ui, hui⟩
    have hui2 : ui < 2 := hui
    obtain rfl | rfl : ui = 0 ∨ ui = 1 := by omega
    · simp [mem_foreBays_iff]
    · simp [mem_foreBays_iff]
  rw [hf, Finset.sum_pair (by decide)]
  norm_num

/-- When $\underline{\mathrm{bm}}_b \le \overline{\mathrm{bm}}_b$, the hydrostatic bending moment
interval is non-empty: $\underline{\mathrm{BM}}_b \le \overline{\mathrm{BM}}_b$. -/
theorem bmLowerFromHydro_le_bmUpperFromHydro {m : ℕ} {bmRawLo bmRawHi : Fin m → ℝ}
    (longDist : Fin m → Fin m → ℝ) (tankWt lightshipWt : Fin m → ℝ) (b : Fin m)
    (hbm : bmRawLo b ≤ bmRawHi b) :
    bmLowerFromHydro bmRawLo longDist tankWt lightshipWt b ≤
      bmUpperFromHydro bmRawHi longDist tankWt lightshipWt b := by
  unfold bmLowerFromHydro bmUpperFromHydro
  linarith

end Papers.arxiv_2408_08224
