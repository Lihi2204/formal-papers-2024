module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Schaumann, Abhishake Kundu, Juan
   C. Pina-Pardo, Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, Timothy I. Matis,
   "The flying sidekick traveling salesman problem with multiple drops: A simple and effective
   heuristic approach", arXiv:2403.18091 (v1), https://arxiv.org/abs/2403.18091. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# FSTSP-MD Problem Definition and Forward-Moving Arc Complexity

Formalization of the Flying Sidekick Traveling Salesman Problem with Multiple Drops (FSTSP-MD)
and the exponential arc-enumeration complexity of extending single-drop shortest-path split
algorithms without partition nodes, from Schaumann et al. (`arXiv:2403.18091v1`).

## Main declarations

- **Locations, Euclidean travel times, and TSP tours**:
  - `Papers.«arxiv-2403.18091».euclideanTravelTime`: planar Euclidean travel time between
    depot and customer locations.
  - `Papers.«arxiv-2403.18091».tspTourLoc`, `Papers.«arxiv-2403.18091».IsTspTourSeq`,
    `Papers.«arxiv-2403.18091».tspTourLocEquiv`: indexing of a customer permutation
    $\sigma \in S_n$ into a closed TSP tour $(0, \dots, n+1)$ starting and ending at depot `0`.
  - `Papers.«arxiv-2403.18091».tourTime`, `Papers.«arxiv-2403.18091».tspTourCompletionTime`:
    re-indexed travel times and total TSP tour completion time.
- **FSTSP-MD synchronized delivery operations**:
  - `Papers.«arxiv-2403.18091».FstspLeg`, `Papers.«arxiv-2403.18091».FstspLeg.duration`,
    `Papers.«arxiv-2403.18091».FstspLeg.IsFeasible`,
    `Papers.«arxiv-2403.18091».FstspLeg.HasDistinctEndpoints`,
    `Papers.«arxiv-2403.18091».fstspRouteCompletionTime`,
    `Papers.«arxiv-2403.18091».IsFeasibleFstspRoute`: truck-drone tandem routes with carried
    transits, multi-drop sorties, hover-wait synchronization (`max`), payload capacity $D$,
    flight endurance $E$, endpoint conditions, and exact single-visit coverage of all customers.
- **Forward-moving arc enumeration complexity**:
  - `Papers.«arxiv-2403.18091».interiorArcNodes`, `Papers.«arxiv-2403.18091».forwardArcOpCount`,
    `Papers.«arxiv-2403.18091».totalForwardArcOps`,
    `Papers.«arxiv-2403.18091».totalForwardArcOps_eq`,
    `Papers.«arxiv-2403.18091».totalForwardArcOps_isTheta`,
    `Papers.«arxiv-2403.18091».totalForwardArcOps_isBigO`: exact enumeration count
    $2^{n+2} - n - 3$ and $\Theta(2^n)$ / $\mathcal{O}(2^n)$ scaling.

## Source correspondence

- `\label{sec:problem_definition}` (`02_Mainmatter/2_Literature_Review.tex`, lines 52–102):
  `FstspLeg`, `FstspLeg.duration`, `FstspLeg.IsFeasible`, `FstspLeg.HasDistinctEndpoints`,
  `fstspRouteCompletionTime`, `IsFeasibleFstspRoute`.
- `\label{prop:complexity_extended_approach}` (`03_Backmatter/appendices.tex`, lines 10–18):
  `card_interiorArcNodes`, `card_interiorArcNodes_add_eq`, `card_powersetCard_interiorArcNodes`,
  `card_powerset_interiorArcNodes_eq_forwardArcOpCount`, `forwardArcOpCount_eq_two_pow`,
  `totalForwardArcOps_eq`, `totalForwardArcOps_isTheta`, `totalForwardArcOps_isBigO`.

## Formalization notes

- **Depot-to-depot sortie endpoints (`\label{sec:problem_definition}` vs. `\label{alg:1}`)**
  (`02_Mainmatter/2_Literature_Review.tex`, lines 61–63, and `02_Mainmatter/3_Heuristic.tex`,
  lines 172–204; `arXiv:2403.18091v1`): Section 3 states both that the vehicles may depart and
  return to the depot independently (line 61) and that launch and rendezvous locations must be
  different (line 63). In the re-indexed tour $\sigma = (0, 1, \dots, n, n+1)$, positions `0` and
  `n + 1` both denote depot `0`, and Algorithm 1 evaluates $(i, j) = (0, n + 1)$ including
  $k = n$. `FstspLeg.IsFeasible` permits depot-to-depot sorties (`u ≠ v ∨ u = 0`) so that every
  MD-SPP tour partition translates to a feasible route, while `FstspLeg.HasDistinctEndpoints`
  records the strict physical-endpoint inequality `u ≠ v`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18091

/-! ### Locations, Euclidean Travel Times, and TSP Tours -/

/-- Planar Euclidean travel time from node `u` to node `v` at constant speed `speed`.
When `speed ≤ 0`, division in `ℝ` defaults to `0` (`speed = 0`) or a nonpositive number, so
nonnegativity and metric properties assume `0 ≤ speed` and `0 < speed` respectively. -/
noncomputable def euclideanTravelTime {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (speed : ℝ) (u v : Fin (n + 1)) : ℝ :=
  dist (pts u) (pts v) / speed

theorem euclideanTravelTime_def {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (speed : ℝ) (u v : Fin (n + 1)) :
    euclideanTravelTime pts speed u v = dist (pts u) (pts v) / speed :=
  rfl

@[simp, grind =]
theorem euclideanTravelTime_apply {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (speed : ℝ) (u v : Fin (n + 1)) :
    euclideanTravelTime pts speed u v = dist (pts u) (pts v) / speed :=
  rfl

/-- Euclidean travel time from any location `u` to itself is zero. -/
theorem euclideanTravelTime_self {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (speed : ℝ) (u : Fin (n + 1)) :
    euclideanTravelTime pts speed u u = 0 := by
  simp

/-- Euclidean travel time is symmetric in its endpoint locations. -/
theorem euclideanTravelTime_symm {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (speed : ℝ) (u v : Fin (n + 1)) :
    euclideanTravelTime pts speed u v = euclideanTravelTime pts speed v u := by
  simp [dist_comm]

/-- Euclidean travel time is nonnegative whenever `0 ≤ speed`. -/
theorem euclideanTravelTime_nonneg {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {speed : ℝ} (hspeed : 0 ≤ speed) (u v : Fin (n + 1)) :
    0 ≤ euclideanTravelTime pts speed u v := by
  rw [euclideanTravelTime_def]
  exact div_nonneg dist_nonneg hspeed

/-- Euclidean travel time satisfies the triangle inequality whenever `0 < speed`. -/
theorem euclideanTravelTime_triangle {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {speed : ℝ} (hspeed : 0 < speed) (u v w : Fin (n + 1)) :
    euclideanTravelTime pts speed u w ≤
      euclideanTravelTime pts speed u v + euclideanTravelTime pts speed v w := by
  rw [euclideanTravelTime_def, euclideanTravelTime_def, euclideanTravelTime_def, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle (pts u) (pts v) (pts w)) hspeed.le

/-- Location index `(0, σ(0)+1, ..., σ(n-1)+1, 0)` in `Fin (n + 1)` corresponding to position
`i : Fin (n + 2)` in a closed TSP tour of `n` customers determined by permutation `σ`. -/
def tspTourLoc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n + 2)) : Fin (n + 1) :=
  if h0 : i.val = 0 then 0
  else if hn : i.val = n + 1 then 0
  else (σ ⟨i.val - 1, by omega⟩).succ

theorem tspTourLoc_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n + 2)) :
    tspTourLoc σ i =
      if h0 : i.val = 0 then 0
      else if hn : i.val = n + 1 then 0
      else (σ ⟨i.val - 1, by omega⟩).succ :=
  rfl

@[simp, grind =]
theorem tspTourLoc_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    tspTourLoc σ 0 = 0 := by
  simp [tspTourLoc_def]

@[simp, grind =]
theorem tspTourLoc_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    tspTourLoc σ (Fin.last (n + 1)) = 0 := by
  simp [tspTourLoc_def]

@[simp, grind =]
theorem tspTourLoc_castSucc_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n) :
    tspTourLoc σ c.castSucc.succ = (σ c).succ := by
  simp [tspTourLoc_def, c.isLt.ne]

/-- Evaluating `tspTourLoc σ` at interior customer index `c.succ.castSucc` yields `(σ c).succ`. -/
theorem tspTourLoc_succ_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n) :
    tspTourLoc σ c.succ.castSucc = (σ c).succ := by
  simpa only [Fin.castSucc_succ] using tspTourLoc_castSucc_succ σ c

/-- Predicate characterizing sequences `Fin (n + 2) → Fin (n + 1)` that represent a closed TSP
tour starting and ending at depot `0` and visiting every customer in `Fin n` exactly once. -/
def IsTspTourSeq {n : ℕ} (f : Fin (n + 2) → Fin (n + 1)) : Prop :=
  f 0 = 0 ∧ f (Fin.last (n + 1)) = 0 ∧ ∀ y : Fin n, ∃! x : Fin n, f x.succ.castSucc = y.succ

theorem isTspTourSeq_def {n : ℕ} (f : Fin (n + 2) → Fin (n + 1)) :
    IsTspTourSeq f ↔
      f 0 = 0 ∧ f (Fin.last (n + 1)) = 0 ∧
        ∀ y : Fin n, ∃! x : Fin n, f x.succ.castSucc = y.succ :=
  Iff.rfl

/-- Every customer permutation `σ : Equiv.Perm (Fin n)` induces a closed TSP tour sequence. -/
theorem isTspTourSeq_tspTourLoc {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsTspTourSeq (tspTourLoc σ) := by
  refine ⟨tspTourLoc_zero σ, tspTourLoc_last σ, fun y ↦ ⟨σ.symm y, ?_, ?_⟩⟩
  · dsimp only
    rw [tspTourLoc_succ_castSucc, σ.apply_symm_apply]
  · intro x hx
    rw [tspTourLoc_succ_castSucc] at hx
    exact σ.eq_symm_apply.mpr (Fin.succ_injective _ hx)

private lemma isTspTourSeq_exists_succ {n : ℕ} {f : Fin (n + 2) → Fin (n + 1)}
    (hf : IsTspTourSeq f) (x : Fin n) : ∃ y : Fin n, f x.succ.castSucc = y.succ := by
  let g : Fin n → Fin n := fun y ↦ (hf.2.2 y).choose
  have hg_spec : ∀ y : Fin n, f (g y).succ.castSucc = y.succ := fun y ↦ (hf.2.2 y).choose_spec.1
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ h
    have h₁ := hg_spec y₁
    have h₂ := hg_spec y₂
    rw [h] at h₁
    exact Fin.succ_injective _ (h₁.symm.trans h₂)
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  obtain ⟨y, hy⟩ := hg_surj x
  exact ⟨y, by rw [← hy, hg_spec y]⟩

/-- Bijection between permutations `Equiv.Perm (Fin n)` and closed TSP tour sequences
`Fin (n + 2) → Fin (n + 1)` satisfying `IsTspTourSeq`. -/
noncomputable def tspTourLocEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {f : Fin (n + 2) → Fin (n + 1) // IsTspTourSeq f} where
  toFun σ := ⟨tspTourLoc σ, isTspTourSeq_tspTourLoc σ⟩
  invFun f :=
    { toFun := fun x ↦
        Fin.pred (f.1 x.succ.castSucc) (by
          intro h0
          obtain ⟨y, hy⟩ := isTspTourSeq_exists_succ f.2 x
          rw [h0] at hy
          exact Fin.succ_ne_zero y hy.symm)
      invFun := fun y ↦ (f.2.2.2 y).choose
      left_inv := fun x ↦ by
        obtain ⟨y, hy⟩ := isTspTourSeq_exists_succ f.2 x
        have hpred :
            Fin.pred (f.1 x.succ.castSucc) (fun h0 ↦
              Fin.succ_ne_zero y (hy.symm.trans h0)) = y := by
          apply Fin.succ_injective
          rw [Fin.succ_pred, hy]
        dsimp only
        rw [hpred]
        exact ((f.2.2.2 y).choose_spec.2 x hy).symm
      right_inv := fun y ↦ by
        have hspec : f.1 ((f.2.2.2 y).choose).succ.castSucc = y.succ :=
          (f.2.2.2 y).choose_spec.1
        dsimp only
        apply Fin.succ_injective
        rw [Fin.succ_pred, hspec] }
  left_inv σ := by
    refine Equiv.ext fun x ↦ ?_
    apply Fin.succ_injective
    dsimp only [Equiv.coe_fn_mk]
    rw [Fin.succ_pred, tspTourLoc_succ_castSucc]
  right_inv f := by
    apply Subtype.ext
    funext i
    rcases f with ⟨f, hf0, hfl, hfu⟩
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0
      subst hi
      simpa using hf0.symm
    · by_cases hn : i.val = n + 1
      · have hi : i = Fin.last (n + 1) := Fin.ext hn
        subst hi
        simpa using hfl.symm
      · let c : Fin n := ⟨i.val - 1, by omega⟩
        have hi : i = c.succ.castSucc := Fin.ext (by simp [c]; omega)
        rw [hi]
        dsimp only
        rw [tspTourLoc_succ_castSucc]
        exact Fin.succ_pred (f c.succ.castSucc) (by
          intro h0'
          obtain ⟨y, hy⟩ := isTspTourSeq_exists_succ ⟨hf0, hfl, hfu⟩ c
          rw [h0'] at hy
          exact Fin.succ_ne_zero y hy.symm)

@[simp]
theorem tspTourLocEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (tspTourLocEquiv n σ).1 = tspTourLoc σ :=
  rfl

/-- Travel time between TSP positions `i` and `j` obtained by re-indexing `tLoc` along `σ`. -/
def tourTime {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n))
    (i j : Fin (n + 2)) : ℝ :=
  tLoc (tspTourLoc σ i) (tspTourLoc σ j)

theorem tourTime_def {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n))
    (i j : Fin (n + 2)) :
    tourTime tLoc σ i j = tLoc (tspTourLoc σ i) (tspTourLoc σ j) :=
  rfl

@[simp, grind =]
theorem tourTime_apply {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n))
    (i j : Fin (n + 2)) :
    tourTime tLoc σ i j = tLoc (tspTourLoc σ i) (tspTourLoc σ j) :=
  rfl

/-- Total TSP tour completion time `∑ m : Fin (n + 1), t m.castSucc m.succ`. -/
def tspTourCompletionTime {n : ℕ} (t : Fin (n + 2) → Fin (n + 2) → ℝ) : ℝ :=
  ∑ m : Fin (n + 1), t m.castSucc m.succ

theorem tspTourCompletionTime_def {n : ℕ} (t : Fin (n + 2) → Fin (n + 2) → ℝ) :
    tspTourCompletionTime t = ∑ m : Fin (n + 1), t m.castSucc m.succ :=
  rfl

/-! ### FSTSP-MD Synchronized Delivery Operations -/

/-- A single synchronized leg of an FSTSP-MD route over `n` customers (`0` is the depot and
`c.succ` represents customer `c : Fin n`). Either the truck carries the drone directly (`carried`),
or the drone is launched from `u`, visits `droneDrops` in order, and meets the truck at `v` while
the truck visits `truckMid` in order (`sortie`). -/
inductive FstspLeg (n : ℕ) where
  | carried (u v : Fin (n + 1)) : FstspLeg n
  | sortie (u v : Fin (n + 1)) (droneDrops : List (Fin n)) (truckMid : List (Fin n)) :
      FstspLeg n
  deriving DecidableEq

/-- Starting depot or customer location of an FSTSP-MD leg. -/
def FstspLeg.startLoc {n : ℕ} : FstspLeg n → Fin (n + 1)
  | .carried u _ => u
  | .sortie u _ _ _ => u

/-- Ending depot or customer location of an FSTSP-MD leg. -/
def FstspLeg.endLoc {n : ℕ} : FstspLeg n → Fin (n + 1)
  | .carried _ v => v
  | .sortie _ v _ _ => v

@[simp, grind =]
theorem FstspLeg.startLoc_carried {n : ℕ} (u v : Fin (n + 1)) :
    (FstspLeg.carried u v).startLoc = u :=
  rfl

@[simp, grind =]
theorem FstspLeg.startLoc_sortie {n : ℕ} (u v : Fin (n + 1))
    (droneDrops truckMid : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops truckMid).startLoc = u :=
  rfl

@[simp, grind =]
theorem FstspLeg.endLoc_carried {n : ℕ} (u v : Fin (n + 1)) :
    (FstspLeg.carried u v).endLoc = v :=
  rfl

@[simp, grind =]
theorem FstspLeg.endLoc_sortie {n : ℕ} (u v : Fin (n + 1))
    (droneDrops truckMid : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops truckMid).endLoc = v :=
  rfl

/-- Helper converting a depot or customer location `v : Fin (n + 1)` into an empty list for the
depot `0` or a singleton customer list `[v.pred hv]` otherwise. -/
def locToCustomerList {n : ℕ} (v : Fin (n + 1)) : List (Fin n) :=
  if hv : v = 0 then [] else [v.pred hv]

@[simp, grind =]
theorem locToCustomerList_zero {n : ℕ} : locToCustomerList (0 : Fin (n + 1)) = [] := by
  simp [locToCustomerList]

@[simp, grind =]
theorem locToCustomerList_succ {n : ℕ} (c : Fin n) :
    locToCustomerList c.succ = [c] := by
  simp [locToCustomerList]

/-- Customers served during an FSTSP-MD leg (all drone drops, all intermediate truck customers,
and the recovery or arrival location if it is a customer rather than depot `0`). -/
def FstspLeg.orderedCustomers {n : ℕ} : FstspLeg n → List (Fin n)
  | .carried _ v => locToCustomerList v
  | .sortie _ v droneDrops truckMid => droneDrops ++ truckMid ++ locToCustomerList v

@[simp, grind =]
theorem FstspLeg.orderedCustomers_carried {n : ℕ} (u v : Fin (n + 1)) :
    (FstspLeg.carried u v).orderedCustomers =
      if hv : v = 0 then [] else [v.pred hv] :=
  rfl

@[simp, grind =]
theorem FstspLeg.orderedCustomers_sortie {n : ℕ} (u v : Fin (n + 1))
    (droneDrops truckMid : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops truckMid).orderedCustomers =
      droneDrops ++ truckMid ++ if hv : v = 0 then [] else [v.pred hv] :=
  rfl

/-- Total travel time along a directed path from `u`, through intermediate customers `cs`,
and ending at `v` under travel-time matrix `w`. -/
def pathTravelTime {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Fin (n + 1) → List (Fin n) → Fin (n + 1) → ℝ
  | u, [], v => w u v
  | u, c :: cs, v => w u c.succ + pathTravelTime w c.succ cs v

@[simp, grind =]
theorem pathTravelTime_nil {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) :
    pathTravelTime w u [] v = w u v :=
  rfl

@[simp, grind =]
theorem pathTravelTime_cons {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u : Fin (n + 1)) (c : Fin n) (cs : List (Fin n)) (v : Fin (n + 1)) :
    pathTravelTime w u (c :: cs) v = w u c.succ + pathTravelTime w c.succ cs v :=
  rfl

/-- Total drone airtime during an FSTSP-MD leg (`0` when carried by the truck). -/
def FstspLeg.droneFlightTime {n : ℕ} (dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) :
    FstspLeg n → ℝ
  | .carried _ _ => 0
  | .sortie u v droneDrops _ => pathTravelTime dLoc u droneDrops v

theorem FstspLeg.droneFlightTime_def {n : ℕ} (dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (leg : FstspLeg n) :
    leg.droneFlightTime dLoc =
      match leg with
      | .carried _ _ => 0
      | .sortie u v droneDrops _ => pathTravelTime dLoc u droneDrops v :=
  rfl

@[simp, grind =]
theorem FstspLeg.droneFlightTime_sortie {n : ℕ} (dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) (droneDrops truckMid : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops truckMid).droneFlightTime dLoc =
      pathTravelTime dLoc u droneDrops v :=
  rfl

@[simp, grind =]
theorem FstspLeg.droneFlightTime_carried {n : ℕ} (dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) :
    (FstspLeg.carried u v).droneFlightTime dLoc = 0 :=
  rfl

@[simp, grind =]
theorem FstspLeg.droneFlightTime_sortie_nil {n : ℕ} (dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) (truckMid : List (Fin n)) :
    (FstspLeg.sortie u v [] truckMid).droneFlightTime dLoc = dLoc u v :=
  rfl

@[simp, grind =]
theorem FstspLeg.droneFlightTime_sortie_cons {n : ℕ} (dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) (c : Fin n) (cs truckMid : List (Fin n)) :
    (FstspLeg.sortie u v (c :: cs) truckMid).droneFlightTime dLoc =
      dLoc u c.succ + (FstspLeg.sortie c.succ v cs truckMid).droneFlightTime dLoc :=
  rfl

/-- Total truck travel time during an FSTSP-MD leg. -/
def FstspLeg.truckTravelTime {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ) :
    FstspLeg n → ℝ
  | .carried u v => tLoc u v
  | .sortie u v _ truckMid => pathTravelTime tLoc u truckMid v

theorem FstspLeg.truckTravelTime_def {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (leg : FstspLeg n) :
    leg.truckTravelTime tLoc =
      match leg with
      | .carried u v => tLoc u v
      | .sortie u v _ truckMid => pathTravelTime tLoc u truckMid v :=
  rfl

@[simp, grind =]
theorem FstspLeg.truckTravelTime_sortie {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) (droneDrops truckMid : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops truckMid).truckTravelTime tLoc =
      pathTravelTime tLoc u truckMid v :=
  rfl

@[simp, grind =]
theorem FstspLeg.truckTravelTime_carried {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) :
    (FstspLeg.carried u v).truckTravelTime tLoc = tLoc u v :=
  rfl

@[simp, grind =]
theorem FstspLeg.truckTravelTime_sortie_nil {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) (droneDrops : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops []).truckTravelTime tLoc = tLoc u v :=
  rfl

@[simp, grind =]
theorem FstspLeg.truckTravelTime_sortie_cons {n : ℕ} (tLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) (droneDrops : List (Fin n)) (c : Fin n) (cs : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops (c :: cs)).truckTravelTime tLoc =
      tLoc u c.succ + (FstspLeg.sortie c.succ v droneDrops cs).truckTravelTime tLoc :=
  rfl

/-- Synchronized duration of an FSTSP-MD leg, accounting for hover wait when the drone arrives
at the rendezvous location before the truck (`max (droneFlightTime) (truckTravelTime)`). -/
def FstspLeg.duration {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) :
    FstspLeg n → ℝ
  | .carried u v => tLoc u v
  | leg@(.sortie _ _ _ _) => max (leg.droneFlightTime dLoc) (leg.truckTravelTime tLoc)

theorem FstspLeg.duration_def {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (leg : FstspLeg n) :
    leg.duration tLoc dLoc =
      match leg with
      | .carried u v => tLoc u v
      | .sortie _ _ _ _ => max (leg.droneFlightTime dLoc) (leg.truckTravelTime tLoc) := by
  cases leg <;> rfl

@[simp, grind =]
theorem FstspLeg.duration_carried {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) :
    (FstspLeg.carried u v).duration tLoc dLoc = tLoc u v :=
  rfl

@[simp, grind =]
theorem FstspLeg.duration_sortie {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (u v : Fin (n + 1)) (droneDrops truckMid : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops truckMid).duration tLoc dLoc =
      max ((FstspLeg.sortie u v droneDrops truckMid).droneFlightTime dLoc)
        ((FstspLeg.sortie u v droneDrops truckMid).truckTravelTime tLoc) :=
  rfl

/-- Leg-level feasibility of an FSTSP-MD operation: carried transits impose no drone constraints,
whereas a sortie must deliver at least `1` and at most `D` packages, have synchronized duration
(including any hover wait at rendezvous) at most `E`, and prohibit same-customer launch and
recovery (`u ≠ v ∨ u = 0`). -/
def FstspLeg.IsFeasible {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) : FstspLeg n → Prop
  | .carried _ _ => True
  | leg@(.sortie u v droneDrops _) =>
      droneDrops ≠ [] ∧ droneDrops.length ≤ D ∧ leg.duration tLoc dLoc ≤ E ∧ (u ≠ v ∨ u = 0)

theorem FstspLeg.isFeasible_def {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (leg : FstspLeg n) :
    leg.IsFeasible tLoc dLoc D E ↔
      match leg with
      | .carried _ _ => True
      | .sortie u v droneDrops _ =>
          droneDrops ≠ [] ∧ droneDrops.length ≤ D ∧ leg.duration tLoc dLoc ≤ E ∧
            (u ≠ v ∨ u = 0) := by
  cases leg <;> rfl

@[simp, grind =]
theorem FstspLeg.isFeasible_carried {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (u v : Fin (n + 1)) :
    (FstspLeg.carried u v).IsFeasible tLoc dLoc D E ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem FstspLeg.isFeasible_sortie {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (u v : Fin (n + 1)) (droneDrops truckMid : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops truckMid).IsFeasible tLoc dLoc D E ↔
      droneDrops ≠ [] ∧ droneDrops.length ≤ D ∧
        (FstspLeg.sortie u v droneDrops truckMid).duration tLoc dLoc ≤ E ∧ (u ≠ v ∨ u = 0) :=
  Iff.rfl

/-- Strict physical-endpoint distinctness for drone sorties (`u ≠ v` even at depot `0`). -/
def FstspLeg.HasDistinctEndpoints {n : ℕ} : FstspLeg n → Prop
  | .carried _ _ => True
  | .sortie u v _ _ => u ≠ v

theorem FstspLeg.hasDistinctEndpoints_def {n : ℕ} (leg : FstspLeg n) :
    leg.HasDistinctEndpoints ↔
      match leg with
      | .carried _ _ => True
      | .sortie u v _ _ => u ≠ v := by
  cases leg <;> rfl

@[simp, grind =]
theorem FstspLeg.hasDistinctEndpoints_carried {n : ℕ} (u v : Fin (n + 1)) :
    (FstspLeg.carried u v).HasDistinctEndpoints ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem FstspLeg.hasDistinctEndpoints_sortie {n : ℕ} (u v : Fin (n + 1))
    (droneDrops truckMid : List (Fin n)) :
    (FstspLeg.sortie u v droneDrops truckMid).HasDistinctEndpoints ↔ u ≠ v :=
  Iff.rfl

/-- Total completion time of a sequence of FSTSP-MD legs. -/
def fstspRouteCompletionTime {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (legs : List (FstspLeg n)) : ℝ :=
  (legs.map (fun leg ↦ leg.duration tLoc dLoc)).sum

theorem fstspRouteCompletionTime_def {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (legs : List (FstspLeg n)) :
    fstspRouteCompletionTime tLoc dLoc legs =
      (legs.map (fun leg ↦ leg.duration tLoc dLoc)).sum :=
  rfl

@[simp, grind =]
theorem fstspRouteCompletionTime_nil {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) :
    fstspRouteCompletionTime tLoc dLoc [] = 0 :=
  rfl

@[simp, grind =]
theorem fstspRouteCompletionTime_cons {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (leg : FstspLeg n) (legs : List (FstspLeg n)) :
    fstspRouteCompletionTime tLoc dLoc (leg :: legs) =
      leg.duration tLoc dLoc + fstspRouteCompletionTime tLoc dLoc legs :=
  rfl

@[simp]
theorem fstspRouteCompletionTime_append {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (legs₁ legs₂ : List (FstspLeg n)) :
    fstspRouteCompletionTime tLoc dLoc (legs₁ ++ legs₂) =
      fstspRouteCompletionTime tLoc dLoc legs₁ + fstspRouteCompletionTime tLoc dLoc legs₂ := by
  simp [fstspRouteCompletionTime_def]

/-- Feasibility of an FSTSP-MD route: nonempty sequence of legs starting and ending at depot `0`,
chaining `leg₁.endLoc = leg₂.startLoc` across consecutive legs, satisfying `FstspLeg.IsFeasible` on
each leg, and serving every customer in `Fin n` exactly once (`Perm (List.finRange n)`). -/
def IsFeasibleFstspRoute {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (legs : List (FstspLeg n)) : Prop :=
  (∃ h : legs ≠ [], (legs.head h).startLoc = 0 ∧ (legs.getLast h).endLoc = 0) ∧
    legs.IsChain (fun l₁ l₂ ↦ l₁.endLoc = l₂.startLoc) ∧
    (∀ leg ∈ legs, leg.IsFeasible tLoc dLoc D E) ∧
    (legs.flatMap FstspLeg.orderedCustomers).Perm (List.finRange n)

theorem isFeasibleFstspRoute_def {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (legs : List (FstspLeg n)) :
    IsFeasibleFstspRoute tLoc dLoc D E legs ↔
      (∃ h : legs ≠ [], (legs.head h).startLoc = 0 ∧ (legs.getLast h).endLoc = 0) ∧
        legs.IsChain (fun l₁ l₂ ↦ l₁.endLoc = l₂.startLoc) ∧
        (∀ leg ∈ legs, leg.IsFeasible tLoc dLoc D E) ∧
        (legs.flatMap FstspLeg.orderedCustomers).Perm (List.finRange n) :=
  Iff.rfl

/-! ### Forward-Moving Arc Enumeration Complexity -/

/-- Set of interior tour positions strictly between launch index `i` and recovery index `j`. -/
def interiorArcNodes {n : ℕ} (i j : Fin (n + 2)) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun m ↦ i < m ∧ m < j

theorem interiorArcNodes_def {n : ℕ} (i j : Fin (n + 2)) :
    interiorArcNodes i j = Finset.univ.filter fun m ↦ i < m ∧ m < j :=
  rfl

@[simp, grind =]
theorem mem_interiorArcNodes {n : ℕ} {i j m : Fin (n + 2)} :
    m ∈ interiorArcNodes i j ↔ i < m ∧ m < j := by
  simp [interiorArcNodes_def]

/-- The number of interior tour positions strictly between `i` and `j` equals `j.val - i.val - 1`
(which is `0` when `j ≤ i + 1`). -/
theorem card_interiorArcNodes {n : ℕ} (i j : Fin (n + 2)) :
    (interiorArcNodes i j).card = j.val - i.val - 1 := by
  have himg :
      interiorArcNodes i j =
        (Finset.Ioo i.val j.val).attach.map
          ⟨fun k ↦ ⟨k.1, Nat.lt_trans (Finset.mem_Ioo.mp k.2).2 j.isLt⟩, by
            intro a b hab
            apply Subtype.ext
            simpa using congrArg Fin.val hab⟩ := by
    ext m
    simp only [mem_interiorArcNodes, Finset.mem_map, Finset.mem_attach, Finset.mem_Ioo,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨hm1, hm2⟩
      exact ⟨m.val, ⟨hm1, hm2⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  rw [himg, Finset.card_map, Finset.card_attach, Nat.card_Ioo]

/-- Truncation-free cardinality identity `(interiorArcNodes i j).card + i.val + 1 = j.val` for
strictly forward arcs `i < j`. -/
theorem card_interiorArcNodes_add_eq {n : ℕ} {i j : Fin (n + 2)} (hij : i < j) :
    (interiorArcNodes i j).card + i.val + 1 = j.val := by
  rw [card_interiorArcNodes]
  have hlt : i.val < j.val := hij
  omega

/-- The number of `m`-drop subsets of interior nodes between `i` and `j` equals
`(j.val - i.val - 1).choose m`. -/
theorem card_powersetCard_interiorArcNodes {n : ℕ} (i j : Fin (n + 2)) (m : ℕ) :
    ((interiorArcNodes i j).powersetCard m).card = (j.val - i.val - 1).choose m := by
  rw [Finset.card_powersetCard, card_interiorArcNodes]

/-- Total number of interior-node subsets between `i` and `j` equals `2 ^ (j.val - i.val - 1)`. -/
theorem card_powerset_interiorArcNodes {n : ℕ} (i j : Fin (n + 2)) :
    (interiorArcNodes i j).powerset.card = 2 ^ (j.val - i.val - 1) := by
  rw [Finset.card_powerset, card_interiorArcNodes]

/-- Number of forward-moving drone operations between positions `i` and `j`, obtained by summing
`m`-drop subset counts `(j - i - 1).choose m` over `0 ≤ m < j - i`. -/
def forwardArcOpCount (i j : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (j - i), (j - i - 1).choose m

theorem forwardArcOpCount_def (i j : ℕ) :
    forwardArcOpCount i j = ∑ m ∈ Finset.range (j - i), (j - i - 1).choose m :=
  rfl

/-- Summing `(j - i - 1).choose m` over `0 ≤ m ≤ j - i - 1` for `i < j` yields `2 ^ (j - i - 1)`. -/
theorem forwardArcOpCount_eq_two_pow {i j : ℕ} (hij : i < j) :
    forwardArcOpCount i j = 2 ^ (j - i - 1) := by
  rw [forwardArcOpCount_def]
  have hsub : j - i = (j - i - 1) + 1 := by omega
  rw [hsub]
  simpa [Nat.add_sub_cancel] using Nat.sum_range_choose (j - i - 1)

/-- For every forward arc `i < j`, the powerset cardinality of `interiorArcNodes i j` equals
`forwardArcOpCount i.val j.val`. -/
theorem card_powerset_interiorArcNodes_eq_forwardArcOpCount {n : ℕ} {i j : Fin (n + 2)}
    (hij : i < j) :
    (interiorArcNodes i j).powerset.card = forwardArcOpCount i.val j.val := by
  rw [card_powerset_interiorArcNodes, forwardArcOpCount_eq_two_pow hij]

/-- Total number of forward-moving arc evaluations over all pairs `0 ≤ i < j ≤ n + 1` in a
complete enumeration of multi-drop drone operations along an `n`-customer TSP tour. -/
def totalForwardArcOps (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (i + 1) (n + 1), 2 ^ (j - i - 1)

theorem totalForwardArcOps_def (n : ℕ) :
    totalForwardArcOps n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (i + 1) (n + 1), 2 ^ (j - i - 1) :=
  rfl

private lemma sum_Icc_two_pow_sub (i n : ℕ) (hi : i ≤ n) :
    ∑ j ∈ Finset.Icc (i + 1) (n + 1), 2 ^ (j - i - 1) = 2 ^ (n + 1 - i) - 1 := by
  have hbij :
      ∑ j ∈ Finset.Icc (i + 1) (n + 1), 2 ^ (j - i - 1) =
        ∑ k ∈ Finset.range (n + 1 - i), 2 ^ k := by
    refine Finset.sum_nbij' (fun j ↦ j - i - 1) (fun k ↦ i + 1 + k) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro k _
      omega
    · intro _ _
      rfl
  rw [hbij]
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega
  exact hgeom (n + 1 - i)

private lemma add_three_le_two_pow_add_two (n : ℕ) : n + 3 ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private lemma sum_range_two_pow_sub_one (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 ^ (n + 1 - i) - 1) = 2 ^ (n + 2) - n - 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hcongr :
        ∑ i ∈ Finset.range (n + 1), (2 ^ (n + 1 + 1 - (i + 1)) - 1) =
          ∑ i ∈ Finset.range (n + 1), (2 ^ (n + 1 - i) - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      omega
    rw [hcongr, ih]
    simp only [Nat.sub_zero]
    have hpow : n + 3 ≤ 2 ^ (n + 2) := add_three_le_two_pow_add_two n
    have hpow' : (n + 1) + 3 ≤ 2 ^ ((n + 1) + 2) := add_three_le_two_pow_add_two (n + 1)
    have hpos : 1 ≤ 2 ^ (n + 2) := Nat.one_le_pow (n + 2) 2 (by decide)
    rw [Nat.sub_sub, Nat.sub_sub] at *
    zify [hpow, hpow', hpos]
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
    ring

/-- Closed-form identity `∑_{i=0}^n ∑_{j=i+1}^{n+1} 2^(j - i - 1) = 2^(n + 2) - n - 3` for
unpartitioned forward-moving multi-drop arc enumeration along an `n`-customer tour. -/
theorem totalForwardArcOps_eq (n : ℕ) :
    totalForwardArcOps n = 2 ^ (n + 2) - n - 3 := by
  rw [totalForwardArcOps_def]
  have hinner :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (i + 1) (n + 1), 2 ^ (j - i - 1) =
        ∑ i ∈ Finset.range (n + 1), (2 ^ (n + 1 - i) - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact sum_Icc_two_pow_sub i n (Nat.lt_succ_iff.mp hi)
  rw [hinner, sum_range_two_pow_sub_one]

/-- Complete forward-moving multi-drop arc enumeration grows tightly as `Θ(2 ^ n)` as `n → ∞`. -/
theorem totalForwardArcOps_isTheta :
    (fun n : ℕ ↦ (totalForwardArcOps n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (4 : ℝ) ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hle : totalForwardArcOps n ≤ 4 * 2 ^ n := by
      rw [totalForwardArcOps_eq]
      have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
        rw [pow_add]
        ring
      rw [hpow]
      omega
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hle
  · refine Asymptotics.IsBigO.of_bound (1 : ℝ) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hle : 2 ^ n ≤ totalForwardArcOps n := by
      rw [totalForwardArcOps_eq]
      have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
        rw [pow_add]
        ring
      have h3n : n + 3 ≤ 3 * 2 ^ n := by
        clear hpow
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k _ ihk =>
          rw [Nat.pow_succ]
          omega
      rw [hpow]
      omega
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast hle

/-- Complete forward-moving multi-drop arc enumeration satisfies the `O(2 ^ n)` bound. -/
theorem totalForwardArcOps_isBigO :
    (fun n : ℕ ↦ (totalForwardArcOps n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (2 : ℝ) ^ n) :=
  totalForwardArcOps_isTheta.isBigO

end Papers.arxiv_2403_18091
