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

public import Papers.arxiv_2403_18091.ShortestPath

/-!
# Polynomial-Time Split Algorithm and Optimality Analysis

Formalization of the $\mathcal{O}(n^3)$ nested-loop dynamic-programming split procedure,
incremental arc-time accumulators $(a_i, \alpha_{\mathrm{D}}, \alpha_{\mathrm{T}})$, segment
relaxation traces, upper-bound and stability invariants, sequential shortest-path relaxations,
exact optimality, and cubic operation-count bounds for the Multi-Drop Shortest Path Problem
(MD-SPP), from Schaumann et al. (`arXiv:2403.18091v1`).

## Main declarations

- `Papers.«arxiv-2403.18091».alg1InitDist`,
  `Papers.«arxiv-2403.18091».alg1_accumulators_eq_coordArcTime`,
  `Papers.«arxiv-2403.18091».alg1Run`: nested-loop split procedure and incremental accumulators.
- `Papers.«arxiv-2403.18091».relaxSegmentList`, `Papers.«arxiv-2403.18091».alg1Schedule`,
  `Papers.«arxiv-2403.18091».alg1Run_eq_relaxSegmentList`: relaxation trace and loop equivalence.
- `Papers.«arxiv-2403.18091».alg1_upper_bound`,
  `Papers.«arxiv-2403.18091».alg1_eq_shortestDist_stable`,
  `Papers.«arxiv-2403.18091».relaxSegmentList_eq_shortestDist_of_sublist`,
  `Papers.«arxiv-2403.18091».alg1Run_eq_shortestDist`: upper-bound invariant, stability, and
  sequential shortest-path relaxations.
- `Papers.«arxiv-2403.18091».alg1CompletionTime_eq`, `Papers.«arxiv-2403.18091».maxPartitionOps`,
  `Papers.«arxiv-2403.18091».maxPartitionOps_isTheta`,
  `Papers.«arxiv-2403.18091».alg1StepCount_isBigO`: exact optimality and $\mathcal{O}(n^3)$ bound.

## Source correspondence

- `\label{alg:1}` (`02_Mainmatter/3_Heuristic.tex`, lines 172–204): `alg1InitDist`, `alg1AccA`,
  `alg1AccAlphaD`, `alg1AccAlphaT`, `alg1_accumulators_eq_coordArcTime`, `alg1InnerStep`,
  `alg1MiddleStep`, `alg1OuterStep`, `alg1Run`, `relaxSegment`, `relaxSegmentList`, `alg1Schedule`,
  `alg1Run_eq_relaxSegmentList`.
- `\label{lemma_upper_bound}` (`03_Backmatter/appendices.tex`, lines 26–38):
  `relaxSegmentList_shortestDist_le`, `alg1_upper_bound`, `alg1DistAtStep_antitone`,
  `relaxSegmentList_eq_shortestDist_append`, `alg1_eq_shortestDist_stable`.
- `\label{lemma_relaxation}` (`03_Backmatter/appendices.tex`, lines 40–54):
  `relaxSegmentList_eq_shortestDist_of_sublist`,
  `alg1Run_eq_shortestDist_of_isShortestPartitionPrefix`, `alg1Run_eq_shortestDist`.
- `\label{proposition}` (`02_Mainmatter/3_Heuristic.tex`, lines 219–221;
  `03_Backmatter/appendices.tex`, lines 57–63): `alg1Run_last_eq`, `alg1CompletionTime`,
  `alg1CompletionTime_eq`, `exists_isShortestTourPartition_alg1CompletionTime`, `maxPartitionOps`,
  `six_mul_maxPartitionOps_eq`, `coe_maxPartitionOps`, `maxPartitionOps_eq_choose`,
  `maxPartitionOps_isTheta`, `alg1StepCount`, `alg1StepCount_le_maxPartitionOps`,
  `alg1StepCount_isBigO`.

-/

@[expose] public section

namespace Papers.arxiv_2403_18091

/-! ### Ordered Tour Index Ranges, Initialization, and Schedule -/

/-- Ordered list of tour positions `m : Fin (n + 2)` satisfying `lo ≤ m.val < hi`. -/
def tourIndexRange (n lo : ℕ) : ℕ → List (Fin (n + 2))
  | 0 => []
  | hi + 1 =>
    if h : lo ≤ hi ∧ hi < n + 2 then tourIndexRange n lo hi ++ [⟨hi, h.2⟩]
    else if hi < lo then [] else tourIndexRange n lo hi

private lemma tourIndexRange_of_le (n : ℕ) {lo hi : ℕ} (hle : hi ≤ lo) :
    tourIndexRange n lo hi = [] := by
  cases hi with
  | zero => rfl
  | succ m => simp [tourIndexRange, show ¬ (lo ≤ m ∧ m < n + 2) by omega, show m < lo by omega]
private lemma tourIndexRange_snoc (n : ℕ) {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi < n + 2) :
    tourIndexRange n lo (hi + 1) = tourIndexRange n lo hi ++ [⟨hi, hhi⟩] := by
  simp [tourIndexRange, hle, hhi]
private lemma tourIndexRange_length {n lo hi : ℕ} (hhi : hi ≤ n + 2) :
    (tourIndexRange n lo hi).length = hi - lo := by
  induction hi with
  | zero => simp [tourIndexRange]
  | succ m ih =>
    by_cases hle : lo ≤ m
    · rw [tourIndexRange_snoc n hle (by omega), List.length_append, ih (by omega)]; simp; omega
    · rw [tourIndexRange_of_le n (by omega)]; simp; omega
private lemma mem_tourIndexRange_iff {n lo hi : ℕ} (hhi : hi ≤ n + 2) {x : Fin (n + 2)} :
    x ∈ tourIndexRange n lo hi ↔ lo ≤ x.val ∧ x.val < hi := by
  induction hi with
  | zero => simp [tourIndexRange]
  | succ m ih =>
    by_cases hle : lo ≤ m
    · rw [tourIndexRange_snoc n hle (by omega), List.mem_append, List.mem_singleton, ih (by omega),
        Fin.ext_iff]; dsimp only; omega
    · rw [tourIndexRange_of_le n (by omega)]; simp only [List.not_mem_nil, false_iff]; omega
private lemma tourIndexRange_split (n : ℕ) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hhi : hi ≤ n + 2) :
    tourIndexRange n lo hi = tourIndexRange n lo mid ++ tourIndexRange n mid hi := by
  induction hi, h2 using Nat.le_induction with
  | base => simp [tourIndexRange_of_le n le_rfl]
  | succ m hm ih =>
    rw [tourIndexRange_snoc n (h1.trans hm) (by omega), tourIndexRange_snoc n hm (by omega),
      ih (by omega), List.append_assoc]

/-- Initial distance vector assigning `0` at node `0` and `⊤` at all positive tour indices. -/
def alg1InitDist (n : ℕ) (i : Fin (n + 2)) : WithTop ℝ := if i = 0 then (0 : WithTop ℝ) else ⊤
theorem alg1InitDist_def (n : ℕ) (i : Fin (n + 2)) :
    alg1InitDist n i = if i = 0 then (0 : WithTop ℝ) else ⊤ := rfl
@[simp, grind =] theorem alg1InitDist_zero (n : ℕ) : alg1InitDist n 0 = 0 := by
  simp [alg1InitDist_def]
/-- For every nonzero tour position `i ≠ 0`, `alg1InitDist n i = ⊤`. -/
theorem alg1InitDist_of_ne_zero {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) :
    alg1InitDist n i = ⊤ := by simp [alg1InitDist_def, hi]

/-- Ordered candidate segments at outer iteration `i`: carried step `⟨i, i, i + 1⟩` followed by
`⟨i, k, j⟩` for `k ∈ [i + 1, min (i + D) n]` and `j ∈ [k + 1, n + 1]`. -/
def alg1OuterSchedule (n D : ℕ) (i : Fin (n + 2)) : List (PartitionSegment n) :=
  if hi1 : i.val + 1 < n + 2 then
    ⟨i, i, ⟨i.val + 1, hi1⟩⟩ ::
      ((tourIndexRange n (i.val + 1) (min (i.val + D) n + 1)).flatMap fun k ↦
        (tourIndexRange n (k.val + 1) (n + 2)).map fun j ↦ ⟨i, k, j⟩)
  else []

/-- Exact ordered schedule of candidate partition segments across outer iterations `i ∈ [0, n]`. -/
def alg1Schedule (n D : ℕ) : List (PartitionSegment n) :=
  (tourIndexRange n 0 (n + 1)).flatMap (alg1OuterSchedule n D)
theorem alg1Schedule_def (n D : ℕ) :
    alg1Schedule n D = (tourIndexRange n 0 (n + 1)).flatMap (alg1OuterSchedule n D) := rfl

/-! ### Incremental Arc-Time Accumulators and Nested-Loop Execution -/

/-- Incremental drone drop-leg accumulator `a_i` summing `d_{m-1, m}` over `m = i + 1, ..., k`. -/
def alg1AccA {n : ℕ} (d : Fin (n + 2) → Fin (n + 2) → ℝ) (i k : Fin (n + 2)) : ℝ :=
  (tourIndexRange n (i.val + 1) (k.val + 1)).foldl (fun a m ↦ a + d ⟨m.val - 1, by omega⟩ m) 0
/-- Incremental drone sortie flight-time accumulator `α_D = a_i + d_{k,j}` at `(i, k, j)`. -/
def alg1AccAlphaD {n : ℕ} (d : Fin (n + 2) → Fin (n + 2) → ℝ) (i k j : Fin (n + 2)) : ℝ :=
  alg1AccA d i k + d k j
/-- Incremental truck subroute accumulator `α_T` starting from `t_{i, k+1}` at `m = k + 1` and
adding `t_{m-1, m}` across `m = k + 2, ..., j`. -/
def alg1AccAlphaT {n : ℕ} (t : Fin (n + 2) → Fin (n + 2) → ℝ) (i k j : Fin (n + 2)) : ℝ :=
  (tourIndexRange n (k.val + 1) (j.val + 1)).foldl
    (fun alphaT m ↦ if m.val = k.val + 1 then t i m else alphaT + t ⟨m.val - 1, by omega⟩ m) 0

private lemma alg1AccAlphaT_step {n : ℕ} (t : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i k : Fin (n + 2)) {m : ℕ} (hm : k.val + 1 ≤ m) (hmn : m < n + 2) :
    alg1AccAlphaT t i k ⟨m, hmn⟩ = if m = k.val + 1 then t i ⟨m, hmn⟩ else
      (tourIndexRange n (k.val + 1) m).foldl
        (fun alphaT x ↦ if x.val = k.val + 1 then t i x else alphaT + t ⟨x.val - 1, by omega⟩ x)
        0 + t ⟨m - 1, by omega⟩ ⟨m, hmn⟩ := by
  unfold alg1AccAlphaT
  rw [show (⟨m, hmn⟩ : Fin (n + 2)).val + 1 = m + 1 from rfl, tourIndexRange_snoc n hm hmn,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Whenever `i ≤ k`, `alg1AccA d i k` equals `subseqEdgeSum d i k`. -/
theorem alg1AccA_eq_subseqEdgeSum {n : ℕ} (d : Fin (n + 2) → Fin (n + 2) → ℝ)
    {i k : Fin (n + 2)} (hik : i ≤ k) : alg1AccA d i k = subseqEdgeSum d i k := by
  rcases k with ⟨kv, hkv⟩; have hle : i.val ≤ kv := hik
  induction kv, hle using Nat.le_induction with
  | base =>
    change alg1AccA d i i = subseqEdgeSum d i i; simp [alg1AccA, tourIndexRange_of_le n le_rfl]
  | succ m hm ih =>
    let kPrev : Fin (n + 2) := ⟨m, by omega⟩; let kCur : Fin (n + 2) := ⟨m + 1, hkv⟩
    change alg1AccA d i kCur = subseqEdgeSum d i kCur; unfold alg1AccA
    rw [show kCur.val + 1 = (m + 1) + 1 from rfl, tourIndexRange_snoc n (by omega) hkv,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    change alg1AccA d i kPrev + d kPrev kCur = subseqEdgeSum d i kCur
    rw [ih (by omega) (Fin.mk_le_mk.mpr hm), ← subseqEdgeSum_succ d (a := kPrev) (b := kCur) rfl,
      ← subseqEdgeSum_add_split d (Fin.mk_le_mk.mpr hm) (Fin.mk_le_mk.mpr (Nat.le_succ m))]

/-- Whenever `i ≤ k`, `alg1AccAlphaD d i k j` equals `droneSortieFlightTime d i k j`. -/
theorem alg1AccAlphaD_eq_droneSortieFlightTime {n : ℕ} (d : Fin (n + 2) → Fin (n + 2) → ℝ)
    {i k : Fin (n + 2)} (hik : i ≤ k) (j : Fin (n + 2)) :
    alg1AccAlphaD d i k j = droneSortieFlightTime d i k j := by
  rw [alg1AccAlphaD, alg1AccA_eq_subseqEdgeSum d hik, droneSortieFlightTime_def]

/-- Whenever `k < j`, `alg1AccAlphaT t i k j` equals `truckSubrouteTime t i k j`. -/
theorem alg1AccAlphaT_eq_truckSubrouteTime {n : ℕ} (t : Fin (n + 2) → Fin (n + 2) → ℝ)
    (i : Fin (n + 2)) {k j : Fin (n + 2)} (hkj : k < j) :
    alg1AccAlphaT t i k j = truckSubrouteTime t i k j := by
  rcases j with ⟨jv, hjv⟩; have hle : k.val + 1 ≤ jv := hkj
  induction jv, hle using Nat.le_induction with
  | base => rw [alg1AccAlphaT_step t i k le_rfl hjv, truckSubrouteTime_eq_of_lt t hkj]; simp
  | succ m hm ih =>
    let jPrev : Fin (n + 2) := ⟨m, by omega⟩; let jCur : Fin (n + 2) := ⟨m + 1, hjv⟩
    have hkjPrev : k < jPrev := Fin.mk_lt_mk.mpr hm
    rw [alg1AccAlphaT_step t i k (by omega) hjv]
    simp only [show m + 1 ≠ k.val + 1 by omega, ↓reduceIte]
    change alg1AccAlphaT t i k jPrev + t jPrev jCur = truckSubrouteTime t i k jCur
    rw [ih (by omega) hkjPrev, truckSubrouteTime_eq_of_lt t hkjPrev,
      truckSubrouteTime_eq_of_lt t hkj, add_assoc,
      ← subseqEdgeSum_succ t (a := jPrev) (b := jCur) rfl,
      ← subseqEdgeSum_add_split t (Fin.mk_le_mk.mpr hm) (Fin.mk_le_mk.mpr (Nat.le_succ m))]

/-- At every nested-loop triple `(i, k, j)` with `i < k < j`, the incremental accumulators satisfy
`a_i = subseqEdgeSum d i k`, `α_D = droneSortieFlightTime d i k j`,
`α_T = truckSubrouteTime t i k j`, and `max α_T α_D = coordArcTime t d i k j`. -/
theorem alg1_accumulators_eq_coordArcTime {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ)
    {i k j : Fin (n + 2)} (hik : i < k) (hkj : k < j) :
    alg1AccA d i k = subseqEdgeSum d i k ∧ alg1AccAlphaD d i k j = droneSortieFlightTime d i k j ∧
      alg1AccAlphaT t i k j = truckSubrouteTime t i k j ∧
      max (alg1AccAlphaT t i k j) (alg1AccAlphaD d i k j) = coordArcTime t d i k j := by
  refine ⟨alg1AccA_eq_subseqEdgeSum d hik.le, alg1AccAlphaD_eq_droneSortieFlightTime d hik.le j,
    alg1AccAlphaT_eq_truckSubrouteTime t i hkj, ?_⟩
  rw [alg1AccAlphaT_eq_truckSubrouteTime t i hkj,
    alg1AccAlphaD_eq_droneSortieFlightTime d hik.le j, max_comm, coordArcTime_def]; simp [hik.ne']

/-- Single inner-loop iteration at `(i, k, j)` updating `α_T` and relaxing `T j` when `c ≤ E`. -/
noncomputable def alg1InnerStep {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (E : ℝ)
    (i k : Fin (n + 2)) (a_i : ℝ) (acc : ℝ × (Fin (n + 2) → WithTop ℝ))
    (j : Fin (n + 2)) : ℝ × (Fin (n + 2) → WithTop ℝ) :=
  let alphaT : ℝ := if j.val = k.val + 1 then t i j else acc.1 + t ⟨j.val - 1, by omega⟩ j
  let c : ℝ := max alphaT (a_i + d k j); have : Decidable (c ≤ E) := Classical.propDecidable _
  (alphaT, if c ≤ E then Function.update acc.2 j (min (acc.2 j) (acc.2 i + (c : WithTop ℝ)))
    else acc.2)

/-- Single middle-loop iteration at `(i, k)` updating `a_i` and sweeping `j ∈ [k + 1, n + 1]`. -/
noncomputable def alg1MiddleStep {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (E : ℝ)
    (i : Fin (n + 2)) (acc : ℝ × (Fin (n + 2) → WithTop ℝ))
    (k : Fin (n + 2)) : ℝ × (Fin (n + 2) → WithTop ℝ) :=
  let aNext : ℝ := acc.1 + d ⟨k.val - 1, by omega⟩ k
  (aNext, ((tourIndexRange n (k.val + 1) (n + 2)).foldl
    (alg1InnerStep t d E i k aNext) (0, acc.2)).2)

section SplitInstance
variable {n : ℕ} (t d : Fin (n + 2) → Fin (n + 2) → ℝ) (D : ℕ) (E : ℝ)

/-- Single outer-loop iteration at `i ∈ [0, n]` relaxing `(i, i + 1)` and sweeping `k`. -/
noncomputable def alg1OuterStep (T : Fin (n + 2) → WithTop ℝ)
    (i : Fin (n + 2)) : Fin (n + 2) → WithTop ℝ :=
  let T1 : Fin (n + 2) → WithTop ℝ := if hi1 : i.val + 1 < n + 2 then
    let i1 : Fin (n + 2) := ⟨i.val + 1, hi1⟩
    Function.update T i1 (min (T i1) (T i + (t i i1 : WithTop ℝ))) else T
  ((tourIndexRange n (i.val + 1) (min (i.val + D) n + 1)).foldl (alg1MiddleStep t d E i) (0, T1)).2

/-- Imperative three-level nested-loop execution starting from `alg1InitDist n`. -/
noncomputable def alg1Run : Fin (n + 2) → WithTop ℝ :=
  (tourIndexRange n 0 (n + 1)).foldl (alg1OuterStep t d D E) (alg1InitDist n)
theorem alg1Run_def :
    alg1Run t d D E = (tourIndexRange n 0 (n + 1)).foldl (alg1OuterStep t d D E) (alg1InitDist n) :=
  rfl

/-! ### Segment Relaxation Trace and Schedule Equivalence -/

/-- Single-segment relaxation of `T` along `seg` when `IsPartitionNode` holds. -/
noncomputable def relaxSegment (T : Fin (n + 2) → WithTop ℝ)
    (seg : PartitionSegment n) : Fin (n + 2) → WithTop ℝ :=
  have : Decidable (IsPartitionNode t d D E seg.launch seg.partNode seg.recovery) :=
    Classical.propDecidable _
  if IsPartitionNode t d D E seg.launch seg.partNode seg.recovery then
    Function.update T seg.recovery (min (T seg.recovery)
      (T seg.launch + (coordArcTime t d seg.launch seg.partNode seg.recovery : WithTop ℝ)))
  else T

/-- When `seg` satisfies `IsPartitionNode`, `relaxSegment` updates `T` at `seg.recovery`. -/
theorem relaxSegment_of_isPartitionNode (T : Fin (n + 2) → WithTop ℝ) {seg : PartitionSegment n}
    (hpart : IsPartitionNode t d D E seg.launch seg.partNode seg.recovery) :
    relaxSegment t d D E T seg = Function.update T seg.recovery (min (T seg.recovery)
      (T seg.launch + (coordArcTime t d seg.launch seg.partNode seg.recovery : WithTop ℝ))) := by
  simp [relaxSegment, hpart]
/-- When `seg` fails `IsPartitionNode`, `relaxSegment` leaves `T` unchanged. -/
theorem relaxSegment_of_not_isPartitionNode (T : Fin (n + 2) → WithTop ℝ) {seg : PartitionSegment n}
    (hpart : ¬ IsPartitionNode t d D E seg.launch seg.partNode seg.recovery) :
    relaxSegment t d D E T seg = T := by simp [relaxSegment, hpart]

/-- Sequential relaxation of distance vector `T` across a list of candidate segments `steps`. -/
noncomputable def relaxSegmentList (T : Fin (n + 2) → WithTop ℝ)
    (steps : List (PartitionSegment n)) : Fin (n + 2) → WithTop ℝ :=
  steps.foldl (relaxSegment t d D E) T
theorem relaxSegmentList_def (T : Fin (n + 2) → WithTop ℝ) (steps : List (PartitionSegment n)) :
    relaxSegmentList t d D E T steps = steps.foldl (relaxSegment t d D E) T := rfl
@[simp, grind =] theorem relaxSegmentList_nil (T : Fin (n + 2) → WithTop ℝ) :
    relaxSegmentList t d D E T [] = T := rfl
@[simp, grind =] theorem relaxSegmentList_cons (T : Fin (n + 2) → WithTop ℝ)
    (seg : PartitionSegment n) (steps : List (PartitionSegment n)) :
    relaxSegmentList t d D E T (seg :: steps) =
      relaxSegmentList t d D E (relaxSegment t d D E T seg) steps := rfl
@[simp] theorem relaxSegmentList_append (T : Fin (n + 2) → WithTop ℝ)
    (steps₁ steps₂ : List (PartitionSegment n)) :
    relaxSegmentList t d D E T (steps₁ ++ steps₂) =
      relaxSegmentList t d D E (relaxSegmentList t d D E T steps₁) steps₂ := by
  simp [relaxSegmentList_def]

private lemma relaxSegmentList_flatMap {α : Type*} (T : Fin (n + 2) → WithTop ℝ) (xs : List α)
    (f : α → List (PartitionSegment n)) :
    relaxSegmentList t d D E T (xs.flatMap f) =
      xs.foldl (fun acc x ↦ relaxSegmentList t d D E acc (f x)) T := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]
private lemma alg1InnerLoop_eq {i k : Fin (n + 2)} (hik : i < k) (hkD : k.val ≤ i.val + D)
    (T : Fin (n + 2) → WithTop ℝ) {jb : ℕ} (hkle : k.val + 1 ≤ jb) (hjb : jb ≤ n + 2) :
    let js := tourIndexRange n (k.val + 1) jb
    js.foldl (alg1InnerStep t d E i k (alg1AccA d i k)) (0, T) =
      (js.foldl (fun alphaT m ↦
          if m.val = k.val + 1 then t i m else alphaT + t ⟨m.val - 1, by omega⟩ m) 0,
       relaxSegmentList t d D E T (js.map fun j ↦ ⟨i, k, j⟩)) := by
  induction jb, hkle using Nat.le_induction with
  | base => simp [tourIndexRange_of_le n le_rfl]
  | succ m hm ih =>
    let jCur : Fin (n + 2) := ⟨m, by omega⟩; have hkj : k < jCur := Fin.mk_lt_mk.mpr hm
    have ⟨_, _, _, hc⟩ := alg1_accumulators_eq_coordArcTime t d hik hkj
    have hpart : IsPartitionNode t d D E i k jCur ↔ coordArcTime t d i k jCur ≤ E := by
      simp [isPartitionNode_def, hik.le, hkj, hik.ne', hkD]
    rw [tourIndexRange_snoc n hm (by omega)]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons,
      List.map_nil, relaxSegmentList_append, relaxSegmentList_cons, relaxSegmentList_nil,
      ih (by omega)]
    unfold alg1InnerStep; dsimp only
    rw [← alg1AccAlphaT_step t i k hm (by omega),
      show max (alg1AccAlphaT t i k jCur) (alg1AccA d i k + d k jCur) =
        coordArcTime t d i k jCur from hc]
    ext1; · rfl
    dsimp only
    let Tprev := relaxSegmentList t d D E T ((tourIndexRange n (k.val + 1) m).map (⟨i, k, ·⟩))
    change (if coordArcTime t d i k jCur ≤ E then
        Function.update Tprev jCur (min (Tprev jCur) (Tprev i + ↑(coordArcTime t d i k jCur)))
      else Tprev) = relaxSegment t d D E Tprev ⟨i, k, jCur⟩
    by_cases hE : coordArcTime t d i k jCur ≤ E
    · simp only [hE, ↓reduceIte, relaxSegment_of_isPartitionNode t d D E Tprev
        (seg := ⟨i, k, jCur⟩) (hpart.mpr hE)]
    · simp only [hE, ↓reduceIte, relaxSegment_of_not_isPartitionNode t d D E Tprev
        (seg := ⟨i, k, jCur⟩) (mt hpart.mp hE)]
private lemma alg1MiddleLoop_eq (i : Fin (n + 2)) (T : Fin (n + 2) → WithTop ℝ) {kb : ℕ}
    (hikb : i.val ≤ kb) (hkbD : kb ≤ i.val + D) (hkbn : kb ≤ n) :
    let ks := tourIndexRange n (i.val + 1) (kb + 1)
    ks.foldl (alg1MiddleStep t d E i) (0, T) =
      (alg1AccA d i ⟨kb, by omega⟩, relaxSegmentList t d D E T
        (ks.flatMap fun k ↦ (tourIndexRange n (k.val + 1) (n + 2)).map fun j ↦ ⟨i, k, j⟩)) := by
  induction kb, hikb using Nat.le_induction with
  | base => simp [tourIndexRange_of_le n le_rfl, alg1AccA]
  | succ m hm ih =>
    let kPrev : Fin (n + 2) := ⟨m, by omega⟩; let kCur : Fin (n + 2) := ⟨m + 1, by omega⟩
    have hikCur : i < kCur := Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le hm)
    have haNext : alg1AccA d i kPrev + d kPrev kCur = alg1AccA d i kCur := by
      rw [alg1AccA_eq_subseqEdgeSum d (Fin.mk_le_mk.mpr hm), alg1AccA_eq_subseqEdgeSum d hikCur.le,
        ← subseqEdgeSum_succ d (a := kPrev) (b := kCur) rfl,
        ← subseqEdgeSum_add_split d (Fin.mk_le_mk.mpr hm) (Fin.mk_le_mk.mpr (Nat.le_succ m))]
    rw [tourIndexRange_snoc n (by omega) (by omega)]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, relaxSegmentList_append,
      ih (by omega) (by omega)]
    unfold alg1MiddleStep; dsimp only; change (alg1AccA d i kPrev + d ⟨kCur.val - 1, _⟩ kCur, _) = _
    rw [show (⟨kCur.val - 1, by omega⟩ : Fin (n + 2)) = kPrev from Fin.ext rfl, haNext,
      alg1InnerLoop_eq t d D E hikCur (by simp [kCur]; omega) _ (by simp [kCur]; omega) le_rfl]

/-- The imperative nested-loop output `alg1Run t d D E` equals
`relaxSegmentList t d D E (alg1InitDist n) (alg1Schedule n D)`. -/
theorem alg1Run_eq_relaxSegmentList :
    alg1Run t d D E = relaxSegmentList t d D E (alg1InitDist n) (alg1Schedule n D) := by
  rw [alg1Run_def, alg1Schedule_def, relaxSegmentList_flatMap]
  have hcongr : ∀ (xs : List (Fin (n + 2))) (T : Fin (n + 2) → WithTop ℝ),
      (∀ i ∈ xs, i.val < n + 1) → xs.foldl (alg1OuterStep t d D E) T =
        xs.foldl (fun acc i ↦ relaxSegmentList t d D E acc (alg1OuterSchedule n D i)) T := by
    intro xs T hxs; induction xs generalizing T with
    | nil => rfl
    | cons i xs ih =>
      have hi1 : i.val + 1 < n + 2 := by have := hxs i List.mem_cons_self; omega
      let i1 : Fin (n + 2) := ⟨i.val + 1, hi1⟩
      have hstep : alg1OuterStep t d D E T i =
          relaxSegmentList t d D E T (alg1OuterSchedule n D i) := by
        unfold alg1OuterStep alg1OuterSchedule; simp only [hi1, ↓reduceDIte, relaxSegmentList_cons]
        have hcarry : relaxSegment t d D E T ⟨i, i, i1⟩ =
            Function.update T i1 (min (T i1) (T i + (t i i1 : WithTop ℝ))) := by
          rw [relaxSegment_of_isPartitionNode t d D E T
            (isPartitionNode_succ t d D E (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)))]
          simp [coordArcTime_self, subseqEdgeSum_succ t (a := i) (b := i1) rfl]
        rw [hcarry]; by_cases hmin : i.val ≤ min (i.val + D) n
        · rw [alg1MiddleLoop_eq t d D E i _ hmin (Nat.min_le_left _ _) (Nat.min_le_right _ _)]
        · simp [i1, tourIndexRange_of_le n (show min (i.val + D) n + 1 ≤ i.val + 1 by omega)]
      simp only [List.foldl_cons, hstep]; exact ih _ fun x hx ↦ hxs x (List.mem_cons_of_mem i hx)
  exact hcongr _ _ fun i hi ↦ ((mem_tourIndexRange_iff (by omega)).mp hi).2

/-- Distance vector after the first `r` candidate relaxations of `alg1Schedule n D`. -/
noncomputable def alg1DistAtStep (r : ℕ) : Fin (n + 2) → WithTop ℝ :=
  relaxSegmentList t d D E (alg1InitDist n) ((alg1Schedule n D).take r)
theorem alg1DistAtStep_def (r : ℕ) :
    alg1DistAtStep t d D E r =
      relaxSegmentList t d D E (alg1InitDist n) ((alg1Schedule n D).take r) := rfl
@[simp, grind =] theorem alg1DistAtStep_zero : alg1DistAtStep t d D E 0 = alg1InitDist n := by
  simp [alg1DistAtStep_def]
/-- Evaluating `alg1DistAtStep` after `(alg1Schedule n D).length` steps yields `alg1Run`. -/
theorem alg1DistAtStep_length :
    alg1DistAtStep t d D E (alg1Schedule n D).length = alg1Run t d D E := by
  rw [alg1DistAtStep_def, List.take_length, alg1Run_eq_relaxSegmentList]

/-! ### Upper-Bound Invariant and Absorbing Stability -/

/-- A single segment relaxation never increases any entry of the distance vector `T`. -/
theorem relaxSegment_le (T : Fin (n + 2) → WithTop ℝ) (seg : PartitionSegment n)
    (j : Fin (n + 2)) : relaxSegment t d D E T seg j ≤ T j := by
  by_cases hpart : IsPartitionNode t d D E seg.launch seg.partNode seg.recovery
  · rw [relaxSegment_of_isPartitionNode t d D E T hpart]
    by_cases hj : j = seg.recovery <;> simp [hj]
  · rw [relaxSegment_of_not_isPartitionNode t d D E T hpart]
/-- Any sequence of segment relaxations never increases any entry of the distance vector `T`. -/
theorem relaxSegmentList_le (T : Fin (n + 2) → WithTop ℝ) (steps : List (PartitionSegment n))
    (j : Fin (n + 2)) : relaxSegmentList t d D E T steps j ≤ T j := by
  induction steps generalizing T with
  | nil => exact le_rfl
  | cons seg steps ih => exact (ih _).trans (relaxSegment_le t d D E T seg j)

private lemma shortestDist_le_relaxSegment {T : Fin (n + 2) → WithTop ℝ}
    (hT : ∀ u : Fin (n + 2), (mdSppShortestDist t d D E u : WithTop ℝ) ≤ T u)
    (seg : PartitionSegment n) (j : Fin (n + 2)) :
    (mdSppShortestDist t d D E j : WithTop ℝ) ≤ relaxSegment t d D E T seg j := by
  by_cases hpart : IsPartitionNode t d D E seg.launch seg.partNode seg.recovery
  · rw [relaxSegment_of_isPartitionNode t d D E T hpart]; by_cases hj : j = seg.recovery
    · subst hj; rw [Function.update_self, le_min_iff]; refine ⟨hT seg.recovery, ?_⟩
      have hlaunch := hT seg.launch; cases hTl : T seg.launch with
      | top => simp
      | coe v =>
        rw [hTl] at hlaunch; rw [← WithTop.coe_add, WithTop.coe_le_coe]
        linarith [mdSppShortestDist_triangle t d D E hpart, WithTop.coe_le_coe.mp hlaunch]
    · rw [Function.update_of_ne hj]; exact hT j
  · rw [relaxSegment_of_not_isPartitionNode t d D E T hpart]; exact hT j

/-- After any sequence of candidate segment relaxations starting from `alg1InitDist n`, every
node label `T j` remains at least `mdSppShortestDist t d D E j`. -/
theorem relaxSegmentList_shortestDist_le (steps : List (PartitionSegment n)) (j : Fin (n + 2)) :
    (mdSppShortestDist t d D E j : WithTop ℝ) ≤
      relaxSegmentList t d D E (alg1InitDist n) steps j := by
  have hgen : ∀ (T : Fin (n + 2) → WithTop ℝ),
      (∀ u, (mdSppShortestDist t d D E u : WithTop ℝ) ≤ T u) →
      ∀ u, (mdSppShortestDist t d D E u : WithTop ℝ) ≤ relaxSegmentList t d D E T steps u := by
    induction steps with
    | nil => intro T hT u; exact hT u
    | cons seg steps ih => intro T hT u; exact ih _ (shortestDist_le_relaxSegment t d D E hT seg) u
  refine hgen (alg1InitDist n) (fun u ↦ ?_) j; by_cases hu : u = 0; · subst hu; simp
  · rw [alg1InitDist_of_ne_zero hu]; exact le_top
/-- At every relaxation step `r`, `alg1DistAtStep t d D E r j` bounds `mdSppShortestDist` above. -/
theorem alg1_upper_bound (r : ℕ) (j : Fin (n + 2)) :
    (mdSppShortestDist t d D E j : WithTop ℝ) ≤ alg1DistAtStep t d D E r j :=
  relaxSegmentList_shortestDist_le t d D E ((alg1Schedule n D).take r) j
/-- Monotonicity across relaxation steps: `alg1DistAtStep` is non-increasing in `r`. -/
theorem alg1DistAtStep_antitone {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (j : Fin (n + 2)) :
    alg1DistAtStep t d D E r₂ j ≤ alg1DistAtStep t d D E r₁ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [alg1DistAtStep_def, alg1DistAtStep_def, List.take_add, relaxSegmentList_append]
  exact relaxSegmentList_le t d D E _ _ j
/-- Absorbing optimality along appended relaxation lists once `T j = mdSppShortestDist`. -/
theorem relaxSegmentList_eq_shortestDist_append {steps₁ : List (PartitionSegment n)}
    (steps₂ : List (PartitionSegment n)) {j : Fin (n + 2)}
    (heq : relaxSegmentList t d D E (alg1InitDist n) steps₁ j =
      (mdSppShortestDist t d D E j : WithTop ℝ)) :
    relaxSegmentList t d D E (alg1InitDist n) (steps₁ ++ steps₂) j =
      (mdSppShortestDist t d D E j : WithTop ℝ) := by
  refine le_antisymm ?_ (relaxSegmentList_shortestDist_le t d D E (steps₁ ++ steps₂) j)
  rw [relaxSegmentList_append, ← heq]; exact relaxSegmentList_le t d D E _ steps₂ j
/-- Absorbing optimality across schedule steps: once `alg1DistAtStep` reaches `mdSppShortestDist`
at step `r₁`, it retains that value for all `r₂ ≥ r₁`. -/
theorem alg1_eq_shortestDist_stable {r₁ r₂ : ℕ} {j : Fin (n + 2)} (hr : r₁ ≤ r₂)
    (heq : alg1DistAtStep t d D E r₁ j = (mdSppShortestDist t d D E j : WithTop ℝ)) :
    alg1DistAtStep t d D E r₂ j = (mdSppShortestDist t d D E j : WithTop ℝ) :=
  le_antisymm ((alg1DistAtStep_antitone t d D E hr j).trans_eq heq) (alg1_upper_bound t d D E r₂ j)

/-! ### Sequential Relaxations Along Shortest Partition Prefixes -/

private lemma sublist_snoc_split {α : Type*} {q l : List α} (h : q.Sublist l) :
    ∀ {p : List α} {x : α}, q = p ++ [x] → ∃ a b : List α, l = a ++ [x] ++ b ∧ p.Sublist a := by
  induction h with
  | slnil => intro p x hp; simp at hp
  | cons y _ ih =>
    intro p x hp; obtain ⟨a, b, rfl, hpa⟩ := ih hp; exact ⟨y :: a, b, rfl, List.Sublist.cons y hpa⟩
  | cons_cons y _ ih =>
    intro p x hp; cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
      exact ⟨[], _, rfl, List.Sublist.slnil⟩
    | cons z p' =>
      simp only [List.cons_append, List.cons.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
      obtain ⟨a, b, rfl, hp'a⟩ := ih rfl; exact ⟨y :: a, b, rfl, List.Sublist.cons_cons y hp'a⟩

/-- Sequentially relaxing any segment list `steps` containing a shortest partition prefix `P_r` as
a sublist from `alg1InitDist n` produces `mdSppShortestDist t d D E r` at node `r`. -/
theorem relaxSegmentList_eq_shortestDist_of_sublist {r : Fin (n + 2)}
    {P_r steps : List (PartitionSegment n)}
    (hPr : IsShortestPartitionPrefix t d D E r P_r) (hsub : P_r.Sublist steps) :
    relaxSegmentList t d D E (alg1InitDist n) steps r =
      (mdSppShortestDist t d D E r : WithTop ℝ) := by
  induction P_r using List.reverseRecOn generalizing r steps with
  | nil =>
    have hr0 : r = 0 := (isPartitionPrefix_nil t d D E r).mp hPr.1; subst hr0
    simpa using relaxSegmentList_eq_shortestDist_append t d D E steps
      (by simp : relaxSegmentList t d D E (alg1InitDist n) [] 0 = _)
  | append_singleton P' seg ih =>
    obtain ⟨steps₁, steps₂, rfl, hsub'⟩ := sublist_snoc_split hsub rfl
    obtain ⟨hP', hkstar, hbell⟩ := isShortestPartitionPrefix_snoc_substructure hPr
    have hrec : seg.recovery = r := ((isPartitionPrefix_snoc t d D E r P' seg).mp hPr.1).2.1
    subst hrec; refine relaxSegmentList_eq_shortestDist_append t d D E steps₂ ?_
    rw [relaxSegmentList_append, relaxSegmentList_cons, relaxSegmentList_nil,
      relaxSegment_of_isPartitionNode t d D E _ hkstar.1, Function.update_self,
      ih hP' hsub', ← WithTop.coe_add, ← hbell]
    exact min_eq_right (relaxSegmentList_shortestDist_le t d D E steps₁ seg.recovery)

private noncomputable def alg1PrefixSchedule (m : ℕ) : Fin (n + 2) → WithTop ℝ :=
  relaxSegmentList t d D E (alg1InitDist n) ((tourIndexRange n 0 m).flatMap (alg1OuterSchedule n D))
private lemma alg1PrefixSchedule_antitone {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (h2 : m₂ ≤ n + 2)
    (j : Fin (n + 2)) : alg1PrefixSchedule t d D E m₂ j ≤ alg1PrefixSchedule t d D E m₁ j := by
  unfold alg1PrefixSchedule
  rw [tourIndexRange_split n (Nat.zero_le m₁) hm h2, List.flatMap_append, relaxSegmentList_append]
  exact relaxSegmentList_le t d D E _ _ j
private lemma alg1PrefixSchedule_carried {a b : Fin (n + 2)} (hab : a ≤ b) {v : ℝ}
    (ha : alg1PrefixSchedule t d D E a.val a ≤ (v : WithTop ℝ)) :
    alg1PrefixSchedule t d D E b.val b ≤ ((v + subseqEdgeSum t a b : ℝ) : WithTop ℝ) := by
  rcases b with ⟨bv, hbv⟩; have hle : a.val ≤ bv := hab
  induction bv, hle using Nat.le_induction with
  | base =>
    change alg1PrefixSchedule t d D E a.val a ≤ ((v + subseqEdgeSum t a a : ℝ) : WithTop ℝ)
    simpa using ha
  | succ m hm ih =>
    have hm_lt : m < n + 2 := by omega
    let u : Fin (n + 2) := ⟨m, hm_lt⟩; let u1 : Fin (n + 2) := ⟨m + 1, hbv⟩
    have ih' : alg1PrefixSchedule t d D E m u ≤ ((v + subseqEdgeSum t a u : ℝ) : WithTop ℝ) :=
      ih hm_lt (Fin.mk_le_mk.mpr hm)
    obtain ⟨tail, hout⟩ : ∃ tail, alg1OuterSchedule n D u = ⟨u, u, u1⟩ :: tail :=
      ⟨_, by simp only [alg1OuterSchedule, show u.val + 1 < n + 2 from hbv, ↓reduceDIte]; rfl⟩
    change alg1PrefixSchedule t d D E (m + 1) u1 ≤ ((v + subseqEdgeSum t a u1 : ℝ) : WithTop ℝ)
    unfold alg1PrefixSchedule at ih' ⊢
    rw [tourIndexRange_snoc n (Nat.zero_le m) hm_lt, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, relaxSegmentList_append, hout, relaxSegmentList_cons]
    refine (relaxSegmentList_le t d D E _ tail u1).trans ?_
    rw [relaxSegment_of_isPartitionNode t d D E _ (seg := ⟨u, u, u1⟩)
      (isPartitionNode_succ t d D E (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))), Function.update_self]
    refine min_le_of_right_le ?_
    cases hTu : relaxSegmentList t d D E (alg1InitDist n)
        ((tourIndexRange n 0 m).flatMap (alg1OuterSchedule n D)) u with
    | top => rw [hTu] at ih'; exact absurd ih' (by simp)
    | coe w =>
      rw [hTu] at ih'; rw [coordArcTime_self, subseqEdgeSum_succ t (a := u) (b := u1) rfl,
        ← WithTop.coe_add, WithTop.coe_le_coe, subseqEdgeSum_add_split t (b := u)
          (Fin.mk_le_mk.mpr hm) (Fin.mk_le_mk.mpr (Nat.le_succ m)),
        subseqEdgeSum_succ t (a := u) (b := u1) rfl]
      linarith [WithTop.coe_le_coe.mp ih']

/-- Given any shortest partition prefix `P_r` to position `r`, executing `alg1Run` relaxes every
sortie segment of `P_r` directly and every carried segment of `P_r` through unit carried steps,
producing `alg1Run t d D E r = mdSppShortestDist t d D E r`. -/
theorem alg1Run_eq_shortestDist_of_isShortestPartitionPrefix {r : Fin (n + 2)}
    {P_r : List (PartitionSegment n)} (hPr : IsShortestPartitionPrefix t d D E r P_r) :
    alg1Run t d D E r = (mdSppShortestDist t d D E r : WithTop ℝ) := by
  have hpref_eq : ∀ {q : Fin (n + 2)} {P : List (PartitionSegment n)},
      IsShortestPartitionPrefix t d D E q P →
      alg1PrefixSchedule t d D E q.val q = (mdSppShortestDist t d D E q : WithTop ℝ) := by
    intro q P hP; induction P using List.reverseRecOn generalizing q with
    | nil =>
      have hq0 : q = 0 := (isPartitionPrefix_nil t d D E q).mp hP.1; subst hq0
      simp [alg1PrefixSchedule, tourIndexRange_of_le n le_rfl]
    | append_singleton P' seg ih =>
      obtain ⟨hP', hkstar, hbell⟩ := isShortestPartitionPrefix_snoc_substructure hP
      have hrec : seg.recovery = q := ((isPartitionPrefix_snoc t d D E q P' seg).mp hP.1).2.1
      subst hrec; have iha := ih hP'
      refine le_antisymm ?_ (relaxSegmentList_shortestDist_le t d D E _ seg.recovery)
      by_cases hcarry : seg.partNode = seg.launch
      · rw [hbell, hcarry, coordArcTime_self]
        exact alg1PrefixSchedule_carried t d D E (hkstar.1.1.trans hkstar.1.2.1.le) iha.le
      · rcases hkstar.1 with ⟨hik, hkj, hcarry' | ⟨hkD, hE⟩⟩
        · exact absurd hcarry' hcarry
        · have hlv : seg.launch.val < seg.partNode.val :=
            Fin.lt_def.mp (lt_of_le_of_ne hik (Ne.symm hcarry))
          have hkv : seg.partNode.val < seg.recovery.val := hkj
          have hmem : seg ∈ alg1OuterSchedule n D seg.launch := by
            unfold alg1OuterSchedule
            simp only [show seg.launch.val + 1 < n + 2 by omega, ↓reduceDIte, List.mem_cons]
            exact Or.inr (List.mem_flatMap.mpr ⟨seg.partNode,
              (mem_tourIndexRange_iff (by omega)).mpr ⟨by omega, by omega⟩, List.mem_map.mpr
              ⟨seg.recovery, (mem_tourIndexRange_iff le_rfl).mpr ⟨by omega, seg.recovery.isLt⟩,
                by cases seg; rfl⟩⟩)
          obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
          refine (alg1PrefixSchedule_antitone t d D E (m₁ := seg.launch.val + 1)
            (by omega) (by omega) seg.recovery).trans ?_
          unfold alg1PrefixSchedule
          rw [tourIndexRange_snoc n (Nat.zero_le _) seg.launch.isLt, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, hsplit, ← List.append_assoc,
            relaxSegmentList_append, relaxSegmentList_cons]
          refine (relaxSegmentList_le t d D E _ post seg.recovery).trans ?_
          rw [relaxSegment_of_isPartitionNode t d D E _ ⟨hik, hkj, Or.inr ⟨hkD, hE⟩⟩,
            Function.update_self, relaxSegmentList_eq_shortestDist_append t d D E pre iha,
            ← WithTop.coe_add, ← hbell]; exact min_le_right _ _
  refine le_antisymm ?_ ?_
  · rw [alg1Run_eq_relaxSegmentList, alg1Schedule_def]
    exact (alg1PrefixSchedule_antitone t d D E (Nat.le_of_lt_succ r.isLt) (by omega) r).trans_eq
      (hpref_eq hPr)
  · rw [alg1Run_eq_relaxSegmentList]; exact relaxSegmentList_shortestDist_le t d D E _ r

/-- After `alg1Run` completes, the computed distance at every tour position `r : Fin (n + 2)`
equals `mdSppShortestDist t d D E r`. -/
theorem alg1Run_eq_shortestDist (r : Fin (n + 2)) :
    alg1Run t d D E r = (mdSppShortestDist t d D E r : WithTop ℝ) := by
  obtain ⟨P_r, hPr⟩ := exists_isShortestPartitionPrefix t d D E r
  exact alg1Run_eq_shortestDist_of_isShortestPartitionPrefix t d D E hPr

/-! ### Exact MD-SPP Optimality and Cubic Time Complexity -/

/-- At `Fin.last (n + 1)`, `alg1Run` equals `mdSppOptimalCompletionTime t d D E`. -/
theorem alg1Run_last_eq :
    alg1Run t d D E (Fin.last (n + 1)) = (mdSppOptimalCompletionTime t d D E : WithTop ℝ) := by
  rw [mdSppOptimalCompletionTime_def]; exact alg1Run_eq_shortestDist t d D E (Fin.last (n + 1))
/-- Real-valued tour completion time returned by `alg1Run` at `Fin.last (n + 1)`. -/
noncomputable def alg1CompletionTime : ℝ := (alg1Run t d D E (Fin.last (n + 1))).untopD 0
theorem alg1CompletionTime_def :
    alg1CompletionTime t d D E = (alg1Run t d D E (Fin.last (n + 1))).untopD 0 := rfl
/-- The completion time computed by `alg1CompletionTime` equals `mdSppOptimalCompletionTime`. -/
@[simp, grind =] theorem alg1CompletionTime_eq :
    alg1CompletionTime t d D E = mdSppOptimalCompletionTime t d D E := by
  rw [alg1CompletionTime_def, alg1Run_last_eq]; rfl
/-- Every MD-SPP instance admits an optimal full tour partition whose completion time equals
`alg1CompletionTime t d D E`. -/
theorem exists_isShortestTourPartition_alg1CompletionTime :
    ∃ P : List (PartitionSegment n), IsShortestTourPartition t d D E P ∧
      partitionCompletionTime t d P = alg1CompletionTime t d D E := by
  obtain ⟨P, hP⟩ := exists_isShortestTourPartition t d D E
  exact ⟨P, hP, hP.2.trans (alg1CompletionTime_eq t d D E).symm⟩

end SplitInstance

/-- Maximum number of candidate partition-node evaluations `∑_{i=0}^n ∑_{j=i+1}^{n+1} (j - i)`
across all forward subsequences `(i, ..., j)` of an `n`-customer TSP tour. -/
def maxPartitionOps (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (i + 1) (n + 1), (j - i)
theorem maxPartitionOps_def (n : ℕ) :
    maxPartitionOps n = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (i + 1) (n + 1), (j - i) :=
  rfl
private lemma sum_Icc_sub_eq (i n : ℕ) :
    ∑ j ∈ Finset.Icc (i + 1) (n + 1), (j - i) = ∑ k ∈ Finset.Icc i n, (n + 1 - k) := by
  refine Finset.sum_nbij' (fun j ↦ n + 1 + i - j) (fun k ↦ n + 1 + i - k) ?_ ?_ ?_ ?_ ?_ <;>
    (intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega)

/-- Exact polynomial identity `6 * maxPartitionOps n = (n + 1) * (n + 2) * (n + 3)`. -/
theorem six_mul_maxPartitionOps_eq (n : ℕ) :
    6 * maxPartitionOps n = (n + 1) * (n + 2) * (n + 3) := by
  have htri : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (m - i) = m * (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      have hcongr : ∑ i ∈ Finset.range m, (m + 1 - (i + 1)) = ∑ i ∈ Finset.range m, (m - i) :=
        Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_add_right m 1 i
      rw [Finset.sum_range_succ', Nat.sub_zero, hcongr, Nat.mul_add, ihm]; ring
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : maxPartitionOps (n + 1) =
        maxPartitionOps n + ∑ i ∈ Finset.range (n + 2), (n + 2 - i) := by
      conv_lhs => rw [maxPartitionOps_def, Finset.sum_range_succ]
      conv_rhs => rw [maxPartitionOps_def, Finset.sum_range_succ (fun i ↦ n + 2 - i) (n + 1)]
      have hcol : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (i + 1) (n + 2), (j - i) =
          (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (i + 1) (n + 1), (j - i)) +
            ∑ i ∈ Finset.range (n + 1), (n + 2 - i) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiv : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hins : Finset.Icc (i + 1) (n + 2) = insert (n + 2) (Finset.Icc (i + 1) (n + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), Nat.add_comm]
      rw [hcol, show ∑ j ∈ Finset.Icc (n + 2) (n + 2), (j - (n + 1)) = n + 2 - (n + 1) by simp,
        Nat.add_assoc]
    rw [hstep, Nat.mul_add, ih]; linarith [htri (n + 2)]

/-- Real-valued closed-form formula
`(maxPartitionOps n : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) / 6`. -/
theorem coe_maxPartitionOps (n : ℕ) :
    (maxPartitionOps n : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) / 6 := by
  have h : (6 : ℝ) * (maxPartitionOps n : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by
    exact_mod_cast six_mul_maxPartitionOps_eq n
  linarith
/-- Binomial-coefficient identity `maxPartitionOps n = (n + 3).choose 3`. -/
theorem maxPartitionOps_eq_choose (n : ℕ) : maxPartitionOps n = (n + 3).choose 3 := by
  have hchoose2 : ∀ m : ℕ, 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ihm =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.mul_add, ihm]; ring
  have hchoose3 : 6 * (n + 3).choose 3 = (n + 1) * (n + 2) * (n + 3) := by
    induction n with
    | zero => decide
    | succ m ihm =>
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.choose_succ_succ, Nat.mul_add, ihm]
      have h2 := hchoose2 (m + 1); rw [show m + 1 + 2 = m + 3 by omega] at h2; linarith
  linarith [six_mul_maxPartitionOps_eq n]
/-- Tight cubic asymptotic growth `(maxPartitionOps n : ℝ) =Θ[Filter.atTop] (n : ℝ) ^ 3`. -/
theorem maxPartitionOps_isTheta :
    (fun n : ℕ ↦ (maxPartitionOps n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.antisymm
    (Asymptotics.IsBigO.of_bound (4 : ℝ) (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
    (Asymptotics.IsBigO.of_bound (6 : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_))
  · have hx : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      coe_maxPartitionOps]
    nlinarith [show ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 6 * (n : ℝ) ^ 2 by nlinarith]
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
      coe_maxPartitionOps]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]

/-- Total number of candidate segment relaxations scheduled by `alg1Schedule n D`. -/
def alg1StepCount (n D : ℕ) : ℕ := (alg1Schedule n D).length
theorem alg1StepCount_def (n D : ℕ) : alg1StepCount n D = (alg1Schedule n D).length := rfl
private lemma length_flatMap_sum {α β : Type*} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x ↦ (f x).length).sum := by induction xs <;> simp [*]
private lemma sum_tourIndexRange_eq {n lo hi : ℕ} (hhi : hi ≤ n + 2) (g : ℕ → ℕ) :
    ((tourIndexRange n lo hi).map fun x ↦ g x.val).sum = ∑ x ∈ Finset.Ico lo hi, g x := by
  by_cases hle : hi ≤ lo
  · simp [tourIndexRange_of_le n hle, Finset.Ico_eq_empty_of_le hle]
  · have hle' : lo ≤ hi := by omega
    clear hle; induction hi, hle' using Nat.le_induction with
    | base => simp [tourIndexRange_of_le n le_rfl]
    | succ m hm ih =>
      rw [tourIndexRange_snoc n hm (by omega), List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, ih (by omega), Finset.sum_Ico_succ_top hm]; rfl

/-- For every customer count `n` and drop limit `D`, `alg1StepCount n D ≤ maxPartitionOps n`. -/
theorem alg1StepCount_le_maxPartitionOps (n D : ℕ) :
    alg1StepCount n D ≤ maxPartitionOps n := by
  rw [alg1StepCount_def, alg1Schedule_def, length_flatMap_sum]
  let rowSum : ℕ → ℕ := fun iv ↦ 1 + ∑ k ∈ Finset.Icc (iv + 1) (min (iv + D) n), (n + 1 - k)
  have hmap : ((tourIndexRange n 0 (n + 1)).map fun i ↦ (alg1OuterSchedule n D i).length) =
      (tourIndexRange n 0 (n + 1)).map fun i ↦ rowSum i.val := by
    refine List.map_congr_left fun i hi ↦ ?_
    have hiv : i.val < n + 1 := ((mem_tourIndexRange_iff (by omega)).mp hi).2
    unfold alg1OuterSchedule
    simp only [show i.val + 1 < n + 2 by omega, ↓reduceDIte, List.length_cons, length_flatMap_sum]
    have hinner : ((tourIndexRange n (i.val + 1) (min (i.val + D) n + 1)).map fun k ↦
        ((tourIndexRange n (k.val + 1) (n + 2)).map fun j ↦
          (⟨i, k, j⟩ : PartitionSegment n)).length) =
        (tourIndexRange n (i.val + 1) (min (i.val + D) n + 1)).map fun k ↦ n + 1 - k.val :=
      List.map_congr_left fun k _ ↦ by rw [List.length_map, tourIndexRange_length le_rfl]; omega
    rw [hinner, sum_tourIndexRange_eq (by omega) (fun kv ↦ n + 1 - kv)]; exact Nat.add_comm _ 1
  rw [hmap, sum_tourIndexRange_eq (by omega) rowSum,
    show Finset.Ico 0 (n + 1) = Finset.range (n + 1) by ext x; simp, maxPartitionOps_def]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hiv : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hins : Finset.Icc i n = insert i (Finset.Icc (i + 1) n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [sum_Icc_sub_eq i n, hins, Finset.sum_insert (by simp)]
  exact Nat.add_le_add (by omega)
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.min_le_right _ _)))

/-- Uniform cubic operation-count bound: for any drop-limit schedule `D : ℕ → ℕ`,
`(alg1StepCount n (D n) : ℝ) =O[Filter.atTop] (n : ℝ) ^ 3`. -/
theorem alg1StepCount_isBigO (D : ℕ → ℕ) :
    (fun n : ℕ ↦ (alg1StepCount n (D n) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.trans ?_ maxPartitionOps_isTheta.isBigO
  refine Asymptotics.IsBigO.of_bound (1 : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact_mod_cast alg1StepCount_le_maxPartitionOps n (D n)

end Papers.arxiv_2403_18091
