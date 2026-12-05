module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Valued `O(n³)` Hungarian Algorithm & `CslibFrontier` Bridge

Real-valued `O(n³)` primal-dual Hungarian algorithm in `Cslib.Algorithms.Lean.TimeM ℕ` for the
`n × n` square assignment problem with real edge costs `c : Fin n × Fin n → ℝ`, directly mirroring
the alternating-tree and column-slack architecture of
`CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian` and certifying optimality via
`Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching`, `IsFeasiblePotential`, and `permMatching`.

Used in Section 5.2 (`LockedCandidatesMatching.lean`) to solve each square regular-`n`-gon
assignment subproblem in `O(n³)` time, together with `hungarian_int_orbital_bridge` directly
invoking upstream `Cslib.Algorithms.Lean.MaxFlow.hungarian` on integer-valued costs.

## Main definitions

* `Papers.arxiv_2403_19052.RealHungarianOutput`: returned minimum-cost perfect matching and
  certifying feasible potentials `(y, z : Fin n → ℝ)`.
* `Papers.arxiv_2403_19052.hungarianReal`: `O(n³)` `TimeM ℕ` primal-dual Hungarian solver over
  `ℝ`.

## Main results

* `Papers.arxiv_2403_19052.hungarianReal_time_le`: exact `O(n³)` running-time bound
  (`≤ 4 * n³ + 4 * n² + 2 * n`).
* `Papers.arxiv_2403_19052.hungarianReal_correct`: the returned matching is a minimum-cost
  perfect matching (`IsMinCostPerfectMatching (fun _ => true) c`) certified by feasible potentials.
* `Papers.arxiv_2403_19052.hungarianReal_perm`: extracts an optimal permutation
  `σ : Equiv.Perm (Fin n)` minimizing `∑ u, c (u, σ u)`.
* `Papers.arxiv_2403_19052.hungarian_int_orbital_bridge`: direct bridge to upstream
  `Cslib.Algorithms.Lean.MaxFlow.hungarian` and `hungarian_correct` on integer cost matrices.
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.MaxFlow

/-! ### Real-Valued Hungarian State & `O(n³)` Algorithm -/

private noncomputable def hgRowMinR {n : ℕ} (c : Fin n × Fin n → ℝ) (u : Fin n) : ℝ :=
  (List.finRange n).foldl (fun a v => min a (c (u, v))) (c (u, u))

private noncomputable def hgRedR {n : ℕ} (c : Fin n × Fin n → ℝ)
    (y z : Vector ℝ n) (u v : Fin n) : ℝ :=
  c (u, v) - vget y u - vget z v

private structure HgStateR (n : ℕ) where
  y : Vector ℝ n
  z : Vector ℝ n
  mate : Vector (Option (Fin n)) n
  used : Vector Bool n
  tree : Vector Bool n
  minv : Vector ℝ n
  path : Vector (List (Fin n × Fin n)) n

private noncomputable def hgArgminStepR {n : ℕ} (s : HgStateR n) (b : Option (Fin n))
    (j : Fin n) : Option (Fin n) := by
  classical
  exact
    if vget s.used j then b
    else match b with
      | none => some j
      | some k => if vget s.minv j < vget s.minv k then some j else some k

private noncomputable def hgArgminR {n : ℕ} (s : HgStateR n) : Option (Fin n) :=
  (List.finRange n).foldl (hgArgminStepR s) none

private noncomputable def hgDualR {n : ℕ} (s : HgStateR n) (δ : ℝ) : HgStateR n :=
  { s with
    y := Vector.ofFn fun i => if vget s.tree i then vget s.y i + δ else vget s.y i
    z := Vector.ofFn fun j => if vget s.used j then vget s.z j - δ else vget s.z j
    minv := Vector.ofFn fun j => if vget s.used j then vget s.minv j else vget s.minv j - δ }

private noncomputable def hgRelaxR {n : ℕ} (s : HgStateR n) (c : Fin n × Fin n → ℝ)
    (i j₁ : Fin n) : HgStateR n := by
  classical
  exact
    { s with
      minv := Vector.ofFn fun j =>
        if vget s.used j then vget s.minv j else min (vget s.minv j) (hgRedR c s.y s.z i j)
      path := Vector.ofFn fun j =>
        if !vget s.used j && decide (hgRedR c s.y s.z i j < vget s.minv j) then
          (i, j) :: vget s.path j₁
        else vget s.path j }

private noncomputable def hgInitR {n : ℕ} (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) (r : Fin n) : HgStateR n :=
  ⟨y, z, mate, Vector.replicate n false, Vector.ofFn fun i => decide (i = r),
    Vector.ofFn fun j => hgRedR c y z r j, Vector.ofFn fun j => [(r, j)]⟩

private noncomputable def hgExtendR {n : ℕ} (c : Fin n × Fin n → ℝ) (s : HgStateR n)
    (j₁ i₀ : Fin n) : HgStateR n :=
  hgRelaxR { s with used := vset s.used j₁ true, tree := vset s.tree i₀ true } c i₀ j₁

private noncomputable def hgLoopR {n : ℕ} (c : Fin n × Fin n → ℝ) :
    ℕ → HgStateR n → TimeM ℕ (HgStateR n)
  | 0, s => pure s
  | fuel + 1, s => do
    TimeM.tick (4 * n)
    match hgArgminR s with
    | none => pure s
    | some j₁ =>
      let s' := hgDualR s (vget s.minv j₁)
      match vget s'.mate j₁ with
      | none => pure { s' with mate := hgApplyEdges s'.mate (vget s'.path j₁) }
      | some i₀ => hgLoopR c fuel (hgExtendR c s' j₁ i₀)

private noncomputable def hgPhaseR {n : ℕ} (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) (r : Fin n) : TimeM ℕ (HgStateR n) := do
  TimeM.tick (3 * n)
  hgLoopR c n (hgInitR c y z mate r)

private noncomputable def hgRowsR {n : ℕ} (c : Fin n × Fin n → ℝ) :
    List (Fin n) → HgStateR n → TimeM ℕ (HgStateR n)
  | [], s => pure s
  | r :: rs, s => do
    let s' ← hgPhaseR c s.y s.z s.mate r
    hgRowsR c rs s'

private noncomputable def hgStartStateR {n : ℕ} (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) : HgStateR n :=
  ⟨y, z, mate, Vector.replicate n false, Vector.replicate n false, z, Vector.replicate n []⟩

/-- Output of the real-valued Hungarian algorithm: a perfect matching and certifying feasible
potentials `(y, z : Fin n → ℝ)`. -/
structure RealHungarianOutput (n : ℕ) where
  /-- The minimum-cost perfect matching. -/
  matching : Finset (Fin n × Fin n)
  /-- Row potentials. -/
  y : Fin n → ℝ
  /-- Column potentials. -/
  z : Fin n → ℝ

/-- **`O(n³)` real-valued Hungarian method** in `Cslib.Algorithms.Lean.TimeM ℕ`:
performs `O(n²)` row reduction followed by `n` alternating-tree phases of `≤ n` rounds (`O(n)`
per round) and `O(n)` matching extraction. -/
noncomputable def hungarianReal {n : ℕ} (c : Fin n × Fin n → ℝ) :
    TimeM ℕ (RealHungarianOutput n) := do
  TimeM.tick (n * n + n)
  let y := Vector.ofFn (hgRowMinR c)
  let z := Vector.replicate n (0 : ℝ)
  let mate := Vector.replicate n none
  let s ← hgRowsR c (List.finRange n) (hgStartStateR y z mate)
  TimeM.tick n
  let matching := (List.finRange n).foldl (hkMatchingStep s.mate) ∅
  pure ⟨matching, vget s.y, vget s.z⟩

/-! ### Running-Time Bound (`O(n³)`) -/

private lemma hgLoopR_time_le {n : ℕ} (c : Fin n × Fin n → ℝ) (fuel : ℕ) (s : HgStateR n) :
    (hgLoopR c fuel s).time ≤ fuel * (4 * n) := by
  induction fuel generalizing s with
  | zero => simp [hgLoopR, TimeM.time_pure]
  | succ fuel ih =>
    unfold hgLoopR
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hmul : (fuel + 1) * (4 * n) = 4 * n + fuel * (4 * n) := by ring
    cases ha : hgArgminR s with
    | none => simp only [TimeM.time_pure]; omega
    | some j₁ =>
      dsimp only
      cases hm : vget (hgDualR s (vget s.minv j₁)).mate j₁ with
      | none => simp only [TimeM.time_pure]; omega
      | some i₀ =>
        dsimp only
        have hrec := ih (hgExtendR c (hgDualR s (vget s.minv j₁)) j₁ i₀)
        omega

private lemma hgRowsR_time_le {n : ℕ} (c : Fin n × Fin n → ℝ)
    (rows : List (Fin n)) (s : HgStateR n) :
    (hgRowsR c rows s).time ≤ rows.length * (4 * n ^ 2 + 3 * n) := by
  induction rows generalizing s with
  | nil => simp [hgRowsR, TimeM.time_pure]
  | cons r rs ih =>
    unfold hgRowsR
    simp only [TimeM.time_bind, List.length_cons]
    have hph : (hgPhaseR c s.y s.z s.mate r).time ≤ 4 * n ^ 2 + 3 * n := by
      unfold hgPhaseR
      simp only [TimeM.time_bind, TimeM.time_tick]
      have hl := hgLoopR_time_le c n (hgInitR c s.y s.z s.mate r)
      have hsq : n * (4 * n) = 4 * n ^ 2 := by ring
      omega
    have hrec := ih (hgPhaseR c s.y s.z s.mate r).ret
    nlinarith

/-- **Running-time bound for `hungarianReal`**: exact `O(n³)` (`≤ 4 * n³ + 4 * n² + 2 * n`). -/
theorem hungarianReal_time_le {n : ℕ} (c : Fin n × Fin n → ℝ) :
    (hungarianReal c).time ≤ 4 * n ^ 3 + 4 * n ^ 2 + 2 * n := by
  unfold hungarianReal
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have hrows := hgRowsR_time_le c (List.finRange n)
    (hgStartStateR (Vector.ofFn (hgRowMinR c)) (Vector.replicate n 0) (Vector.replicate n none))
  simp only [List.length_finRange] at hrows
  have hexp : n * (4 * n ^ 2 + 3 * n) = 4 * n ^ 3 + 3 * n ^ 2 := by ring
  have hsq : n * n = n ^ 2 := by ring
  omega

/-! ### Primal-Dual Invariants & Correctness -/

private def HgArgminOKR {n : ℕ} (s : HgStateR n) (S : List (Fin n)) (b : Option (Fin n)) : Prop :=
  (b = none → ∀ j ∈ S, vget s.used j = true) ∧
    ∀ k, b = some k → vget s.used k = false ∧ ∀ j ∈ S, vget s.used j = false →
      vget s.minv k ≤ vget s.minv j

private lemma hgArgmin_foldlR {n : ℕ} (s : HgStateR n) (l : List (Fin n)) :
    ∀ (S : List (Fin n)) (b : Option (Fin n)), HgArgminOKR s S b →
      HgArgminOKR s (S ++ l) (l.foldl (hgArgminStepR s) b) := by
  classical
  induction l with
  | nil => intro S b h; simpa using h
  | cons x l ih =>
    intro S b h
    rw [List.foldl_cons, ← List.singleton_append, ← List.append_assoc]
    apply ih
    unfold HgArgminOKR at h
    unfold hgArgminStepR
    by_cases hx : vget s.used x = true
    · rw [ite_eq_left hx]
      refine ⟨fun hb j hj => (List.mem_append.mp hj).elim (h.1 hb j)
          (fun hj => List.mem_singleton.mp hj ▸ hx), fun k hk => ?_⟩
      obtain ⟨hk1, hk2⟩ := h.2 k hk
      refine ⟨hk1, fun j hj hju => (List.mem_append.mp hj).elim (hk2 j · hju) fun hj => ?_⟩
      exact (Bool.false_ne_true ((List.mem_singleton.mp hj ▸ hju).symm.trans hx)).elim
    · rw [ite_eq_right hx]
      have hx' : vget s.used x = false := Bool.eq_false_iff.mpr hx
      have hsome (m : Fin n) (hm : vget s.used m = false)
          (hS : ∀ j ∈ S, vget s.used j = false → vget s.minv m ≤ vget s.minv j)
          (hmx : vget s.minv m ≤ vget s.minv x) : HgArgminOKR s (S ++ [x]) (some m) := by
        refine ⟨(fun hb => nomatch hb), fun k hk => ?_⟩
        cases hk
        exact ⟨hm, fun j hj hju => (List.mem_append.mp hj).elim (hS j · hju)
          fun hj => List.mem_singleton.mp hj ▸ hmx⟩
      cases b with
      | none =>
        exact hsome x hx' (fun j hj hju =>
          absurd (hju.symm.trans (h.1 rfl j hj)) Bool.noConfusion) le_rfl
      | some k₀ =>
        obtain ⟨hk1, hk2⟩ := h.2 k₀ rfl
        dsimp only
        split_ifs with hlt
        · exact hsome x hx' (fun j hj hju => hlt.le.trans (hk2 j hj hju)) le_rfl
        · exact hsome k₀ hk1 hk2 (not_lt.mp hlt)

private lemma hgArgminR_none {n : ℕ} {s : HgStateR n} (h : hgArgminR s = none) :
    ∀ j, vget s.used j = true :=
  fun j => (hgArgmin_foldlR s (List.finRange n) [] none ⟨by simp, by simp⟩).1 h j (by simp)

private lemma hgArgminR_some {n : ℕ} {s : HgStateR n} {k : Fin n} (h : hgArgminR s = some k) :
    vget s.used k = false ∧ ∀ j, vget s.used j = false → vget s.minv k ≤ vget s.minv j := by
  obtain ⟨h1, h2⟩ := (hgArgmin_foldlR s (List.finRange n) [] none ⟨by simp, by simp⟩).2 k h
  exact ⟨h1, fun j hj => h2 j (by simp) hj⟩

private lemma hgDualR_y {n : ℕ} (s : HgStateR n) (δ : ℝ) (i : Fin n) :
    vget (hgDualR s δ).y i = if vget s.tree i = true then vget s.y i + δ else vget s.y i := by
  simp [hgDualR, vget]

private lemma hgDualR_z {n : ℕ} (s : HgStateR n) (δ : ℝ) (j : Fin n) :
    vget (hgDualR s δ).z j = if vget s.used j = true then vget s.z j - δ else vget s.z j := by
  simp [hgDualR, vget]

private lemma hgDualR_minv {n : ℕ} (s : HgStateR n) (δ : ℝ) (j : Fin n) :
    vget (hgDualR s δ).minv j =
      if vget s.used j = true then vget s.minv j else vget s.minv j - δ := by
  simp [hgDualR, vget]

private lemma hgRelaxR_minv {n : ℕ} (s : HgStateR n) (c : Fin n × Fin n → ℝ) (i j₁ j : Fin n) :
    vget (hgRelaxR s c i j₁).minv j =
      if vget s.used j = true then vget s.minv j
      else min (vget s.minv j) (hgRedR c s.y s.z i j) := by
  simp [hgRelaxR, vget]

private lemma hgRelaxR_path {n : ℕ} (s : HgStateR n) (c : Fin n × Fin n → ℝ) (i j₁ j : Fin n) :
    vget (hgRelaxR s c i j₁).path j =
      if vget s.used j = false ∧ hgRedR c s.y s.z i j < vget s.minv j then
        (i, j) :: vget s.path j₁
      else vget s.path j := by
  classical
  simp only [hgRelaxR, vget, Vector.getElem_ofFn, Fin.eta]
  exact if_congr ((Bool.and_eq_true _ _).to_iff.trans (and_congr (Bool.not_eq_true' _).to_iff
    decide_eq_true_iff)) rfl rfl

private structure HgPathR {n : ℕ} (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) (used tree : Vector Bool n) (minv : Vector ℝ n)
    (r j : Fin n) (q : List (Fin n × Fin n)) : Prop where
  ne_nil : q ≠ []
  head : ∀ e ∈ q.head?, e.2 = j ∧
    hgRedR c y z e.1 e.2 = if vget used j = true then 0 else vget minv j
  last : ∀ e ∈ q.getLast?, e.1 = r
  chain : q.IsChain fun a b => vget mate b.2 = some a.1
  nodup_fst : (q.map Prod.fst).Nodup
  nodup_snd : (q.map Prod.snd).Nodup
  tail : ∀ e ∈ q.tail, hgRedR c y z e.1 e.2 = 0 ∧ vget used e.2 = true
  tree : ∀ e ∈ q, vget tree e.1 = true

private structure HgInvR {n : ℕ} (c : Fin n × Fin n → ℝ) (r : Fin n) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) (used tree : Vector Bool n) (minv : Vector ℝ n)
    (path : Vector (List (Fin n × Fin n)) n) : Prop where
  matching : IsMatching (fun _ => true) (mateMatching mate)
  feas : ∀ i j, 0 ≤ hgRedR c y z i j
  tight : ∀ i j, vget mate j = some i → hgRedR c y z i j = 0
  root_free : ∀ j, vget mate j ≠ some r
  used_mate : ∀ j, vget used j = true → ∃ i, vget mate j = some i
  tree_iff : ∀ i, vget tree i = true ↔ i = r ∨ ∃ j, vget used j = true ∧ vget mate j = some i
  minv_le : ∀ i j, vget tree i = true → vget used j = false → vget minv j ≤ hgRedR c y z i j
  path_ok : ∀ j, HgPathR c y z mate used tree minv r j (vget path j)

private structure HgOuterR {n : ℕ} (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) : Prop where
  matching : IsMatching (fun _ => true) (mateMatching mate)
  feas : ∀ i j, 0 ≤ hgRedR c y z i j
  tight : ∀ i j, vget mate j = some i → hgRedR c y z i j = 0

private lemma mate_injR {n : ℕ} {mate : Vector (Option (Fin n)) n}
    (hM : IsMatching (fun _ => true) (mateMatching mate)) {i j j' : Fin n}
    (h : vget mate j = some i) (h' : vget mate j' = some i) : j = j' :=
  hM.2.1 i j j' (mem_mateMatching.mpr h) (mem_mateMatching.mpr h')

private lemma HgInvR.tree_iff_used {n : ℕ} {c : Fin n × Fin n → ℝ} {r : Fin n}
    {y z : Vector ℝ n} {mate : Vector (Option (Fin n)) n} {used tree : Vector Bool n}
    {minv : Vector ℝ n} {path : Vector (List (Fin n × Fin n)) n}
    (h : HgInvR c r y z mate used tree minv path) {i j : Fin n}
    (hm : vget mate j = some i) : vget tree i = true ↔ vget used j = true := by
  rw [h.tree_iff]
  refine ⟨?_, fun hj => .inr ⟨j, hj, hm⟩⟩
  rintro (rfl | ⟨j', hj', hm'⟩)
  · exact absurd hm (h.root_free j)
  · rwa [mate_injR h.matching hm hm']

private lemma HgInvR.minv_nonneg {n : ℕ} {c : Fin n × Fin n → ℝ} {r : Fin n}
    {y z : Vector ℝ n} {mate : Vector (Option (Fin n)) n} {used tree : Vector Bool n}
    {minv : Vector ℝ n} {path : Vector (List (Fin n × Fin n)) n}
    (h : HgInvR c r y z mate used tree minv path) {j : Fin n}
    (hj : vget used j = false) : 0 ≤ vget minv j := by
  obtain ⟨e, l, hq⟩ := List.exists_cons_of_ne_nil (h.path_ok j).ne_nil
  obtain ⟨_, h2⟩ := (h.path_ok j).head e (by simp [hq])
  simp only [hj, Bool.false_eq_true, ↓reduceIte] at h2
  exact h2 ▸ h.feas _ _

private lemma HgPathR.mem_cases {n : ℕ} {c : Fin n × Fin n → ℝ} {y z : Vector ℝ n}
    {mate : Vector (Option (Fin n)) n} {used tree : Vector Bool n} {minv : Vector ℝ n}
    {r j : Fin n} {q : List (Fin n × Fin n)}
    (hp : HgPathR c y z mate used tree minv r j q) {e : Fin n × Fin n}
    (he : e ∈ q) : e.2 = j ∨ vget used e.2 = true := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hp.ne_nil
  rcases List.mem_cons.mp he with rfl | he
  · exact .inl (hp.head e rfl).1
  · exact .inr (hp.tail e he).2

private lemma hgRedR_dual {n : ℕ} (c : Fin n × Fin n → ℝ) (s : HgStateR n) (δ : ℝ)
    (i j : Fin n) :
    hgRedR c (hgDualR s δ).y (hgDualR s δ).z i j =
      hgRedR c s.y s.z i j - (if vget s.tree i = true then δ else 0) +
        (if vget s.used j = true then δ else 0) := by
  unfold hgRedR
  rw [hgDualR_y, hgDualR_z]
  split_ifs <;> linarith

private lemma hgInvR_dual {n : ℕ} {c : Fin n × Fin n → ℝ} {r : Fin n} {s : HgStateR n}
    (h : HgInvR c r s.y s.z s.mate s.used s.tree s.minv s.path) {j₁ : Fin n}
    (hj₁ : vget s.used j₁ = false)
    (hmin : ∀ j, vget s.used j = false → vget s.minv j₁ ≤ vget s.minv j) :
    HgInvR c r (hgDualR s (vget s.minv j₁)).y (hgDualR s (vget s.minv j₁)).z s.mate s.used
      s.tree (hgDualR s (vget s.minv j₁)).minv s.path := by
  have hδ : 0 ≤ vget s.minv j₁ := h.minv_nonneg hj₁
  refine ⟨h.matching, fun i j => ?_, fun i j hm => ?_, h.root_free, h.used_mate, h.tree_iff,
    fun i j hi hj => ?_, fun j => ?_⟩
  · rw [hgRedR_dual]
    have := h.feas i j
    split_ifs with hi hj <;> try linarith
    have h1 := h.minv_le i j hi (Bool.eq_false_iff.mpr hj)
    have h2 := hmin j (Bool.eq_false_iff.mpr hj)
    linarith
  · rw [hgRedR_dual, h.tight i j hm, if_congr (h.tree_iff_used hm) rfl rfl]
    split_ifs <;> linarith
  · simp only [hgDualR_minv, hgRedR_dual, hi, hj, ↓reduceIte, Bool.false_eq_true]
    have := h.minv_le i j hi hj
    linarith
  · have hp := h.path_ok j
    refine ⟨hp.ne_nil, fun e he => ?_, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
      fun e he => ?_, hp.tree⟩
    · obtain ⟨h1, h2⟩ := hp.head e he
      refine ⟨h1, ?_⟩
      have het := hp.tree e (List.mem_of_mem_head? he)
      rw [hgRedR_dual, h2, ite_eq_left het, hgDualR_minv, h1]
      split_ifs <;> linarith
    · obtain ⟨h1, h2⟩ := hp.tail e he
      refine ⟨?_, h2⟩
      rw [hgRedR_dual, h1, ite_eq_left (hp.tree e (List.mem_of_mem_tail he)), ite_eq_left h2]
      linarith

private lemma hgAugmentR {n : ℕ} {c : Fin n × Fin n → ℝ} {r : Fin n}
    {y z : Vector ℝ n} {mate : Vector (Option (Fin n)) n}
    {used tree : Vector Bool n} {minv : Vector ℝ n} {path : Vector (List (Fin n × Fin n)) n}
    (h : HgInvR c r y z mate used tree minv path) {j₁ : Fin n} (hj₁ : vget used j₁ = false)
    (hz : vget minv j₁ = 0) (hfree : vget mate j₁ = none) :
    HgOuterR c y z (hgApplyEdges mate (vget path j₁)) ∧
      matchedLeft (mateMatching (hgApplyEdges mate (vget path j₁))) =
        insert r (matchedLeft (mateMatching mate)) := by
  have hq := h.path_ok j₁
  have hp : IsAugmentingPath (fun _ => true) (mateMatching mate) (vget path j₁).reverse := by
    refine ⟨List.reverse_ne_nil_iff.mpr hq.ne_nil, fun _ _ => rfl,
      by simpa only [List.map_reverse, List.nodup_reverse] using hq.nodup_fst,
      by simpa only [List.map_reverse, List.nodup_reverse] using hq.nodup_snd,
      fun e he hr => ?_, fun e he hv => ?_, ?_⟩
    · rw [List.head?_reverse] at he
      obtain ⟨v, hv⟩ := mem_matchedLeft.mp (hq.last e he ▸ hr)
      exact h.root_free v (mem_mateMatching.mp hv)
    · rw [List.getLast?_reverse] at he
      obtain ⟨u, hu⟩ := mem_matchedRight.mp ((hq.head e he).1 ▸ hv)
      simp [mem_mateMatching, hfree] at hu
    · rw [List.isChain_reverse]
      exact hq.chain.imp fun a b hab => mem_mateMatching.mpr hab
  have hcompat : ∀ u v, (u, v) ∈ mateMatching mate →
      (u ∈ matchedLeft (vget path j₁).toFinset ↔ v ∈ matchedRight (vget path j₁).toFinset) := by
    simpa only [List.toFinset_reverse] using hp.compat_iff h.matching
  have hmatch : mateMatching (hgApplyEdges mate (vget path j₁)) =
      augment (mateMatching mate) (vget path j₁).toFinset :=
    mateMatching_applyEdges mate _ hq.nodup_snd hcompat
  have hM' : IsMatching (fun _ => true) (augment (mateMatching mate) (vget path j₁).toFinset) := by
    simpa only [List.toFinset_reverse] using hp.isMatching_augment h.matching
  refine ⟨⟨hmatch ▸ hM', h.feas, fun i j hm => ?_⟩, ?_⟩
  · rw [hgApplyEdges, vget_foldl_apply mate _ hq.nodup_snd] at hm
    rcases hm with hm | ⟨_, hm⟩
    · obtain ⟨e, l, hql⟩ := List.exists_cons_of_ne_nil hq.ne_nil
      rw [hql] at hm
      rcases List.mem_cons.mp hm with rfl | he
      · simpa [hj₁, hz] using (hq.head (i, j) (by simp [hql])).2
      · exact (hq.tail (i, j) (by simp [hql, he])).1
    · exact h.tight i j hm
  · rw [hmatch, matchedLeft_augment]
    ext u
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hu | hu)
      · rcases hp.matchedLeft_toFinset_subset u (by rwa [List.toFinset_reverse]) with
          ⟨e, he, hue⟩ | hu
        · rw [List.head?_reverse] at he
          exact .inl (hue.symm.trans (hq.last e he))
        · exact .inr hu
      · exact .inr hu
    · rintro (rfl | hu)
      · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp
          (mt List.getLast?_eq_none_iff.mp hq.ne_nil)
        exact .inl (mem_matchedLeft.mpr ⟨e.2, List.mem_toFinset.mpr (hq.last e he ▸
          List.mem_of_getLast? he)⟩)
      · exact .inr hu

private lemma vget_vset_trueR {n : ℕ} {t : Vector Bool n} {j i : Fin n} :
    vget (vset t j true) i = true ↔ i = j ∨ vget t i = true := by
  by_cases h : i = j
  · simp [h]
  · simp [h, vget_vset_ne _ _ (Ne.symm h)]

private lemma hgInvR_extend {n : ℕ} {c : Fin n × Fin n → ℝ} {r : Fin n} {s : HgStateR n}
    (h : HgInvR c r s.y s.z s.mate s.used s.tree s.minv s.path) {j₁ i₀ : Fin n}
    (hj₁ : vget s.used j₁ = false) (hz : vget s.minv j₁ = 0) (hm : vget s.mate j₁ = some i₀) :
    HgInvR c r (hgExtendR c s j₁ i₀).y (hgExtendR c s j₁ i₀).z
      (hgExtendR c s j₁ i₀).mate (hgExtendR c s j₁ i₀).used
      (hgExtendR c s j₁ i₀).tree (hgExtendR c s j₁ i₀).minv
      (hgExtendR c s j₁ i₀).path := by
  change HgInvR c r s.y s.z s.mate (vset s.used j₁ true) (vset s.tree i₀ true)
    (hgRelaxR { s with used := vset s.used j₁ true, tree := vset s.tree i₀ true } c i₀ j₁).minv
    (hgRelaxR { s with used := vset s.used j₁ true, tree := vset s.tree i₀ true } c i₀ j₁).path
  have hi₀ : vget s.tree i₀ = false := by
    simpa only [hj₁, Bool.false_eq_true, iff_false, Bool.not_eq_true] using h.tree_iff_used hm
  have hU' : ∀ j, j ≠ j₁ → vget (vset s.used j₁ true) j = vget s.used j := fun j hj =>
    vget_vset_ne _ _ (Ne.symm hj)
  have hp₁ := h.path_ok j₁
  have htight : ∀ e ∈ vget s.path j₁,
      hgRedR c s.y s.z e.1 e.2 = 0 ∧ vget (vset s.used j₁ true) e.2 = true := by
    intro e he
    obtain ⟨b, l, hql⟩ := List.exists_cons_of_ne_nil hp₁.ne_nil
    rw [hql] at he
    rcases List.mem_cons.mp he with rfl | he
    · have hb := hp₁.head e (by simp [hql])
      rw [hj₁, hz, ite_self] at hb
      exact ⟨hb.2, vget_vset_trueR.mpr (.inl hb.1)⟩
    · have := hp₁.tail e (by simp [hql, he])
      exact ⟨this.1, vget_vset_trueR.mpr (.inr this.2)⟩
  refine ⟨h.matching, h.feas, h.tight, h.root_free, fun j hj => ?_, fun i => ?_,
    fun i j hi hj => ?_, fun j => ?_⟩
  · rcases vget_vset_trueR.mp hj with rfl | hj
    · exact ⟨i₀, hm⟩
    · exact h.used_mate j hj
  · simp only [vget_vset_trueR, h.tree_iff, or_and_right, exists_or, exists_eq_left, hm,
      Option.some.injEq, @eq_comm _ i₀ i]
    exact or_left_comm
  · have hjj : j ≠ j₁ := fun hjj => by simp [hjj] at hj
    simp only [hgRelaxR_minv, hj, Bool.false_eq_true, ↓reduceIte]
    rcases vget_vset_trueR.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h.minv_le i j hi (by rwa [← hU' j hjj]))
  · rw [hgRelaxR_path]
    dsimp only
    split_ifs with hc
    · have hjj : j ≠ j₁ := fun hjj => by simp [hjj] at hc
      have hjs : vget s.used j = false := by rw [← hU' j hjj]; exact hc.1
      obtain ⟨b, l, hql⟩ := List.exists_cons_of_ne_nil hp₁.ne_nil
      refine ⟨List.cons_ne_nil _ _, fun e he => ?_, fun e he => ?_, ?_, ?_, ?_,
        fun e he => htight e he, fun e he => ?_⟩
      · cases he
        simp only [hgRelaxR_minv, hc.1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, (min_eq_right hc.2.le).symm⟩
      · exact hp₁.last e (by rwa [hql, List.getLast?_cons_cons, ← hql] at he)
      · rw [hql]
        exact List.IsChain.cons_cons ((hp₁.head b (by simp [hql])).1.symm ▸ hm) (hql ▸ hp₁.chain)
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hp₁.nodup_fst⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact Bool.false_ne_true (hi₀.symm.trans (hp₁.tree e he))
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hp₁.nodup_snd⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        rcases hp₁.mem_cases he with h1 | h1
        · exact hjj h1
        · exact Bool.false_ne_true (hjs.symm.trans h1)
      · exact vget_vset_trueR.mpr ((List.mem_cons.mp he).imp (congrArg Prod.fst) (hp₁.tree e))
    · have hp := h.path_ok j
      refine ⟨hp.ne_nil, fun e he => ?_, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
        fun e he => ?_, fun e he => vget_vset_trueR.mpr (.inr (hp.tree e he))⟩
      · obtain ⟨h1, h2⟩ := hp.head e he
        refine ⟨h1, ?_⟩
        rw [hgRelaxR_minv]
        dsimp only
        obtain rfl | hjj := eq_or_ne j j₁
        · rw [vget_vset_self, ite_eq_left rfl, h2, hj₁, hz, ite_self]
        · rw [hU' j hjj] at hc ⊢
          cases hju : vget s.used j <;>
            simp only [hju, ite_true, Bool.false_eq_true, ite_false, true_and, not_lt] at h2 hc ⊢
          · rw [h2, min_eq_left hc]
          · exact h2
      · obtain ⟨h1, h2⟩ := hp.tail e he
        exact ⟨h1, vget_vset_trueR.mpr (.inr h2)⟩

private lemma hgLoopR_spec {n : ℕ} {c : Fin n × Fin n → ℝ} {r : Fin n} :
    ∀ (fuel : ℕ) (s : HgStateR n), HgInvR c r s.y s.z s.mate s.used s.tree s.minv s.path →
      (mateMatching s.mate).card < fuel + usedCount s.used →
      HgOuterR c (hgLoopR c fuel s).ret.y (hgLoopR c fuel s).ret.z (hgLoopR c fuel s).ret.mate ∧
        matchedLeft (mateMatching (hgLoopR c fuel s).ret.mate) =
          insert r (matchedLeft (mateMatching s.mate)) := by
  intro fuel s h hfuel
  induction fuel generalizing s with
  | zero =>
    have := usedCount_le h.matching h.used_mate
    omega
  | succ fuel ih =>
    unfold hgLoopR
    simp only [TimeM.ret_bind]
    cases ha : hgArgminR s with
    | none =>
      have h1 := usedCount_all (hgArgminR_none ha)
      have h2 := usedCount_le h.matching h.used_mate
      have h3 := card_lt_of_root_free h.matching h.root_free
      omega
    | some j₁ =>
      obtain ⟨hj₁, hmin⟩ := hgArgminR_some ha
      have hD := hgInvR_dual h hj₁ hmin
      have hz : vget (hgDualR s (vget s.minv j₁)).minv j₁ = 0 := by
        rw [hgDualR_minv, hj₁, ite_eq_right Bool.false_ne_true, sub_self]
      change HgOuterR c _ _ _ ∧ _
      cases hm : vget s.mate j₁ with
      | none =>
        simpa only [hgDualR, hm, TimeM.ret_pure] using hgAugmentR hD hj₁ hz hm
      | some i₀ =>
        have hrec := ih (hgExtendR c (hgDualR s (vget s.minv j₁)) j₁ i₀)
          (hgInvR_extend (s := hgDualR s (vget s.minv j₁)) hD hj₁ hz hm)
          (by
            change (mateMatching s.mate).card < fuel + usedCount (vset s.used j₁ true)
            rw [usedCount_vset hj₁]; omega)
        have hm_ext : (hgExtendR c (hgDualR s (vget s.minv j₁)) j₁ i₀).mate = s.mate := rfl
        rw [hm_ext] at hrec
        simpa only [hgDualR, hm] using hrec

private lemma hgPhaseR_spec {n : ℕ} {c : Fin n × Fin n → ℝ}
    {y z : Vector ℝ n} {mate : Vector (Option (Fin n)) n} {r : Fin n}
    (h : HgOuterR c y z mate) (hr : r ∉ matchedLeft (mateMatching mate)) :
    HgOuterR c (hgPhaseR c y z mate r).ret.y (hgPhaseR c y z mate r).ret.z
        (hgPhaseR c y z mate r).ret.mate ∧
      matchedLeft (mateMatching (hgPhaseR c y z mate r).ret.mate) =
        insert r (matchedLeft (mateMatching mate)) := by
  have hI : HgInvR c r (hgInitR c y z mate r).y (hgInitR c y z mate r).z
      (hgInitR c y z mate r).mate (hgInitR c y z mate r).used
      (hgInitR c y z mate r).tree (hgInitR c y z mate r).minv
      (hgInitR c y z mate r).path := by
    refine ⟨h.matching, h.feas, h.tight, fun j hj => hr (mem_matchedLeft.mpr
        ⟨j, mem_mateMatching.mpr hj⟩), fun j hj => by simp [hgInitR, vget] at hj,
      fun i => by simp [hgInitR, vget], fun i j hi _ => ?_, fun j => ?_⟩
    · simp only [hgInitR, vget, Vector.getElem_ofFn, Fin.eta, decide_eq_true_eq] at hi ⊢
      rw [hi]
    · have hpath : vget (hgInitR c y z mate r).path j = [(r, j)] := by simp [hgInitR, vget]
      rw [hpath]
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, List.isChain_singleton _, ?_, ?_, ?_, ?_⟩ <;>
        simp [hgInitR, vget]
  have hlt := card_lt_of_root_free h.matching (r := r) (fun j hj => hr
    (mem_matchedLeft.mpr ⟨j, mem_mateMatching.mpr hj⟩))
  have h0 : usedCount (hgInitR c y z mate r).used = 0 := by simp [usedCount, hgInitR, vget]
  unfold hgPhaseR
  simp only [TimeM.ret_bind]
  exact hgLoopR_spec n (hgInitR c y z mate r) hI (by rw [h0]; exact Nat.lt_add_right 0 hlt)

private lemma hgRowsR_spec {n : ℕ} {c : Fin n × Fin n → ℝ} :
    ∀ (rows : List (Fin n)) (s : HgStateR n), rows.Nodup → HgOuterR c s.y s.z s.mate →
      (∀ r ∈ rows, r ∉ matchedLeft (mateMatching s.mate)) →
      HgOuterR c (hgRowsR c rows s).ret.y (hgRowsR c rows s).ret.z (hgRowsR c rows s).ret.mate ∧
        matchedLeft (mateMatching (hgRowsR c rows s).ret.mate) =
          rows.toFinset ∪ matchedLeft (mateMatching s.mate) := by
  intro rows s hnd h hfree
  induction rows generalizing s with
  | nil =>
    simpa only [hgRowsR, TimeM.ret_pure, List.toFinset_nil, Finset.empty_union, and_true] using h
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hO, hL⟩ := hgPhaseR_spec h (hfree r List.mem_cons_self)
    obtain ⟨hO', hL'⟩ := ih (hgPhaseR c s.y s.z s.mate r).ret hnd.2 hO (by
      intro r' hr' hmem
      rw [hL, Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hnd.1 hr'
      · exact hfree r' (List.mem_cons_of_mem _ hr') hmem)
    unfold hgRowsR
    simp only [TimeM.ret_bind]
    refine ⟨hO', ?_⟩
    rw [hL', hL, List.toFinset_cons, Finset.union_insert, Finset.insert_union]

private lemma hgRowMinR_le {n : ℕ} (c : Fin n × Fin n → ℝ) (u v : Fin n) :
    hgRowMinR c u ≤ c (u, v) := by
  have hfold : ∀ (l : List (Fin n)) (a : ℝ),
      l.foldl (fun acc x => min acc (c (u, x))) a ≤ a ∧
      ∀ w ∈ l, l.foldl (fun acc x => min acc (c (u, x))) a ≤ c (u, w) := by
    intro l
    induction l with
    | nil => intro a; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons x l ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (min a (c (u, x)))
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨h1.trans (min_le_left _ _), fun w hw => ?_⟩
      rcases hw with rfl | hw
      · exact h1.trans (min_le_right _ _)
      · exact h2 w hw
  exact (hfold (List.finRange n) (c (u, u))).2 v (List.mem_finRange v)

/-- **Correctness of `hungarianReal`**: returns a minimum-cost perfect matching of `Fin n × Fin n`
for real cost matrix `c`, certified by feasible potentials `(y, z)` whose sum equals the cost. -/
theorem hungarianReal_correct {n : ℕ} (c : Fin n × Fin n → ℝ) :
    let out := (hungarianReal c).ret
    IsMinCostPerfectMatching (fun _ => true) c out.matching ∧
      IsFeasiblePotential (fun _ => true) c out.y out.z ∧
      matchingCost c out.matching = ∑ u, out.y u + ∑ v, out.z v := by
  have hstart : HgOuterR c (Vector.ofFn (hgRowMinR c)) (Vector.replicate n 0)
      (Vector.replicate n none) := by
    refine ⟨⟨fun _ _ => rfl, fun u v₁ v₂ h₁ _ => by simp [vget_replicate] at h₁,
      fun u₁ u₂ v h₁ _ => by simp [vget_replicate] at h₁⟩, fun i j => ?_,
      fun i j hm => by simp [vget_replicate] at hm⟩
    have := hgRowMinR_le c i j
    simp only [hgRedR, vget, Vector.getElem_ofFn, Fin.eta, Vector.getElem_replicate]
    linarith
  obtain ⟨hO, hL⟩ := hgRowsR_spec (c := c) (List.finRange n)
    (hgStartStateR (Vector.ofFn (hgRowMinR c)) (Vector.replicate n 0) (Vector.replicate n none))
    (List.nodup_finRange n) hstart
    (fun r _ hr => by
      obtain ⟨v, hv⟩ := mem_matchedLeft.mp hr
      simp [hgStartStateR, mem_mateMatching, vget_replicate] at hv)
  have hL_univ : matchedLeft (mateMatching (hgRowsR c (List.finRange n)
      (hgStartStateR (Vector.ofFn (hgRowMinR c)) (Vector.replicate n 0)
        (Vector.replicate n none))).ret.mate) = Finset.univ :=
    hL ▸ Finset.eq_univ_of_forall fun u => Finset.mem_union_left _ (by simp)
  set s := (hgRowsR c (List.finRange n) (hgStartStateR (Vector.ofFn (hgRowMinR c))
    (Vector.replicate n 0) (Vector.replicate n none))).ret
  have hout : (hungarianReal c).ret =
      ⟨(List.finRange n).foldl (hkMatchingStep s.mate) ∅, vget s.y, vget s.z⟩ := by
    simp [hungarianReal, TimeM.ret_bind, s]
  rw [hout]
  have hM : (List.finRange n).foldl (hkMatchingStep s.mate) ∅ = mateMatching s.mate := by
    ext ⟨u, v⟩
    rw [mem_foldl_hkMatchingStep, mem_mateMatching]
    simp
  rw [hM]
  have hR : matchedRight (mateMatching s.mate) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [card_matchedRight hO.matching, ← card_matchedLeft hO.matching, hL_univ, Finset.card_univ]
  have hP : IsPerfectMatching (fun _ => true) (mateMatching s.mate) := ⟨hO.matching, hL_univ, hR⟩
  have hf : IsFeasiblePotential (fun _ => true) c (vget s.y) (vget s.z) := fun u v _ =>
    sub_nonneg.mp (sub_sub (c (u, v)) (vget s.y u) (vget s.z v) ▸ hO.feas u v)
  have ht : ∀ e ∈ mateMatching s.mate, vget s.y e.1 + vget s.z e.2 = c e := fun ⟨u, v⟩ he =>
    (sub_eq_zero.mp (sub_sub (c (u, v)) (vget s.y u) (vget s.z v) ▸
      hO.tight u v (mem_mateMatching.mp he))).symm
  exact ⟨hP.isMinCostPerfectMatching_of_tight hf ht, hf,
    ((hP.potential_eq_cost_iff hf).mpr ht).symm⟩

/-- Permutation form of `hungarianReal_correct`: extracts the optimal permutation
`σ : Equiv.Perm (Fin n)` minimizing `∑ u, c (u, σ u)` with cost equal to
`matchingCost c (hungarianReal c).ret.matching`. -/
theorem hungarianReal_perm {n : ℕ} (c : Fin n × Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      (hungarianReal c).ret.matching = permMatching σ ∧
      matchingCost c (hungarianReal c).ret.matching = ∑ u, c (u, σ u) ∧
      ∀ τ : Equiv.Perm (Fin n), ∑ u, c (u, σ u) ≤ ∑ u, c (u, τ u) := by
  have hcor := hungarianReal_correct c
  obtain ⟨σ, hσ⟩ := exists_eq_permMatching hcor.1.1
  refine ⟨σ, hσ, by rw [hσ, matchingCost_permMatching], fun τ => ?_⟩
  have hle := hcor.1.2 (permMatching τ) (isPerfectMatching_permMatching τ)
  rwa [hσ, matchingCost_permMatching, matchingCost_permMatching] at hle

/-- **Upstream `CslibFrontier` bridge**: for any integer-valued assignment cost matrix
`cZ : Fin n × Fin n → ℤ`, the upstream `Cslib.Algorithms.Lean.MaxFlow.hungarian` solver directly
produces a minimum-cost perfect matching and certifying integral potentials. -/
theorem hungarian_int_orbital_bridge {n : ℕ} (cZ : Fin n × Fin n → ℤ) :
    IsMinCostPerfectMatching (fun _ => true) cZ (hungarian cZ).matching ∧
      IsFeasiblePotential (fun _ => true) cZ (hungarian cZ).y (hungarian cZ).z ∧
      matchingCost cZ (hungarian cZ).matching =
        ∑ u, (hungarian cZ).y u + ∑ v, (hungarian cZ).z v :=
  hungarian_correct cZ

end Papers.arxiv_2403_19052
