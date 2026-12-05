module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08595.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Algorithm — `UniformScheduler`

Formalization of Algorithm 3 (`alg:busy_time_uniform_scheduler`, `main.tex:416-436`) of
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`), together with its feasibility, `0`-lookahead
causality, and bundle-separation invariants.

## Main definitions

- `UniformBundle`: Bundle record produced by `UniformScheduler`.
- `uniformSchedulerAlg`: Algorithm `UniformScheduler` for bounded parallelism `g ≥ 1` and
  unit processing time (`p = 1`).
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Algorithm 3: `UniformScheduler` (`alg:busy_time_uniform_scheduler`, `main.tex:416-436`) -/

private lemma pickMinD_tied_nonempty {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) :
    let _ := Classical.decEq ℝ
    (U.filter fun j ↦
      (J j).deadline = (U.image fun k ↦ (J k).deadline).min' (hU.image _)).Nonempty := by
  classical
  have hmem := Finset.min'_mem (U.image fun k ↦ (J k).deadline) (hU.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hjd⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjd⟩⟩

private noncomputable def pickMinD {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) : Fin n :=
  let _ := Classical.decEq ℝ
  (U.filter fun j ↦
    (J j).deadline = (U.image fun k ↦ (J k).deadline).min' (hU.image _)).min'
    (pickMinD_tied_nonempty J U hU)

private lemma pickMinD_mem {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) : pickMinD J U hU ∈ U := by
  let _ := Classical.decEq ℝ
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (pickMinD_tied_nonempty J U hU))).1

private lemma pickMinD_le {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) {j : Fin n} (hj : j ∈ U) :
    (J (pickMinD J U hU)).deadline ≤ (J j).deadline := by
  let _ := Classical.decEq ℝ
  have hmem := Finset.min'_mem _ (pickMinD_tied_nonempty J U hU)
  have heq : (J (pickMinD J U hU)).deadline =
      (U.image fun k ↦ (J k).deadline).min' (hU.image _) := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)

private lemma pickMinD_tie {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) {j : Fin n} (hj : j ∈ U)
    (heq : (J j).deadline = (J (pickMinD J U hU)).deadline) :
    (pickMinD J U hU).val ≤ j.val := by
  let _ := Classical.decEq ℝ
  have hmem := Finset.min'_mem _ (pickMinD_tied_nonempty J U hU)
  have hmin : (J (pickMinD J U hU)).deadline =
      (U.image fun k ↦ (J k).deadline).min' (hU.image _) := (Finset.mem_filter.mp hmem).2
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, heq.trans hmin⟩)

private lemma pickMinD_map_castLE {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂)
    (hpref : ∀ i : Fin n₁, J₂ (Fin.castLE h i) = J₁ i)
    (S₁ : Finset (Fin n₁)) (hS₁ : S₁.Nonempty) :
    let e : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE h, Fin.castLE_injective h⟩
    pickMinD J₂ (S₁.map e) (hS₁.map) = Fin.castLE h (pickMinD J₁ S₁ hS₁) := by
  intro e
  set f₁ := pickMinD J₁ S₁ hS₁
  set f₂ := pickMinD J₂ (S₁.map e) hS₁.map
  have hf₂_mem := pickMinD_mem J₂ (S₁.map e) hS₁.map
  rcases Finset.mem_map.mp hf₂_mem with ⟨f₂', hf₂'_S₁, hf₂'_eq⟩
  change Fin.castLE h f₂' = f₂ at hf₂'_eq
  have hf₁_map : Fin.castLE h f₁ ∈ S₁.map e :=
    Finset.mem_map.mpr ⟨f₁, pickMinD_mem J₁ S₁ hS₁, rfl⟩
  have hd2_le : (J₂ f₂).deadline ≤ (J₁ f₁).deadline := by
    have := pickMinD_le J₂ (S₁.map e) hS₁.map hf₁_map
    simpa [hpref f₁] using this
  have hd1_le : (J₁ f₁).deadline ≤ (J₁ f₂').deadline := pickMinD_le J₁ S₁ hS₁ hf₂'_S₁
  have hjeq : J₂ f₂ = J₁ f₂' := by rw [← hf₂'_eq]; exact hpref f₂'
  have hd_eq : (J₁ f₂').deadline = (J₁ f₁).deadline := le_antisymm (by rwa [← hjeq]) hd1_le
  have hv1 : f₁.val ≤ f₂'.val := pickMinD_tie J₁ S₁ hS₁ hf₂'_S₁ hd_eq
  have hv2 : f₂.val ≤ (Fin.castLE h f₁).val :=
    pickMinD_tie J₂ (S₁.map e) hS₁.map hf₁_map (by rw [hpref f₁, hjeq, hd_eq])
  have hf₂_val : f₂.val = f₂'.val := by rw [← hf₂'_eq]; rfl
  exact Fin.ext (by simp only [Fin.val_castLE] at hv2 ⊢; omega)

/-- Select up to `k` jobs from `S` in non-decreasing deadline order (tie-breaking by index). -/
private noncomputable def pickSmallestK {n : ℕ} (J : JobInstance n) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, _ => ∅
  | k + 1, S =>
      if hS : S.Nonempty then
        let x := pickMinD J S hS
        insert x (pickSmallestK J k (S.erase x))
      else ∅

private lemma pickSmallestK_subset {n : ℕ} (J : JobInstance n) :
    ∀ (k : ℕ) (S : Finset (Fin n)), pickSmallestK J k S ⊆ S
  | 0, _ => Finset.empty_subset _
  | k + 1, S => by
      dsimp only [pickSmallestK]
      split_ifs with hS
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact pickMinD_mem J S hS
        · exact Finset.mem_of_mem_erase (pickSmallestK_subset J k _ hj')
      · exact Finset.empty_subset _

private lemma pickSmallestK_card {n : ℕ} (J : JobInstance n) :
    ∀ (k : ℕ) (S : Finset (Fin n)), (pickSmallestK J k S).card = min k S.card
  | 0, _ => by simp [pickSmallestK]
  | k + 1, S => by
      dsimp only [pickSmallestK]
      split_ifs with hS
      · set x := pickMinD J S hS
        have hx_mem : x ∈ S := pickMinD_mem J S hS
        have hx_not : x ∉ pickSmallestK J k (S.erase x) := fun hm ↦
          (Finset.notMem_erase x S) (pickSmallestK_subset J k (S.erase x) hm)
        rw [Finset.card_insert_of_notMem hx_not, pickSmallestK_card J k (S.erase x),
          Finset.card_erase_of_mem hx_mem]
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hS
        omega
      · simp only [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS; simp

private lemma pickSmallestK_edf {n : ℕ} (J : JobInstance n) :
    ∀ (k : ℕ) (S : Finset (Fin n)) {u w : Fin n},
      u ∈ pickSmallestK J k S → w ∈ S → w ∉ pickSmallestK J k S →
      (J u).deadline ≤ (J w).deadline
  | 0, _, _, _, hu, _, _ => by simp [pickSmallestK] at hu
  | k + 1, S, u, w, hu, hwS, hwNot => by
      dsimp only [pickSmallestK] at hu hwNot
      split_ifs at hu hwNot with hS
      · set x := pickMinD J S hS
        have hwx : w ≠ x := fun h ↦ hwNot (Finset.mem_insert.mpr (Or.inl h))
        have hw_er : w ∈ S.erase x := Finset.mem_erase.mpr ⟨hwx, hwS⟩
        have hw_not_rec : w ∉ pickSmallestK J k (S.erase x) := fun h ↦
          hwNot (Finset.mem_insert.mpr (Or.inr h))
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact pickMinD_le J S hS hwS
        · exact pickSmallestK_edf J k (S.erase x) hu' hw_er hw_not_rec
      · simp at hu

private lemma pickSmallestK_map_castLE {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂)
    (hpref : ∀ i : Fin n₁, J₂ (Fin.castLE h i) = J₁ i) :
    ∀ (k : ℕ) (S₁ : Finset (Fin n₁)),
      let e : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE h, Fin.castLE_injective h⟩
      pickSmallestK J₂ k (S₁.map e) = (pickSmallestK J₁ k S₁).map e
  | 0, _ => by simp [pickSmallestK]
  | k + 1, S₁ => by
      intro e
      dsimp only [pickSmallestK]
      by_cases hS₁ : S₁.Nonempty
      · have hS₂ : (S₁.map e).Nonempty := hS₁.map
        simp only [hS₁, hS₂, ↓reduceDIte]
        have hx := pickMinD_map_castLE h J₁ J₂ hpref S₁ hS₁
        change insert (pickMinD J₂ (S₁.map e) hS₂)
          (pickSmallestK J₂ k ((S₁.map e).erase (pickMinD J₂ (S₁.map e) hS₂))) = _
        rw [hx]
        have her : (S₁.map e).erase (Fin.castLE h (pickMinD J₁ S₁ hS₁)) =
            (S₁.erase (pickMinD J₁ S₁ hS₁)).map e := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_map, e, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hne, ⟨i, hi, rfl⟩⟩
            exact ⟨i, ⟨fun heq ↦ hne (congrArg (Fin.castLE h) heq), hi⟩, rfl⟩
          · rintro ⟨i, ⟨hne, hi⟩, rfl⟩
            exact ⟨fun heq ↦ hne (Fin.castLE_injective h heq), ⟨i, hi, rfl⟩⟩
        rw [her, pickSmallestK_map_castLE h J₁ J₂ hpref k (S₁.erase _), Finset.map_insert]
        rfl
      · have hS₂ : ¬ (S₁.map e).Nonempty := by
          simp only [Finset.not_nonempty_iff_eq_empty] at hS₁ ⊢; subst hS₁; simp
        simp only [hS₁, hS₂, ↓reduceDIte, Finset.map_empty]

/-- Available jobs in `U` released on or before closing time `T`. -/
private noncomputable def availAt {n : ℕ} (J : JobInstance n)
    (U : Finset (Fin n)) (T : ℝ) : Finset (Fin n) :=
  let _ := Classical.decPred fun j : Fin n ↦ (J j).release ≤ T
  U.filter fun j ↦ (J j).release ≤ T

private lemma mem_availAt {n : ℕ} {J : JobInstance n} {U : Finset (Fin n)} {T : ℝ} {j : Fin n} :
    j ∈ availAt J U T ↔ j ∈ U ∧ (J j).release ≤ T := by
  let _ := Classical.decPred fun x : Fin n ↦ (J x).release ≤ T
  exact Finset.mem_filter

private lemma availAt_subset {n : ℕ} (J : JobInstance n) (U : Finset (Fin n)) (T : ℝ) :
    availAt J U T ⊆ U := fun _ hj ↦ (mem_availAt.mp hj).1

/-- A finalized bundle emitted by `UniformScheduler`, recording its flag job `flag`, its
assigned jobs `jobs`, and its dedicated machine index `machine`. -/
public structure UniformBundle (n : ℕ) where
  /-- Flag job whose starting deadline opened this bundle. -/
  flag : Fin n
  /-- Jobs assigned to this bundle (at most `g`). -/
  jobs : Finset (Fin n)
  /-- Dedicated machine index on which all jobs of this bundle execute. -/
  machine : ℕ
  /-- Whether this bundle closed at `(J flag).deadline` via EDF filling. -/
  closedAtDeadline : Bool
  /-- Jobs added during the closing EDF fill step (if any). -/
  filledByEDF : Finset (Fin n)

/-- Recursive execution of Algorithm `UniformScheduler` (`alg:busy_time_uniform_scheduler`)
for parallelism `g ≥ 1` and unit jobs, tracking remaining jobs `U`, an optional currently open
non-full bundle `openB = some (f, B)`, and next machine id `nextM`. -/
private noncomputable def uniformSchedulerRun {n : ℕ} (J : JobInstance n) (g : ℕ)
    (U : Finset (Fin n)) (openB : Option (Fin n × Finset (Fin n))) (nextM : ℕ) :
    List (UniformBundle n) × (Fin n → ℝ × ℕ) :=
  match openB with
  | none =>
      if hU : U.Nonempty then
        let f := pickMinD J U hU
        let sf := (J f).deadline - 1
        if g ≤ 1 then
          let recRes := uniformSchedulerRun J g (U.erase f) none (nextM + 1)
          (⟨f, {f}, nextM, false, ∅⟩ :: recRes.1,
            fun x ↦ if x = f then (sf, nextM) else recRes.2 x)
        else
          let recRes := uniformSchedulerRun J g (U.erase f) (some (f, {f})) nextM
          (recRes.1, fun x ↦ if x = f then (sf, nextM) else recRes.2 x)
      else ([], fun _ ↦ (0, 0))
  | some (f, B) =>
      let T := (J f).deadline
      if hUrg : ∃ hU : U.Nonempty, (J (pickMinD J U hU)).deadline - 1 < T then
        let hU : U.Nonempty := hUrg.1
        let j := pickMinD J U hU
        let sj := (J j).deadline - 1
        let B' := insert j B
        if g ≤ B'.card then
          let recRes := uniformSchedulerRun J g (U.erase j) none (nextM + 1)
          (⟨f, B', nextM, false, ∅⟩ :: recRes.1,
            fun x ↦ if x = j then (sj, nextM) else recRes.2 x)
        else
          let recRes := uniformSchedulerRun J g (U.erase j) (some (f, B')) nextM
          (recRes.1, fun x ↦ if x = j then (sj, nextM) else recRes.2 x)
      else
        let avail := availAt J U T
        let fill := pickSmallestK J (g - B.card) avail
        let recRes := uniformSchedulerRun J g (U \ fill) none (nextM + 1)
        (⟨f, B ∪ fill, nextM, true, fill⟩ :: recRes.1,
          fun x ↦ if x ∈ fill then (T, nextM) else recRes.2 x)
termination_by 2 * U.card + (if openB.isSome then 1 else 0)
decreasing_by
  all_goals simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
  · have := Finset.card_erase_lt_of_mem (pickMinD_mem J U hU); omega
  · have := Finset.card_erase_lt_of_mem (pickMinD_mem J U hU); omega
  · have := Finset.card_erase_lt_of_mem (pickMinD_mem J U hU); omega
  · have := Finset.card_erase_lt_of_mem (pickMinD_mem J U hU); omega
  · have hsub : U \ pickSmallestK J (g - B.card) (availAt J U (J f).deadline) ⊆ U :=
      Finset.sdiff_subset
    have := Finset.card_le_card hsub; omega

/-- Key structural invariants of `uniformSchedulerRun` needed for feasibility, span bound,
and the Master Counting Lemma. -/
private lemma uniformSchedulerRun_spec {n : ℕ} (J : JobInstance n) (hJ : IsUniform 1 J)
    {g : ℕ} (hg : 1 ≤ g) :
    ∀ (m : ℕ) (U : Finset (Fin n)) (openB : Option (Fin n × Finset (Fin n))) (nextM : ℕ),
      2 * U.card + (if openB.isSome then 1 else 0) = m →
      (∀ f B, openB = some (f, B) →
        f ∈ B ∧ B.card < g ∧ Disjoint U B ∧
        (∀ u ∈ B, (J u).deadline ≤ (J f).deadline + 1 ∧
          ∀ w ∈ U, (J u).deadline ≤ (J w).deadline) ∧
        (∀ w ∈ U, (J f).deadline ≤ (J w).deadline)) →
      let res := uniformSchedulerRun J g U openB nextM
      let openJobs : Finset (Fin n) := match openB with | none => ∅ | some (_, B) => B
      -- (1) Bundle properties
      (∀ b ∈ res.1,
        b.flag ∈ b.jobs ∧ 1 ≤ b.jobs.card ∧ b.jobs.card ≤ g ∧
        nextM ≤ b.machine ∧ b.jobs ⊆ U ∪ openJobs ∧
        (∀ j ∈ b.jobs, j ∈ U →
          (J j).release ≤ (res.2 j).1 ∧ (res.2 j).1 + 1 ≤ (J j).deadline ∧
          (J b.flag).deadline - 1 ≤ (res.2 j).1 ∧ (res.2 j).1 ≤ (J b.flag).deadline ∧
          (res.2 j).2 = b.machine)) ∧
      -- (2) Pairwise distinct machines, disjoint jobs, and EDF/separation invariant between bundles
      res.1.Pairwise (fun b₁ b₂ ↦
        b₁.machine < b₂.machine ∧ Disjoint b₁.jobs b₂.jobs ∧
        (J b₁.flag).deadline ≤ (J b₂.flag).deadline ∧
        ∀ T : ℝ, (J b₂.flag).deadline ≤ T →
          (b₁.jobs.card < g ∨ ∃ u ∈ b₁.jobs, T < (J u).deadline) →
          ∀ w ∈ b₂.jobs, (J w).deadline ≤ T → (J b₁.flag).deadline < (J w).release) ∧
      -- (3) Coverage of `U`
      (∀ j ∈ U, ∃ b ∈ res.1, j ∈ b.jobs) ∧
      -- (4) Event-clock lower bound for causality
      (∀ j ∈ U, ∀ t : ℝ, (∀ u ∈ U, t < (J u).deadline - 1) →
        (∀ f B, openB = some (f, B) → t < (J f).deadline) → t < (res.2 j).1) ∧
      -- (5) Head-bundle structure when `openB = some (f, B)`
      (∀ f B, openB = some (f, B) →
        ∃ b₀ tl, res.1 = b₀ :: tl ∧ b₀.flag = f ∧ B ⊆ b₀.jobs ∧ b₀.machine = nextM ∧
          ∀ b ∈ tl, nextM < b.machine ∧ b.jobs ⊆ U) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U openB nextM hm hinv
    cases openB with
    | none =>
      by_cases hU : U.Nonempty
      · let f := pickMinD J U hU
        let sf := (J f).deadline - 1
        have hf_mem : f ∈ U := pickMinD_mem J U hU
        have hf_le : ∀ w ∈ U, (J f).deadline ≤ (J w).deadline := fun w hw ↦ pickMinD_le J U hU hw
        have hf_flex : (J f).release ≤ sf := by
          have := (J f).flexible; have := hJ.proc_eq f; dsimp [sf]; linarith
        by_cases hg1 : g ≤ 1
        · have hmeas_lt : 2 * (U.erase f).card + 0 < m := by
            have := Finset.card_erase_lt_of_mem hf_mem
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hm; omega
          rcases ih (2 * (U.erase f).card + 0) hmeas_lt (U.erase f) none (nextM + 1)
            (by simp) (fun _ _ h ↦ by simp at h) with ⟨ih1, ih2, ih3, ih4, _⟩
          have hunf1 : (uniformSchedulerRun J g U none nextM).1 =
              ⟨f, {f}, nextM, false, ∅⟩ ::
                (uniformSchedulerRun J g (U.erase f) none (nextM + 1)).1 := by
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hU, ↓reduceDIte, hg1, ↓reduceIte]; rfl
          have hunf2 : ∀ x, (uniformSchedulerRun J g U none nextM).2 x =
              if x = f then (sf, nextM)
              else (uniformSchedulerRun J g (U.erase f) none (nextM + 1)).2 x := by
            intro x
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hU, ↓reduceDIte, hg1, ↓reduceIte]; rfl
          refine ⟨?_, ?_, ?_, ?_, fun _ _ h ↦ by simp at h⟩
          · intro b hb; rw [hunf1] at hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · refine ⟨Finset.mem_singleton_self f, by simp, by simp [hg], le_rfl,
                by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
                   exact Finset.mem_union_left _ hf_mem, fun j hj _ ↦ ?_⟩
              simp only [Finset.mem_singleton] at hj; subst hj
              rw [hunf2 f]; simp only [↓reduceIte]
              exact ⟨hf_flex, by dsimp [sf]; linarith, le_rfl, by dsimp [sf]; linarith, trivial⟩
            · rcases ih1 b hb' with ⟨hbf, hb1, hbg, hbm, hbsub, hbj⟩
              refine ⟨hbf, hb1, hbg, by omega,
                fun x hx ↦ by
                  simp only [Finset.union_empty] at hbsub ⊢
                  exact Finset.mem_of_mem_erase (hbsub hx),
                fun j hj _ ↦ ?_⟩
              have hj_er : j ∈ U.erase f := by simpa using hbsub hj
              have hne : j ≠ f := (Finset.mem_erase.mp hj_er).1
              rw [hunf2 j]; simp only [hne, ↓reduceIte]
              exact hbj j hj hj_er
          · rw [hunf1, List.pairwise_cons]
            refine ⟨fun b hb ↦ ?_, ih2⟩
            rcases ih1 b hb with ⟨hbf, _, _, hbm, hbsub, _⟩
            have hbf_er : b.flag ∈ U.erase f := by simpa using hbsub hbf
            have hdisj : Disjoint ({f} : Finset (Fin n)) b.jobs := by
              rw [Finset.disjoint_singleton_left]
              intro hm'; exact (Finset.notMem_erase f U) (by simpa using hbsub hm')
            have hdf_le : (J f).deadline ≤ (J b.flag).deadline :=
              hf_le b.flag (Finset.mem_of_mem_erase hbf_er)
            refine ⟨by dsimp only; omega, hdisj, hdf_le, fun T hT hcond ↦ ?_⟩
            rcases hcond with hcard | ⟨u, hu, hlt⟩
            · simp at hcard; omega
            · simp only [Finset.mem_singleton] at hu; subst hu
              exact absurd hlt (not_lt_of_ge (le_trans hdf_le hT))
          · intro j hj
            by_cases hjf : j = f
            · subst hjf; exact ⟨⟨f, {f}, nextM, false, ∅⟩,
                by rw [hunf1]; exact List.mem_cons_self .., Finset.mem_singleton_self f⟩
            · rcases ih3 j (Finset.mem_erase.mpr ⟨hjf, hj⟩) with ⟨b, hb, hjb⟩
              exact ⟨b, by rw [hunf1]; exact List.mem_cons_of_mem _ hb, hjb⟩
          · intro j hj t ht _
            rw [hunf2 j]
            by_cases hjf : j = f
            · subst hjf; simp only [↓reduceIte]; exact ht f hf_mem
            · simp only [hjf, ↓reduceIte]
              exact ih4 j (Finset.mem_erase.mpr ⟨hjf, hj⟩) t
                (fun u hu ↦ ht u (Finset.mem_of_mem_erase hu)) (fun _ _ h ↦ by simp at h)
        · -- `1 < g`: open bundle `some (f, {f})` at `nextM`.
          have hg2 : 1 < g := lt_of_not_ge hg1
          have hmeas_lt : 2 * (U.erase f).card + 1 < m := by
            have := Finset.card_erase_lt_of_mem hf_mem
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hm; omega
          have hinv' : ∀ f' B', (some (f, ({f} : Finset (Fin n)))) = some (f', B') →
              f' ∈ B' ∧ B'.card < g ∧ Disjoint (U.erase f) B' ∧
              (∀ u ∈ B', (J u).deadline ≤ (J f').deadline + 1 ∧
                ∀ w ∈ U.erase f, (J u).deadline ≤ (J w).deadline) ∧
              (∀ w ∈ U.erase f, (J f').deadline ≤ (J w).deadline) := by
            intro f' B' heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            refine ⟨Finset.mem_singleton_self f, by simp [hg2],
              Finset.disjoint_singleton_right.mpr (Finset.notMem_erase f U),
              fun u hu ↦ by
                simp only [Finset.mem_singleton] at hu; subst hu
                exact ⟨by linarith, fun w hw ↦ hf_le w (Finset.mem_of_mem_erase hw)⟩,
              fun w hw ↦ hf_le w (Finset.mem_of_mem_erase hw)⟩
          rcases ih (2 * (U.erase f).card + 1) hmeas_lt (U.erase f) (some (f, {f})) nextM
            (by simp) hinv' with ⟨ih1, ih2, ih3, ih4, ih5⟩
          rcases ih5 f {f} rfl with ⟨b₀, tl, hres_eq, hb₀_flag, hb₀_sub, hb₀_m, htl_spec⟩
          have hunf1 : (uniformSchedulerRun J g U none nextM).1 =
              (uniformSchedulerRun J g (U.erase f) (some (f, {f})) nextM).1 := by
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hU, ↓reduceDIte, hg1, ↓reduceIte]; rfl
          have hunf2 : ∀ x, (uniformSchedulerRun J g U none nextM).2 x =
              if x = f then (sf, nextM)
              else (uniformSchedulerRun J g (U.erase f) (some (f, {f})) nextM).2 x := by
            intro x
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hU, ↓reduceDIte, hg1, ↓reduceIte]; rfl
          refine ⟨?_, by rw [hunf1]; exact ih2, ?_, ?_, fun _ _ h ↦ by simp at h⟩
          · intro b hb; rw [hunf1] at hb
            rcases ih1 b hb with ⟨hbf, hb1, hbg, hbm, hbsub, hbj⟩
            refine ⟨hbf, hb1, hbg, hbm, fun x hx ↦ ?_, fun j hj _ ↦ ?_⟩
            · simp only [Finset.union_empty]
              rcases Finset.mem_union.mp (hbsub hx) with hx' | hx'
              · exact Finset.mem_of_mem_erase hx'
              · simp only [Finset.mem_singleton] at hx'; subst hx'; exact hf_mem
            · rw [hunf2 j]
              by_cases hjf : j = f
              · subst hjf; simp only [↓reduceIte]
                have hb_eq : b = b₀ := by
                  rw [hres_eq] at hb
                  rcases List.mem_cons.mp hb with rfl | hbtl
                  · rfl
                  · exact absurd ((htl_spec b hbtl).2 hj) (Finset.notMem_erase f U)
                rw [hb_eq, hb₀_flag, hb₀_m]
                exact ⟨hf_flex, by dsimp [sf]; linarith, le_rfl, by dsimp [sf]; linarith, rfl⟩
              · simp only [hjf, ↓reduceIte]
                have hjer : j ∈ U.erase f := by
                  rcases Finset.mem_union.mp (hbsub hj) with hx' | hx'
                  · exact hx'
                  · simp only [Finset.mem_singleton] at hx'; exact absurd hx' hjf
                exact hbj j hj hjer
          · intro j hj
            rw [hunf1]
            by_cases hjf : j = f
            · subst hjf
              exact ⟨b₀, by rw [hres_eq]; exact List.mem_cons_self ..,
                hb₀_sub (Finset.mem_singleton_self f)⟩
            · exact ih3 j (Finset.mem_erase.mpr ⟨hjf, hj⟩)
          · intro j hj t ht _
            rw [hunf2 j]
            by_cases hjf : j = f
            · subst hjf; simp only [↓reduceIte]; exact ht f hf_mem
            · simp only [hjf, ↓reduceIte]
              exact ih4 j (Finset.mem_erase.mpr ⟨hjf, hj⟩) t
                (fun u hu ↦ ht u (Finset.mem_of_mem_erase hu))
                (fun f' B' heq ↦ by
                  simp only [Option.some.injEq, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  linarith [ht f hf_mem])
      · have hunf1 : (uniformSchedulerRun J g U none nextM).1 = [] := by
          rw [uniformSchedulerRun]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hU)]
        simp only [Finset.not_nonempty_iff_eq_empty] at hU
        subst hU
        refine ⟨by rw [hunf1]; simp, by rw [hunf1]; exact List.Pairwise.nil,
          by simp, by simp, fun _ _ h ↦ by simp at h⟩
    | some pB =>
      rcases pB with ⟨f, B⟩
      rcases hinv f B rfl with ⟨hfB, hB_lt_g, hUB_disj, hB_le, hf_le_U⟩
      let T := (J f).deadline
      by_cases hUrg : ∃ hU : U.Nonempty, (J (pickMinD J U hU)).deadline - 1 < (J f).deadline
      · have hU : U.Nonempty := hUrg.1
        let j := pickMinD J U hU
        let sj := (J j).deadline - 1
        have hj_mem : j ∈ U := pickMinD_mem J U hU
        have hj_lt_T : sj < T := hUrg.2
        have hj_not_B : j ∉ B := Finset.disjoint_left.mp hUB_disj hj_mem
        have hj_ge_f : (J f).deadline ≤ (J j).deadline := hf_le_U j hj_mem
        have hj_flex : (J j).release ≤ sj := by
          have := (J j).flexible; have := hJ.proc_eq j; dsimp [sj]; linarith
        have hj_le_U : ∀ w ∈ U, (J j).deadline ≤ (J w).deadline := fun w hw ↦ pickMinD_le J U hU hw
        let B' := insert j B
        have hB'_card : B'.card = B.card + 1 := Finset.card_insert_of_notMem hj_not_B
        have hB'_le_g : B'.card ≤ g := by omega
        have hB'_le_U : ∀ u ∈ B', (J u).deadline ≤ (J f).deadline + 1 ∧
            ∀ w ∈ U.erase j, (J u).deadline ≤ (J w).deadline := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huB
          · exact ⟨by dsimp [sj, T] at hj_lt_T; linarith,
              fun w hw ↦ hj_le_U w (Finset.mem_of_mem_erase hw)⟩
          · exact ⟨(hB_le u huB).1, fun w hw ↦ (hB_le u huB).2 w (Finset.mem_of_mem_erase hw)⟩
        by_cases hfull : g ≤ B'.card
        · have hB'_eq_g : B'.card = g := le_antisymm hB'_le_g hfull
          have hmeas_lt : 2 * (U.erase j).card + 0 < m := by
            have := Finset.card_erase_lt_of_mem hj_mem
            simp only [Option.isSome_some, ↓reduceIte] at hm; omega
          rcases ih (2 * (U.erase j).card + 0) hmeas_lt (U.erase j) none (nextM + 1)
            (by simp) (fun _ _ h ↦ by simp at h) with ⟨ih1, ih2, ih3, ih4, _⟩
          have hfull' : g ≤ (insert (pickMinD J U hUrg.1) B).card := hfull
          have hunf1 : (uniformSchedulerRun J g U (some (f, B)) nextM).1 =
              ⟨f, B', nextM, false, ∅⟩ ::
                (uniformSchedulerRun J g (U.erase j) none (nextM + 1)).1 := by
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hUrg, ↓reduceDIte, hfull', ↓reduceIte]; rfl
          have hunf2 : ∀ x, (uniformSchedulerRun J g U (some (f, B)) nextM).2 x =
              if x = j then (sj, nextM)
              else (uniformSchedulerRun J g (U.erase j) none (nextM + 1)).2 x := by
            intro x
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hUrg, ↓reduceDIte, hfull', ↓reduceIte]; rfl
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro b hb; rw [hunf1] at hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · refine ⟨Finset.mem_insert_of_mem hfB,
                Finset.one_le_card.mpr ⟨f, Finset.mem_insert_of_mem hfB⟩, hB'_le_g, le_rfl,
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxB
                  · exact Finset.mem_union_left _ hj_mem
                  · exact Finset.mem_union_right _ hxB,
                fun x hx hxU ↦ ?_⟩
              have hxj : x = j := by
                rcases Finset.mem_insert.mp hx with rfl | hxB
                · rfl
                · exact absurd hxB (Finset.disjoint_left.mp hUB_disj hxU)
              subst hxj; rw [hunf2 j]; simp only [↓reduceIte]
              exact ⟨hj_flex, by dsimp [sj]; linarith, by dsimp [sj]; linarith,
                by dsimp [sj, T] at hj_lt_T; linarith, trivial⟩
            · rcases ih1 b hb' with ⟨hbf, hb1, hbg, hbm, hbsub, hbj⟩
              refine ⟨hbf, hb1, hbg, by omega, fun x hx ↦ by
                simp only [Finset.union_empty] at hbsub
                exact Finset.mem_union_left _ (Finset.mem_of_mem_erase (hbsub hx)),
                fun x hx _ ↦ ?_⟩
              have hxer : x ∈ U.erase j := by simpa using hbsub hx
              have hne : x ≠ j := (Finset.mem_erase.mp hxer).1
              rw [hunf2 x]; simp only [hne, ↓reduceIte]
              exact hbj x hx hxer
          · rw [hunf1, List.pairwise_cons]
            refine ⟨fun b hb ↦ ?_, ih2⟩
            rcases ih1 b hb with ⟨hbf, _, _, hbm, hbsub, _⟩
            have hbf_er : b.flag ∈ U.erase j := by simpa using hbsub hbf
            have hdisj : Disjoint B' b.jobs := by
              rw [Finset.disjoint_left]
              intro x hxB' hxb
              have hxer : x ∈ U.erase j := by simpa using hbsub hxb
              rcases Finset.mem_insert.mp hxB' with rfl | hxB
              · exact Finset.notMem_erase j U hxer
              · exact Finset.disjoint_left.mp hUB_disj (Finset.mem_of_mem_erase hxer) hxB
            have hdf_le : (J f).deadline ≤ (J b.flag).deadline :=
              hf_le_U b.flag (Finset.mem_of_mem_erase hbf_er)
            refine ⟨by dsimp only; omega, hdisj, hdf_le, fun T' hT' hcond ↦ ?_⟩
            rcases hcond with hcard | ⟨u, hu, hlt⟩
            · dsimp only at hcard; omega
            · have hle_bf : (J u).deadline ≤ (J b.flag).deadline := (hB'_le_U u hu).2 b.flag hbf_er
              linarith
          · intro x hx
            rw [hunf1]
            by_cases hxj : x = j
            · subst hxj; exact ⟨⟨f, B', nextM, false, ∅⟩, List.mem_cons_self ..,
                Finset.mem_insert_self j B⟩
            · rcases ih3 x (Finset.mem_erase.mpr ⟨hxj, hx⟩) with ⟨b, hb, hxb⟩
              exact ⟨b, List.mem_cons_of_mem _ hb, hxb⟩
          · intro x hx t ht _
            rw [hunf2 x]
            by_cases hxj : x = j
            · subst hxj; simp only [↓reduceIte]; exact ht j hj_mem
            · simp only [hxj, ↓reduceIte]
              exact ih4 x (Finset.mem_erase.mpr ⟨hxj, hx⟩) t
                (fun u hu ↦ ht u (Finset.mem_of_mem_erase hu)) (fun _ _ h ↦ by simp at h)
          · intro f' B'' heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨⟨f, B', nextM, false, ∅⟩,
              (uniformSchedulerRun J g (U.erase j) none (nextM + 1)).1,
              hunf1, rfl, Finset.subset_insert j B, rfl, fun b hb ↦ by
                rcases ih1 b hb with ⟨_, _, _, hbm, hbsub, _⟩
                exact ⟨by omega, fun x hx ↦ Finset.mem_of_mem_erase (by simpa using hbsub hx)⟩⟩
        · -- Still not full (`B'.card < g`): keep open `some (f, B')`.
          have hB'_lt_g : B'.card < g := lt_of_not_ge hfull
          have hmeas_lt : 2 * (U.erase j).card + 1 < m := by
            have := Finset.card_erase_lt_of_mem hj_mem
            simp only [Option.isSome_some, ↓reduceIte] at hm; omega
          have hinv' : ∀ f' B'', some (f, B') = some (f', B'') →
              f' ∈ B'' ∧ B''.card < g ∧ Disjoint (U.erase j) B'' ∧
              (∀ u ∈ B'', (J u).deadline ≤ (J f').deadline + 1 ∧
                ∀ w ∈ U.erase j, (J u).deadline ≤ (J w).deadline) ∧
              (∀ w ∈ U.erase j, (J f').deadline ≤ (J w).deadline) := by
            intro f' B'' heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            refine ⟨Finset.mem_insert_of_mem hfB, hB'_lt_g, ?_, hB'_le_U,
              fun w hw ↦ hf_le_U w (Finset.mem_of_mem_erase hw)⟩
            rw [Finset.disjoint_insert_right]
            exact ⟨Finset.notMem_erase j U,
              Finset.disjoint_of_subset_left (Finset.erase_subset j U) hUB_disj⟩
          rcases ih (2 * (U.erase j).card + 1) hmeas_lt (U.erase j) (some (f, B')) nextM
            (by simp) hinv' with ⟨ih1, ih2, ih3, ih4, ih5⟩
          rcases ih5 f B' rfl with ⟨b₀, tl, hres_eq, hb₀_flag, hb₀_sub, hb₀_m, htl_spec⟩
          have hfull' : ¬ g ≤ (insert (pickMinD J U hUrg.1) B).card := hfull
          have hunf1 : (uniformSchedulerRun J g U (some (f, B)) nextM).1 =
              (uniformSchedulerRun J g (U.erase j) (some (f, B')) nextM).1 := by
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hUrg, ↓reduceDIte, hfull', ↓reduceIte]; rfl
          have hunf2 : ∀ x, (uniformSchedulerRun J g U (some (f, B)) nextM).2 x =
              if x = j then (sj, nextM)
              else (uniformSchedulerRun J g (U.erase j) (some (f, B')) nextM).2 x := by
            intro x
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hUrg, ↓reduceDIte, hfull', ↓reduceIte]; rfl
          refine ⟨?_, by rw [hunf1]; exact ih2, ?_, ?_, ?_⟩
          · intro b hb; rw [hunf1] at hb
            rcases ih1 b hb with ⟨hbf, hb1, hbg, hbm, hbsub, hbj⟩
            refine ⟨hbf, hb1, hbg, hbm, fun x hx ↦ ?_, fun x hx hxU ↦ ?_⟩
            · rcases Finset.mem_union.mp (hbsub hx) with hx' | hx'
              · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hx')
              · rcases Finset.mem_insert.mp hx' with rfl | hxB
                · exact Finset.mem_union_left _ hj_mem
                · exact Finset.mem_union_right _ hxB
            · rw [hunf2 x]
              by_cases hxj : x = j
              · subst hxj; simp only [↓reduceIte]
                have hb_eq : b = b₀ := by
                  rw [hres_eq] at hb
                  rcases List.mem_cons.mp hb with rfl | hbtl
                  · rfl
                  · exact absurd ((htl_spec b hbtl).2 hx) (Finset.notMem_erase j U)
                rw [hb_eq, hb₀_flag, hb₀_m]
                exact ⟨hj_flex, by dsimp [sj]; linarith, by dsimp [sj]; linarith,
                  le_of_lt hj_lt_T, rfl⟩
              · simp only [hxj, ↓reduceIte]
                exact hbj x hx (Finset.mem_erase.mpr ⟨hxj, hxU⟩)
          · intro x hx
            rw [hunf1]
            by_cases hxj : x = j
            · subst hxj
              exact ⟨b₀, by rw [hres_eq]; exact List.mem_cons_self ..,
                hb₀_sub (Finset.mem_insert_self j B)⟩
            · exact ih3 x (Finset.mem_erase.mpr ⟨hxj, hx⟩)
          · intro x hx t ht htB
            rw [hunf2 x]
            by_cases hxj : x = j
            · subst hxj; simp only [↓reduceIte]; exact ht j hj_mem
            · simp only [hxj, ↓reduceIte]
              exact ih4 x (Finset.mem_erase.mpr ⟨hxj, hx⟩) t
                (fun u hu ↦ ht u (Finset.mem_of_mem_erase hu))
                (fun f' B'' heq ↦ by
                  simp only [Option.some.injEq, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  exact htB f B rfl)
          · intro f' B'' heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨b₀, tl, by rw [hunf1, hres_eq], hb₀_flag,
              Finset.Subset.trans (Finset.subset_insert j B) hb₀_sub, hb₀_m,
              fun b hb ↦ ⟨(htl_spec b hb).1,
                Finset.Subset.trans (htl_spec b hb).2 (Finset.erase_subset j U)⟩⟩
      · -- No urgent job before `T`: close `some (f, B)` at `T` via EDF filling!
        have hno_urg : ∀ u ∈ U, T ≤ (J u).deadline - 1 := by
          intro u hu
          have hUne : U.Nonempty := ⟨u, hu⟩
          have hge : T ≤ (J (pickMinD J U hUne)).deadline - 1 := by
            by_contra hlt; exact hUrg ⟨hUne, lt_of_not_ge hlt⟩
          linarith [pickMinD_le J U hUne hu]
        let avail := availAt J U T
        let fill := pickSmallestK J (g - B.card) avail
        have hfill_sub_avail : fill ⊆ avail := pickSmallestK_subset J _ _
        have hfill_sub_U : fill ⊆ U := Finset.Subset.trans hfill_sub_avail (availAt_subset J U T)
        have hfill_disj_B : Disjoint B fill :=
          Finset.disjoint_of_subset_right hfill_sub_U hUB_disj.symm
        have hBfill_card : (B ∪ fill).card = B.card + fill.card :=
          Finset.card_union_of_disjoint hfill_disj_B
        have hfill_card : fill.card = min (g - B.card) avail.card := pickSmallestK_card J _ _
        have hBfill_le_g : (B ∪ fill).card ≤ g := by
          rw [hBfill_card, hfill_card]; omega
        have hmeas_lt : 2 * (U \ fill).card + 0 < m := by
          have := Finset.card_le_card (Finset.sdiff_subset : U \ fill ⊆ U)
          simp only [Option.isSome_some, ↓reduceIte] at hm; omega
        rcases ih (2 * (U \ fill).card + 0) hmeas_lt (U \ fill) none (nextM + 1)
          (by simp) (fun _ _ h ↦ by simp at h) with ⟨ih1, ih2, ih3, ih4, _⟩
        have hunf1 : (uniformSchedulerRun J g U (some (f, B)) nextM).1 =
            ⟨f, B ∪ fill, nextM, true, fill⟩ ::
              (uniformSchedulerRun J g (U \ fill) none (nextM + 1)).1 := by
          conv_lhs => rw [uniformSchedulerRun]
          simp only [hUrg, ↓reduceDIte]; rfl
        have hunf2 : ∀ x, (uniformSchedulerRun J g U (some (f, B)) nextM).2 x =
            if x ∈ fill then (T, nextM)
            else (uniformSchedulerRun J g (U \ fill) none (nextM + 1)).2 x := by
          intro x
          conv_lhs => rw [uniformSchedulerRun]
          simp only [hUrg, ↓reduceDIte]; rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro b hb; rw [hunf1] at hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · refine ⟨Finset.mem_union_left _ hfB,
              Finset.one_le_card.mpr ⟨f, Finset.mem_union_left _ hfB⟩,
              hBfill_le_g, le_rfl,
              fun x hx ↦ by
                rcases Finset.mem_union.mp hx with hxB | hxf
                · exact Finset.mem_union_right _ hxB
                · exact Finset.mem_union_left _ (hfill_sub_U hxf),
              fun x hx hxU ↦ ?_⟩
            have hxf : x ∈ fill := by
              rcases Finset.mem_union.mp hx with hxB | hxf
              · exact absurd hxB (Finset.disjoint_left.mp hUB_disj hxU)
              · exact hxf
            rw [hunf2 x]; simp only [hxf, ↓reduceIte]
            have hrel : (J x).release ≤ T := (mem_availAt.mp (hfill_sub_avail hxf)).2
            have hddl : T + 1 ≤ (J x).deadline := by linarith [hno_urg x hxU]
            exact ⟨hrel, hddl, by dsimp [T]; linarith, le_rfl, trivial⟩
          · rcases ih1 b hb' with ⟨hbf, hb1, hbg, hbm, hbsub, hbj⟩
            refine ⟨hbf, hb1, hbg, by omega, fun x hx ↦ by
              simp only [Finset.union_empty] at hbsub
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (hbsub hx)).1,
              fun x hx _ ↦ ?_⟩
            have hxsd : x ∈ U \ fill := by simpa using hbsub hx
            have hxnf : x ∉ fill := (Finset.mem_sdiff.mp hxsd).2
            rw [hunf2 x]; simp only [hxnf, ↓reduceIte]
            exact hbj x hx hxsd
        · rw [hunf1, List.pairwise_cons]
          refine ⟨fun b hb ↦ ?_, ih2⟩
          rcases ih1 b hb with ⟨hbf, _, _, hbm, hbsub, _⟩
          have hbf_sd : b.flag ∈ U \ fill := by simpa using hbsub hbf
          have hbf_U : b.flag ∈ U := (Finset.mem_sdiff.mp hbf_sd).1
          have hdisj : Disjoint (B ∪ fill) b.jobs := by
            rw [Finset.disjoint_left]
            intro x hxBF hxb
            have hxsd : x ∈ U \ fill := by simpa using hbsub hxb
            rcases Finset.mem_union.mp hxBF with hxB | hxf
            · exact Finset.disjoint_left.mp hUB_disj (Finset.mem_sdiff.mp hxsd).1 hxB
            · exact (Finset.mem_sdiff.mp hxsd).2 hxf
          have hdf_le : (J f).deadline ≤ (J b.flag).deadline := hf_le_U b.flag hbf_U
          refine ⟨by dsimp only; omega, hdisj, hdf_le, fun T' hT' hcond w hw hwT' ↦ ?_⟩
          have hw_sd : w ∈ U \ fill := by simpa using hbsub hw
          have hw_U : w ∈ U := (Finset.mem_sdiff.mp hw_sd).1
          have hw_nf : w ∉ fill := (Finset.mem_sdiff.mp hw_sd).2
          by_contra hrel_le
          have hw_avail : w ∈ avail := mem_availAt.mpr ⟨hw_U, le_of_not_gt hrel_le⟩
          rcases hcond with hcard_lt | ⟨u, huBF, hu_gt⟩
          · dsimp only at hcard_lt
            have hfill_lt : fill.card < g - B.card := by omega
            have havail_le : avail.card ≤ g - B.card := by
              rw [hfill_card] at hfill_lt; omega
            have hcard_eq : fill.card = avail.card := by
              rw [hfill_card]; exact min_eq_right havail_le
            have hfill_eq : fill = avail := Finset.eq_of_subset_of_card_le hfill_sub_avail
              (le_of_eq hcard_eq.symm)
            exact hw_nf (hfill_eq ▸ hw_avail)
          · rcases Finset.mem_union.mp huBF with huB | huf
            · have hle_bf : (J u).deadline ≤ (J b.flag).deadline := (hB_le u huB).2 b.flag hbf_U
              linarith
            · have hed : (J u).deadline ≤ (J w).deadline :=
                pickSmallestK_edf J (g - B.card) avail huf hw_avail hw_nf
              linarith
        · intro x hx
          rw [hunf1]
          by_cases hxf : x ∈ fill
          · exact ⟨⟨f, B ∪ fill, nextM, true, fill⟩, List.mem_cons_self ..,
              Finset.mem_union_right _ hxf⟩
          · rcases ih3 x (Finset.mem_sdiff.mpr ⟨hx, hxf⟩) with ⟨b, hb, hxb⟩
            exact ⟨b, List.mem_cons_of_mem _ hb, hxb⟩
        · intro x hx t ht htB
          rw [hunf2 x]
          by_cases hxf : x ∈ fill
          · simp only [hxf, ↓reduceIte]; exact htB f B rfl
          · simp only [hxf, ↓reduceIte]
            exact ih4 x (Finset.mem_sdiff.mpr ⟨hx, hxf⟩) t
              (fun u hu ↦ ht u (Finset.mem_sdiff.mp hu).1) (fun _ _ h ↦ by simp at h)
        · intro f' B'' heq
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨⟨f, B ∪ fill, nextM, true, fill⟩,
            (uniformSchedulerRun J g (U \ fill) none (nextM + 1)).1,
            hunf1, rfl, Finset.subset_union_left, rfl, fun b hb ↦ by
              rcases ih1 b hb with ⟨_, _, _, hbm, hbsub, _⟩
              exact ⟨by omega, fun x hx ↦ (Finset.mem_sdiff.mp (by simpa using hbsub hx)).1⟩⟩

/-- Prefix-causality of `uniformSchedulerRun` for lookahead `0`. -/
private lemma uniformSchedulerRun_causal {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂)
    (hJ₁ : IsUniform 1 J₁) (hJ₂ : IsUniform 1 J₂)
    {g : ℕ} (hg : 1 ≤ g) (t : ℝ)
    (hpref : ∀ i : Fin n₁, J₂ (Fin.castLE h i) = J₁ i)
    (hnew : ∀ j : Fin n₂, n₁ ≤ j.val → t < (J₂ j).release) :
    ∀ (m : ℕ) (U₁ : Finset (Fin n₁)) (U₂ : Finset (Fin n₂))
      (openB₁ : Option (Fin n₁ × Finset (Fin n₁))) (nextM : ℕ),
      2 * U₁.card + (if openB₁.isSome then 1 else 0) = m →
      (∀ i : Fin n₁, i ∈ U₁ ↔ Fin.castLE h i ∈ U₂) →
      (∀ f B, openB₁ = some (f, B) →
        f ∈ B ∧ B.card < g ∧ Disjoint U₁ B ∧
        (∀ u ∈ B, (J₁ u).deadline ≤ (J₁ f).deadline + 1 ∧
          ∀ w ∈ U₁, (J₁ u).deadline ≤ (J₁ w).deadline) ∧
        (∀ w ∈ U₁, (J₁ f).deadline ≤ (J₁ w).deadline)) →
      let e : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE h, Fin.castLE_injective h⟩
      let openB₂ : Option (Fin n₂ × Finset (Fin n₂)) :=
        openB₁.map fun p ↦ (Fin.castLE h p.1, p.2.map e)
      (∀ f₂ B₂, openB₂ = some (f₂, B₂) →
        f₂ ∈ B₂ ∧ B₂.card < g ∧ Disjoint U₂ B₂ ∧
        (∀ u ∈ B₂, (J₂ u).deadline ≤ (J₂ f₂).deadline + 1 ∧
          ∀ w ∈ U₂, (J₂ u).deadline ≤ (J₂ w).deadline) ∧
        (∀ w ∈ U₂, (J₂ f₂).deadline ≤ (J₂ w).deadline)) →
      ∀ i ∈ U₁,
        (((uniformSchedulerRun J₁ g U₁ openB₁ nextM).2 i).1 ≤ t ↔
          ((uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 (Fin.castLE h i)).1 ≤ t) ∧
        (((uniformSchedulerRun J₁ g U₁ openB₁ nextM).2 i).1 ≤ t →
          (uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 (Fin.castLE h i) =
            (uniformSchedulerRun J₁ g U₁ openB₁ nextM).2 i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U₁ U₂ openB₁ nextM hm hU_agree hinv₁ e openB₂ hinv₂
    have hno_early_new : ∀ j : Fin n₂, (J₂ j).deadline - 1 ≤ t → j.val < n₁ := by
      intro j hdj
      by_contra hge
      have h1 := hnew j (Nat.le_of_not_lt hge)
      have h2 := (J₂ j).flexible; have h3 := hJ₂.proc_eq j
      linarith
    have hpick_eq : ∀ (hU₁ : U₁.Nonempty) (hU₂ : U₂.Nonempty),
        (J₁ (pickMinD J₁ U₁ hU₁)).deadline - 1 ≤ t →
        pickMinD J₂ U₂ hU₂ = Fin.castLE h (pickMinD J₁ U₁ hU₁) := by
      intro hU₁ hU₂ hle
      set f₁ := pickMinD J₁ U₁ hU₁
      set f₂ := pickMinD J₂ U₂ hU₂
      have hf₁_U₂ : Fin.castLE h f₁ ∈ U₂ := (hU_agree f₁).mp (pickMinD_mem J₁ U₁ hU₁)
      have hd2_le : (J₂ f₂).deadline ≤ (J₁ f₁).deadline := by
        simpa [hpref f₁] using pickMinD_le J₂ U₂ hU₂ hf₁_U₂
      have hf₂_lt : f₂.val < n₁ := hno_early_new f₂ (by linarith)
      let f₂' : Fin n₁ := ⟨f₂.val, hf₂_lt⟩
      have hcast : Fin.castLE h f₂' = f₂ := Fin.ext rfl
      have hf₂'_U₁ : f₂' ∈ U₁ := (hU_agree f₂').mpr (by rw [hcast]; exact pickMinD_mem J₂ U₂ hU₂)
      have hjeq : J₂ f₂ = J₁ f₂' := by rw [← hcast, hpref f₂']
      have hd1_le : (J₁ f₁).deadline ≤ (J₁ f₂').deadline := pickMinD_le J₁ U₁ hU₁ hf₂'_U₁
      have hd_eq : (J₁ f₂').deadline = (J₁ f₁).deadline := le_antisymm (by rwa [← hjeq]) hd1_le
      have hv1 : f₁.val ≤ f₂'.val := pickMinD_tie J₁ U₁ hU₁ hf₂'_U₁ hd_eq
      have hv2 : f₂.val ≤ (Fin.castLE h f₁).val :=
        pickMinD_tie J₂ U₂ hU₂ hf₁_U₂ (by rw [hpref f₁, hjeq, hd_eq])
      exact Fin.ext (by simp only [Fin.val_castLE] at hv2 ⊢; dsimp [f₂'] at hv1; omega)
    have hgt_both : (∀ u ∈ U₁, t < (J₁ u).deadline - 1) →
        (∀ f B, openB₁ = some (f, B) → t < (J₁ f).deadline) →
        ∀ i ∈ U₁,
          (((uniformSchedulerRun J₁ g U₁ openB₁ nextM).2 i).1 ≤ t ↔
            ((uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 (Fin.castLE h i)).1 ≤ t) ∧
          (((uniformSchedulerRun J₁ g U₁ openB₁ nextM).2 i).1 ≤ t →
            (uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 (Fin.castLE h i) =
              (uniformSchedulerRun J₁ g U₁ openB₁ nextM).2 i) := by
      intro htU₁ htB₁ i hiU₁
      have h1 : t < ((uniformSchedulerRun J₁ g U₁ openB₁ nextM).2 i).1 :=
        (uniformSchedulerRun_spec J₁ hJ₁ hg m U₁ openB₁ nextM hm hinv₁).2.2.2.1 i hiU₁ t htU₁ htB₁
      have htU₂ : ∀ u ∈ U₂, t < (J₂ u).deadline - 1 := by
        intro u hu
        by_contra hle
        have hlt := hno_early_new u (le_of_not_gt hle)
        let u' : Fin n₁ := ⟨u.val, hlt⟩
        have hcast : Fin.castLE h u' = u := Fin.ext rfl
        have hu'U₁ : u' ∈ U₁ := (hU_agree u').mpr (by rw [hcast]; exact hu)
        have := htU₁ u' hu'U₁
        rw [← hpref u', hcast] at this; linarith
      have htB₂ : ∀ f₂ B₂, openB₂ = some (f₂, B₂) → t < (J₂ f₂).deadline := by
        intro f₂ B₂ heq
        cases openB₁ with
        | none => simp [openB₂] at heq
        | some pB =>
          simp only [openB₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          rw [hpref pB.1]; exact htB₁ pB.1 pB.2 rfl
      have h2 : t < ((uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 (Fin.castLE h i)).1 :=
        (uniformSchedulerRun_spec J₂ hJ₂ hg _ U₂ openB₂ nextM rfl hinv₂).2.2.2.1
          (Fin.castLE h i) ((hU_agree i).mp hiU₁) t htU₂ htB₂
      exact ⟨⟨fun h' ↦ absurd h' (not_le_of_gt h1), fun h' ↦ absurd h' (not_le_of_gt h2)⟩,
        fun h' ↦ absurd h' (not_le_of_gt h1)⟩
    cases openB₁ with
    | none =>
      by_cases hex : ∃ u ∈ U₁, (J₁ u).deadline - 1 ≤ t
      · have hU₁ : U₁.Nonempty := by rcases hex with ⟨u, hu, _⟩; exact ⟨u, hu⟩
        let f₁ := pickMinD J₁ U₁ hU₁
        have hf₁_le : (J₁ f₁).deadline - 1 ≤ t := by
          rcases hex with ⟨u, hu, hdu⟩; linarith [pickMinD_le J₁ U₁ hU₁ hu]
        have hf₁_U₂ : Fin.castLE h f₁ ∈ U₂ := (hU_agree f₁).mp (pickMinD_mem J₁ U₁ hU₁)
        have hU₂ : U₂.Nonempty := ⟨Fin.castLE h f₁, hf₁_U₂⟩
        have hf₂_eq : pickMinD J₂ U₂ hU₂ = Fin.castLE h f₁ := hpick_eq hU₁ hU₂ hf₁_le
        have her_agree : ∀ k : Fin n₁, k ∈ U₁.erase f₁ ↔
            Fin.castLE h k ∈ U₂.erase (Fin.castLE h f₁) := fun k ↦ by
          simp only [Finset.mem_erase, (Fin.castLE_injective h).ne_iff, hU_agree k]
        by_cases hg1 : g ≤ 1
        · have hunf1 : ∀ x, (uniformSchedulerRun J₁ g U₁ none nextM).2 x =
              if x = f₁ then ((J₁ f₁).deadline - 1, nextM)
              else (uniformSchedulerRun J₁ g (U₁.erase f₁) none (nextM + 1)).2 x := by
            intro x; conv_lhs => rw [uniformSchedulerRun]
            simp only [hU₁, ↓reduceDIte, hg1, ↓reduceIte]; rfl
          have hunf2 : ∀ x, (uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 x =
              if x = Fin.castLE h f₁ then ((J₁ f₁).deadline - 1, nextM)
              else (uniformSchedulerRun J₂ g (U₂.erase (Fin.castLE h f₁)) none
                (nextM + 1)).2 x := by
            intro x; dsimp only [openB₂, Option.map_none]
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hU₂, ↓reduceDIte, hf₂_eq, hpref f₁, hg1, ↓reduceIte]
          have hmeas_lt : 2 * (U₁.erase f₁).card + 0 < m := by
            have := Finset.card_erase_lt_of_mem (show f₁ ∈ U₁ from pickMinD_mem J₁ U₁ hU₁)
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hm; omega
          intro i hiU₁
          rw [hunf1 i, hunf2 (Fin.castLE h i)]
          by_cases hif : i = f₁
          · subst hif; simp
          · have hif2 : Fin.castLE h i ≠ Fin.castLE h f₁ := (Fin.castLE_injective h).ne hif
            simp only [hif, hif2, ↓reduceIte]
            exact ih _ hmeas_lt (U₁.erase f₁) (U₂.erase (Fin.castLE h f₁)) none (nextM + 1)
              (by simp) her_agree (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h)
              i (Finset.mem_erase.mpr ⟨hif, hiU₁⟩)
        · have hg2 : 1 < g := lt_of_not_ge hg1
          have hunf1 : ∀ x, (uniformSchedulerRun J₁ g U₁ none nextM).2 x =
              if x = f₁ then ((J₁ f₁).deadline - 1, nextM)
              else (uniformSchedulerRun J₁ g (U₁.erase f₁) (some (f₁, {f₁})) nextM).2 x := by
            intro x; conv_lhs => rw [uniformSchedulerRun]
            simp only [hU₁, ↓reduceDIte, hg1, ↓reduceIte]; rfl
          have hunf2 : ∀ x, (uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 x =
              if x = Fin.castLE h f₁ then ((J₁ f₁).deadline - 1, nextM)
              else (uniformSchedulerRun J₂ g (U₂.erase (Fin.castLE h f₁))
                (some (Fin.castLE h f₁, {Fin.castLE h f₁})) nextM).2 x := by
            intro x; dsimp only [openB₂, Option.map_none]
            conv_lhs => rw [uniformSchedulerRun]
            simp only [hU₂, ↓reduceDIte, hf₂_eq, hpref f₁, hg1, ↓reduceIte]
          have hmeas_lt : 2 * (U₁.erase f₁).card + 1 < m := by
            have := Finset.card_erase_lt_of_mem (show f₁ ∈ U₁ from pickMinD_mem J₁ U₁ hU₁)
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hm; omega
          have hinv1' : ∀ f' B', some (f₁, ({f₁} : Finset (Fin n₁))) = some (f', B') →
              f' ∈ B' ∧ B'.card < g ∧ Disjoint (U₁.erase f₁) B' ∧
              (∀ u ∈ B', (J₁ u).deadline ≤ (J₁ f').deadline + 1 ∧
                ∀ w ∈ U₁.erase f₁, (J₁ u).deadline ≤ (J₁ w).deadline) ∧
              (∀ w ∈ U₁.erase f₁, (J₁ f').deadline ≤ (J₁ w).deadline) := by
            intro f' B' heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            refine ⟨Finset.mem_singleton_self f₁, by simp [hg2],
              Finset.disjoint_singleton_right.mpr (Finset.notMem_erase f₁ U₁),
              fun u hu ↦ by
                simp only [Finset.mem_singleton] at hu; subst hu
                exact ⟨by linarith, fun w hw ↦ pickMinD_le J₁ U₁ hU₁ (Finset.mem_of_mem_erase hw)⟩,
              fun w hw ↦ pickMinD_le J₁ U₁ hU₁ (Finset.mem_of_mem_erase hw)⟩
          have hinv2' : ∀ f' B',
              (some (f₁, ({f₁} : Finset (Fin n₁)))).map (fun p ↦ (Fin.castLE h p.1, p.2.map e)) =
                some (f', B') →
              f' ∈ B' ∧ B'.card < g ∧ Disjoint (U₂.erase (Fin.castLE h f₁)) B' ∧
              (∀ u ∈ B', (J₂ u).deadline ≤ (J₂ f').deadline + 1 ∧
                ∀ w ∈ U₂.erase (Fin.castLE h f₁), (J₂ u).deadline ≤ (J₂ w).deadline) ∧
              (∀ w ∈ U₂.erase (Fin.castLE h f₁), (J₂ f').deadline ≤ (J₂ w).deadline) := by
            intro f' B' heq
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Finset.map_singleton,
              e, Function.Embedding.coeFn_mk] at heq
            rcases heq with ⟨rfl, rfl⟩
            have hle2 : ∀ w ∈ U₂.erase (Fin.castLE h f₁),
                (J₂ (Fin.castLE h f₁)).deadline ≤ (J₂ w).deadline := by
              intro w hw
              rw [← hf₂_eq]; exact pickMinD_le J₂ U₂ hU₂ (Finset.mem_of_mem_erase hw)
            refine ⟨Finset.mem_singleton_self _, by simp [hg2],
              Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ U₂),
              fun u hu ↦ by
                simp only [Finset.mem_singleton] at hu; subst hu
                exact ⟨by linarith, hle2⟩, hle2⟩
          intro i hiU₁
          rw [hunf1 i, hunf2 (Fin.castLE h i)]
          by_cases hif : i = f₁
          · subst hif; simp
          · have hif2 : Fin.castLE h i ≠ Fin.castLE h f₁ := (Fin.castLE_injective h).ne hif
            simp only [hif, hif2, ↓reduceIte]
            have hrec := ih _ hmeas_lt (U₁.erase f₁) (U₂.erase (Fin.castLE h f₁))
              (some (f₁, {f₁})) nextM (by simp) her_agree hinv1' hinv2'
              i (Finset.mem_erase.mpr ⟨hif, hiU₁⟩)
            simpa [Finset.map_singleton, e] using hrec
      · push Not at hex
        exact hgt_both hex (fun _ _ h ↦ by simp at h)
    | some pB =>
      rcases pB with ⟨f, B⟩
      let T := (J₁ f).deadline
      have hT_eq : (J₂ (Fin.castLE h f)).deadline = T := by simp [T, hpref f]
      have hopenB₂ : openB₂ = some (Fin.castLE h f, B.map e) := rfl
      by_cases hUrg1 : ∃ hU₁ : U₁.Nonempty, (J₁ (pickMinD J₁ U₁ hU₁)).deadline - 1 < (J₁ f).deadline
      · have hU₁ : U₁.Nonempty := hUrg1.1
        let j₁ := pickMinD J₁ U₁ hU₁
        by_cases hj₁_le : (J₁ j₁).deadline - 1 ≤ t
        · have hj₁_U₂ : Fin.castLE h j₁ ∈ U₂ := (hU_agree j₁).mp (pickMinD_mem J₁ U₁ hU₁)
          have hU₂ : U₂.Nonempty := ⟨Fin.castLE h j₁, hj₁_U₂⟩
          have hj₂_eq : pickMinD J₂ U₂ hU₂ = Fin.castLE h j₁ := hpick_eq hU₁ hU₂ hj₁_le
          have hUrg2 : ∃ hU₂ : U₂.Nonempty,
              (J₂ (pickMinD J₂ U₂ hU₂)).deadline - 1 < (J₂ (Fin.castLE h f)).deadline :=
            ⟨hU₂, by rw [hj₂_eq, hpref j₁, hT_eq]; exact hUrg1.2⟩
          have her_agree : ∀ k : Fin n₁, k ∈ U₁.erase j₁ ↔
              Fin.castLE h k ∈ U₂.erase (Fin.castLE h j₁) := fun k ↦ by
            simp only [Finset.mem_erase, (Fin.castLE_injective h).ne_iff, hU_agree k]
          have hB'_map : insert (Fin.castLE h j₁) (B.map e) = (insert j₁ B).map e := by
            rw [Finset.map_insert]; rfl
          have hB'_card : (insert (Fin.castLE h j₁) (B.map e)).card = (insert j₁ B).card := by
            rw [hB'_map, Finset.card_map]
          rcases hinv₁ f B rfl with ⟨hfB, hBlt, hUB, hBle, hfU⟩
          rcases hinv₂ (Fin.castLE h f) (B.map e) hopenB₂ with ⟨hfB₂, hBlt₂, hUB₂, hBle₂, hfU₂⟩
          by_cases hfull : g ≤ (insert j₁ B).card
          · have hfull' : g ≤ (insert (pickMinD J₁ U₁ hUrg1.1) B).card := hfull
            have hfull2 : g ≤ (insert (Fin.castLE h j₁) (B.map e)).card := by omega
            have hunf1 : ∀ x, (uniformSchedulerRun J₁ g U₁ (some (f, B)) nextM).2 x =
                if x = j₁ then ((J₁ j₁).deadline - 1, nextM)
                else (uniformSchedulerRun J₁ g (U₁.erase j₁) none (nextM + 1)).2 x := by
              intro x; conv_lhs => rw [uniformSchedulerRun]
              simp only [hUrg1, ↓reduceDIte, hfull', ↓reduceIte]; rfl
            have hunf2 : ∀ x, (uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 x =
                if x = Fin.castLE h j₁ then ((J₁ j₁).deadline - 1, nextM)
                else (uniformSchedulerRun J₂ g (U₂.erase (Fin.castLE h j₁)) none
                  (nextM + 1)).2 x := by
              intro x; rw [hopenB₂]; conv_lhs => rw [uniformSchedulerRun]
              simp only [hUrg2, ↓reduceDIte]
              have hp2 : pickMinD J₂ U₂ hUrg2.1 = Fin.castLE h j₁ := hj₂_eq
              simp only [hp2, hpref j₁, hfull2, ↓reduceIte]
            have hmeas_lt : 2 * (U₁.erase j₁).card + 0 < m := by
              have := Finset.card_erase_lt_of_mem (show j₁ ∈ U₁ from pickMinD_mem J₁ U₁ hU₁)
              simp only [Option.isSome_some, ↓reduceIte] at hm; omega
            intro i hiU₁
            rw [hunf1 i, hunf2 (Fin.castLE h i)]
            by_cases hij : i = j₁
            · subst hij; simp
            · have hij2 : Fin.castLE h i ≠ Fin.castLE h j₁ := (Fin.castLE_injective h).ne hij
              simp only [hij, hij2, ↓reduceIte]
              exact ih _ hmeas_lt (U₁.erase j₁) (U₂.erase (Fin.castLE h j₁)) none (nextM + 1)
                (by simp) her_agree (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h)
                i (Finset.mem_erase.mpr ⟨hij, hiU₁⟩)
          · have hfull' : ¬ g ≤ (insert (pickMinD J₁ U₁ hUrg1.1) B).card := hfull
            have hfull2 : ¬ g ≤ (insert (Fin.castLE h j₁) (B.map e)).card := by omega
            have hunf1 : ∀ x, (uniformSchedulerRun J₁ g U₁ (some (f, B)) nextM).2 x =
                if x = j₁ then ((J₁ j₁).deadline - 1, nextM)
                else (uniformSchedulerRun J₁ g (U₁.erase j₁)
                  (some (f, insert j₁ B)) nextM).2 x := by
              intro x; conv_lhs => rw [uniformSchedulerRun]
              simp only [hUrg1, ↓reduceDIte, hfull', ↓reduceIte]; rfl
            have hunf2 : ∀ x, (uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 x =
                if x = Fin.castLE h j₁ then ((J₁ j₁).deadline - 1, nextM)
                else (uniformSchedulerRun J₂ g (U₂.erase (Fin.castLE h j₁))
                  (some (Fin.castLE h f, insert (Fin.castLE h j₁) (B.map e))) nextM).2 x := by
              intro x; rw [hopenB₂]; conv_lhs => rw [uniformSchedulerRun]
              simp only [hUrg2, ↓reduceDIte]
              have hp2 : pickMinD J₂ U₂ hUrg2.1 = Fin.castLE h j₁ := hj₂_eq
              simp only [hp2, hpref j₁, hfull2, ↓reduceIte]
            have hmeas_lt : 2 * (U₁.erase j₁).card + 1 < m := by
              have := Finset.card_erase_lt_of_mem (show j₁ ∈ U₁ from pickMinD_mem J₁ U₁ hU₁)
              simp only [Option.isSome_some, ↓reduceIte] at hm; omega
            have hinv1' : ∀ f' B', some (f, insert j₁ B) = some (f', B') →
                f' ∈ B' ∧ B'.card < g ∧ Disjoint (U₁.erase j₁) B' ∧
                (∀ u ∈ B', (J₁ u).deadline ≤ (J₁ f').deadline + 1 ∧
                  ∀ w ∈ U₁.erase j₁, (J₁ u).deadline ≤ (J₁ w).deadline) ∧
                (∀ w ∈ U₁.erase j₁, (J₁ f').deadline ≤ (J₁ w).deadline) := by
              intro f' B' heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              refine ⟨Finset.mem_insert_of_mem hfB, lt_of_not_ge hfull,
                Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase j₁ U₁,
                  Finset.disjoint_of_subset_left (Finset.erase_subset j₁ U₁) hUB⟩,
                fun u hu ↦ by
                  rcases Finset.mem_insert.mp hu with rfl | huB
                  · exact ⟨by linarith [hUrg1.2],
                      fun w hw ↦ pickMinD_le J₁ U₁ hU₁ (Finset.mem_of_mem_erase hw)⟩
                  · exact ⟨(hBle u huB).1,
                      fun w hw ↦ (hBle u huB).2 w (Finset.mem_of_mem_erase hw)⟩,
                fun w hw ↦ hfU w (Finset.mem_of_mem_erase hw)⟩
            have hinv2' : ∀ f' B',
                (some (f, insert j₁ B)).map (fun p ↦ (Fin.castLE h p.1, p.2.map e)) =
                  some (f', B') →
                f' ∈ B' ∧ B'.card < g ∧ Disjoint (U₂.erase (Fin.castLE h j₁)) B' ∧
                (∀ u ∈ B', (J₂ u).deadline ≤ (J₂ f').deadline + 1 ∧
                  ∀ w ∈ U₂.erase (Fin.castLE h j₁), (J₂ u).deadline ≤ (J₂ w).deadline) ∧
                (∀ w ∈ U₂.erase (Fin.castLE h j₁), (J₂ f').deadline ≤ (J₂ w).deadline) := by
              intro f' B' heq
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [← hB'_map]
              refine ⟨Finset.mem_insert_of_mem hfB₂, lt_of_not_ge hfull2,
                Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase _ U₂,
                  Finset.disjoint_of_subset_left (Finset.erase_subset _ U₂) hUB₂⟩,
                fun u hu ↦ by
                  rcases Finset.mem_insert.mp hu with rfl | huB
                  · exact ⟨by rw [hpref j₁, hT_eq]; linarith [hUrg1.2],
                      fun w hw ↦ by
                        have hle := pickMinD_le J₂ U₂ hU₂ (Finset.mem_of_mem_erase hw)
                        rwa [hj₂_eq] at hle⟩
                  · exact ⟨(hBle₂ u huB).1,
                      fun w hw ↦ (hBle₂ u huB).2 w (Finset.mem_of_mem_erase hw)⟩,
                fun w hw ↦ hfU₂ w (Finset.mem_of_mem_erase hw)⟩
            intro i hiU₁
            rw [hunf1 i, hunf2 (Fin.castLE h i)]
            by_cases hij : i = j₁
            · subst hij; simp
            · have hij2 : Fin.castLE h i ≠ Fin.castLE h j₁ := (Fin.castLE_injective h).ne hij
              simp only [hij, hij2, ↓reduceIte]
              have hrec := ih _ hmeas_lt (U₁.erase j₁) (U₂.erase (Fin.castLE h j₁))
                (some (f, insert j₁ B)) nextM (by simp) her_agree hinv1' hinv2'
                i (Finset.mem_erase.mpr ⟨hij, hiU₁⟩)
              dsimp only [Option.map_some] at hrec
              rwa [← hB'_map] at hrec
        · -- `t < (J₁ j₁).deadline - 1 < T`: all remaining jobs start strictly after `t`!
          have htU₁ : ∀ u ∈ U₁, t < (J₁ u).deadline - 1 := fun u hu ↦ by
            have := pickMinD_le J₁ U₁ hU₁ hu
            linarith [lt_of_not_ge hj₁_le]
          have htB₁ : ∀ f' B', some (f, B) = some (f', B') → t < (J₁ f').deadline := by
            intro f' B' heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; linarith [hUrg1.2, lt_of_not_ge hj₁_le]
          exact hgt_both htU₁ htB₁
      · -- No urgent job in `U₁` before `T`.
        by_cases hT_le : T ≤ t
        · have hno_urg2 : ¬ ∃ hU₂ : U₂.Nonempty,
              (J₂ (pickMinD J₂ U₂ hU₂)).deadline - 1 < (J₂ (Fin.castLE h f)).deadline := by
            rintro ⟨hU₂, hlt⟩
            rw [hT_eq] at hlt
            set j₂ := pickMinD J₂ U₂ hU₂
            have hj₂_lt : j₂.val < n₁ := hno_early_new j₂ (by linarith)
            let j₂' : Fin n₁ := ⟨j₂.val, hj₂_lt⟩
            have hcast : Fin.castLE h j₂' = j₂ := Fin.ext rfl
            have hj₂'_U₁ : j₂' ∈ U₁ :=
              (hU_agree j₂').mpr (by rw [hcast]; exact pickMinD_mem J₂ U₂ hU₂)
            have hU₁ : U₁.Nonempty := ⟨j₂', hj₂'_U₁⟩
            have hle1 := pickMinD_le J₁ U₁ hU₁ hj₂'_U₁
            have hjeq : J₂ j₂ = J₁ j₂' := by rw [← hcast, hpref j₂']
            rw [hjeq] at hlt
            exact hUrg1 ⟨hU₁, by linarith⟩
          let avail₁ := availAt J₁ U₁ T
          let avail₂ := availAt J₂ U₂ (J₂ (Fin.castLE h f)).deadline
          have havail_eq : avail₂ = avail₁.map e := by
            ext j
            simp only [avail₂, avail₁, mem_availAt, Finset.mem_map, e,
              Function.Embedding.coeFn_mk, hT_eq]
            constructor
            · rintro ⟨hjU₂, hrel⟩
              have hj_lt : j.val < n₁ := by
                by_contra hge
                have := hnew j (Nat.le_of_not_lt hge)
                linarith
              let j' : Fin n₁ := ⟨j.val, hj_lt⟩
              have hcast : Fin.castLE h j' = j := Fin.ext rfl
              refine ⟨j', ⟨(hU_agree j').mpr (by rw [hcast]; exact hjU₂), ?_⟩, hcast⟩
              rw [← hpref j', hcast]; exact hrel
            · rintro ⟨i, ⟨hiU₁, hrel⟩, rfl⟩
              exact ⟨(hU_agree i).mp hiU₁, by rw [hpref i]; exact hrel⟩
          let fill₁ := pickSmallestK J₁ (g - B.card) avail₁
          let fill₂ := pickSmallestK J₂ (g - (B.map e).card) avail₂
          have hfill_eq : fill₂ = fill₁.map e := by
            dsimp [fill₂, fill₁]
            rw [Finset.card_map, havail_eq]
            exact pickSmallestK_map_castLE h J₁ J₂ hpref (g - B.card) avail₁
          have hfill_agree : ∀ k : Fin n₁, k ∈ fill₁ ↔ Fin.castLE h k ∈ fill₂ := fun k ↦ by
            rw [hfill_eq, Finset.mem_map]
            exact ⟨fun hk ↦ ⟨k, hk, rfl⟩, fun ⟨a, ha, heq⟩ ↦ (Fin.castLE_injective h heq) ▸ ha⟩
          have hsd_agree : ∀ k : Fin n₁, k ∈ U₁ \ fill₁ ↔ Fin.castLE h k ∈ U₂ \ fill₂ := fun k ↦ by
            simp only [Finset.mem_sdiff, hU_agree k, hfill_agree k]
          have hunf1 : ∀ x, (uniformSchedulerRun J₁ g U₁ (some (f, B)) nextM).2 x =
              if x ∈ fill₁ then (T, nextM)
              else (uniformSchedulerRun J₁ g (U₁ \ fill₁) none (nextM + 1)).2 x := by
            intro x; conv_lhs => rw [uniformSchedulerRun]
            simp only [hUrg1, ↓reduceDIte]; rfl
          have hunf2 : ∀ x, (uniformSchedulerRun J₂ g U₂ openB₂ nextM).2 x =
              if x ∈ fill₂ then (T, nextM)
              else (uniformSchedulerRun J₂ g (U₂ \ fill₂) none (nextM + 1)).2 x := by
            intro x; rw [hopenB₂]; conv_lhs => rw [uniformSchedulerRun]
            simp only [hno_urg2, ↓reduceDIte]
            by_cases hx : x ∈ fill₂
            · have hx' : x ∈ pickSmallestK J₂ (g - (Finset.map e B).card)
                (availAt J₂ U₂ (J₂ (Fin.castLE h f)).deadline) := hx
              simp only [hx, hx', ↓reduceIte]
              exact Prod.ext hT_eq rfl
            · have hx' : x ∉ pickSmallestK J₂ (g - (Finset.map e B).card)
                (availAt J₂ U₂ (J₂ (Fin.castLE h f)).deadline) := hx
              simp only [hx, hx', ↓reduceIte]; rfl
          have hmeas_lt : 2 * (U₁ \ fill₁).card + 0 < m := by
            have := Finset.card_le_card (Finset.sdiff_subset : U₁ \ fill₁ ⊆ U₁)
            simp only [Option.isSome_some, ↓reduceIte] at hm; omega
          intro i hiU₁
          rw [hunf1 i, hunf2 (Fin.castLE h i)]
          by_cases hif : i ∈ fill₁
          · have hif2 : Fin.castLE h i ∈ fill₂ := (hfill_agree i).mp hif
            simp [hif, hif2]
          · have hif2 : Fin.castLE h i ∉ fill₂ := fun h2 ↦ hif ((hfill_agree i).mpr h2)
            simp only [hif, hif2, ↓reduceIte]
            exact ih _ hmeas_lt (U₁ \ fill₁) (U₂ \ fill₂) none (nextM + 1)
              (by simp) hsd_agree (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h)
              i (Finset.mem_sdiff.mpr ⟨hiU₁, hif⟩)
        · -- `t < T` and no urgent job in `U₁` before `T` → all jobs in `U₁` have `d - 1 ≥ T > t`!
          have htT : t < T := lt_of_not_ge hT_le
          have htU₁ : ∀ u ∈ U₁, t < (J₁ u).deadline - 1 := by
            intro u hu
            have hU₁ : U₁.Nonempty := ⟨u, hu⟩
            have hge : T ≤ (J₁ (pickMinD J₁ U₁ hU₁)).deadline - 1 := by
              by_contra hlt; exact hUrg1 ⟨hU₁, lt_of_not_ge hlt⟩
            linarith [pickMinD_le J₁ U₁ hU₁ hu]
          have htB₁ : ∀ f' B', some (f, B) = some (f', B') → t < (J₁ f').deadline := by
            intro f' B' heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; exact htT
          exact hgt_both htU₁ htB₁

/-- Algorithm `UniformScheduler` (`alg:busy_time_uniform_scheduler`, `main.tex:416-436`)
as a `0`-lookahead online algorithm for bounded parallelism `g ≥ 1` and unit jobs (`p = 1`). -/
public noncomputable def uniformSchedulerAlg {g : ℕ} (hg : 1 ≤ g) :
    OnlineAlgorithm (g : ℕ∞) 0 (IsUniform 1) where
  run J _ :=
    let res := uniformSchedulerRun J g Finset.univ none 0
    { start := fun j ↦ (res.2 j).1
      machine := fun j ↦ (res.2 j).2 }
  feasible {n} J hJ := by
    let res := uniformSchedulerRun J g Finset.univ none 0
    let S : Schedule n := { start := fun j ↦ (res.2 j).1, machine := fun j ↦ (res.2 j).2 }
    have hspec :=
      uniformSchedulerRun_spec J hJ hg _ Finset.univ none 0 rfl (fun _ _ h ↦ by simp at h)
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun m t ↦ ?_⟩
    · rcases hspec.2.2.1 j (Finset.mem_univ j) with ⟨b, hb, hjb⟩
      exact ((hspec.1 b hb).2.2.2.2.2 j hjb (Finset.mem_univ j)).1
    · rcases hspec.2.2.1 j (Finset.mem_univ j) with ⟨b, hb, hjb⟩
      rw [hJ.proc_eq j]
      exact ((hspec.1 b hb).2.2.2.2.2 j hjb (Finset.mem_univ j)).2.1
    · have hle : (runningOn J S m t).card ≤ g := by
        by_cases hne : (runningOn J S m t).Nonempty
        · rcases hne with ⟨j₀, hj₀⟩
          rcases hspec.2.2.1 j₀ (Finset.mem_univ j₀) with ⟨b₀, hb₀, hj₀b₀⟩
          have hm_eq : m = b₀.machine := by
            have h1 := (mem_runningOn.mp hj₀).1
            have h2 := ((hspec.1 b₀ hb₀).2.2.2.2.2 j₀ hj₀b₀ (Finset.mem_univ j₀)).2.2.2.2
            exact h1.symm.trans h2
          have hsub : runningOn J S m t ⊆ b₀.jobs := by
            intro j hj
            rcases hspec.2.2.1 j (Finset.mem_univ j) with ⟨b, hb, hjb⟩
            have hmb : b.machine = b₀.machine := by
              have h1 := (mem_runningOn.mp hj).1
              have h2 := ((hspec.1 b hb).2.2.2.2.2 j hjb (Finset.mem_univ j)).2.2.2.2
              exact h2.symm.trans (h1.trans hm_eq)
            have hbeq : b = b₀ := by
              rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
              rcases List.getElem_of_mem hb₀ with ⟨k, hk, rfl⟩
              by_contra hne'
              rcases lt_or_gt_of_ne (show i ≠ k from fun h ↦ hne' (by subst h; rfl)) with hlt | hlt
              · have := (List.pairwise_iff_getElem.mp hspec.2.1 i k hi hk hlt).1; omega
              · have := (List.pairwise_iff_getElem.mp hspec.2.1 k i hk hi hlt).1; omega
            exact hbeq ▸ hjb
          exact le_trans (Finset.card_le_card hsub) (hspec.1 b₀ hb₀).2.2.1
        · simp only [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty]; exact Nat.zero_le _
      exact_mod_cast hle
  causal h J₁ J₂ hJ₁ hJ₂ t hpref hnew i := by
    have hc := uniformSchedulerRun_causal h J₁ J₂ hJ₁ hJ₂ hg t hpref
      (fun j hj ↦ by simpa using hnew j hj) _ Finset.univ Finset.univ none 0 rfl
      (fun _ ↦ by simp) (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h) i (Finset.mem_univ i)
    refine ⟨hc.1, fun h1 ↦ ?_⟩
    have heq := hc.2 h1
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩


/-- Bundle decomposition and EDF separation invariants satisfied by `uniformSchedulerAlg`. -/
public lemma uniformSchedulerAlg_bundles_spec {g n : ℕ} (hg : 1 ≤ g)
    (J : JobInstance n) (hJ : IsUniform 1 J) :
    ∃ bs : List (UniformBundle n),
      (∀ b ∈ bs,
        b.flag ∈ b.jobs ∧ 1 ≤ b.jobs.card ∧ b.jobs.card ≤ g ∧
        (∀ j ∈ b.jobs,
          (J b.flag).deadline - 1 ≤ ((uniformSchedulerAlg hg).run J hJ).start j ∧
          ((uniformSchedulerAlg hg).run J hJ).start j ≤ (J b.flag).deadline ∧
          ((uniformSchedulerAlg hg).run J hJ).machine j = b.machine)) ∧
      bs.Pairwise (fun b₁ b₂ ↦
        b₁.machine < b₂.machine ∧ Disjoint b₁.jobs b₂.jobs ∧
        (J b₁.flag).deadline ≤ (J b₂.flag).deadline ∧
        ∀ T : ℝ, (J b₂.flag).deadline ≤ T →
          (b₁.jobs.card < g ∨ ∃ u ∈ b₁.jobs, T < (J u).deadline) →
          ∀ w ∈ b₂.jobs, (J w).deadline ≤ T → (J b₁.flag).deadline < (J w).release) ∧
      (∀ j : Fin n, ∃ b ∈ bs, j ∈ b.jobs) := by
  have hspec := uniformSchedulerRun_spec J hJ hg _ Finset.univ none 0 rfl (fun _ _ h ↦ by simp at h)
  refine ⟨(uniformSchedulerRun J g Finset.univ none 0).1, ?_, hspec.2.1,
    fun j ↦ hspec.2.2.1 j (Finset.mem_univ j)⟩
  intro b hb
  rcases hspec.1 b hb with ⟨hbf, hb1, hbg, _, _, hbj⟩
  refine ⟨hbf, hb1, hbg, fun j hj ↦ ?_⟩
  rcases hbj j hj (Finset.mem_univ j) with ⟨_, _, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2405_08595
