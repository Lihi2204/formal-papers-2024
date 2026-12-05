module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tameem Choudhury and Karteek Sreenivasaiah,
   "Depth-3 Circuit Lower Bounds for $k$-OV", lipics-stacs-2024-25, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2024.25. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2024_25.ExponentialBound
public import Papers.lipics_stacs_2024_25.LowerBound
import Mathlib.Tactic.Ring

/-!
# Explicit Depth-3 Circuit Upper Bounds and Trade-off for $k$-OV

This module formalizes Section 5 (together with Equations (1)–(3)) of
"Depth-3 Circuit Lower Bounds for $k$-OV" (`lipics-stacs-2024-25`):

* **Chunking Helper (`chunkList`):** Partitions a list of length $N$ into blocks of size $t \ge 1$,
  producing $\lceil N / t \rceil = (N + t - 1) / t$ blocks, each of size $\le t$ (and exact size
  $t$ whenever $t \mid N$).
* **Section 5 Theorem (`kIntUpperCircuit`, `kIntUpperCircuit_eval`,
  `kIntUpperCircuit_fanIns`):** For any $k, n, d \in \mathbb{N}$ and $t \ge 1$, there is an
  explicit monotone $\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ circuit computing
  $k\text{-}\mathrm{Int}_{n,d}$ with:
  * top fan-in $\lceil n^k / t \rceil = (n^k + t - 1) / t$,
  * every middle $\mathrm{OR}$ gate having fan-in at most $d^t$ (equal to $d^t$ when
    $t \mid n^k$),
  * every bottom $\mathrm{AND}$ gate having fan-in at most $k t$ (positive literals only).
* **Dual Upper Bound for $k$-OV (`kOVUpperCircuit`, Equations (1)–(3)):** Via `andOrAndNegate`,
  yields an explicit $\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit for
  $k\text{-}\mathrm{OV}_{n,d}$ with the same fan-in bounds; at $t = 1$, recovers Equations
  (1)–(3) with top fan-in $n^k$, middle fan-in $d$, and bottom fan-in $k$.
* **Joint Non-Vacuity Witnesses (`witness_lower_upper_kOV`, `witness_exp_lower_twoOV`):**
  Concrete intended-domain instantiations verifying that both lower and upper bounds hold
  simultaneously on finite circuits.
-/

public section

namespace Papers.lipics_stacs_2024_25

open Cslib.Logic.PL

/-! ### List Chunking Helper -/

section Chunks

/-- Split a list into consecutive chunks of size at most `t` (`1 ≤ t`). -/
@[expose] def chunkList {α : Type*} (t : ℕ) (ht : 1 ≤ t) : List α → List (List α)
  | [] => []
  | x :: xs =>
    (x :: xs).take t :: chunkList t ht ((x :: xs).drop t)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private theorem chunkList_length_eq {α : Type*} (t : ℕ) (ht : 1 ≤ t) (l : List α) :
    (chunkList t ht l).length = (l.length + t - 1) / t := by
  fun_induction chunkList t ht l with
  | case1 =>
    simp only [List.length_nil, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | case2 x xs ih =>
    simp only [List.length_cons] at ih ⊢
    by_cases hle : xs.length + 1 ≤ t
    · have hdrop : (x :: xs).drop t = [] := List.drop_eq_nil_of_le (by simp [hle])
      rw [hdrop] at ih ⊢
      simp only [chunkList, List.length_nil] at ih ⊢
      have h1 : (xs.length + 1 + t - 1) / t = 1 := by
        rw [show xs.length + 1 + t - 1 = t + xs.length by omega, Nat.add_div_left _ (by omega),
          Nat.div_eq_of_lt (by omega)]
      omega
    · have hgt : t < xs.length + 1 := lt_of_not_ge hle
      rw [List.length_drop, List.length_cons] at ih
      have hsub : xs.length + 1 - t + t - 1 = xs.length := by omega
      have h1 : xs.length + 1 + t - 1 = xs.length + t := by omega
      rw [ih, hsub, h1, Nat.add_div_right _ ht]

private theorem chunkList_mem_length_le {α : Type*} (t : ℕ) (ht : 1 ≤ t) {l c : List α}
    (hc : c ∈ chunkList t ht l) : c.length ≤ t := by
  fun_induction chunkList t ht l with
  | case1 => simp at hc
  | case2 x xs ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp only [List.length_take, List.length_cons]
      omega
    · exact ih hc'

private theorem chunkList_mem_pos_length {α : Type*} (t : ℕ) (ht : 1 ≤ t) {l c : List α}
    (hc : c ∈ chunkList t ht l) : 1 ≤ c.length := by
  fun_induction chunkList t ht l with
  | case1 => simp at hc
  | case2 x xs ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp only [List.length_take, List.length_cons]
      omega
    · exact ih hc'

private theorem chunkList_mem_length_eq_of_dvd {α : Type*} (t : ℕ) (ht : 1 ≤ t) {l c : List α}
    (hdvd : t ∣ l.length) (hc : c ∈ chunkList t ht l) : c.length = t := by
  fun_induction chunkList t ht l with
  | case1 => simp at hc
  | case2 x xs ih =>
    have hpos : 0 < (x :: xs).length := by simp
    have hge : t ≤ xs.length + 1 := by simpa using Nat.le_of_dvd hpos hdvd
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp [List.length_take, hge]
    · have hdvd' : t ∣ ((x :: xs).drop t).length := by
        rw [List.length_drop]
        exact Nat.dvd_sub hdvd dvd_rfl
      exact ih hdvd' hc'

private theorem mem_chunkList_flatten {α : Type*} (t : ℕ) (ht : 1 ≤ t) {l : List α} {a : α} :
    a ∈ l ↔ ∃ c ∈ chunkList t ht l, a ∈ c := by
  fun_induction chunkList t ht l with
  | case1 => simp
  | case2 x xs ih =>
    constructor
    · intro ha
      by_cases htake : a ∈ (x :: xs).take t
      · exact ⟨(x :: xs).take t, List.mem_cons_self, htake⟩
      · have hdrop : a ∈ (x :: xs).drop t := by
          have := List.take_append_drop t (x :: xs) ▸ ha
          exact (List.mem_append.mp this).resolve_left htake
        obtain ⟨c, hc, hac⟩ := ih.mp hdrop
        exact ⟨c, List.mem_cons_of_mem _ hc, hac⟩
    · rintro ⟨c, hc, hac⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact List.mem_of_mem_take hac
      · exact List.mem_of_mem_drop (ih.mpr ⟨c, hc', hac⟩)

end Chunks

/-! ### Section 5 Construction: General Trade-off Circuit for $k$-Int and $k$-OV -/

section UpperBoundConstruction

/-- Positive bottom AND term checking that for each choice index `r : Fin chunk.length` in the
chunk, all `k` vectors at `(chunk.get r)` share coordinate `pos r`. -/
@[expose] def termOfChunkPos {k n d : ℕ} (chunk : List (Fin k → Fin n))
    (pos : Fin chunk.length → Fin d) : Term (KOVVar k n d) :=
  (List.finRange chunk.length).flatMap fun r =>
    (List.finRange k).map fun i => ((i, (chunk.get r) i, pos r), true)

private theorem termOfChunkPos_length {k n d : ℕ} (chunk : List (Fin k → Fin n))
    (pos : Fin chunk.length → Fin d) :
    (termOfChunkPos chunk pos).length = chunk.length * k := by
  simp [termOfChunkPos, List.length_flatMap]

private theorem termOfChunkPos_eval_iff {k n d : ℕ} (chunk : List (Fin k → Fin n))
    (pos : Fin chunk.length → Fin d) (x : KOVVar k n d → Bool) :
    (termOfChunkPos chunk pos).eval x = true ↔
      ∀ (r : Fin chunk.length) (i : Fin k), x (i, (chunk.get r) i, pos r) = true := by
  rw [Term.eval_eq_true_iff]
  simp only [termOfChunkPos, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h r i
    exact h _ ⟨r, i, rfl⟩
  · rintro h l ⟨r, i, rfl⟩
    exact h r i

/-- Helper assembling a list of bottom terms (one per `(chunk, pos)` pair) together with the
middle OR gate index lists referencing each chunk's block of bottom terms. -/
private def buildLayered {α : Type*} :
    List (List (Term α)) → Σ (bottom : List (Term α)), List (List (Fin bottom.length))
  | [] => ⟨[], []⟩
  | ts :: rest =>
    let r := buildLayered rest
    ⟨ts ++ r.1,
      ((List.finRange ts.length).map fun j =>
          ⟨j.val, List.length_append ▸ Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) ::
        r.2.map fun m => m.map fun i => ⟨ts.length + i.val, by simp⟩⟩

private theorem buildLayered_middle_length {α : Type*} (L : List (List (Term α))) :
    (buildLayered L).2.length = L.length := by
  induction L with
  | nil => rfl
  | cons ts rest ih =>
    simp [buildLayered, ih]

private theorem buildLayered_bottom_eq {α : Type*} (L : List (List (Term α))) :
    (buildLayered L).1 = L.flatten := by
  induction L with
  | nil => rfl
  | cons ts rest ih =>
    simp [buildLayered, ih]

private theorem buildLayered_middle_mem_length {α : Type*} (L : List (List (Term α)))
    {m : List (Fin (buildLayered L).1.length)} (hm : m ∈ (buildLayered L).2) :
    ∃ ts ∈ L, m.length = ts.length := by
  revert m hm
  induction L with
  | nil =>
    intro m hm
    exact False.elim ((List.mem_nil_iff m).mp hm)
  | cons ts rest ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm2
    · exact ⟨ts, List.mem_cons_self, (List.length_map _).trans (List.length_finRange)⟩
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm2
      obtain ⟨ts', hts', hlen⟩ := ih hm'
      exact ⟨ts', List.mem_cons_of_mem _ hts', (List.length_map _).trans hlen⟩

private theorem buildLayered_eval_iff {α : Type*} (L : List (List (Term α)))
    (x : α → Bool) :
    ((buildLayered L).2.all fun m => m.any fun i => ((buildLayered L).1.get i).eval x) = true ↔
      ∀ ts ∈ L, ∃ t ∈ ts, t.eval x = true := by
  induction L with
  | nil => simp [buildLayered]
  | cons ts rest ih =>
    simp only [buildLayered, List.all_cons, List.mem_cons, forall_eq_or_imp, Bool.and_eq_true]
    constructor
    · rintro ⟨hhead, htail⟩
      refine ⟨?_, ?_⟩
      · simp only [List.any_map, Function.comp_def, List.any_eq_true, List.mem_finRange,
          true_and, List.get_eq_getElem] at hhead
        obtain ⟨j, hj⟩ := hhead
        simp only [List.getElem_append_left j.isLt] at hj
        exact ⟨ts[j.val], List.getElem_mem j.isLt, hj⟩
      · refine ih.mp ?_
        simpa [List.all_map, List.any_map, Function.comp_def, List.get_eq_getElem,
          List.getElem_append_right (Nat.le_add_right _ _)] using htail
    · rintro ⟨⟨t, ht, hteval⟩, hrest⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hj⟩ := List.get_of_mem ht
        simp only [List.any_map, Function.comp_def, List.any_eq_true, List.mem_finRange,
          true_and, List.get_eq_getElem]
        refine ⟨j, ?_⟩
        rw [List.getElem_append_left j.isLt]
        rw [← List.get_eq_getElem, hj]
        exact hteval
      · have hih := ih.mpr hrest
        simpa [List.all_map, List.any_map, Function.comp_def, List.get_eq_getElem,
          List.getElem_append_right (Nat.le_add_right _ _)] using hih

/-- **Section 5 Explicit Monotone $\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ Circuit**
computing $k\text{-}\mathrm{Int}_{n,d}$ for parameter `t` (`1 ≤ t`), with top fan-in
$\lceil n^k / t \rceil$, middle fan-in $\le d^t$, and bottom fan-in $\le k t$. -/
noncomputable def kIntUpperCircuit (k n d t : ℕ) (ht : 1 ≤ t) :
    AndOrAndCircuit (KOVVar k n d) :=
  let allTuples : List (Fin k → Fin n) := (Finset.univ : Finset (Fin k → Fin n)).toList
  let chunks := chunkList t ht allTuples
  let layers : List (List (Term (KOVVar k n d))) :=
    chunks.map fun chunk =>
      (Finset.univ : Finset (Fin chunk.length → Fin d)).toList.map (termOfChunkPos chunk)
  let built := buildLayered layers
  ⟨built.1, built.2⟩

/-- Correctness of `kIntUpperCircuit`: computes `kInt k n d` on every input. -/
theorem kIntUpperCircuit_eval (k n d t : ℕ) (ht : 1 ≤ t) (x : KOVVar k n d → Bool) :
    (kIntUpperCircuit k n d t ht).eval x = kInt k n d x := by
  classical
  rw [Bool.eq_iff_iff, kInt_eq_true_iff]
  unfold kIntUpperCircuit
  rw [AndOrAndCircuit.eval_eq_true_iff]
  simp only [AndOrAndCircuit.evalMiddle_eq_true_iff, ← List.any_eq_true, ← List.all_eq_true]
  rw [buildLayered_eval_iff]
  simp only [List.mem_map]
  constructor
  · intro h a
    have ha_list : a ∈ (Finset.univ : Finset (Fin k → Fin n)).toList :=
      Finset.mem_toList.mpr (Finset.mem_univ a)
    obtain ⟨chunk, hchunk, ha_chunk⟩ := (mem_chunkList_flatten t ht).mp ha_list
    obtain ⟨term, hterm, hteval⟩ :=
      h _ ⟨chunk, hchunk, rfl⟩
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hterm
    obtain ⟨pos, rfl⟩ := hterm
    obtain ⟨r, hr⟩ := List.get_of_mem ha_chunk
    have hr' := (termOfChunkPos_eval_iff chunk pos x).mp hteval r
    refine ⟨pos r, fun i => ?_⟩
    rw [← hr]
    exact hr' i
  · rintro h _ ⟨chunk, _, rfl⟩
    have hchoice : ∀ r : Fin chunk.length, ∃ l : Fin d, ∀ i : Fin k, x (i, (chunk.get r) i, l) =
      true :=
      fun r => h (chunk.get r)
    let pos : Fin chunk.length → Fin d := fun r => Classical.choose (hchoice r)
    refine ⟨termOfChunkPos chunk pos, List.mem_map.mpr
      ⟨pos, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
    rw [termOfChunkPos_eval_iff]
    intro r i
    exact Classical.choose_spec (hchoice r) i

/-- **Section 5 Fan-in Trade-off Theorem:** For all `k, n, d` and `1 ≤ t`, `kIntUpperCircuit`
computes `kInt k n d` with:
1. Top fan-in equal to $\lceil n^k / t \rceil = (n^k + t - 1) / t$.
2. Every middle OR gate having fan-in at most `d ^ t` (and exact fan-in `d ^ t` if `t ∣ n ^ k`).
3. Every bottom AND gate having fan-in at most `k * t` (with all literals positive). -/
theorem kIntUpperCircuit_fanIns (k n d t : ℕ) (ht : 1 ≤ t) :
    let C := kIntUpperCircuit k n d t ht
    (∀ x, C.eval x = kInt k n d x) ∧
    C.topFanIn = (n ^ k + t - 1) / t ∧
    (∀ m ∈ C.middle, m.length ≤ d ^ t) ∧
    (t ∣ n ^ k → ∀ m ∈ C.middle, m.length = d ^ t) ∧
    C.HasBottomFanIn (k * t) ∧
    (∀ g ∈ C.bottom, ∀ l ∈ g, l.2 = true) := by
  classical
  have hlen : (Finset.univ : Finset (Fin k → Fin n)).toList.length = n ^ k := by
    simp [Finset.length_toList]
  refine ⟨kIntUpperCircuit_eval k n d t ht, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AndOrAndCircuit.topFanIn_eq]
    simp [kIntUpperCircuit, buildLayered_middle_length, chunkList_length_eq, hlen]
  · intro m hm
    dsimp only [kIntUpperCircuit] at hm
    obtain ⟨ts, hts, hmlen⟩ := buildLayered_middle_mem_length _ hm
    simp only [List.mem_map] at hts
    obtain ⟨chunk, hchunk, rfl⟩ := hts
    have hclen : chunk.length ≤ t := chunkList_mem_length_le t ht hchunk
    have hposlen : 1 ≤ chunk.length := chunkList_mem_pos_length t ht hchunk
    have hmlen' : m.length = (Finset.univ : Finset (Fin chunk.length → Fin d)).toList.length :=
      hmlen.trans (List.length_map _)
    rw [hmlen', Finset.length_toList]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [show chunk.length ≠ 0 by omega, show t ≠ 0 by omega]
    · exact Nat.pow_le_pow_right hd hclen
  · intro hdvd m hm
    dsimp only [kIntUpperCircuit] at hm
    obtain ⟨ts, hts, hmlen⟩ := buildLayered_middle_mem_length _ hm
    simp only [List.mem_map] at hts
    obtain ⟨chunk, hchunk, rfl⟩ := hts
    have hclen : chunk.length = t := chunkList_mem_length_eq_of_dvd t ht (hlen ▸ hdvd) hchunk
    have hmlen' : m.length = (Finset.univ : Finset (Fin chunk.length → Fin d)).toList.length :=
      hmlen.trans (List.length_map _)
    rw [hmlen', Finset.length_toList, hclen]
    simp
  · intro g hg
    dsimp only [kIntUpperCircuit] at hg
    rw [buildLayered_bottom_eq, List.mem_flatten] at hg
    obtain ⟨ts, hts, hgts⟩ := hg
    simp only [List.mem_map] at hts
    obtain ⟨chunk, hchunk, rfl⟩ := hts
    simp only [List.mem_map] at hgts
    obtain ⟨pos, -, rfl⟩ := hgts
    have hclen : chunk.length ≤ t := chunkList_mem_length_le t ht hchunk
    rw [termOfChunkPos_length, mul_comm k t]
    exact Nat.mul_le_mul_right k hclen
  · intro g hg l hl
    dsimp only [kIntUpperCircuit] at hg
    rw [buildLayered_bottom_eq, List.mem_flatten] at hg
    obtain ⟨ts, hts, hgts⟩ := hg
    simp only [List.mem_map] at hts
    obtain ⟨chunk, _, rfl⟩ := hts
    simp only [List.mem_map] at hgts
    obtain ⟨pos, -, rfl⟩ := hgts
    simp only [termOfChunkPos, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨r, -, i, -, rfl⟩ := hl
    rfl

/-- Dual $\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit computing `kOV k n d` with top
fan-in $\lceil n^k / t \rceil$, middle fan-in $\le d^t$, and bottom fan-in $\le k t$. -/
noncomputable def kOVUpperCircuit (k n d t : ℕ) (ht : 1 ≤ t) :
    OrAndOrCircuit (KOVVar k n d) :=
  andOrAndNegate (kIntUpperCircuit k n d t ht)

/-- **Equations (1)–(3) and General $k$-OV Upper Bound:** `kOVUpperCircuit k n d t` computes
`kOV k n d` with top fan-in `(n ^ k + t - 1) / t`, middle fan-in `≤ d ^ t` (`= d ^ t` if
`t ∣ n ^ k`), and bottom fan-in `≤ k * t`. In particular, at `t = 1` it gives top fan-in `n ^ k`,
middle fan-in `d`, and bottom fan-in `k` (Equation (3)). -/
theorem kOVUpperCircuit_fanIns (k n d t : ℕ) (ht : 1 ≤ t) :
    let C := kOVUpperCircuit k n d t ht
    (∀ x, C.eval x = kOV k n d x) ∧
    C.topFanIn = (n ^ k + t - 1) / t ∧
    (∀ m ∈ C.middle, m.length ≤ d ^ t) ∧
    (t ∣ n ^ k → ∀ m ∈ C.middle, m.length = d ^ t) ∧
    C.HasBottomFanIn (k * t) := by
  obtain ⟨heval, htop, hmid_le, hmid_eq, hbot, -⟩ := kIntUpperCircuit_fanIns k n d t ht
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_⟩
  · simp [kOVUpperCircuit, eval_andOrAndNegate, heval x, kOV_eq_not_kInt]
  · change (andOrAndNegate (kIntUpperCircuit k n d t ht)).topFanIn = _
    rw [andOrAndNegate_topFanIn]
    exact htop
  · intro m hm
    change m ∈ (andOrAndNegate (kIntUpperCircuit k n d t ht)).middle at hm
    rw [andOrAndNegate_middle] at hm
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    exact (List.length_map _).trans_le (hmid_le m₀ hm₀)
  · intro hdvd m hm
    change m ∈ (andOrAndNegate (kIntUpperCircuit k n d t ht)).middle at hm
    rw [andOrAndNegate_middle] at hm
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    exact (List.length_map _).trans (hmid_eq hdvd m₀ hm₀)
  · intro c hc
    change c ∈ (andOrAndNegate (kIntUpperCircuit k n d t ht)).bottom at hc
    rw [andOrAndNegate_bottom] at hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    simpa using hbot g hg

/-- **Specialization at $t = 1$ (Equations (1)–(3)):** Explicit $\mathrm{OR} \circ \mathrm{AND}
\circ \mathrm{OR}$ circuit for $k\text{-}\mathrm{OV}_{n,d}$ with top fan-in $n^k$, every middle
gate of fan-in $d$, and bottom fan-in at most $k$. -/
theorem kOVUpperCircuit_eq3 (k n d : ℕ) :
    let C := kOVUpperCircuit k n d 1 le_rfl
    (∀ x, C.eval x = kOV k n d x) ∧
    C.topFanIn = n ^ k ∧
    (∀ m ∈ C.middle, m.length = d) ∧
    C.HasBottomFanIn k := by
  obtain ⟨heval, htop, _, hmid_eq, hbot⟩ := kOVUpperCircuit_fanIns k n d 1 le_rfl
  exact ⟨heval, by simpa using htop, fun m hm => by simpa using hmid_eq (one_dvd _) m hm,
    by simpa using hbot⟩

end UpperBoundConstruction

/-! ### Joint Non-Vacuity Witnesses on Intended Domains -/

section Witnesses

/-- Joint non-vacuity witness for Theorem 1 (lower bound) and Equation (3) (upper bound) on
`k = 2, n = 2, d = 2, t = 2`: `C := kOVUpperCircuit 2 2 2 1` computes `kOV 2 2 2` with
`HasBottomFanIn 2`, `topFanIn = 4`, and satisfies both `2 * 2^2 ≤ C.topFanIn * 2^2` (`8 ≤ 16`)
and `C.topFanIn = 2^2`. -/
theorem witness_lower_upper_kOV :
    let C := kOVUpperCircuit 2 2 2 1 le_rfl
    (∀ x, C.eval x = kOV 2 2 2 x) ∧
    C.HasBottomFanIn 2 ∧
    C.topFanIn = 4 ∧
    2 * 2 ^ 2 ≤ C.topFanIn * 2 ^ 2 := by
  obtain ⟨heval, htop, -, hbot⟩ := kOVUpperCircuit_eq3 2 2 2
  have hlb := orAndOr_kOV_lowerBound (k := 2) (n := 2) (d := 2) (t := 2)
    le_rfl le_rfl _ hbot.hasBottomNegFanIn heval
  exact ⟨heval, hbot, by simpa using htop, hlb⟩

/-- Non-vacuity witness for Theorem 3 (`2^n ≤ C.size` when `d ≥ 2 * n^2`) at `n = 1, d = 2`:
`(kOVUpperCircuit 2 1 2 1 le_rfl).negate` is an `AndOrAndCircuit` computing `kInt 2 1 2` with
`2^1 ≤ C.size`. -/
theorem witness_exp_lower_twoOV :
    let C := (kOVUpperCircuit 2 1 2 1 le_rfl).negate
    (∀ x, C.eval x = kInt 2 1 2 x) ∧
    2 ^ 1 ≤ C.size := by
  obtain ⟨heval, htop, -, -⟩ := kOVUpperCircuit_eq3 2 1 2
  refine ⟨fun x => ?_, ?_⟩
  · simp [OrAndOrCircuit.eval_negate, heval x, kOV_eq_not_kInt]
  · rw [OrAndOrCircuit.negate_size]
    have h1 : 1 + (kOVUpperCircuit 2 1 2 1 le_rfl).topFanIn ≤
        (kOVUpperCircuit 2 1 2 1 le_rfl).size :=
      OrAndOrCircuit.one_add_topFanIn_le_size _
    omega

end Witnesses

end Papers.lipics_stacs_2024_25
