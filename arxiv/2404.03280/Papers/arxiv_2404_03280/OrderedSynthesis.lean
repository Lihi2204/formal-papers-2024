module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Faster and shorter synthesis of Hamiltonian simulation circuits", arXiv:2404.03280,
   https://arxiv.org/abs/2404.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03280.DepthSynthesis

/-!
# OrderedSynthesis (Algorithm 3): Order-Preserving Pauli Network Synthesis

This module formalizes Section 5 (`Ordered Pauli network synthesis`, Algorithm 3,
`main.tex:439-467`) of Timothée Goubault de Brugière and Simon Martiel,
*Faster and shorter synthesis of Hamiltonian simulation circuits* (`arXiv:2404.03280`), together
with end-to-end Hamiltonian simulation circuit synthesis theorems combining Algorithm 3 with
Section 2.2 (`orderedPauliNetwork_synthesizes_rotations`).

## Main definitions

* `Papers.arxiv_2404_03280.dagEdge`: directed edges `(i, j)` of the Pauli commutation DAG
  (`i < j ∧ symplecticForm (ps.get i) (ps.get j) = true`, `main.tex:442`).
* `Papers.arxiv_2404_03280.frontLayer`: vertices of the remaining DAG with no incoming
  anti-commuting edges (`main.tex:445`).
* `Papers.arxiv_2404_03280.orderedCountSynthesisSteps` / `orderedCountSynthesisNoS`: Algorithm 3
  using Algorithm 1 (`CountSynthesis`) as `SingleStep`.
* `Papers.arxiv_2404_03280.orderedDepthSynthesisLayersWithAux` / `orderedDepthSynthesisNoS`:
  Algorithm 3 using Algorithm 2 (`DepthSynthesis`) as `SingleStep`.

## Main results

* `Papers.arxiv_2404_03280.dagEdge_acyclic` and `dagEdge_clifford_invariant`: acyclicity and
  Clifford invariance of the Pauli commutation DAG (`main.tex:442`).
* `Papers.arxiv_2404_03280.dagBuildWork_le`: `O(n m²)` DAG construction cost (`main.tex:443`).
* `Papers.arxiv_2404_03280.frontLayer_nonempty` and `frontLayer_pairwise_commute`: every
  non-empty remaining DAG has a non-empty, pairwise-commuting front layer (`main.tex:445`).
* `Papers.arxiv_2404_03280.orderedCountSynthesisNoS_isOrderedPauliNetwork` and
  `orderedCountSynthesisNoS_cnotCount_le`: correctness (`main.tex:454`) and exact CNOT bound
  `≤ (n - 1) * ps.length`.
* `Papers.arxiv_2404_03280.orderedDepthSynthesisNoS_isOrderedPauliNetwork`: unconditional
  termination and correctness for the depth-oriented ordered variant.
* `Papers.arxiv_2404_03280.orderedCountSynthesisNoS_synthesizes_hamiltonian` and
  `orderedDepthSynthesisNoS_synthesizes_hamiltonian`: end-to-end unitary synthesis of arbitrary
  ordered Pauli rotation products `∏ R_{P_i}(θ_i)`.
* `Papers.arxiv_2404_03280.orderedSynthesis_witness_n3`: non-degenerate 3-qubit witness with
  non-commuting operators forming a length-2 directed path in the Pauli DAG.
-/

public section

namespace Papers.arxiv_2404_03280

open Matrix Finset Cslib.Quantum

/-! ### Pauli commutation DAG and front layer (`main.tex:442-446`) -/

/-- Directed edge `(i, j)` of the **Pauli commutation DAG** `D = (V, E)` (`main.tex:442`):
`(P_i, P_j) ∈ E` iff `i < j` and `[P_i, P_j] ≠ 0`. -/
def dagEdge {n : ℕ} (ps : List (PauliVec n)) (i j : Fin ps.length) : Prop :=
  i < j ∧ PauliVec.symplecticForm (ps.get i) (ps.get j) = true

/-- **Acyclicity of the Pauli DAG**: every directed path of length `≥ 2` has strictly increasing
indices, so no non-empty directed cycle exists. -/
theorem dagEdge_acyclic {n : ℕ} (ps : List (PauliVec n)) :
    ∀ (path : List (Fin ps.length)),
      path.length ≥ 2 →
      path.IsChain (dagEdge ps) →
      path.head? ≠ path.getLast? := by
  intro path hlen hchain
  have hlt : ∀ (l : List (Fin ps.length)) (a : Fin ps.length),
      (a :: l).IsChain (dagEdge ps) → l ≠ [] → a < (a :: l).getLast (List.cons_ne_nil a l) := by
    intro l
    induction l with
    | nil => intro a _ hne; exact absurd rfl hne
    | cons x xs ih =>
      intro a hc _
      cases xs with
      | nil =>
        have h1 := List.isChain_cons_cons.mp hc
        simpa using h1.1.1
      | cons y ys =>
        have h1 := List.isChain_cons_cons.mp hc
        have h2 := ih x h1.2 (List.cons_ne_nil y ys)
        exact lt_trans h1.1.1 (by simpa using h2)
  cases path with
  | nil => simp at hlen
  | cons a tl =>
    cases tl with
    | nil => simp at hlen
    | cons b bs =>
      have ha_lt := hlt (b :: bs) a hchain (List.cons_ne_nil b bs)
      intro heq
      rw [List.head?_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a (b :: bs))] at heq
      injection heq with hval
      exact absurd hval (ne_of_lt ha_lt)

/-- **Clifford invariance of `symplecticForm` under `applyChunkSteps`**: conjugating Pauli
vectors by any sequence of chunk steps preserves all commutation / anti-commutation relations. -/
theorem symplecticForm_applyChunkSteps {n : ℕ} (steps : List (ChunkStep n)) (v w : PauliVec n) :
    PauliVec.symplecticForm (applyChunkSteps steps v) (applyChunkSteps steps w) =
      PauliVec.symplecticForm v w := by
  obtain ⟨s₁, hs₁, h₁⟩ := chunkStepsToCircuit_conj_pauliPlusMatrix steps v
  obtain ⟨s₂, hs₂, h₂⟩ := chunkStepsToCircuit_conj_pauliPlusMatrix steps w
  exact symplecticForm_conj_invariant (Circuit.matrix (chunkStepsToCircuit steps)) hs₁ hs₂ h₁ h₂

theorem symplecticForm_chunkStep {n : ℕ} (s : ChunkStep n) (v w : PauliVec n) :
    PauliVec.symplecticForm (s.applyVec v) (s.applyVec w) = PauliVec.symplecticForm v w := by
  simpa [applyChunkSteps_singleton] using symplecticForm_applyChunkSteps [s] v w

/-- **Clifford invariance of the Pauli DAG**: conjugating `ps` by any chunk sequence preserves
the exact edge relation `dagEdge`. -/
theorem dagEdge_clifford_invariant {n : ℕ} (ps : List (PauliVec n)) (steps : List (ChunkStep n))
    (i j : Fin ps.length) :
    dagEdge (ps.map (applyChunkSteps steps))
      ⟨i.1, by simp [i.2]⟩ ⟨j.1, by simp [j.2]⟩ ↔ dagEdge ps i j := by
  simp only [dagEdge, List.get_eq_getElem, List.getElem_map, symplecticForm_applyChunkSteps,
    Fin.lt_def]

/-- Pairwise symplectic comparison cost to construct the Pauli DAG on `m` operators over `n`
qubits (`main.tex:443`). -/
@[expose] def dagBuildWork (n m : ℕ) : ℕ :=
  (m * (m - 1) / 2) * n

/-- **DAG construction complexity bound (`main.tex:443`)**: `O(n m²)`. -/
theorem dagBuildWork_le (n m : ℕ) : dagBuildWork n m ≤ n * m ^ 2 := by
  have h1 : m * (m - 1) / 2 ≤ m * m := by
    calc m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ 2
      _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
  calc dagBuildWork n m = (m * (m - 1) / 2) * n := rfl
    _ ≤ (m * m) * n := Nat.mul_le_mul_right n h1
    _ = n * m ^ 2 := by rw [sq, Nat.mul_comm]

/-! ### Active indexed vertices, front layer, and front-layer popping -/

/-- Whether an indexed operator `x = (idx, v)` has no incoming anti-commuting edge from any
remaining vertex `y ∈ rem`. -/
@[expose] def isFrontVertex {n m : ℕ} (rem : List (Fin m × PauliVec n))
    (x : Fin m × PauliVec n) : Bool :=
  rem.all fun y => !(decide (y.1 < x.1) && PauliVec.symplecticForm y.2 x.2)

/-- The **front layer** of the remaining Pauli DAG (`main.tex:445`): all active vertices with
in-degree `0`. -/
@[expose] def frontLayer {n m : ℕ} (rem : List (Fin m × PauliVec n)) :
    List (Fin m × PauliVec n) :=
  rem.filter (isFrontVertex rem)

theorem mem_frontLayer_iff {n m : ℕ} {rem : List (Fin m × PauliVec n)}
    {x : Fin m × PauliVec n} :
    x ∈ frontLayer rem ↔
      x ∈ rem ∧ ∀ y ∈ rem, y.1 < x.1 → PauliVec.symplecticForm y.2 x.2 = false := by
  simp only [frontLayer, List.mem_filter, isFrontVertex, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun y hy hlt => ?_⟩
    rcases hall y hy with hnot | hfalse
    · exact absurd hlt hnot
    · exact hfalse
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun y hy => ?_⟩
    by_cases hlt : y.1 < x.1
    · exact Or.inr (hall y hy hlt)
    · exact Or.inl hlt

/-- **Front layer non-emptiness**: every non-empty remaining DAG has a non-empty front layer
(the vertex of minimum index always lies in `frontLayer rem`). -/
theorem frontLayer_nonempty {n m : ℕ} {rem : List (Fin m × PauliVec n)} (hne : rem ≠ []) :
    frontLayer rem ≠ [] := by
  have hex : ∃ x ∈ rem, ∀ y ∈ rem, x.1 ≤ y.1 := by
    induction rem with
    | nil => exact absurd rfl hne
    | cons a rest ih =>
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self, fun y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact le_rfl⟩
      | cons b bs =>
        obtain ⟨x, hx, hxmin⟩ := ih (List.cons_ne_nil b bs)
        by_cases hax : a.1 ≤ x.1
        · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact le_trans hax (hxmin y hy')
        · refine ⟨x, List.mem_cons_of_mem a hx, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_of_lt (lt_of_not_ge hax)
          · exact hxmin y hy'
  obtain ⟨x, hx, hxmin⟩ := hex
  have hx_front : x ∈ frontLayer rem :=
    mem_frontLayer_iff.mpr ⟨hx, fun y hy hlt => absurd hlt (not_lt_of_ge (hxmin y hy))⟩
  intro hnil
  rw [hnil] at hx_front
  simp at hx_front

private theorem mem_of_fst_eq_of_pairwise {n m : ℕ} {rem : List (Fin m × PauliVec n)}
    (huniq : rem.Pairwise fun a b => a.1 ≠ b.1) {x y : Fin m × PauliVec n}
    (hx : x ∈ rem) (hy : y ∈ rem) (hfst : x.1 = y.1) : x = y := by
  induction rem with
  | nil => simp at hx
  | cons a rest ih =>
    have hcons := List.pairwise_cons.mp huniq
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd hfst (hcons.1 y hy')
    · exact absurd hfst.symm (hcons.1 x hx')
    · exact ih hcons.2 hx' hy'

/-- **Front layer pairwise commutativity (`main.tex:445`)**: when vertices have distinct indices
(as in any DAG subset), all operators in the front layer pairwise commute. -/
theorem frontLayer_pairwise_commute {n m : ℕ} {rem : List (Fin m × PauliVec n)}
    (huniq : rem.Pairwise fun a b => a.1 ≠ b.1)
    {x y : Fin m × PauliVec n} (hx : x ∈ frontLayer rem) (hy : y ∈ frontLayer rem) :
    PauliVec.symplecticForm x.2 y.2 = false ∧
      Commute (pauliPlusMatrix x.2) (pauliPlusMatrix y.2) := by
  obtain ⟨hx_rem, hx_in⟩ := mem_frontLayer_iff.mp hx
  obtain ⟨hy_rem, hy_in⟩ := mem_frontLayer_iff.mp hy
  have hsymp : PauliVec.symplecticForm x.2 y.2 = false := by
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · exact hy_in x hx_rem hlt
    · rw [mem_of_fst_eq_of_pairwise huniq hx_rem hy_rem heq]
      exact PauliVec.symplecticForm_self y.2
    · rw [PauliVec.symplecticForm_comm]
      exact hx_in y hy_rem hgt
  exact ⟨hsymp, (commute_pauliPlusMatrix_iff x.2 y.2).mpr hsymp⟩

/-- Applying any chunk sequence commutes with taking the front layer (by Clifford invariance of
`symplecticForm`). -/
theorem frontLayer_map_applyChunkSteps {n m : ℕ} (steps : List (ChunkStep n))
    (rem : List (Fin m × PauliVec n)) :
    frontLayer (rem.map fun x => (x.1, applyChunkSteps steps x.2)) =
      (frontLayer rem).map fun x => (x.1, applyChunkSteps steps x.2) := by
  have his : ∀ x : Fin m × PauliVec n,
      isFrontVertex (rem.map fun y => (y.1, applyChunkSteps steps y.2))
        (x.1, applyChunkSteps steps x.2) = isFrontVertex rem x := by
    intro x
    simp only [isFrontVertex, List.all_map, Function.comp_def, symplecticForm_applyChunkSteps]
  simp only [frontLayer, List.filter_map]
  congr 2
  funext x
  exact his x

theorem frontLayer_map_chunkStep {n m : ℕ} (s : ChunkStep n) (rem : List (Fin m × PauliVec n)) :
    frontLayer (rem.map fun x => (x.1, s.applyVec x.2)) =
      (frontLayer rem).map fun x => (x.1, s.applyVec x.2) := by
  simpa [applyChunkSteps_singleton] using frontLayer_map_applyChunkSteps [s] rem

/-- Remove all front-layer vertices that already have support size `≤ 1` (one pass). -/
@[expose] def popFrontOnce {n m : ℕ} (rem : List (Fin m × PauliVec n)) :
    List (Fin m × PauliVec n) :=
  rem.filter fun x => !(isFrontVertex rem x && decide (x.2.supportSize ≤ 1))

/-- Iteratively pop all front-layer vertices of support size `≤ 1` until either `rem` is empty or
every vertex in `frontLayer rem` has support size `≥ 2`. -/
@[expose] def dropFrontSupportOne {n m : ℕ} (rem : List (Fin m × PauliVec n)) :
    List (Fin m × PauliVec n) :=
  let rem' := popFrontOnce rem
  if rem'.length < rem.length then
    dropFrontSupportOne rem'
  else
    rem
termination_by rem.length

theorem dropFrontSupportOne_length_le {n m : ℕ} (rem : List (Fin m × PauliVec n)) :
    (dropFrontSupportOne rem).length ≤ rem.length := by
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind k ih =>
    rw [dropFrontSupportOne]
    split_ifs with hlt
    · exact le_trans (ih _ (hn ▸ hlt) _ rfl) (le_of_lt (hn ▸ hlt))
    · exact le_of_eq hn

theorem dropFrontSupportOne_subset {n m : ℕ} {rem : List (Fin m × PauliVec n)}
    {x : Fin m × PauliVec n} (hx : x ∈ dropFrontSupportOne rem) : x ∈ rem := by
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind k ih =>
    rw [dropFrontSupportOne] at hx
    split_ifs at hx with hlt
    · exact List.mem_of_mem_filter (ih _ (hn ▸ hlt) hx rfl)
    · exact hx

/-- Every vertex remaining in the front layer after `dropFrontSupportOne` has support size `≥ 2`. -/
theorem dropFrontSupportOne_front_ge_two {n m : ℕ} (rem : List (Fin m × PauliVec n))
    {x : Fin m × PauliVec n} (hx : x ∈ frontLayer (dropFrontSupportOne rem)) :
    2 ≤ x.2.supportSize := by
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind k ih =>
    rw [dropFrontSupportOne] at hx
    split_ifs at hx with hlt
    · exact ih _ (hn ▸ hlt) (popFrontOnce rem) hx rfl
    · by_contra hlt2
      have hle1 : x.2.supportSize ≤ 1 := by omega
      have hxf : x ∈ rem ∧ isFrontVertex rem x = true := by
        simpa [frontLayer, List.mem_filter] using hx
      have hnot_mem : x ∉ popFrontOnce rem := by
        simp [popFrontOnce, hxf.2, hle1]
      have hlen_lt : (popFrontOnce rem).length < rem.length := by
        have hsub : ∀ (l : List (Fin m × PauliVec n)) (p : Fin m × PauliVec n → Bool),
            (∃ a ∈ l, p a = false) → (l.filter p).length < l.length := by
          intro l p ⟨a, ha, hpa⟩
          induction l with
          | nil => simp at ha
          | cons b bs ihb =>
            simp only [List.filter_cons, List.length_cons]
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
              exact Nat.lt_succ_of_le (List.length_filter_le p bs)
            · split_ifs
              · simp only [List.length_cons]
                exact Nat.succ_lt_succ (ihb ha')
              · exact Nat.lt_succ_of_le (List.length_filter_le p bs)
        exact hsub rem _ ⟨x, hxf.1, by simp [hxf.2, hle1]⟩
      exact hlt hlen_lt

/-- Every vertex dropped by `dropFrontSupportOne` has support size `≤ 1` and has NO remaining
anti-commuting predecessor in `dropFrontSupportOne rem`. -/
theorem dropFrontSupportOne_popped_spec {n m : ℕ} (rem : List (Fin m × PauliVec n))
    {x : Fin m × PauliVec n} (hx : x ∈ rem) (hnot : x ∉ dropFrontSupportOne rem) :
    x.2.supportSize ≤ 1 ∧
      ∀ y ∈ dropFrontSupportOne rem, y.1 < x.1 → PauliVec.symplecticForm y.2 x.2 = false := by
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind k ih =>
    rw [dropFrontSupportOne] at hnot ⊢
    split_ifs at hnot ⊢ with hlt
    · by_cases hx' : x ∈ popFrontOnce rem
      · exact ih _ (hn ▸ hlt) (popFrontOnce rem) hx' hnot rfl
      · simp only [popFrontOnce, List.mem_filter, hx, true_and, Bool.not_eq_true',
          Bool.and_eq_false_iff, not_or, Bool.not_eq_false, decide_eq_true_eq] at hx'
        refine ⟨hx'.2, fun y hy hylt => ?_⟩
        have hy_rem : y ∈ rem := List.mem_of_mem_filter (dropFrontSupportOne_subset hy)
        have hx_front : x ∈ frontLayer rem := by
          simp [frontLayer, hx, hx'.1]
        exact (mem_frontLayer_iff.mp hx_front).2 y hy_rem hylt
    · exact absurd hx hnot

/-- Initial indexed list `[(0, ps[0]), …, (m-1, ps[m-1])]`. -/
@[expose] def initIndexed {n : ℕ} (ps : List (PauliVec n)) :
    List (Fin ps.length × PauliVec n) :=
  (List.finRange ps.length).map fun i => (i, ps.get i)

/-! ### Unified `IsOrderedPauliNetwork` lifting theorem -/

/-- Lifting indexed step-prefix witnesses to `IsOrderedPauliNetwork` for both `{CNOT, H, √X, S}`
and strictly `{CNOT, H, √X}` circuits. -/
theorem chunkSteps_isOrderedPauliNetwork_of_prefixes {n : ℕ} (steps : List (ChunkStep n))
    (ps : List (PauliVec n)) (pos : Fin ps.length → ℕ)
    (hred : ∀ i : Fin ps.length,
      (applyChunkSteps (steps.take (pos i)) (ps.get i)).supportSize = 1)
    (hord : ∀ i j : Fin ps.length, i < j →
      PauliVec.symplecticForm (ps.get i) (ps.get j) = true → pos i ≤ pos j) :
    IsOrderedPauliNetwork (chunkStepsToCircuit steps) ps ∧
      IsOrderedPauliNetwork (chunkStepsToCircuitNoS steps) ps := by
  have htake_eq : ∀ (emit : List (ChunkStep n) → Circuit n),
      (∀ s₁ s₂, emit (s₁ ++ s₂) = emit s₁ ++ emit s₂) →
      ∀ (k : ℕ), (emit steps).take (emit (steps.take k)).length = emit (steps.take k) := by
    intro emit happ k
    have hsplit : steps = steps.take k ++ steps.drop k := (List.take_append_drop k steps).symm
    conv_lhs => arg 2; rw [hsplit, happ]
    rw [List.take_left]
  have htake_le : ∀ (emit : List (ChunkStep n) → Circuit n),
      (∀ s₁ s₂, emit (s₁ ++ s₂) = emit s₁ ++ emit s₂) →
      ∀ (k : ℕ), (emit (steps.take k)).length ≤ (emit steps).length := by
    intro emit happ k
    have hsplit : steps = steps.take k ++ steps.drop k := (List.take_append_drop k steps).symm
    conv_rhs => rw [hsplit, happ, List.length_append]
    omega
  have htake_mono : ∀ (emit : List (ChunkStep n) → Circuit n),
      (∀ s₁ s₂, emit (s₁ ++ s₂) = emit s₁ ++ emit s₂) →
      ∀ (a b : ℕ), a ≤ b → (emit (steps.take a)).length ≤ (emit (steps.take b)).length := by
    intro emit happ a b hab
    have hpref : steps.take a <+: steps.take b := by
      have h1 : (steps.take b).take a = steps.take a := by
        rw [List.take_take, Nat.min_eq_left hab]
      rw [← h1]
      exact List.take_prefix a (steps.take b)
    obtain ⟨tail, htail⟩ := hpref
    rw [← htail, happ, List.length_append]
    omega
  constructor
  · rw [isOrderedPauliNetwork_iff]
    refine ⟨chunkStepsToCircuit_isCliffordCircuit steps,
      fun i => (chunkStepsToCircuit (steps.take (pos i))).length, fun i => ?_, fun i j hij hsymp =>
        htake_mono chunkStepsToCircuit chunkStepsToCircuit_append (pos i) (pos j)
          (hord i j hij hsymp)⟩
    refine ⟨htake_le chunkStepsToCircuit chunkStepsToCircuit_append (pos i), ?_⟩
    rw [htake_eq chunkStepsToCircuit chunkStepsToCircuit_append (pos i)]
    obtain ⟨s, hs, hconj⟩ :=
      chunkStepsToCircuit_conj_pauliPlusMatrix (steps.take (pos i)) (ps.get i)
    rw [hasSupportSizeOne_iff]
    exact ⟨applyChunkSteps (steps.take (pos i)) (ps.get i), s, hs, hconj, hred i⟩
  · rw [isOrderedPauliNetwork_iff]
    refine ⟨(chunkStepsToCircuitNoS_isElementaryCircuit steps).isCliffordCircuit,
      fun i => (chunkStepsToCircuitNoS (steps.take (pos i))).length, fun i => ?_,
      fun i j hij hsymp =>
        htake_mono chunkStepsToCircuitNoS chunkStepsToCircuitNoS_append (pos i) (pos j)
          (hord i j hij hsymp)⟩
    refine ⟨htake_le chunkStepsToCircuitNoS chunkStepsToCircuitNoS_append (pos i), ?_⟩
    rw [htake_eq chunkStepsToCircuitNoS chunkStepsToCircuitNoS_append (pos i)]
    obtain ⟨s, hs, hconj⟩ :=
      chunkStepsToCircuitNoS_conj_pauliPlusMatrix (steps.take (pos i)) (ps.get i)
    rw [hasSupportSizeOne_iff]
    exact ⟨applyChunkSteps (steps.take (pos i)) (ps.get i), s, hs, hconj, hred i⟩

/-! ### Algorithm 3 (Count variant): `orderedCountSynthesis` (`main.tex:447-466`) -/

/-- Exact termination and CNOT-count potential for `orderedCountSynthesis`:
`(n - 1) * (rem.length - 1) + (minSupportSize (frontLayer rem) - 1)`. -/
@[expose] def orderedCountPotential {n m : ℕ} (rem : List (Fin m × PauliVec n)) : ℕ :=
  match rem with
  | [] => 0
  | _ => (n - 1) * (rem.length - 1) + (minSupportSize ((frontLayer rem).map Prod.snd) - 1)

theorem orderedCountPotential_le_mul {n m : ℕ} (rem : List (Fin m × PauliVec n)) :
    orderedCountPotential rem ≤ (n - 1) * rem.length := by
  cases rem with
  | nil => simp [orderedCountPotential]
  | cons x rest =>
    simp only [orderedCountPotential, List.length_cons, Nat.add_sub_cancel]
    have hmin : minSupportSize ((frontLayer (x :: rest)).map Prod.snd) ≤ n :=
      minSupportSize_le_n _
    have h1 : minSupportSize ((frontLayer (x :: rest)).map Prod.snd) - 1 ≤ n - 1 :=
      Nat.sub_le_sub_right hmin 1
    calc (n - 1) * rest.length + (minSupportSize ((frontLayer (x :: rest)).map Prod.snd) - 1)
        ≤ (n - 1) * rest.length + (n - 1) := Nat.add_le_add_left h1 _
      _ = (n - 1) * (rest.length + 1) := by rw [Nat.mul_succ]

private theorem orderedCountPotential_step_lt {n m : ℕ} (rem : List (Fin m × PauliVec n))
    {v : PauliVec n} {rest : List (PauliVec n)}
    (heq : sortByKey (·.supportSize) ((frontLayer (dropFrontSupportOne rem)).map Prod.snd) =
      v :: rest) :
    let rem1 := dropFrontSupportOne rem
    let hv : 2 ≤ v.supportSize := by
      have hv_mem : v ∈ (frontLayer rem1).map Prod.snd :=
        (sortByKey_perm _ _).mem_iff.mp (heq ▸ List.mem_cons_self)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv_mem
      exact dropFrontSupportOne_front_ge_two rem hx
    let s := pickCountStep v rest hv
    orderedCountPotential (rem1.map fun x => (x.1, s.applyVec x.2)) <
      orderedCountPotential rem := by
  intro rem1 hv s
  have hrem1_ne : rem1 ≠ [] := by
    intro hnil
    have hlen := (sortByKey_perm (fun x : PauliVec n => x.supportSize)
      ((frontLayer rem1).map Prod.snd)).length_eq
    rw [heq, hnil] at hlen
    simp [frontLayer] at hlen
  have hrem_ne : rem ≠ [] := by
    intro hnil
    have hle := dropFrontSupportOne_length_le rem
    rw [hnil] at hle
    exact hrem1_ne (List.eq_nil_of_length_eq_zero (by
      dsimp only [rem1]; rw [hnil]; exact Nat.eq_zero_of_le_zero hle))
  have hfront_map : (frontLayer (rem1.map fun x => (x.1, s.applyVec x.2))).map Prod.snd =
      ((frontLayer rem1).map Prod.snd).map s.applyVec := by
    rw [frontLayer_map_chunkStep, List.map_map, List.map_map]
    rfl
  have hsort_perm : (v :: rest).Perm ((frontLayer rem1).map Prod.snd) :=
    heq ▸ sortByKey_perm (fun x : PauliVec n => x.supportSize) _
  have hsort_pw : (v :: rest).Pairwise (fun a b => a.supportSize ≤ b.supportSize) :=
    heq ▸ sortByKey_pairwise (fun x : PauliVec n => x.supportSize) _
  have hmin_eq : minSupportSize ((frontLayer rem1).map Prod.snd) = v.supportSize := by
    rw [← minSupportSize_eq_of_perm hsort_perm, minSupportSize_eq_head_of_sorted hsort_pw]
  have hred : (s.applyVec v).supportSize + 1 = v.supportSize :=
    (pickCountStep_spec v rest hv).2.2.2.2
  have hv_front : v ∈ (frontLayer rem1).map Prod.snd := hsort_perm.mem_iff.mp List.mem_cons_self
  have hmin_next :
      minSupportSize ((frontLayer (rem1.map fun x => (x.1, s.applyVec x.2))).map Prod.snd) ≤
        (s.applyVec v).supportSize := by
    rw [hfront_map]
    exact minSupportSize_le_mem (List.mem_map_of_mem hv_front)
  have hlen_le : rem1.length ≤ rem.length := dropFrontSupportOne_length_le rem
  cases hrem1 : rem1 with
  | nil => exact absurd hrem1 hrem1_ne
  | cons a as =>
    cases hrem0 : rem with
    | nil => exact absurd hrem0 hrem_ne
    | cons b bs =>
      have hlen_le' : as.length ≤ bs.length := by
        rw [hrem1, hrem0] at hlen_le; simpa using hlen_le
      have hmap_eq : ((a.1, s.applyVec a.2) :: as.map fun x => (x.1, s.applyVec x.2)) =
          rem1.map fun x => (x.1, s.applyVec x.2) := by
        rw [hrem1, List.map_cons]
      have hpot1 : orderedCountPotential ((a :: as).map fun x => (x.1, s.applyVec x.2)) <
          orderedCountPotential (a :: as) := by
        simp only [orderedCountPotential, List.map_cons, List.length_cons, List.length_map,
          Nat.add_sub_cancel]
        rw [hmap_eq, ← hrem1, hmin_eq]
        omega
      rcases lt_or_eq_of_le hlen_le' with hlt_len | heq_len
      · simp only [orderedCountPotential, List.map_cons, List.length_cons, List.length_map,
          Nat.add_sub_cancel]
        rw [hmap_eq]
        have hmin_lt_n :
            minSupportSize
                ((frontLayer (rem1.map fun x => (x.1, s.applyVec x.2))).map Prod.snd) - 1 <
              n - 1 := by
          have : v.supportSize ≤ n := by
            calc v.supportSize ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := Fintype.card_fin n
          omega
        have hmul_le : (n - 1) * (as.length + 1) ≤ (n - 1) * bs.length :=
          Nat.mul_le_mul_left (n - 1) (by omega)
        calc (n - 1) * as.length +
              (minSupportSize
                ((frontLayer (rem1.map fun x => (x.1, s.applyVec x.2))).map Prod.snd) - 1)
            < (n - 1) * as.length + (n - 1) := Nat.add_lt_add_left hmin_lt_n _
          _ = (n - 1) * (as.length + 1) := by rw [Nat.mul_succ]
          _ ≤ (n - 1) * bs.length := hmul_le
          _ ≤ (n - 1) * bs.length +
                (minSupportSize ((frontLayer (b :: bs)).map Prod.snd) - 1) := Nat.le_add_right _ _
      · -- `rem1.length = rem.length`, so `dropFrontSupportOne rem = rem`.
        have hrem1_eq : a :: as = b :: bs := by
          have hstep : ∀ (r : List (Fin m × PauliVec n)),
              (dropFrontSupportOne r).length = r.length → dropFrontSupportOne r = r := by
            intro r hr
            rw [dropFrontSupportOne] at hr ⊢
            split_ifs at hr ⊢ with hlt
            · have := dropFrontSupportOne_length_le (popFrontOnce r); omega
            · rfl
          have hlen_eq : (dropFrontSupportOne rem).length = rem.length := by
            change rem1.length = rem.length
            rw [hrem1, hrem0]; simp [heq_len]
          have hdrop_eq : rem1 = rem := hstep rem hlen_eq
          rw [← hrem1, ← hrem0]
          exact hdrop_eq
        rw [← hrem1_eq]
        exact hpot1

/-- **Algorithm 3 (Count variant, `main.tex:449-464`)** on active indexed DAG `rem`. -/
def orderedCountSynthesisAux {n m : ℕ} (rem : List (Fin m × PauliVec n)) : List (ChunkStep n) :=
  let rem1 := dropFrontSupportOne rem
  match heq : sortByKey (·.supportSize) ((frontLayer rem1).map Prod.snd) with
  | [] => []
  | v :: rest =>
    let hv : 2 ≤ v.supportSize := by
      have hv_mem : v ∈ (frontLayer rem1).map Prod.snd :=
        (sortByKey_perm _ _).mem_iff.mp (heq ▸ List.mem_cons_self)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv_mem
      exact dropFrontSupportOne_front_ge_two rem hx
    let s := pickCountStep v rest hv
    s :: orderedCountSynthesisAux (rem1.map fun x => (x.1, s.applyVec x.2))
termination_by orderedCountPotential rem
decreasing_by exact orderedCountPotential_step_lt rem heq

/-- Computable step sequence emitted by Algorithm 3 (Count variant). -/
def orderedCountSynthesisSteps {n : ℕ} (ps : List (PauliVec n)) : List (ChunkStep n) :=
  orderedCountSynthesisAux (initIndexed ps)

/-- Algorithm 3 (Count variant) emitted as a `{CNOT, H, √X, S}` Clifford circuit. -/
noncomputable def orderedCountSynthesis {n : ℕ} (ps : List (PauliVec n)) : Circuit n :=
  chunkStepsToCircuit (orderedCountSynthesisSteps ps)

/-- Algorithm 3 (Count variant) emitted strictly as a `{CNOT, H, √X}` Clifford circuit
(`main.tex:454`). -/
noncomputable def orderedCountSynthesisNoS {n : ℕ} (ps : List (PauliVec n)) : Circuit n :=
  chunkStepsToCircuitNoS (orderedCountSynthesisSteps ps)

theorem orderedCountSynthesisNoS_isElementaryCircuit {n : ℕ} (ps : List (PauliVec n)) :
    IsElementaryCircuit (orderedCountSynthesisNoS ps) :=
  chunkStepsToCircuitNoS_isElementaryCircuit (orderedCountSynthesisSteps ps)

theorem orderedCountSynthesisAux_length_le {n m : ℕ} (rem : List (Fin m × PauliVec n)) :
    (orderedCountSynthesisAux rem).length ≤ orderedCountPotential rem := by
  induction hp : orderedCountPotential rem using Nat.strong_induction_on generalizing rem with
  | ind pot ih =>
    rw [orderedCountSynthesisAux]
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i v rest heq
      have hlt := orderedCountPotential_step_lt rem heq
      rw [hp] at hlt
      have hrec := ih _ hlt _ rfl
      simp only [List.length_cons]
      omega

/-- **Exact CNOT upper bound for Algorithm 3 (Count variant, `main.tex:466`)**:
at most `(n - 1) * m` CNOT gates (`O(nm)`). -/
theorem orderedCountSynthesisNoS_cnotCount_le {n : ℕ} (ps : List (PauliVec n)) :
    cnotCount (orderedCountSynthesisNoS ps) ≤ (n - 1) * ps.length := by
  rw [orderedCountSynthesisNoS, cnotCount_chunkStepsToCircuitNoS, orderedCountSynthesisSteps]
  calc (orderedCountSynthesisAux (initIndexed ps)).length
      ≤ orderedCountPotential (initIndexed ps) := orderedCountSynthesisAux_length_le _
    _ ≤ (n - 1) * (initIndexed ps).length := orderedCountPotential_le_mul _
    _ = (n - 1) * ps.length := by simp [initIndexed]

private theorem dropFrontSupportOne_pairwise {n m : ℕ} {rem : List (Fin m × PauliVec n)}
    (huniq : rem.Pairwise fun a b => a.1 ≠ b.1) :
    (dropFrontSupportOne rem).Pairwise fun a b => a.1 ≠ b.1 := by
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind k ih =>
    rw [dropFrontSupportOne]
    split_ifs with hlt
    · exact ih _ (hn ▸ hlt) (huniq.filter _) rfl
    · exact huniq

private theorem initIndexed_pairwise {n : ℕ} (ps : List (PauliVec n)) :
    (initIndexed ps).Pairwise fun a b => a.1 ≠ b.1 := by
  rw [initIndexed, List.pairwise_map]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlt : (List.finRange ps.length)[i].1 < (List.finRange ps.length)[j].1 := by
    simpa [List.getElem_finRange] using hij
  intro heq
  exact ne_of_lt hlt (congrArg Fin.val heq)

/-- Core order-preserving synthesis invariant for `orderedCountSynthesisAux`. -/
private theorem orderedCountSynthesisAux_spec {n m : ℕ} (rem : List (Fin m × PauliVec n))
    (huniq : rem.Pairwise fun a b => a.1 ≠ b.1)
    (hnonid : ∀ x ∈ rem, 1 ≤ x.2.supportSize) :
    ∃ pos : Fin m → ℕ,
      (∀ x ∈ rem, pos x.1 ≤ (orderedCountSynthesisAux rem).length ∧
        (applyChunkSteps ((orderedCountSynthesisAux rem).take (pos x.1)) x.2).supportSize = 1) ∧
      (∀ x ∈ rem, ∀ y ∈ rem, x.1 < y.1 →
        PauliVec.symplecticForm x.2 y.2 = true → pos x.1 ≤ pos y.1) := by
  induction hp : orderedCountPotential rem using Nat.strong_induction_on
      generalizing rem huniq hnonid with
  | ind pot ih =>
    let rem1 := dropFrontSupportOne rem
    have huniq1 : rem1.Pairwise fun a b => a.1 ≠ b.1 := dropFrontSupportOne_pairwise huniq
    have hnonid1 : ∀ x ∈ rem1, 1 ≤ x.2.supportSize :=
      fun x hx => hnonid x (dropFrontSupportOne_subset hx)
    rw [orderedCountSynthesisAux]
    dsimp only
    split
    · rename_i heq
      have hrem1_nil : rem1 = [] := by
        by_contra hne
        have hfl_ne := frontLayer_nonempty hne
        have hlen := (sortByKey_perm (·.supportSize) ((frontLayer rem1).map Prod.snd)).length_eq
        rw [heq, List.length_nil, List.length_map] at hlen
        exact hfl_ne (List.eq_nil_of_length_eq_zero hlen.symm)
      refine ⟨fun _ => 0, fun x hx => ⟨Nat.zero_le _, ?_⟩, fun _ _ _ _ _ _ => le_rfl⟩
      have hnot : x ∉ rem1 := by simp [hrem1_nil]
      have hle1 := (dropFrontSupportOne_popped_spec rem hx hnot).1
      have hge1 := hnonid x hx
      simp [applyChunkSteps_nil]; omega
    · rename_i v rest heq
      let hv : 2 ≤ v.supportSize := by
        have hv_mem : v ∈ (frontLayer rem1).map Prod.snd :=
          (sortByKey_perm _ _).mem_iff.mp (heq ▸ List.mem_cons_self)
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv_mem
        exact dropFrontSupportOne_front_ge_two rem hx
      let s := pickCountStep v rest hv
      let remNext := rem1.map fun x => (x.1, s.applyVec x.2)
      have hlt : orderedCountPotential remNext < pot := by
        rw [← hp]; exact orderedCountPotential_step_lt rem heq
      have huniq_next : remNext.Pairwise fun a b => a.1 ≠ b.1 := by
        rw [List.pairwise_map]; exact huniq1
      have hnonid_next : ∀ z ∈ remNext, 1 ≤ z.2.supportSize := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
        exact s.applyVec_supportSize_pos (hnonid1 u hu)
      obtain ⟨pos', hpos'_red, hpos'_ord⟩ := ih _ hlt remNext huniq_next hnonid_next rfl
      classical
      let inRem1 (idx : Fin m) : Prop := ∃ w : PauliVec n, (idx, w) ∈ rem1
      let pos (idx : Fin m) : ℕ := if inRem1 idx then pos' idx + 1 else 0
      have hin_iff : ∀ x ∈ rem, inRem1 x.1 ↔ x ∈ rem1 := by
        intro x hx
        constructor
        · rintro ⟨w, hw⟩
          have hw_rem : (x.1, w) ∈ rem := dropFrontSupportOne_subset hw
          have heq_xw : x = (x.1, w) := mem_of_fst_eq_of_pairwise huniq hx hw_rem rfl
          exact heq_xw ▸ hw
        · intro hx1; exact ⟨x.2, hx1⟩
      refine ⟨pos, fun x hx => ?_, fun x hx y hy hxy hsymp => ?_⟩
      · by_cases hx1 : x ∈ rem1
        · have hpos_x : pos x.1 = pos' x.1 + 1 := by simp [pos, (hin_iff x hx).mpr hx1]
          rw [hpos_x]
          have hx_next : (x.1, s.applyVec x.2) ∈ remNext :=
            List.mem_map.mpr ⟨x, hx1, rfl⟩
          obtain ⟨hle', hsupp'⟩ := hpos'_red (x.1, s.applyVec x.2) hx_next
          refine ⟨by dsimp only [remNext, rem1, s] at hle' ⊢; simp only [List.length_cons]; omega,
            ?_⟩
          simpa [List.take_succ_cons, applyChunkSteps_cons] using hsupp'
        · have hpos_x : pos x.1 = 0 := by simp [pos, mt (hin_iff x hx).mp hx1]
          rw [hpos_x]
          have hle1 := (dropFrontSupportOne_popped_spec rem hx hx1).1
          have hge1 := hnonid x hx
          exact ⟨Nat.zero_le _, by simp [applyChunkSteps_nil]; omega⟩
      · by_cases hx1 : x ∈ rem1
        · have hy1 : y ∈ rem1 := by
            by_contra hy_not
            have hfalse := (dropFrontSupportOne_popped_spec rem hy hy_not).2 x hx1 hxy
            rw [hfalse] at hsymp
            exact absurd hsymp (by decide)
          have hpx : pos x.1 = pos' x.1 + 1 := by simp [pos, (hin_iff x hx).mpr hx1]
          have hpy : pos y.1 = pos' y.1 + 1 := by simp [pos, (hin_iff y hy).mpr hy1]
          rw [hpx, hpy]
          have hx_next : (x.1, s.applyVec x.2) ∈ remNext := List.mem_map.mpr ⟨x, hx1, rfl⟩
          have hy_next : (y.1, s.applyVec y.2) ∈ remNext := List.mem_map.mpr ⟨y, hy1, rfl⟩
          have hsymp' : PauliVec.symplecticForm (s.applyVec x.2) (s.applyVec y.2) = true := by
            rw [symplecticForm_chunkStep]; exact hsymp
          have hord' := hpos'_ord _ hx_next _ hy_next hxy hsymp'
          dsimp only at hord'
          omega
        · have hpx : pos x.1 = 0 := by simp [pos, mt (hin_iff x hx).mp hx1]
          rw [hpx]
          exact Nat.zero_le _

/-- **Correctness of Algorithm 3 (Count variant, `main.tex:454`)**: produces a valid ordered
Pauli network on `{CNOT, H, √X, S}` and strictly on `{CNOT, H, √X}`. -/
theorem orderedCountSynthesis_isOrderedPauliNetwork {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsOrderedPauliNetwork (orderedCountSynthesis ps) ps ∧
      IsOrderedPauliNetwork (orderedCountSynthesisNoS ps) ps := by
  have hnonid_init : ∀ x ∈ initIndexed ps, 1 ≤ x.2.supportSize := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hnonid (ps.get i) (List.get_mem ps i)
  obtain ⟨pos, hred, hord⟩ :=
    orderedCountSynthesisAux_spec (initIndexed ps) (initIndexed_pairwise ps) hnonid_init
  refine chunkSteps_isOrderedPauliNetwork_of_prefixes (orderedCountSynthesisSteps ps) ps pos
    (fun i => (hred (i, ps.get i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).2)
    (fun i j hij hsymp => hord
      (i, ps.get i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      (j, ps.get j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) hij hsymp)

theorem orderedCountSynthesisNoS_isOrderedPauliNetwork {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsOrderedPauliNetwork (orderedCountSynthesisNoS ps) ps :=
  (orderedCountSynthesis_isOrderedPauliNetwork ps hnonid).2

/-! ### Algorithm 3 (Depth variant): `orderedDepthSynthesis` (`main.tex:447-466`) -/

/-- Lexicographic termination measure for `orderedDepthSynthesis`:
`(rem.length, depthMeasure (frontLayer rem))`. -/
@[ext]
structure OrderedDepthMeasure where
  /-- Number of active indexed operators remaining in the Pauli DAG. -/
  remLen : ℕ
  /-- Order-statistic termination measure of the current front layer. -/
  front : DepthMeasure

/-- Strict lexicographic order on `OrderedDepthMeasure`. -/
def OrderedDepthLt (a b : OrderedDepthMeasure) : Prop :=
  a.remLen < b.remLen ∨ (a.remLen = b.remLen ∧ DepthLt a.front b.front)

theorem wf_orderedDepthLt : WellFounded OrderedDepthLt := by
  refine ⟨fun ⟨k, d⟩ => ?_⟩
  induction k using Nat.strong_induction_on generalizing d with
  | ind k ihk =>
    induction d using wf_depthLt.induction with
    | h d ihd =>
      refine Acc.intro _ fun y hlt => ?_
      rcases y with ⟨k', d'⟩
      rcases hlt with hlt_k | ⟨heq_k, hlt_d⟩
      · exact ihk k' hlt_k d'
      · dsimp only at heq_k
        subst heq_k
        exact ihd d' hlt_d

instance : WellFoundedRelation OrderedDepthMeasure where
  rel := OrderedDepthLt
  wf := wf_orderedDepthLt

/-- Termination measure attached to remaining indexed Pauli DAG `rem`. -/
@[expose] def orderedDepthMeasure {n m : ℕ} (rem : List (Fin m × PauliVec n)) :
    OrderedDepthMeasure :=
  ⟨rem.length, depthMeasure ((frontLayer rem).map Prod.snd)⟩

private theorem orderedDepthMeasure_step_lt {n m : ℕ} (rem : List (Fin m × PauliVec n))
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    {v : PauliVec n} {rest : List (PauliVec n)}
    (heq : sortByKey (·.supportSize) ((frontLayer (dropFrontSupportOne rem)).map Prod.snd) =
      v :: rest) :
    let rem1 := dropFrontSupportOne rem
    let L := solver (v :: rest)
    OrderedDepthLt (orderedDepthMeasure (rem1.map fun x => (x.1, applyChunkSteps L x.2)))
      (orderedDepthMeasure rem) := by
  intro rem1 L
  have hlen_le : rem1.length ≤ rem.length := dropFrontSupportOne_length_le rem
  rcases lt_or_eq_of_le hlen_le with hlt | heq_len
  · exact Or.inl (by simpa [orderedDepthMeasure] using hlt)
  · have hrem1_eq : rem1 = rem := by
      have hstep : ∀ (r : List (Fin m × PauliVec n)),
          (dropFrontSupportOne r).length = r.length → dropFrontSupportOne r = r := by
        intro r hr
        rw [dropFrontSupportOne] at hr ⊢
        split_ifs at hr ⊢ with hlt'
        · have := dropFrontSupportOne_length_le (popFrontOnce r); omega
        · rfl
      exact hstep rem heq_len
    have hv : 2 ≤ v.supportSize := by
      have hv_mem : v ∈ (frontLayer rem1).map Prod.snd :=
        (sortByKey_perm _ _).mem_iff.mp (heq ▸ List.mem_cons_self)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv_mem
      exact dropFrontSupportOne_front_ge_two rem hx
    have hsort_perm : (v :: rest).Perm ((frontLayer rem1).map Prod.snd) :=
      heq ▸ sortByKey_perm (fun x : PauliVec n => x.supportSize) _
    have hsort_pw : (v :: rest).Pairwise (fun a b => a.supportSize ≤ b.supportSize) :=
      heq ▸ sortByKey_pairwise (fun x : PauliVec n => x.supportSize) _
    have hstep := depthMeasure_matching_step_lt (v :: rest) hsort_pw L (hvalid (v :: rest))
      (hnonempty v rest hv)
    have hdm_eq_of_perm : ∀ (A B : List (PauliVec n)), A.Perm B →
        depthMeasure A = depthMeasure B := by
      intro A B hp
      have hlen : A.length = B.length := hp.length_eq
      have hprof : supportProfile A = supportProfile B := by
        have h1 : (supportProfile A).Perm (supportProfile B) :=
          (sortByKey_perm id _).trans ((hp.map _).trans (sortByKey_perm id _).symm)
        have h2 : (supportProfile A).Pairwise (· ≤ ·) := sortByKey_pairwise id _
        have h3 : (supportProfile B).Pairwise (· ≤ ·) := sortByKey_pairwise id _
        have heq_sorted : ∀ (a b : List ℕ), a.Pairwise (· ≤ ·) → b.Pairwise (· ≤ ·) →
            a.Perm b → a = b := by
          intro a
          induction a with
          | nil => intro b _ _ h; exact h.nil_eq
          | cons x xs ih =>
            intro b ha hb h
            cases b with
            | nil => exact absurd h.symm.nil_eq.symm (List.cons_ne_nil x xs)
            | cons y ys =>
              have hxy : x ≤ y := by
                rcases List.mem_cons.mp (h.symm.mem_iff.mp List.mem_cons_self) with rfl | hm
                · exact le_rfl
                · exact (List.pairwise_cons.mp ha).1 y hm
              have hyx : y ≤ x := by
                rcases List.mem_cons.mp (h.mem_iff.mp List.mem_cons_self) with rfl | hm
                · exact le_rfl
                · exact (List.pairwise_cons.mp hb).1 x hm
              have hxy' : x = y := le_antisymm hxy hyx
              subst hxy'
              congr 1
              exact ih ys (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
                ((List.perm_cons x).mp h)
        exact heq_sorted _ _ h2 h3 h1
      have hmk : ∀ (k₁ k₂ : ℕ) (l₁ l₂ : List ℕ) (h1 : l₁.length = k₁) (h2 : l₂.length = k₂),
          k₁ = k₂ → l₁ = l₂ →
          (DepthMeasure.mk k₁ ⟨l₁, h1⟩) = DepthMeasure.mk k₂ ⟨l₂, h2⟩ := by
        rintro _ _ _ _ _ _ rfl rfl; rfl
      exact hmk _ _ _ _ _ _ hlen hprof
    have hfront_map : (frontLayer (rem1.map fun x => (x.1, applyChunkSteps L x.2))).map Prod.snd =
        ((frontLayer rem1).map Prod.snd).map (applyChunkSteps L) := by
      rw [frontLayer_map_applyChunkSteps, List.map_map, List.map_map]
      rfl
    have hdm_lhs : depthMeasure ((frontLayer (rem1.map fun x =>
        (x.1, applyChunkSteps L x.2))).map Prod.snd) =
        depthMeasure ((v :: rest).map (applyChunkSteps L)) := by
      rw [hfront_map]
      exact hdm_eq_of_perm _ _ (hsort_perm.symm.map _)
    have hdm_rhs : depthMeasure ((frontLayer rem).map Prod.snd) = depthMeasure (v :: rest) := by
      rw [← hrem1_eq]
      exact hdm_eq_of_perm _ _ hsort_perm.symm
    have hlen_map : (rem1.map fun x => (x.1, applyChunkSteps L x.2)).length = rem.length := by
      rw [List.length_map, hrem1_eq]
    refine Or.inr ⟨by simpa [orderedDepthMeasure] using hlen_map, ?_⟩
    simpa [orderedDepthMeasure, hdm_lhs, hdm_rhs] using hstep

/-- **Algorithm 3 (Depth variant, `main.tex:449-464`)**, parameterized by any positive-weight
matching solver, returning depth-1 parallel entangling layers. -/
def orderedDepthSynthesisLayersWithAux {n m : ℕ}
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    (rem : List (Fin m × PauliVec n)) : List (List (ChunkStep n)) :=
  let rem1 := dropFrontSupportOne rem
  match _heq : sortByKey (·.supportSize) ((frontLayer rem1).map Prod.snd) with
  | [] => []
  | v :: rest =>
    let L := solver (v :: rest)
    L :: orderedDepthSynthesisLayersWithAux solver hvalid hnonempty
      (rem1.map fun x => (x.1, applyChunkSteps L x.2))
termination_by orderedDepthMeasure rem
decreasing_by exact orderedDepthMeasure_step_lt rem solver hvalid hnonempty _heq

/-- Concrete Algorithm 3 (Depth variant) using `solveMaxWeightMatching`. -/
def orderedDepthSynthesisLayers {n : ℕ} (ps : List (PauliVec n)) : List (List (ChunkStep n)) :=
  orderedDepthSynthesisLayersWithAux solveMaxWeightMatching
    (fun M' => (solveMaxWeightMatching_isMaxWeight M').isValid)
    (fun v rest hv =>
      maxWeightMatching_nonempty hv (solveMaxWeightMatching_isMaxWeight (v :: rest)))
    (initIndexed ps)

/-- Flattened chunk steps emitted by Algorithm 3 (Depth variant). -/
def orderedDepthSynthesisSteps {n : ℕ} (ps : List (PauliVec n)) : List (ChunkStep n) :=
  (orderedDepthSynthesisLayers ps).flatten

/-- Algorithm 3 (Depth variant) emitted as a `{CNOT, H, √X, S}` Clifford circuit. -/
noncomputable def orderedDepthSynthesis {n : ℕ} (ps : List (PauliVec n)) : Circuit n :=
  chunkStepsToCircuit (orderedDepthSynthesisSteps ps)

/-- Algorithm 3 (Depth variant) emitted strictly as a `{CNOT, H, √X}` Clifford circuit
(`main.tex:454`). -/
noncomputable def orderedDepthSynthesisNoS {n : ℕ} (ps : List (PauliVec n)) : Circuit n :=
  chunkStepsToCircuitNoS (orderedDepthSynthesisSteps ps)

theorem orderedDepthSynthesisNoS_isElementaryCircuit {n : ℕ} (ps : List (PauliVec n)) :
    IsElementaryCircuit (orderedDepthSynthesisNoS ps) :=
  chunkStepsToCircuitNoS_isElementaryCircuit (orderedDepthSynthesisSteps ps)

private theorem orderedDepthSynthesisWithAux_spec {n m : ℕ}
    (solver : List (PauliVec n) → List (ChunkStep n))
    (hvalid : ∀ M', IsValidMatching M' (solver M'))
    (hnonempty : ∀ (v : PauliVec n) (rest : List (PauliVec n)),
      2 ≤ v.supportSize → solver (v :: rest) ≠ [])
    (rem : List (Fin m × PauliVec n))
    (huniq : rem.Pairwise fun a b => a.1 ≠ b.1)
    (hnonid : ∀ x ∈ rem, 1 ≤ x.2.supportSize) :
    let steps := (orderedDepthSynthesisLayersWithAux solver hvalid hnonempty rem).flatten
    ∃ pos : Fin m → ℕ,
      (∀ x ∈ rem, pos x.1 ≤ steps.length ∧
        (applyChunkSteps (steps.take (pos x.1)) x.2).supportSize = 1) ∧
      (∀ x ∈ rem, ∀ y ∈ rem, x.1 < y.1 →
        PauliVec.symplecticForm x.2 y.2 = true → pos x.1 ≤ pos y.1) := by
  have haux : ∀ (odm : OrderedDepthMeasure) (rem' : List (Fin m × PauliVec n)),
      orderedDepthMeasure rem' = odm →
      (rem'.Pairwise fun a b => a.1 ≠ b.1) →
      (∀ x ∈ rem', 1 ≤ x.2.supportSize) →
      let steps := (orderedDepthSynthesisLayersWithAux solver hvalid hnonempty rem').flatten
      ∃ pos : Fin m → ℕ,
        (∀ x ∈ rem', pos x.1 ≤ steps.length ∧
          (applyChunkSteps (steps.take (pos x.1)) x.2).supportSize = 1) ∧
        (∀ x ∈ rem', ∀ y ∈ rem', x.1 < y.1 →
          PauliVec.symplecticForm x.2 y.2 = true → pos x.1 ≤ pos y.1) := by
    intro odm
    induction odm using wf_orderedDepthLt.induction with
    | h odm ih =>
      intro rem' hodm huniq' hnonid'
      let rem1 := dropFrontSupportOne rem'
      have huniq1 : rem1.Pairwise fun a b => a.1 ≠ b.1 := dropFrontSupportOne_pairwise huniq'
      have hnonid1 : ∀ x ∈ rem1, 1 ≤ x.2.supportSize :=
        fun x hx => hnonid' x (dropFrontSupportOne_subset hx)
      dsimp only
      rw [orderedDepthSynthesisLayersWithAux]
      dsimp only
      split
      · rename_i heq
        have hrem1_nil : rem1 = [] := by
          by_contra hne
          have hfl_ne := frontLayer_nonempty hne
          have hlen := (sortByKey_perm (·.supportSize) ((frontLayer rem1).map Prod.snd)).length_eq
          rw [heq, List.length_nil, List.length_map] at hlen
          exact hfl_ne (List.eq_nil_of_length_eq_zero hlen.symm)
        refine ⟨fun _ => 0, fun x hx => ⟨Nat.zero_le _, ?_⟩, fun _ _ _ _ _ _ => le_rfl⟩
        have hnot : x ∉ rem1 := by simp [hrem1_nil]
        have hle1 := (dropFrontSupportOne_popped_spec rem' hx hnot).1
        have hge1 := hnonid' x hx
        simp [applyChunkSteps_nil]; omega
      · rename_i v rest heq
        let L := solver (v :: rest)
        let remNext := rem1.map fun x => (x.1, applyChunkSteps L x.2)
        have hlt : OrderedDepthLt (orderedDepthMeasure remNext) odm := by
          rw [← hodm]; exact orderedDepthMeasure_step_lt rem' solver hvalid hnonempty heq
        have huniq_next : remNext.Pairwise fun a b => a.1 ≠ b.1 := by
          rw [List.pairwise_map]; exact huniq1
        have hnonid_next : ∀ z ∈ remNext, 1 ≤ z.2.supportSize := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          have hpos_steps : ∀ (st : List (ChunkStep n)) (w : PauliVec n),
              1 ≤ w.supportSize → 1 ≤ (applyChunkSteps st w).supportSize := by
            intro st
            induction st with
            | nil => intro w hw; exact hw
            | cons a b ihb => intro w hw; exact ihb _ (a.applyVec_supportSize_pos hw)
          exact hpos_steps L u.2 (hnonid1 u hu)
        obtain ⟨pos', hpos'_red, hpos'_ord⟩ := ih _ hlt remNext rfl huniq_next hnonid_next
        classical
        let inRem1 (idx : Fin m) : Prop := ∃ w : PauliVec n, (idx, w) ∈ rem1
        let pos (idx : Fin m) : ℕ := if inRem1 idx then L.length + pos' idx else 0
        have hin_iff : ∀ x ∈ rem', inRem1 x.1 ↔ x ∈ rem1 := by
          intro x hx
          constructor
          · rintro ⟨w, hw⟩
            have heq_xw : x = (x.1, w) :=
              mem_of_fst_eq_of_pairwise huniq' hx (dropFrontSupportOne_subset hw) rfl
            exact heq_xw ▸ hw
          · intro hx1; exact ⟨x.2, hx1⟩
        refine ⟨pos, fun x hx => ?_, fun x hx y hy hxy hsymp => ?_⟩
        · by_cases hx1 : x ∈ rem1
          · have hpx : pos x.1 = L.length + pos' x.1 := by simp [pos, (hin_iff x hx).mpr hx1]
            rw [hpx]
            have hx_next : (x.1, applyChunkSteps L x.2) ∈ remNext :=
              List.mem_map.mpr ⟨x, hx1, rfl⟩
            obtain ⟨hle', hsupp'⟩ := hpos'_red (x.1, applyChunkSteps L x.2) hx_next
            simp only [List.flatten_cons, List.length_append]
            refine ⟨Nat.add_le_add_left hle' L.length, ?_⟩
            have htake : (L ++ (orderedDepthSynthesisLayersWithAux solver hvalid hnonempty
                remNext).flatten).take (L.length + pos' x.1) =
                L ++ ((orderedDepthSynthesisLayersWithAux solver hvalid hnonempty
                  remNext).flatten.take (pos' x.1)) := by
              rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left]
            rw [htake, applyChunkSteps_append]
            exact hsupp'
          · have hpx : pos x.1 = 0 := by simp [pos, mt (hin_iff x hx).mp hx1]
            rw [hpx]
            have hle1 := (dropFrontSupportOne_popped_spec rem' hx hx1).1
            have hge1 := hnonid' x hx
            exact ⟨Nat.zero_le _, by simp [applyChunkSteps_nil]; omega⟩
        · by_cases hx1 : x ∈ rem1
          · have hy1 : y ∈ rem1 := by
              by_contra hy_not
              have hfalse := (dropFrontSupportOne_popped_spec rem' hy hy_not).2 x hx1 hxy
              rw [hfalse] at hsymp
              exact absurd hsymp (by decide)
            have hpx : pos x.1 = L.length + pos' x.1 := by simp [pos, (hin_iff x hx).mpr hx1]
            have hpy : pos y.1 = L.length + pos' y.1 := by simp [pos, (hin_iff y hy).mpr hy1]
            rw [hpx, hpy]
            have hx_next : (x.1, applyChunkSteps L x.2) ∈ remNext :=
              List.mem_map.mpr ⟨x, hx1, rfl⟩
            have hy_next : (y.1, applyChunkSteps L y.2) ∈ remNext :=
              List.mem_map.mpr ⟨y, hy1, rfl⟩
            have hsymp' :
                PauliVec.symplecticForm (applyChunkSteps L x.2) (applyChunkSteps L y.2) = true := by
              rw [symplecticForm_applyChunkSteps]; exact hsymp
            have hord' := hpos'_ord _ hx_next _ hy_next hxy hsymp'
            dsimp only at hord'
            omega
          · have hpx : pos x.1 = 0 := by simp [pos, mt (hin_iff x hx).mp hx1]
            rw [hpx]
            exact Nat.zero_le _
  exact haux (orderedDepthMeasure rem) rem rfl huniq hnonid

/-- **Correctness of Algorithm 3 (Depth variant, `main.tex:454`)** for ANY positive-weight
matching solver: produces a valid ordered `{CNOT, H, √X}`-Pauli network. -/
theorem orderedDepthSynthesis_isOrderedPauliNetwork {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsOrderedPauliNetwork (orderedDepthSynthesis ps) ps ∧
      IsOrderedPauliNetwork (orderedDepthSynthesisNoS ps) ps := by
  have hnonid_init : ∀ x ∈ initIndexed ps, 1 ≤ x.2.supportSize := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hnonid (ps.get i) (List.get_mem ps i)
  obtain ⟨pos, hred, hord⟩ := orderedDepthSynthesisWithAux_spec solveMaxWeightMatching
    (fun M' => (solveMaxWeightMatching_isMaxWeight M').isValid)
    (fun v rest hv =>
      maxWeightMatching_nonempty hv (solveMaxWeightMatching_isMaxWeight (v :: rest)))
    (initIndexed ps) (initIndexed_pairwise ps) hnonid_init
  refine chunkSteps_isOrderedPauliNetwork_of_prefixes (orderedDepthSynthesisSteps ps) ps pos
    (fun i => (hred (i, ps.get i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).2)
    (fun i j hij hsymp => hord
      (i, ps.get i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      (j, ps.get j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) hij hsymp)

theorem orderedDepthSynthesisNoS_isOrderedPauliNetwork {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsOrderedPauliNetwork (orderedDepthSynthesisNoS ps) ps :=
  (orderedDepthSynthesis_isOrderedPauliNetwork ps hnonid).2

/-! ### End-to-end Hamiltonian simulation synthesis corollaries -/

/-- **End-to-end Hamiltonian simulation synthesis (Algorithm 3 + CountSynthesis)**:
given any sequence `ps` of non-identity Pauli operators and arbitrary real rotation angles `θ`,
inserting `ps.length` single-qubit rotation gates into the `{CNOT, H, √X}` circuit
`C = orderedCountSynthesisNoS ps` (which uses at most `(n - 1) * ps.length` CNOT gates)
implements `(Circuit.matrix C).1 * pauliRotationProduct ps θ` identically. -/
theorem orderedCountSynthesisNoS_synthesizes_hamiltonian {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) (θ : Fin ps.length → ℝ) :
    let C := orderedCountSynthesisNoS ps
    IsElementaryCircuit C ∧
      cnotCount C ≤ (n - 1) * ps.length ∧
      ∃ rots : List (ℕ × PlacedGate n),
        rots.length = ps.length ∧
        (∀ r ∈ rots, r.2.arity = 1) ∧
        (Circuit.matrix (interleaveRotations C rots)).1 =
          (Circuit.matrix C).1 * pauliRotationProduct ps θ :=
  ⟨orderedCountSynthesisNoS_isElementaryCircuit ps,
   orderedCountSynthesisNoS_cnotCount_le ps,
   orderedPauliNetwork_synthesizes_rotations
     (orderedCountSynthesisNoS_isOrderedPauliNetwork ps hnonid) θ⟩

/-- **End-to-end Hamiltonian simulation synthesis (Algorithm 3 + DepthSynthesis)**:
given any sequence `ps` of non-identity Pauli operators and arbitrary real rotation angles `θ`,
inserting `ps.length` single-qubit rotation gates into the `{CNOT, H, √X}` circuit
`C = orderedDepthSynthesisNoS ps` implements
`(Circuit.matrix C).1 * pauliRotationProduct ps θ` identically. -/
theorem orderedDepthSynthesisNoS_synthesizes_hamiltonian {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) (θ : Fin ps.length → ℝ) :
    let C := orderedDepthSynthesisNoS ps
    IsElementaryCircuit C ∧
      ∃ rots : List (ℕ × PlacedGate n),
        rots.length = ps.length ∧
        (∀ r ∈ rots, r.2.arity = 1) ∧
        (Circuit.matrix (interleaveRotations C rots)).1 =
          (Circuit.matrix C).1 * pauliRotationProduct ps θ :=
  ⟨orderedDepthSynthesisNoS_isElementaryCircuit ps,
   orderedPauliNetwork_synthesizes_rotations
     (orderedDepthSynthesisNoS_isOrderedPauliNetwork ps hnonid) θ⟩

/-! ### Non-degenerate `n = 3` non-commuting witness -/

/-- Non-degenerate 3-qubit witness with a length-2 directed path `0 → 1 → 2` in the Pauli
commutation DAG (`[X⊗Z⊗I, Z⊗Z⊗Z, I⊗X⊗Z]`): both ordered count-synthesis and ordered
depth-synthesis emit valid `{CNOT, H, √X}` ordered Pauli networks. -/
theorem orderedSynthesis_witness_n3 :
    let ps : List (PauliVec 3) :=
      [⟨![false, true, false], ![true, false, false]⟩,
       ⟨![true, true, true], ![false, false, false]⟩,
       ⟨![false, false, true], ![false, true, false]⟩]
    dagEdge ps ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      dagEdge ps ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
      IsOrderedPauliNetwork (orderedCountSynthesisNoS ps) ps ∧
      IsOrderedPauliNetwork (orderedDepthSynthesisNoS ps) ps ∧
      cnotCount (orderedCountSynthesisNoS ps) ≤ 6 := by
  intro ps
  have hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    orderedCountSynthesisNoS_isOrderedPauliNetwork ps hnonid,
    orderedDepthSynthesisNoS_isOrderedPauliNetwork ps hnonid,
    by simpa [ps] using orderedCountSynthesisNoS_cnotCount_le ps⟩

end Papers.arxiv_2404_03280

