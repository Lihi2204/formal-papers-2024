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

public import Papers.arxiv_2404_03280.CliScore

/-!
# CountSynthesis (Algorithm 1): Low CNOT-Count Pauli Network Synthesis

This module formalizes Algorithm 1 (`CountSynthesis`, `main.tex:184-203`) and its complexity
analysis (`main.tex:389-392`) from Timothée Goubault de Brugière and Simon Martiel,
*Faster and shorter synthesis of Hamiltonian simulation circuits* (`arXiv:2404.03280`).

## Main definitions

* `Papers.arxiv_2404_03280.ChunkStep`: a single executable chunk step `(chunk, ctrl, targ, ne)`.
* `Papers.arxiv_2404_03280.ChunkStep.toCircuit` / `toCircuitNoS`: circuit emission in
  `{CNOT, H, √X, S}` and strictly in `{CNOT, H, √X}`.
* `Papers.arxiv_2404_03280.countPotential`: exact decreasing potential
  `(n - 1) * (|M| - 1) + (minSupportSize M - 1)`.
* `Papers.arxiv_2404_03280.countSynthesisSteps`: computable step-list implementation of
  Algorithm 1 (`main.tex:184-203`).
* `Papers.arxiv_2404_03280.countSynthesis` / `countSynthesisNoS`: emitted Clifford circuits.

## Main results

* `Papers.arxiv_2404_03280.countSynthesis_isPauliNetwork`: Algorithm 1 produces a valid Pauli
  network for every list of non-identity Pauli operators (`main.tex:189`).
* `Papers.arxiv_2404_03280.countSynthesisNoS_isPauliNetwork` and
  `Papers.arxiv_2404_03280.countSynthesisNoS_isElementaryCircuit`: expanding `S ↦ [H, √X, H]`
  produces a strictly `{CNOT, H, √X}`-Pauli network (`main.tex:189`).
* `Papers.arxiv_2404_03280.countSynthesisNoS_cnotCount_le`: exact CNOT upper bound
  `cnotCount ≤ (n - 1) * ps.length` (`O(nm)`, `main.tex:390`).
* `Papers.arxiv_2404_03280.countSynthesisWork_le_cubic`: worst-case score-evaluation cost bound
  `≤ 9 * n³ * m²` (`O(n³ m²)`, `main.tex:390-391`).
* `Papers.arxiv_2404_03280.countSynthesis_witness_n4`: concrete non-degenerate `n = 4` witness.
-/

public section

namespace Papers.arxiv_2404_03280

open Matrix Finset Cslib.Quantum

/-! ### Computable chunk steps and circuit emission -/

/-- A single chunk step: apply `chunk ∈ 𝒟` on distinct qubits `(ctrl, targ)`. -/
@[ext]
structure ChunkStep (n : ℕ) where
  /-- The Clifford chunk `D ∈ 𝒟` to apply. -/
  chunk : Chunk
  /-- Control qubit wire index. -/
  ctrl : Fin n
  /-- Target qubit wire index. -/
  targ : Fin n
  /-- Proof that control and target wires are distinct. -/
  ne : ctrl ≠ targ
  deriving DecidableEq, Repr

/-- Symplectic action of a `ChunkStep n` on a Pauli vector. -/
@[expose] def ChunkStep.applyVec {n : ℕ} (s : ChunkStep n) (v : PauliVec n) : PauliVec n :=
  s.chunk.applyVec s.ctrl s.targ s.ne v

theorem ChunkStep.applyVec_ne {n : ℕ} (s : ChunkStep n) {k : Fin n}
    (hkc : k ≠ s.ctrl) (hkt : k ≠ s.targ) (v : PauliVec n) :
    (s.applyVec v).z k = v.z k ∧ (s.applyVec v).x k = v.x k :=
  s.chunk.applyVec_ne s.ne hkc hkt v

theorem ChunkStep.applyVec_local_congr {n : ℕ} (s : ChunkStep n) {w v : PauliVec n}
    (hzc : w.z s.ctrl = v.z s.ctrl) (hxc : w.x s.ctrl = v.x s.ctrl)
    (hzt : w.z s.targ = v.z s.targ) (hxt : w.x s.targ = v.x s.targ) :
    (s.applyVec w).z s.ctrl = (s.applyVec v).z s.ctrl ∧
    (s.applyVec w).x s.ctrl = (s.applyVec v).x s.ctrl ∧
    (s.applyVec w).z s.targ = (s.applyVec v).z s.targ ∧
    (s.applyVec w).x s.targ = (s.applyVec v).x s.targ :=
  s.chunk.applyVec_local_congr s.ctrl s.targ s.ne hzc hxc hzt hxt

/-- Symplectic action of a sequence of chunk steps on a Pauli vector (applied left-to-right). -/
@[expose] def applyChunkSteps {n : ℕ} (steps : List (ChunkStep n)) (v : PauliVec n) : PauliVec n :=
  steps.foldl (fun acc s => s.applyVec acc) v

theorem applyChunkSteps_nil {n : ℕ} (v : PauliVec n) : applyChunkSteps [] v = v := by rfl

theorem applyChunkSteps_cons {n : ℕ} (s : ChunkStep n) (steps : List (ChunkStep n))
    (v : PauliVec n) :
    applyChunkSteps (s :: steps) v = applyChunkSteps steps (s.applyVec v) := by rfl

theorem applyChunkSteps_singleton {n : ℕ} (s : ChunkStep n) (v : PauliVec n) :
    applyChunkSteps [s] v = s.applyVec v := by rfl

theorem applyChunkSteps_append {n : ℕ} (steps₁ steps₂ : List (ChunkStep n)) (v : PauliVec n) :
    applyChunkSteps (steps₁ ++ steps₂) v = applyChunkSteps steps₂ (applyChunkSteps steps₁ v) := by
  simp only [applyChunkSteps, List.foldl_append]

/-- Circuit emission for a single step using `{CNOT, H, √X, S}`. -/
noncomputable def ChunkStep.toCircuit {n : ℕ} (s : ChunkStep n) : Circuit n :=
  s.chunk.toCircuit s.ctrl s.targ s.ne

/-- Circuit emission for a single step strictly inside `{CNOT, H, √X}`. -/
noncomputable def ChunkStep.toCircuitNoS {n : ℕ} (s : ChunkStep n) : Circuit n :=
  s.chunk.toCircuitNoS s.ctrl s.targ s.ne

/-- Circuit emission for a sequence of chunk steps using `{CNOT, H, √X, S}`. -/
noncomputable def chunkStepsToCircuit {n : ℕ} (steps : List (ChunkStep n)) : Circuit n :=
  steps.flatMap ChunkStep.toCircuit

/-- Circuit emission for a sequence of chunk steps strictly inside `{CNOT, H, √X}`. -/
noncomputable def chunkStepsToCircuitNoS {n : ℕ} (steps : List (ChunkStep n)) : Circuit n :=
  steps.flatMap ChunkStep.toCircuitNoS

theorem chunkStepsToCircuit_append {n : ℕ} (s₁ s₂ : List (ChunkStep n)) :
    chunkStepsToCircuit (s₁ ++ s₂) = chunkStepsToCircuit s₁ ++ chunkStepsToCircuit s₂ := by
  simp only [chunkStepsToCircuit, List.flatMap_append]

theorem chunkStepsToCircuitNoS_append {n : ℕ} (s₁ s₂ : List (ChunkStep n)) :
    chunkStepsToCircuitNoS (s₁ ++ s₂) = chunkStepsToCircuitNoS s₁ ++ chunkStepsToCircuitNoS s₂ := by
  simp only [chunkStepsToCircuitNoS, List.flatMap_append]

theorem chunkStepsToCircuit_isCliffordCircuit {n : ℕ} (steps : List (ChunkStep n)) :
    IsCliffordCircuit (chunkStepsToCircuit steps) := by
  induction steps with
  | nil => exact isCliffordCircuit_nil n
  | cons s rest ih =>
    simpa [chunkStepsToCircuit, ChunkStep.toCircuit] using
      isCliffordCircuit_append (s.chunk.isCliffordCircuit_toCircuit s.ctrl s.targ s.ne) ih

theorem chunkStepsToCircuitNoS_isElementaryCircuit {n : ℕ} (steps : List (ChunkStep n)) :
    IsElementaryCircuit (chunkStepsToCircuitNoS steps) := by
  induction steps with
  | nil => exact isElementaryCircuit_nil n
  | cons s rest ih =>
    simpa [chunkStepsToCircuitNoS, ChunkStep.toCircuitNoS] using
      isElementaryCircuit_append (s.chunk.isElementaryCircuit_toCircuitNoS s.ctrl s.targ s.ne) ih

theorem cnotCount_chunkStepsToCircuit {n : ℕ} (steps : List (ChunkStep n)) :
    cnotCount (chunkStepsToCircuit steps) = steps.length := by
  induction steps with
  | nil => simp [chunkStepsToCircuit]
  | cons s rest ih =>
    simp only [chunkStepsToCircuit, List.flatMap_cons, cnotCount_append, List.length_cons]
    rw [ChunkStep.toCircuit, s.chunk.cnotCount_toCircuit s.ctrl s.targ s.ne, ← chunkStepsToCircuit,
      ih, add_comm]

theorem cnotCount_chunkStepsToCircuitNoS {n : ℕ} (steps : List (ChunkStep n)) :
    cnotCount (chunkStepsToCircuitNoS steps) = steps.length := by
  induction steps with
  | nil => simp [chunkStepsToCircuitNoS]
  | cons s rest ih =>
    simp only [chunkStepsToCircuitNoS, List.flatMap_cons, cnotCount_append, List.length_cons]
    rw [ChunkStep.toCircuitNoS, s.chunk.cnotCount_toCircuitNoS s.ctrl s.targ s.ne,
      ← chunkStepsToCircuitNoS, ih, add_comm]

/-- Exact matrix conjugation soundness for a sequence of chunk steps (`{CNOT, H, √X, S}`). -/
theorem chunkStepsToCircuit_conj_pauliPlusMatrix {n : ℕ} (steps : List (ChunkStep n))
    (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Circuit.matrix (chunkStepsToCircuit steps)).1 * pauliPlusMatrix v *
          (Circuit.matrix (chunkStepsToCircuit steps)).1ᴴ =
        s • pauliPlusMatrix (applyChunkSteps steps v) := by
  induction steps generalizing v with
  | nil => exact ⟨1, Or.inl rfl, by simp [chunkStepsToCircuit, applyChunkSteps]⟩
  | cons st rest ih =>
    obtain ⟨s₁, hs₁, h₁⟩ := st.chunk.conj_pauliPlusMatrix st.ctrl st.targ st.ne v
    obtain ⟨s₂, hs₂, h₂⟩ := ih (st.applyVec v)
    refine ⟨s₁ * s₂, by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp, ?_⟩
    simp only [chunkStepsToCircuit, List.flatMap_cons, circuit_matrix_append, Submonoid.coe_mul,
      conjTranspose_mul, applyChunkSteps_cons]
    change (Circuit.matrix (chunkStepsToCircuit rest)).1 * (Circuit.matrix st.toCircuit).1 *
        pauliPlusMatrix v *
        ((Circuit.matrix st.toCircuit).1ᴴ * (Circuit.matrix (chunkStepsToCircuit rest)).1ᴴ) = _
    calc (Circuit.matrix (chunkStepsToCircuit rest)).1 * (Circuit.matrix st.toCircuit).1 *
          pauliPlusMatrix v *
          ((Circuit.matrix st.toCircuit).1ᴴ * (Circuit.matrix (chunkStepsToCircuit rest)).1ᴴ)
        = (Circuit.matrix (chunkStepsToCircuit rest)).1 *
            ((Circuit.matrix st.toCircuit).1 * pauliPlusMatrix v *
              (Circuit.matrix st.toCircuit).1ᴴ) *
            (Circuit.matrix (chunkStepsToCircuit rest)).1ᴴ := by simp only [mul_assoc]
      _ = (Circuit.matrix (chunkStepsToCircuit rest)).1 *
            (s₁ • pauliPlusMatrix (st.applyVec v)) *
            (Circuit.matrix (chunkStepsToCircuit rest)).1ᴴ := by
          rw [ChunkStep.toCircuit, h₁]; rfl
      _ = (s₁ * s₂) • pauliPlusMatrix (applyChunkSteps rest (st.applyVec v)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]

/-- Exact matrix conjugation soundness for a sequence of chunk steps (`{CNOT, H, √X}` only). -/
theorem chunkStepsToCircuitNoS_conj_pauliPlusMatrix {n : ℕ} (steps : List (ChunkStep n))
    (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Circuit.matrix (chunkStepsToCircuitNoS steps)).1 * pauliPlusMatrix v *
          (Circuit.matrix (chunkStepsToCircuitNoS steps)).1ᴴ =
        s • pauliPlusMatrix (applyChunkSteps steps v) := by
  induction steps generalizing v with
  | nil => exact ⟨1, Or.inl rfl, by simp [chunkStepsToCircuitNoS, applyChunkSteps]⟩
  | cons st rest ih =>
    obtain ⟨s₁, hs₁, h₁⟩ := st.chunk.conj_pauliPlusMatrix_noS st.ctrl st.targ st.ne v
    obtain ⟨s₂, hs₂, h₂⟩ := ih (st.applyVec v)
    refine ⟨s₁ * s₂, by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp, ?_⟩
    simp only [chunkStepsToCircuitNoS, List.flatMap_cons, circuit_matrix_append, Submonoid.coe_mul,
      conjTranspose_mul, applyChunkSteps_cons]
    change (Circuit.matrix (chunkStepsToCircuitNoS rest)).1 * (Circuit.matrix st.toCircuitNoS).1 *
        pauliPlusMatrix v *
        ((Circuit.matrix st.toCircuitNoS).1ᴴ * (Circuit.matrix (chunkStepsToCircuitNoS rest)).1ᴴ) =
      _
    calc (Circuit.matrix (chunkStepsToCircuitNoS rest)).1 * (Circuit.matrix st.toCircuitNoS).1 *
          pauliPlusMatrix v *
          ((Circuit.matrix st.toCircuitNoS).1ᴴ *
            (Circuit.matrix (chunkStepsToCircuitNoS rest)).1ᴴ)
        = (Circuit.matrix (chunkStepsToCircuitNoS rest)).1 *
            ((Circuit.matrix st.toCircuitNoS).1 * pauliPlusMatrix v *
              (Circuit.matrix st.toCircuitNoS).1ᴴ) *
            (Circuit.matrix (chunkStepsToCircuitNoS rest)).1ᴴ := by simp only [mul_assoc]
      _ = (Circuit.matrix (chunkStepsToCircuitNoS rest)).1 *
            (s₁ • pauliPlusMatrix (st.applyVec v)) *
            (Circuit.matrix (chunkStepsToCircuitNoS rest)).1ᴴ := by
          rw [ChunkStep.toCircuitNoS, h₁]; rfl
      _ = (s₁ * s₂) • pauliPlusMatrix (applyChunkSteps rest (st.applyVec v)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]

/-- Applying any chunk step preserves non-triviality (`1 ≤ supportSize`). -/
theorem ChunkStep.applyVec_supportSize_pos {n : ℕ} (s : ChunkStep n) {v : PauliVec n}
    (hv : 1 ≤ v.supportSize) : 1 ≤ (s.applyVec v).supportSize := by
  obtain ⟨k, hk⟩ := PauliVec.supportSize_pos_iff.mp hv
  rw [PauliVec.supportSize_pos_iff]
  by_cases hki : k = s.ctrl
  · subst hki
    rcases chunk_nonId_pair_preserved s.chunk s.ctrl s.targ s.ne v (Or.inl hk) with h | h
    · exact ⟨s.ctrl, h⟩
    · exact ⟨s.targ, h⟩
  · by_cases hkj : k = s.targ
    · subst hkj
      rcases chunk_nonId_pair_preserved s.chunk s.ctrl s.targ s.ne v (Or.inr hk) with h | h
      · exact ⟨s.ctrl, h⟩
      · exact ⟨s.targ, h⟩
    · exact ⟨k, by
        rw [ChunkStep.applyVec, (chunk_no_swap s.chunk s.ctrl s.targ s.ne v).2.2.2 k hki hkj, hk]⟩

/-- Lifting step-level reduction witnesses to `IsPauliNetwork` for both `{CNOT, H, √X, S}` and
strictly `{CNOT, H, √X}` circuits. -/
theorem chunkSteps_isPauliNetwork_of_prefixes {n : ℕ} (steps : List (ChunkStep n))
    (ps : List (PauliVec n))
    (hred : ∀ v ∈ ps, ∃ k ≤ steps.length, (applyChunkSteps (steps.take k) v).supportSize = 1) :
    IsPauliNetwork (chunkStepsToCircuit steps) ps ∧
      IsPauliNetwork (chunkStepsToCircuitNoS steps) ps := by
  have htake_eq : ∀ (f : ChunkStep n → Circuit n) (k : ℕ),
      k ≤ steps.length →
        (steps.flatMap f).take ((steps.take k).flatMap f).length = (steps.take k).flatMap f := by
    intro f k hk
    have hsplit : steps = steps.take k ++ steps.drop k := (List.take_append_drop k steps).symm
    conv_lhs => arg 2; rw [hsplit, List.flatMap_append]
    rw [List.take_left]
  have htake_le : ∀ (f : ChunkStep n → Circuit n) (k : ℕ),
      k ≤ steps.length → ((steps.take k).flatMap f).length ≤ (steps.flatMap f).length := by
    intro f k hk
    have hsplit : steps = steps.take k ++ steps.drop k := (List.take_append_drop k steps).symm
    conv_rhs => rw [hsplit, List.flatMap_append, List.length_append]
    omega
  constructor
  · rw [isPauliNetwork_iff]
    refine ⟨chunkStepsToCircuit_isCliffordCircuit steps, fun v hv => ?_⟩
    obtain ⟨k, hk, hsupp⟩ := hred v hv
    refine ⟨(chunkStepsToCircuit (steps.take k)).length,
      htake_le ChunkStep.toCircuit k hk, ?_⟩
    simp only [chunkStepsToCircuit, htake_eq ChunkStep.toCircuit k hk]
    obtain ⟨s, hs, hconj⟩ := chunkStepsToCircuit_conj_pauliPlusMatrix (steps.take k) v
    rw [hasSupportSizeOne_iff]
    exact ⟨applyChunkSteps (steps.take k) v, s, hs, hconj, hsupp⟩
  · rw [isPauliNetwork_iff]
    refine ⟨(chunkStepsToCircuitNoS_isElementaryCircuit steps).isCliffordCircuit, fun v hv => ?_⟩
    obtain ⟨k, hk, hsupp⟩ := hred v hv
    refine ⟨(chunkStepsToCircuitNoS (steps.take k)).length,
      htake_le ChunkStep.toCircuitNoS k hk, ?_⟩
    simp only [chunkStepsToCircuitNoS, htake_eq ChunkStep.toCircuitNoS k hk]
    obtain ⟨s, hs, hconj⟩ := chunkStepsToCircuitNoS_conj_pauliPlusMatrix (steps.take k) v
    rw [hasSupportSizeOne_iff]
    exact ⟨applyChunkSteps (steps.take k) v, s, hs, hconj, hsupp⟩

/-! ### Minimum support size and exact CountSynthesis potential `Φ(M)` -/

/-- Minimum support size across a table of Pauli vectors (`0` on the empty table). -/
@[expose] def minSupportSize {n : ℕ} : List (PauliVec n) → ℕ
  | [] => 0
  | [v] => v.supportSize
  | v :: w :: rest => min v.supportSize (minSupportSize (w :: rest))

theorem minSupportSize_le_mem {n : ℕ} {M : List (PauliVec n)} {v : PauliVec n} (hv : v ∈ M) :
    minSupportSize M ≤ v.supportSize := by
  induction M with
  | nil => simp at hv
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hv
      subst hv; exact le_rfl
    | cons b bs =>
      simp only [minSupportSize]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Nat.min_le_left _ _
      · exact le_trans (Nat.min_le_right _ _) (ih hv')

theorem exists_mem_minSupportSize {n : ℕ} {M : List (PauliVec n)} (hne : M ≠ []) :
    ∃ v ∈ M, v.supportSize = minSupportSize M := by
  induction M with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, List.mem_cons_self, rfl⟩
    | cons b bs =>
      obtain ⟨w, hw, hweq⟩ := ih (List.cons_ne_nil b bs)
      simp only [minSupportSize]
      by_cases h : a.supportSize ≤ minSupportSize (b :: bs)
      · exact ⟨a, List.mem_cons_self, (Nat.min_eq_left h).symm⟩
      · refine ⟨w, List.mem_cons_of_mem a hw, ?_⟩
        rw [hweq, Nat.min_eq_right (Nat.le_of_not_ge h)]

theorem minSupportSize_eq_of_perm {n : ℕ} {M₁ M₂ : List (PauliVec n)} (hperm : M₁.Perm M₂) :
    minSupportSize M₁ = minSupportSize M₂ := by
  cases M₁ with
  | nil =>
    rw [hperm.nil_eq]
  | cons a rest =>
    have hne₂ : M₂ ≠ [] := by
      intro hnil; rw [hnil] at hperm; exact List.cons_ne_nil a rest hperm.symm.nil_eq.symm
    obtain ⟨v₁, hv₁, hv₁_eq⟩ := exists_mem_minSupportSize (List.cons_ne_nil a rest)
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := exists_mem_minSupportSize hne₂
    have h1 : minSupportSize M₂ ≤ minSupportSize (a :: rest) := by
      rw [← hv₁_eq]; exact minSupportSize_le_mem (hperm.mem_iff.mp hv₁)
    have h2 : minSupportSize (a :: rest) ≤ minSupportSize M₂ := by
      rw [← hv₂_eq]; exact minSupportSize_le_mem (hperm.mem_iff.mpr hv₂)
    omega

theorem minSupportSize_le_n {n : ℕ} (M : List (PauliVec n)) : minSupportSize M ≤ n := by
  cases M with
  | nil => exact Nat.zero_le n
  | cons a rest =>
    obtain ⟨v, _, hveq⟩ := exists_mem_minSupportSize (List.cons_ne_nil a rest)
    rw [← hveq]
    calc v.supportSize ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n

theorem minSupportSize_eq_head_of_sorted {n : ℕ} {v : PauliVec n} {rest : List (PauliVec n)}
    (hsorted : (v :: rest).Pairwise (fun a b => a.supportSize ≤ b.supportSize)) :
    minSupportSize (v :: rest) = v.supportSize := by
  have hle : minSupportSize (v :: rest) ≤ v.supportSize := minSupportSize_le_mem List.mem_cons_self
  obtain ⟨w, hw, hweq⟩ := exists_mem_minSupportSize (List.cons_ne_nil v rest)
  have hge : v.supportSize ≤ minSupportSize (v :: rest) := by
    rw [← hweq]
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact le_rfl
    · exact (List.pairwise_cons.mp hsorted).1 w hw'
  omega

/-- Exact termination and CNOT-count potential for Algorithm 1:
`Φ(M) = (n - 1) * (|M| - 1) + (minSupportSize M - 1)` for `M ≠ []`, and `0` for `M = []`. -/
@[expose] def countPotential {n : ℕ} (M : List (PauliVec n)) : ℕ :=
  match M with
  | [] => 0
  | _ => (n - 1) * (M.length - 1) + (minSupportSize M - 1)

theorem countPotential_le_mul {n : ℕ} (M : List (PauliVec n)) :
    countPotential M ≤ (n - 1) * M.length := by
  cases M with
  | nil => simp [countPotential]
  | cons v rest =>
    simp only [countPotential, List.length_cons, Nat.add_sub_cancel]
    have hmin : minSupportSize (v :: rest) ≤ n := minSupportSize_le_n (v :: rest)
    have h1 : minSupportSize (v :: rest) - 1 ≤ n - 1 := Nat.sub_le_sub_right hmin 1
    calc (n - 1) * rest.length + (minSupportSize (v :: rest) - 1)
        ≤ (n - 1) * rest.length + (n - 1) := Nat.add_le_add_left h1 _
      _ = (n - 1) * (rest.length + 1) := by rw [Nat.mul_succ]

theorem countPotential_eq_of_perm {n : ℕ} {M₁ M₂ : List (PauliVec n)} (hperm : M₁.Perm M₂) :
    countPotential M₁ = countPotential M₂ := by
  cases M₁ with
  | nil => rw [hperm.nil_eq]
  | cons v rest =>
    cases M₂ with
    | nil => exact absurd hperm.symm.nil_eq.symm (List.cons_ne_nil v rest)
    | cons v' rest' =>
      simp only [countPotential, hperm.length_eq, minSupportSize_eq_of_perm hperm]

/-! ### Sorting, popping support-1 columns, and choosing the maximum-score chunk -/

/-- Drop leading columns of support size `≤ 1` (Algorithm 1 lines 4–6, `main.tex:194-196`). -/
@[expose] def dropSupportOne {n : ℕ} : List (PauliVec n) → List (PauliVec n)
  | [] => []
  | v :: rest => if v.supportSize ≤ 1 then dropSupportOne rest else v :: rest

theorem dropSupportOne_suffix {n : ℕ} (M : List (PauliVec n)) :
    ∃ pre : List (PauliVec n), M = pre ++ dropSupportOne M ∧
      ∀ v ∈ pre, v.supportSize ≤ 1 := by
  induction M with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons v rest ih =>
    simp only [dropSupportOne]
    split_ifs with hv
    · obtain ⟨pre, hpre, hall⟩ := ih
      refine ⟨v :: pre, by rw [List.cons_append, ← hpre], fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hv
      · exact hall w hw'
    · exact ⟨[], rfl, by simp⟩

theorem dropSupportOne_head_ge_two {n : ℕ} {M : List (PauliVec n)} {v : PauliVec n}
    {rest : List (PauliVec n)} (heq : dropSupportOne M = v :: rest) :
    2 ≤ v.supportSize := by
  induction M with
  | nil => simp [dropSupportOne] at heq
  | cons a l ih =>
    simp only [dropSupportOne] at heq
    split_ifs at heq with ha
    · exact ih heq
    · cases heq; omega

theorem dropSupportOne_pairwise {n : ℕ} {M : List (PauliVec n)}
    (h : M.Pairwise (fun a b => a.supportSize ≤ b.supportSize)) :
    (dropSupportOne M).Pairwise (fun a b => a.supportSize ≤ b.supportSize) := by
  induction M with
  | nil => simp [dropSupportOne]
  | cons a l ih =>
    simp only [dropSupportOne]
    split_ifs
    · exact ih (List.pairwise_cons.mp h).2
    · exact h

theorem dropSupportOne_countPotential_le {n : ℕ} (M : List (PauliVec n)) :
    countPotential (dropSupportOne M) ≤ countPotential M := by
  induction M with
  | nil => simp [dropSupportOne]
  | cons a rest ih =>
    simp only [dropSupportOne]
    split_ifs with ha
    · refine le_trans ih ?_
      cases rest with
      | nil => simp [countPotential]
      | cons b bs =>
        simp only [countPotential, List.length_cons, Nat.add_sub_cancel]
        have hmin : minSupportSize (b :: bs) ≤ n := minSupportSize_le_n (b :: bs)
        have h1 : minSupportSize (b :: bs) - 1 ≤ n - 1 := Nat.sub_le_sub_right hmin 1
        calc (n - 1) * bs.length + (minSupportSize (b :: bs) - 1)
            ≤ (n - 1) * bs.length + (n - 1) := Nat.add_le_add_left h1 _
          _ = (n - 1) * (bs.length + 1) := by rw [Nat.mul_succ]
          _ ≤ (n - 1) * (bs.length + 1) + (minSupportSize (a :: b :: bs) - 1) :=
              Nat.le_add_right _ _
    · exact le_rfl

/-- All strictly ordered qubit pairs `(i, j)` (`i < j`) inside `v.support` (`main.tex:198`). -/
@[expose] def supportOrderedPairs {n : ℕ} (v : PauliVec n) :
    List { p : Fin n × Fin n // p.1 ≠ p.2 } :=
  (List.finRange n).flatMap fun i =>
    if v.isNonId i then
      (List.finRange n).filterMap fun j =>
        if h : i < j ∧ v.isNonId j = true then
          some ⟨(i, j), ne_of_lt h.1⟩
        else
          none
    else
      []

theorem mem_supportOrderedPairs_iff {n : ℕ} (v : PauliVec n)
    (p : { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    p ∈ supportOrderedPairs v ↔
      p.1.1 < p.1.2 ∧ v.isNonId p.1.1 = true ∧ v.isNonId p.1.2 = true := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  simp only [supportOrderedPairs, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, ha⟩
    split_ifs at ha with hia
    · rw [List.mem_filterMap] at ha
      obtain ⟨b, _, hb⟩ := ha
      split_ifs at hb with hlt
      injection hb with hsub
      have h1 : a = i := congrArg (fun x => x.1.1) hsub
      have h2 : b = j := congrArg (fun x => x.1.2) hsub
      subst h1; subst h2
      exact ⟨hlt.1, hia, hlt.2⟩
    · simp at ha
  · rintro ⟨hlt, hi, hj⟩
    refine ⟨i, ?_⟩
    simp only [hi, ↓reduceIte, List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨j, ?_⟩
    have hcond : i < j ∧ v.isNonId j = true := ⟨hlt, hj⟩
    simp [hcond]

theorem supportOrderedPairs_length_le {n : ℕ} (v : PauliVec n) :
    (supportOrderedPairs v).length ≤ n * n := by
  let row (i : Fin n) : List { p : Fin n × Fin n // p.1 ≠ p.2 } :=
    if v.isNonId i then
      (List.finRange n).filterMap fun j =>
        if h : i < j ∧ v.isNonId j = true then some ⟨(i, j), ne_of_lt h.1⟩ else none
    else []
  have h1 : ∀ a ∈ List.finRange n, (row a).length ≤ n := by
    intro a _
    dsimp only [row]
    split_ifs
    · exact le_trans (List.length_filterMap_le _ _) (by simp)
    · simp
  change ((List.finRange n).flatMap row).length ≤ n * n
  rw [List.length_flatMap]
  calc ((List.finRange n).map fun i => (row i).length).sum
      ≤ ((List.finRange n).map fun _ => n).sum := by
        apply List.sum_le_sum
        intro i hi
        exact h1 i hi
    _ = n * n := by simp

/-- Candidate chunk steps enumerated at Algorithm 1 line 8 (`main.tex:198`):
all `D ∈ 𝒟` and `i < j ∈ Support(v)`. -/
@[expose] def countCandidates {n : ℕ} (v : PauliVec n) : List (ChunkStep n) :=
  (supportOrderedPairs v).flatMap fun p =>
    Chunk.all.map fun d => ⟨d, p.1.1, p.1.2, p.2⟩

theorem countCandidates_length_le {n : ℕ} (v : PauliVec n) :
    (countCandidates v).length ≤ 9 * (n * n) := by
  rw [countCandidates, List.length_flatMap]
  have hsum : ((supportOrderedPairs v).map fun p =>
      (Chunk.all.map fun d => ChunkStep.mk d p.1.1 p.1.2 p.2).length).sum =
      9 * (supportOrderedPairs v).length := by
    have hlen : ∀ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        (Chunk.all.map fun d => ChunkStep.mk d p.1.1 p.1.2 p.2).length = 9 := by
      intro p; simp [Chunk.length_all]
    simp_rw [hlen]
    simp [Nat.mul_comm]
  rw [hsum]
  exact Nat.mul_le_mul_left 9 (supportOrderedPairs_length_le v)

theorem countCandidates_nonempty {n : ℕ} {v : PauliVec n} (hv : 2 ≤ v.supportSize) :
    countCandidates v ≠ [] := by
  obtain ⟨a, b, hab, ha, hb⟩ := PauliVec.exists_two_mem_support hv
  have hpair : ∃ p ∈ supportOrderedPairs v, True := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨⟨(a, b), hab⟩, (mem_supportOrderedPairs_iff v _).mpr ⟨hlt, ha, hb⟩, trivial⟩
    · exact ⟨⟨(b, a), hab.symm⟩, (mem_supportOrderedPairs_iff v _).mpr ⟨hgt, hb, ha⟩, trivial⟩
  obtain ⟨p, hp, _⟩ := hpair
  intro hnil
  have hmem : ChunkStep.mk ⟨.id, .id⟩ p.1.1 p.1.2 p.2 ∈ countCandidates v := by
    rw [countCandidates, List.mem_flatMap]
    exact ⟨p, hp, List.mem_map.mpr ⟨⟨.id, .id⟩, Chunk.mem_all _, rfl⟩⟩
  rw [hnil] at hmem
  simp at hmem

/-- Score of a `ChunkStep n` on a Pauli table `M`. -/
@[expose] def ChunkStep.scoreOn {n : ℕ} (M : List (PauliVec n)) (s : ChunkStep n) : ℤ :=
  score M s.chunk s.ctrl s.targ s.ne

/-- Deterministic argmax over a non-empty list of candidate chunk steps. -/
@[expose] def argmaxStep {n : ℕ} (M : List (PauliVec n)) :
    (s₀ : ChunkStep n) → List (ChunkStep n) → ChunkStep n
  | best, [] => best
  | best, s :: rest =>
    if s.scoreOn M > best.scoreOn M then argmaxStep M s rest else argmaxStep M best rest

theorem argmaxStep_mem_and_ge {n : ℕ} (M : List (PauliVec n)) (best : ChunkStep n)
    (rest : List (ChunkStep n)) :
    (argmaxStep M best rest = best ∨ argmaxStep M best rest ∈ rest) ∧
      best.scoreOn M ≤ (argmaxStep M best rest).scoreOn M ∧
      ∀ s ∈ rest, s.scoreOn M ≤ (argmaxStep M best rest).scoreOn M := by
  induction rest generalizing best with
  | nil => exact ⟨Or.inl rfl, le_rfl, by simp⟩
  | cons s tl ih =>
    simp only [argmaxStep]
    split_ifs with hgt
    · obtain ⟨hmem, hge1, hge2⟩ := ih s
      refine ⟨?_, le_trans (le_of_lt hgt) hge1, fun x hx => ?_⟩
      · rcases hmem with heq | htl
        · exact Or.inr (by rw [heq]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem s htl)
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact hge1
        · exact hge2 x htl
    · obtain ⟨hmem, hge1, hge2⟩ := ih best
      refine ⟨?_, hge1, fun x hx => ?_⟩
      · rcases hmem with heq | htl
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem s htl)
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact le_trans (not_lt.mp hgt) hge1
        · exact hge2 x htl

/-- Select the maximum-score chunk step for a non-empty sorted table `v :: rest` with
`2 ≤ v.supportSize` (Algorithm 1 line 8, `main.tex:198`). -/
@[expose] def pickCountStep {n : ℕ} (v : PauliVec n) (rest : List (PauliVec n))
    (hv : 2 ≤ v.supportSize) : ChunkStep n :=
  match hc : countCandidates v with
  | [] => absurd hc (countCandidates_nonempty hv)
  | s₀ :: tail => argmaxStep (v :: rest) s₀ tail

theorem pickCountStep_spec {n : ℕ} (v : PauliVec n) (rest : List (PauliVec n))
    (hv : 2 ≤ v.supportSize) :
    let s := pickCountStep v rest hv
    s ∈ countCandidates v ∧
      v.isNonId s.ctrl = true ∧
      v.isNonId s.targ = true ∧
      1 ≤ s.scoreOn (v :: rest) ∧
      (s.applyVec v).supportSize + 1 = v.supportSize := by
  intro s
  have hex_cons : ∃ s₀ tail, countCandidates v = s₀ :: tail ∧
      s = argmaxStep (v :: rest) s₀ tail := by
    dsimp only [s, pickCountStep]
    split
    · rename_i hc; exact absurd hc (countCandidates_nonempty hv)
    · rename_i s₀ tail hc; exact ⟨s₀, tail, hc, rfl⟩
  obtain ⟨s₀, tail, hc, hs_eq⟩ := hex_cons
  have hmem : s ∈ countCandidates v := by
    rw [hc, hs_eq]
    rcases (argmaxStep_mem_and_ge (v :: rest) s₀ tail).1 with heq | htl
    · rw [heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem s₀ htl
  have hmax : ∀ t ∈ countCandidates v, t.scoreOn (v :: rest) ≤ s.scoreOn (v :: rest) := by
    intro t ht
    rw [hc] at ht
    rw [hs_eq]
    rcases List.mem_cons.mp ht with rfl | htl
    · exact (argmaxStep_mem_and_ge (v :: rest) t tail).2.1
    · exact (argmaxStep_mem_and_ge (v :: rest) s₀ tail).2.2 t htl
  have hsupp : v.isNonId s.ctrl = true ∧ v.isNonId s.targ = true := by
    rw [countCandidates, List.mem_flatMap] at hmem
    obtain ⟨p, hp, hmap⟩ := hmem
    rw [List.mem_map] at hmap
    obtain ⟨d, _, heq⟩ := hmap
    rw [← heq]
    have hp' := (mem_supportOrderedPairs_iff v p).mp hp
    exact ⟨hp'.2.1, hp'.2.2⟩
  have hpos : 1 ≤ s.scoreOn (v :: rest) := by
    obtain ⟨a, b, hab, ha, hb⟩ := PauliVec.exists_two_mem_support hv
    have hp_ex : ∃ p ∈ supportOrderedPairs v,
        v.isNonId p.1.1 = true ∧ v.isNonId p.1.2 = true := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hab⟩, (mem_supportOrderedPairs_iff v _).mpr ⟨hlt, ha, hb⟩, ha, hb⟩
      · exact ⟨⟨(b, a), hab.symm⟩, (mem_supportOrderedPairs_iff v _).mpr ⟨hgt, hb, ha⟩, hb, ha⟩
    obtain ⟨p, hp, hpi, hpj⟩ := hp_ex
    obtain ⟨d, hd⟩ := exists_chunk_score_pos p.1.1 p.1.2 p.2 v rest hpi hpj
    let t : ChunkStep n := ⟨d, p.1.1, p.1.2, p.2⟩
    have ht_mem : t ∈ countCandidates v := by
      rw [countCandidates, List.mem_flatMap]
      exact ⟨p, hp, List.mem_map.mpr ⟨d, Chunk.mem_all d, rfl⟩⟩
    exact le_trans hd (hmax t ht_mem)
  have hscore_pos : 0 < score (v :: rest) s.chunk s.ctrl s.targ s.ne := by
    dsimp only [ChunkStep.scoreOn] at hpos; omega
  have hred := head_supportSize_reduction_of_score_pos s.ctrl s.targ s.ne v rest hsupp.1 hsupp.2
    s.chunk hscore_pos
  exact ⟨hmem, hsupp.1, hsupp.2, hpos, hred⟩

/-! ### Algorithm 1 (`CountSynthesis`): computable synthesis, soundness, and bounds -/

private theorem countPotential_step_lt {n : ℕ} (M : List (PauliVec n))
    {v : PauliVec n} {rest : List (PauliVec n)}
    (heq : dropSupportOne (sortByKey (·.supportSize) M) = v :: rest) :
    let hv : 2 ≤ v.supportSize := dropSupportOne_head_ge_two heq
    let s := pickCountStep v rest hv
    countPotential ((v :: rest).map s.applyVec) < countPotential M := by
  intro hv s
  have hsort_perm : (sortByKey (·.supportSize) M).Perm M := sortByKey_perm _ M
  have hsort_pw :
      (sortByKey (·.supportSize) M).Pairwise (fun a b => a.supportSize ≤ b.supportSize) :=
    sortByKey_pairwise _ M
  have hM2_pw : (v :: rest).Pairwise (fun a b => a.supportSize ≤ b.supportSize) := by
    rw [← heq]; exact dropSupportOne_pairwise hsort_pw
  have hmin_M2 : minSupportSize (v :: rest) = v.supportSize :=
    minSupportSize_eq_head_of_sorted hM2_pw
  have hred : (s.applyVec v).supportSize + 1 = v.supportSize :=
    (pickCountStep_spec v rest hv).2.2.2.2
  have hmin_M3 :
      minSupportSize (s.applyVec v :: rest.map s.applyVec) ≤ (s.applyVec v).supportSize :=
    minSupportSize_le_mem List.mem_cons_self
  have hpot_lt : countPotential ((v :: rest).map s.applyVec) < countPotential (v :: rest) := by
    simp only [countPotential, List.map_cons, List.length_cons, List.length_map, Nat.add_sub_cancel]
    rw [hmin_M2]
    omega
  have hpot_drop : countPotential (v :: rest) ≤ countPotential M := by
    calc countPotential (v :: rest)
        = countPotential (dropSupportOne (sortByKey (·.supportSize) M)) := by rw [heq]
      _ ≤ countPotential (sortByKey (·.supportSize) M) := dropSupportOne_countPotential_le _
      _ = countPotential M := countPotential_eq_of_perm hsort_perm
  exact lt_of_lt_of_le hpot_lt hpot_drop

/-- **Algorithm 1 (`CountSynthesis`, `main.tex:184-203`)**: computable synthesis producing a
sequence of chunk steps `List (ChunkStep n)`, terminating unconditionally by `countPotential`. -/
def countSynthesisSteps {n : ℕ} (M : List (PauliVec n)) : List (ChunkStep n) :=
  match heq : dropSupportOne (sortByKey (·.supportSize) M) with
  | [] => []
  | v :: rest =>
    let hv : 2 ≤ v.supportSize := dropSupportOne_head_ge_two heq
    let s := pickCountStep v rest hv
    s :: countSynthesisSteps ((v :: rest).map s.applyVec)
termination_by countPotential M
decreasing_by exact countPotential_step_lt M heq

/-- Algorithm 1 emitted as a `{CNOT, H, √X, S}` Clifford circuit. -/
noncomputable def countSynthesis {n : ℕ} (ps : List (PauliVec n)) : Circuit n :=
  chunkStepsToCircuit (countSynthesisSteps ps)

/-- Algorithm 1 emitted strictly as a `{CNOT, H, √X}` Clifford circuit (`main.tex:189`). -/
noncomputable def countSynthesisNoS {n : ℕ} (ps : List (PauliVec n)) : Circuit n :=
  chunkStepsToCircuitNoS (countSynthesisSteps ps)

/-- Exact step-count upper bound: `(countSynthesisSteps M).length ≤ countPotential M`. -/
theorem countSynthesisSteps_length_le_potential {n : ℕ} (M : List (PauliVec n)) :
    (countSynthesisSteps M).length ≤ countPotential M := by
  induction hp : countPotential M using Nat.strong_induction_on generalizing M with
  | ind k ih =>
    rw [countSynthesisSteps]
    split
    · exact Nat.zero_le _
    · rename_i v rest heq
      have hlt : countPotential ((v :: rest).map
          (pickCountStep v rest (dropSupportOne_head_ge_two heq)).applyVec) < k := by
        rw [← hp]; exact countPotential_step_lt M heq
      have hrec := ih _ hlt _ rfl
      simp only [List.length_cons]
      omega

/-- **CNOT-count upper bound (`main.tex:390`)**: Algorithm 1 uses at most `(n - 1) * m` CNOT
gates (`O(nm)`). -/
theorem countSynthesisSteps_length_le {n : ℕ} (ps : List (PauliVec n)) :
    (countSynthesisSteps ps).length ≤ (n - 1) * ps.length :=
  le_trans (countSynthesisSteps_length_le_potential ps) (countPotential_le_mul ps)

theorem countSynthesis_cnotCount_le {n : ℕ} (ps : List (PauliVec n)) :
    cnotCount (countSynthesis ps) ≤ (n - 1) * ps.length := by
  rw [countSynthesis, cnotCount_chunkStepsToCircuit]
  exact countSynthesisSteps_length_le ps

theorem countSynthesisNoS_cnotCount_le {n : ℕ} (ps : List (PauliVec n)) :
    cnotCount (countSynthesisNoS ps) ≤ (n - 1) * ps.length := by
  rw [countSynthesisNoS, cnotCount_chunkStepsToCircuitNoS]
  exact countSynthesisSteps_length_le ps

theorem countSynthesisNoS_isElementaryCircuit {n : ℕ} (ps : List (PauliVec n)) :
    IsElementaryCircuit (countSynthesisNoS ps) :=
  chunkStepsToCircuitNoS_isElementaryCircuit (countSynthesisSteps ps)

/-- Step-level soundness of `countSynthesisSteps`: every non-identity input `v ∈ ps` reaches
support size `1` at some prefix of `countSynthesisSteps ps`. -/
theorem countSynthesisSteps_reduces_all {n : ℕ} (M : List (PauliVec n))
    (hnonid : ∀ v ∈ M, 1 ≤ v.supportSize) :
    ∀ v ∈ M, ∃ k ≤ (countSynthesisSteps M).length,
      (applyChunkSteps ((countSynthesisSteps M).take k) v).supportSize = 1 := by
  induction hp : countPotential M using Nat.strong_induction_on generalizing M with
  | ind pot ih =>
    intro v hv
    have hv_sort : v ∈ sortByKey (·.supportSize) M :=
      (sortByKey_perm _ M).mem_iff.mpr hv
    obtain ⟨pre, hsplit, hpre_le⟩ := dropSupportOne_suffix (sortByKey (·.supportSize) M)
    rw [countSynthesisSteps]
    split
    · rename_i heq
      rw [heq, List.append_nil] at hsplit
      have hv_pre : v ∈ pre := hsplit ▸ hv_sort
      have hle1 : v.supportSize ≤ 1 := hpre_le v hv_pre
      have hge1 : 1 ≤ v.supportSize := hnonid v hv
      exact ⟨0, Nat.zero_le _, by simp [applyChunkSteps]; omega⟩
    · rename_i hd rest heq
      rw [heq] at hsplit
      rw [hsplit, List.mem_append] at hv_sort
      rcases hv_sort with hv_pre | hv_rem
      · have hle1 : v.supportSize ≤ 1 := hpre_le v hv_pre
        have hge1 : 1 ≤ v.supportSize := hnonid v hv
        exact ⟨0, Nat.zero_le _, by simp [applyChunkSteps]; omega⟩
      · let hv2 : 2 ≤ hd.supportSize := dropSupportOne_head_ge_two heq
        let s : ChunkStep n := pickCountStep hd rest hv2
        have hlt : countPotential ((hd :: rest).map s.applyVec) < pot := by
          rw [← hp]; exact countPotential_step_lt M heq
        have hnonid' : ∀ w ∈ (hd :: rest).map s.applyVec, 1 ≤ w.supportSize := by
          intro w hw
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
          have hu_M : u ∈ M :=
            (sortByKey_perm _ M).mem_iff.mp (hsplit ▸ List.mem_append_right pre hu)
          exact s.applyVec_supportSize_pos (hnonid u hu_M)
        obtain ⟨k, hk, hsupp⟩ :=
          ih _ hlt _ hnonid' rfl (s.applyVec v) (List.mem_map_of_mem hv_rem)
        refine ⟨k + 1, ?_, ?_⟩
        · simp only [List.length_cons]
          exact Nat.succ_le_succ hk
        · simpa [List.take_succ_cons, applyChunkSteps_cons] using hsupp

/-- **Correctness of Algorithm 1 (`main.tex:189`)**: for every list `ps` of non-identity Pauli
operators (`∀ v ∈ ps, 1 ≤ v.supportSize`), `countSynthesis ps` is a Pauli network for `ps`, and
`countSynthesisNoS ps` is a `{CNOT, H, √X}`-Pauli network for `ps`. -/
theorem countSynthesis_isPauliNetwork {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsPauliNetwork (countSynthesis ps) ps :=
  (chunkSteps_isPauliNetwork_of_prefixes (countSynthesisSteps ps) ps
    (countSynthesisSteps_reduces_all ps hnonid)).1

theorem countSynthesisNoS_isPauliNetwork {n : ℕ} (ps : List (PauliVec n))
    (hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize) :
    IsPauliNetwork (countSynthesisNoS ps) ps :=
  (chunkSteps_isPauliNetwork_of_prefixes (countSynthesisSteps ps) ps
    (countSynthesisSteps_reduces_all ps hnonid)).2

/-! ### Worst-case operation-count bound `O(n³ m²)` (`main.tex:389-392`) -/

/-- Exact number of per-column score operations executed by `CountSynthesis` (`main.tex:390-391`):
at each step, `|countCandidates v| * |M2|` column inspections are performed. -/
def countSynthesisWork {n : ℕ} (M : List (PauliVec n)) : ℕ :=
  match heq : dropSupportOne (sortByKey (·.supportSize) M) with
  | [] => 0
  | v :: rest =>
    let hv : 2 ≤ v.supportSize := dropSupportOne_head_ge_two heq
    let s := pickCountStep v rest hv
    (countCandidates v).length * (v :: rest).length +
      countSynthesisWork ((v :: rest).map s.applyVec)
termination_by countPotential M
decreasing_by exact countPotential_step_lt M heq

/-- **Worst-case complexity bound (`main.tex:390-391`)**: `CountSynthesis` performs at most
`9 * n³ * m²` score-column operations (`O(n³ m²)`). -/
theorem countSynthesisWork_le {n : ℕ} (M : List (PauliVec n)) :
    countSynthesisWork M ≤ 9 * n * n * M.length * countPotential M := by
  induction hp : countPotential M using Nat.strong_induction_on generalizing M with
  | ind pot ih =>
    rw [countSynthesisWork]
    split
    · exact Nat.zero_le _
    · rename_i v rest heq
      let hv : 2 ≤ v.supportSize := dropSupportOne_head_ge_two heq
      let s := pickCountStep v rest hv
      have hlt : countPotential ((v :: rest).map s.applyVec) < pot := by
        rw [← hp]; exact countPotential_step_lt M heq
      have hrec := ih _ hlt _ rfl
      have hlen_le : (v :: rest).length ≤ M.length := by
        obtain ⟨pre, hsplit, _⟩ := dropSupportOne_suffix (sortByKey (·.supportSize) M)
        rw [heq] at hsplit
        have h1 : (sortByKey (·.supportSize) M).length = pre.length + (v :: rest).length := by
          rw [hsplit, List.length_append]
        rw [(sortByKey_perm _ M).length_eq] at h1
        omega
      have hcands : (countCandidates v).length ≤ 9 * (n * n) := countCandidates_length_le v
      have hstep : (countCandidates v).length * (v :: rest).length ≤ 9 * n * n * M.length := by
        calc (countCandidates v).length * (v :: rest).length
            ≤ (9 * (n * n)) * M.length := Nat.mul_le_mul hcands hlen_le
          _ = 9 * n * n * M.length := by ac_rfl
      have hrec' : countSynthesisWork ((v :: rest).map s.applyVec) ≤
          9 * n * n * M.length * (pot - 1) := by
        calc countSynthesisWork ((v :: rest).map s.applyVec)
            ≤ 9 * n * n * ((v :: rest).map s.applyVec).length *
                countPotential ((v :: rest).map s.applyVec) := hrec
          _ ≤ 9 * n * n * M.length * (pot - 1) := by
              rw [List.length_map]
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hlen_le) (by omega)
      have hpot_pos : 1 ≤ pot := by omega
      calc (countCandidates v).length * (v :: rest).length +
            countSynthesisWork ((v :: rest).map s.applyVec)
          ≤ 9 * n * n * M.length + 9 * n * n * M.length * (pot - 1) :=
            Nat.add_le_add hstep hrec'
        _ = 9 * n * n * M.length * (1 + (pot - 1)) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 9 * n * n * M.length * pot := by rw [Nat.add_sub_of_le hpot_pos]

/-- Explicit `O(n³ m²)` corollary (`main.tex:391`). -/
theorem countSynthesisWork_le_cubic {n : ℕ} (ps : List (PauliVec n)) :
    countSynthesisWork ps ≤ 9 * n ^ 3 * ps.length ^ 2 := by
  have h1 := countSynthesisWork_le ps
  have h2 : countPotential ps ≤ n * ps.length :=
    le_trans (countPotential_le_mul ps) (Nat.mul_le_mul_right _ (Nat.sub_le n 1))
  calc countSynthesisWork ps
      ≤ 9 * n * n * ps.length * countPotential ps := h1
    _ ≤ 9 * n * n * ps.length * (n * ps.length) := Nat.mul_le_mul_left _ h2
    _ = 9 * n ^ 3 * ps.length ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

/-! ### Non-degenerate `n = 4` witness -/

/-- Non-degenerate 4-qubit witness exercising `CountSynthesis` on three multi-qubit Pauli
operators (`X⊗X⊗Z⊗Z`, `Y⊗Y⊗I⊗Z`, `Z⊗I⊗X⊗Y`): strictly `{CNOT, H, √X}` Pauli network with
non-trivial CNOT count `1 ≤ cnotCount ≤ 9`. -/
theorem countSynthesis_witness_n4 :
    let ps : List (PauliVec 4) :=
      [⟨![false, false, true, true], ![true, true, false, false]⟩,
       ⟨![true, true, false, true], ![true, true, false, false]⟩,
       ⟨![true, false, false, true], ![false, false, true, true]⟩]
    IsPauliNetwork (countSynthesisNoS ps) ps ∧
      IsElementaryCircuit (countSynthesisNoS ps) ∧
      1 ≤ cnotCount (countSynthesisNoS ps) ∧
      cnotCount (countSynthesisNoS ps) ≤ 9 := by
  intro ps
  have hnonid : ∀ v ∈ ps, 1 ≤ v.supportSize := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  have hnet := countSynthesisNoS_isPauliNetwork ps hnonid
  have helem := countSynthesisNoS_isElementaryCircuit ps
  have hle : cnotCount (countSynthesisNoS ps) ≤ 9 := by
    simpa [ps] using countSynthesisNoS_cnotCount_le ps
  have hpos : 1 ≤ cnotCount (countSynthesisNoS ps) := by
    rw [countSynthesisNoS, cnotCount_chunkStepsToCircuitNoS]
    by_contra h0
    have hnil : countSynthesisSteps ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hred := countSynthesisSteps_reduces_all ps hnonid (ps.head (by simp [ps]))
      (List.head_mem _)
    obtain ⟨k, hk, hsupp⟩ := hred
    rw [hnil] at hk hsupp
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have h4 : (ps.head (by simp [ps])).supportSize = 4 := by decide
    simp only [List.take_zero, applyChunkSteps_nil] at hsupp
    omega
  exact ⟨hnet, helem, hpos, hle⟩

end Papers.arxiv_2404_03280
