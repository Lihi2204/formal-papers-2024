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

public import Papers.arxiv_2404_03280.Chunks

/-!
# Leading Identities (`CLI`), Score Function, No-SWAP Lemma, and Support Reduction

This module formalizes the score function and structural properties of single-CNOT chunks from
Section 3 (`main.tex:217-231`) of Timothée Goubault de Brugière and Simon Martiel,
*Faster and shorter synthesis of Hamiltonian simulation circuits* (`arXiv:2404.03280`).

## Main definitions

* `Papers.arxiv_2404_03280.leadingZeros`: count of leading `false` bits (`leading_0s`).
* `Papers.arxiv_2404_03280.cli`: `CLI(M, q) = min(leading_0s(M[q, :]), leading_0s(M[n+q, :]))`
  (`main.tex:219`).
* `Papers.arxiv_2404_03280.cliDelta`: signed change `CLI(D M D†, q) - CLI(M, q)`
  (`main.tex:220`).
* `Papers.arxiv_2404_03280.score`: `Score(M, D, i, j) = max (cliDelta i) (cliDelta j)`
  (`main.tex:230`).

## Main results

* `Papers.arxiv_2404_03280.chunk_no_swap`: no chunk in `𝒟` swaps `(non-I, I)` with `(I, non-I)`.
* `Papers.arxiv_2404_03280.cliDelta_exclusive_left` / `cliDelta_exclusive_right` and
  `Papers.arxiv_2404_03280.score_eq_add_of_pos`: exclusive CLI increase (`main.tex:227`).
* `Papers.arxiv_2404_03280.chunk_supportSize_behavior_of_cliDelta_left_pos` / `right_pos`:
  exact column-by-column support-size preservation below `CLI(M, q)` and strict `-1` drop at
  `CLI(M, q)`.
* `Papers.arxiv_2404_03280.exists_chunk_score_pos` and
  `Papers.arxiv_2404_03280.head_supportSize_reduction_of_score_pos`: every active qubit pair
  in the leading column admits a positive-score chunk, and any positive-score chunk reduces the
  leading column's support size by 1.
-/

public section

namespace Papers.arxiv_2404_03280

open Finset

/-! ### Leading identities `CLI(M, q)` and signed `Score` -/

/-- Number of leading `false` entries in a Boolean list (`leading_0s`, `main.tex:219`). -/
@[expose] def leadingZeros : List Bool → ℕ
  | [] => 0
  | false :: xs => leadingZeros xs + 1
  | true :: _ => 0

theorem leadingZeros_le_length (l : List Bool) : leadingZeros l ≤ l.length := by
  induction l with
  | nil => simp [leadingZeros]
  | cons b xs ih =>
    cases b
    · simp only [leadingZeros, List.length_cons]; omega
    · simp [leadingZeros]

/-- **Count of Leading Identities** (`main.tex:219`):
`CLI(M, q) = min(leading_0s(M[q, :]), leading_0s(M[n+q, :]))`. -/
@[expose] def cli {n : ℕ} (M : List (PauliVec n)) (q : Fin n) : ℕ :=
  min (leadingZeros (M.map fun v => v.z q)) (leadingZeros (M.map fun v => v.x q))

theorem cli_nil {n : ℕ} (q : Fin n) : cli ([] : List (PauliVec n)) q = 0 := by rfl

theorem cli_le_length {n : ℕ} (M : List (PauliVec n)) (q : Fin n) : cli M q ≤ M.length := by
  calc cli M q ≤ leadingZeros (M.map fun v => v.z q) := Nat.min_le_left _ _
    _ ≤ (M.map fun v => v.z q).length := leadingZeros_le_length _
    _ = M.length := List.length_map _

theorem cli_cons {n : ℕ} (v : PauliVec n) (M : List (PauliVec n)) (q : Fin n) :
    cli (v :: M) q = if v.isNonId q then 0 else cli M q + 1 := by
  cases hv : v.isNonId q with
  | true =>
    rcases (PauliVec.isNonId_eq_true_iff v q).mp hv with h | h <;>
      simp [cli, h, leadingZeros]
  | false =>
    obtain ⟨hz, hx⟩ := (PauliVec.isNonId_eq_false_iff v q).mp hv
    simp [cli, hz, hx, leadingZeros]

theorem isNonId_false_of_lt_cli {n : ℕ} {M : List (PauliVec n)} {q : Fin n} {k : ℕ}
    (hk : k < cli M q) :
    (M[k]'(lt_of_lt_of_le hk (cli_le_length M q))).isNonId q = false := by
  induction M generalizing k with
  | nil => simp [cli_nil] at hk
  | cons v rest ih =>
    rw [cli_cons] at hk
    by_cases hv : v.isNonId q = true
    · simp [hv] at hk
    · have hvf : v.isNonId q = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hk
      cases k with
      | zero => exact hvf
      | succ k' => exact ih (Nat.lt_of_succ_lt_succ hk)

theorem isNonId_true_at_cli {n : ℕ} {M : List (PauliVec n)} {q : Fin n}
    (hlt : cli M q < M.length) :
    (M[cli M q]'hlt).isNonId q = true := by
  induction M with
  | nil => simp [cli_nil] at hlt
  | cons v rest ih =>
    simp only [cli_cons] at hlt ⊢
    by_cases hv : v.isNonId q = true
    · simp only [hv, ↓reduceIte, List.getElem_cons_zero]
    · have hvf : v.isNonId q = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlt ⊢
      exact ih (Nat.lt_of_succ_lt_succ hlt)

theorem cli_eq_of_isNonId_eq {n : ℕ} {M₁ M₂ : List (PauliVec n)} {q : Fin n}
    (hlen : M₁.length = M₂.length)
    (heq : ∀ (k : ℕ) (h1 : k < M₁.length),
      (M₁[k]'h1).isNonId q = (M₂[k]'(hlen ▸ h1)).isNonId q) :
    cli M₁ q = cli M₂ q := by
  induction M₁ generalizing M₂ with
  | nil =>
    cases M₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons v₁ r₁ ih =>
    cases M₂ with
    | nil => simp at hlen
    | cons v₂ r₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 : v₁.isNonId q = v₂.isNonId q := heq 0 (Nat.zero_lt_succ _)
      rw [cli_cons, cli_cons, h0]
      split_ifs
      · rfl
      · congr 1
        exact ih hlen fun k hk => heq (k + 1) (Nat.succ_lt_succ hk)

theorem cli_eq_iff {n : ℕ} (M : List (PauliVec n)) (q : Fin n) (c : ℕ) :
    cli M q = c ↔
      ∃ hle : c ≤ M.length,
        (∀ (k : ℕ) (hk : k < c), (M[k]'(lt_of_lt_of_le hk hle)).isNonId q = false) ∧
        (∀ (hc : c < M.length), (M[c]'hc).isNonId q = true) := by
  constructor
  · rintro rfl
    exact ⟨cli_le_length M q, fun k hk => isNonId_false_of_lt_cli hk,
      fun hc => isNonId_true_at_cli hc⟩
  · rintro ⟨hle, hlt, hat⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have hclt : cli M q < M.length := lt_of_lt_of_le h1 hle
      have ht := isNonId_true_at_cli hclt
      have hf := hlt (cli M q) h1
      rw [hf] at ht
      exact absurd ht (by decide)
    · have hclt : c < M.length := lt_of_lt_of_le h2 (cli_le_length M q)
      have hf := isNonId_false_of_lt_cli h2
      have ht := hat hclt
      rw [ht] at hf
      exact absurd hf (by decide)

/-- Change in leading identities on qubit `q` when applying chunk `d` on `(i, j)`
(`main.tex:220`). -/
@[expose] def cliDelta {n : ℕ} (M : List (PauliVec n)) (d : Chunk) (i j : Fin n) (hij : i ≠ j)
    (q : Fin n) : ℤ :=
  (cli (M.map (d.applyVec i j hij)) q : ℤ) - (cli M q : ℤ)

/-- **Score function** (`main.tex:230`):
`Score(M, D, i, j) = max_{q ∈ {i, j}} (CLI(D^{(i,j)} M D^{(i,j)†}, q) - CLI(M, q))`. -/
@[expose] def score {n : ℕ} (M : List (PauliVec n)) (d : Chunk) (i j : Fin n) (hij : i ≠ j) : ℤ :=
  max (cliDelta M d i j hij i) (cliDelta M d i j hij j)

theorem cli_lt_of_cliDelta_pos {n : ℕ} {M : List (PauliVec n)} {d : Chunk} {i j q : Fin n}
    {hij : i ≠ j} (h : 0 < cliDelta M d i j hij q) :
    cli M q < cli (M.map (d.applyVec i j hij)) q := by
  simp only [cliDelta] at h; omega

theorem score_pos_iff {n : ℕ} {M : List (PauliVec n)} {d : Chunk} {i j : Fin n} {hij : i ≠ j} :
    0 < score M d i j hij ↔ 0 < cliDelta M d i j hij i ∨ 0 < cliDelta M d i j hij j := by
  simp only [score, lt_max_iff]

/-! ### No-SWAP Lemma and Exclusive CLI Increase -/

/-- **No-SWAP Lemma**: no single-CNOT chunk `d ∈ 𝒟` can map `(non-I, I)` to `(I, *)` or
`(I, non-I)` to `(*, I)`; it fixes `(I, I)` and leaves all qubits `k ∉ {i, j}` untouched. -/
theorem chunk_no_swap {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    (v.isNonId i = true → v.isNonId j = false → (d.applyVec i j hij v).isNonId i = true) ∧
    (v.isNonId i = false → v.isNonId j = true → (d.applyVec i j hij v).isNonId j = true) ∧
    (v.isNonId i = false → v.isNonId j = false →
      (d.applyVec i j hij v).isNonId i = false ∧ (d.applyVec i j hij v).isNonId j = false) ∧
    (∀ k : Fin n, k ≠ i → k ≠ j → (d.applyVec i j hij v).isNonId k = v.isNonId k) := by
  have hne : ∀ k : Fin n, k ≠ i → k ≠ j → (d.applyVec i j hij v).isNonId k = v.isNonId k :=
    fun k hki hkj => PauliVec.isNonId_congr (d.applyVec_ne hij hki hkj v).1
      (d.applyVec_ne hij hki hkj v).2
  have h123 :
      (v.isNonId i = true → v.isNonId j = false → (d.applyVec i j hij v).isNonId i = true) ∧
      (v.isNonId i = false → v.isNonId j = true → (d.applyVec i j hij v).isNonId j = true) ∧
      (v.isNonId i = false → v.isNonId j = false →
        (d.applyVec i j hij v).isNonId i = false ∧ (d.applyVec i j hij v).isNonId j = false) := by
    rcases d with ⟨c, t⟩
    let w : PauliVec n := c.applyVec i (t.applyVec j v)
    have hwi : w.isNonId i = v.isNonId i := by
      dsimp only [w]
      rw [c.applyVec_isNonId, t.applyVec_isNonId]
    have hwj : w.isNonId j = v.isNonId j := by
      dsimp only [w]
      rw [c.applyVec_isNonId, t.applyVec_isNonId]
    rw [Chunk.applyVec_mk]
    change (v.isNonId i = true → v.isNonId j = false → (conjCnot i j hij w).isNonId i = true) ∧
      (v.isNonId i = false → v.isNonId j = true → (conjCnot i j hij w).isNonId j = true) ∧
      (v.isNonId i = false → v.isNonId j = false →
        (conjCnot i j hij w).isNonId i = false ∧ (conjCnot i j hij w).isNonId j = false)
    rw [← hwi, ← hwj]
    simp only [PauliVec.isNonId_eq_true_iff, PauliVec.isNonId_eq_false_iff,
      conjCnot_z, conjCnot_x, hij, hij.symm, ↓reduceIte]
    cases w.z i <;> cases w.x i <;> cases w.z j <;> cases w.x j <;> decide
  exact ⟨h123.1, h123.2.1, h123.2.2, hne⟩

/-- Invertibility helper: a chunk `d` never maps a non-trivial pair on `{i, j}` to `(I, I)`. -/
theorem chunk_nonId_pair_preserved {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j)
    (v : PauliVec n) (h : v.isNonId i = true ∨ v.isNonId j = true) :
    (d.applyVec i j hij v).isNonId i = true ∨ (d.applyVec i j hij v).isNonId j = true := by
  rcases d with ⟨c, t⟩
  let w : PauliVec n := c.applyVec i (t.applyVec j v)
  have hwi : w.isNonId i = v.isNonId i := by
    dsimp only [w]
    rw [c.applyVec_isNonId, t.applyVec_isNonId]
  have hwj : w.isNonId j = v.isNonId j := by
    dsimp only [w]
    rw [c.applyVec_isNonId, t.applyVec_isNonId]
  rw [← hwi, ← hwj] at h
  rw [Chunk.applyVec_mk]
  change (conjCnot i j hij w).isNonId i = true ∨ (conjCnot i j hij w).isNonId j = true
  simp only [PauliVec.isNonId_eq_true_iff, conjCnot_z, conjCnot_x, hij, hij.symm, ↓reduceIte] at h ⊢
  cases hzi : w.z i <;> cases hxi : w.x i <;> cases hzj : w.z j <;> cases hxj : w.x j <;>
    simp [hzi, hxi, hzj, hxj] at h ⊢

/-- **Exclusive CLI Increase Theorem (left qubit, `main.tex:227`)**: if applying chunk `d` on
`(i, j)` strictly increases `CLI` on qubit `i`, then `CLI(M, j) ≤ CLI(M, i)` and `CLI` on qubit
`j` is unchanged (`cliDelta = 0`). -/
theorem cliDelta_exclusive_left {n : ℕ} (M : List (PauliVec n)) (d : Chunk) (i j : Fin n)
    (hij : i ≠ j) (hi : 0 < cliDelta M d i j hij i) :
    cli M j ≤ cli M i ∧ cliDelta M d i j hij j = 0 := by
  let M' := M.map (d.applyVec i j hij)
  have hi_lt : cli M i < cli M' i := by
    simp only [cliDelta] at hi; dsimp only [M']; omega
  have hai_lt : cli M i < M.length := lt_of_lt_of_le hi_lt (by
    simpa [M'] using cli_le_length M' i)
  have hvi : (M[cli M i]'hai_lt).isNonId i = true := isNonId_true_at_cli hai_lt
  have hvi' : (d.applyVec i j hij (M[cli M i]'hai_lt)).isNonId i = false := by
    have h1 := isNonId_false_of_lt_cli hi_lt
    simpa [M'] using h1
  have hvj : (M[cli M i]'hai_lt).isNonId j = true := by
    cases h : (M[cli M i]'hai_lt).isNonId j with
    | true => rfl
    | false =>
      have hbad := (chunk_no_swap d i j hij (M[cli M i]'hai_lt)).1 hvi h
      rw [hvi'] at hbad
      exact absurd hbad (by decide)
  have hle : cli M j ≤ cli M i := by
    by_contra hgt
    push Not at hgt
    have hf := isNonId_false_of_lt_cli hgt
    rw [hvj] at hf
    exact absurd hf (by decide)
  refine ⟨hle, ?_⟩
  have hcj_eq : cli M' j = cli M j := by
    rw [cli_eq_iff]
    refine ⟨by simpa [M'] using cli_le_length M j, fun k hk => ?_, fun hlt => ?_⟩
    · have hkM : k < M.length := lt_of_lt_of_le hk (cli_le_length M j)
      have hki : k < cli M i := lt_of_lt_of_le hk hle
      have h1 := isNonId_false_of_lt_cli hki
      have h2 := isNonId_false_of_lt_cli hk
      simpa [M'] using ((chunk_no_swap d i j hij (M[k]'hkM)).2.2.1 h1 h2).2
    · have hltM : cli M j < M.length := by simpa [M'] using hlt
      have hvj_at : (M[cli M j]'hltM).isNonId j = true := isNonId_true_at_cli hltM
      rcases lt_or_eq_of_le hle with hlt_ij | heq_ij
      · have hvi_at : (M[cli M j]'hltM).isNonId i = false := isNonId_false_of_lt_cli hlt_ij
        simpa [M'] using (chunk_no_swap d i j hij (M[cli M j]'hltM)).2.1 hvi_at hvj_at
      · have hvj' : (d.applyVec i j hij (M[cli M i]'hai_lt)).isNonId j = true := by
          rcases chunk_nonId_pair_preserved d i j hij (M[cli M i]'hai_lt) (Or.inl hvi) with h | h
          · rw [hvi'] at h; exact absurd h (by decide)
          · exact h
        simpa [M', heq_ij] using hvj'
  simp only [cliDelta, M'] at hcj_eq ⊢
  omega

/-- **Exclusive CLI Increase Theorem (right qubit, `main.tex:227`)**: symmetric statement when
`CLI` strictly increases on qubit `j`. -/
theorem cliDelta_exclusive_right {n : ℕ} (M : List (PauliVec n)) (d : Chunk) (i j : Fin n)
    (hij : i ≠ j) (hj : 0 < cliDelta M d i j hij j) :
    cli M i ≤ cli M j ∧ cliDelta M d i j hij i = 0 := by
  let M' := M.map (d.applyVec i j hij)
  have hj_lt : cli M j < cli M' j := by
    simp only [cliDelta] at hj; dsimp only [M']; omega
  have haj_lt : cli M j < M.length := lt_of_lt_of_le hj_lt (by
    simpa [M'] using cli_le_length M' j)
  have hvj : (M[cli M j]'haj_lt).isNonId j = true := isNonId_true_at_cli haj_lt
  have hvj' : (d.applyVec i j hij (M[cli M j]'haj_lt)).isNonId j = false := by
    have h1 := isNonId_false_of_lt_cli hj_lt
    simpa [M'] using h1
  have hvi : (M[cli M j]'haj_lt).isNonId i = true := by
    cases h : (M[cli M j]'haj_lt).isNonId i with
    | true => rfl
    | false =>
      have hbad := (chunk_no_swap d i j hij (M[cli M j]'haj_lt)).2.1 h hvj
      rw [hvj'] at hbad
      exact absurd hbad (by decide)
  have hle : cli M i ≤ cli M j := by
    by_contra hgt
    push Not at hgt
    have hf := isNonId_false_of_lt_cli hgt
    rw [hvi] at hf
    exact absurd hf (by decide)
  refine ⟨hle, ?_⟩
  have hci_eq : cli M' i = cli M i := by
    rw [cli_eq_iff]
    refine ⟨by simpa [M'] using cli_le_length M i, fun k hk => ?_, fun hlt => ?_⟩
    · have hkM : k < M.length := lt_of_lt_of_le hk (cli_le_length M i)
      have hkj : k < cli M j := lt_of_lt_of_le hk hle
      have h1 := isNonId_false_of_lt_cli hk
      have h2 := isNonId_false_of_lt_cli hkj
      simpa [M'] using ((chunk_no_swap d i j hij (M[k]'hkM)).2.2.1 h1 h2).1
    · have hltM : cli M i < M.length := by simpa [M'] using hlt
      have hvi_at : (M[cli M i]'hltM).isNonId i = true := isNonId_true_at_cli hltM
      rcases lt_or_eq_of_le hle with hlt_ji | heq_ji
      · have hvj_at : (M[cli M i]'hltM).isNonId j = false := isNonId_false_of_lt_cli hlt_ji
        simpa [M'] using (chunk_no_swap d i j hij (M[cli M i]'hltM)).1 hvi_at hvj_at
      · have hvi' : (d.applyVec i j hij (M[cli M j]'haj_lt)).isNonId i = true := by
          rcases chunk_nonId_pair_preserved d i j hij (M[cli M j]'haj_lt) (Or.inr hvj) with h | h
          · exact h
          · rw [hvj'] at h; exact absurd h (by decide)
        simpa [M', heq_ji] using hvi'
  simp only [cliDelta, M'] at hci_eq ⊢
  omega

/-- Whenever `score M d i j hij > 0`, the maximum equals the sum (`main.tex:227`). -/
theorem score_eq_add_of_pos {n : ℕ} (M : List (PauliVec n)) (d : Chunk) (i j : Fin n)
    (hij : i ≠ j) (hpos : 0 < score M d i j hij) :
    score M d i j hij = cliDelta M d i j hij i + cliDelta M d i j hij j := by
  simp only [score, lt_max_iff] at hpos ⊢
  rcases hpos with hi | hj
  · have h0 := (cliDelta_exclusive_left M d i j hij hi).2
    rw [h0, add_zero, max_eq_left (le_of_lt hi)]
  · have h0 := (cliDelta_exclusive_right M d i j hij hj).2
    rw [h0, zero_add, max_eq_right (le_of_lt hj)]

/-- Clarifying witness for `main.tex:227`: when neither qubit increases `CLI` (`score = 0`), one
qubit can decrease `CLI` (`Δ_j = -1`) while the other stays at `0` (`Δ_i = 0`), so
`Δ_i + Δ_j = -1 < 0 = max(Δ_i, Δ_j)`. -/
theorem cliDelta_add_lt_max_when_nonpos :
    let M : List (PauliVec 2) := [⟨![false, false], ![true, false]⟩]
    let d : Chunk := ⟨.id, .id⟩
    score M d 0 1 (by decide) = 0 ∧
      cliDelta M d 0 1 (by decide) 0 + cliDelta M d 0 1 (by decide) 1 = -1 := by
  decide

/-! ### Support-size reduction and positive-score existence -/

/-- Exact 2-qubit weight decomposition: the support size difference when applying `d` on `(i, j)`
depends solely on `{i, j}`. -/
theorem chunk_supportSize_change {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j)
    (v : PauliVec n) :
    (d.applyVec i j hij v).supportSize +
        (if v.isNonId i then 1 else 0) + (if v.isNonId j then 1 else 0) =
      v.supportSize +
        (if (d.applyVec i j hij v).isNonId i then 1 else 0) +
        (if (d.applyVec i j hij v).isNonId j then 1 else 0) := by
  have hrest :
      (((Finset.univ.erase i).erase j).filter fun k => (d.applyVec i j hij v).isNonId k = true) =
      (((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true) := by
    refine Finset.filter_congr fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [(chunk_no_swap d i j hij v).2.2.2 k hki hkj]
  rw [PauliVec.supportSize_split_pair (d.applyVec i j hij v) hij,
    PauliVec.supportSize_split_pair v hij, hrest]
  omega

/-- **Support-size effect of a positive-CLI step (left qubit)**: if `cliDelta M d i j hij i > 0`
with `a = cli M i`, then:
- for every `k < a`, `(d.applyVec i j hij (M[k])).supportSize = (M[k]).supportSize`;
- at `k = a`, `(d.applyVec i j hij (M[a])).supportSize + 1 = (M[a]).supportSize`. -/
theorem chunk_supportSize_behavior_of_cliDelta_left_pos {n : ℕ} (M : List (PauliVec n)) (d : Chunk)
    (i j : Fin n) (hij : i ≠ j) (hi : 0 < cliDelta M d i j hij i) :
    (∀ (k : ℕ) (hk : k < cli M i),
      (d.applyVec i j hij (M[k]'(lt_of_lt_of_le hk (cli_le_length M i)))).supportSize =
        (M[k]'(lt_of_lt_of_le hk (cli_le_length M i))).supportSize) ∧
    (∀ (ha : cli M i < M.length),
      (d.applyVec i j hij (M[cli M i]'ha)).supportSize + 1 = (M[cli M i]'ha).supportSize) := by
  let M' := M.map (d.applyVec i j hij)
  have hi_lt : cli M i < cli M' i := by simp only [cliDelta] at hi; dsimp only [M']; omega
  constructor
  · intro k hk
    have hkM : k < M.length := lt_of_lt_of_le hk (cli_le_length M i)
    have hvi : (M[k]'hkM).isNonId i = false := isNonId_false_of_lt_cli hk
    have hvi' : (d.applyVec i j hij (M[k]'hkM)).isNonId i = false := by
      have h1 := isNonId_false_of_lt_cli (lt_trans hk hi_lt)
      simpa [M'] using h1
    have hvj_eq : (d.applyVec i j hij (M[k]'hkM)).isNonId j = (M[k]'hkM).isNonId j := by
      cases hvj : (M[k]'hkM).isNonId j with
      | false => exact ((chunk_no_swap d i j hij (M[k]'hkM)).2.2.1 hvi hvj).2
      | true => exact (chunk_no_swap d i j hij (M[k]'hkM)).2.1 hvi hvj
    have hchg := chunk_supportSize_change d i j hij (M[k]'hkM)
    rw [hvi, hvi', hvj_eq] at hchg
    omega
  · intro ha
    have hvi : (M[cli M i]'ha).isNonId i = true := isNonId_true_at_cli ha
    have hvi' : (d.applyVec i j hij (M[cli M i]'ha)).isNonId i = false := by
      have h1 := isNonId_false_of_lt_cli hi_lt
      simpa [M'] using h1
    have hvj : (M[cli M i]'ha).isNonId j = true := by
      cases h : (M[cli M i]'ha).isNonId j with
      | true => rfl
      | false =>
        have hbad := (chunk_no_swap d i j hij (M[cli M i]'ha)).1 hvi h
        rw [hvi'] at hbad
        exact absurd hbad (by decide)
    have hvj' : (d.applyVec i j hij (M[cli M i]'ha)).isNonId j = true := by
      rcases chunk_nonId_pair_preserved d i j hij (M[cli M i]'ha) (Or.inl hvi) with h | h
      · rw [hvi'] at h; exact absurd h (by decide)
      · exact h
    have hchg := chunk_supportSize_change d i j hij (M[cli M i]'ha)
    rw [hvi, hvi', hvj, hvj'] at hchg
    simp only [Bool.false_eq_true, ↓reduceIte] at hchg
    omega

/-- Symmetric support-size behavior when `cliDelta M d i j hij j > 0`. -/
theorem chunk_supportSize_behavior_of_cliDelta_right_pos {n : ℕ} (M : List (PauliVec n))
    (d : Chunk) (i j : Fin n) (hij : i ≠ j) (hj : 0 < cliDelta M d i j hij j) :
    (∀ (k : ℕ) (hk : k < cli M j),
      (d.applyVec i j hij (M[k]'(lt_of_lt_of_le hk (cli_le_length M j)))).supportSize =
        (M[k]'(lt_of_lt_of_le hk (cli_le_length M j))).supportSize) ∧
    (∀ (ha : cli M j < M.length),
      (d.applyVec i j hij (M[cli M j]'ha)).supportSize + 1 = (M[cli M j]'ha).supportSize) := by
  let M' := M.map (d.applyVec i j hij)
  have hj_lt : cli M j < cli M' j := by simp only [cliDelta] at hj; dsimp only [M']; omega
  constructor
  · intro k hk
    have hkM : k < M.length := lt_of_lt_of_le hk (cli_le_length M j)
    have hvj : (M[k]'hkM).isNonId j = false := isNonId_false_of_lt_cli hk
    have hvj' : (d.applyVec i j hij (M[k]'hkM)).isNonId j = false := by
      have h1 := isNonId_false_of_lt_cli (lt_trans hk hj_lt)
      simpa [M'] using h1
    have hvi_eq : (d.applyVec i j hij (M[k]'hkM)).isNonId i = (M[k]'hkM).isNonId i := by
      cases hvi : (M[k]'hkM).isNonId i with
      | false => exact ((chunk_no_swap d i j hij (M[k]'hkM)).2.2.1 hvi hvj).1
      | true => exact (chunk_no_swap d i j hij (M[k]'hkM)).1 hvi hvj
    have hchg := chunk_supportSize_change d i j hij (M[k]'hkM)
    rw [hvj, hvj', hvi_eq] at hchg
    omega
  · intro ha
    have hvj : (M[cli M j]'ha).isNonId j = true := isNonId_true_at_cli ha
    have hvj' : (d.applyVec i j hij (M[cli M j]'ha)).isNonId j = false := by
      have h1 := isNonId_false_of_lt_cli hj_lt
      simpa [M'] using h1
    have hvi : (M[cli M j]'ha).isNonId i = true := by
      cases h : (M[cli M j]'ha).isNonId i with
      | true => rfl
      | false =>
        have hbad := (chunk_no_swap d i j hij (M[cli M j]'ha)).2.1 h hvj
        rw [hvj'] at hbad
        exact absurd hbad (by decide)
    have hvi' : (d.applyVec i j hij (M[cli M j]'ha)).isNonId i = true := by
      rcases chunk_nonId_pair_preserved d i j hij (M[cli M j]'ha) (Or.inr hvj) with h | h
      · exact h
      · rw [hvj'] at h; exact absurd h (by decide)
    have hchg := chunk_supportSize_change d i j hij (M[cli M j]'ha)
    rw [hvi, hvi', hvj, hvj'] at hchg
    simp only [Bool.false_eq_true, ↓reduceIte] at hchg
    omega

/-- **Existence of a positive-score chunk**: whenever the leading operator `v` has both `i` and
`j` in its support (`i ≠ j`), there exists a chunk `d ∈ 𝒟` such that `d.applyVec i j hij v`
clears qubit `i`. -/
theorem exists_chunk_reducing_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n)
    (hi : v.isNonId i = true) (hj : v.isNonId j = true) :
    ∃ d : Chunk, (d.applyVec i j hij v).isNonId i = false := by
  let c : ControlGate :=
    match v.z i, v.x i with
    | true, false => .id
    | false, true => .H
    | true, true => .sqrtX
    | false, false => .id
  let t : TargetGate :=
    match v.z j, v.x j with
    | true, false => .id
    | false, true => .H
    | true, true => .id
    | false, false => .id
  refine ⟨⟨c, t⟩, ?_⟩
  rw [Chunk.applyVec_mk, PauliVec.isNonId_eq_false_iff]
  simp only [conjCnot_z, conjCnot_x, hij, ↓reduceIte]
  have hci : (c.applyVec i (t.applyVec j v)).z i = true ∧
      (c.applyVec i (t.applyVec j v)).x i = false := by
    have ht_i : (t.applyVec j v).z i = v.z i ∧ (t.applyVec j v).x i = v.x i := t.applyVec_ne hij v
    rw [PauliVec.isNonId_eq_true_iff] at hi
    cases hzi : v.z i <;> cases hxi : v.x i <;>
      simp [c, hzi, hxi, ControlGate.applyVec_id, ControlGate.applyVec_H,
        ControlGate.applyVec_sqrtX, ht_i.1, ht_i.2] at hi ⊢
  have htj : (c.applyVec i (t.applyVec j v)).z j = true := by
    rw [(c.applyVec_ne hij.symm _).1]
    rw [PauliVec.isNonId_eq_true_iff] at hj
    cases hzj : v.z j <;> cases hxj : v.x j <;>
      simp [t, hzj, hxj, TargetGate.applyVec_id, TargetGate.applyVec_H] at hj ⊢
  rw [hci.1, hci.2, htj]
  exact ⟨rfl, rfl⟩

/-- Corollary: for any non-empty table `v :: rest` with `i ≠ j` in `v.support`, there exists
`d ∈ 𝒟` with `1 ≤ score (v :: rest) d i j hij`. -/
theorem exists_chunk_score_pos {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n)
    (rest : List (PauliVec n)) (hi : v.isNonId i = true) (hj : v.isNonId j = true) :
    ∃ d : Chunk, 1 ≤ score (v :: rest) d i j hij := by
  obtain ⟨d, hd⟩ := exists_chunk_reducing_pair i j hij v hi hj
  refine ⟨d, ?_⟩
  have hcli0 : cli (v :: rest) i = 0 := by rw [cli_cons, hi]; rfl
  have hcli1 : 1 ≤ cli ((v :: rest).map (d.applyVec i j hij)) i := by
    simp only [List.map_cons, cli_cons, hd, Bool.false_eq_true, ↓reduceIte]
    omega
  have hdelta : 1 ≤ cliDelta (v :: rest) d i j hij i := by
    simp only [cliDelta, hcli0]; omega
  exact le_trans hdelta (le_max_left _ _)

/-- Whenever `v` has `i ≠ j` in its support and `score (v :: rest) d i j hij > 0`, applying `d`
strictly reduces `v.supportSize` by exactly `1`. -/
theorem head_supportSize_reduction_of_score_pos {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (v : PauliVec n) (rest : List (PauliVec n)) (hi : v.isNonId i = true) (hj : v.isNonId j = true)
    (d : Chunk) (hpos : 0 < score (v :: rest) d i j hij) :
    (d.applyVec i j hij v).supportSize + 1 = v.supportSize := by
  have hcli_i : cli (v :: rest) i = 0 := by rw [cli_cons, hi]; rfl
  have hcli_j : cli (v :: rest) j = 0 := by rw [cli_cons, hj]; rfl
  simp only [score, lt_max_iff] at hpos
  rcases hpos with h1 | h2
  · have hbeh := (chunk_supportSize_behavior_of_cliDelta_left_pos (v :: rest) d i j hij h1).2
      (by rw [hcli_i]; exact Nat.zero_lt_succ _)
    simpa [hcli_i] using hbeh
  · have hbeh := (chunk_supportSize_behavior_of_cliDelta_right_pos (v :: rest) d i j hij h2).2
      (by rw [hcli_j]; exact Nat.zero_lt_succ _)
    simpa [hcli_j] using hbeh

end Papers.arxiv_2404_03280
