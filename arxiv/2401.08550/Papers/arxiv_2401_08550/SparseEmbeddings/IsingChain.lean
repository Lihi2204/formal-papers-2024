module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Defs

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# Bitstring, Pauli-String, and Ising-Chain Spectral Infrastructure

Provides shared computational-basis bit encodings (`codeBits`), multi-qubit Pauli-`X` intervals
(`pauliXRange`), Pauli-`Z` product formulas, symplectic-weight interval bounds, and the exact
domain-wall parity spectral analyses for open and antiperiodic 1D Ising chains used by the unary,
antiferromagnetic, circulant, and one-hot embeddings.

## Main declarations

- `Papers.«arxiv-2401.08550».codeBits`, `pauliXRange`.
- `Papers.«arxiv-2401.08550».hasMaxPauliWeight_sum`, `offdiag_double_sum_eval`.
- `Papers.«arxiv-2401.08550».pauliZAt_mul_pauliZAt_apply`, `isHermitian_pauliZAt_mul`,
  `pauliXRange_mul_pauliXAt_eq`, `pauliXRange_mul_pauliYAt_eq`, `isHermitian_pauliHermOp`,
  `pauliHermOp_interval_weight_le`.
- `Papers.«arxiv-2401.08550».isingChainEnergy`, `isingChainEnergy_analysis`,
  `circIsingEnergy`, `circIsingEnergy_analysis`.

## Source correspondence

Supports the penalty-Hamiltonian spectral gaps and off-diagonal Pauli-string matrix-element
evaluations in `arXiv:2401.08550v1` (`appendix.tex:315-828`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Bit-string, spin, and Pauli-string helpers -/

/-- Little-endian `q`-bit computational-basis string encoded by natural number `w`. -/
def codeBits (q w : ℕ) : QubitBasis q :=
  fun i ↦ if Nat.testBit w i.1 then 1 else 0

theorem codeBits_def (q w : ℕ) :
    codeBits q w = fun i ↦ if Nat.testBit w i.1 then 1 else 0 := by
  unfold codeBits; rfl

@[simp, grind =] theorem codeBits_apply (q w : ℕ) (i : Fin q) :
    codeBits q w i = if Nat.testBit w i.1 then 1 else 0 := by
  unfold codeBits; rfl

/-- Ordered Pauli-`X` string `X_{hi-1} * ... * X_{lo}` on `q` qubits. -/
def pauliXRange {q : ℕ} (lo : ℕ) : ℕ → QubitOp q
  | 0 => 1
  | k + 1 =>
    if h : lo ≤ k ∧ k < q then pauliXAt ⟨k, h.2⟩ * pauliXRange lo k
    else pauliXRange lo k

@[simp] theorem pauliXRange_zero {q : ℕ} (lo : ℕ) : pauliXRange (q := q) lo 0 = 1 := by
  unfold pauliXRange; rfl

theorem pauliXRange_succ {q : ℕ} (lo k : ℕ) :
    pauliXRange (q := q) lo (k + 1) =
      if h : lo ≤ k ∧ k < q then pauliXAt ⟨k, h.2⟩ * pauliXRange lo k
      else pauliXRange lo k := by
  rw [pauliXRange]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

/-- Every `x : ZMod 2` yields `(-1 : ℝ) ^ x.val ∈ {1, -1}`. -/
theorem neg_one_pow_val_cases (x : ZMod 2) :
    (-1 : ℝ) ^ x.val = 1 ∨ (-1 : ℝ) ^ x.val = -1 := by
  rcases zmod2_cases x with rfl | rfl
  · left; norm_num [show (0 : ZMod 2).val = 0 by rfl]
  · right; norm_num [show (1 : ZMod 2).val = 1 by rfl]

/-- `(-1 : ℝ) ^ x.val = (-1 : ℝ) ^ y.val ↔ x = y` for `x, y : ZMod 2`. -/
theorem neg_one_pow_val_eq_iff (x y : ZMod 2) :
    (-1 : ℝ) ^ x.val = (-1 : ℝ) ^ y.val ↔ x = y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · simp
  · constructor <;> intro h
    · exfalso; norm_num [show (0 : ZMod 2).val = 0 by rfl, show (1 : ZMod 2).val = 1 by rfl] at h
    · exfalso; exact absurd h (by decide)
  · constructor <;> intro h
    · exfalso; norm_num [show (0 : ZMod 2).val = 0 by rfl, show (1 : ZMod 2).val = 1 by rfl] at h
    · exfalso; exact absurd h (by decide)
  · simp

/-- Finite sums preserve `HasMaxPauliWeight w`. -/
theorem hasMaxPauliWeight_sum {q w : ℕ} {α : Type*} (s : Finset α) (f : α → QubitOp q)
    (hf : ∀ a ∈ s, HasMaxPauliWeight w (f a)) : HasMaxPauliWeight w (∑ a ∈ s, f a) :=
  Finset.sum_induction f (HasMaxPauliWeight w) (fun _ _ h1 h2 ↦ hasMaxPauliWeight_add h1 h2)
    (hasMaxPauliWeight_zero w) hf

/-- Off-diagonal upper-triangular double sum selector evaluated at `(l, m)`. -/
theorem offdiag_double_sum_eval {n : ℕ} {l m : Fin n} (F : Fin n → Fin n → ℂ)
    (A : TargetOp (Fin n))
    (hF : ∀ j k : Fin n, F j k =
      if (j.1 < k.1) ∧ ((j = l ∧ k = m) ∨ (j = m ∧ k = l)) then A l m else 0) :
    ∑ j : Fin n, ∑ k : Fin n, F j k = if l = m then 0 else A l m := by
  simp_rw [hF]
  have hp : ∀ a b : Fin n, a.1 < b.1 →
      (∀ j k : Fin n, ((j = l ∧ k = m) ∨ (j = m ∧ k = l)) ↔
        ((j = a ∧ k = b) ∨ (j = b ∧ k = a))) →
      ∑ j : Fin n, ∑ k : Fin n,
        (if (j.1 < k.1) ∧ ((j = l ∧ k = m) ∨ (j = m ∧ k = l)) then A l m else 0) =
      A l m := fun a b hab hiff ↦ by
    have hne : a ≠ b := fun h ↦ by subst h; omega
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [(hiff a b).mpr (Or.inl ⟨rfl, rfl⟩), hab]
    · intro k _ hk; split_ifs with hc
      · rcases (hiff a k).mp hc.2 with ⟨_, rfl⟩ | ⟨hab', _⟩
        · exact absurd rfl hk
        · exact absurd hab' hne
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ b) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs with hc
      · rcases (hiff j k).mp hc.2 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hj
        · exact absurd hc.1 (by omega)
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ a) h
  rcases lt_trichotomy l.1 m.1 with hlm | hlm | hlm
  · have hne : l ≠ m := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    exact hp l m hlm (fun _ _ ↦ Iff.rfl)
  · simp only [Fin.ext hlm, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hc
    · rcases hc.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hc.1 (Nat.lt_irrefl _)
    · rfl
  · have hne : l ≠ m := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    exact hp m l hlm (fun _ _ ↦ or_comm)

/-- Matrix entry of `pauliZAt i * pauliZAt j`. -/
theorem pauliZAt_mul_pauliZAt_apply {q : ℕ} (i j : Fin q) (σ τ : QubitBasis q) :
    (pauliZAt i * pauliZAt j) σ τ =
      if σ = τ then ((-1 : ℂ) ^ (σ i).val * (-1 : ℂ) ^ (σ j).val) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single σ]
  · by_cases hst : σ = τ
    · subst hst; simp [pauliZAt_apply]
    · simp [pauliZAt_apply, hst]
  · intro ρ _ hρ; simp [pauliZAt_apply, Ne.symm hρ]
  · intro hi; exact absurd (Finset.mem_univ σ) hi

/-- `pauliZAt i * pauliZAt j` is Hermitian. -/
theorem isHermitian_pauliZAt_mul {q : ℕ} (i j : Fin q) :
    (pauliZAt i * pauliZAt j).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, pauliZAt_mul_pauliZAt_apply]
  split_ifs with h1 h2 h2
  · subst h1; simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

private lemma pauliXRange_eq_pauliOp {q : ℕ} (lo hi : ℕ) :
    pauliXRange (q := q) lo hi =
      Matrix.pauliOp (fun m : Fin q ↦ if lo ≤ m.1 ∧ m.1 < hi then 1 else 0) 0 := by
  induction hi with
  | zero =>
    have ha : (fun m : Fin q ↦ if lo ≤ m.1 ∧ m.1 < 0 then (1 : ZMod 2) else 0) = 0 := by
      ext m; simp
    rw [ha]; ext σ τ
    simp [pauliXRange_zero, Matrix.one_apply, Matrix.pauliOp_apply, ZMod.val_zero]
  | succ k ih =>
    rw [pauliXRange_succ]
    split_ifs with h
    · rw [ih, pauliXAt_def, Matrix.pauliHermOp_eq_smul_pauliOp]
      simp only [Pi.zero_apply, mul_zero, ZMod.val_zero, Finset.sum_const_zero, pow_zero,
        one_smul, Matrix.pauliOp_mul, zero_dotProduct, add_zero]
      congr 1; ext m
      simp only [Pi.add_apply, Pi.single_apply]
      by_cases hm : m.1 = k
      · have hmk : m = ⟨k, h.2⟩ := Fin.ext hm
        rw [hmk]
        simp only [h.1, Nat.lt_irrefl, and_false, ↓reduceIte, Nat.lt_succ_self, and_self, add_zero]
      · have hne : m ≠ ⟨k, h.2⟩ := fun h' ↦ hm (congrArg Fin.val h')
        simp only [hne, ↓reduceIte, zero_add]
        by_cases h1 : lo ≤ m.1 ∧ m.1 < k
        · simp [h1, show m.1 < k + 1 by omega]
        · have h2 : ¬ (lo ≤ m.1 ∧ m.1 < k + 1) := by omega
          simp only [h1, h2, ↓reduceIte]
    · rw [ih]; congr 1; ext m
      by_cases h1 : lo ≤ m.1 ∧ m.1 < k
      · simp [h1, show m.1 < k + 1 by omega]
      · have h2 : ¬ (lo ≤ m.1 ∧ m.1 < k + 1) := by omega
        simp only [h1, h2, ↓reduceIte]

/-- Expresses `pauliXRange (j + 1) k * pauliXAt j` as a single Hermitian Pauli string. -/
theorem pauliXRange_mul_pauliXAt_eq {q : ℕ} {j k : ℕ} (hjk : j < k) (hk : k ≤ q) :
    pauliXRange (q := q) (j + 1) k * pauliXAt ⟨j, by omega⟩ =
      Matrix.pauliHermOp (fun m : Fin q ↦ if j ≤ m.1 ∧ m.1 < k then 1 else 0) 0 := by
  rw [pauliXRange_eq_pauliOp, pauliXAt_def, Matrix.pauliHermOp_eq_smul_pauliOp,
    Matrix.pauliHermOp_eq_smul_pauliOp]
  simp only [Pi.zero_apply, mul_zero, ZMod.val_zero, Finset.sum_const_zero, pow_zero, one_smul,
    Matrix.pauliOp_mul, zero_dotProduct, add_zero]
  congr 1; ext m
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases hm : m.1 = j
  · have hmj : m = ⟨j, by omega⟩ := Fin.ext hm
    rw [hmj]
    simp [hjk]
  · have hne : m ≠ ⟨j, by omega⟩ := fun h ↦ hm (congrArg Fin.val h)
    simp only [hne, ↓reduceIte, add_zero]
    by_cases h1 : j + 1 ≤ m.1 ∧ m.1 < k
    · simp [h1, show j ≤ m.1 by omega]
    · have h2 : ¬ (j ≤ m.1 ∧ m.1 < k) := by omega
      simp only [h1, h2, ↓reduceIte]

/-- Expresses `pauliXRange (j + 1) k * pauliYAt j` as a single Hermitian Pauli string. -/
theorem pauliXRange_mul_pauliYAt_eq {q : ℕ} {j k : ℕ} (hjk : j < k) (hk : k ≤ q) :
    pauliXRange (q := q) (j + 1) k * pauliYAt ⟨j, by omega⟩ =
      Matrix.pauliHermOp (fun m : Fin q ↦ if j ≤ m.1 ∧ m.1 < k then 1 else 0)
        (Pi.single ⟨j, by omega⟩ 1) := by
  have hjlt : j < q := by omega
  let jidx : Fin q := ⟨j, hjlt⟩
  let b : QubitBasis q := Pi.single jidx 1
  have hsum_rhs : ∑ m : Fin q,
      ((if j ≤ m.1 ∧ m.1 < k then (1 : ZMod 2) else 0) * b m).val = 1 := by
    rw [Finset.sum_eq_single jidx (fun m _ hm ↦ by simp [b, Pi.single_eq_of_ne hm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [b, jidx, hjk, show (1 : ZMod 2).val = 1 by rfl]
  have hsum_lhs : ∑ m : Fin q, (b m * b m).val = 1 := by
    rw [Finset.sum_eq_single jidx (fun m _ hm ↦ by simp [b, Pi.single_eq_of_ne hm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [b, show (1 : ZMod 2).val = 1 by rfl]
  have ha_eq : (fun m : Fin q ↦ if j + 1 ≤ m.1 ∧ m.1 < k then (1 : ZMod 2) else 0) + b =
      fun m : Fin q ↦ if j ≤ m.1 ∧ m.1 < k then 1 else 0 := by
    ext m
    simp only [Pi.add_apply, b, Pi.single_apply]
    by_cases hm : m.1 = j
    · have hmj : m = jidx := Fin.ext hm
      subst hmj; simp [jidx, hjk]
    · have hne : m ≠ jidx := fun h ↦ hm (congrArg Fin.val h)
      simp only [hne, ↓reduceIte, add_zero]
      by_cases h1 : j + 1 ≤ m.1 ∧ m.1 < k
      · simp [h1, show j ≤ m.1 by omega]
      · have h2 : ¬ (j ≤ m.1 ∧ m.1 < k) := by omega
        simp only [h1, h2, ↓reduceIte]
  rw [pauliXRange_eq_pauliOp, pauliYAt_def, Matrix.pauliHermOp_eq_smul_pauliOp,
    Matrix.pauliHermOp_eq_smul_pauliOp (fun m : Fin q ↦ if j ≤ m.1 ∧ m.1 < k then 1 else 0) b]
  change _ * (_ • _) = _
  rw [hsum_rhs, hsum_lhs, pow_one, mul_smul_comm, Matrix.pauliOp_mul, zero_dotProduct,
    ZMod.val_zero, pow_zero, one_smul, zero_add, ha_eq]

/-- Every `Matrix.pauliHermOp a b` is Hermitian. -/
theorem isHermitian_pauliHermOp {q : ℕ} (a b : QubitBasis q) :
    (Matrix.pauliHermOp a b).IsHermitian := by
  let M := Matrix.pauliHermOp a b
  have hunit : Mᴴ * M = 1 := by
    rw [show M = (Complex.I ^ (∑ i : Fin q, (a i * b i).val)) • Matrix.pauliOp a b from
      Matrix.pauliHermOp_eq_smul_pauliOp a b, Matrix.conjTranspose_smul, smul_mul_smul_comm,
      Matrix.pauliOp_conjTranspose_mul_self, star_pow, ← mul_pow, Complex.star_def,
      Complex.conj_I, show (-Complex.I * Complex.I : ℂ) = 1 by simp [Complex.I_mul_I],
      one_pow, one_smul]
  rw [Matrix.IsHermitian]
  calc Mᴴ = Mᴴ * (M * M) := by rw [Matrix.pauliHermOp_mul_self a b, Matrix.mul_one]
    _ = (Mᴴ * M) * M := by rw [Matrix.mul_assoc]
    _ = M := by rw [hunit, Matrix.one_mul]

/-- Pauli symplectic weight of an interval `X`-string with `Z`-support inside `[j, k)` is `≤ k - j`.
-/
theorem pauliHermOp_interval_weight_le {q : ℕ} (j k : ℕ) (b : QubitBasis q)
    (hb : ∀ m : Fin q, b m ≠ 0 → j ≤ m.1 ∧ m.1 < k) :
    QuantumCode.pauliSymplecticWeight
      (fun m : Fin q ↦ if j ≤ m.1 ∧ m.1 < k then 1 else 0) b ≤ k - j := by
  rw [QuantumCode.pauliSymplecticWeight_def]
  let S := Finset.univ.filter fun m : Fin q ↦
    (if j ≤ m.1 ∧ m.1 < k then (1 : ZMod 2) else 0) ≠ 0 ∨ b m ≠ 0
  have hmem : ∀ m ∈ S, j ≤ m.1 ∧ m.1 < k := fun m hm ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with h | h
    · split_ifs at h with hj
      · exact hj
      · exact absurd rfl h
    · exact hb m h
  calc S.card
      = (Finset.image (fun m : Fin q ↦ m.1 - j) S).card :=
        (Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦ Fin.ext (by
          have := (hmem m₁ hm₁).1; have := (hmem m₂ hm₂).1; omega)).symm
    _ ≤ (Finset.range (k - j)).card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        have := hmem m hm; exact Finset.mem_range.mpr (by omega)
    _ = k - j := Finset.card_range _

/-- Telescoping partial difference identity on `Fin n`. -/
theorem sum_fin_diff_lt {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) (l : Fin n) :
    f 0 + ∑ j : Fin (n - 1), (if j.1 < l.1 then f (j.1 + 1) - f j.1 else 0) = f l.1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < l.1 then f (j + 1) - f j else 0),
    ← Finset.sum_subset (Finset.range_mono (by omega : l.1 ≤ n - 1)) (fun j _ hj ↦ by
      simp only [Finset.mem_range, not_lt] at hj; simp [hj])]
  have hcongr : ∑ j ∈ Finset.range l.1, (if j < l.1 then f (j + 1) - f j else 0) =
      ∑ j ∈ Finset.range l.1, (f (j + 1) - f j) :=
    Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.mem_range.mp hj, ↓reduceIte]
  rw [hcongr, Finset.sum_range_sub f l.1]
  ring

/-! ### 2. Open and Antiperiodic 1D Ising-Chain Spectral Gap Analyses -/

/-- Classical spin energy `-∑_{j=0}^{n-3} s_{j+1} s_j + s_0 - s_{n-2}` of an open chain. -/
def isingChainEnergy {n : ℕ} (s : Fin (n - 1) → ℝ) : ℝ :=
  if h : 2 ≤ n then
    -(∑ j : Fin (n - 2), s ⟨j.1 + 1, by omega⟩ * s ⟨j.1, by omega⟩) +
      s ⟨0, by omega⟩ - s ⟨n - 2, by omega⟩
  else 0

theorem isingChainEnergy_def {n : ℕ} (s : Fin (n - 1) → ℝ) :
    isingChainEnergy s = if h : 2 ≤ n then
      -(∑ j : Fin (n - 2), s ⟨j.1 + 1, by omega⟩ * s ⟨j.1, by omega⟩) +
        s ⟨0, by omega⟩ - s ⟨n - 2, by omega⟩
    else 0 := by
  unfold isingChainEnergy; rfl

private noncomputable def chainSpin (n : ℕ) (s : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  if h0 : k = 0 then -1 else if hkn : k < n then s ⟨k - 1, by omega⟩ else 1

/-- Open Ising-chain spectrum (`n ≥ 2`): unary configurations have energy `-(n - 2)` and all
other `±1` spin configurations have energy at least `-(n - 2) + 4`. -/
theorem isingChainEnergy_analysis {n : ℕ} (hn : 2 ≤ n) (s : Fin (n - 1) → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∀ j₀ : Fin n, (∀ i : Fin (n - 1), s i = if i.1 < j₀.1 then -1 else 1) →
      isingChainEnergy s = -(n - 2 : ℝ)) ∧
    ((¬ ∃ j₀ : Fin n, ∀ i : Fin (n - 1), s i = if i.1 < j₀.1 then -1 else 1) →
      -(n - 2 : ℝ) + 4 ≤ isingChainEnergy s) := by
  let b := chainSpin n s
  let w : ℕ → ℕ := fun j ↦ if b j ≠ b (j + 1) then 1 else 0
  have hb_pm : ∀ k, b k = 1 ∨ b k = -1 := fun k ↦ by
    dsimp [b, chainSpin]; split_ifs
    · right; rfl
    · exact hs ⟨k - 1, by omega⟩
    · left; rfl
  have hprod_sign : ∀ k ≤ n,
      (∏ j ∈ Finset.range k, (-1 : ℝ) ^ w j) = b 0 * b k := fun k hk ↦ by
    induction k with
    | zero => simp [b, chainSpin]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih (by omega)]
      have h1 : (-1 : ℝ) ^ w k = b k * b (k + 1) := by
        dsimp [w]; rcases hb_pm k with hk1 | hk1 <;> rcases hb_pm (k + 1) with hk2 | hk2 <;>
          rw [hk1, hk2] <;> norm_num
      have hsq : b k * b k = 1 := by rcases hb_pm k with h | h <;> simp [h]
      rw [h1, show b 0 * b k * (b k * b (k + 1)) = b 0 * (b k * b k) * b (k + 1) by ring,
        hsq, mul_one]
  have hW_odd : Odd (∑ j ∈ Finset.range n, w j) := by
    have hpow : (-1 : ℝ) ^ (∑ j ∈ Finset.range n, w j) = -1 := by
      rw [← Finset.prod_pow_eq_pow_sum, hprod_sign n le_rfl]
      simp [b, chainSpin, show n ≠ 0 by omega]
    rcases Nat.even_or_odd (∑ j ∈ Finset.range n, w j) with he | ho
    · exfalso; rw [he.neg_one_pow] at hpow; norm_num at hpow
    · exact ho
  have hE : isingChainEnergy s = 2 * ((∑ j ∈ Finset.range n, w j : ℕ) : ℝ) - (n : ℝ) := by
    have hsum1 : isingChainEnergy s = ∑ j ∈ Finset.range n, -(b (j + 1) * b j) := by
      symm
      conv_lhs =>
        rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ,
          show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ']
      have hmid : ∑ j ∈ Finset.range (n - 2), -(b (j + 1 + 1) * b (j + 1)) =
          -(∑ j : Fin (n - 2), s ⟨j.1 + 1, by omega⟩ * s ⟨j.1, by omega⟩) := by
        have hs_eq : (∑ j : Fin (n - 2), s ⟨j.1 + 1, by omega⟩ * s ⟨j.1, by omega⟩) =
            ∑ j ∈ Finset.range (n - 2),
              (if h : j < n - 2 then s ⟨j + 1, by omega⟩ * s ⟨j, by omega⟩ else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
        rw [Finset.sum_neg_distrib, neg_inj, hs_eq]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj
        simp [b, chainSpin, hj', show j + 1 < n by omega, show j + 2 < n by omega]
      rw [hmid]; simp only [isingChainEnergy, hn, ↓reduceDIte]
      simp [b, chainSpin, show 1 < n by omega, show n - 2 + 1 < n by omega,
        show ¬ (n - 2 + 2 < n) by omega]; ring
    have hbond : ∀ j, -(b (j + 1) * b j) = 2 * ((w j : ℕ) : ℝ) - 1 := fun j ↦ by
      dsimp [w]; rcases hb_pm j with h1 | h1 <;> rcases hb_pm (j + 1) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    simp_rw [hsum1, hbond, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sum]
  refine ⟨fun j₀ hj₀ ↦ ?_, fun hnot ↦ ?_⟩
  · have hb_eval : ∀ k ≤ n, b k = if k ≤ j₀.1 then -1 else 1 := fun k hk ↦ by
      by_cases h0 : k = 0
      · subst h0; simp [b, chainSpin]
      · by_cases hkn : k < n
        · simp only [b, chainSpin, h0, ↓reduceDIte, hkn]
          rw [hj₀ ⟨k - 1, by omega⟩]
          by_cases hkj : k ≤ j₀.1
          · simp [show k - 1 < j₀.1 by omega, hkj]
          · simp [show ¬ k - 1 < j₀.1 by omega, hkj]
        · simp only [b, chainSpin, h0, ↓reduceDIte, hkn]
          have hj0 := j₀.2; simp [show ¬ k ≤ j₀.1 by omega]
    have hw_eval : ∑ j ∈ Finset.range n, w j = 1 := by
      rw [Finset.sum_eq_single j₀.1]
      · simp only [w, hb_eval j₀.1 (by omega), hb_eval (j₀.1 + 1) (by omega), le_refl, ↓reduceIte,
          show ¬ j₀.1 + 1 ≤ j₀.1 by omega]; norm_num
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        simp only [w, hb_eval j (by omega), hb_eval (j + 1) (by omega)]
        by_cases hj0 : j ≤ j₀.1 <;> by_cases hj1 : j + 1 ≤ j₀.1
        · simp [hj0, hj1]
        · exact absurd (by omega) hne
        · exfalso; omega
        · simp [hj0, hj1]
      · intro hmem; exact absurd (Finset.mem_range.mpr j₀.2) hmem
    rw [hE, hw_eval]; push_cast; ring
  · have hne1 : ∑ j ∈ Finset.range n, w j ≠ 1 := by
      intro hW1
      have hmem1 : ∃ j ∈ Finset.range n, w j = 1 := by
        by_contra hnone; push Not at hnone
        have hzero : ∑ j ∈ Finset.range n, w j = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have h1 := hnone j hj; dsimp [w] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
        omega
      obtain ⟨j₀, hj₀mem, hj₀w⟩ := hmem1
      have hjn := Finset.mem_range.mp hj₀mem
      have hrest : ∀ t ∈ Finset.range n, t ≠ j₀ → w t = 0 := fun t ht hne ↦ by
        by_contra hpos
        have hsub : {j₀, t} ⊆ Finset.range n := Finset.insert_subset_iff.mpr
          ⟨hj₀mem, Finset.singleton_subset_iff.mpr ht⟩
        have h2 : w j₀ + w t ≤ ∑ j ∈ Finset.range n, w j := by
          rw [← Finset.sum_pair hne.symm]
          exact Finset.sum_le_sum_of_subset hsub
        have hwt : w t = 1 := by dsimp [w] at hpos ⊢; split_ifs at hpos ⊢ <;> omega
        omega
      apply hnot
      refine ⟨⟨j₀, hjn⟩, fun i ↦ ?_⟩
      have hpr := hprod_sign (i.1 + 1) (by omega)
      have hsum_i : ∑ j ∈ Finset.range (i.1 + 1), w j = if i.1 < j₀ then 0 else 1 := by
        split_ifs with hij
        · exact Finset.sum_eq_zero fun t ht ↦ hrest t (Finset.mem_range.mpr (by
            have := Finset.mem_range.mp ht; omega)) (by have := Finset.mem_range.mp ht; omega)
        · rw [Finset.sum_eq_single j₀ (fun t ht hne ↦ hrest t (Finset.mem_range.mpr (by
            have := Finset.mem_range.mp ht; omega)) hne)
            (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm), hj₀w]
      rw [Finset.prod_pow_eq_pow_sum, hsum_i] at hpr
      have hb0 : b 0 = -1 := by simp [b, chainSpin]
      have hbi : b (i.1 + 1) = s i := by simp [b, chainSpin, show i.1 + 1 < n by omega]
      rw [hb0, hbi] at hpr
      by_cases hij : i.1 < j₀
      · simp only [hij, ↓reduceIte, pow_zero] at hpr; simp [hij]; linarith
      · simp only [hij, ↓reduceIte, pow_one] at hpr; simp [hij]; linarith
    rcases hW_odd with ⟨m, hm⟩
    have hge3 : (3 : ℝ) ≤ ((∑ j ∈ Finset.range n, w j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ ∑ j ∈ Finset.range n, w j)
    rw [hE]; linarith

/-- Classical spin energy `-∑_{j=0}^{m-2} s_{j+1} s_j + s_{m-1} s_0` of an antiperiodic ring. -/
def circIsingEnergy {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  if h : 2 ≤ m then
    -(∑ j : Fin (m - 1), s ⟨j.1 + 1, by omega⟩ * s ⟨j.1, by omega⟩) +
      s ⟨m - 1, by omega⟩ * s ⟨0, by omega⟩
  else 0

theorem circIsingEnergy_def {m : ℕ} (s : Fin m → ℝ) :
    circIsingEnergy s = if h : 2 ≤ m then
      -(∑ j : Fin (m - 1), s ⟨j.1 + 1, by omega⟩ * s ⟨j.1, by omega⟩) +
        s ⟨m - 1, by omega⟩ * s ⟨0, by omega⟩
    else 0 := by
  unfold circIsingEnergy; rfl

/-- Antiperiodic Ising-ring spectrum (`m ≥ 2`): circulant-unary configurations have energy
`-(m - 2)` and all other `±1` spin configurations have energy at least `-(m - 2) + 4`. -/
theorem circIsingEnergy_analysis {m : ℕ} (hm : 2 ≤ m) (s : Fin m → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∀ j₀ : Fin (2 * m),
      (∀ i : Fin m, s i = if j₀.1 < m then (if i.1 < j₀.1 then -1 else 1)
        else (if i.1 < j₀.1 - m then 1 else -1)) →
      circIsingEnergy s = -(m - 2 : ℝ)) ∧
    ((¬ ∃ j₀ : Fin (2 * m),
      ∀ i : Fin m, s i = if j₀.1 < m then (if i.1 < j₀.1 then -1 else 1)
        else (if i.1 < j₀.1 - m then 1 else -1)) →
      -(m - 2 : ℝ) + 4 ≤ circIsingEnergy s) := by
  let b : ℕ → ℝ := fun k ↦ if hk : k < m then s ⟨k, hk⟩ else -s ⟨0, by omega⟩
  let w : ℕ → ℕ := fun j ↦ if b j ≠ b (j + 1) then 1 else 0
  have hb_pm : ∀ k, b k = 1 ∨ b k = -1 := fun k ↦ by
    dsimp [b]; split_ifs with hk
    · exact hs ⟨k, hk⟩
    · rcases hs ⟨0, by omega⟩ with h | h <;> [right; left] <;> simp [h]
  have hprod_sign : ∀ k ≤ m,
      (∏ j ∈ Finset.range k, (-1 : ℝ) ^ w j) = b 0 * b k := fun k hk ↦ by
    induction k with
    | zero => rcases hb_pm 0 with h | h <;> simp [h]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih (by omega)]
      have h1 : (-1 : ℝ) ^ w k = b k * b (k + 1) := by
        dsimp [w]; rcases hb_pm k with h1 | h1 <;> rcases hb_pm (k + 1) with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      have hsq : b k * b k = 1 := by rcases hb_pm k with h | h <;> simp [h]
      rw [h1, show b 0 * b k * (b k * b (k + 1)) = b 0 * (b k * b k) * b (k + 1) by ring,
        hsq, mul_one]
  have hW_odd : Odd (∑ j ∈ Finset.range m, w j) := by
    have hpow : (-1 : ℝ) ^ (∑ j ∈ Finset.range m, w j) = -1 := by
      rw [← Finset.prod_pow_eq_pow_sum, hprod_sign m le_rfl]
      have hsq : s ⟨0, by omega⟩ * s ⟨0, by omega⟩ = 1 := by
        rcases hs ⟨0, by omega⟩ with h | h <;> simp [h]
      simp [b, show 0 < m by omega, hsq]
    rcases Nat.even_or_odd (∑ j ∈ Finset.range m, w j) with he | ho
    · exfalso; rw [he.neg_one_pow] at hpow; norm_num at hpow
    · exact ho
  have hE : circIsingEnergy s = 2 * ((∑ j ∈ Finset.range m, w j : ℕ) : ℝ) - (m : ℝ) := by
    have hsum1 : circIsingEnergy s = ∑ j ∈ Finset.range m, -(b (j + 1) * b j) := by
      symm
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
      have hmid : ∑ j ∈ Finset.range (m - 1), -(b (j + 1) * b j) =
          -(∑ j : Fin (m - 1), s ⟨j.1 + 1, by omega⟩ * s ⟨j.1, by omega⟩) := by
        have hs_eq : (∑ j : Fin (m - 1), s ⟨j.1 + 1, by omega⟩ * s ⟨j.1, by omega⟩) =
            ∑ j ∈ Finset.range (m - 1),
              (if h : j < m - 1 then s ⟨j + 1, by omega⟩ * s ⟨j, by omega⟩ else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
        rw [Finset.sum_neg_distrib, neg_inj, hs_eq]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          simp [b, hj', show j < m by omega, show j + 1 < m by omega]
      rw [hmid]; simp only [circIsingEnergy, hm, ↓reduceDIte]
      simp [b, show m - 1 < m by omega, show ¬ (m - 1 + 1 < m) by omega]; ring
    have hbond : ∀ j, -(b (j + 1) * b j) = 2 * ((w j : ℕ) : ℝ) - 1 := fun j ↦ by
      dsimp [w]; rcases hb_pm j with h1 | h1 <;> rcases hb_pm (j + 1) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    simp_rw [hsum1, hbond, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sum]
  refine ⟨fun j₀ hj₀ ↦ ?_, fun hnot ↦ ?_⟩
  · let r : ℕ := if j₀.1 = 0 ∨ j₀.1 = m then m - 1 else (j₀.1 % m) - 1
    have hmod_lt : j₀.1 % m < m := Nat.mod_lt _ (by omega)
    have hr_lt : r < m := by dsimp [r]; split_ifs <;> omega
    have hb_eq : ∀ k ≤ m, b k = (if k ≤ r then (1 : ℝ) else -1) * b 0 := fun k hk ↦ by
      have hj0 := j₀.2
      have hb0_eq : b 0 = s ⟨0, by omega⟩ := by simp [b, show 0 < m by omega]
      rw [hb0_eq]
      by_cases hkm : k < m
      · simp only [b, hkm, ↓reduceDIte]
        rw [hj₀ ⟨k, hkm⟩, hj₀ ⟨0, by omega⟩]
        by_cases hjlt : j₀.1 < m
        · simp only [hjlt, ↓reduceIte]
          by_cases hj0z : j₀.1 = 0
          · have hr' : r = m - 1 := by simp [r, hj0z]
            simp [hj0z, hr', show k ≤ m - 1 by omega]
          · have hr' : r = j₀.1 - 1 := by
              simp [r, hj0z, show j₀.1 ≠ m by omega, Nat.mod_eq_of_lt hjlt]
            simp only [hr', show (0 : ℕ) < j₀.1 by omega, ↓reduceIte]
            by_cases hkj : k < j₀.1
            · simp [hkj, show k ≤ j₀.1 - 1 by omega]
            · simp [hkj, show ¬ k ≤ j₀.1 - 1 by omega]
        · simp only [hjlt, ↓reduceIte]
          by_cases hjm : j₀.1 = m
          · have hr' : r = m - 1 := by simp [r, hjm]
            simp [hjm, hr', show k ≤ m - 1 by omega]
          · have hmod : j₀.1 % m = j₀.1 - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hr' : r = j₀.1 - m - 1 := by simp [r, show j₀.1 ≠ 0 by omega, hjm, hmod]
            simp only [hr', show 0 < j₀.1 - m by omega, ↓reduceIte]
            by_cases hkj : k < j₀.1 - m
            · simp [hkj, show k ≤ j₀.1 - m - 1 by omega]
            · simp [hkj, show ¬ k ≤ j₀.1 - m - 1 by omega]
      · have hkm' : k = m := by omega
        have hbm : b m = -s ⟨0, by omega⟩ := by simp [b]
        simp only [hkm', hbm, show ¬ m ≤ r by omega, ↓reduceIte]
        ring
    have hw_eval : ∑ j ∈ Finset.range m, w j = 1 := by
      rw [Finset.sum_eq_single r]
      · have h0 := hb_eq r (by omega)
        have h1 := hb_eq (r + 1) (by omega)
        have hneq : b r ≠ b (r + 1) := by
          rw [h0, h1]
          simp only [le_refl, ↓reduceIte, show ¬ r + 1 ≤ r by omega, one_mul, neg_one_mul]
          rcases hb_pm 0 with h | h <;> simp [h] <;> norm_num
        simp [w, hneq]
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        have h0 := hb_eq j (by omega)
        have h1 := hb_eq (j + 1) (by omega)
        have heq : b j = b (j + 1) := by
          rw [h0, h1]
          by_cases hjr : j ≤ r
          · simp [hjr, show j + 1 ≤ r by omega]
          · simp [hjr, show ¬ j + 1 ≤ r by omega]
        simp [w, heq]
      · intro hmem; exact absurd (Finset.mem_range.mpr hr_lt) hmem
    rw [hE, hw_eval]; push_cast; ring
  · have hne1 : ∑ j ∈ Finset.range m, w j ≠ 1 := by
      intro hW1
      have hmem1 : ∃ r ∈ Finset.range m, w r = 1 := by
        by_contra hnone; push Not at hnone
        have hz : ∑ j ∈ Finset.range m, w j = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have h1 := hnone j hj; dsimp [w] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
        omega
      obtain ⟨r, hrmem, hrw⟩ := hmem1
      have hr := Finset.mem_range.mp hrmem
      have hrest : ∀ t ∈ Finset.range m, t ≠ r → w t = 0 := fun t ht hne ↦ by
        by_contra hpos
        have hsub : {r, t} ⊆ Finset.range m := Finset.insert_subset_iff.mpr
          ⟨hrmem, Finset.singleton_subset_iff.mpr ht⟩
        have h2 : w r + w t ≤ ∑ j ∈ Finset.range m, w j := by
          rw [← Finset.sum_pair hne.symm]
          exact Finset.sum_le_sum_of_subset hsub
        have hwt : w t = 1 := by dsimp [w] at hpos ⊢; split_ifs at hpos ⊢ <;> omega
        omega
      have hbi : ∀ i : Fin m, s i = (if i.1 ≤ r then (1 : ℝ) else -1) * s ⟨0, by omega⟩ :=
        fun i ↦ by
          have hpr := hprod_sign i.1 (by omega)
          have hsum_i : ∑ j ∈ Finset.range i.1, w j = if i.1 ≤ r then 0 else 1 := by
            split_ifs with hir
            · exact Finset.sum_eq_zero fun t ht ↦ hrest t (Finset.mem_range.mpr (by
                have := Finset.mem_range.mp ht; omega)) (by have := Finset.mem_range.mp ht; omega)
            · rw [Finset.sum_eq_single r (fun t ht hne ↦ hrest t (Finset.mem_range.mpr (by
                have := Finset.mem_range.mp ht; omega)) hne)
                (fun hm' ↦ absurd (Finset.mem_range.mpr (by omega)) hm'), hrw]
          rw [Finset.prod_pow_eq_pow_sum, hsum_i] at hpr
          have hb0 : b 0 = s ⟨0, by omega⟩ := by simp [b, show 0 < m by omega]
          have hbi' : b i.1 = s i := by simp [b, i.2]
          rw [hb0, hbi'] at hpr
          have hsq : s ⟨0, by omega⟩ * s ⟨0, by omega⟩ = 1 := by
            rcases hs ⟨0, by omega⟩ with h | h <;> simp [h]
          have hmul : s i = ((-1 : ℝ) ^ (if i.1 ≤ r then 0 else 1)) * s ⟨0, by omega⟩ := by
            calc s i = s i * (s ⟨0, by omega⟩ * s ⟨0, by omega⟩) := by rw [hsq, mul_one]
              _ = (s ⟨0, by omega⟩ * s i) * s ⟨0, by omega⟩ := by ring
              _ = ((-1 : ℝ) ^ (if i.1 ≤ r then 0 else 1)) * s ⟨0, by omega⟩ := by rw [← hpr]
          by_cases hir : i.1 ≤ r
          · simp only [hir, ↓reduceIte, pow_zero, one_mul] at hmul ⊢; exact hmul
          · simp only [hir, ↓reduceIte, pow_one] at hmul ⊢; exact hmul
      apply hnot
      rcases hs ⟨0, by omega⟩ with hs0 | hs0
      · by_cases hrm : r = m - 1
        · refine ⟨⟨0, by omega⟩, fun i ↦ ?_⟩
          have hi := hbi i
          simp [hrm, show i.1 ≤ m - 1 by omega, hs0] at hi
          simp [show 0 < m by omega, hi]
        · refine ⟨⟨m + r + 1, by omega⟩, fun i ↦ ?_⟩
          have hi := hbi i; simp only [hs0, mul_one] at hi
          simp only [show ¬ m + r + 1 < m by omega, show m + r + 1 - m = r + 1 by omega,
            Order.lt_add_one_iff, ↓reduceIte]
          exact hi
      · by_cases hrm : r = m - 1
        · refine ⟨⟨m, by omega⟩, fun i ↦ ?_⟩
          have hi := hbi i; simp [hrm, show i.1 ≤ m - 1 by omega, hs0] at hi
          simp [hi]
        · refine ⟨⟨r + 1, by omega⟩, fun i ↦ ?_⟩
          have hi := hbi i; simp only [hs0, mul_neg, mul_one] at hi
          simp only [show r + 1 < m by omega, ↓reduceIte, show i.1 < r + 1 ↔ i.1 ≤ r by omega]
          rw [hi]; split_ifs <;> ring
    rcases hW_odd with ⟨k, hk⟩
    have hge3 : (3 : ℝ) ≤ ((∑ j ∈ Finset.range m, w j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ ∑ j ∈ Finset.range m, w j)
    rw [hE]; linarith

end

end Papers.arxiv_2401_08550
