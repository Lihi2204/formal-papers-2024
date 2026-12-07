module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.SparseEmbeddings.CirculantShift

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# General Banded Circulant Unary Embedding

Generalizes the `m`-qubit circulant unary embedding from cycle adjacency matrices to arbitrary
`2m × 2m` Hermitian banded circulant matrices `A` of bandwidth `d` (`main.tex:379`,
`tab:sparse-embedding`, `appendix.tex:498`).

## Main declarations

- `Papers.«arxiv-2401.08550».circUnaryBandedQ`, `isHermitian_circUnaryBandedQ`,
  `hasMaxPauliWeight_circUnaryBandedQ_real`, `hasMaxPauliWeight_circUnaryBandedQ`,
  `circUnaryBandedQ_compress_eq`, `circUnaryBandedQ_cycleGraph_eq`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `main.tex:379, 397` (`\label{tab:sparse-embedding}`) and `appendix.tex:498`: banded circulant
  unary embeddings for real symmetric matrices (`HasMaxPauliWeight d`) and complex Hermitian
  extensions (`HasMaxPauliWeight (d + 1)`).

## Formalization notes

None (extends the repaired cycle-graph circulant unary embedding).
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_one_add_one (x y : ZMod 2) : (x + 1) + (y + 1) = x + y := by
  revert x y; decide

private lemma zmod2_four_eq (a b c d : ZMod 2) (h1 : a + b = 1) (h2 : c + d = 0) :
    a + c = b + d + 1 := by
  revert a b c d; decide

private lemma neg_one_pow_zmod2_add_one (x : ZMod 2) :
    (-1 : ℂ) ^ (x + 1).val = -(-1 : ℂ) ^ x.val := by
  rcases zmod2_cases x with rfl | rfl
  · norm_num [show (0 : ZMod 2).val = 0 by rfl, show (1 : ZMod 2).val = 1 by rfl]
  · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, show (0 : ZMod 2).val = 0 by rfl, show (1 : ZMod 2).val = 1 by rfl]
    norm_num

private lemma neg_one_pow_cancel (x : ZMod 2) :
    ((-1 : ℝ) ^ x.val : ℂ) * (Complex.I * (-1 : ℂ) ^ x.val) = Complex.I := by
  rcases zmod2_cases x with rfl | rfl
  · norm_num [show (0 : ZMod 2).val = 0 by rfl]
  · norm_num [show (1 : ZMod 2).val = 1 by rfl]

/-! ### 1. Circulant Unary Banded Embedding (`main.tex:379`, `tab:sparse-embedding`) -/

/-- General banded-circulant unary embedding operator `Q_A` on `m` qubits for a `2m × 2m`
Hermitian circulant matrix `A` of bandwidth `d` (`main.tex:379`, `tab:sparse-embedding`). -/
def circUnaryBandedQ {m : ℕ} (d : ℕ) (A : TargetOp (Fin (2 * m))) : QubitOp m :=
  if h : 1 ≤ m then
    ((A ⟨0, by omega⟩ ⟨0, by omega⟩).re : ℂ) • (1 : QubitOp m) +
      (∑ r ∈ Finset.Icc 1 (min d (m - 1)), ∑ j : Fin m,
        let j2 : Fin (2 * m) := ⟨j.1, by omega⟩
        let k2 : Fin (2 * m) := circShiftIdx m j r
        let a := circUnaryDiffVec m j r
        let p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ h⟩
        let b : QubitBasis m := Pi.single j 1 + Pi.single p 1
        let sgn : ℝ := (-1 : ℝ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val
        ((A j2 k2).re : ℂ) • Matrix.pauliHermOp a 0 +
          (if (A j2 k2).im = 0 then (0 : QubitOp m)
           else ((sgn * (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b)) +
      (if hm : m ≤ d then
        ((A ⟨0, by omega⟩ ⟨m, by omega⟩).re : ℂ) • Matrix.pauliHermOp (fun _ ↦ 1) 0
      else 0)
  else 0

theorem circUnaryBandedQ_def {m : ℕ} (d : ℕ) (A : TargetOp (Fin (2 * m))) :
    circUnaryBandedQ d A = if h : 1 ≤ m then
      ((A ⟨0, by omega⟩ ⟨0, by omega⟩).re : ℂ) • (1 : QubitOp m) +
        (∑ r ∈ Finset.Icc 1 (min d (m - 1)), ∑ j : Fin m,
          let j2 : Fin (2 * m) := ⟨j.1, by omega⟩
          let k2 : Fin (2 * m) := circShiftIdx m j r
          let a := circUnaryDiffVec m j r
          let p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ h⟩
          let b : QubitBasis m := Pi.single j 1 + Pi.single p 1
          let sgn : ℝ := (-1 : ℝ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val
          ((A j2 k2).re : ℂ) • Matrix.pauliHermOp a 0 +
            (if (A j2 k2).im = 0 then (0 : QubitOp m)
             else ((sgn * (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b)) +
        (if hm : m ≤ d then
          ((A ⟨0, by omega⟩ ⟨m, by omega⟩).re : ℂ) • Matrix.pauliHermOp (fun _ ↦ 1) 0
        else 0)
    else 0 := by
  unfold circUnaryBandedQ; rfl

/-- `circUnaryBandedQ d A` is Hermitian for every `A`. -/
theorem isHermitian_circUnaryBandedQ {m d : ℕ} (A : TargetOp (Fin (2 * m))) :
    (circUnaryBandedQ d A).IsHermitian := by
  rw [circUnaryBandedQ_def]
  split_ifs with hm hmd
  · refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      refine (Matrix.IsHermitian.add ?_ ?_).eq
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (isHermitian_pauliHermOp _ _).eq]
      · split_ifs
        · exact Matrix.isHermitian_zero
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            (isHermitian_pauliHermOp _ _).eq]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isHermitian_pauliHermOp _ _).eq]
  · refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) Matrix.isHermitian_zero
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      refine (Matrix.IsHermitian.add ?_ ?_).eq
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (isHermitian_pauliHermOp _ _).eq]
      · split_ifs
        · exact Matrix.isHermitian_zero
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            (isHermitian_pauliHermOp _ _).eq]
  · exact Matrix.isHermitian_zero

/-- Pauli-weight bound `HasMaxPauliWeight d (circUnaryBandedQ d A)` for real symmetric banded
circulant matrices (`appendix.tex:498`, `tab:sparse-embedding`). -/
theorem hasMaxPauliWeight_circUnaryBandedQ_real {m d : ℕ} (hm : 2 ≤ m)
    {A : TargetOp (Fin (2 * m))} (hreal : ∀ i j : Fin (2 * m), (A i j).im = 0) :
    HasMaxPauliWeight d (circUnaryBandedQ d A) := by
  rw [circUnaryBandedQ_def]
  simp only [show 1 ≤ m by omega, ↓reduceDIte]
  refine hasMaxPauliWeight_add (hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one _))
    (hasMaxPauliWeight_sum _ _ fun r hr ↦ hasMaxPauliWeight_sum _ _ fun j _ ↦ ?_)) ?_
  · have hr' := Finset.mem_Icc.mp hr
    simp only [hreal _ _, ↓reduceIte, add_zero]
    exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono
      ((circUnaryDiffVec_weight_le j hr'.1 (by omega)).trans (by omega))
      (hasMaxPauliWeight_pauliHermOp _ _))
  · split_ifs with hmd
    · refine hasMaxPauliWeight_smul _
        (hasMaxPauliWeight_mono ?_ (hasMaxPauliWeight_pauliHermOp _ _))
      rw [QuantumCode.pauliSymplecticWeight_def]
      exact (Finset.card_le_univ _).trans (by simp [hmd])
    · exact hasMaxPauliWeight_zero _

/-- Pauli-weight bound `HasMaxPauliWeight (d + 1) (circUnaryBandedQ d A)` for general complex
Hermitian banded circulant matrices. -/
theorem hasMaxPauliWeight_circUnaryBandedQ {m d : ℕ} (hm : 2 ≤ m) (A : TargetOp (Fin (2 * m))) :
    HasMaxPauliWeight (d + 1) (circUnaryBandedQ d A) := by
  rw [circUnaryBandedQ_def]
  simp only [show 1 ≤ m by omega, ↓reduceDIte]
  refine hasMaxPauliWeight_add (hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one _))
    (hasMaxPauliWeight_sum _ _ fun r hr ↦ hasMaxPauliWeight_sum _ _ fun j _ ↦ ?_)) ?_
  · have hr' := Finset.mem_Icc.mp hr
    refine hasMaxPauliWeight_add (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono
      ((circUnaryDiffVec_weight_le j hr'.1 (by omega)).trans (by omega))
      (hasMaxPauliWeight_pauliHermOp _ _))) ?_
    split_ifs
    · exact hasMaxPauliWeight_zero _
    · exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono
        ((circUnaryDiffVec_term_weight_le j hr'.1 (by omega)).trans (by omega))
        (hasMaxPauliWeight_pauliHermOp _ _))
  · split_ifs with hmd
    · refine hasMaxPauliWeight_smul _
        (hasMaxPauliWeight_mono ?_ (hasMaxPauliWeight_pauliHermOp _ _))
      rw [QuantumCode.pauliSymplecticWeight_def]
      exact (Finset.card_le_univ _).trans (by simp only [Fintype.card_fin]; omega)
    · exact hasMaxPauliWeight_zero _

private lemma circUnaryBanded_term_eval {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r < m)
    {A : TargetOp (Fin (2 * m))} (hA : A.IsHermitian)
    (hcirc : ∀ i j : Fin (2 * m),
      A i j = A ⟨0, by omega⟩ ⟨(j.1 + (2 * m - i.1)) % (2 * m), Nat.mod_lt _ (by omega)⟩)
    (l l' : Fin (2 * m)) (j : Fin m) :
    let j2 : Fin (2 * m) := ⟨j.1, by omega⟩
    let k2 : Fin (2 * m) := circShiftIdx m j r
    let a := circUnaryDiffVec m j r
    let p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩
    let b : QubitBasis m := Pi.single j 1 + Pi.single p 1
    let sgn : ℝ := (-1 : ℝ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val
    (((A j2 k2).re : ℂ) • Matrix.pauliHermOp a 0 +
      (if (A j2 k2).im = 0 then (0 : QubitOp m)
       else ((sgn * (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b))
      (circUnaryCode m l) (circUnaryCode m l') =
    let r0 := (l'.1 + (2 * m - l.1)) % (2 * m)
    if (r = r0 ∧ j.1 = l.1 % m) ∨ (r + r0 = 2 * m ∧ j.1 = l'.1 % m) then A l l' else 0 := by
  dsimp only
  let j2 : Fin (2 * m) := ⟨j.1, by omega⟩
  let k2 : Fin (2 * m) := circShiftIdx m j r
  let a := circUnaryDiffVec m j r
  let p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩
  let b : QubitBasis m := Pi.single j 1 + Pi.single p 1
  let r0 := (l'.1 + (2 * m - l.1)) % (2 * m)
  have hl2 := l.2; have hl'2 := l'.2; have hr0_lt : r0 < 2 * m := Nat.mod_lt _ (by omega)
  have hjp : j ≠ p := fun he ↦ by
    have := congrArg Fin.val he; dsimp [p] at this
    by_cases hjr : j.1 + r < m
    · rw [Nat.mod_eq_of_lt hjr] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  have haj_bits : circUnaryCode m j2 j + circUnaryCode m k2 j = 1 := by
    simp only [circUnaryCode_apply, j2, k2, circShiftIdx_val,
      Nat.mod_eq_of_lt (by omega : j.1 + r < 2 * m), j.2, ↓reduceIte]
    by_cases hsum : j.1 + r < m <;> simp [hsum, show j.1 < j.1 + r by omega,
      show ¬ j.1 < j.1 + r - m by omega]
  have haj : a j = 1 := by
    simpa only [a, circUnaryDiffVec_def, Pi.add_apply] using haj_bits
  have hap_bits : circUnaryCode m j2 p + circUnaryCode m k2 p = 0 := by
    simp only [circUnaryCode_apply, j2, k2, circShiftIdx_val,
      Nat.mod_eq_of_lt (by omega : j.1 + r < 2 * m), j.2, ↓reduceIte, p]
    by_cases hsum : j.1 + r < m
    · simp [hsum, Nat.mod_eq_of_lt hsum]
    · have hmod : (j.1 + r) % m = j.1 + r - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hsum, hmod, show j.1 + r - m < j.1 by omega,
        show ¬ j.1 + r - m < j.1 + r - m by omega, ↓reduceIte]
      decide
  have hap : a p = 0 := by
    simpa only [a, circUnaryDiffVec_def, Pi.add_apply] using hap_bits
  have hsum_ab : ∑ i : Fin m, (a i * b i).val = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [b, Pi.single_eq_of_ne hjp, haj]; rfl
    · intro i _ hij; by_cases hip : i = p
      · subst hip; simp [hap]
      · simp [b, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hip]
    · intro hm'; exact absurd (Finset.mem_univ j) hm'
  have hA_conj : ∀ u v : Fin (2 * m), A v u = starRingEnd ℂ (A u v) := fun u v ↦ by
    have hh := congr_fun₂ hA.eq v u
    rw [Matrix.conjTranspose_apply, Complex.star_def] at hh
    exact hh.symm
  have hAjk_eq : A j2 k2 = A ⟨0, by omega⟩ ⟨r, by omega⟩ := by
    rw [hcirc j2 k2]; congr 1; ext
    have hk : k2.1 = j.1 + r := by
      simp only [k2, circShiftIdx_val]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only [j2]
    rw [hk, show j.1 + r + (2 * m - j.1) = 2 * m + r by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have hiff := circUnaryDiffVec_match_r0 hm hr hrm j l l'
  dsimp only at hiff
  by_cases hmatch : circUnaryCode m l = circUnaryCode m l' + a
  · have hX : Matrix.pauliHermOp a 0 (circUnaryCode m l) (circUnaryCode m l') = 1 := by
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply]
      simp [hmatch]
    have hY : Matrix.pauliHermOp a b (circUnaryCode m l) (circUnaryCode m l') =
        Complex.I * (-1 : ℂ) ^ (circUnaryCode m l' j + circUnaryCode m l' p).val := by
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply,
        hsum_ab, pow_one, smul_eq_mul]
      simp only [hmatch, ↓reduceIte]
      congr 2; rw [dotProduct, Finset.sum_eq_add j p hjp
        (fun i _ hi ↦ by simp [b, Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2])
        (fun hm' ↦ absurd (Finset.mem_univ _) hm')
        (fun hm' ↦ absurd (Finset.mem_univ _) hm')]
      simp only [b, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjp,
        Pi.single_eq_of_ne hjp.symm, add_zero, zero_add, one_mul]
    have hcond := hiff.mp hmatch
    simp only [hcond, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change ((A j2 k2).re : ℂ) * Matrix.pauliHermOp a 0 (circUnaryCode m l) (circUnaryCode m l') +
        (if (A j2 k2).im = 0 then (0 : QubitOp m)
         else ((((-1 : ℝ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val *
           (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b))
          (circUnaryCode m l) (circUnaryCode m l') = A l l'
    rw [hX]
    have hadd_half_sum : ∀ x : Fin (2 * m),
        circUnaryCode m ⟨(x.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ j +
          circUnaryCode m ⟨(x.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ p =
        circUnaryCode m x j + circUnaryCode m x p := fun x ↦ by
      rw [circUnaryCode_add_half_eq]; simp only [Pi.add_apply, zmod2_add_one_add_one]
    rcases hcond with ⟨hr_eq, hj_eq⟩ | ⟨hr_eq, hj_eq⟩
    · have hA_val : A l l' = A j2 k2 := by
        rw [hcirc l l', hAjk_eq]; congr 1; exact Fin.ext hr_eq.symm
      have hl'_cases : l' = k2 ∨ l' = ⟨(k2.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
        have hl'm := (mod_sub_eq_iff hl2 hl'2 hr0_lt).mp (show r0 = r0 by rfl)
        have hk2v : k2.1 = j.1 + r := by
          simp only [k2, circShiftIdx_val]; exact Nat.mod_eq_of_lt (by omega)
        have hr0_eq : r0 = r := hr_eq.symm
        by_cases hlm : l.1 < m
        · left; apply Fin.ext; rw [hk2v, hl'm, hr0_eq, show l.1 = j.1 by
            rw [hj_eq, Nat.mod_eq_of_lt hlm], Nat.mod_eq_of_lt (by omega)]
        · right; apply Fin.ext
          have hlm' : l.1 = j.1 + m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hj_eq; omega
          rw [hk2v, hl'm, hr0_eq, hlm']
          congr 1; ring
      have hsgn : circUnaryCode m l' j + circUnaryCode m l' p =
          circUnaryCode m k2 j + circUnaryCode m k2 p := by
        rcases hl'_cases with hk_eq | hk_eq
        · rw [hk_eq]
        · rw [hk_eq]; exact hadd_half_sum k2
      rw [hA_val]
      split_ifs with him
      · simp [Complex.ext_iff, him]
      · simp only [Matrix.smul_apply, smul_eq_mul, hY, hsgn, mul_one]
        push_cast
        have hmul_cancel :
            (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val * (A j2 k2).im *
              (Complex.I * (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val) =
            (A j2 k2).im * Complex.I := by
          calc (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val * (A j2 k2).im *
                (Complex.I * (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val)
              = ((A j2 k2).im : ℂ) *
                  (((-1 : ℝ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val : ℂ) *
                    (Complex.I *
                      (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val)) := by
                push_cast; ring
            _ = (A j2 k2).im * Complex.I := by rw [neg_one_pow_cancel]
        rw [hmul_cancel]
        exact Complex.re_add_im (A j2 k2)
    · have hA_val : A l l' = starRingEnd ℂ (A j2 k2) := by
        rw [hA_conj l' l, hcirc l' l, hAjk_eq]; congr 1; congr 1; ext
        have h1 := (mod_sub_eq_iff hl2 hl'2 hr0_lt).mp (show r0 = r0 by rfl)
        refine (mod_sub_eq_iff hl'2 hl2 (by omega)).mpr ?_
        by_cases hsum : l.1 + r0 < 2 * m
        · rw [Nat.mod_eq_of_lt hsum] at h1
          rw [show l'.1 + r = 2 * m + l.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hl2]
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          rw [show l'.1 + r = l.1 by omega, Nat.mod_eq_of_lt hl2]
      have hl'_cases : l' = j2 ∨ l' = ⟨(j2.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
        by_cases hl'm : l'.1 < m
        · left; apply Fin.ext; dsimp [j2]; rw [hj_eq, Nat.mod_eq_of_lt hl'm]
        · right; apply Fin.ext; dsimp [j2]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hj_eq
          rw [Nat.mod_eq_of_lt (by omega : j.1 + m < 2 * m)]; omega
      have hj2_flip : circUnaryCode m j2 j + circUnaryCode m j2 p =
          circUnaryCode m k2 j + circUnaryCode m k2 p + 1 :=
        zmod2_four_eq _ _ _ _ haj_bits hap_bits
      have hflip_sgn : circUnaryCode m l' j + circUnaryCode m l' p =
          circUnaryCode m k2 j + circUnaryCode m k2 p + 1 := by
        rcases hl'_cases with hj_eq' | hj_eq'
        · rw [hj_eq']; exact hj2_flip
        · rw [hj_eq', hadd_half_sum j2]; exact hj2_flip
      rw [hA_val]
      split_ifs with him
      · simp [Complex.ext_iff, him]
      · simp only [Matrix.smul_apply, smul_eq_mul, hY, hflip_sgn, mul_one]
        push_cast
        have hmul_cancel :
            (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val * (A j2 k2).im *
              (Complex.I * (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p + 1).val) =
            -((A j2 k2).im * Complex.I) := by
          rw [neg_one_pow_zmod2_add_one]
          calc (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val * (A j2 k2).im *
                (Complex.I * -(-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val)
              = -((A j2 k2).im *
                  (((-1 : ℝ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val : ℂ) *
                    (Complex.I *
                      (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val))) := by
                push_cast; ring
            _ = -((A j2 k2).im * Complex.I) := by rw [neg_one_pow_cancel]
        rw [hmul_cancel]
        apply Complex.ext <;> simp
  · have hX : Matrix.pauliHermOp a 0 (circUnaryCode m l) (circUnaryCode m l') = 0 := by
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply]
      simp [hmatch]
    have hY : Matrix.pauliHermOp a b (circUnaryCode m l) (circUnaryCode m l') = 0 := by
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply]
      simp [hmatch]
    have hcond : ¬ ((r = r0 ∧ j.1 = l.1 % m) ∨ (r + r0 = 2 * m ∧ j.1 = l'.1 % m)) :=
      mt hiff.mpr hmatch
    rw [ite_eq_right (fun hc ↦ absurd hc hcond)]
    change ((A j2 k2).re : ℂ) * Matrix.pauliHermOp a 0 (circUnaryCode m l) (circUnaryCode m l') +
        (if (A j2 k2).im = 0 then (0 : QubitOp m)
         else ((((-1 : ℝ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val *
           (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b))
          (circUnaryCode m l) (circUnaryCode m l') = 0
    rw [hX, mul_zero, zero_add]
    split_ifs <;> simp [hY]

/-- Exact subspace compression for `circUnaryBandedQ d A` (`m ≥ 2`) when `A` is Hermitian and
banded circulant of bandwidth `d`. -/
theorem circUnaryBandedQ_compress_eq {m d : ℕ} (hm : 2 ≤ m) {A : TargetOp (Fin (2 * m))}
    (hA : A.IsHermitian)
    (hband : ∀ j : Fin (2 * m), d < j.1 → j.1 < 2 * m - d → A ⟨0, by omega⟩ j = 0)
    (hcirc : ∀ i j : Fin (2 * m),
      A i j = A ⟨0, by omega⟩ ⟨(j.1 + (2 * m - i.1)) % (2 * m), Nat.mod_lt _ (by omega)⟩) :
    (circUnaryIsometry m)ᴴ * circUnaryBandedQ d A * circUnaryIsometry m = A := by
  ext l l'
  rw [circUnaryIsometry_def, basisLift_conjTranspose_mul_mul, circUnaryBandedQ_def]
  simp only [show 1 ≤ m by omega, ↓reduceDIte, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  have hA_conj : ∀ a b : Fin (2 * m), A b a = starRingEnd ℂ (A a b) := fun a b ↦ by
    have hh := congr_fun₂ hA.eq b a
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using hh.symm
  have hdiag_re : ((A ⟨0, by omega⟩ ⟨0, by omega⟩).re : ℂ) = A ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    (Complex.conj_eq_iff_re.mp (hA_conj ⟨0, by omega⟩ ⟨0, by omega⟩).symm)
  have hm_real : (A ⟨0, by omega⟩ ⟨m, by omega⟩).im = 0 := by
    have h1 := hcirc ⟨m, by omega⟩ ⟨0, by omega⟩
    have h2 := hA_conj ⟨0, by omega⟩ ⟨m, by omega⟩
    have hsub : (2 * m - m) % (2 * m) = m := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [zero_add, hsub] at h1
    rw [h1] at h2; exact Complex.conj_eq_iff_im.mp h2.symm
  let r0 := (l'.1 + (2 * m - l.1)) % (2 * m)
  have hl2 := l.2; have hl'2 := l'.2; have hr0_lt : r0 < 2 * m := Nat.mod_lt _ (by omega)
  have hAll_eq : A l l' = A ⟨0, by omega⟩ ⟨r0, hr0_lt⟩ := hcirc l l'
  have hterm : ∀ r ∈ Finset.Icc 1 (min d (m - 1)), (∑ j : Fin m,
      (((A ⟨j.1, by omega⟩ (circShiftIdx m j r)).re : ℂ) *
          Matrix.pauliHermOp (circUnaryDiffVec m j r) 0 (circUnaryCode m l) (circUnaryCode m l') +
        (if (A ⟨j.1, by omega⟩ (circShiftIdx m j r)).im = 0 then (0 : QubitOp m)
         else ((((-1 : ℝ) ^ (circUnaryCode m (circShiftIdx m j r) j +
           circUnaryCode m (circShiftIdx m j r) ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩).val *
           (A ⟨j.1, by omega⟩ (circShiftIdx m j r)).im : ℝ) : ℂ) •
           Matrix.pauliHermOp (circUnaryDiffVec m j r)
             (Pi.single j 1 + Pi.single ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩ 1)))
          (circUnaryCode m l) (circUnaryCode m l'))) =
      if r = r0 ∨ r + r0 = 2 * m then A l l' else 0 := fun r hr ↦ by
    have hr' := Finset.mem_Icc.mp hr
    have hterm_j : ∀ j : Fin m,
        (((A ⟨j.1, by omega⟩ (circShiftIdx m j r)).re : ℂ) *
            Matrix.pauliHermOp (circUnaryDiffVec m j r) 0 (circUnaryCode m l) (circUnaryCode m l') +
          (if (A ⟨j.1, by omega⟩ (circShiftIdx m j r)).im = 0 then (0 : QubitOp m)
           else ((((-1 : ℝ) ^ (circUnaryCode m (circShiftIdx m j r) j +
             circUnaryCode m (circShiftIdx m j r) ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩).val *
             (A ⟨j.1, by omega⟩ (circShiftIdx m j r)).im : ℝ) : ℂ) •
             Matrix.pauliHermOp (circUnaryDiffVec m j r)
               (Pi.single j 1 + Pi.single ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩ 1)))
            (circUnaryCode m l) (circUnaryCode m l')) =
        if (r = r0 ∧ j.1 = l.1 % m) ∨ (r + r0 = 2 * m ∧ j.1 = l'.1 % m) then A l l' else 0 :=
      fun j ↦ by
        simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          circUnaryBanded_term_eval hm hr'.1 (by omega) hA hcirc l l' j
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j]
    split_ifs with hr_cond
    · rcases hr_cond with hr_eq | hr_eq
      · rw [Finset.sum_eq_single ⟨l.1 % m, Nat.mod_lt _ (by omega)⟩]
        · split_ifs with hc
          · rfl
          · exact absurd (Or.inl ⟨hr_eq, rfl⟩) hc
        · intro j _ hj; refine ite_eq_right (fun hc ↦ ?_)
          rcases hc with ⟨_, h1⟩ | ⟨h2, _⟩
          · exact absurd (Fin.ext h1) hj
          · omega
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · rw [Finset.sum_eq_single ⟨l'.1 % m, Nat.mod_lt _ (by omega)⟩]
        · split_ifs with hc
          · rfl
          · exact absurd (Or.inr ⟨hr_eq, rfl⟩) hc
        · intro j _ hj; refine ite_eq_right (fun hc ↦ ?_)
          rcases hc with ⟨h2, _⟩ | ⟨_, h1⟩
          · omega
          · exact absurd (Fin.ext h1) hj
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · exact Finset.sum_eq_zero fun j _ ↦ by
        refine ite_eq_right (fun hc ↦ ?_)
        rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (Or.inl h1) hr_cond
        · exact absurd (Or.inr h1) hr_cond
  rw [Finset.sum_congr rfl fun r hr ↦ hterm r hr]
  have h1_diag : (if circUnaryCode m l = circUnaryCode m l' then (1 : ℂ) else 0) =
      if r0 = 0 then 1 else 0 := by
    have heq_iff : (circUnaryCode m l = circUnaryCode m l') ↔ r0 = 0 := by
      rw [(circUnaryCode_injective m).eq_iff]
      constructor
      · intro h; subst h; simp [r0, show l.1 + (2 * m - l.1) = 2 * m by omega]
      · intro hr0; apply Fin.ext
        have h' := (mod_sub_eq_iff hl2 hl'2 (by omega : 0 < 2 * m)).mp hr0
        rw [Nat.add_zero, Nat.mod_eq_of_lt hl2] at h'
        exact h'.symm
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (heq_iff.mp h1) h2
    · exact absurd (heq_iff.mpr h2) h1
    · rfl
  have hhalf_iff : (circUnaryCode m l = circUnaryCode m l' + fun _ ↦ 1) ↔ r0 = m := by
    have hadd_half : circUnaryCode m l' + (fun _ : Fin m ↦ (1 : ZMod 2)) =
        circUnaryCode m ⟨(l'.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
      (circUnaryCode_add_half_eq l').symm
    rw [hadd_half, (circUnaryCode_injective m).eq_iff, Fin.ext_iff]
    dsimp only
    constructor
    · intro h
      have h1 : (l'.1 + m) % (2 * m) = l.1 := h.symm
      by_cases hl'm : l'.1 < m
      · rw [Nat.mod_eq_of_lt (by omega : l'.1 + m < 2 * m)] at h1
        simp only [r0, ← h1, show l'.1 + (2 * m - (l'.1 + m)) = m by omega,
          Nat.mod_eq_of_lt (by omega : m < 2 * m)]
      · rw [Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega : l'.1 + m - 2 * m < 2 * m)] at h1
        simp only [r0, ← h1, show l'.1 + (2 * m - (l'.1 + m - 2 * m)) = 3 * m by omega]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : 3 * m - 2 * m < 2 * m)]
        omega
    · intro hr0
      have hl'eq := (mod_sub_eq_iff hl2 hl'2 (by omega : m < 2 * m)).mp hr0
      rw [hl'eq]
      by_cases hlm : l.1 < m
      · rw [Nat.mod_eq_of_lt (by omega : l.1 + m < 2 * m),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : 2 * m ≤ l.1 + m),
          Nat.mod_eq_of_lt (by omega : l.1 + m - 2 * m < 2 * m),
          Nat.mod_eq_of_lt (by omega : l.1 + m - 2 * m + m < 2 * m)]; omega
  have hT0 : ((A ⟨0, by omega⟩ ⟨0, by omega⟩).re : ℂ) *
      (1 : QubitOp m) (circUnaryCode m l) (circUnaryCode m l') =
      if r0 = 0 then A l l' else 0 := by
    rw [Matrix.one_apply, h1_diag]
    split_ifs with h0
    · rw [mul_one, hdiag_re, hAll_eq]; congr 1; exact Fin.ext h0.symm
    · rw [mul_zero]
  have hTm : (if hm' : m ≤ d then
      (((A ⟨0, by omega⟩ ⟨m, by omega⟩).re : ℂ) •
        Matrix.pauliHermOp (fun _ ↦ 1) (0 : QubitBasis m)) else 0)
        (circUnaryCode m l) (circUnaryCode m l') =
      if m ≤ d ∧ r0 = m then A l l' else 0 := by
    by_cases hmd : m ≤ d
    · simp only [hmd, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul,
        Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply, mul_zero, ZMod.val_zero,
        Finset.sum_const_zero, pow_zero, one_smul, Matrix.pauliOp_apply]
      by_cases hrm : r0 = m
      · have hceq := hhalf_iff.mpr hrm
        simp only [hceq, ↓reduceIte, hrm, and_self, zero_dotProduct, ZMod.val_zero, pow_zero,
          mul_one]
        rw [show ((A ⟨0, by omega⟩ ⟨m, by omega⟩).re : ℂ) = A ⟨0, by omega⟩ ⟨m, by omega⟩ from
          Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hm_real), hAll_eq]
        congr 1; exact Fin.ext hrm.symm
      · simp [mt hhalf_iff.mp hrm, hrm]
    · simp [hmd]
  have hTm' : (if hm' : m ≤ d then
      ((A ⟨0, by omega⟩ ⟨m, by omega⟩).re : ℂ) •
        Matrix.pauliHermOp (fun _ ↦ 1) (0 : QubitBasis m) else 0)
        (circUnaryCode m l) (circUnaryCode m l') =
      if m ≤ d ∧ r0 = m then A l l' else 0 := hTm
  rw [hT0]
  rw [hTm']
  rcases Nat.lt_trichotomy r0 m with hr0_lt_m | hr0_eq_m | hr0_gt_m
  · by_cases hr0_z : r0 = 0
    · rw [hr0_z]
      simp only [↓reduceIte, show ¬ (m ≤ d ∧ 0 = m) by omega, add_zero]
      rw [add_eq_left]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have hr' := Finset.mem_Icc.mp hr
        simp [show r ≠ 0 by omega, show r ≠ 2 * m by omega]
    · by_cases hr0_d : r0 ≤ d
      · have hsum_r0 : ∑ r ∈ Finset.Icc 1 (min d (m - 1)),
            (if r = r0 ∨ r + r0 = 2 * m then A l l' else 0) = A l l' := by
          rw [Finset.sum_eq_single r0]
          · simp
          · intro r hr hne
            have hr' := Finset.mem_Icc.mp hr
            simp [hne, show r + r0 ≠ 2 * m by omega]
          · intro hmem
            exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_min hr0_d (by omega)⟩) hmem
        simp [hr0_z, hsum_r0, show ¬ (m ≤ d ∧ r0 = m) by omega]
      · have hA0 : A l l' = 0 := by
          rw [hAll_eq]; exact hband ⟨r0, hr0_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
        simp [hr0_z, hA0]
  · rw [hr0_eq_m]
    have hsum0 : ∑ r ∈ Finset.Icc 1 (min d (m - 1)),
        (if r = m ∨ r + m = 2 * m then A l l' else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr' := Finset.mem_Icc.mp hr
        simp [show r ≠ m by omega, show r + m ≠ 2 * m by omega]
    by_cases hmd : m ≤ d
    · simp [show m ≠ 0 by omega, hsum0, hmd]
    · have hA0 : A l l' = 0 := by
        rw [hAll_eq]; exact hband ⟨r0, hr0_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
      simp [show m ≠ 0 by omega, hmd, hA0]
  · let r1 := 2 * m - r0
    have hr1_ge : 1 ≤ r1 := by omega
    have hr1_lt : r1 < m := by omega
    by_cases hr1_d : r1 ≤ d
    · have hsum_r1 : ∑ r ∈ Finset.Icc 1 (min d (m - 1)),
          (if r = r0 ∨ r + r0 = 2 * m then A l l' else 0) = A l l' := by
        rw [Finset.sum_eq_single r1]
        · simp [show r1 + r0 = 2 * m by omega]
        · intro r hr _
          have hr' := Finset.mem_Icc.mp hr
          simp [show r ≠ r0 by omega, show r + r0 ≠ 2 * m by omega]
        · intro hmem
          exact absurd (Finset.mem_Icc.mpr ⟨hr1_ge, le_min hr1_d (by omega)⟩) hmem
      simp [show r0 ≠ 0 by omega, hsum_r1, show ¬ (m ≤ d ∧ r0 = m) by omega]
    · have hA0 : A l l' = 0 := by
        rw [hAll_eq]; exact hband ⟨r0, hr0_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
      simp [show r0 ≠ 0 by omega, hA0]

/-- For `d = 1` and `m ≥ 2`, `circUnaryBandedQ 1` on `(cycleGraph (2 * m)).adjMatrix ℂ` equals
the cycle embedding `circUnaryQ m`. -/
theorem circUnaryBandedQ_cycleGraph_eq {m : ℕ} (hm : 2 ≤ m) :
    circUnaryBandedQ 1 ((SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ) = circUnaryQ m := by
  rw [circUnaryBandedQ_def, circUnaryQ_def]
  simp only [show 1 ≤ m by omega, ↓reduceDIte, show min 1 (m - 1) = 1 by omega, Finset.Icc_self,
    Finset.sum_singleton, show ¬ m ≤ 1 by omega, add_zero]
  have h00 : ((SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    simp [SimpleGraph.adjMatrix_apply]
  rw [h00, Complex.zero_re, Complex.ofReal_zero, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjr : j.1 + 1 < 2 * m := by omega
  have hsub : (circShiftIdx m j 1 - ⟨j.1, by omega⟩ : Fin (2 * m)).val = 1 := by
    rw [Fin.val_sub, circShiftIdx_val, Nat.mod_eq_of_lt hjr]
    rw [show 2 * m - j.1 + (j.1 + 1) = 2 * m + 1 by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hAdj : ((SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ) ⟨j.1, by omega⟩
      (circShiftIdx m j 1) = 1 := by
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.cycleGraph_adj', hsub]
  simp only [hAdj, Complex.one_re, Complex.one_im, Complex.ofReal_one, one_smul, ↓reduceIte,
    add_zero]
  have ha : circUnaryDiffVec m j 1 = Pi.single j 1 := by
    ext p
    simp only [circUnaryDiffVec_def, Pi.add_apply, circUnaryCode_apply, circShiftIdx_val,
      Nat.mod_eq_of_lt hjr, j.2, ↓reduceIte, Pi.single_apply]
    by_cases hjm : j.1 + 1 < m
    · simp only [hjm, ↓reduceIte]
      by_cases hpj : p = j
      · subst hpj
        simp only [show ¬ p.1 < p.1 by omega, show p.1 < p.1 + 1 by omega, ↓reduceIte]
        decide
      · have hpv : p.1 ≠ j.1 := fun h ↦ hpj (Fin.ext h)
        simp only [hpj, ↓reduceIte]
        by_cases hlt : p.1 < j.1
        · simp only [hlt, show p.1 < j.1 + 1 by omega, ↓reduceIte]; decide
        · simp only [hlt, show ¬ p.1 < j.1 + 1 by omega, ↓reduceIte]; decide
    · have hj_eq : j.1 = m - 1 := by omega
      simp only [hjm, ↓reduceIte]
      have hj1_eq : m - 1 + 1 = m := by omega
      by_cases hpj : p = j
      · subst hpj
        simp only [hj_eq, hj1_eq, lt_self_iff_false, ↓reduceIte, tsub_self, not_lt_zero]
        decide
      · have hp2 := p.2
        have hpv : p.1 ≠ m - 1 := fun h ↦ hpj (Fin.ext (by omega))
        simp only [hpj, hj_eq, hj1_eq, ↓reduceIte, tsub_self, not_lt_zero,
          show p.1 < m - 1 by omega]
        decide
  rw [ha, pauliXAt_def]

end

end Papers.arxiv_2401_08550
