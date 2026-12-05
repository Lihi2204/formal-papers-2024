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

public import Papers.arxiv_2401_08550.SparseEmbeddings.CirculantAntiferro

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# Circulant Shift Bit-Difference Masks and Matching Lemmas

Supporting arithmetic and bit-difference infrastructure for general `2m × 2m` banded circulant
Hamiltonian embeddings on `m` qubits (`main.tex:379`, `tab:sparse-embedding`, `appendix.tex:498`).

## Main declarations

- `Papers.«arxiv-2401.08550».circShiftIdx`, `circUnaryDiffVec`,
  `circUnaryDiffVec_weight_le`, `circUnaryDiffVec_term_weight_le`.
- `Papers.«arxiv-2401.08550».circUnaryCode_add_half_eq`, `mod_sub_eq_iff`,
  `circUnaryDiffVec_match`, `circUnaryDiffVec_match_r0`.

## Source correspondence

Corresponds to `arXiv:2401.08550v1`:
- `main.tex:379, 397` (`\label{tab:sparse-embedding}`) and `appendix.tex:498`: cyclic bit-difference
  vectors between circulant unary codewords and their symplectic Pauli weights.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Circulant Shift Indices and Bit-Difference Vectors -/

/-- Shifted vertex `(j + r) mod (2m)` in `Fin (2 * m)` for `j : Fin m` and `r : ℕ`. -/
def circShiftIdx (m : ℕ) (j : Fin m) (r : ℕ) : Fin (2 * m) :=
  ⟨(j.1 + r) % (2 * m), Nat.mod_lt _ (by have := j.2; omega)⟩

theorem circShiftIdx_def (m : ℕ) (j : Fin m) (r : ℕ) :
    circShiftIdx m j r = ⟨(j.1 + r) % (2 * m), Nat.mod_lt _ (by have := j.2; omega)⟩ := by
  unfold circShiftIdx; rfl

@[simp, grind =] theorem circShiftIdx_val (m : ℕ) (j : Fin m) (r : ℕ) :
    (circShiftIdx m j r).1 = (j.1 + r) % (2 * m) := by
  unfold circShiftIdx; rfl

/-- Pauli-`X` bitstring mask between `circUnaryCode m j` and `circUnaryCode m (j + r)`. -/
def circUnaryDiffVec (m : ℕ) (j : Fin m) (r : ℕ) : QubitBasis m :=
  circUnaryCode m ⟨j.1, by have := j.2; omega⟩ + circUnaryCode m (circShiftIdx m j r)

theorem circUnaryDiffVec_def (m : ℕ) (j : Fin m) (r : ℕ) :
    circUnaryDiffVec m j r =
      circUnaryCode m ⟨j.1, by have := j.2; omega⟩ + circUnaryCode m (circShiftIdx m j r) := by
  unfold circUnaryDiffVec; rfl

private lemma zmod2_xor_iff (a b c : ZMod 2) : a = b + c ↔ a + b = c := by
  revert a b c; decide

private lemma ite_zmod2_congr {P Q : Prop} [Decidable P] [Decidable Q] (a b : ZMod 2)
    (h : P ↔ Q) : (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P <;> simp [hP, h.mp, mt h.mpr]

private lemma zmod2_ite_add (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ZMod 2) else 0) + (if q then 1 else 0) = if p ≠ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, show (1 + 1 : ZMod 2) = 0 by decide]

private lemma zmod2_ite_add_opp (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ZMod 2) else 0) + (if q then 0 else 1) = if p ≠ q then 0 else 1 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, show (1 + 1 : ZMod 2) = 0 by decide]

private lemma zmod2_ite_opp_opp (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (0 : ZMod 2) else 1) + (if q then 0 else 1) = if p ≠ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, show (1 + 1 : ZMod 2) = 0 by decide]

/-- Half-cycle shift flips all `m` bits of `circUnaryCode m x`. -/
theorem circUnaryCode_add_half_eq {m : ℕ} (x : Fin (2 * m)) :
    circUnaryCode m ⟨(x.1 + m) % (2 * m), Nat.mod_lt _ (by have := x.2; omega)⟩ =
      circUnaryCode m x + fun _ ↦ 1 := by
  ext p
  have hx := x.2
  simp only [circUnaryCode_apply, Pi.add_apply]
  by_cases hxm : x.1 < m
  · have hmod : (x.1 + m) % (2 * m) = x.1 + m := Nat.mod_eq_of_lt (by omega)
    simp only [hxm, hmod, show ¬ x.1 + m < m by omega, ↓reduceIte, show x.1 + m - m = x.1 by omega]
    by_cases hpx : p.1 < x.1 <;> simp only [hpx, ↓reduceIte] <;> decide
  · have hmod : (x.1 + m) % (2 * m) = x.1 - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hxm, hmod, show x.1 - m < m by omega, ↓reduceIte]
    by_cases hpx : p.1 < x.1 - m <;> simp only [hpx, ↓reduceIte] <;> decide

/-- Symplectic weight bound `pauliSymplecticWeight (circUnaryDiffVec m j r) 0 ≤ r`. -/
theorem circUnaryDiffVec_weight_le {m r : ℕ} (j : Fin m) (hr : 1 ≤ r) (hrm : r < m) :
    QuantumCode.pauliSymplecticWeight (circUnaryDiffVec m j r) 0 ≤ r := by
  rw [QuantumCode.pauliSymplecticWeight_def]
  have hjr : j.1 + r < 2 * m := by omega
  let S := Finset.univ.filter fun p : Fin m ↦ circUnaryDiffVec m j r p ≠ 0 ∨ (0 : ZMod 2) ≠ 0
  by_cases hsum : j.1 + r < m
  · have hmem : ∀ p ∈ S, j.1 ≤ p.1 ∧ p.1 < j.1 + r := fun p hp ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false,
        or_false, circUnaryDiffVec_def, Pi.add_apply, circUnaryCode_apply, circShiftIdx_val,
        Nat.mod_eq_of_lt hjr, j.2, hsum, ↓reduceIte] at hp
      by_cases h1 : p.1 < j.1 <;> by_cases h2 : p.1 < j.1 + r <;>
        simp only [h1, h2, ↓reduceIte] at hp <;> first | exact absurd rfl hp | omega
    calc S.card
        = (Finset.image (fun p : Fin m ↦ p.1 - j.1) S).card :=
          (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ Fin.ext (by
            have := (hmem p₁ hp₁).1; have := (hmem p₂ hp₂).1; omega)).symm
      _ ≤ (Finset.range r).card := Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          have := hmem p hp; exact Finset.mem_range.mpr (by omega)
      _ = r := Finset.card_range r
  · let a := j.1 + r - m
    have hmem : ∀ p ∈ S, p.1 < a ∨ j.1 ≤ p.1 := fun p hp ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false,
        or_false, circUnaryDiffVec_def, Pi.add_apply, circUnaryCode_apply, circShiftIdx_val,
        Nat.mod_eq_of_lt hjr, j.2, hsum, ↓reduceIte] at hp
      by_cases h1 : p.1 < j.1 <;> by_cases h2 : p.1 < a <;>
        simp only [a, h1, h2, ↓reduceIte] at hp
      · exact Or.inl h2
      · exfalso; apply hp; decide
      · exact Or.inl h2
      · exact Or.inr (Nat.le_of_not_lt h1)
    calc S.card
        = (Finset.image (fun p : Fin m ↦ if p.1 < a then p.1 else p.1 - (j.1 - a)) S).card :=
          (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ Fin.ext (by
            have hc1 := hmem p₁ hp₁; have hc2 := hmem p₂ hp₂
            split_ifs at heq <;> omega)).symm
      _ ≤ (Finset.range r).card := Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          have hc := hmem p hp; have hp2 := p.2
          split_ifs <;> exact Finset.mem_range.mpr (by omega)
      _ = r := Finset.card_range r

/-- Symplectic weight bound for the imaginary part `pauliHermOp (circUnaryDiffVec m j r) b`. -/
theorem circUnaryDiffVec_term_weight_le {m r : ℕ} (j : Fin m) (hr : 1 ≤ r) (hrm : r < m) :
    let p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩
    QuantumCode.pauliSymplecticWeight (circUnaryDiffVec m j r)
      (Pi.single j 1 + Pi.single p 1) ≤ r + 1 := by
  intro p
  let a := circUnaryDiffVec m j r
  let S_a := Finset.univ.filter fun i : Fin m ↦ a i ≠ 0
  let S_ab := Finset.univ.filter fun i : Fin m ↦
    a i ≠ 0 ∨ (Pi.single j 1 + Pi.single p 1 : QubitBasis m) i ≠ 0
  have ha_j : a j ≠ 0 := by
    simp only [a, circUnaryDiffVec_def, Pi.add_apply, circUnaryCode_apply, circShiftIdx_val,
      Nat.mod_eq_of_lt (by omega : j.1 + r < 2 * m), j.2, ↓reduceIte]
    by_cases hsum : j.1 + r < m
    · simp only [hsum, ↓reduceIte, show ¬ j.1 < j.1 by omega, show j.1 < j.1 + r by omega]
      decide
    · simp only [hsum, ↓reduceIte, show ¬ j.1 < j.1 by omega,
        show ¬ j.1 < j.1 + r - m by omega]
      decide
  have hsub : S_ab ⊆ insert p S_a := fun i hi ↦ by
    simp only [S_ab, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, S_a, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with h | h
    · right; exact h
    · by_cases hip : i = p
      · left; exact hip
      · by_cases hij : i = j
        · right; subst hij; exact ha_j
        · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hip] at h
  rw [QuantumCode.pauliSymplecticWeight_def]
  have hwa : S_a.card ≤ r := by
    have := circUnaryDiffVec_weight_le j hr hrm
    rw [QuantumCode.pauliSymplecticWeight_def] at this
    simpa [S_a, a] using this
  calc S_ab.card ≤ (insert p S_a).card := Finset.card_le_card hsub
    _ ≤ S_a.card + 1 := Finset.card_insert_le _ _
    _ ≤ r + 1 := by omega

/-! ### 2. Circulant Difference Matching Lemmas -/

private lemma interval_eq_iff {m a b c d : ℕ} (hab : a < b) (hcd : c < d) (hb : b ≤ m)
    (hd : d ≤ m) (h : ∀ p < m, (a ≤ p ∧ p < b) ↔ (c ≤ p ∧ p < d)) : a = c ∧ b = d := by
  constructor
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (h a (by omega)).mp ⟨le_rfl, hab⟩; omega
    · have := (h c (by omega)).mpr ⟨le_rfl, hcd⟩; omega
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (h (d - 1) (by omega)).mpr ⟨by omega, by omega⟩; omega
    · have := (h (b - 1) (by omega)).mp ⟨by omega, by omega⟩; omega

private lemma ne_lt_iff_min_max (a b p : ℕ) :
    ((p < a) ≠ (p < b)) ↔ (min a b ≤ p ∧ p < max a b) := by
  by_cases ha : p < a <;> by_cases hb : p < b <;> simp [ha, hb] <;> omega

private lemma circUnaryCode_add_apply {m : ℕ} (x y : Fin (2 * m)) (p : Fin m) :
    (circUnaryCode m x + circUnaryCode m y) p =
      if (x.1 < m) = (y.1 < m) then
        (if min (x.1 % m) (y.1 % m) ≤ p.1 ∧ p.1 < max (x.1 % m) (y.1 % m) then 1 else 0)
      else
        (if min (x.1 % m) (y.1 % m) ≤ p.1 ∧ p.1 < max (x.1 % m) (y.1 % m) then 0 else 1) := by
  have hx := x.2; have hy := y.2
  have hmod : ∀ z : Fin (2 * m), z.1 % m = if z.1 < m then z.1 else z.1 - m := fun z ↦ by
    have hz := z.2; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Pi.add_apply, circUnaryCode_apply, circUnaryCode_apply, hmod x, hmod y]
  by_cases h1 : x.1 < m <;> by_cases h2 : y.1 < m <;> simp only [h1, h2, ↓reduceIte]
  · rw [zmod2_ite_add]
    exact ite_zmod2_congr 1 0 (ne_lt_iff_min_max x.1 y.1 p.1)
  · rw [zmod2_ite_add_opp]
    exact ite_zmod2_congr 0 1 (ne_lt_iff_min_max x.1 (y.1 - m) p.1)
  · rw [add_comm, zmod2_ite_add_opp]
    exact ite_zmod2_congr 0 1 (ne_comm.trans (ne_lt_iff_min_max (x.1 - m) y.1 p.1))
  · rw [zmod2_ite_opp_opp]
    exact ite_zmod2_congr 1 0 (ne_lt_iff_min_max (x.1 - m) (y.1 - m) p.1)

/-- Modular subtraction equivalence `(y + (N - x)) % N = r ↔ y = (x + r) % N`. -/
theorem mod_sub_eq_iff {N x y r : ℕ} (hx : x < N) (hy : y < N) (hr : r < N) :
    (y + (N - x)) % N = r ↔ y = (x + r) % N := by
  by_cases hxy : x ≤ y
  · rw [show y + (N - x) = N + (y - x) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : y - x < N)]
    by_cases hxr : x + r < N
    · rw [Nat.mod_eq_of_lt hxr]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : y + (N - x) < N)]
    by_cases hxr : x + r < N
    · rw [Nat.mod_eq_of_lt hxr]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Exact classification of codeword pairs differing by `circUnaryDiffVec m j r`. -/
theorem circUnaryDiffVec_match {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r < m)
    (j : Fin m) (l l' : Fin (2 * m)) :
    (circUnaryCode m l = circUnaryCode m l' + circUnaryDiffVec m j r) ↔
      (l.1 = j.1 ∧ l' = circShiftIdx m j r) ∨
      (l = circShiftIdx m j r ∧ l'.1 = j.1) ∨
      (l.1 = j.1 + m ∧ l'.1 = (j.1 + r + m) % (2 * m)) ∨
      (l.1 = (j.1 + r + m) % (2 * m) ∧ l'.1 = j.1 + m) := by
  let j2 : Fin (2 * m) := ⟨j.1, by omega⟩
  let k2 : Fin (2 * m) := circShiftIdx m j r
  have hflip : ∀ a b : Fin (2 * m),
      (circUnaryCode m a = circUnaryCode m b + circUnaryDiffVec m j r) ↔
      (circUnaryCode m a + circUnaryCode m b = circUnaryCode m j2 + circUnaryCode m k2) :=
    fun a b ↦ ⟨fun h ↦ funext fun p ↦ (zmod2_xor_iff _ _ _).mp (congrFun h p),
      fun h ↦ funext fun p ↦ (zmod2_xor_iff _ _ _).mpr (congrFun h p)⟩
  rw [hflip]
  have hjr : j.1 + r < 2 * m := by omega
  have hl2 := l.2; have hl'2 := l'.2
  have hmod_m : ∀ x : Fin (2 * m), x.1 % m = if m ≤ x.1 then x.1 - m else x.1 := fun x ↦ by
    have := x.2; split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro heq
    have hm1 := congrFun heq ⟨m - 1, by omega⟩
    rw [circUnaryCode_add_apply, circUnaryCode_add_apply] at hm1
    have hnot_max : ∀ x y : Fin (2 * m), ¬ (m - 1 < max (x.1 % m) (y.1 % m)) := fun x y ↦ by
      have hx := Nat.mod_lt x.1 (by omega : 0 < m); have hy := Nat.mod_lt y.1 (by omega : 0 < m)
      omega
    have hm1_lhs : ¬ (m - 1 < max (l.1 % m) (l'.1 % m)) := hnot_max l l'
    have hm1_rhs : ¬ (m - 1 < max (j2.1 % m) (k2.1 % m)) := hnot_max j2 k2
    have hjk_cmp : ((j2.1 < m) = (k2.1 < m)) ↔ (j.1 + r < m) := by
      simp [j2, k2, j.2, Nat.mod_eq_of_lt hjr]
    simp only [hm1_lhs, hm1_rhs, and_false, ↓reduceIte, hjk_cmp] at hm1
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have hsame_iff : ((l.1 < m) = (l'.1 < m)) ↔ (j.1 + r < m) := by
      by_cases h1 : (l.1 < m) = (l'.1 < m) <;> by_cases h2 : j.1 + r < m <;>
        simp [h1, h2, h01, h01.symm] at hm1 ⊢
    have hints : ∀ p : Fin m,
        (min (l.1 % m) (l'.1 % m) ≤ p.1 ∧ p.1 < max (l.1 % m) (l'.1 % m)) ↔
        (min (j2.1 % m) (k2.1 % m) ≤ p.1 ∧ p.1 < max (j2.1 % m) (k2.1 % m)) := fun p ↦ by
      have hp := congrFun heq p
      rw [circUnaryCode_add_apply, circUnaryCode_add_apply] at hp
      by_cases hjrm : j.1 + r < m
      · have h1 : (l.1 < m) = (l'.1 < m) := hsame_iff.mpr hjrm
        have h2 : (j2.1 < m) = (k2.1 < m) := by
          simp [j2, k2, j.2, Nat.mod_eq_of_lt hjr, hjrm]
        simp only [h1, h2, ↓reduceIte] at hp
        by_cases a1 : min (l.1 % m) (l'.1 % m) ≤ p.1 ∧ p.1 < max (l.1 % m) (l'.1 % m) <;>
          by_cases a2 : min (j2.1 % m) (k2.1 % m) ≤ p.1 ∧ p.1 < max (j2.1 % m) (k2.1 % m) <;>
          simp only [a1, a2, ↓reduceIte] at hp
        · exact ⟨fun _ ↦ a2, fun _ ↦ a1⟩
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact ⟨fun h ↦ absurd h a1, fun h ↦ absurd h a2⟩
      · have h1 : (l.1 < m) ≠ (l'.1 < m) := fun h ↦ hjrm (hsame_iff.mp h)
        have h2 : (j2.1 < m) ≠ (k2.1 < m) := by
          simp [j2, k2, j.2, Nat.mod_eq_of_lt hjr, hjrm]
        simp only [h1, h2, ↓reduceIte] at hp
        by_cases a1 : min (l.1 % m) (l'.1 % m) ≤ p.1 ∧ p.1 < max (l.1 % m) (l'.1 % m) <;>
          by_cases a2 : min (j2.1 % m) (k2.1 % m) ≤ p.1 ∧ p.1 < max (j2.1 % m) (k2.1 % m) <;>
          simp only [a1, a2, ↓reduceIte] at hp
        · exact ⟨fun _ ↦ a2, fun _ ↦ a1⟩
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact ⟨fun h ↦ absurd h a1, fun h ↦ absurd h a2⟩
    have hj2v : j2.1 = j.1 := rfl
    have hk2v : k2.1 = j.1 + r := by simp [k2, Nat.mod_eq_of_lt hjr]
    have hjk_ne : j2.1 % m ≠ k2.1 % m := by
      rw [hmod_m j2, hmod_m k2, hj2v, hk2v]
      by_cases hjrm : m ≤ j.1 + r <;>
        simp only [show ¬ m ≤ j.1 by omega, hjrm, ↓reduceIte] <;> omega
    have hjk_lt : min (j2.1 % m) (k2.1 % m) < max (j2.1 % m) (k2.1 % m) := by omega
    have hlm_lt : min (l.1 % m) (l'.1 % m) < max (l.1 % m) (l'.1 % m) := by
      by_contra hge
      have hw := (hints ⟨min (j2.1 % m) (k2.1 % m), by
        have := Nat.mod_lt j2.1 (by omega : 0 < m)
        have := Nat.mod_lt k2.1 (by omega : 0 < m); omega⟩).mpr ⟨le_rfl, hjk_lt⟩
      dsimp only at hw; omega
    obtain ⟨ha, hb⟩ := interval_eq_iff hlm_lt hjk_lt
      (by have := Nat.mod_lt l.1 (by omega : 0 < m)
          have := Nat.mod_lt l'.1 (by omega : 0 < m); omega)
      (by have := Nat.mod_lt j2.1 (by omega : 0 < m)
          have := Nat.mod_lt k2.1 (by omega : 0 < m); omega)
      (fun p hp ↦ hints ⟨p, hp⟩)
    rw [hmod_m l, hmod_m l', hmod_m j2, hmod_m k2, hj2v, hk2v] at ha hb
    by_cases hjrm : j.1 + r < m
    · have hsame := hsame_iff.mpr hjrm
      simp only [show ¬ m ≤ j.1 by omega, show ¬ m ≤ j.1 + r by omega, ↓reduceIte,
        min_eq_left (by omega : j.1 ≤ j.1 + r),
        max_eq_right (by omega : j.1 ≤ j.1 + r)] at ha hb
      by_cases h1 : m ≤ l.1
      · have h2 : m ≤ l'.1 := by by_contra h2'; simp [show ¬ l.1 < m by omega,
          show l'.1 < m by omega] at hsame
        simp only [h1, h2, ↓reduceIte] at ha hb
        have hmod : (j.1 + r + m) % (2 * m) = j.1 + r + m := Nat.mod_eq_of_lt (by omega)
        rcases le_total (l.1 - m) (l'.1 - m) with hle | hle
        · rw [min_eq_left hle] at ha; rw [max_eq_right hle] at hb
          right; right; left; exact ⟨by omega, by rw [hmod]; omega⟩
        · rw [min_eq_right hle] at ha; rw [max_eq_left hle] at hb
          right; right; right; exact ⟨by rw [hmod]; omega, by omega⟩
      · have h2 : ¬ m ≤ l'.1 := fun h2' ↦ by
          simp [show l.1 < m by omega, show ¬ l'.1 < m by omega] at hsame
        simp only [h1, h2, ↓reduceIte] at ha hb
        rcases le_total l.1 l'.1 with hle | hle
        · rw [min_eq_left hle] at ha; rw [max_eq_right hle] at hb
          left; exact ⟨by omega, Fin.ext (by rw [hk2v]; omega)⟩
        · rw [min_eq_right hle] at ha; rw [max_eq_left hle] at hb
          right; left; exact ⟨Fin.ext (by rw [hk2v]; omega), by omega⟩
    · have hdiff : (l.1 < m) ≠ (l'.1 < m) := fun h ↦ hjrm (hsame_iff.mp h)
      simp only [show ¬ m ≤ j.1 by omega, show m ≤ j.1 + r by omega, ↓reduceIte,
        min_eq_right (by omega : j.1 + r - m ≤ j.1),
        max_eq_left (by omega : j.1 + r - m ≤ j.1)] at ha hb
      have hmod_wrap : (j.1 + r + m) % (2 * m) = j.1 + r - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      by_cases h1 : m ≤ l.1
      · have h2 : ¬ m ≤ l'.1 := fun h2' ↦ hdiff (by simp [show ¬ l.1 < m by omega,
          show ¬ l'.1 < m by omega])
        simp only [h1, h2, ↓reduceIte] at ha hb
        rcases le_total (l.1 - m) l'.1 with hle | hle
        · rw [min_eq_left hle] at ha; rw [max_eq_right hle] at hb
          right; left; exact ⟨Fin.ext (by rw [hk2v]; omega), by omega⟩
        · rw [min_eq_right hle] at ha; rw [max_eq_left hle] at hb
          right; right; left; exact ⟨by omega, by rw [hmod_wrap]; omega⟩
      · have h2 : m ≤ l'.1 := by
          by_contra hn; exact hdiff (by simp [show l.1 < m by omega, show l'.1 < m by omega])
        simp only [h1, h2, ↓reduceIte] at ha hb
        rcases le_total l.1 (l'.1 - m) with hle | hle
        · rw [min_eq_left hle] at ha; rw [max_eq_right hle] at hb
          right; right; right; exact ⟨by rw [hmod_wrap]; omega, by omega⟩
        · rw [min_eq_right hle] at ha; rw [max_eq_left hle] at hb
          left; exact ⟨by omega, Fin.ext (by rw [hk2v]; omega)⟩
  · rintro (⟨hlj, hlk⟩ | ⟨hlk, hlj⟩ | ⟨hlj, hlk⟩ | ⟨hlk, hlj⟩)
    · rw [show l = j2 from Fin.ext hlj, hlk]
    · rw [hlk, show l' = j2 from Fin.ext hlj, add_comm (circUnaryCode m j2)]
    · have hl_eq : l = ⟨(j2.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp [j2]; rw [Nat.mod_eq_of_lt (by omega : j.1 + m < 2 * m)]; exact hlj)
      have hl'_eq : l' = ⟨(k2.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp [k2, Nat.mod_eq_of_lt hjr, hlk])
      have hc1 : circUnaryCode m l = circUnaryCode m j2 + fun _ ↦ 1 := by
        rw [hl_eq]; exact circUnaryCode_add_half_eq j2
      have hc2 : circUnaryCode m l' = circUnaryCode m k2 + fun _ ↦ 1 := by
        rw [hl'_eq]; exact circUnaryCode_add_half_eq k2
      rw [hc1, hc2]
      ext p; simp only [Pi.add_apply]
      have hx : ∀ x y : ZMod 2, (x + 1) + (y + 1) = x + y := by decide
      exact hx _ _
    · have hl_eq : l = ⟨(k2.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp [k2, Nat.mod_eq_of_lt hjr, hlk])
      have hl'_eq : l' = ⟨(j2.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp [j2]; rw [Nat.mod_eq_of_lt (by omega : j.1 + m < 2 * m)]; exact hlj)
      have hc1 : circUnaryCode m l = circUnaryCode m k2 + fun _ ↦ 1 := by
        rw [hl_eq]; exact circUnaryCode_add_half_eq k2
      have hc2 : circUnaryCode m l' = circUnaryCode m j2 + fun _ ↦ 1 := by
        rw [hl'_eq]; exact circUnaryCode_add_half_eq j2
      rw [hc1, hc2]
      ext p; simp only [Pi.add_apply]
      have hx : ∀ x y : ZMod 2, (x + 1) + (y + 1) = y + x := by decide
      exact hx _ _

/-- Cyclic offset classification for `circUnaryCode m l = circUnaryCode m l' + circUnaryDiffVec`. -/
theorem circUnaryDiffVec_match_r0 {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r < m)
    (j : Fin m) (l l' : Fin (2 * m)) :
    let r0 := (l'.1 + (2 * m - l.1)) % (2 * m)
    (circUnaryCode m l = circUnaryCode m l' + circUnaryDiffVec m j r) ↔
      ((r = r0 ∧ j.1 = l.1 % m) ∨ (r + r0 = 2 * m ∧ j.1 = l'.1 % m)) := by
  intro r0
  rw [circUnaryDiffVec_match hm hr hrm j l l']
  have hl2 := l.2; have hl'2 := l'.2; have hjr : j.1 + r < 2 * m := by omega
  have hrev_iff : ∀ a b : Fin (2 * m),
      (b.1 + (2 * m - a.1)) % (2 * m) = r ↔
        r + (a.1 + (2 * m - b.1)) % (2 * m) = 2 * m := fun a b ↦ by
    have ha2 := a.2; have hb2 := b.2
    rw [mod_sub_eq_iff ha2 hb2 (by omega)]
    let s := (a.1 + (2 * m - b.1)) % (2 * m)
    have hs_lt : s < 2 * m := Nat.mod_lt _ (by omega)
    have ha_eq : a.1 = (b.1 + s) % (2 * m) := (mod_sub_eq_iff hb2 ha2 hs_lt).mp rfl
    constructor
    · intro hb_eq
      by_cases h1 : a.1 + r < 2 * m <;> by_cases h2 : b.1 + s < 2 * m
      · rw [Nat.mod_eq_of_lt h1] at hb_eq; rw [Nat.mod_eq_of_lt h2] at ha_eq; omega
      · rw [Nat.mod_eq_of_lt h1] at hb_eq
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ha_eq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hb_eq
        rw [Nat.mod_eq_of_lt h2] at ha_eq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hb_eq
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ha_eq; omega
    · intro hrs
      by_cases h1 : b.1 + s < 2 * m
      · rw [Nat.mod_eq_of_lt h1] at ha_eq
        rw [show a.1 + r = 2 * m + b.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb2]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ha_eq
        rw [show a.1 + r = b.1 by omega, Nat.mod_eq_of_lt hb2]
  have hr_eq : ∀ a b : Fin (2 * m), (b.1 + (2 * m - a.1)) % (2 * m) = r ↔
      (a.1 < m ∧ b.1 = (a.1 % m + r) % (2 * m)) ∨
      (m ≤ a.1 ∧ b.1 = (a.1 % m + r + m) % (2 * m)) := fun a b ↦ by
    have ha2 := a.2; have hb2 := b.2
    rw [mod_sub_eq_iff ha2 hb2 (by omega)]
    by_cases ham : a.1 < m
    · simp [ham, Nat.mod_eq_of_lt ham]
    · have hmod : a.1 % m = a.1 - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [ham, show m ≤ a.1 by omega, hmod, show a.1 - m + r + m = a.1 + r by omega]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; refine ⟨?_, by rw [h1, Nat.mod_eq_of_lt j.2]⟩
      symm; exact (hr_eq l l').mpr (Or.inl ⟨by omega, by simp [h1, h2, Nat.mod_eq_of_lt j.2]⟩)
    · right; refine ⟨?_, by rw [h2, Nat.mod_eq_of_lt j.2]⟩
      exact (hrev_iff l' l).mp
        ((hr_eq l' l).mpr (Or.inl ⟨by omega, by simp [h1, h2, Nat.mod_eq_of_lt j.2]⟩))
    · left; refine ⟨?_, by rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]⟩
      symm; refine (hr_eq l l').mpr (Or.inr ⟨by omega, ?_⟩)
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2, h2]
    · right; refine ⟨?_, by rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]⟩
      exact (hrev_iff l' l).mp ((hr_eq l' l).mpr (Or.inr ⟨by omega, by
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2, h1]⟩))
  · rintro (⟨hreq, hjeq⟩ | ⟨hreq, hjeq⟩)
    · rcases (hr_eq l l').mp hreq.symm with ⟨hlm, hl'⟩ | ⟨hlm, hl'⟩
      · left; exact ⟨by rw [hjeq, Nat.mod_eq_of_lt hlm], Fin.ext (by simp [← hjeq, hl'])⟩
      · right; right; left
        have hmod : l.1 % m = l.1 - m := by
          rw [Nat.mod_eq_sub_mod hlm, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by omega, by rw [← hjeq] at hl'; exact hl'⟩
    · have hs : (l.1 + (2 * m - l'.1)) % (2 * m) = r := (hrev_iff l' l).mpr hreq
      rcases (hr_eq l' l).mp hs with ⟨hl'm, hl⟩ | ⟨hl'm, hl⟩
      · right; left
        exact ⟨Fin.ext (by simp [← hjeq, hl]), by rw [hjeq, Nat.mod_eq_of_lt hl'm]⟩
      · right; right; right
        have hmod : l'.1 % m = l'.1 - m := by
          rw [Nat.mod_eq_sub_mod hl'm, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by rw [← hjeq] at hl; exact hl, by omega⟩

end

end Papers.arxiv_2401_08550
