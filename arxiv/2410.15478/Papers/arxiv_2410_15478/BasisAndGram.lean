module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Bobadilla Osses, Mauricio Godoy
   Molina, "Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$
   induced by its Killing form", arXiv:2410.15478, https://arxiv.org/abs/2410.15478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DynkinIndex
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Basis, Killing-Trace Gram Matrix, Eigenspaces, and Bracket Generation of `sl (Fin n) ℝ`

Formalization of the algebraic framework in Section 3 of Abraham
Bobadilla Osses and Mauricio Godoy Molina, *Left-invariant distributions and metric Hamiltonians on
$\mathrm{SL}(n, \mathbb{R})$ induced by its Killing form* (`arXiv:2410.15478v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2410_15478.lexUpperTriEquiv`, `eOne`, `eTwo`, `eDiag`, `basisB`: explicit
  lexicographical upper-triangular indexing and ordered basis of `sl (Fin n) ℝ`.
* `Papers.arxiv_2410_15478.pMatrix`, `pMatrixInv`, `pMatrix_posDef`: matrix `P_m`, its inverse,
  and positive definiteness.
* `Papers.arxiv_2410_15478.gramMatrixB`, `toMatrix_traceBilinForm_basisB`: Gram matrix of
  `traceBilinForm` in `basisB`.
* `Papers.arxiv_2410_15478.vecH`, `vecX`, `vecY`, `vecZ`, `hasEigenvalue_gramMatrixB_iff`,
  `spectrum_gramMatrixB`: spectrum `{n, 1, -1}`, eigenvector bases, and exact eigenspace dimensions
  of `gramMatrixB n`.
* `Papers.arxiv_2410_15478.lie_matrixSingle_eq`: matrix-unit commutator formula.
* `Papers.arxiv_2410_15478.subspaceXY`, `lieBracketSubmodule`, `exists_add_sum_lie_of_sl`,
  `lieSubalgebra_lieSpan_XY_eq_top`: step-2 bracket generation of `sl (Fin n) ℝ`.
* `Papers.arxiv_2410_15478.familyCI`, `subspaceCI`, `basisCI`, `gramMatrixCI`,
  `toMatrix_traceBilinForm_basisCI`: Lie generation, linear independence, and Gram matrix on `D_I`.

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`), Section `\label{sec:framework}`
  (lines 142–303): Proposition 3.1 (`toMatrix_traceBilinForm_basisB`), Corollary 3.2
  `\label{cor:vecprop}` (`spectrum_gramMatrixB`, `finrank_eigenspace_gramMatrixB_n`,
  `finrank_eigenspace_gramMatrixB_one`, `finrank_eigenspace_gramMatrixB_neg_one`), Lemma 3.3
  `\label{lem:comm}` (`lie_matrixSingle_eq`), Theorem 3.4 `\label{th:bg}`
  (`lieSubalgebra_lieSpan_XY_eq_top`), and Proposition 3.5 `\label{prop:norm}`
  (`toMatrix_traceBilinForm_basisCI`).

## Formalization Notes

* In the proof of Proposition 3.1 (line 190 of `main.tex`), `e_k` is written in the intermediate
  product as `E_{k,k} - E_{n,n}` rather than `E_{n,n} - E_{k,k}` as in `\eqref{eq:mat}` (line 150);
  since `(-u)(-v) = u v`, the resulting product and trace `B(e_k, e_l)` are unaffected.
-/

public section

namespace Papers.arxiv_2410_15478

open LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Lexicographical upper-triangular pairs and ordered basis -/

section LexUpperTri

private def lexPrefix (n p : ℕ) : ℕ := ∑ i ∈ Finset.range p, (n - 1 - i)

private lemma lexPrefix_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : lexPrefix n a ≤ lexPrefix n b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma lexPrefix_succ (n p : ℕ) : lexPrefix n (p + 1) = lexPrefix n p + (n - 1 - p) :=
  Finset.sum_range_succ _ p

private lemma lexPrefix_eq (n p : ℕ) (hp : p ≤ n) : lexPrefix n p = p * (2 * n - p - 1) / 2 := by
  have hadd : 2 * lexPrefix n p + p * (p + 1) = 2 * p * n := by
    induction p with
    | zero => simp [lexPrefix]
    | succ k ih =>
      rw [lexPrefix_succ]; have hstep := ih (Nat.le_of_succ_le hp)
      have hnk : (n - 1 - k) + (k + 1) = n := by omega
      linarith [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
        show 2 * (k + 1) * n = 2 * k * n + 2 * n by ring]
  rcases Nat.eq_zero_or_pos p with rfl | _
  · simp [lexPrefix]
  · have hsub : (2 * n - p - 1) + (p + 1) = 2 * n := by omega
    have h2 : p * (2 * n - p - 1) + p * (p + 1) = 2 * p * n := by
      calc p * (2 * n - p - 1) + p * (p + 1) = p * ((2 * n - p - 1) + (p + 1)) := by
            rw [← mul_add]
        _ = 2 * p * n := by rw [hsub]; ring
    rw [← show 2 * lexPrefix n p = p * (2 * n - p - 1) by linarith,
      Nat.mul_div_cancel_left _ (by norm_num)]

private lemma lexPrefix_n (n : ℕ) : lexPrefix n n = n * (n - 1) / 2 := by
  have h := lexPrefix_eq n n le_rfl; rwa [show 2 * n - n - 1 = n - 1 by omega] at h

private def lexPairAux (n p r : ℕ) : ℕ × ℕ :=
  if r < n - 1 - p then (p, p + 1 + r)
  else if p + 1 < n then lexPairAux n (p + 1) (r - (n - 1 - p))
  else (0, 0)
termination_by n - p

private lemma lexPairAux_spec (n p r : ℕ) (hp : p ≤ n) (hr : lexPrefix n p + r < lexPrefix n n) :
    let res := lexPairAux n p r
    p ≤ res.1 ∧ res.1 < res.2 ∧ res.2 < n ∧
      lexPrefix n res.1 + (res.2 - res.1 - 1) = lexPrefix n p + r := by
  rw [lexPairAux]; by_cases hr1 : r < n - 1 - p
  · simp only [hr1, ↓reduceIte]; exact ⟨le_rfl, by omega, by omega, by omega⟩
  · simp only [hr1, ↓reduceIte]
    have hpn : p < n := by
      by_contra hge
      have hpeq : p = n := by omega
      rw [hpeq] at hr
      omega
    have hpn1 : p + 1 < n := by
      by_contra hge; have heq := congrArg (lexPrefix n) (show p + 1 = n by omega)
      rw [lexPrefix_succ] at heq; omega
    simp only [hpn1, ↓reduceIte]
    rcases lexPairAux_spec n (p + 1) (r - (n - 1 - p)) (by omega)
        (by rw [lexPrefix_succ]; omega) with ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, h2, h3, by rw [lexPrefix_succ] at h4; omega⟩
termination_by n - p

private lemma lexPairAux_offset (n a p q : ℕ) (hap : a ≤ p) (hpq : p < q) (hqn : q < n) :
    lexPairAux n a (lexPrefix n p - lexPrefix n a + (q - p - 1)) = (p, q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hap
  induction k generalizing a with
  | zero =>
    rw [Nat.add_zero, Nat.sub_self, zero_add, lexPairAux]
    simp only [show q - a - 1 < n - 1 - a by omega, ↓reduceIte]; exact Prod.ext rfl (by omega)
  | succ k ih =>
    rw [show a + (k + 1) = a + 1 + k by omega]
    have hmono := lexPrefix_mono n (show a + 1 ≤ a + 1 + k by omega)
    have hsucc := lexPrefix_succ n a
    have hnlt : ¬ (lexPrefix n (a + 1 + k) - lexPrefix n a + (q - (a + 1 + k) - 1)
        < n - 1 - a) := by omega
    rw [lexPairAux]; simp only [hnlt, ↓reduceIte, show a + 1 < n by omega]
    rw [show lexPrefix n (a + 1 + k) - lexPrefix n a + (q - (a + 1 + k) - 1) - (n - 1 - a) =
        lexPrefix n (a + 1 + k) - lexPrefix n (a + 1) + (q - (a + 1 + k) - 1) by omega]
    exact ih (a + 1) (by omega) (by omega)

private lemma lexPrefix_lt_of_lt (n p q : ℕ) (hpq : p < q) (hqn : q < n) :
    lexPrefix n p + (q - p - 1) < n * (n - 1) / 2 := by
  rw [← lexPrefix_n]; have h1 := lexPrefix_mono n (show p + 1 ≤ n by omega)
  rw [lexPrefix_succ] at h1; omega

/-- Explicit lexicographical equivalence between `Fin (n * (n - 1) / 2)` and strictly
upper-triangular index pairs `{pq : Fin n × Fin n // pq.1 < pq.2}`, ordered as
`(0, 1), (0, 2), ..., (0, n - 1), (1, 2), ..., (n - 2, n - 1)`. -/
def lexUpperTriEquiv (n : ℕ) :
    Fin (n * (n - 1) / 2) ≃ {pq : Fin n × Fin n // pq.1 < pq.2} where
  toFun r :=
    have hr : lexPrefix n 0 + r.1 < lexPrefix n n := by
      rw [show lexPrefix n 0 = 0 by simp [lexPrefix], zero_add, lexPrefix_n]; exact r.2
    have hs := lexPairAux_spec n 0 r.1 (Nat.zero_le n) hr
    ⟨(⟨(lexPairAux n 0 r.1).1, by omega⟩, ⟨(lexPairAux n 0 r.1).2, hs.2.2.1⟩), hs.2.1⟩
  invFun pq :=
    ⟨lexPrefix n pq.1.1.1 + (pq.1.2.1 - pq.1.1.1 - 1),
      lexPrefix_lt_of_lt n pq.1.1.1 pq.1.2.1 pq.2 pq.1.2.2⟩
  left_inv r := by
    apply Fin.ext
    have hr : lexPrefix n 0 + r.1 < lexPrefix n n := by
      rw [show lexPrefix n 0 = 0 by simp [lexPrefix], zero_add, lexPrefix_n]; exact r.2
    simpa [lexPrefix] using (lexPairAux_spec n 0 r.1 (Nat.zero_le n) hr).2.2.2
  right_inv pq := by
    apply Subtype.ext; have h0 : lexPrefix n 0 = 0 := by simp [lexPrefix]
    have h := lexPairAux_offset n 0 pq.1.1.1 pq.1.2.1 (Nat.zero_le _) pq.2 pq.1.2.2
    rw [h0, Nat.sub_zero] at h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

@[simp, grind =] theorem lexUpperTriEquiv_symm_apply_val (n : ℕ)
    (pq : {pq : Fin n × Fin n // pq.1 < pq.2}) : ((lexUpperTriEquiv n).symm pq).1 =
      pq.1.1.1 * (2 * n - pq.1.1.1 - 1) / 2 + (pq.1.2.1 - pq.1.1.1 - 1) := by
  change lexPrefix n pq.1.1.1 + (pq.1.2.1 - pq.1.1.1 - 1) = _
  rw [lexPrefix_eq n pq.1.1.1 (Nat.le_of_lt pq.1.1.2)]

theorem lexUpperTriEquiv_apply_iff (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (pq : {pq : Fin n × Fin n // pq.1 < pq.2}) : lexUpperTriEquiv n r = pq ↔
      r.1 = pq.1.1.1 * (2 * n - pq.1.1.1 - 1) / 2 + (pq.1.2.1 - pq.1.1.1 - 1) := by
  rw [← (lexUpperTriEquiv n).eq_symm_apply, eq_comm, Fin.ext_iff,
    lexUpperTriEquiv_symm_apply_val, eq_comm]

theorem lexUpperTriEquiv_lt_iff (n : ℕ) (r₁ r₂ : Fin (n * (n - 1) / 2)) :
    r₁ < r₂ ↔ (lexUpperTriEquiv n r₁).1.1 < (lexUpperTriEquiv n r₂).1.1 ∨
      ((lexUpperTriEquiv n r₁).1.1 = (lexUpperTriEquiv n r₂).1.1 ∧
        (lexUpperTriEquiv n r₁).1.2 < (lexUpperTriEquiv n r₂).1.2) := by
  set p₁ := (lexUpperTriEquiv n r₁).1.1; set q₁ := (lexUpperTriEquiv n r₁).1.2
  set p₂ := (lexUpperTriEquiv n r₂).1.1; set q₂ := (lexUpperTriEquiv n r₂).1.2
  have h1 : r₁.1 = lexPrefix n p₁.1 + (q₁.1 - p₁.1 - 1) :=
    (congrArg Fin.val ((lexUpperTriEquiv n).symm_apply_apply r₁)).symm
  have h2 : r₂.1 = lexPrefix n p₂.1 + (q₂.1 - p₂.1 - 1) :=
    (congrArg Fin.val ((lexUpperTriEquiv n).symm_apply_apply r₂)).symm
  have hpq₁ : p₁.1 < q₁.1 := (lexUpperTriEquiv n r₁).2
  have hpq₂ : p₂.1 < q₂.1 := (lexUpperTriEquiv n r₂).2
  rcases lt_trichotomy p₁ p₂ with hp | hp | hp
  · have hle := lexPrefix_mono n (show p₁.1 + 1 ≤ p₂.1 by exact hp); rw [lexPrefix_succ] at hle
    have hr : r₁ < r₂ := by change r₁.1 < r₂.1; rw [h1, h2]; have := q₁.2; omega
    simp [hr, hp]
  · simp only [hp, lt_self_iff_false, true_and, false_or, Fin.lt_def]
    change r₁.1 < r₂.1 ↔ q₁.1 < q₂.1; rw [h1, h2, hp]; have := hp ▸ hpq₁; omega
  · have hle := lexPrefix_mono n (show p₂.1 + 1 ≤ p₁.1 by exact hp); rw [lexPrefix_succ] at hle
    have hr : ¬ (r₁ < r₂) := by change ¬ (r₁.1 < r₂.1); rw [h1, h2]; have := q₂.2; omega
    have hnot : ¬ (p₁ < p₂ ∨ (p₁ = p₂ ∧ q₁ < q₂)) := by
      rintro (h | ⟨h, _⟩) <;> [exact absurd (hp.trans h) (lt_irrefl _);
        exact absurd (h ▸ hp) (lt_irrefl _)]
    simp [hr, hnot]

end LexUpperTri

section BasisB

private lemma sum_fin_eq_sum_pred_add_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = (∑ l : Fin (n - 1), f ⟨l.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_castSucc]; congr 1

/-- The `r`-th strictly upper-triangular basis vector `e_r^1 = E_{p,q}` in `sl (Fin n) ℝ`. -/
def eOne {n : ℕ} (r : Fin (n * (n - 1) / 2)) : sl (Fin n) ℝ :=
  single (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 (lexUpperTriEquiv n r).2.ne 1

theorem eOne_def {n : ℕ} (r : Fin (n * (n - 1) / 2)) : eOne r = single
    (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 (lexUpperTriEquiv n r).2.ne 1 := by rfl

@[simp, grind =] theorem val_eOne {n : ℕ} (r : Fin (n * (n - 1) / 2)) :
    (eOne r : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.single (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 1 := by rfl

@[simp, grind =] theorem eOne_apply {n : ℕ} (r : Fin (n * (n - 1) / 2)) (i j : Fin n) :
    (eOne r : Matrix (Fin n) (Fin n) ℝ) i j =
      if (lexUpperTriEquiv n r).1.1 = i ∧ (lexUpperTriEquiv n r).1.2 = j then 1 else 0 := by rfl

/-- The `r`-th strictly lower-triangular basis vector `e_r^2 = E_{q,p}` in `sl (Fin n) ℝ`. -/
def eTwo {n : ℕ} (r : Fin (n * (n - 1) / 2)) : sl (Fin n) ℝ :=
  single (lexUpperTriEquiv n r).1.2 (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).2.ne.symm 1

theorem eTwo_def {n : ℕ} (r : Fin (n * (n - 1) / 2)) : eTwo r = single (lexUpperTriEquiv n r).1.2
    (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).2.ne.symm 1 := by rfl

@[simp, grind =] theorem val_eTwo {n : ℕ} (r : Fin (n * (n - 1) / 2)) :
    (eTwo r : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.single (lexUpperTriEquiv n r).1.2 (lexUpperTriEquiv n r).1.1 1 := by rfl

@[simp, grind =] theorem eTwo_apply {n : ℕ} (r : Fin (n * (n - 1) / 2)) (i j : Fin n) :
    (eTwo r : Matrix (Fin n) (Fin n) ℝ) i j =
      if (lexUpperTriEquiv n r).1.2 = i ∧ (lexUpperTriEquiv n r).1.1 = j then 1 else 0 := by rfl

/-- The `l`-th diagonal basis vector `e_l = E_{n-1,n-1} - E_{l,l}` in `sl (Fin n) ℝ`. -/
def eDiag {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 1)) : sl (Fin n) ℝ :=
  singleSubSingle ⟨n - 1, by omega⟩ ⟨l.1, by omega⟩ 1

theorem eDiag_def {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 1)) :
    eDiag hn l = singleSubSingle ⟨n - 1, by omega⟩ ⟨l.1, by omega⟩ 1 := by rfl

@[simp, grind =] theorem val_eDiag {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 1)) :
    (eDiag hn l : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1 -
        Matrix.single ⟨l.1, by omega⟩ ⟨l.1, by omega⟩ 1 := by rfl

@[simp, grind =] theorem eDiag_apply {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 1)) (i j : Fin n) :
    (eDiag hn l : Matrix (Fin n) (Fin n) ℝ) i j =
      (if (⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 1, by omega⟩ : Fin n) = j then 1 else 0) -
        (if (⟨l.1, by omega⟩ : Fin n) = i ∧ (⟨l.1, by omega⟩ : Fin n) = j then 1 else 0) := by
  rfl

/-- Transpose identity `(e_r^1)ᵀ = e_r^2`. -/
theorem transpose_val_eOne {n : ℕ} (r : Fin (n * (n - 1) / 2)) :
    (eOne r : Matrix (Fin n) (Fin n) ℝ)ᵀ = (eTwo r : Matrix (Fin n) (Fin n) ℝ) := by
  simp [Matrix.transpose_single]

/-- Transpose identity `(e_r^2)ᵀ = e_r^1`. -/
theorem transpose_val_eTwo {n : ℕ} (r : Fin (n * (n - 1) / 2)) :
    (eTwo r : Matrix (Fin n) (Fin n) ℝ)ᵀ = (eOne r : Matrix (Fin n) (Fin n) ℝ) := by
  simp [Matrix.transpose_single]

/-- Symmetry identity `(e_l)ᵀ = e_l`. -/
theorem transpose_val_eDiag {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 1)) :
    (eDiag hn l : Matrix (Fin n) (Fin n) ℝ)ᵀ = (eDiag hn l : Matrix (Fin n) (Fin n) ℝ) := by
  simp [Matrix.transpose_single]

private def basisBEquiv (n : ℕ) (hn : 2 ≤ n) :
    sl (Fin n) ℝ ≃ₗ[ℝ] (((Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1)) → ℝ) where
  toFun A := fun
    | .inl (r, 0) => A.1 (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2
    | .inl (r, 1) => A.1 (lexUpperTriEquiv n r).1.2 (lexUpperTriEquiv n r).1.1
    | .inr l => -A.1 ⟨l.1, by omega⟩ ⟨l.1, by omega⟩
  map_add' A B := by
    funext idx; rcases idx with ⟨r, a⟩ | l <;> [fin_cases a <;> rfl; (simp; ring)]
  map_smul' c A := by funext idx; rcases idx with ⟨r, a⟩ | l <;> [fin_cases a <;> rfl; simp]
  invFun c := ⟨Matrix.of fun i j ↦
    if hij : i < j then c (.inl ((lexUpperTriEquiv n).symm ⟨(i, j), hij⟩, 0))
    else if hji : j < i then c (.inl ((lexUpperTriEquiv n).symm ⟨(j, i), hji⟩, 1))
    else if hi : i.1 < n - 1 then -c (.inr ⟨i.1, hi⟩)
    else ∑ l : Fin (n - 1), c (.inr l), by
      rw [mem_sl_iff, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.of_apply, lt_self_iff_false, ↓reduceDIte]
      rw [sum_fin_eq_sum_pred_add_last (by omega : 1 ≤ n)]
      have hpred : ∑ l : Fin (n - 1), (if hl : l.1 < n - 1 then -c (.inr ⟨l.1, hl⟩)
          else ∑ m : Fin (n - 1), c (.inr m)) = ∑ l : Fin (n - 1), -c (.inr l) :=
        Finset.sum_congr rfl fun l _ ↦ by simp [l.2]
      rw [hpred, dite_eq_right (lt_irrefl (n - 1)), Finset.sum_neg_distrib, neg_add_cancel]⟩
  left_inv A := by
    apply Subtype.ext; ext i j; simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp only [lt_self_iff_false, ↓reduceDIte]
      by_cases hi : i.1 < n - 1
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have htr := mem_sl_iff.mp A.2; simp only [Matrix.trace, Matrix.diag_apply] at htr
        rw [sum_fin_eq_sum_pred_add_last (by omega : 1 ≤ n)] at htr
        rw [Finset.sum_neg_distrib, show i = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega)]
        exact (eq_neg_of_add_eq_zero_right htr).symm
    · simp [not_lt.mpr hji.le, hji]
  right_inv c := by
    funext idx; rcases idx with ⟨r, a⟩ | l
    · have hpq := (lexUpperTriEquiv n r).2
      fin_cases a <;> dsimp <;> simp [hpq, not_lt.mpr hpq.le]
    · simp [l.2]

/-- Explicit ordered `ℝ`-basis of `sl (Fin n) ℝ` for `2 ≤ n`, sending `inl (r, 0) ↦ eOne r`,
`inl (r, 1) ↦ eTwo r`, and `inr l ↦ eDiag hn l`. -/
noncomputable def basisB (n : ℕ) (hn : 2 ≤ n) :
    Module.Basis ((Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1)) ℝ (sl (Fin n) ℝ) :=
  Module.Basis.ofEquivFun (basisBEquiv n hn)

@[simp] theorem basisB_repr_inl_zero {n : ℕ} (hn : 2 ≤ n) (A : sl (Fin n) ℝ)
    (r : Fin (n * (n - 1) / 2)) : (basisB n hn).repr A (.inl (r, 0)) =
      A.1 (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 := by rfl

@[simp] theorem basisB_repr_inl_one {n : ℕ} (hn : 2 ≤ n) (A : sl (Fin n) ℝ)
    (r : Fin (n * (n - 1) / 2)) : (basisB n hn).repr A (.inl (r, 1)) =
      A.1 (lexUpperTriEquiv n r).1.2 (lexUpperTriEquiv n r).1.1 := by rfl

@[simp] theorem basisB_repr_inr {n : ℕ} (hn : 2 ≤ n) (A : sl (Fin n) ℝ) (l : Fin (n - 1)) :
    (basisB n hn).repr A (.inr l) = -A.1 ⟨l.1, by omega⟩ ⟨l.1, by omega⟩ := by rfl

private lemma basisB_eq_of_entries {n : ℕ} (hn : 2 ≤ n) {X : sl (Fin n) ℝ}
    {j₀ : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1)}
    (h0 : ∀ s, X.1 (lexUpperTriEquiv n s).1.1 (lexUpperTriEquiv n s).1.2 =
      if j₀ = .inl (s, 0) then 1 else 0)
    (h1 : ∀ s, X.1 (lexUpperTriEquiv n s).1.2 (lexUpperTriEquiv n s).1.1 =
      if j₀ = .inl (s, 1) then 1 else 0)
    (h2 : ∀ l : Fin (n - 1), -X.1 ⟨l.1, by omega⟩ ⟨l.1, by omega⟩ =
      if j₀ = .inr l then 1 else 0) : basisB n hn j₀ = X := by
  apply (basisB n hn).repr.injective; ext idx; rw [Module.Basis.repr_self, Finsupp.single_apply]
  rcases idx with ⟨s, a⟩ | l
  · fin_cases a <;> dsimp
    · rw [basisB_repr_inl_zero, h0]
    · rw [basisB_repr_inl_one, h1]
  · rw [basisB_repr_inr, h2]

@[simp, grind =] theorem basisB_apply_inl_zero {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2)) :
    basisB n hn (.inl (r, 0)) = eOne r := by
  refine basisB_eq_of_entries hn (fun s ↦ ?_) (fun s ↦ ?_) (fun l ↦ ?_)
  · by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, show ¬ ((lexUpperTriEquiv n r).1.1 = (lexUpperTriEquiv n s).1.1 ∧
          (lexUpperTriEquiv n r).1.2 = (lexUpperTriEquiv n s).1.2) from
        fun ⟨h1, h2⟩ ↦ hrs ((lexUpperTriEquiv n).injective (Subtype.ext (Prod.ext h1 h2)))]
  · simp [show ¬ ((lexUpperTriEquiv n r).1.1 = (lexUpperTriEquiv n s).1.2 ∧
        (lexUpperTriEquiv n r).1.2 = (lexUpperTriEquiv n s).1.1) from
      fun ⟨h1, h2⟩ ↦ lt_asymm (lexUpperTriEquiv n r).2 (h1 ▸ h2 ▸ (lexUpperTriEquiv n s).2)]
  · simp [show ¬ ((lexUpperTriEquiv n r).1.1 = ⟨l.1, by omega⟩ ∧
        (lexUpperTriEquiv n r).1.2 = ⟨l.1, by omega⟩) from
      fun ⟨h1, h2⟩ ↦ (lexUpperTriEquiv n r).2.ne (h1.trans h2.symm)]

@[simp, grind =] theorem basisB_apply_inl_one {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2)) :
    basisB n hn (.inl (r, 1)) = eTwo r := by
  refine basisB_eq_of_entries hn (fun s ↦ ?_) (fun s ↦ ?_) (fun l ↦ ?_)
  · simp [show ¬ ((lexUpperTriEquiv n r).1.2 = (lexUpperTriEquiv n s).1.1 ∧
        (lexUpperTriEquiv n r).1.1 = (lexUpperTriEquiv n s).1.2) from
      fun ⟨h1, h2⟩ ↦ lt_asymm (lexUpperTriEquiv n r).2 (h1 ▸ h2 ▸ (lexUpperTriEquiv n s).2)]
  · by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, show ¬ ((lexUpperTriEquiv n r).1.2 = (lexUpperTriEquiv n s).1.2 ∧
          (lexUpperTriEquiv n r).1.1 = (lexUpperTriEquiv n s).1.1) from
        fun ⟨h1, h2⟩ ↦ hrs ((lexUpperTriEquiv n).injective (Subtype.ext (Prod.ext h2 h1)))]
  · simp [show ¬ ((lexUpperTriEquiv n r).1.2 = ⟨l.1, by omega⟩ ∧
        (lexUpperTriEquiv n r).1.1 = ⟨l.1, by omega⟩) from
      fun ⟨h1, h2⟩ ↦ (lexUpperTriEquiv n r).2.ne (h2.trans h1.symm)]

@[simp, grind =] theorem basisB_apply_inr {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 1)) :
    basisB n hn (.inr l) = eDiag hn l := by
  refine basisB_eq_of_entries hn (fun s ↦ ?_) (fun s ↦ ?_) (fun k ↦ ?_)
  · simp [show ∀ i : Fin n, ¬ (i = (lexUpperTriEquiv n s).1.1 ∧
        i = (lexUpperTriEquiv n s).1.2) from
      fun i ⟨h1, h2⟩ ↦ (lexUpperTriEquiv n s).2.ne (h1.symm.trans h2)]
  · simp [show ∀ i : Fin n, ¬ (i = (lexUpperTriEquiv n s).1.2 ∧
        i = (lexUpperTriEquiv n s).1.1) from
      fun i ⟨h1, h2⟩ ↦ (lexUpperTriEquiv n s).2.ne (h2.symm.trans h1)]
  · simp only [eDiag_apply]
    have hnl : n - 1 ≠ l.1 := Nat.ne_of_gt l.2; have hnk : n - 1 ≠ k.1 := Nat.ne_of_gt k.2
    by_cases hlk : l = k
    · subst hlk; simp [hnl]
    · simp [hlk, hnk, show l.1 ≠ k.1 from fun h ↦ hlk (Fin.ext h)]

end BasisB

/-! ### The matrix `P_m` and its inverse -/

section PMatrix

/-- The `m × m` matrix `P_m` with `2` on the diagonal and `1` off the diagonal. -/
def pMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1

theorem pMatrix_def (m : ℕ) : pMatrix m = Matrix.of fun i j ↦ if i = j then 2 else 1 := by rfl

@[simp, grind =] theorem pMatrix_apply (m : ℕ) (i j : Fin m) :
    pMatrix m i j = if i = j then 2 else 1 := by rfl

/-- The explicit inverse `P_m⁻¹` with `m / (m + 1)` on the diagonal and `-1 / (m + 1)` off. -/
noncomputable def pMatrixInv (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then (m : ℝ) / ((m : ℝ) + 1) else -1 / ((m : ℝ) + 1)

theorem pMatrixInv_def (m : ℕ) : pMatrixInv m =
    Matrix.of fun i j ↦ if i = j then (m : ℝ) / ((m : ℝ) + 1) else -1 / ((m : ℝ) + 1) := by rfl

@[simp, grind =] theorem pMatrixInv_apply (m : ℕ) (i j : Fin m) :
    pMatrixInv m i j = if i = j then (m : ℝ) / ((m : ℝ) + 1) else -1 / ((m : ℝ) + 1) := by rfl

/-- `pMatrix m` is symmetric. -/
theorem pMatrix_isSymm (m : ℕ) : (pMatrix m).IsSymm := by ext i j; simp [eq_comm]

/-- `pMatrixInv m` is symmetric. -/
theorem pMatrixInv_isSymm (m : ℕ) : (pMatrixInv m).IsSymm := by ext i j; simp [eq_comm]

/-- Right inverse identity `pMatrix m * pMatrixInv m = 1`. -/
theorem pMatrix_mul_pMatrixInv (m : ℕ) : pMatrix m * pMatrixInv m = 1 := by
  ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hp : ∀ a b : Fin m, pMatrix m a b = (if a = b then (1 : ℝ) else 0) + 1 := fun a b ↦ by
    by_cases h : a = b <;> simp [h]; norm_num
  have hi : ∀ a b : Fin m, pMatrixInv m a b = (if a = b then (1 : ℝ) else 0) - ((m : ℝ) + 1)⁻¹ := by
    intro a b
    by_cases h : a = b
    · simp [h]; field_simp; ring
    · simp [h, div_eq_mul_inv]
  have hrow : ∀ j : Fin m, pMatrix m i j * pMatrixInv m j k =
      ((if i = j then (1 : ℝ) else 0) * (if j = k then 1 else 0)) -
        (if i = j then ((m : ℝ) + 1)⁻¹ else 0) + (if j = k then 1 else 0) - ((m : ℝ) + 1)⁻¹ := by
    intro j; rw [hp, hi]; by_cases hij : i = j <;> simp [hij]; ring
  simp only [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
      if i = k then 1 else 0 := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  have h2 : (∑ j : Fin m, if i = j then ((m : ℝ) + 1)⁻¹ else 0) = ((m : ℝ) + 1)⁻¹ := by simp
  have h3 : (∑ j : Fin m, if j = k then (1 : ℝ) else 0) = 1 := by simp
  have h4 : (∑ _j : Fin m, ((m : ℝ) + 1)⁻¹) = (m : ℝ) * ((m : ℝ) + 1)⁻¹ := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, h3, h4]; by_cases hik : i = k <;> simp [hik] <;> field_simp <;> ring

/-- Left inverse identity `pMatrixInv m * pMatrix m = 1`. -/
theorem pMatrixInv_mul_pMatrix (m : ℕ) : pMatrixInv m * pMatrix m = 1 := by
  have h := congrArg Matrix.transpose (pMatrix_mul_pMatrixInv m)
  rwa [Matrix.transpose_mul, (pMatrix_isSymm m).eq, (pMatrixInv_isSymm m).eq,
    Matrix.transpose_one] at h

/-- Matrix inverse equality `(pMatrix m)⁻¹ = pMatrixInv m`. -/
theorem pMatrix_inv_eq (m : ℕ) : (pMatrix m)⁻¹ = pMatrixInv m :=
  Matrix.inv_eq_right_inv (pMatrix_mul_pMatrixInv m)

/-- Quadratic form identity `x ⬝ᵥ (pMatrix m *ᵥ x) = (∑ i, x i ^ 2) + (∑ i, x i) ^ 2`. -/
theorem pMatrix_dotProduct_mulVec (m : ℕ) (x : Fin m → ℝ) :
    x ⬝ᵥ (pMatrix m *ᵥ x) = (∑ i : Fin m, x i ^ 2) + (∑ i : Fin m, x i) ^ 2 := by
  simp only [dotProduct, mulVec, pMatrix_apply]
  have hterm : ∀ i : Fin m, x i * ∑ j : Fin m, (if i = j then (2 : ℝ) else 1) * x j =
      x i ^ 2 + x i * ∑ j : Fin m, x j := fun i ↦ by
    have hsplit : ∀ j : Fin m,
        (if i = j then (2 : ℝ) else 1) * x j = (if i = j then x j else 0) + x j := fun j ↦ by
      by_cases hij : i = j <;> simp [hij, two_mul]
    have hs : (∑ j : Fin m, (if i = j then (2 : ℝ) else 1) * x j) =
        x i + ∑ j : Fin m, x j := by
      rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
    rw [hs]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.sum_mul, sq]

/-- `pMatrix m` is positive definite for every `m : ℕ`. -/
theorem pMatrix_posDef (m : ℕ) : (pMatrix m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (pMatrix_isSymm m)) fun x hx ↦ ?_
  simp only [star_trivial, pMatrix_dotProduct_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hsq : 0 < ∑ j : Fin m, x j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  linarith [sq_nonneg (∑ j : Fin m, x j)]

end PMatrix

/-! ### Gram matrix of `traceBilinForm` in `basisB` -/

section GramMatrix

/-- The block-diagonal Gram matrix `Gr` of `traceBilinForm` in `basisB`. -/
def gramMatrixB (n : ℕ) :
    Matrix ((Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1))
      ((Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1)) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
    | .inl (r, a), .inl (s, b) => if r = s ∧ a ≠ b then 1 else 0
    | .inr k, .inr l => pMatrix (n - 1) k l
    | _, _ => 0

theorem gramMatrixB_def (n : ℕ) :
    gramMatrixB n = Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
      | .inl (r, a), .inl (s, b) => if r = s ∧ a ≠ b then 1 else 0
      | .inr k, .inr l => pMatrix (n - 1) k l
      | _, _ => 0 := by rfl

@[simp, grind =] theorem gramMatrixB_apply_inl_inl (n : ℕ) (r s : Fin (n * (n - 1) / 2))
    (a b : Fin 2) : gramMatrixB n (.inl (r, a)) (.inl (s, b)) = if r = s ∧ a ≠ b then 1 else 0 :=
  by rfl

@[simp, grind =] theorem gramMatrixB_apply_inl_inr (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (a : Fin 2) (l : Fin (n - 1)) : gramMatrixB n (.inl (r, a)) (.inr l) = 0 := by rfl

@[simp, grind =] theorem gramMatrixB_apply_inr_inl (n : ℕ) (k : Fin (n - 1))
    (s : Fin (n * (n - 1) / 2)) (b : Fin 2) : gramMatrixB n (.inr k) (.inl (s, b)) = 0 := by rfl

@[simp, grind =] theorem gramMatrixB_apply_inr_inr (n : ℕ) (k l : Fin (n - 1)) :
    gramMatrixB n (.inr k) (.inr l) = pMatrix (n - 1) k l := by rfl

/-- `gramMatrixB n` is symmetric. -/
theorem gramMatrixB_isSymm (n : ℕ) : (gramMatrixB n).IsSymm := by
  ext idx₁ idx₂; rcases idx₁ with ⟨r, a⟩ | k <;> rcases idx₂ with ⟨s, b⟩ | l <;> simp [eq_comm]

private lemma trace_single_mul_single {n : ℕ} (i j k l : Fin n) :
    (Matrix.single i j (1 : ℝ) * Matrix.single k l (1 : ℝ)).trace =
      if j = k ∧ l = i then 1 else 0 := by
  have h := TauCeti.traceBilinForm_single_single (R := ℝ) i j k l 1 1
  rwa [TauCeti.traceBilinForm_apply, mul_one] at h

/-- Pairing `traceBilinForm (eOne r) (eOne s) = 0`. -/
theorem traceBilinForm_eOne_eOne {n : ℕ} (r s : Fin (n * (n - 1) / 2)) :
    traceBilinForm (Fin n) ℝ (eOne r) (eOne s) = 0 := by
  rw [traceBilinForm_apply, val_eOne, val_eOne, trace_single_mul_single]
  simp [show ¬ ((lexUpperTriEquiv n r).1.2 = (lexUpperTriEquiv n s).1.1 ∧
      (lexUpperTriEquiv n s).1.2 = (lexUpperTriEquiv n r).1.1) from fun ⟨h1, h2⟩ ↦
    lt_asymm (lexUpperTriEquiv n r).2 (h1 ▸ h2 ▸ (lexUpperTriEquiv n s).2)]

/-- Pairing `traceBilinForm (eTwo r) (eTwo s) = 0`. -/
theorem traceBilinForm_eTwo_eTwo {n : ℕ} (r s : Fin (n * (n - 1) / 2)) :
    traceBilinForm (Fin n) ℝ (eTwo r) (eTwo s) = 0 := by
  rw [traceBilinForm_apply, val_eTwo, val_eTwo, trace_single_mul_single]
  simp [show ¬ ((lexUpperTriEquiv n r).1.1 = (lexUpperTriEquiv n s).1.2 ∧
      (lexUpperTriEquiv n s).1.1 = (lexUpperTriEquiv n r).1.2) from fun ⟨h1, h2⟩ ↦
    lt_asymm (lexUpperTriEquiv n r).2 (h1 ▸ h2 ▸ (lexUpperTriEquiv n s).2)]

/-- Pairing `traceBilinForm (eOne r) (eTwo s) = if r = s then 1 else 0`. -/
theorem traceBilinForm_eOne_eTwo {n : ℕ} (r s : Fin (n * (n - 1) / 2)) :
    traceBilinForm (Fin n) ℝ (eOne r) (eTwo s) = if r = s then 1 else 0 := by
  rw [traceBilinForm_apply, val_eOne, val_eTwo, trace_single_mul_single]
  have hiff : ((lexUpperTriEquiv n r).1.2 = (lexUpperTriEquiv n s).1.2 ∧
      (lexUpperTriEquiv n s).1.1 = (lexUpperTriEquiv n r).1.1) ↔ r = s :=
    ⟨fun ⟨h2, h1⟩ ↦ (lexUpperTriEquiv n).injective (Subtype.ext (Prod.ext h1.symm h2)),
      fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  by_cases hrs : r = s <;> simp [hiff, hrs]

/-- Pairing `traceBilinForm (eTwo r) (eOne s) = if r = s then 1 else 0`. -/
theorem traceBilinForm_eTwo_eOne {n : ℕ} (r s : Fin (n * (n - 1) / 2)) :
    traceBilinForm (Fin n) ℝ (eTwo r) (eOne s) = if r = s then 1 else 0 := by
  rw [(traceBilinForm_isSymm (Fin n) ℝ).eq, traceBilinForm_eOne_eTwo]
  by_cases hrs : r = s
  · simp [hrs]
  · simp [hrs, Ne.symm hrs]

private lemma traceBilinForm_single_singleSubSingle {n : ℕ} {i j a b : Fin n} (hij : i ≠ j) :
    traceBilinForm (Fin n) ℝ (single i j hij (1 : ℝ)) (singleSubSingle a b 1) = 0 := by
  rw [traceBilinForm_apply, val_single, val_singleSubSingle, mul_sub, Matrix.trace_sub,
    trace_single_mul_single, trace_single_mul_single]
  simp [show ¬ (j = a ∧ a = i) from fun ⟨hja, hai⟩ ↦ hij (hai.symm.trans hja.symm),
    show ¬ (j = b ∧ b = i) from fun ⟨hjb, hbi⟩ ↦ hij (hbi.symm.trans hjb.symm)]

/-- Pairing `traceBilinForm (eOne r) (eDiag hn l) = 0`. -/
theorem traceBilinForm_eOne_eDiag {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2))
    (l : Fin (n - 1)) : traceBilinForm (Fin n) ℝ (eOne r) (eDiag hn l) = 0 :=
  traceBilinForm_single_singleSubSingle (lexUpperTriEquiv n r).2.ne

/-- Pairing `traceBilinForm (eTwo r) (eDiag hn l) = 0`. -/
theorem traceBilinForm_eTwo_eDiag {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2))
    (l : Fin (n - 1)) : traceBilinForm (Fin n) ℝ (eTwo r) (eDiag hn l) = 0 :=
  traceBilinForm_single_singleSubSingle (lexUpperTriEquiv n r).2.ne.symm

/-- Pairing `traceBilinForm (eDiag hn k) (eDiag hn l) = pMatrix (n - 1) k l`. -/
theorem traceBilinForm_eDiag_eDiag {n : ℕ} (hn : 2 ≤ n) (k l : Fin (n - 1)) :
    traceBilinForm (Fin n) ℝ (eDiag hn k) (eDiag hn l) = pMatrix (n - 1) k l := by
  rw [traceBilinForm_apply, val_eDiag, val_eDiag, mul_sub, sub_mul, sub_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, trace_single_mul_single,
    trace_single_mul_single, trace_single_mul_single, trace_single_mul_single]
  have hnk : n - 1 ≠ k.1 := Nat.ne_of_gt k.2; have hnl : n - 1 ≠ l.1 := Nat.ne_of_gt l.2
  have hkl : (⟨k.1, by omega⟩ : Fin n) = ⟨l.1, by omega⟩ ↔ k = l :=
    ⟨fun h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv), fun h ↦ h ▸ rfl⟩
  by_cases heq : k = l
  · simp [hnl, hnl.symm, heq]; norm_num
  · simp [hnk.symm, hnl, hnl.symm, hkl, heq]

/-- Gram matrix of `traceBilinForm` in `basisB`: `BilinForm.toMatrix (basisB n hn)
(traceBilinForm (Fin n) ℝ) = gramMatrixB n`. -/
theorem toMatrix_traceBilinForm_basisB (n : ℕ) (hn : 2 ≤ n) :
    LinearMap.BilinForm.toMatrix (basisB n hn) (traceBilinForm (Fin n) ℝ) = gramMatrixB n := by
  ext idx₁ idx₂; rw [LinearMap.BilinForm.toMatrix_apply]
  rcases idx₁ with ⟨r, a⟩ | k <;> rcases idx₂ with ⟨s, b⟩ | l
  · fin_cases a <;> fin_cases b <;> dsimp
    · rw [basisB_apply_inl_zero, basisB_apply_inl_zero, traceBilinForm_eOne_eOne]; simp
    · rw [basisB_apply_inl_zero, basisB_apply_inl_one, traceBilinForm_eOne_eTwo]; simp
    · rw [basisB_apply_inl_one, basisB_apply_inl_zero, traceBilinForm_eTwo_eOne]; simp
    · rw [basisB_apply_inl_one, basisB_apply_inl_one, traceBilinForm_eTwo_eTwo]; simp
  · fin_cases a <;> dsimp
    · rw [basisB_apply_inl_zero, basisB_apply_inr, traceBilinForm_eOne_eDiag]; simp
    · rw [basisB_apply_inl_one, basisB_apply_inr, traceBilinForm_eTwo_eDiag]; simp
  · fin_cases b <;> dsimp
    · rw [basisB_apply_inr, basisB_apply_inl_zero, (traceBilinForm_isSymm (Fin n) ℝ).eq,
        traceBilinForm_eOne_eDiag]; simp
    · rw [basisB_apply_inr, basisB_apply_inl_one, (traceBilinForm_isSymm (Fin n) ℝ).eq,
        traceBilinForm_eTwo_eDiag]; simp
  · rw [basisB_apply_inr, basisB_apply_inr, traceBilinForm_eDiag_eDiag]; simp

end GramMatrix

/-! ### Spectrum and eigenspaces of `gramMatrixB` -/

section Eigenspaces

/-- The diagonal eigenvector `H = ∑ l, e_l` of `gramMatrixB n` with eigenvalue `n`. -/
def vecH {n : ℕ} (hn : 2 ≤ n) : sl (Fin n) ℝ := ∑ l : Fin (n - 1), eDiag hn l

theorem vecH_def {n : ℕ} (hn : 2 ≤ n) : vecH hn = ∑ l : Fin (n - 1), eDiag hn l := by rfl

@[simp, grind =] theorem val_vecH {n : ℕ} (hn : 2 ≤ n) :
    (vecH hn : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun i : Fin n ↦ if i.1 = n - 1 then (n : ℝ) - 1 else -1 := by
  have hcoe : ((vecH hn : sl (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      ∑ l : Fin (n - 1), (eDiag hn l : Matrix (Fin n) (Fin n) ℝ) := by
    change (sl (Fin n) ℝ).toSubmodule.subtype (∑ l : Fin (n - 1), eDiag hn l) = _; simp [map_sum]
  rw [hcoe]; ext i j; rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i.1 = n - 1
    · have hterm : ∀ l : Fin (n - 1), (eDiag hn l : Matrix (Fin n) (Fin n) ℝ) i i = 1 := fun l ↦ by
        have h1 : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext hi.symm
        have h2 : (⟨l.1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [h1, h2]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l]; simp [hi, Nat.cast_sub (by omega : 1 ≤ n)]
    · have hi' : i.1 < n - 1 := by omega
      have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
      have hterm : ∀ l : Fin (n - 1), (eDiag hn l : Matrix (Fin n) (Fin n) ℝ) i i =
          if l = ⟨i.1, hi'⟩ then -1 else 0 := fun l ↦ by
        have hiff : (⟨l.1, by omega⟩ : Fin n) = i ↔ l = ⟨i.1, hi'⟩ :=
          ⟨fun h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv),
            fun h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv)⟩
        by_cases hl : l = ⟨i.1, hi'⟩ <;> simp [hne, hiff, hl]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l]; simp [hi]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [show ¬ ((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 1, by omega⟩ : Fin n) = j) from
        fun ⟨ha, hb⟩ ↦ hij (ha.symm.trans hb),
      show ¬ ((⟨l.1, by omega⟩ : Fin n) = i ∧ (⟨l.1, by omega⟩ : Fin n) = j) from
        fun ⟨ha, hb⟩ ↦ hij (ha.symm.trans hb)]

/-- The symmetric off-diagonal basis vector `X_r = e_r^1 + e_r^2` (eigenvalue `1`). -/
def vecX {n : ℕ} (r : Fin (n * (n - 1) / 2)) : sl (Fin n) ℝ := eOne r + eTwo r

theorem vecX_def {n : ℕ} (r : Fin (n * (n - 1) / 2)) : vecX r = eOne r + eTwo r := by rfl

@[simp, grind =] theorem val_vecX {n : ℕ} (r : Fin (n * (n - 1) / 2)) :
    (vecX r : Matrix (Fin n) (Fin n) ℝ) =
      (eOne r : Matrix (Fin n) (Fin n) ℝ) + (eTwo r : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- The skew-symmetric off-diagonal basis vector `Y_r = e_r^1 - e_r^2` (eigenvalue `-1`). -/
def vecY {n : ℕ} (r : Fin (n * (n - 1) / 2)) : sl (Fin n) ℝ := eOne r - eTwo r

theorem vecY_def {n : ℕ} (r : Fin (n * (n - 1) / 2)) : vecY r = eOne r - eTwo r := by rfl

@[simp, grind =] theorem val_vecY {n : ℕ} (r : Fin (n * (n - 1) / 2)) :
    (vecY r : Matrix (Fin n) (Fin n) ℝ) =
      (eOne r : Matrix (Fin n) (Fin n) ℝ) - (eTwo r : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- The diagonal difference eigenvector `Z_l = e_l - e_{n-2} = E_{n-2,n-2} - E_{l,l}`
(eigenvalue `1`) for `2 ≤ n` and `l : Fin (n - 2)`. -/
def vecZ {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 2)) : sl (Fin n) ℝ :=
  eDiag hn ⟨l.1, by omega⟩ - eDiag hn ⟨n - 2, by omega⟩

theorem vecZ_def {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 2)) :
    vecZ hn l = eDiag hn ⟨l.1, by omega⟩ - eDiag hn ⟨n - 2, by omega⟩ := by rfl

/-- `vecZ hn l` simplifies to `singleSubSingle ⟨n - 2, _⟩ ⟨l.1, _⟩ 1`. -/
theorem vecZ_eq_singleSubSingle {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 2)) :
    vecZ hn l = singleSubSingle ⟨n - 2, by omega⟩ ⟨l.1, by omega⟩ 1 := by
  rw [vecZ_def, eDiag_def, eDiag_def, singleSubSingle_sub_singleSubSingle]

@[simp, grind =] theorem val_vecZ {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 2)) :
    (vecZ hn l : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.single ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ 1 -
        Matrix.single ⟨l.1, by omega⟩ ⟨l.1, by omega⟩ 1 := by
  rw [vecZ_eq_singleSubSingle, val_singleSubSingle]

@[simp] theorem basisB_repr_vecH {n : ℕ} (hn : 2 ≤ n) :
    (basisB n hn).repr (vecH hn) = ∑ l : Fin (n - 1), Finsupp.single (.inr l) 1 := by
  rw [vecH_def, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← basisB_apply_inr hn l, Module.Basis.repr_self]

@[simp] theorem basisB_repr_vecX {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2)) :
    (basisB n hn).repr (vecX r) =
      Finsupp.single (.inl (r, 0)) 1 + Finsupp.single (.inl (r, 1)) 1 := by
  rw [vecX_def, map_add, ← basisB_apply_inl_zero hn r, ← basisB_apply_inl_one hn r,
    Module.Basis.repr_self, Module.Basis.repr_self]

@[simp] theorem basisB_repr_vecY {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2)) :
    (basisB n hn).repr (vecY r) =
      Finsupp.single (.inl (r, 0)) 1 - Finsupp.single (.inl (r, 1)) 1 := by
  rw [vecY_def, map_sub, ← basisB_apply_inl_zero hn r, ← basisB_apply_inl_one hn r,
    Module.Basis.repr_self, Module.Basis.repr_self]

@[simp] theorem basisB_repr_vecZ {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 2)) :
    (basisB n hn).repr (vecZ hn l) =
      Finsupp.single (.inr ⟨l.1, by omega⟩) 1 - Finsupp.single (.inr ⟨n - 2, by omega⟩) 1 := by
  rw [vecZ_def, map_sub, ← basisB_apply_inr hn ⟨l.1, by omega⟩,
    ← basisB_apply_inr hn ⟨n - 2, by omega⟩, Module.Basis.repr_self, Module.Basis.repr_self]

private lemma mulVec_gramMatrixB_inl (n : ℕ)
    (v : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ)
    (r : Fin (n * (n - 1) / 2)) (a : Fin 2) :
    (gramMatrixB n *ᵥ v) (.inl (r, a)) = if a = 0 then v (.inl (r, 1)) else v (.inl (r, 0)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    gramMatrixB_apply_inl_inl, gramMatrixB_apply_inl_inr, zero_mul, Finset.sum_const_zero, add_zero]
  fin_cases a <;>
    (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, ne_eq, not_true_eq_false,
      and_false, zero_mul, zero_ne_one, not_false_eq_true, and_true, zero_add, one_ne_zero,
      add_zero]
     rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr.symm])
       (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp)

private lemma mulVec_gramMatrixB_inr (n : ℕ)
    (v : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    (gramMatrixB n *ᵥ v) (.inr k) = v (.inr k) + ∑ l : Fin (n - 1), v (.inr l) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    gramMatrixB_apply_inr_inl, gramMatrixB_apply_inr_inr, zero_mul, Finset.sum_const_zero, zero_add]
  have hterm : ∀ l : Fin (n - 1), pMatrix (n - 1) k l * v (.inr l) =
      (if k = l then v (.inr l) else 0) + v (.inr l) := fun l ↦ by
    by_cases hkl : k = l <;> simp [hkl, two_mul]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib]; simp

private lemma mem_eigenspace_gramMatrixB_iff (n : ℕ) (μ : ℝ)
    (v : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ) :
    v ∈ Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) μ ↔
      (∀ r : Fin (n * (n - 1) / 2),
        v (.inl (r, 1)) = μ * v (.inl (r, 0)) ∧ v (.inl (r, 0)) = μ * v (.inl (r, 1))) ∧
      (∀ k : Fin (n - 1), v (.inr k) + ∑ l : Fin (n - 1), v (.inr l) = μ * v (.inr k)) := by
  rw [Module.End.mem_eigenspace_iff, funext_iff]
  simp only [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h; refine ⟨fun r ↦ ⟨?_, ?_⟩, fun k ↦ ?_⟩
    · simpa [mulVec_gramMatrixB_inl] using h (.inl (r, 0))
    · simpa [mulVec_gramMatrixB_inl] using h (.inl (r, 1))
    · simpa [mulVec_gramMatrixB_inr] using h (.inr k)
  · rintro ⟨h1, h2⟩ idx; rcases idx with ⟨r, a⟩ | k
    · fin_cases a <;> dsimp
      · simpa [mulVec_gramMatrixB_inl] using (h1 r).1
      · simpa [mulVec_gramMatrixB_inl] using (h1 r).2
    · simpa [mulVec_gramMatrixB_inr] using h2 k

/-- Coordinate vector of `vecH hn` is a `n`-eigenvector of `gramMatrixB n`. -/
theorem hasEigenvector_gramMatrixB_vecH {n : ℕ} (hn : 2 ≤ n) :
    Module.End.HasEigenvector (Matrix.toLin' (gramMatrixB n)) (n : ℝ)
      ((basisB n hn).repr (vecH hn)) := by
  have hval : ∀ l : Fin (n - 1), ((basisB n hn).repr (vecH hn)) (.inr l) = 1 := fun l ↦ by
    rw [basisB_repr_vecH, Finsupp.coe_finsetSum, Finset.sum_apply]; simp [Finsupp.single_apply]
  refine ⟨(mem_eigenspace_gramMatrixB_iff n n _).mpr ⟨fun r ↦ ?_, fun k ↦ ?_⟩, fun h0 ↦ ?_⟩
  · simp [basisB_repr_vecH, Finsupp.coe_finsetSum, Finset.sum_apply]
  · simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  · have hk := congrFun h0 (.inr ⟨0, by omega⟩); rw [hval ⟨0, by omega⟩] at hk; simp at hk

/-- Coordinate vector of `vecX r` is a `1`-eigenvector of `gramMatrixB n`. -/
theorem hasEigenvector_gramMatrixB_vecX {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2)) :
    Module.End.HasEigenvector (Matrix.toLin' (gramMatrixB n)) (1 : ℝ)
      ((basisB n hn).repr (vecX r)) := by
  refine ⟨(mem_eigenspace_gramMatrixB_iff n 1 _).mpr ⟨fun s ↦ ?_, fun k ↦ by simp⟩, fun h0 ↦ ?_⟩
  · by_cases hrs : r = s <;> simp [hrs, eq_comm]
  · have hr := congrFun h0 (.inl (r, 0)); simp at hr

/-- Coordinate vector of `vecZ hn l` is a `1`-eigenvector of `gramMatrixB n`. -/
theorem hasEigenvector_gramMatrixB_vecZ {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 2)) :
    Module.End.HasEigenvector (Matrix.toLin' (gramMatrixB n)) (1 : ℝ)
      ((basisB n hn).repr (vecZ hn l)) := by
  refine ⟨(mem_eigenspace_gramMatrixB_iff n 1 _).mpr ⟨fun _ ↦ by simp, fun k ↦ ?_⟩, fun h0 ↦ ?_⟩
  · have hsum : (∑ m : Fin (n - 1), ((basisB n hn).repr (vecZ hn l)) (.inr m)) = 0 := by
      simp [Finsupp.single_apply]
    rw [hsum, add_zero, one_mul]
  · have hl := congrFun h0 (.inr ⟨l.1, by omega⟩)
    simp [show (⟨n - 2, by omega⟩ : Fin (n - 1)) ≠ ⟨l.1, by omega⟩ from
      fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega] at hl

/-- Coordinate vector of `vecY r` is a `-1`-eigenvector of `gramMatrixB n`. -/
theorem hasEigenvector_gramMatrixB_vecY {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2)) :
    Module.End.HasEigenvector (Matrix.toLin' (gramMatrixB n)) (-1 : ℝ)
      ((basisB n hn).repr (vecY r)) := by
  refine ⟨(mem_eigenspace_gramMatrixB_iff n (-1) _).mpr ⟨fun s ↦ ?_, fun k ↦ by simp⟩,
      fun h0 ↦ ?_⟩
  · by_cases hrs : r = s <;> simp [hrs, eq_comm]
  · have hr := congrFun h0 (.inl (r, 0)); simp at hr

private lemma eq_zero_inl_of_eigen {n : ℕ} {μ : ℝ} (hne_one : μ ≠ 1) (hne_neg : μ ≠ -1)
    {v : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ}
    (h1 : ∀ r : Fin (n * (n - 1) / 2),
      v (.inl (r, 1)) = μ * v (.inl (r, 0)) ∧ v (.inl (r, 0)) = μ * v (.inl (r, 1)))
    (r : Fin (n * (n - 1) / 2)) (a : Fin 2) : v (.inl (r, a)) = 0 := by
  have hsq : (μ - 1) * (μ + 1) * v (.inl (r, 0)) = 0 := by
    have ha := (h1 r).1; have hb := (h1 r).2
    linarith [show μ * (μ * v (.inl (r, 0))) = μ * v (.inl (r, 1)) by rw [ha]]
  have h0 : v (.inl (r, 0)) = 0 := (mul_eq_zero.mp hsq).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hne_one) (fun h ↦ hne_neg (by linarith)))
  fin_cases a
  · exact h0
  · dsimp; rw [(h1 r).1, h0, mul_zero]

/-- Spectrum of `gramMatrixB n`: `μ` is an eigenvalue iff `μ = n`, `μ = 1`, or `μ = -1`. -/
theorem hasEigenvalue_gramMatrixB_iff {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (gramMatrixB n)) μ ↔ μ = n ∨ μ = 1 ∨ μ = -1 := by
  constructor
  · intro hμ; by_contra hnot; push Not at hnot; rcases hnot with ⟨hne_n, hne_one, hne_neg⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    rcases (mem_eigenspace_gramMatrixB_iff n μ v).mp hv_mem with ⟨h1, h2⟩
    set S : ℝ := ∑ k : Fin (n - 1), v (.inr k)
    have hsum : (μ - 1) * S = ((n : ℝ) - 1) * S := by
      calc (μ - 1) * S = ∑ k : Fin (n - 1), (μ - 1) * v (.inr k) := by rw [Finset.mul_sum]
        _ = ∑ _k : Fin (n - 1), S := Finset.sum_congr rfl fun k _ ↦ by linarith [h2 k]
        _ = ((n : ℝ) - 1) * S := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    have hS : S = 0 := (mul_eq_zero.mp (by linarith : (μ - n) * S = 0)).resolve_left
      (sub_ne_zero.mpr hne_n)
    apply hv_ne; funext idx; rcases idx with ⟨r, a⟩ | k
    · exact eq_zero_inl_of_eigen hne_one hne_neg h1 r a
    · exact (mul_eq_zero.mp (by linarith [h2 k, hS] : (μ - 1) * v (.inr k) = 0)).resolve_left
        (sub_ne_zero.mpr hne_one)
  · have hpos : 0 < n * (n - 1) / 2 := by
      have hmul : 2 ≤ n * (n - 1) := by nlinarith [show 1 ≤ n - 1 by omega]
      omega
    rintro (rfl | rfl | rfl)
    · exact Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_gramMatrixB_vecH hn)
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        (hasEigenvector_gramMatrixB_vecX hn ⟨0, hpos⟩)
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        (hasEigenvector_gramMatrixB_vecY hn ⟨0, hpos⟩)

/-- Exact spectrum `spectrum ℝ (Matrix.toLin' (gramMatrixB n)) = {(n : ℝ), 1, -1}`. -/
theorem spectrum_gramMatrixB {n : ℕ} (hn : 2 ≤ n) :
    spectrum ℝ (Matrix.toLin' (gramMatrixB n)) = {(n : ℝ), 1, -1} := by
  ext μ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, hasEigenvalue_gramMatrixB_iff hn]
  simp

/-- The `n`-eigenspace of `gramMatrixB n` is spanned by `(basisB n hn).repr (vecH hn)`. -/
theorem eigenspace_gramMatrixB_n {n : ℕ} (hn : 2 ≤ n) :
    Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (n : ℝ) =
      ℝ ∙ ((basisB n hn).repr (vecH hn) :
        (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ) := by
  apply le_antisymm
  · intro v hv; rcases (mem_eigenspace_gramMatrixB_iff n n v).mp hv with ⟨h1, h2⟩
    have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
    set S : ℝ := ∑ l : Fin (n - 1), v (.inr l); set c : ℝ := S / ((n : ℝ) - 1)
    rw [Submodule.mem_span_singleton]; refine ⟨c, funext fun idx ↦ ?_⟩
    have hrep_inr : ∀ k : Fin (n - 1), ((basisB n hn).repr (vecH hn)) (.inr k) = 1 := fun k ↦ by
      rw [basisB_repr_vecH, Finsupp.coe_finsetSum, Finset.sum_apply]; simp [Finsupp.single_apply]
    have hrep_inl : ∀ r a, ((basisB n hn).repr (vecH hn)) (.inl (r, a)) = 0 := fun r a ↦ by
      rw [basisB_repr_vecH, Finsupp.coe_finsetSum, Finset.sum_apply]; simp
    rcases idx with ⟨r, a⟩ | k
    · rw [Pi.smul_apply, smul_eq_mul, hrep_inl, mul_zero]
      exact (eq_zero_inl_of_eigen (by linarith) (by linarith) h1 r a).symm
    · have hk_eq : v (.inr k) * ((n : ℝ) - 1) = S := by
        have h2k := h2 k; change v (.inr k) + S = (n : ℝ) * v (.inr k) at h2k; linarith
      rw [Pi.smul_apply, smul_eq_mul, hrep_inr k, mul_one,
        eq_div_of_mul_eq (by linarith : (n : ℝ) - 1 ≠ 0) hk_eq]
  · rw [Submodule.span_singleton_le_iff_mem]; exact (hasEigenvector_gramMatrixB_vecH hn).1

/-- Exact dimension `dim E_n = 1` of the `n`-eigenspace of `gramMatrixB n`. -/
theorem finrank_eigenspace_gramMatrixB_n {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (n : ℝ)) = 1 := by
  rw [eigenspace_gramMatrixB_n hn]
  exact finrank_span_singleton (hasEigenvector_gramMatrixB_vecH hn).2

private lemma mem_eigenspace_gramMatrixB_one_iff {n : ℕ} (hn : 2 ≤ n)
    (v : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ) :
    v ∈ Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (1 : ℝ) ↔
      (∀ r : Fin (n * (n - 1) / 2), v (.inl (r, 1)) = v (.inl (r, 0))) ∧
      ∑ l : Fin (n - 1), v (.inr l) = 0 := by
  rw [mem_eigenspace_gramMatrixB_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun r ↦ by simpa using (h1 r).1, by linarith [h2 ⟨0, by omega⟩]⟩,
    fun ⟨h1, hsum⟩ ↦ ⟨fun r ↦ ⟨by simp [h1 r], by simp [h1 r]⟩, fun k ↦ by simp [hsum]⟩⟩

private lemma mem_eigenspace_gramMatrixB_neg_one_iff {n : ℕ} (hn : 2 ≤ n)
    (v : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ) :
    v ∈ Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (-1 : ℝ) ↔
      (∀ r : Fin (n * (n - 1) / 2), v (.inl (r, 1)) = -v (.inl (r, 0))) ∧
      ∀ k : Fin (n - 1), v (.inr k) = 0 := by
  rw [mem_eigenspace_gramMatrixB_iff]; constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun r ↦ by linarith [(h1 r).1], ?_⟩
    set S : ℝ := ∑ l : Fin (n - 1), v (.inr l)
    have hsum : -2 * S = ((n : ℝ) - 1) * S := by
      calc -2 * S = ∑ k : Fin (n - 1), (-2 * v (.inr k)) := by rw [Finset.mul_sum]
        _ = ∑ _k : Fin (n - 1), S := Finset.sum_congr rfl fun k _ ↦ by linarith [h2 k]
        _ = ((n : ℝ) - 1) * S := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hS : S = 0 := by nlinarith
    exact fun k ↦ by linarith [h2 k, hS]
  · rintro ⟨h1, h2⟩; exact ⟨fun r ↦ ⟨by linarith [h1 r], by linarith [h1 r]⟩, fun k ↦ by simp [h2]⟩

private noncomputable def eigenspaceOneEquiv (n : ℕ) (hn : 2 ≤ n) :
    ↥(Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (1 : ℝ)) ≃ₗ[ℝ]
      (Fin (n * (n - 1) / 2) ⊕ Fin (n - 2) → ℝ) where
  toFun v := Sum.elim (fun r ↦ v.1 (.inl (r, 0))) (fun l ↦ v.1 (.inr ⟨l.1, by omega⟩))
  map_add' _ _ := by ext x; rcases x with r | l <;> rfl
  map_smul' _ _ := by ext x; rcases x with r | l <;> rfl
  invFun cd := ⟨fun
    | .inl (r, _) => cd (.inl r)
    | .inr k =>
      if hk : k.1 < n - 2 then cd (.inr ⟨k.1, hk⟩) else -∑ m : Fin (n - 2), cd (.inr m),
    (mem_eigenspace_gramMatrixB_one_iff hn _).mpr ⟨fun _ ↦ rfl, by
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr (by omega)
      rw [← e.sum_comp, Fin.sum_univ_castSucc]; dsimp only
      have hlt : ∀ x : Fin (n - 2), (e x.castSucc).1 < n - 2 := fun x ↦ by
        change x.1 < n - 2; exact x.2
      have hnot : ¬ (e (Fin.last (n - 2))).1 < n - 2 := by
        change ¬ (n - 2 < n - 2); exact lt_irrefl _
      have he : ∀ x : Fin (n - 2), (⟨(e x.castSucc).1, hlt x⟩ : Fin (n - 2)) = x :=
        fun x ↦ Fin.ext rfl
      simp [hlt, hnot, he]⟩⟩
  left_inv v := by
    apply Subtype.ext; have hv := (mem_eigenspace_gramMatrixB_one_iff hn v.1).mp v.2
    funext idx; rcases idx with ⟨r, a⟩ | k
    · fin_cases a <;> [rfl; exact (hv.1 r).symm]
    · dsimp; by_cases hk : k.1 < n - 2
      · simp [hk]
      · have hsum := hv.2; rw [sum_fin_eq_sum_pred_add_last (by omega : 1 ≤ n - 1)] at hsum
        rw [show (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = k from Fin.ext (by dsimp; omega)] at hsum
        simp only [hk]; exact (eq_neg_of_add_eq_zero_right hsum).symm
  right_inv cd := by funext x; rcases x with r | l <;> [rfl; simp]

private noncomputable def eigenspaceNegOneEquiv (n : ℕ) (hn : 2 ≤ n) :
    ↥(Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (-1 : ℝ)) ≃ₗ[ℝ]
      (Fin (n * (n - 1) / 2) → ℝ) where
  toFun v r := v.1 (.inl (r, 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun | .inl (r, 0) => c r | .inl (r, 1) => -c r | .inr _ => 0,
    (mem_eigenspace_gramMatrixB_neg_one_iff hn _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  left_inv v := by
    apply Subtype.ext; have hv := (mem_eigenspace_gramMatrixB_neg_one_iff hn v.1).mp v.2
    funext idx; rcases idx with ⟨r, a⟩ | k
    · fin_cases a <;> [rfl; exact (hv.1 r).symm]
    · exact (hv.2 k).symm
  right_inv _ := rfl

/-- The `1`-eigenspace of `gramMatrixB n` is spanned by the coordinate vectors of `vecX r`
and `vecZ hn l`. -/
theorem eigenspace_gramMatrixB_one {n : ℕ} (hn : 2 ≤ n) :
    Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (1 : ℝ) =
      Submodule.span ℝ
        (Set.range (fun r ↦ ((basisB n hn).repr (vecX r) :
          (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ)) ∪
          Set.range (fun l ↦ ((basisB n hn).repr (vecZ hn l) :
            (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ))) := by
  apply le_antisymm
  · intro v hv
    let w : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ :=
      ∑ r : Fin (n * (n - 1) / 2), v (.inl (r, 0)) •
          ((basisB n hn).repr (vecX r) :
            (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ) +
        ∑ l : Fin (n - 2), v (.inr ⟨l.1, by omega⟩) •
          ((basisB n hn).repr (vecZ hn l) :
            (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ)
    have hw_mem : w ∈ Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (1 : ℝ) :=
      Submodule.add_mem _ (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
          (hasEigenvector_gramMatrixB_vecX hn r).1)
        (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
          (hasEigenvector_gramMatrixB_vecZ hn l).1)
    have hw_eq : (⟨w, hw_mem⟩ :
        ↥(Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (1 : ℝ))) = ⟨v, hv⟩ := by
      apply (eigenspaceOneEquiv n hn).injective; funext x; rcases x with r | l
      · change w (.inl (r, 0)) = v (.inl (r, 0)); dsimp only [w]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisB_repr_vecX,
          basisB_repr_vecZ, Finsupp.coe_add, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
        rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr])
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp
      · change w (.inr ⟨l.1, by omega⟩) = v (.inr ⟨l.1, by omega⟩); dsimp only [w]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisB_repr_vecX,
          basisB_repr_vecZ, Finsupp.coe_add, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
        have hne : (⟨n - 2, by omega⟩ : Fin (n - 1)) ≠ ⟨l.1, by omega⟩ := fun h ↦ by
          have hv' := congrArg Fin.val h; dsimp at hv'; omega
        rw [Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add,
          Finset.sum_eq_single l (fun m _ hml ↦ by
            have hmne : (⟨m.1, by omega⟩ : Fin (n - 1)) ≠ ⟨l.1, by omega⟩ := fun h ↦
              hml (Fin.ext (by have hv' := congrArg Fin.val h; dsimp at hv'; exact hv'))
            simp [hmne, hne]) (fun hl ↦ absurd (Finset.mem_univ l) hl)]
        simp [hne]
    have hwv : w = v := congrArg Subtype.val hw_eq
    rw [← hwv]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Set.mem_range_self r))))
      (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr (Set.mem_range_self l))))
  · rw [Submodule.span_le, Set.union_subset_iff]
    exact ⟨by rintro _ ⟨r, rfl⟩; exact (hasEigenvector_gramMatrixB_vecX hn r).1,
      by rintro _ ⟨l, rfl⟩; exact (hasEigenvector_gramMatrixB_vecZ hn l).1⟩

/-- The `-1`-eigenspace of `gramMatrixB n` is spanned by the coordinate vectors of `vecY r`. -/
theorem eigenspace_gramMatrixB_neg_one {n : ℕ} (hn : 2 ≤ n) :
    Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (-1 : ℝ) =
      Submodule.span ℝ (Set.range (fun r ↦ ((basisB n hn).repr (vecY r) :
        (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ))) := by
  apply le_antisymm
  · intro v hv
    let w : (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ :=
      ∑ r : Fin (n * (n - 1) / 2), v (.inl (r, 0)) •
        ((basisB n hn).repr (vecY r) :
          (Fin (n * (n - 1) / 2) × Fin 2) ⊕ Fin (n - 1) → ℝ)
    have hw_mem : w ∈ Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (-1 : ℝ) :=
      Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hasEigenvector_gramMatrixB_vecY hn r).1
    have hw_eq : (⟨w, hw_mem⟩ :
        ↥(Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (-1 : ℝ))) = ⟨v, hv⟩ := by
      apply (eigenspaceNegOneEquiv n hn).injective; funext r
      change w (.inl (r, 0)) = v (.inl (r, 0)); dsimp only [w]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisB_repr_vecY,
        Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp
    have hwv : w = v := congrArg Subtype.val hw_eq
    rw [← hwv]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self r))
  · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact (hasEigenvector_gramMatrixB_vecY hn r).1

/-- Exact dimension `dim E_1 = n * (n - 1) / 2 + n - 2` of the `1`-eigenspace of
`gramMatrixB n`. -/
theorem finrank_eigenspace_gramMatrixB_one {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (1 : ℝ)) =
      n * (n - 1) / 2 + n - 2 := by
  rw [(eigenspaceOneEquiv n hn).finrank_eq, Module.finrank_pi, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]; omega

/-- Exact dimension `dim E_{-1} = n * (n - 1) / 2` of the `-1`-eigenspace of `gramMatrixB n`. -/
theorem finrank_eigenspace_gramMatrixB_neg_one {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (gramMatrixB n)) (-1 : ℝ)) =
      n * (n - 1) / 2 := by
  rw [(eigenspaceNegOneEquiv n hn).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end Eigenspaces

/-! ### Matrix-unit commutator lemma -/

section Commutator

/-- Elementary commutator formula `[E_{i,j}, E_{k,l}] = E_{i,j} E_{k,l} - E_{k,l} E_{i,j}` on
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem lie_matrixSingle_eq {n : ℕ} (i j k l : Fin n) :
    (Matrix.single i j (1 : ℝ)) * (Matrix.single k l 1) -
        (Matrix.single k l 1) * (Matrix.single i j 1) =
      if i ≠ l ∧ j = k then Matrix.single i l 1
      else if i = l ∧ j ≠ k then -Matrix.single k j 1
      else if i = l ∧ j = k then Matrix.single i i 1 - Matrix.single j j 1
      else 0 := by
  by_cases hil : i = l <;> by_cases hjk : j = k
  · subst hil hjk; simp [Matrix.single_mul_single_same]
  · subst hil; simp [hjk, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
  · subst hjk
    simp [hil, Ne.symm hil, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
  · simp [hil, hjk, Ne.symm hil, Matrix.single_mul_single_of_ne]

end Commutator

/-! ### Step-2 bracket generation and restricted Gram matrix -/

section BracketGeneration

/-- The linear subspace `D_{XY}` spanned by `{X_r, Y_r}` inside `sl (Fin n) ℝ`. -/
def subspaceXY (n : ℕ) : Submodule ℝ (sl (Fin n) ℝ) :=
  Submodule.span ℝ (Set.range (vecX (n := n)) ∪ Set.range (vecY (n := n)))

theorem subspaceXY_def (n : ℕ) : subspaceXY n =
    Submodule.span ℝ (Set.range (vecX (n := n)) ∪ Set.range (vecY (n := n))) := by rfl

/-- The bracket submodule `[D₁, D₂]` spanned by all Lie brackets `⁅u, v⁆` with `u ∈ D₁`,
`v ∈ D₂`. -/
def lieBracketSubmodule {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (D₁ D₂ : Submodule R L) : Submodule R L := Submodule.span R {⁅u, v⁆ | (u ∈ D₁) (v ∈ D₂)}

theorem lieBracketSubmodule_def {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (D₁ D₂ : Submodule R L) :
    lieBracketSubmodule D₁ D₂ = Submodule.span R {⁅u, v⁆ | (u ∈ D₁) (v ∈ D₂)} := by rfl

theorem lie_mem_lieBracketSubmodule {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D₁ D₂ : Submodule R L} {u v : L} (hu : u ∈ D₁) (hv : v ∈ D₂) :
    ⁅u, v⁆ ∈ lieBracketSubmodule D₁ D₂ := Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

theorem vecX_mem_subspaceXY {n : ℕ} (r : Fin (n * (n - 1) / 2)) : vecX r ∈ subspaceXY n :=
  Submodule.subset_span (Or.inl (Set.mem_range_self r))

theorem vecY_mem_subspaceXY {n : ℕ} (r : Fin (n * (n - 1) / 2)) : vecY r ∈ subspaceXY n :=
  Submodule.subset_span (Or.inr (Set.mem_range_self r))

theorem eOne_mem_subspaceXY {n : ℕ} (r : Fin (n * (n - 1) / 2)) : eOne r ∈ subspaceXY n := by
  have heq : eOne r = (1 / 2 : ℝ) • (vecX r + vecY r) := by
    apply Subtype.ext; ext i j
    simp only [SetLike.val_smul, AddMemClass.coe_add, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, val_vecX, val_vecY, smul_eq_mul]; ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (vecX_mem_subspaceXY r) (vecY_mem_subspaceXY r))

theorem eTwo_mem_subspaceXY {n : ℕ} (r : Fin (n * (n - 1) / 2)) : eTwo r ∈ subspaceXY n := by
  have heq : eTwo r = (1 / 2 : ℝ) • (vecX r - vecY r) := by
    apply Subtype.ext; ext i j
    simp only [SetLike.val_smul, AddSubgroupClass.coe_sub, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, val_vecX, val_vecY, smul_eq_mul]; ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (vecX_mem_subspaceXY r) (vecY_mem_subspaceXY r))

/-- Commutator `[X_r, Y_r] = 2 • (E_{q,q} - E_{p,p})` for `(p, q) = (lexUpperTriEquiv n r).1`. -/
theorem lie_vecX_vecY {n : ℕ} (r : Fin (n * (n - 1) / 2)) :
    ⁅vecX r, vecY r⁆ =
      (2 : ℝ) • singleSubSingle (lexUpperTriEquiv n r).1.2 (lexUpperTriEquiv n r).1.1 1 := by
  apply Subtype.ext
  rw [sl_bracket, SetLike.val_smul, val_singleSubSingle, val_vecX, val_vecY, val_eOne, val_eTwo]
  have hdiff : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      (A + B) * (A - B) - (A - B) * (A + B) = 2 • (B * A - A * B) := fun A B ↦ by noncomm_ring
  rw [hdiff, lie_matrixSingle_eq]; simp [smul_sub]

/-- Every diagonal basis vector `e_l` lies in `[subspaceXY n, subspaceXY n]`. -/
theorem eDiag_mem_lieBracketSubmodule_subspaceXY {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 1)) :
    eDiag hn l ∈ lieBracketSubmodule (subspaceXY n) (subspaceXY n) := by
  let pq : {pq : Fin n × Fin n // pq.1 < pq.2} :=
    ⟨(⟨l.1, by omega⟩, ⟨n - 1, by omega⟩), by change l.1 < n - 1; exact l.2⟩
  let r : Fin (n * (n - 1) / 2) := (lexUpperTriEquiv n).symm pq
  have hpq : (lexUpperTriEquiv n r).1 = pq.1 :=
    congrArg Subtype.val ((lexUpperTriEquiv n).apply_symm_apply pq)
  have hlie := lie_vecX_vecY r; rw [hpq] at hlie
  have heq : eDiag hn l = (1 / 2 : ℝ) • ⁅vecX r, vecY r⁆ := by
    rw [hlie, smul_smul]; norm_num; rfl
  rw [heq, ← smul_lie]
  exact lie_mem_lieBracketSubmodule (Submodule.smul_mem _ _ (vecX_mem_subspaceXY r))
    (vecY_mem_subspaceXY r)

/-- `vecH hn ∈ [subspaceXY n, subspaceXY n]`. -/
theorem vecH_mem_lieBracketSubmodule_subspaceXY {n : ℕ} (hn : 2 ≤ n) :
    vecH hn ∈ lieBracketSubmodule (subspaceXY n) (subspaceXY n) := by
  rw [vecH_def]; exact Submodule.sum_mem _ fun l _ ↦ eDiag_mem_lieBracketSubmodule_subspaceXY hn l

/-- `vecZ hn l ∈ [subspaceXY n, subspaceXY n]`. -/
theorem vecZ_mem_lieBracketSubmodule_subspaceXY {n : ℕ} (hn : 2 ≤ n) (l : Fin (n - 2)) :
    vecZ hn l ∈ lieBracketSubmodule (subspaceXY n) (subspaceXY n) := by
  rw [vecZ_def]
  exact Submodule.sub_mem _ (eDiag_mem_lieBracketSubmodule_subspaceXY hn ⟨l.1, by omega⟩)
    (eDiag_mem_lieBracketSubmodule_subspaceXY hn ⟨n - 2, by omega⟩)

/-- `subspaceXY n ⊔ [subspaceXY n, subspaceXY n] = ⊤`. -/
theorem subspaceXY_sup_lieBracketSubmodule_eq_top {n : ℕ} (hn : 2 ≤ n) :
    subspaceXY n ⊔ lieBracketSubmodule (subspaceXY n) (subspaceXY n) = ⊤ := by
  rw [eq_top_iff, ← (basisB n hn).span_eq, Submodule.span_le]
  rintro _ ⟨idx, rfl⟩; rcases idx with ⟨r, a⟩ | l
  · fin_cases a <;> dsimp
    · rw [basisB_apply_inl_zero]; exact Submodule.mem_sup_left (eOne_mem_subspaceXY r)
    · rw [basisB_apply_inl_one]; exact Submodule.mem_sup_left (eTwo_mem_subspaceXY r)
  · rw [basisB_apply_inr]
    exact Submodule.mem_sup_right (eDiag_mem_lieBracketSubmodule_subspaceXY hn l)

/-- **Step-2 bracket generation**: every `A : sl (Fin n) ℝ` (`2 ≤ n`) decomposes as
`u + ∑ l, ⁅v l, w l⁆` with `u ∈ subspaceXY n` and `v l, w l ∈ subspaceXY n`. -/
theorem exists_add_sum_lie_of_sl {n : ℕ} (hn : 2 ≤ n) (A : sl (Fin n) ℝ) :
    ∃ (u : sl (Fin n) ℝ) (v w : Fin (n - 1) → sl (Fin n) ℝ),
      u ∈ subspaceXY n ∧ (∀ l, v l ∈ subspaceXY n ∧ w l ∈ subspaceXY n) ∧
        A = u + ∑ l : Fin (n - 1), ⁅v l, w l⁆ := by
  have hsum := ((basisB n hn).sum_repr A).symm
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hsum
  let u : sl (Fin n) ℝ :=
    ∑ r : Fin (n * (n - 1) / 2), ∑ a : Fin 2, (basisB n hn).repr A (.inl (r, a)) •
      basisB n hn (.inl (r, a))
  let rOf (l : Fin (n - 1)) : Fin (n * (n - 1) / 2) :=
    (lexUpperTriEquiv n).symm ⟨(⟨l.1, by omega⟩, ⟨n - 1, by omega⟩), l.2⟩
  let v : Fin (n - 1) → sl (Fin n) ℝ := fun l ↦
    ((basisB n hn).repr A (.inr l) / 2) • vecX (rOf l)
  let w : Fin (n - 1) → sl (Fin n) ℝ := fun l ↦ vecY (rOf l)
  refine ⟨u, v, w, ?_, fun l ↦ ⟨Submodule.smul_mem _ _ (vecX_mem_subspaceXY _),
    vecY_mem_subspaceXY _⟩, ?_⟩
  · refine Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
    fin_cases a <;> dsimp
    · rw [basisB_apply_inl_zero]; exact eOne_mem_subspaceXY r
    · rw [basisB_apply_inl_one]; exact eTwo_mem_subspaceXY r
  · rw [hsum]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpq : (lexUpperTriEquiv n (rOf l)).1 = (⟨l.1, by omega⟩, ⟨n - 1, by omega⟩) :=
      congrArg Subtype.val ((lexUpperTriEquiv n).apply_symm_apply _)
    have hlie := lie_vecX_vecY (rOf l); rw [hpq] at hlie
    rw [basisB_apply_inr]; dsimp [v, w]
    rw [smul_lie, hlie, smul_smul, show (basisB n hn).repr A (.inr l) / 2 * 2 =
      (basisB n hn).repr A (.inr l) by ring]; rfl

/-- The generating set `{X_r, Y_r}` generates `sl (Fin n) ℝ` as a Lie algebra for `2 ≤ n`. -/
theorem lieSubalgebra_lieSpan_XY_eq_top {n : ℕ} (hn : 2 ≤ n) :
    LieSubalgebra.lieSpan ℝ (sl (Fin n) ℝ)
      (Set.range (vecX (n := n)) ∪ Set.range (vecY (n := n))) = ⊤ := by
  let L := LieSubalgebra.lieSpan ℝ (sl (Fin n) ℝ)
    (Set.range (vecX (n := n)) ∪ Set.range (vecY (n := n)))
  have hsub : subspaceXY n ≤ L.toSubmodule := by
    rw [subspaceXY_def, Submodule.span_le]; exact LieSubalgebra.subset_lieSpan
  have hbr : lieBracketSubmodule (subspaceXY n) (subspaceXY n) ≤ L.toSubmodule := by
    rw [lieBracketSubmodule_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩; exact L.lie_mem (hsub hu) (hsub hv)
  have htop : (⊤ : Submodule ℝ (sl (Fin n) ℝ)) ≤ L.toSubmodule := by
    rw [← subspaceXY_sup_lieBracketSubmodule_eq_top hn]; exact sup_le hsub hbr
  exact le_antisymm le_top fun x _ ↦ htop trivial

end BracketGeneration

section FamilyCI

/-- The family `C_I = {X_r, Y_r} ∪ {Z_l : l ∈ I}` indexed by
`Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin I.card`. -/
noncomputable def familyCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    (Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin I.card) → sl (Fin n) ℝ
  | .inl r => vecX r
  | .inr (.inl r) => vecY r
  | .inr (.inr k) => vecZ hn (I.orderEmbOfFin rfl k)

theorem familyCI_def {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    familyCI hn I = fun
      | .inl r => vecX r
      | .inr (.inl r) => vecY r
      | .inr (.inr k) => vecZ hn (I.orderEmbOfFin rfl k) := by rfl

@[simp, grind =] theorem familyCI_inl {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (r : Fin (n * (n - 1) / 2)) : familyCI hn I (.inl r) = vecX r := by rfl

@[simp, grind =] theorem familyCI_inr_inl {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (r : Fin (n * (n - 1) / 2)) : familyCI hn I (.inr (.inl r)) = vecY r := by rfl

@[simp, grind =] theorem familyCI_inr_inr {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (k : Fin I.card) : familyCI hn I (.inr (.inr k)) = vecZ hn (I.orderEmbOfFin rfl k) := by rfl

/-- The distribution subspace `D_I = span C_I` inside `sl (Fin n) ℝ`. -/
noncomputable def subspaceCI (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    Submodule ℝ (sl (Fin n) ℝ) := Submodule.span ℝ (Set.range (familyCI hn I))

theorem subspaceCI_def (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    subspaceCI n hn I = Submodule.span ℝ (Set.range (familyCI hn I)) := by rfl

/-- `C_I` generates `sl (Fin n) ℝ` as a Lie algebra for every `I : Finset (Fin (n - 2))`. -/
theorem lieSpan_familyCI_eq_top {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    LieSubalgebra.lieSpan ℝ (sl (Fin n) ℝ) (Set.range (familyCI hn I)) = ⊤ := by
  rw [eq_top_iff, ← lieSubalgebra_lieSpan_XY_eq_top hn]
  apply LieSubalgebra.lieSpan_mono
  rintro x (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> [exact ⟨.inl r, rfl⟩; exact ⟨.inr (.inl r), rfl⟩]

/-- `C_I` is linearly independent in `sl (Fin n) ℝ`. -/
theorem linearIndependent_familyCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    LinearIndependent ℝ (familyCI hn I) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hcoord : ∀ idx, ∑ i, c i * (basisB n hn).repr (familyCI hn I i) idx = 0 := fun idx ↦ by
    have h0 := congrArg ((basisB n hn).coord idx) hc
    rw [map_sum, map_zero] at h0; simpa [Module.Basis.coord_apply, smul_eq_mul] using h0
  have hxy : ∀ r : Fin (n * (n - 1) / 2), c (.inl r) = 0 ∧ c (.inr (.inl r)) = 0 := by
    intro r; have h0 := hcoord (.inl (r, 0)); have h1 := hcoord (.inl (r, 1))
    simp only [Fintype.sum_sum_type, familyCI_inl, familyCI_inr_inl, familyCI_inr_inr,
      basisB_repr_vecX, basisB_repr_vecY, basisB_repr_vecZ, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.single_apply] at h0 h1
    have hc1 : c (.inl r) + c (.inr (.inl r)) = 0 := by simpa [eq_comm] using h0
    have hc2 : c (.inl r) - c (.inr (.inl r)) = 0 := by
      simpa [eq_comm, sub_eq_add_neg] using h1
    exact ⟨by linarith, by linarith⟩
  have hz : ∀ k : Fin I.card, c (.inr (.inr k)) = 0 := by
    intro k; have hk := hcoord (.inr ⟨(I.orderEmbOfFin rfl k).1, by omega⟩)
    simp only [Fintype.sum_sum_type, familyCI_inl, familyCI_inr_inl, familyCI_inr_inr,
      basisB_repr_vecX, basisB_repr_vecY, basisB_repr_vecZ, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.single_apply] at hk
    have hne : (⟨n - 2, by omega⟩ : Fin (n - 1)) ≠
        ⟨(I.orderEmbOfFin rfl k).1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    have hiff : ∀ m : Fin I.card,
        (⟨(I.orderEmbOfFin rfl m).1, by omega⟩ : Fin (n - 1)) =
          ⟨(I.orderEmbOfFin rfl k).1, by omega⟩ ↔ m = k := fun m ↦
      ⟨fun h ↦ (I.orderEmbOfFin rfl).injective
          (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv)),
        fun h ↦ h ▸ rfl⟩
    simpa [hne, hiff] using hk
  rintro (r | (r | k)) <;> [exact (hxy r).1; exact (hxy r).2; exact hz k]

/-- Ordered basis of `subspaceCI n hn I` given by `familyCI hn I`. -/
noncomputable def basisCI (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    Module.Basis (Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin I.card) ℝ
      (subspaceCI n hn I) := Module.Basis.span (linearIndependent_familyCI hn I)

@[simp] theorem coe_basisCI_apply (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (idx : Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin I.card) :
    (basisCI n hn I idx : sl (Fin n) ℝ) = familyCI hn I idx :=
  Module.Basis.coe_span_apply (linearIndependent_familyCI hn I) idx

/-- Dimension of `subspaceCI n hn I`: `finrank ℝ (subspaceCI n hn I) = n * (n - 1) + I.card`. -/
theorem finrank_subspaceCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    Module.finrank ℝ (subspaceCI n hn I) = n * (n - 1) + I.card := by
  rw [Module.finrank_eq_card_basis (basisCI n hn I)]; simp only [Fintype.card_sum, Fintype.card_fin]
  have hhalf : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  omega

/-- Dimension of `subspaceXY n`: `finrank ℝ (subspaceXY n) = n * (n - 1)`. -/
theorem finrank_subspaceXY {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (subspaceXY n) = n * (n - 1) := by
  have heq : subspaceXY n = subspaceCI n hn ∅ := by
    rw [subspaceXY_def, subspaceCI_def]; congr 1; ext x
    simp only [Set.mem_union, Set.mem_range, Finset.card_empty]
    exact ⟨by rintro (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> [exact ⟨.inl r, rfl⟩; exact ⟨.inr (.inl r), rfl⟩],
      by rintro ⟨r | (r | k), rfl⟩ <;> [exact Or.inl ⟨r, rfl⟩; exact Or.inr ⟨r, rfl⟩;
        exact Fin.elim0 k]⟩
  rw [heq, finrank_subspaceCI hn ∅, Finset.card_empty, add_zero]

/-- The block-diagonal Gram matrix `diag(2 I, -2 I, P_m)` of `traceBilinForm` restricted to
`subspaceCI` in `basisCI`. -/
def gramMatrixCI (n m : ℕ) :
    Matrix (Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin m)
      (Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin m) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
    | .inl r, .inl s => if r = s then 2 else 0
    | .inr (.inl r), .inr (.inl s) => if r = s then -2 else 0
    | .inr (.inr k), .inr (.inr l) => pMatrix m k l
    | _, _ => 0

theorem gramMatrixCI_def (n m : ℕ) :
    gramMatrixCI n m = Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
      | .inl r, .inl s => if r = s then 2 else 0
      | .inr (.inl r), .inr (.inl s) => if r = s then -2 else 0
      | .inr (.inr k), .inr (.inr l) => pMatrix m k l
      | _, _ => 0 := by rfl

@[simp, grind =] theorem gramMatrixCI_apply_inl_inl (n m : ℕ) (r s : Fin (n * (n - 1) / 2)) :
    gramMatrixCI n m (.inl r) (.inl s) = if r = s then 2 else 0 := by rfl

@[simp, grind =] theorem gramMatrixCI_apply_inr_inl_inr_inl (n m : ℕ)
    (r s : Fin (n * (n - 1) / 2)) :
    gramMatrixCI n m (.inr (.inl r)) (.inr (.inl s)) = if r = s then -2 else 0 := by rfl

@[simp, grind =] theorem gramMatrixCI_apply_inr_inr_inr_inr (n m : ℕ) (k l : Fin m) :
    gramMatrixCI n m (.inr (.inr k)) (.inr (.inr l)) = pMatrix m k l := by rfl

@[simp, grind =] theorem gramMatrixCI_apply_inl_inr (n m : ℕ) (r : Fin (n * (n - 1) / 2))
    (y : Fin (n * (n - 1) / 2) ⊕ Fin m) : gramMatrixCI n m (.inl r) (.inr y) = 0 := by rfl

@[simp, grind =] theorem gramMatrixCI_apply_inr_inl (n m : ℕ)
    (x : Fin (n * (n - 1) / 2) ⊕ Fin m) (s : Fin (n * (n - 1) / 2)) :
    gramMatrixCI n m (.inr x) (.inl s) = 0 := by rcases x with r | k <;> rfl

@[simp, grind =] theorem gramMatrixCI_apply_inr_inl_inr_inr (n m : ℕ)
    (r : Fin (n * (n - 1) / 2)) (l : Fin m) :
    gramMatrixCI n m (.inr (.inl r)) (.inr (.inr l)) = 0 := by rfl

@[simp, grind =] theorem gramMatrixCI_apply_inr_inr_inr_inl (n m : ℕ) (k : Fin m)
    (s : Fin (n * (n - 1) / 2)) : gramMatrixCI n m (.inr (.inr k)) (.inr (.inl s)) = 0 := by rfl

/-- `gramMatrixCI n m` is symmetric. -/
theorem gramMatrixCI_isSymm (n m : ℕ) : (gramMatrixCI n m).IsSymm := by
  ext idx₁ idx₂; rcases idx₁ with r | (r | k) <;> rcases idx₂ with s | (s | l) <;> simp [eq_comm]

/-- Pairing `traceBilinForm (vecX r) (vecX s) = if r = s then 2 else 0`. -/
theorem traceBilinForm_vecX_vecX {n : ℕ} (r s : Fin (n * (n - 1) / 2)) :
    traceBilinForm (Fin n) ℝ (vecX r) (vecX s) = if r = s then 2 else 0 := by
  simp only [vecX_def, map_add, LinearMap.add_apply, traceBilinForm_eOne_eOne,
    traceBilinForm_eOne_eTwo, traceBilinForm_eTwo_eOne, traceBilinForm_eTwo_eTwo]
  by_cases hrs : r = s <;> simp [hrs]; norm_num

/-- Pairing `traceBilinForm (vecY r) (vecY s) = if r = s then -2 else 0`. -/
theorem traceBilinForm_vecY_vecY {n : ℕ} (r s : Fin (n * (n - 1) / 2)) :
    traceBilinForm (Fin n) ℝ (vecY r) (vecY s) = if r = s then -2 else 0 := by
  simp only [vecY_def, map_sub, LinearMap.sub_apply, traceBilinForm_eOne_eOne,
    traceBilinForm_eOne_eTwo, traceBilinForm_eTwo_eOne, traceBilinForm_eTwo_eTwo]
  by_cases hrs : r = s <;> simp [hrs]; norm_num

/-- Pairing `traceBilinForm (vecX r) (vecY s) = 0`. -/
theorem traceBilinForm_vecX_vecY {n : ℕ} (r s : Fin (n * (n - 1) / 2)) :
    traceBilinForm (Fin n) ℝ (vecX r) (vecY s) = 0 := by
  simp only [vecX_def, vecY_def, map_add, map_sub, LinearMap.add_apply, traceBilinForm_eOne_eOne,
    traceBilinForm_eOne_eTwo, traceBilinForm_eTwo_eOne, traceBilinForm_eTwo_eTwo]
  by_cases hrs : r = s <;> simp [hrs]

/-- Pairing `traceBilinForm (vecX r) (vecZ hn l) = 0`. -/
theorem traceBilinForm_vecX_vecZ {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2))
    (l : Fin (n - 2)) : traceBilinForm (Fin n) ℝ (vecX r) (vecZ hn l) = 0 := by
  simp only [vecX_def, vecZ_def, map_add, map_sub, LinearMap.add_apply,
    traceBilinForm_eOne_eDiag, traceBilinForm_eTwo_eDiag, sub_self, add_zero]

/-- Pairing `traceBilinForm (vecY r) (vecZ hn l) = 0`. -/
theorem traceBilinForm_vecY_vecZ {n : ℕ} (hn : 2 ≤ n) (r : Fin (n * (n - 1) / 2))
    (l : Fin (n - 2)) : traceBilinForm (Fin n) ℝ (vecY r) (vecZ hn l) = 0 := by
  simp only [vecY_def, vecZ_def, map_sub, LinearMap.sub_apply,
    traceBilinForm_eOne_eDiag, traceBilinForm_eTwo_eDiag, sub_self]

/-- Pairing `traceBilinForm (vecZ hn k) (vecZ hn l) = if k = l then 2 else 1`. -/
theorem traceBilinForm_vecZ_vecZ {n : ℕ} (hn : 2 ≤ n) (k l : Fin (n - 2)) :
    traceBilinForm (Fin n) ℝ (vecZ hn k) (vecZ hn l) = if k = l then 2 else 1 := by
  simp only [vecZ_def, map_sub, LinearMap.sub_apply, traceBilinForm_eDiag_eDiag, pMatrix_apply]
  have hl_ne : n - 2 ≠ l.1 := Nat.ne_of_gt l.2
  have hiff : (⟨k.1, by omega⟩ : Fin (n - 1)) = ⟨l.1, by omega⟩ ↔ k = l :=
    ⟨fun h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv), fun h ↦ h ▸ rfl⟩
  by_cases hkl : k = l <;> simp [(Nat.ne_of_gt k.2).symm, hl_ne, hl_ne.symm, hiff, hkl] <;> norm_num

/-- Gram matrix of `traceBilinForm` restricted to `subspaceCI n hn I` in `basisCI n hn I`
equals `gramMatrixCI n I.card`. -/
theorem toMatrix_traceBilinForm_basisCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    LinearMap.BilinForm.toMatrix (basisCI n hn I)
      ((traceBilinForm (Fin n) ℝ).restrict (subspaceCI n hn I)) = gramMatrixCI n I.card := by
  ext idx₁ idx₂; rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply]
  change traceBilinForm (Fin n) ℝ (basisCI n hn I idx₁ : sl (Fin n) ℝ)
      (basisCI n hn I idx₂ : sl (Fin n) ℝ) = gramMatrixCI n I.card idx₁ idx₂
  simp only [coe_basisCI_apply]
  rcases idx₁ with r | (r | k) <;> rcases idx₂ with s | (s | l)
  · rw [familyCI_inl, familyCI_inl, traceBilinForm_vecX_vecX]; simp
  · rw [familyCI_inl, familyCI_inr_inl, traceBilinForm_vecX_vecY]; simp
  · rw [familyCI_inl, familyCI_inr_inr, traceBilinForm_vecX_vecZ]; simp
  · rw [familyCI_inr_inl, familyCI_inl, (traceBilinForm_isSymm (Fin n) ℝ).eq,
      traceBilinForm_vecX_vecY]; simp
  · rw [familyCI_inr_inl, familyCI_inr_inl, traceBilinForm_vecY_vecY]; simp
  · rw [familyCI_inr_inl, familyCI_inr_inr, traceBilinForm_vecY_vecZ]; simp
  · rw [familyCI_inr_inr, familyCI_inl, (traceBilinForm_isSymm (Fin n) ℝ).eq,
      traceBilinForm_vecX_vecZ]; simp
  · rw [familyCI_inr_inr, familyCI_inr_inl, (traceBilinForm_isSymm (Fin n) ℝ).eq,
      traceBilinForm_vecY_vecZ]; simp
  · rw [familyCI_inr_inr, familyCI_inr_inr, traceBilinForm_vecZ_vecZ hn]
    have hiff : I.orderEmbOfFin rfl k = I.orderEmbOfFin rfl l ↔ k = l :=
      (I.orderEmbOfFin rfl).injective.eq_iff
    by_cases hkl : k = l <;> simp [hiff, hkl]

end FamilyCI

end Papers.arxiv_2410_15478
