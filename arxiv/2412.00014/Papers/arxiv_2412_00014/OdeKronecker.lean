module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Vaszary, "Carleman Linearization of
   Partial Differential Equations", arXiv:2412.00014 (v1), https://arxiv.org/abs/2412.00014v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2412_00014.OdeIndex
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Tactic.Ring

/-!
# Kronecker Powers and Single-Factor Operator Insertions

This module defines finite-dimensional Kronecker powers $\mathbf{u}^{\otimes i} \in R^{n^i}$
and single-factor operator insertions
$\mathbb{I}_n \otimes \cdots \otimes F \otimes \cdots \otimes \mathbb{I}_n$, together with their
entry formulas and matrix-vector action on Kronecker powers, following Section 2 of
Tamás Á. Vaszary, *Carleman Linearization of Partial Differential Equations* (`arXiv:2412.00014v1`).

## Main declarations

- `kroneckerPowerVec`: $i$-fold Kronecker power $\mathbf{u}^{\otimes i} \in R^{n^i}$ indexed in
  lexicographic Kronecker order via `finTupleEquiv i n`, with
  `kroneckerPowerVec_eq_matrix_kroneckerPower` bridging to `Matrix.kroneckerPower`.
- `kroneckerInsertShift` and `kroneckerInsert`: single-factor operator insertion
  $\mathbb{I}_n \otimes \cdots \otimes F \otimes \cdots \otimes \mathbb{I}_n \in
  R^{n^i \times n^{i-1+j}}$.
- `kroneckerInsert_apply` and `kroneckerInsert_mulVec_kroneckerPowerVec`: exact entry formula and
  factorization of the matrix-vector product on $\mathbf{u}^{\otimes (r+j)}$.

## Source correspondence

- Kronecker powers $\mathbf{u}^{\otimes i}$ and factor-wise Kronecker insertion operators
  $\mathbb{I}_n \otimes \cdots \otimes F_j \otimes \cdots \otimes \mathbb{I}_n$: Section 2
  (`sec:formulation`, eqs. (2)–(5)) of `arxiv.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00014

open scoped Kronecker Matrix

@[simp]
private theorem val_finProdFinEquiv {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p : ℕ) = p.2.1 + n * p.1.1 := rfl

/-! ### Kronecker powers -/

/-- The $i$-fold Kronecker power $\mathbf{u}^{\otimes i} \in R^{n^i}$ indexed in lexicographic
Kronecker order via `finTupleEquiv i n`. -/
def kroneckerPowerVec {R : Type*} [CommRing R] (n i : ℕ) (u : Fin n → R) : Fin (n ^ i) → R :=
  fun idx ↦ ∏ k : Fin i, u ((finTupleEquiv i n).symm idx k)

/-- Definitional equation for `kroneckerPowerVec`. -/
theorem kroneckerPowerVec_def {R : Type*} [CommRing R] (n i : ℕ) (u : Fin n → R) :
    kroneckerPowerVec n i u = fun idx ↦ ∏ k : Fin i, u ((finTupleEquiv i n).symm idx k) := rfl

@[simp]
theorem kroneckerPowerVec_apply_equiv {R : Type*} [CommRing R] (n i : ℕ)
    (u : Fin n → R) (α : Fin i → Fin n) :
    kroneckerPowerVec n i u (finTupleEquiv i n α) = ∏ k : Fin i, u (α k) := by
  simp [kroneckerPowerVec]

/-- Compatibility with `Matrix.kroneckerPower` applied to the column vector `u`. -/
theorem kroneckerPowerVec_eq_matrix_kroneckerPower {R : Type*} [CommRing R] (n i : ℕ)
    (u : Fin n → R) (α : Fin i → Fin n) :
    kroneckerPowerVec n i u (finTupleEquiv i n α) =
      ((Matrix.of fun r (_ : Fin 1) ↦ u r).kroneckerPower (Fin i)) α (fun _ ↦ 0) := by
  simp [Matrix.kroneckerPower_apply]

@[simp]
theorem kroneckerPowerVec_zero {R : Type*} [CommRing R] (n : ℕ) (u : Fin n → R) :
    kroneckerPowerVec n 0 u = fun _ ↦ 1 := by ext idx; simp [kroneckerPowerVec]

@[simp]
theorem kroneckerPowerVec_one {R : Type*} [CommRing R] (n : ℕ) (u : Fin n → R) :
    kroneckerPowerVec n 1 u = fun idx ↦ u (Fin.cast (pow_one n) idx) := by
  ext idx
  rw [kroneckerPowerVec, Fin.prod_univ_one]
  congr 1; ext
  have h := congr_arg Fin.val ((finTupleEquiv 1 n).apply_symm_apply idx)
  simp only [finTupleEquiv_succ, Fin.val_cast, val_finProdFinEquiv, finTupleEquiv_zero_def,
    Fin.val_zero, pow_zero, one_mul, zero_add] at h
  exact h

@[simp]
theorem kroneckerPowerVec_two {R : Type*} [CommRing R] (n : ℕ) (u : Fin n → R) (a b : Fin n) :
    kroneckerPowerVec n 2 u (Fin.cast (sq n).symm (finProdFinEquiv (a, b))) = u a * u b := by
  have h : Fin.cast (sq n).symm (finProdFinEquiv (a, b)) = finTupleEquiv 2 n ![a, b] := by
    ext; rw [Fin.val_cast, val_finProdFinEquiv, val_finTupleEquiv_two]; rfl
  rw [h, kroneckerPowerVec_apply_equiv, Fin.prod_univ_two]; rfl

/-- Evaluation of `kroneckerPowerVec n 2 u` at `finTupleEquiv 2 n ![a, b]`. -/
theorem kroneckerPowerVec_two_apply {R : Type*} [CommRing R] (n : ℕ) (u : Fin n → R)
    (a b : Fin n) :
    kroneckerPowerVec n 2 u (finTupleEquiv 2 n ![a, b]) = u a * u b := by
  rw [kroneckerPowerVec_apply_equiv, Fin.prod_univ_two]; rfl

/-! ### Single-factor Kronecker operator insertion -/

/-- Index shift mapping the $r$ spectator factors around position $\nu \in \mathrm{Fin}(r + 1)$
into $\mathrm{Fin}(r + j)$. -/
def kroneckerInsertShift {r : ℕ} (ν : Fin (r + 1)) (j : ℕ) (m : Fin r) : Fin (r + j) :=
  if m.1 < ν.1 then ⟨m.1, by omega⟩ else ⟨m.1 + j, by omega⟩

/-- Definitional equation for `kroneckerInsertShift`. -/
theorem kroneckerInsertShift_def {r : ℕ} (ν : Fin (r + 1)) (j : ℕ) (m : Fin r) :
    kroneckerInsertShift ν j m =
      if m.1 < ν.1 then ⟨m.1, by omega⟩ else ⟨m.1 + j, by omega⟩ := rfl

@[simp]
theorem kroneckerInsertShift_zero {r : ℕ} (j : ℕ) (m : Fin r) :
    kroneckerInsertShift (0 : Fin (r + 1)) j m = ⟨m.1 + j, by omega⟩ := by
  simp [kroneckerInsertShift]

@[simp]
theorem kroneckerInsertShift_succ_zero {r : ℕ} (ν : Fin (r + 1)) (j : ℕ) :
    kroneckerInsertShift ν.succ j 0 = ⟨0, by omega⟩ := by
  simp [kroneckerInsertShift]

@[simp]
theorem kroneckerInsertShift_succ_succ {r : ℕ} (ν : Fin (r + 1)) (j : ℕ) (m : Fin r) :
    kroneckerInsertShift ν.succ j m.succ =
      Fin.cast (add_right_comm r 1 j).symm (kroneckerInsertShift ν j m).succ := by
  ext
  dsimp [kroneckerInsertShift]
  split_ifs with h1 h2 h2 <;> simp_all
  omega

/-- Single-factor operator insertion $\mathbb{I}_n \otimes \cdots \otimes F \otimes \cdots
\otimes \mathbb{I}_n$ with $i$ Kronecker factors and $F \in R^{n \times n^j}$ placed at
position $\nu \in \mathrm{Fin}\, i$. -/
def kroneckerInsert {R : Type*} [CommRing R] (n j : ℕ)
    (F : Matrix (Fin n) (Fin (n ^ j)) R) :
    (i : ℕ) → Fin i → Matrix (Fin (n ^ i)) (Fin (n ^ (i - 1 + j))) R
  | 0, ν => Fin.elim0 ν
  | 1, _ =>
    Matrix.reindex (Fin.castOrderIso (pow_one n).symm).toEquiv
      (Fin.castOrderIso (congrArg (n ^ ·) (zero_add j).symm)).toEquiv F
  | r + 2, ν =>
    Fin.cases
      (Matrix.reindex
        (finProdFinEquiv.trans
          (Fin.castOrderIso (Nat.pow_succ' (m := n) (n := r + 1)).symm).toEquiv)
        (finProdFinEquiv.trans
          (Fin.castOrderIso (by rw [← pow_add, add_comm j (r + 1)]; rfl)).toEquiv)
        (F ⊗ₖ (1 : Matrix (Fin (n ^ (r + 1))) (Fin (n ^ (r + 1))) R)))
      (fun ν' ↦
        Matrix.reindex
          (finProdFinEquiv.trans
            (Fin.castOrderIso (Nat.pow_succ' (m := n) (n := r + 1)).symm).toEquiv)
          (finProdFinEquiv.trans
            (Fin.castOrderIso ((Nat.pow_succ' (m := n) (n := r + j)).symm.trans
              (congrArg (n ^ ·) (add_right_comm r j 1)))).toEquiv)
          ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ kroneckerInsert n j F (r + 1) ν'))
      ν

/-- Definitional equation for `kroneckerInsert` at level `1`. -/
theorem kroneckerInsert_one_def {R : Type*} [CommRing R] (n j : ℕ)
    (F : Matrix (Fin n) (Fin (n ^ j)) R) (ν : Fin 1) :
    kroneckerInsert n j F 1 ν =
      Matrix.reindex (Fin.castOrderIso (pow_one n).symm).toEquiv
        (Fin.castOrderIso (congrArg (n ^ ·) (zero_add j).symm)).toEquiv F := rfl

/-- Definitional equation for `kroneckerInsert` at level `r + 2`. -/
theorem kroneckerInsert_succ_succ_def {R : Type*} [CommRing R] (n j : ℕ)
    (F : Matrix (Fin n) (Fin (n ^ j)) R) (r : ℕ) (ν : Fin (r + 2)) :
    kroneckerInsert n j F (r + 2) ν =
      Fin.cases
        (Matrix.reindex
          (finProdFinEquiv.trans
            (Fin.castOrderIso (Nat.pow_succ' (m := n) (n := r + 1)).symm).toEquiv)
          (finProdFinEquiv.trans
            (Fin.castOrderIso ((pow_add n j (r + 1)).symm.trans
              (congrArg (n ^ ·) (add_comm j (r + 1))))).toEquiv)
          (F ⊗ₖ (1 : Matrix (Fin (n ^ (r + 1))) (Fin (n ^ (r + 1))) R)))
        (fun ν' ↦
          Matrix.reindex
            (finProdFinEquiv.trans
              (Fin.castOrderIso (Nat.pow_succ' (m := n) (n := r + 1)).symm).toEquiv)
            (finProdFinEquiv.trans
              (Fin.castOrderIso ((Nat.pow_succ' (m := n) (n := r + j)).symm.trans
                (congrArg (n ^ ·) (add_right_comm r j 1)))).toEquiv)
            ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ kroneckerInsert n j F (r + 1) ν'))
        ν := rfl

/-- Entry formula for `kroneckerInsert n j F (r + 1) ν` at lexicographic tuple indices. -/
theorem kroneckerInsert_apply {R : Type*} [CommRing R] (n j : ℕ)
    (F : Matrix (Fin n) (Fin (n ^ j)) R) (r : ℕ) (ν : Fin (r + 1))
    (α : Fin (r + 1) → Fin n) (β : Fin (r + j) → Fin n) :
    kroneckerInsert n j F (r + 1) ν (finTupleEquiv (r + 1) n α) (finTupleEquiv (r + j) n β) =
      (∏ m : Fin r, if α (ν.succAbove m) = β (kroneckerInsertShift ν j m) then 1 else 0) *
        F (α ν) (finTupleEquiv j n fun m : Fin j ↦ β ⟨ν.1 + m.1, by omega⟩) := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : Fin b),
      ((Fin.castOrderIso h).toEquiv.symm x : ℕ) = (x : ℕ) := fun h x ↦ by subst h; rfl
  induction r with
  | zero =>
    obtain rfl : ν = 0 := Fin.eq_zero ν
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.val_zero, zero_add]
    rw [kroneckerInsert_one_def, Matrix.reindex_apply]
    refine congr_arg₂ F (Fin.ext ?_) (Fin.ext ?_)
    · rw [hcast]; simp only [finTupleEquiv_succ, Fin.val_cast, val_finProdFinEquiv,
        finTupleEquiv_zero_def, Fin.val_zero, pow_zero, one_mul, zero_add]
    · rw [hcast]; exact (val_finTupleEquiv_cast_dom (zero_add j).symm β).symm
  | succ r ih =>
    induction ν using Fin.cases with
    | zero =>
      rw [kroneckerInsert_succ_succ_def, Fin.cases_zero, Matrix.reindex_apply]
      have hrow :
          (finProdFinEquiv.trans
            (Fin.castOrderIso (Nat.pow_succ' (m := n) (n := r + 1)).symm).toEquiv).symm
            (finTupleEquiv (r + 2) n α) = (α 0, finTupleEquiv (r + 1) n (Fin.tail α)) := by
        simp [finTupleEquiv_succ]
      have hcol :
          (finProdFinEquiv.trans
            (Fin.castOrderIso ((pow_add n j (r + 1)).symm.trans
              (congrArg (n ^ ·) (add_comm j (r + 1))))).toEquiv).symm
            (finTupleEquiv ((r + 1) + j) n β) =
          (finTupleEquiv j n (fun k : Fin j ↦ β ⟨k.1, by omega⟩),
           finTupleEquiv (r + 1) n (fun k : Fin (r + 1) ↦ β ⟨j + k.1, by omega⟩)) := by
        apply Equiv.injective finProdFinEquiv
        rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
        refine Fin.ext ?_
        rw [hcast]
        have hadd := finTupleEquiv_add j (r + 1) n (fun k : Fin (j + (r + 1)) ↦
          β (Fin.cast (add_comm j (r + 1)) k))
        have h1 := congr_arg Fin.val hadd
        rw [Fin.val_cast] at h1
        have hp1 : (fun k : Fin j ↦ β (Fin.cast (add_comm j (r + 1)) (Fin.castAdd (r + 1) k))) =
            fun k : Fin j ↦ β ⟨k.1, by omega⟩ := rfl
        have hp2 : (fun k : Fin (r + 1) ↦
            β (Fin.cast (add_comm j (r + 1)) (Fin.natAdd j k))) =
            fun k : Fin (r + 1) ↦ β ⟨j + k.1, by omega⟩ := rfl
        rw [hp1, hp2] at h1
        rw [← h1]
        exact (val_finTupleEquiv_cast_dom (add_comm j (r + 1)) β).symm
      change (F ⊗ₖ (1 : Matrix (Fin (n ^ (r + 1))) (Fin (n ^ (r + 1))) R)) _ _ = _
      rw [hrow, hcol, Matrix.kronecker_apply, Matrix.one_apply, mul_comm (F (α 0) _)]
      congr 1
      · have hj : ∀ m : Fin (r + 1),
            (⟨j + m.1, by omega⟩ : Fin ((r + 1) + j)) = ⟨m.1 + j, by omega⟩ :=
          fun m ↦ Fin.ext (Nat.add_comm j m.1)
        by_cases h : ∀ m : Fin (r + 1), α m.succ = β ⟨j + m.1, by omega⟩
        · have heq : (finTupleEquiv (r + 1) n) (Fin.tail α) =
              (finTupleEquiv (r + 1) n) fun k ↦ β ⟨j + k.1, by omega⟩ :=
            congrArg (finTupleEquiv (r + 1) n) (funext h)
          have hprod : (∏ m : Fin (r + 1),
              if α (Fin.succAbove 0 m) = β (kroneckerInsertShift 0 j m) then (1 : R) else 0) = 1 :=
            Finset.prod_eq_one fun m _ ↦ by
              simp only [Fin.succAbove_zero, kroneckerInsertShift, Fin.val_zero,
                Nat.not_lt_zero, ↓reduceIte, ← hj m, h m]
          split_ifs; exact hprod.symm
        · have hne : (finTupleEquiv (r + 1) n) (Fin.tail α) ≠
              (finTupleEquiv (r + 1) n) fun k ↦ β ⟨j + k.1, by omega⟩ :=
            fun heq ↦ h (fun m ↦ congr_fun ((finTupleEquiv (r + 1) n).injective heq) m)
          obtain ⟨m, hm⟩ := not_forall.mp h
          have hprod : (∏ k : Fin (r + 1),
              if α (Fin.succAbove 0 k) = β (kroneckerInsertShift 0 j k) then (1 : R) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ m) (by
              simp only [Fin.succAbove_zero, kroneckerInsertShift, Fin.val_zero,
                Nat.not_lt_zero, ↓reduceIte, ← hj m, hm])
          split_ifs with hif
          · exact False.elim (hne hif)
          · exact hprod.symm
      · congr 2; ext m; simp
    | succ ν' =>
      rw [kroneckerInsert_succ_succ_def, Fin.cases_succ, Matrix.reindex_apply]
      have hrow :
          (finProdFinEquiv.trans
            (Fin.castOrderIso (Nat.pow_succ' (m := n) (n := r + 1)).symm).toEquiv).symm
            (finTupleEquiv (r + 2) n α) = (α 0, finTupleEquiv (r + 1) n (Fin.tail α)) := by
        simp [finTupleEquiv_succ]
      let β' : Fin (r + j) → Fin n := fun k ↦ β ⟨k.1 + 1, by omega⟩
      have hcol :
          (finProdFinEquiv.trans
            (Fin.castOrderIso ((Nat.pow_succ' (m := n) (n := r + j)).symm.trans
              (congrArg (n ^ ·) (add_right_comm r j 1)))).toEquiv).symm
            (finTupleEquiv ((r + 1) + j) n β) = (β 0, finTupleEquiv (r + j) n β') := by
        apply Equiv.injective finProdFinEquiv
        rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
        refine Fin.ext ?_
        rw [hcast, ← val_finTupleEquiv_cast_dom (add_right_comm r 1 j).symm β]
        simp only [finTupleEquiv_succ, Fin.val_cast, val_finProdFinEquiv]
        have h0 : β (Fin.cast (add_right_comm r 1 j).symm 0) = β 0 := congrArg β (Fin.ext rfl)
        have htail : (fun i : Fin (r + j) ↦ β (Fin.cast (add_right_comm r 1 j).symm i.succ)) =
            β' := funext fun k ↦ congrArg β (Fin.ext (by dsimp [β']))
        change (finTupleEquiv (r + j) n
            (fun i : Fin (r + j) ↦ β (Fin.cast (add_right_comm r 1 j).symm i.succ)) : ℕ) +
          n ^ (r + j) * (β (Fin.cast (add_right_comm r 1 j).symm 0) : ℕ) = _
        rw [h0, htail]
      change ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ kroneckerInsert n j F (r + 1) ν') _ _ = _
      rw [hrow, hcol, Matrix.kronecker_apply, Matrix.one_apply,
        ih ν' (Fin.tail α) β', Fin.prod_univ_succ, mul_assoc]
      have h0 : kroneckerInsertShift ν'.succ j 0 = ⟨0, by omega⟩ := by
        ext; simp [kroneckerInsertShift]
      have hsh : ∀ m : Fin r,
          β (kroneckerInsertShift ν'.succ j m.succ) = β' (kroneckerInsertShift ν' j m) := by
        intro m; refine congrArg β (Fin.ext ?_)
        by_cases h : m.1 < ν'.1 <;> simp [kroneckerInsertShift, h]; omega
      have hF : (fun m : Fin j ↦ β ⟨ν'.succ.1 + m.1, by omega⟩) =
          fun m : Fin j ↦ β' ⟨ν'.1 + m.1, by omega⟩ :=
        funext fun m ↦ congrArg β (Fin.ext (by dsimp [β']; omega))
      simp only [Fin.succ_succAbove_succ, h0, hsh, hF, Fin.tail]
      rfl

private def kroneckerInsertSplit {r : ℕ} (ν : Fin (r + 1)) (j : ℕ) :
    Fin r ⊕ Fin j ≃ Fin (r + j) where
  toFun := Sum.elim (kroneckerInsertShift ν j) (fun k ↦ ⟨ν.1 + k.1, by omega⟩)
  invFun x :=
    if h1 : x.1 < ν.1 then Sum.inl ⟨x.1, by omega⟩
    else if h2 : x.1 < ν.1 + j then Sum.inr ⟨x.1 - ν.1, by omega⟩
    else Sum.inl ⟨x.1 - j, by omega⟩
  left_inv s := by
    have hν := ν.2
    rcases s with m | k
    · have hm := m.2
      by_cases h : m.1 < ν.1
      · have hsh : (kroneckerInsertShift ν j m).1 = m.1 := by simp [kroneckerInsertShift, h]
        dsimp; split_ifs <;> first | (congr 1; ext; dsimp; omega) | omega
      · have hsh : (kroneckerInsertShift ν j m).1 = m.1 + j := by simp [kroneckerInsertShift, h]
        dsimp; split_ifs <;> first | (congr 1; ext; dsimp; omega) | omega
    · have hk := k.2; dsimp; split_ifs <;> first | (congr 1; ext; dsimp; omega) | omega
  right_inv x := by
    have hx := x.2; have hν := ν.2
    dsimp; split_ifs with h1 h2
    · simp [kroneckerInsertShift, h1]
    · ext; dsimp; omega
    · dsimp [kroneckerInsertShift]; split_ifs <;> first | omega | (ext; dsimp; omega)

private theorem prod_univ_succAbove_eq_erase {R : Type*} [CommMonoid R] :
    ∀ {r : ℕ} (ν : Fin (r + 1)) (g : Fin (r + 1) → R),
      (∏ x : Fin r, g (ν.succAbove x)) = ∏ k ∈ Finset.univ.erase ν, g k
  | 0, ν, g => by obtain rfl : ν = 0 := Fin.eq_zero ν; simp
  | r + 1, ν, g => by
    induction ν using Fin.cases with
    | zero =>
      have huniv : (Finset.univ : Finset (Fin (r + 2))).erase 0 =
          Finset.univ.map (Fin.succEmb (r + 1)) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Fin.coe_succEmb]
        exact ⟨fun hx ↦ ⟨x.pred hx, trivial, Fin.succ_pred x hx⟩,
          fun ⟨y, _, hy⟩ ↦ hy ▸ Fin.succ_ne_zero y⟩
      rw [huniv, Finset.prod_map]; rfl
    | succ ν' =>
      have huniv : (Finset.univ : Finset (Fin (r + 2))).erase ν'.succ =
          insert 0 ((Finset.univ.erase ν').map (Fin.succEmb (r + 1))) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_map, Fin.coe_succEmb]
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
        · simp [(Fin.succ_ne_zero ν').symm]
        · simp [Fin.succ_inj]
      have h0 : ν'.succ.succAbove 0 = 0 := Fin.ext rfl
      have hs : ∀ i : Fin r, ν'.succ.succAbove i.succ = (ν'.succAbove i).succ :=
        fun i ↦ Fin.succ_succAbove_succ ν' i
      rw [Fin.prod_univ_succ, huniv, Finset.prod_insert (by simp), Finset.prod_map]
      simp only [h0, hs, Fin.coe_succEmb, prod_univ_succAbove_eq_erase ν' (fun y ↦ g y.succ)]

/-- Action of a single-factor Kronecker insertion `kroneckerInsert n j F (r + 1) ν` on a
Kronecker power `kroneckerPowerVec n (r + j) u`. -/
theorem kroneckerInsert_mulVec_kroneckerPowerVec {R : Type*} [CommRing R] (n j : ℕ)
    (F : Matrix (Fin n) (Fin (n ^ j)) R) (r : ℕ) (ν : Fin (r + 1))
    (u : Fin n → R) (α : Fin (r + 1) → Fin n) :
    (kroneckerInsert n j F (r + 1) ν *ᵥ kroneckerPowerVec n (r + j) u)
        (finTupleEquiv (r + 1) n α) =
      (∏ k ∈ Finset.univ.erase ν, u (α k)) * (F *ᵥ kroneckerPowerVec n j u) (α ν) := by
  rw [Matrix.mulVec, dotProduct]
  refine Eq.trans (Fintype.sum_equiv (finTupleEquiv (r + j) n)
    (fun β ↦ kroneckerInsert n j F (r + 1) ν (finTupleEquiv (r + 1) n α)
      (finTupleEquiv (r + j) n β) * kroneckerPowerVec n (r + j) u (finTupleEquiv (r + j) n β))
    (fun idx ↦ kroneckerInsert n j F (r + 1) ν (finTupleEquiv (r + 1) n α) idx *
      kroneckerPowerVec n (r + j) u idx) (fun _ ↦ rfl)).symm ?_
  let eTuple : (Fin (r + j) → Fin n) ≃ (Fin r → Fin n) × (Fin j → Fin n) :=
    (Equiv.piCongrLeft' (fun _ ↦ Fin n) (kroneckerInsertSplit ν j).symm).trans
      (Equiv.sumArrowEquivProdArrow (Fin r) (Fin j) (Fin n))
  refine Eq.trans (Fintype.sum_equiv eTuple
    (fun β ↦ kroneckerInsert n j F (r + 1) ν (finTupleEquiv (r + 1) n α)
      (finTupleEquiv (r + j) n β) * kroneckerPowerVec n (r + j) u (finTupleEquiv (r + j) n β))
    (fun p ↦
      (∏ m : Fin r, if α (ν.succAbove m) = p.1 m then 1 else 0) *
        F (α ν) (finTupleEquiv j n p.2) *
        ((∏ m : Fin r, u (p.1 m)) * (∏ k : Fin j, u (p.2 k))))
    (fun β ↦ by
      rw [kroneckerInsert_apply, kroneckerPowerVec_apply_equiv]
      have hprod : ∏ t : Fin (r + j), u (β t) =
          (∏ m : Fin r, u (β (kroneckerInsertSplit ν j (Sum.inl m)))) *
          (∏ k : Fin j, u (β (kroneckerInsertSplit ν j (Sum.inr k)))) := by
        rw [← Fintype.prod_equiv (kroneckerInsertSplit ν j)
          (fun s ↦ u (β (kroneckerInsertSplit ν j s))) (fun t ↦ u (β t)) (fun _ ↦ rfl)]
        exact Fintype.prod_sum_type (fun s ↦ u (β (kroneckerInsertSplit ν j s)))
      rw [hprod]; rfl)) ?_
  rw [Fintype.sum_prod_type]
  have hrearrange :
      (∑ x : Fin r → Fin n, ∑ y : Fin j → Fin n,
        (∏ m : Fin r, if α (ν.succAbove m) = x m then 1 else 0) *
          F (α ν) (finTupleEquiv j n y) *
          ((∏ m : Fin r, u (x m)) * (∏ k : Fin j, u (y k)))) =
      (∑ x : Fin r → Fin n,
        (∏ m : Fin r, if α (ν.succAbove m) = x m then 1 else 0) * (∏ m : Fin r, u (x m))) *
      (∑ y : Fin j → Fin n, F (α ν) (finTupleEquiv j n y) * (∏ k : Fin j, u (y k))) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_; ring
  rw [hrearrange]
  congr 1
  · have hboole : ∀ x : Fin r → Fin n,
        (∏ m : Fin r, if α (ν.succAbove m) = x m then (1 : R) else 0) =
          if (fun m ↦ α (ν.succAbove m)) = x then 1 else 0 := by
      intro x
      by_cases h : (fun m ↦ α (ν.succAbove m)) = x
      · subst h; simp
      · have hne : ¬ ∀ m : Fin r, α (ν.succAbove m) = x m := fun hall ↦ h (funext hall)
        obtain ⟨m, hm⟩ := not_forall.mp hne
        have hprod : (∏ m : Fin r, if α (ν.succAbove m) = x m then (1 : R) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
        rw [hprod, ite_eq_right (fun heq ↦ absurd heq h)]
    simp_rw [hboole, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact prod_univ_succAbove_eq_erase ν (fun k ↦ u (α k))
  · rw [Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv (finTupleEquiv j n)
      (fun y ↦ F (α ν) (finTupleEquiv j n y) * ∏ k : Fin j, u (y k))
      (fun c ↦ F (α ν) c * kroneckerPowerVec n j u c) (fun y ↦ by simp)

/-! ### Generator and composite Carleman block matrices -/

/-- The generator matrix $F_j \in R^{n \times n^j}$ for $j \in \{0, 1, 2\}$ (and $0$ for
$j \ge 3$), normalized to column index `Fin (n ^ j)`. -/
def carlemanGenerator {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) : (j : ℕ) → Matrix (Fin n) (Fin (n ^ j)) R
  | 0 => F₀
  | 1 => F₁.reindex (Equiv.refl (Fin n)) (Fin.castOrderIso (pow_one n).symm).toEquiv
  | 2 => F₂
  | _ + 3 => 0

/-- Definitional equation for `carlemanGenerator`. -/
theorem carlemanGenerator_def {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (j : ℕ) :
    carlemanGenerator n F₀ F₁ F₂ j =
      match j with
      | 0 => F₀
      | 1 => F₁.reindex (Equiv.refl (Fin n)) (Fin.castOrderIso (pow_one n).symm).toEquiv
      | 2 => F₂
      | _ + 3 => 0 := by rcases j with _ | _ | _ | j <;> rfl

/-- Action of `carlemanGenerator n F₀ F₁ F₂ 0` on `kroneckerPowerVec n 0 u`. -/
theorem carlemanGenerator_zero_mulVec {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (u : Fin n → R) (k : Fin n) :
    (carlemanGenerator n F₀ F₁ F₂ 0 *ᵥ kroneckerPowerVec n 0 u) k = F₀ k 0 := by
  simp only [carlemanGenerator, Matrix.mulVec, dotProduct, kroneckerPowerVec_zero, mul_one]
  exact Fin.sum_univ_one (F₀ k)

/-- Action of `carlemanGenerator n F₀ F₁ F₂ 1` on `kroneckerPowerVec n 1 u`. -/
theorem carlemanGenerator_one_mulVec {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (u : Fin n → R) :
    carlemanGenerator n F₀ F₁ F₂ 1 *ᵥ kroneckerPowerVec n 1 u = F₁ *ᵥ u := by
  ext k
  simp only [carlemanGenerator, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    kroneckerPowerVec_one]
  exact Fintype.sum_equiv (Fin.castOrderIso (pow_one n)).toEquiv _ _ (fun _ ↦ rfl)

/-- Action of `carlemanGenerator n F₀ F₁ F₂ 2` on `kroneckerPowerVec n 2 u`. -/
theorem carlemanGenerator_two_mulVec {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (u : Fin n → R) :
    carlemanGenerator n F₀ F₁ F₂ 2 *ᵥ kroneckerPowerVec n 2 u =
      F₂ *ᵥ kroneckerPowerVec n 2 u := rfl

/-- Composite Carleman block matrix $A_{i+j-1}^i = \sum_{\nu=1}^i \mathbb{I}_n \otimes \cdots
\otimes F_j \otimes \cdots \otimes \mathbb{I}_n \in R^{n^i \times n^{i - 1 + j}}$. -/
def carlemanBlock {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (i j : ℕ) :
    Matrix (Fin (n ^ i)) (Fin (n ^ (i - 1 + j))) R :=
  ∑ ν : Fin i, kroneckerInsert n j (carlemanGenerator n F₀ F₁ F₂ j) i ν

/-- Definitional equation for `carlemanBlock`. -/
theorem carlemanBlock_def {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (i j : ℕ) :
    carlemanBlock n F₀ F₁ F₂ i j =
      ∑ ν : Fin i, kroneckerInsert n j (carlemanGenerator n F₀ F₁ F₂ j) i ν := rfl

theorem carlemanBlock_F2_zero {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R) (i : ℕ) :
    carlemanBlock n F₀ F₁ (0 : Matrix (Fin n) (Fin (n ^ 2)) R) i 2 = 0 := by
  have hzero : ∀ ν : Fin i,
      kroneckerInsert n 2 (0 : Matrix (Fin n) (Fin (n ^ 2)) R) i ν = 0 := by
    intro ν
    induction i with
    | zero => exact Fin.elim0 ν
    | succ i ih =>
      rcases i with _ | r
      · obtain rfl : ν = 0 := Fin.eq_zero ν
        ext a b; rw [kroneckerInsert_one_def, Matrix.reindex_apply]; rfl
      · induction ν using Fin.cases with
        | zero =>
          ext a b; rw [kroneckerInsert_succ_succ_def, Fin.cases_zero, Matrix.reindex_apply]; simp
        | succ ν' => simp [kroneckerInsert_succ_succ_def, ih ν']
  simp [carlemanBlock, carlemanGenerator, hzero]

/-- Action of `carlemanBlock n F₀ F₁ F₂ (r + 1) j` on `kroneckerPowerVec n (r + j) u`. -/
theorem carlemanBlock_mulVec_kroneckerPowerVec {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (r j : ℕ)
    (u : Fin n → R) (α : Fin (r + 1) → Fin n) :
    (carlemanBlock n F₀ F₁ F₂ (r + 1) j *ᵥ kroneckerPowerVec n (r + j) u)
        (finTupleEquiv (r + 1) n α) =
      ∑ ν : Fin (r + 1),
        (∏ k ∈ Finset.univ.erase ν, u (α k)) *
          (carlemanGenerator n F₀ F₁ F₂ j *ᵥ kroneckerPowerVec n j u) (α ν) := by
  rw [carlemanBlock, Matrix.sum_mulVec, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ν _ ↦
    kroneckerInsert_mulVec_kroneckerPowerVec n j (carlemanGenerator n F₀ F₁ F₂ j) r ν u α

/-- At level $i = 1$ and $j = 0$, multiplying $A_0^1$ by $\mathbf{u}^{\otimes 0} = 1$ recovers
the inhomogeneous vector $F_0(\cdot, 0)$. -/
theorem carlemanBlock_level_one_zero {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (u : Fin n → R) (idx : Fin (n ^ 1)) :
    (carlemanBlock n F₀ F₁ F₂ 1 0 *ᵥ kroneckerPowerVec n 0 u) idx =
      F₀ (Fin.cast (pow_one n) idx) 0 := by
  obtain ⟨α, rfl⟩ := (finTupleEquiv 1 n).surjective idx
  have h := carlemanBlock_mulVec_kroneckerPowerVec n F₀ F₁ F₂ 0 0 u α
  have huniv : (Finset.univ : Finset (Fin (0 + 1))) = {0} := rfl
  rw [Fin.sum_univ_one, huniv, Finset.erase_singleton, Finset.prod_empty, one_mul,
    carlemanGenerator_zero_mulVec] at h
  rw [h]; refine congrArg (F₀ · 0) (Fin.ext ?_)
  simp only [finTupleEquiv_succ, Fin.val_cast, val_finProdFinEquiv, finTupleEquiv_zero_def,
    Fin.val_zero, pow_zero, one_mul, zero_add]

end Papers.arxiv_2412_00014
