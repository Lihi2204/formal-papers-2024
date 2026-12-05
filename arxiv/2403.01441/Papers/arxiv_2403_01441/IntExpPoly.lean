module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Cast.Order.Ring

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pure-`ℤ` Exponential-Polynomial Decision Engine (`IntExpPoly`)

Pure-`ℤ` exponential-polynomial arithmetic (`IntExpPoly`), descending-base normalization (`norm`,
`merge`), fast positive-base multiplication (`mul`, `mulDesc`), upper/lower tail compression
(`compressHi`, `compressLo`), and decidable monotone dominance positivity criterion
(`dominatesFrom`) for Abdesselam–Heim–Neuhauser, *On a mod $3$ property of $\ell$-tuples of
pairwise commuting permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal* 2024), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_01441.IntExpPoly`, `Papers.arxiv_2403_01441.IntExpPoly.eval`,
  `Papers.arxiv_2403_01441.IntExpPoly.insertTerm`, `Papers.arxiv_2403_01441.IntExpPoly.add`,
  `Papers.arxiv_2403_01441.IntExpPoly.norm`, `Papers.arxiv_2403_01441.IntExpPoly.pairwise_norm`,
  `Papers.arxiv_2403_01441.IntExpPoly.scale`, `Papers.arxiv_2403_01441.IntExpPoly.merge`,
  `Papers.arxiv_2403_01441.IntExpPoly.pairwise_merge`,
  `Papers.arxiv_2403_01441.IntExpPoly.mul`, `Papers.arxiv_2403_01441.IntExpPoly.pairwise_mul`,
  `Papers.arxiv_2403_01441.IntExpPoly.mulDesc`, `Papers.arxiv_2403_01441.IntExpPoly.sub`,
  `Papers.arxiv_2403_01441.IntExpPoly.compressLo`,
  `Papers.arxiv_2403_01441.IntExpPoly.compressHi`,
  `Papers.arxiv_2403_01441.IntExpPoly.eval_compressLo_le`,
  `Papers.arxiv_2403_01441.IntExpPoly.le_eval_compressHi`,
  `Papers.arxiv_2403_01441.IntExpPoly.maxNegBase`,
  `Papers.arxiv_2403_01441.IntExpPoly.dominatesFrom`,
  `Papers.arxiv_2403_01441.IntExpPoly.eval_pos_of_posDom_gt_negTot`,
  `Papers.arxiv_2403_01441.IntExpPoly.eval_pos_of_dominatesFrom`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 3.3 (`main.tex:750–829`) and Table 3 (`main.tex:356–383`): computational dominance
    engine certifying exponential-polynomial inequalities for all $\ell \ge \ell_0$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_01441

/-- Pure-`ℤ` exponential polynomial $\sum_{(b, c) \in P} c \, b^{\ell - 1}$ represented as a list
of `(base, coeff)` pairs. -/
abbrev IntExpPoly := List (ℕ × ℤ)

namespace IntExpPoly

/-- Evaluates $\sum_{(b, c) \in P} c \, b^{\ell - 1}$ in `ℤ` at `ℓ : ℕ` via core `foldr` and
`Nat.pow`. -/
@[expose] def eval (P : IntExpPoly) (ℓ : ℕ) : ℤ :=
  P.foldr (fun bc acc ↦ bc.2 * ((bc.1 ^ (ℓ - 1) : ℕ) : ℤ) + acc) 0
/-- Definitional unfolding of `IntExpPoly.eval`. -/
theorem eval_def (P : IntExpPoly) (ℓ : ℕ) :
    eval P ℓ = P.foldr (fun bc acc ↦ bc.2 * ((bc.1 ^ (ℓ - 1) : ℕ) : ℤ) + acc) 0 := rfl

@[simp, grind =] theorem eval_nil (ℓ : ℕ) : eval [] ℓ = 0 := rfl
@[simp, grind =] theorem eval_cons (bc : ℕ × ℤ) (P : IntExpPoly) (ℓ : ℕ) :
    eval (bc :: P) ℓ = bc.2 * (bc.1 : ℤ) ^ (ℓ - 1) + eval P ℓ := by
  simp [eval, Nat.cast_pow]

/-- Equivalence of `IntExpPoly.eval` with `(P.map fun bc ↦ bc.2 * (bc.1 : ℤ) ^ (ℓ - 1)).sum`. -/
theorem eval_eq_sum (P : IntExpPoly) (ℓ : ℕ) :
    eval P ℓ = (P.map fun bc ↦ bc.2 * (bc.1 : ℤ) ^ (ℓ - 1)).sum := by
  induction P with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] theorem eval_append (P Q : IntExpPoly) (ℓ : ℕ) :
    eval (P ++ Q) ℓ = eval P ℓ + eval Q ℓ := by
  rw [eval_eq_sum, List.map_append, List.sum_append, ← eval_eq_sum, ← eval_eq_sum]

/-- Structural insertion of `(b, c)` into a descending `IntExpPoly`. -/
@[expose] def insertTerm (b : ℕ) (c : ℤ) : IntExpPoly → IntExpPoly
  | [] => if c = 0 then [] else [(b, c)]
  | (b₂, c₂) :: Q' =>
    if b₂ < b then if c = 0 then (b₂, c₂) :: Q' else (b, c) :: (b₂, c₂) :: Q'
    else if b < b₂ then (b₂, c₂) :: insertTerm b c Q'
    else if c + c₂ = 0 then Q' else (b, c + c₂) :: Q'

private lemma eval_insertTerm (b : ℕ) (c : ℤ) (Q : IntExpPoly) (ℓ : ℕ) :
    eval (insertTerm b c Q) ℓ = c * (b : ℤ) ^ (ℓ - 1) + eval Q ℓ := by
  induction Q with
  | nil => simp only [insertTerm]; split_ifs with hc <;> simp [hc]
  | cons q Q' ih =>
    rcases q with ⟨b₂, c₂⟩; simp only [insertTerm]; split_ifs with h1 hc h2 hc2
    · simp [hc]
    · simp
    · simp only [eval_cons, ih]; ring
    · have hb : b = b₂ := by omega
      subst hb; simp only [eval_cons]; linear_combination -(b : ℤ) ^ (ℓ - 1) * hc2
    · have hb : b = b₂ := by omega
      subst hb; simp only [eval_cons]; ring

private lemma mem_insertTerm {b : ℕ} {c : ℤ} {Q : IntExpPoly} {x : ℕ × ℤ}
    (hx : x ∈ insertTerm b c Q) : x.1 = b ∨ ∃ c', (x.1, c') ∈ Q := by
  induction Q with
  | nil =>
    simp only [insertTerm] at hx; split_ifs at hx; · cases hx
    rw [List.mem_singleton.mp hx]; exact Or.inl rfl
  | cons q Q' ih =>
    rcases q with ⟨b₂, c₂⟩; simp only [insertTerm] at hx; split_ifs at hx with h1 hc h2 hc2
    · exact Or.inr ⟨x.2, hx⟩
    · exact (List.mem_cons.mp hx).elim (fun e ↦ Or.inl (congrArg Prod.fst e))
        fun hm ↦ Or.inr ⟨x.2, hm⟩
    · rcases List.mem_cons.mp hx with rfl | hm
      · exact Or.inr ⟨c₂, List.mem_cons_self⟩
      · exact (ih hm).imp id fun ⟨c', hc'⟩ ↦ ⟨c', List.mem_cons_of_mem _ hc'⟩
    · exact Or.inr ⟨x.2, List.mem_cons_of_mem _ hx⟩
    · rcases List.mem_cons.mp hx with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr ⟨x.2, List.mem_cons_of_mem _ hm⟩

private lemma pairwise_insertTerm (b : ℕ) (c : ℤ) {Q : IntExpPoly}
    (hQ : Q.Pairwise fun x y ↦ y.1 < x.1) : (insertTerm b c Q).Pairwise fun x y ↦ y.1 < x.1 := by
  induction Q with
  | nil => simp only [insertTerm]; split_ifs <;> simp
  | cons q Q' ih =>
    rcases q with ⟨b₂, c₂⟩; rw [List.pairwise_cons] at hQ
    simp only [insertTerm]; split_ifs with h1 hc h2 hc2
    · exact List.pairwise_cons.mpr hQ
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr hQ⟩
      exact (List.mem_cons.mp hy).elim (fun e ↦ e ▸ h1) fun hm ↦ lt_trans (hQ.1 y hm) h1
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hQ.2⟩
      exact (mem_insertTerm hy).elim (fun e ↦ e ▸ h2) fun ⟨c', hc'⟩ ↦ hQ.1 (y.1, c') hc'
    · exact hQ.2
    · have hb : b = b₂ := by omega
      exact List.pairwise_cons.mpr ⟨fun y hy ↦ hb.symm ▸ hQ.1 y hy, hQ.2⟩

/-- Addition of `IntExpPoly` lists via `List.foldr` over `insertTerm`. -/
@[expose] def add (P Q : IntExpPoly) : IntExpPoly :=
  P.foldr (fun bc acc ↦ insertTerm bc.1 bc.2 acc) Q
/-- Definitional unfolding of `IntExpPoly.add`. -/
theorem add_def (P Q : IntExpPoly) :
    add P Q = P.foldr (fun bc acc ↦ insertTerm bc.1 bc.2 acc) Q := rfl

@[simp, grind =] theorem eval_add (P Q : IntExpPoly) (ℓ : ℕ) :
    eval (add P Q) ℓ = eval P ℓ + eval Q ℓ := by
  induction P with
  | nil => simp [add]
  | cons bc P' ih =>
    rw [add_def, List.foldr_cons, ← add_def, eval_insertTerm, ih, eval_cons, add_assoc]

private lemma pairwise_add (P : IntExpPoly) {Q : IntExpPoly}
    (hQ : Q.Pairwise fun x y ↦ y.1 < x.1) : (add P Q).Pairwise fun x y ↦ y.1 < x.1 := by
  induction P with | nil => exact hQ | cons bc P' ih => exact pairwise_insertTerm bc.1 bc.2 ih

/-- Normalizes an `IntExpPoly` into strictly descending base order, dropping zero coefficients. -/
@[expose] def norm (P : IntExpPoly) : IntExpPoly := add P []
/-- Definitional unfolding of `IntExpPoly.norm`. -/
theorem norm_def (P : IntExpPoly) : norm P = add P [] := rfl

@[simp, grind =] theorem eval_norm (P : IntExpPoly) (ℓ : ℕ) : eval (norm P) ℓ = eval P ℓ := by
  simp [norm]

/-- `IntExpPoly.norm` always produces a strictly descending list. -/
theorem pairwise_norm (P : IntExpPoly) : (norm P).Pairwise fun x y ↦ y.1 < x.1 :=
  pairwise_add P List.Pairwise.nil

/-- Combined base-scaling and coefficient-scaling map. -/
@[expose] def mapMul (s : ℤ) (m : ℕ) (P : IntExpPoly) : IntExpPoly :=
  P.map fun q ↦ (m * q.1, s * q.2)

private lemma eval_mapMul (s : ℤ) (m : ℕ) (P : IntExpPoly) (ℓ : ℕ) :
    eval (mapMul s m P) ℓ = s * (m : ℤ) ^ (ℓ - 1) * eval P ℓ := by
  induction P with
  | nil => simp [mapMul]
  | cons _ _ ih =>
    rw [mapMul, List.map_cons, eval_cons, ← mapMul, ih, eval_cons, Nat.cast_mul, mul_pow]; ring

private lemma pairwise_mapMul (s : ℤ) {m : ℕ} (hm : 1 ≤ m) {P : IntExpPoly}
    (hP : P.Pairwise fun x y ↦ y.1 < x.1) : (mapMul s m P).Pairwise fun x y ↦ y.1 < x.1 := by
  rw [mapMul, List.pairwise_map]
  exact hP.imp fun h ↦ Nat.mul_lt_mul_of_pos_left h hm

/-- Scalar multiplication of an `IntExpPoly` by `s : ℤ`. -/
@[expose] def scale (s : ℤ) (P : IntExpPoly) : IntExpPoly :=
  if s = 0 then [] else mapMul s 1 P
/-- Definitional unfolding of `IntExpPoly.scale`. -/
theorem scale_def (s : ℤ) (P : IntExpPoly) :
    scale s P = if s = 0 then [] else mapMul s 1 P := rfl

@[simp, grind =] theorem eval_scale (s : ℤ) (P : IntExpPoly) (ℓ : ℕ) :
    eval (scale s P) ℓ = s * eval P ℓ := by
  rw [scale_def]; split_ifs with hs; · simp [hs]
  · simp [eval_mapMul]

/-- Scalar multiplication preserves strictly descending base order. -/
theorem pairwise_scale (s : ℤ) {P : IntExpPoly} (hP : P.Pairwise fun x y ↦ y.1 < x.1) :
    (scale s P).Pairwise fun x y ↦ y.1 < x.1 := by
  rw [scale_def]; split_ifs
  · exact List.Pairwise.nil
  · exact pairwise_mapMul s le_rfl hP

/-- Structural helper for linear-time merge of `(b₁, c₁) :: P'` with `Q`, given
`recP := merge P'`. -/
@[expose] def mergeCons (b₁ : ℕ) (c₁ : ℤ) (P' : IntExpPoly) (recP : IntExpPoly → IntExpPoly) :
    IntExpPoly → IntExpPoly
  | [] => if c₁ = 0 then P' else (b₁, c₁) :: P'
  | (b₂, c₂) :: Q' =>
    if b₂ < b₁ then
      if c₁ = 0 then recP ((b₂, c₂) :: Q')
      else (b₁, c₁) :: recP ((b₂, c₂) :: Q')
    else if b₁ < b₂ then
      if c₂ = 0 then mergeCons b₁ c₁ P' recP Q'
      else (b₂, c₂) :: mergeCons b₁ c₁ P' recP Q'
    else if c₁ + c₂ = 0 then recP Q'
    else (b₁, c₁ + c₂) :: recP Q'

/-- Structural linear-time merge of two descending `IntExpPoly` lists. -/
@[expose] def merge : IntExpPoly → IntExpPoly → IntExpPoly
  | [], Q => Q
  | (b₁, c₁) :: P', Q => mergeCons b₁ c₁ P' (merge P') Q

private lemma eval_mergeCons (b₁ : ℕ) (c₁ : ℤ) (P' : IntExpPoly)
    {recP : IntExpPoly → IntExpPoly} (ℓ : ℕ)
    (hrec : ∀ Q, eval (recP Q) ℓ = eval P' ℓ + eval Q ℓ) (Q : IntExpPoly) :
    eval (mergeCons b₁ c₁ P' recP Q) ℓ = eval ((b₁, c₁) :: P') ℓ + eval Q ℓ := by
  induction Q with
  | nil =>
    simp only [mergeCons]; split_ifs with hc1
    · simp [hc1]
    · simp
  | cons q Q' ih =>
    rcases q with ⟨b₂, c₂⟩
    simp only [mergeCons]
    split_ifs with h1 hc1 h2 hc2 hc
    · rw [hrec, eval_cons, eval_cons, hc1]; ring
    · rw [eval_cons, hrec]; simp only [eval_cons]; ring
    · rw [ih]; simp only [eval_cons, hc2]; ring
    · rw [eval_cons, ih]; simp only [eval_cons]; ring
    · have hb : b₁ = b₂ := by omega
      subst hb; rw [hrec]; simp only [eval_cons]
      linear_combination -(b₁ : ℤ) ^ (ℓ - 1) * hc
    · have hb : b₁ = b₂ := by omega
      subst hb; rw [eval_cons, hrec]; simp only [eval_cons]; ring

@[simp, grind =] theorem eval_merge (P Q : IntExpPoly) (ℓ : ℕ) :
    eval (merge P Q) ℓ = eval P ℓ + eval Q ℓ := by
  induction P generalizing Q with
  | nil => simp [merge]
  | cons p P' ih =>
    rcases p with ⟨b₁, c₁⟩
    exact eval_mergeCons b₁ c₁ P' ℓ ih Q

private lemma mem_mergeCons {b₁ : ℕ} {c₁ : ℤ} {P' : IntExpPoly} {recP : IntExpPoly → IntExpPoly}
    (hrec : ∀ {Q x}, x ∈ recP Q → (∃ c', (x.1, c') ∈ P') ∨ (∃ c', (x.1, c') ∈ Q))
    {Q : IntExpPoly} {x : ℕ × ℤ} (hx : x ∈ mergeCons b₁ c₁ P' recP Q) :
    (∃ c', (x.1, c') ∈ (b₁, c₁) :: P') ∨ (∃ c', (x.1, c') ∈ Q) := by
  induction Q with
  | nil =>
    simp only [mergeCons] at hx; split_ifs at hx
    · exact Or.inl ⟨x.2, List.mem_cons_of_mem _ hx⟩
    · exact Or.inl ⟨x.2, hx⟩
  | cons q Q' ih =>
    rcases q with ⟨b₂, c₂⟩
    simp only [mergeCons] at hx
    split_ifs at hx
    · exact (hrec hx).imp (fun ⟨c', h⟩ ↦ ⟨c', List.mem_cons_of_mem _ h⟩) id
    · rcases List.mem_cons.mp hx with rfl | h
      · exact Or.inl ⟨c₁, List.mem_cons_self⟩
      · exact (hrec h).imp (fun ⟨c', h'⟩ ↦ ⟨c', List.mem_cons_of_mem _ h'⟩) id
    · exact (ih hx).imp id fun ⟨c', h⟩ ↦ ⟨c', List.mem_cons_of_mem _ h⟩
    · rcases List.mem_cons.mp hx with rfl | h
      · exact Or.inr ⟨c₂, List.mem_cons_self⟩
      · exact (ih h).imp id fun ⟨c', h'⟩ ↦ ⟨c', List.mem_cons_of_mem _ h'⟩
    · exact (hrec hx).imp (fun ⟨c', h⟩ ↦ ⟨c', List.mem_cons_of_mem _ h⟩)
        fun ⟨c', h⟩ ↦ ⟨c', List.mem_cons_of_mem _ h⟩
    · rcases List.mem_cons.mp hx with rfl | h
      · exact Or.inl ⟨c₁, List.mem_cons_self⟩
      · exact (hrec h).imp (fun ⟨c', h'⟩ ↦ ⟨c', List.mem_cons_of_mem _ h'⟩)
          fun ⟨c', h'⟩ ↦ ⟨c', List.mem_cons_of_mem _ h'⟩

private lemma mem_merge {P Q : IntExpPoly} {x : ℕ × ℤ} (hx : x ∈ merge P Q) :
    (∃ c', (x.1, c') ∈ P) ∨ (∃ c', (x.1, c') ∈ Q) := by
  induction P generalizing Q x with
  | nil => rw [merge] at hx; exact Or.inr ⟨x.2, hx⟩
  | cons p P' ih =>
    rcases p with ⟨b₁, c₁⟩
    exact mem_mergeCons (fun {Q' x'} h ↦ ih h) hx

private lemma pairwise_mergeCons {b₁ : ℕ} {c₁ : ℤ} {P' : IntExpPoly}
    {recP : IntExpPoly → IntExpPoly}
    (hPhead : ∀ y ∈ P', y.1 < b₁) (hPtail : P'.Pairwise fun x y ↦ y.1 < x.1)
    (hrec : ∀ {Q : IntExpPoly}, (Q.Pairwise fun x y ↦ y.1 < x.1) →
      ((recP Q).Pairwise fun x y ↦ y.1 < x.1))
    (hrec_mem : ∀ {Q : IntExpPoly} {x : ℕ × ℤ},
      x ∈ recP Q → (∃ c', (x.1, c') ∈ P') ∨ (∃ c', (x.1, c') ∈ Q))
    {Q : IntExpPoly} (hQ : Q.Pairwise fun x y ↦ y.1 < x.1) :
    (mergeCons b₁ c₁ P' recP Q).Pairwise fun x y ↦ y.1 < x.1 := by
  induction Q with
  | nil =>
    simp only [mergeCons]; split_ifs
    · exact hPtail
    · exact List.pairwise_cons.mpr ⟨hPhead, hPtail⟩
  | cons q Q' ih =>
    rcases q with ⟨b₂, c₂⟩
    rw [List.pairwise_cons] at hQ
    simp only [mergeCons]
    split_ifs with h1 _ h2 _ _
    · exact hrec (List.pairwise_cons.mpr hQ)
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hrec (List.pairwise_cons.mpr hQ)⟩
      rcases hrec_mem hy with ⟨c', hc'⟩ | ⟨c', hc'⟩
      · exact hPhead (y.1, c') hc'
      · exact (List.mem_cons.mp hc').elim (fun e ↦ congrArg Prod.fst e ▸ h1)
          fun hm ↦ lt_trans (hQ.1 (y.1, c') hm) h1
    · exact ih hQ.2
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hQ.2⟩
      rcases mem_mergeCons hrec_mem hy with ⟨c', hc'⟩ | ⟨c', hc'⟩
      · exact (List.mem_cons.mp hc').elim (fun e ↦ congrArg Prod.fst e ▸ h2)
          fun hm ↦ lt_trans (hPhead (y.1, c') hm) h2
      · exact hQ.1 (y.1, c') hc'
    · exact hrec hQ.2
    · have hb : b₁ = b₂ := by omega
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hrec hQ.2⟩
      rcases hrec_mem hy with ⟨c', hc'⟩ | ⟨c', hc'⟩
      · exact hPhead (y.1, c') hc'
      · exact hb ▸ hQ.1 (y.1, c') hc'

/-- `IntExpPoly.merge` preserves strictly descending base order. -/
theorem pairwise_merge {P Q : IntExpPoly} (hP : P.Pairwise fun x y ↦ y.1 < x.1)
    (hQ : Q.Pairwise fun x y ↦ y.1 < x.1) : (merge P Q).Pairwise fun x y ↦ y.1 < x.1 := by
  induction P generalizing Q with
  | nil => rw [merge]; exact hQ
  | cons p P' ih =>
    rcases p with ⟨b₁, c₁⟩
    rw [List.pairwise_cons] at hP
    exact pairwise_mergeCons hP.1 hP.2 (fun {Q'} hQ' ↦ ih hP.2 hQ') (fun {Q' x'} h ↦ mem_merge h) hQ

/-- Normalized product of two `IntExpPoly` polynomials. -/
@[expose] def mul (P Q : IntExpPoly) : IntExpPoly :=
  norm (P.flatMap fun p ↦ Q.map fun q ↦ (p.1 * q.1, p.2 * q.2))
/-- Definitional unfolding of `IntExpPoly.mul`. -/
theorem mul_def (P Q : IntExpPoly) :
    mul P Q = norm (P.flatMap fun p ↦ Q.map fun q ↦ (p.1 * q.1, p.2 * q.2)) := rfl

private lemma eval_map_mul (p : ℕ × ℤ) (Q : IntExpPoly) (ℓ : ℕ) :
    eval (Q.map fun q ↦ (p.1 * q.1, p.2 * q.2)) ℓ =
      p.2 * (p.1 : ℤ) ^ (ℓ - 1) * eval Q ℓ := by
  induction Q with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, eval_cons, ih, Nat.cast_mul, mul_pow]; ring

@[simp, grind =] theorem eval_mul (P Q : IntExpPoly) (ℓ : ℕ) :
    eval (mul P Q) ℓ = eval P ℓ * eval Q ℓ := by
  rw [mul_def, eval_norm]
  induction P with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, eval_append, eval_map_mul, ih, eval_cons, add_mul]

/-- `IntExpPoly.mul` always produces a strictly descending list. -/
theorem pairwise_mul (P Q : IntExpPoly) : (mul P Q).Pairwise fun x y ↦ y.1 < x.1 :=
  pairwise_norm _

/-- Fast linear-time product `mulDesc P Q` for descending `Q` and positive bases in `P`. -/
@[expose] def mulDesc (P Q : IntExpPoly) : IntExpPoly :=
  P.foldr (fun p acc ↦ if p.2 = 0 then acc else merge (mapMul p.2 p.1 Q) acc) []

@[simp, grind =] theorem eval_mulDesc (P Q : IntExpPoly) (ℓ : ℕ) :
    eval (mulDesc P Q) ℓ = eval P ℓ * eval Q ℓ := by
  induction P with
  | nil => simp [mulDesc]
  | cons p P' ih =>
    simp only [mulDesc, List.foldr_cons, eval_cons]
    change eval (if p.2 = 0 then mulDesc P' Q else merge (mapMul p.2 p.1 Q) (mulDesc P' Q)) ℓ = _
    split_ifs with hc
    · rw [ih, hc]; ring
    · rw [eval_merge, eval_mapMul, ih]; ring

/-- Fast product `mulDesc P Q` preserves strictly descending base order when `P` has bases `≥ 1`
and `Q` is strictly descending. -/
theorem pairwise_mulDesc {P Q : IntExpPoly} (hP : ∀ p ∈ P, 1 ≤ p.1)
    (hQ : Q.Pairwise fun x y ↦ y.1 < x.1) : (mulDesc P Q).Pairwise fun x y ↦ y.1 < x.1 := by
  induction P with
  | nil => exact List.Pairwise.nil
  | cons p P' ih =>
    simp only [mulDesc, List.foldr_cons]
    have ih' := ih fun x hx ↦ hP x (List.mem_cons_of_mem _ hx)
    change (if p.2 = 0 then mulDesc P' Q else merge (mapMul p.2 p.1 Q) (mulDesc P' Q)).Pairwise _
    split_ifs
    · exact ih'
    · exact pairwise_merge (pairwise_mapMul p.2 (hP p List.mem_cons_self) hQ) ih'

/-- Canonical invariant: strictly descending bases and nonzero coefficients. -/
@[expose] def Canonical (P : IntExpPoly) : Prop :=
  (P.Pairwise fun x y ↦ y.1 < x.1) ∧ ∀ bc ∈ P, bc.2 ≠ 0

private lemma canonical_nil : Canonical [] := ⟨List.Pairwise.nil, fun _ h ↦ by cases h⟩

private lemma nonzero_mergeCons {b₁ : ℕ} {c₁ : ℤ} {P' : IntExpPoly}
    {recP : IntExpPoly → IntExpPoly}
    (hP' : ∀ x ∈ P', x.2 ≠ 0) (hrec : ∀ Q, (∀ y ∈ Q, y.2 ≠ 0) → ∀ x ∈ recP Q, x.2 ≠ 0)
    {Q : IntExpPoly} (hQ : ∀ y ∈ Q, y.2 ≠ 0) :
    ∀ x ∈ mergeCons b₁ c₁ P' recP Q, x.2 ≠ 0 := by
  induction Q with
  | nil =>
    intro x hx; simp only [mergeCons] at hx; split_ifs at hx
    · exact hP' x hx
    · exact (List.mem_cons.mp hx).elim (fun e hc ↦ by simp_all) (hP' x)
  | cons q Q' ih =>
    rcases q with ⟨b₂, c₂⟩
    have hQ' : ∀ y ∈ Q', y.2 ≠ 0 := fun y hy ↦ hQ y (List.mem_cons_of_mem _ hy)
    intro x hx; simp only [mergeCons] at hx; split_ifs at hx with _ hc1 _ hc2 hc
    · exact hrec ((b₂, c₂) :: Q') hQ x hx
    · exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hc1) (hrec ((b₂, c₂) :: Q') hQ x)
    · exact ih hQ' x hx
    · exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hc2) (ih hQ' x)
    · exact hrec Q' hQ' x hx
    · exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hc) (hrec Q' hQ' x)

/-- `IntExpPoly.merge` preserves nonzero coefficients. -/
theorem nonzero_merge {P Q : IntExpPoly} (hP : ∀ x ∈ P, x.2 ≠ 0) (hQ : ∀ y ∈ Q, y.2 ≠ 0) :
    ∀ x ∈ merge P Q, x.2 ≠ 0 := by
  induction P generalizing Q with
  | nil => simpa [merge] using hQ
  | cons p P' ih =>
    rcases p with ⟨b₁, c₁⟩
    exact nonzero_mergeCons (fun x hx ↦ hP x (List.mem_cons_of_mem _ hx))
      (fun Q' hQ' x hx ↦ ih (fun x hx' ↦ hP x (List.mem_cons_of_mem _ hx')) hQ' x hx) hQ

/-- `IntExpPoly.merge` preserves `Canonical`. -/
theorem canonical_merge {P Q : IntExpPoly} (hP : Canonical P) (hQ : Canonical Q) :
    Canonical (merge P Q) :=
  ⟨pairwise_merge hP.1 hQ.1, nonzero_merge hP.2 hQ.2⟩

/-- `IntExpPoly.scale` preserves `Canonical`. -/
theorem canonical_scale (s : ℤ) {P : IntExpPoly} (hP : Canonical P) : Canonical (scale s P) := by
  refine ⟨pairwise_scale s hP.1, fun bc hbc ↦ ?_⟩
  rw [scale_def] at hbc; split_ifs at hbc with hs
  · cases hbc
  · rw [mapMul, List.mem_map] at hbc
    obtain ⟨q, hq, rfl⟩ := hbc
    exact mul_ne_zero hs (hP.2 q hq)

/-- `IntExpPoly.mulDesc` preserves `Canonical` when `P` has bases `≥ 1` and `Q` is `Canonical`. -/
theorem canonical_mulDesc {P Q : IntExpPoly} (hP : ∀ p ∈ P, 1 ≤ p.1) (hQ : Canonical Q) :
    Canonical (mulDesc P Q) := by
  refine ⟨pairwise_mulDesc hP hQ.1, ?_⟩
  induction P with
  | nil => simp [mulDesc]
  | cons p P' ih =>
    have ih' := ih (fun x hx ↦ hP x (List.mem_cons_of_mem _ hx))
    simp only [mulDesc, List.foldr_cons]
    change ∀ x ∈ (if p.2 = 0 then mulDesc P' Q else merge (mapMul p.2 p.1 Q) (mulDesc P' Q)),
      x.2 ≠ 0
    split_ifs with hp
    · exact ih'
    · refine nonzero_merge (fun x hx ↦ ?_) ih'
      rw [mapMul, List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact mul_ne_zero hp (hQ.2 q hq)

/-- Coefficient lookup at base `b` in an `IntExpPoly`. -/
@[expose] def coeffAt (b : ℕ) : IntExpPoly → ℤ
  | [] => 0
  | (b', c') :: P' => if b' = b then c' else coeffAt b P'

private lemma coeffAt_eq_zero_of_lt {b : ℕ} {P : IntExpPoly} (hP : ∀ x ∈ P, x.1 < b) :
    coeffAt b P = 0 := by
  induction P with
  | nil => rfl
  | cons p P' ih =>
    rcases p with ⟨b', c'⟩
    have hb : b' < b := hP _ List.mem_cons_self
    rw [coeffAt, ite_eq_right_iff.mpr (fun he ↦ absurd he hb.ne)]
    exact ih fun x hx ↦ hP x (List.mem_cons_of_mem _ hx)

private lemma coeffAt_mergeCons {b₁ : ℕ} {c₁ : ℤ} {P' : IntExpPoly}
    {recP : IntExpPoly → IntExpPoly}
    (hPhead : ∀ x ∈ P', x.1 < b₁)
    (hrec : ∀ Q, Q.Pairwise (fun x y ↦ y.1 < x.1) →
      ∀ b, coeffAt b (recP Q) = coeffAt b P' + coeffAt b Q)
    {Q : IntExpPoly} (hQ : Q.Pairwise fun x y ↦ y.1 < x.1) (b : ℕ) :
    coeffAt b (mergeCons b₁ c₁ P' recP Q) = coeffAt b ((b₁, c₁) :: P') + coeffAt b Q := by
  induction Q with
  | nil =>
    simp only [mergeCons]; split_ifs with hc1
    · by_cases hbb : b₁ = b
      · subst hbb; simp [coeffAt, hc1, coeffAt_eq_zero_of_lt hPhead]
      · simp [coeffAt, hbb]
    · simp [coeffAt]
  | cons q Q' ih =>
    rcases q with ⟨b₂, c₂⟩
    rw [List.pairwise_cons] at hQ
    simp only [mergeCons]
    split_ifs with h1 hc1 h2 hc2 hc
    · rw [hrec _ (List.pairwise_cons.mpr hQ) b]
      by_cases hbb : b₁ = b
      · subst hbb; simp [coeffAt, hc1, coeffAt_eq_zero_of_lt hPhead]
      · simp [coeffAt, hbb]
    · by_cases hbb : b₁ = b
      · subst hbb
        have hQ0 : coeffAt b₁ ((b₂, c₂) :: Q') = 0 := coeffAt_eq_zero_of_lt fun y hy ↦
          (List.mem_cons.mp hy).elim (fun e ↦ e ▸ h1) fun hm ↦ lt_trans (hQ.1 y hm) h1
        rw [hQ0]; simp [coeffAt]
      · simp [coeffAt, hbb, hrec _ (List.pairwise_cons.mpr hQ) b]
    · rw [ih hQ.2]
      by_cases hbb : b₂ = b
      · subst hbb; simp [coeffAt, hc2, coeffAt_eq_zero_of_lt hQ.1]
      · simp [coeffAt, hbb]
    · by_cases hbb : b₂ = b
      · subst hbb
        have hP0 : coeffAt b₂ ((b₁, c₁) :: P') = 0 := coeffAt_eq_zero_of_lt fun x hx ↦
          (List.mem_cons.mp hx).elim (fun e ↦ e ▸ h2) fun hm ↦ lt_trans (hPhead x hm) h2
        rw [hP0]; simp [coeffAt]
      · simp [coeffAt, hbb, ih hQ.2]
    · have hb : b₁ = b₂ := by omega
      subst hb; rw [hrec _ hQ.2 b]
      by_cases hbb : b₁ = b
      · subst hbb
        simp only [coeffAt, ↓reduceIte, coeffAt_eq_zero_of_lt hPhead,
          coeffAt_eq_zero_of_lt hQ.1]
        exact hc.symm
      · simp [coeffAt, hbb]
    · have hb : b₁ = b₂ := by omega
      subst hb
      by_cases hbb : b₁ = b
      · subst hbb; simp [coeffAt]
      · simp [coeffAt, hbb, hrec _ hQ.2 b]

private lemma coeffAt_merge {P Q : IntExpPoly} (hP : P.Pairwise fun x y ↦ y.1 < x.1)
    (hQ : Q.Pairwise fun x y ↦ y.1 < x.1) (b : ℕ) :
    coeffAt b (merge P Q) = coeffAt b P + coeffAt b Q := by
  induction P generalizing Q b with
  | nil => simp [merge, coeffAt]
  | cons p P' ih =>
    rcases p with ⟨b₁, c₁⟩
    rw [List.pairwise_cons] at hP
    exact coeffAt_mergeCons hP.1 (fun Q' hQ' b' ↦ ih hP.2 hQ' b') hQ b

private lemma eq_of_forall_coeffAt_eq {P Q : IntExpPoly} (hP : Canonical P) (hQ : Canonical Q)
    (heq : ∀ b, coeffAt b P = coeffAt b Q) : P = Q := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => rfl
    | cons q Q' =>
      exfalso; rcases q with ⟨b₂, c₂⟩
      have h := heq b₂
      simp only [coeffAt, ite_true] at h
      exact hQ.2 (b₂, c₂) List.mem_cons_self h.symm
  | cons p P' ih =>
    cases Q with
    | nil =>
      exfalso; rcases p with ⟨b₁, c₁⟩
      have h := heq b₁
      simp only [coeffAt, ite_true] at h
      exact hP.2 (b₁, c₁) List.mem_cons_self h
    | cons q Q' =>
      rcases p with ⟨b₁, c₁⟩; rcases q with ⟨b₂, c₂⟩
      have hPpw := List.pairwise_cons.mp hP.1
      have hQpw := List.pairwise_cons.mp hQ.1
      by_cases h1 : b₂ < b₁
      · exfalso
        have h := heq b₁
        rw [coeffAt, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), coeffAt_eq_zero_of_lt
          fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ h1)
            fun hm ↦ lt_trans (hQpw.1 y hm) h1] at h
        exact hP.2 (b₁, c₁) List.mem_cons_self h
      · by_cases h2 : b₁ < b₂
        · exfalso
          have h := heq b₂
          rw [coeffAt_eq_zero_of_lt fun x hx ↦
            (List.mem_cons.mp hx).elim (fun e ↦ e ▸ h2) fun hm ↦ lt_trans (hPpw.1 x hm) h2,
            coeffAt, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)] at h
          exact hQ.2 (b₂, c₂) List.mem_cons_self h.symm
        · have hb : b₁ = b₂ := by omega
          subst hb
          have hc : c₁ = c₂ := by have h := heq b₁; simpa [coeffAt] using h
          subst hc
          congr 1
          refine ih ⟨hPpw.2, fun x hx ↦ hP.2 x (List.mem_cons_of_mem _ hx)⟩
            ⟨hQpw.2, fun y hy ↦ hQ.2 y (List.mem_cons_of_mem _ hy)⟩ fun b ↦ ?_
          by_cases hbb : b₁ = b
          · subst hbb
            rw [coeffAt_eq_zero_of_lt hPpw.1, coeffAt_eq_zero_of_lt hQpw.1]
          · have h := heq b; simpa [coeffAt, hbb] using h

private lemma merge_assoc {A B C : IntExpPoly} (hA : Canonical A) (hB : Canonical B)
    (hC : Canonical C) : merge (merge A B) C = merge A (merge B C) := by
  refine eq_of_forall_coeffAt_eq (canonical_merge (canonical_merge hA hB) hC)
    (canonical_merge hA (canonical_merge hB hC)) fun b ↦ ?_
  rw [coeffAt_merge (pairwise_merge hA.1 hB.1) hC.1, coeffAt_merge hA.1 hB.1,
    coeffAt_merge hA.1 (pairwise_merge hB.1 hC.1), coeffAt_merge hB.1 hC.1, add_assoc]

/-- Pairwise balanced merge pass over a list of `IntExpPoly` polynomials. -/
@[expose] def mergePairs : List IntExpPoly → List IntExpPoly
  | [] => []
  | [x] => [x]
  | x :: y :: rest => merge x y :: mergePairs rest

/-- Fuel-bounded binary-tree merge of a list of `IntExpPoly` polynomials. -/
@[expose] def mergeTree : ℕ → List IntExpPoly → IntExpPoly
  | 0, ps => ps.foldr merge []
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, ps => mergeTree fuel (mergePairs ps)

private lemma merge_nil_right {P : IntExpPoly} (hP : Canonical P) : merge P [] = P :=
  eq_of_forall_coeffAt_eq (canonical_merge hP canonical_nil) hP fun b ↦ by
    rw [coeffAt_merge hP.1 List.Pairwise.nil, coeffAt, add_zero]

private lemma canonical_foldr_merge :
    ∀ {L : List IntExpPoly}, (∀ P ∈ L, Canonical P) → Canonical (L.foldr merge [])
  | [], _ => canonical_nil
  | a :: _, h =>
    canonical_merge (h a List.mem_cons_self)
      (canonical_foldr_merge fun P hP ↦ h P (List.mem_cons_of_mem _ hP))

private lemma mergePairs_spec : ∀ (ps : List IntExpPoly), (∀ P ∈ ps, Canonical P) →
    (∀ P ∈ mergePairs ps, Canonical P) ∧
      (mergePairs ps).foldr merge [] = ps.foldr merge []
  | [], hps => ⟨hps, rfl⟩
  | [x], hps => ⟨hps, rfl⟩
  | x :: y :: rest, hps => by
    have hx := hps x List.mem_cons_self
    have hy := hps y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : ∀ P ∈ rest, Canonical P :=
      fun P hP ↦ hps P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP))
    obtain ⟨hcan, hfold⟩ := mergePairs_spec rest hrest
    refine ⟨fun P hP ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hP with rfl | hm
      · exact canonical_merge hx hy
      · exact hcan P hm
    · simp only [mergePairs, List.foldr_cons, hfold]
      exact merge_assoc hx hy (canonical_foldr_merge hrest)

/-- Equivalence of `mergeTree fuel ps` with `ps.foldr merge []` when every element of `ps` is
`Canonical`. -/
theorem mergeTree_eq_foldr_merge :
    ∀ (fuel : ℕ) (ps : List IntExpPoly), (∀ P ∈ ps, Canonical P) →
      mergeTree fuel ps = ps.foldr merge []
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, [x], hps => by
    simp only [mergeTree, List.foldr_cons, List.foldr_nil]
    exact (merge_nil_right (hps x List.mem_cons_self)).symm
  | fuel + 1, x :: y :: rest, hps => by
    obtain ⟨hcan, hfold⟩ := mergePairs_spec (x :: y :: rest) hps
    rw [show mergeTree (fuel + 1) (x :: y :: rest) = mergeTree fuel (mergePairs (x :: y :: rest))
        from rfl,
      mergeTree_eq_foldr_merge fuel (mergePairs (x :: y :: rest)) hcan, hfold]

/-- Difference `P - Q` of two `IntExpPoly` polynomials. -/
@[expose] def sub (P Q : IntExpPoly) : IntExpPoly := add P (scale (-1) Q)
/-- Definitional unfolding of `IntExpPoly.sub`. -/
theorem sub_def (P Q : IntExpPoly) : sub P Q = add P (scale (-1) Q) := rfl

@[simp, grind =] theorem eval_sub (P Q : IntExpPoly) (ℓ : ℕ) :
    eval (sub P Q) ℓ = eval P ℓ - eval Q ℓ := by rw [sub_def, eval_add, eval_scale]; ring

/-- Single-pass sum of strictly negative coefficients in an `IntExpPoly`. -/
@[expose] def negCoeffSum : IntExpPoly → ℤ
  | [] => 0
  | bc :: R => if bc.2 < 0 then bc.2 + negCoeffSum R else negCoeffSum R

/-- Single-pass sum of strictly positive coefficients in an `IntExpPoly`. -/
@[expose] def posCoeffSum : IntExpPoly → ℤ
  | [] => 0
  | bc :: R => if 0 < bc.2 then bc.2 + posCoeffSum R else posCoeffSum R

/-- Lower base-compression: keeps the first `k` pairs and lumps negative tail coeffs at `B₀`. -/
@[expose] def compressLo (k : ℕ) (P : IntExpPoly) : IntExpPoly :=
  match P.drop k with
  | [] => P.take k
  | (B₀, _) :: _ =>
    let negSum := negCoeffSum (P.drop k)
    P.take k ++ if negSum = 0 then [] else [(B₀, negSum)]
/-- Definitional unfolding of `IntExpPoly.compressLo`. -/
theorem compressLo_def (k : ℕ) (P : IntExpPoly) :
    compressLo k P = match P.drop k with
      | [] => P.take k
      | (B₀, _) :: _ =>
        let negSum := negCoeffSum (P.drop k)
        P.take k ++ if negSum = 0 then [] else [(B₀, negSum)] := rfl

/-- Upper base-compression: keeps the first `k` pairs and lumps positive tail coeffs at `B₀`. -/
@[expose] def compressHi (k : ℕ) (P : IntExpPoly) : IntExpPoly :=
  match P.drop k with
  | [] => P.take k
  | (B₀, _) :: _ =>
    let posSum := posCoeffSum (P.drop k)
    P.take k ++ if posSum = 0 then [] else [(B₀, posSum)]
/-- Definitional unfolding of `IntExpPoly.compressHi`. -/
theorem compressHi_def (k : ℕ) (P : IntExpPoly) :
    compressHi k P = match P.drop k with
      | [] => P.take k
      | (B₀, _) :: _ =>
        let posSum := posCoeffSum (P.drop k)
        P.take k ++ if posSum = 0 then [] else [(B₀, posSum)] := rfl

private lemma negCoeffSum_le_eval {R : IntExpPoly} {B₀ : ℕ} (hR : ∀ bc ∈ R, bc.1 ≤ B₀) (ℓ : ℕ) :
    negCoeffSum R * (B₀ : ℤ) ^ (ℓ - 1) ≤ eval R ℓ := by
  induction R with
  | nil => simp [negCoeffSum]
  | cons bc R' ih =>
    rcases bc with ⟨b, c⟩
    have hpow : (b : ℤ) ^ (ℓ - 1) ≤ (B₀ : ℤ) ^ (ℓ - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg b) (Nat.cast_le.mpr (hR _ List.mem_cons_self)) (ℓ - 1)
    have hih := ih fun x hx ↦ hR x (List.mem_cons_of_mem _ hx)
    simp only [negCoeffSum, eval_cons]; split_ifs with hc
    · rw [add_mul]
      have := mul_le_mul_of_nonpos_left hpow hc.le; linarith
    · have hc0 : 0 ≤ c := not_lt.mp hc
      have := mul_nonneg hc0 (pow_nonneg (Nat.cast_nonneg b) (ℓ - 1)); linarith

private lemma eval_le_posCoeffSum {R : IntExpPoly} {B₀ : ℕ} (hR : ∀ bc ∈ R, bc.1 ≤ B₀) (ℓ : ℕ) :
    eval R ℓ ≤ posCoeffSum R * (B₀ : ℤ) ^ (ℓ - 1) := by
  induction R with
  | nil => simp [posCoeffSum]
  | cons bc R' ih =>
    rcases bc with ⟨b, c⟩
    have hpow : (b : ℤ) ^ (ℓ - 1) ≤ (B₀ : ℤ) ^ (ℓ - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg b) (Nat.cast_le.mpr (hR _ List.mem_cons_self)) (ℓ - 1)
    have hih := ih fun x hx ↦ hR x (List.mem_cons_of_mem _ hx)
    simp only [posCoeffSum, eval_cons]; split_ifs with hc
    · rw [add_mul]
      have := mul_le_mul_of_nonneg_left hpow hc.le; linarith
    · have hc0 : c ≤ 0 := not_lt.mp hc
      have := mul_nonpos_of_nonpos_of_nonneg hc0 (pow_nonneg (Nat.cast_nonneg b) (ℓ - 1)); linarith

/-- Lower-bound soundness of `IntExpPoly.compressLo` on descending polynomials. -/
theorem eval_compressLo_le (k : ℕ) {P : IntExpPoly} (hP : P.Pairwise fun x y ↦ y.1 < x.1)
    (ℓ : ℕ) : eval (compressLo k P) ℓ ≤ eval P ℓ := by
  conv_rhs => rw [← List.take_append_drop k P, eval_append]
  rw [compressLo_def]; have hdrop := hP.sublist (List.drop_sublist k P)
  rcases hR : P.drop k with _ | ⟨⟨B₀, c₀⟩, R'⟩; · simp
  rw [hR, List.pairwise_cons] at hdrop
  have htail := negCoeffSum_le_eval (B₀ := B₀) (R := (B₀, c₀) :: R')
    (fun bc hbc ↦ (List.mem_cons.mp hbc).elim (fun e ↦ e ▸ le_rfl)
      fun hm ↦ le_of_lt (hdrop.1 bc hm)) ℓ
  rw [eval_append]
  set s := negCoeffSum ((B₀, c₀) :: R')
  have hterm : eval (if s = 0 then [] else [(B₀, s)]) ℓ = s * (B₀ : ℤ) ^ (ℓ - 1) := by
    split_ifs with hs <;> simp [hs]
  rw [hterm]; linarith

/-- Upper-bound soundness of `IntExpPoly.compressHi` on descending polynomials. -/
theorem le_eval_compressHi (k : ℕ) {P : IntExpPoly} (hP : P.Pairwise fun x y ↦ y.1 < x.1)
    (ℓ : ℕ) : eval P ℓ ≤ eval (compressHi k P) ℓ := by
  conv_lhs => rw [← List.take_append_drop k P, eval_append]
  rw [compressHi_def]; have hdrop := hP.sublist (List.drop_sublist k P)
  rcases hR : P.drop k with _ | ⟨⟨B₀, c₀⟩, R'⟩; · simp
  rw [hR, List.pairwise_cons] at hdrop
  have htail := eval_le_posCoeffSum (B₀ := B₀) (R := (B₀, c₀) :: R')
    (fun bc hbc ↦ (List.mem_cons.mp hbc).elim (fun e ↦ e ▸ le_rfl)
      fun hm ↦ le_of_lt (hdrop.1 bc hm)) ℓ
  rw [eval_append]
  set s := posCoeffSum ((B₀, c₀) :: R')
  have hterm : eval (if s = 0 then [] else [(B₀, s)]) ℓ = s * (B₀ : ℤ) ^ (ℓ - 1) := by
    split_ifs with hs <;> simp [hs]
  rw [hterm]; linarith

private lemma pairwise_take_append_tail {k : ℕ} {P : IntExpPoly}
    (hP : P.Pairwise fun x y ↦ y.1 < x.1) {B₀ : ℕ} {c₀ : ℤ} {R' : IntExpPoly}
    (hdrop : P.drop k = (B₀, c₀) :: R') (s : ℤ) :
    (P.take k ++ if s = 0 then [] else [(B₀, s)]).Pairwise fun x y ↦ y.1 < x.1 := by
  have hsplit : (P.take k ++ (B₀, c₀) :: R').Pairwise fun x y ↦ y.1 < x.1 := by
    rwa [← hdrop, List.take_append_drop]
  split_ifs
  · simpa using hP.sublist (List.take_sublist k P)
  · rw [List.pairwise_append]
    refine ⟨hP.sublist (List.take_sublist k P), by simp, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact (List.pairwise_append.mp hsplit).2.2 a ha (B₀, c₀) List.mem_cons_self

/-- `IntExpPoly.compressLo` preserves strictly descending base order. -/
theorem pairwise_compressLo (k : ℕ) {P : IntExpPoly} (hP : P.Pairwise fun x y ↦ y.1 < x.1) :
    (compressLo k P).Pairwise fun x y ↦ y.1 < x.1 := by
  rw [compressLo_def]
  rcases hR : P.drop k with _ | ⟨⟨B₀, c₀⟩, R'⟩
  · exact hP.sublist (List.take_sublist k P)
  · exact pairwise_take_append_tail hP hR (negCoeffSum ((B₀, c₀) :: R'))

/-- `IntExpPoly.compressHi` preserves strictly descending base order. -/
theorem pairwise_compressHi (k : ℕ) {P : IntExpPoly} (hP : P.Pairwise fun x y ↦ y.1 < x.1) :
    (compressHi k P).Pairwise fun x y ↦ y.1 < x.1 := by
  rw [compressHi_def]
  rcases hR : P.drop k with _ | ⟨⟨B₀, c₀⟩, R'⟩
  · exact hP.sublist (List.take_sublist k P)
  · exact pairwise_take_append_tail hP hR (posCoeffSum ((B₀, c₀) :: R'))

/-- Strictly positive terms of an `IntExpPoly`. -/
@[expose] def posTerms : IntExpPoly → IntExpPoly
  | [] => []
  | bc :: P' => if 0 < bc.2 then bc :: posTerms P' else posTerms P'

/-- Negated strictly negative terms `(b, -c)` of an `IntExpPoly`, all with positive coeffs. -/
@[expose] def negAbsTerms : IntExpPoly → IntExpPoly
  | [] => []
  | bc :: P' => if bc.2 < 0 then (bc.1, -bc.2) :: negAbsTerms P' else negAbsTerms P'

/-- Decomposition `eval P ℓ = eval (posTerms P) ℓ - eval (negAbsTerms P) ℓ`. -/
theorem eval_posTerms_sub_negAbsTerms (P : IntExpPoly) (ℓ : ℕ) :
    eval (posTerms P) ℓ - eval (negAbsTerms P) ℓ = eval P ℓ := by
  induction P with
  | nil => simp [posTerms, negAbsTerms]
  | cons bc P' ih =>
    rcases bc with ⟨b, c⟩
    simp only [posTerms, negAbsTerms, eval_cons]
    split_ifs with h1 h2
    · omega
    · simp only [eval_cons]; linarith
    · simp only [eval_cons]; linarith
    · have : c = 0 := by omega
      subst this; simp [ih]

/-- Nonnegativity of `eval P ℓ` whenever every coefficient of `P` is nonnegative. -/
theorem eval_nonneg_of_forall_nonneg {P : IntExpPoly} (hP : ∀ bc ∈ P, 0 ≤ bc.2) (ℓ : ℕ) :
    0 ≤ eval P ℓ := by
  induction P with
  | nil => simp
  | cons bc P' ih =>
    rw [eval_cons]
    exact add_nonneg (mul_nonneg (hP bc List.mem_cons_self)
      (pow_nonneg (Nat.cast_nonneg bc.1) (ℓ - 1)))
      (ih fun x hx ↦ hP x (List.mem_cons_of_mem _ hx))

/-- Every term in `posTerms P` has positive coefficient. -/
theorem posTerms_coeff_nonneg (P : IntExpPoly) : ∀ bc ∈ posTerms P, 0 ≤ bc.2 := by
  intro bc hbc; induction P with
  | nil => cases hbc
  | cons p P' ih =>
    simp only [posTerms] at hbc; split_ifs at hbc with h
    · exact (List.mem_cons.mp hbc).elim (fun e ↦ e ▸ h.le) ih
    · exact ih hbc

/-- Every term in `negAbsTerms P` has positive coefficient. -/
theorem negAbsTerms_coeff_nonneg (P : IntExpPoly) : ∀ bc ∈ negAbsTerms P, 0 ≤ bc.2 := by
  intro bc hbc; induction P with
  | nil => cases hbc
  | cons p P' ih =>
    simp only [negAbsTerms] at hbc; split_ifs at hbc with h
    · exact (List.mem_cons.mp hbc).elim (fun e ↦ by rw [e]; dsimp; omega) ih
    · exact ih hbc

/-- Positive base preservation for `posTerms`. -/
theorem pos_bases_posTerms {P : IntExpPoly} (hP : ∀ bc ∈ P, 1 ≤ bc.1) :
    ∀ bc ∈ posTerms P, 1 ≤ bc.1 := by
  intro bc hbc; induction P with
  | nil => cases hbc
  | cons p P' ih =>
    simp only [posTerms] at hbc; split_ifs at hbc
    · exact (List.mem_cons.mp hbc).elim (fun e ↦ e ▸ hP p List.mem_cons_self)
        (ih fun x hx ↦ hP x (List.mem_cons_of_mem _ hx))
    · exact ih (fun x hx ↦ hP x (List.mem_cons_of_mem _ hx)) hbc

/-- Positive base preservation for `negAbsTerms`. -/
theorem pos_bases_negAbsTerms {P : IntExpPoly} (hP : ∀ bc ∈ P, 1 ≤ bc.1) :
    ∀ bc ∈ negAbsTerms P, 1 ≤ bc.1 := by
  intro bc hbc; induction P with
  | nil => cases hbc
  | cons p P' ih =>
    simp only [negAbsTerms] at hbc; split_ifs at hbc
    · exact (List.mem_cons.mp hbc).elim (fun e ↦ by rw [e]; exact hP p List.mem_cons_self)
        (ih fun x hx ↦ hP x (List.mem_cons_of_mem _ hx))
    · exact ih (fun x hx ↦ hP x (List.mem_cons_of_mem _ hx)) hbc

/-- Maximum base in `P` having a strictly negative coefficient (`0` if none). -/
@[expose] def maxNegBase : IntExpPoly → ℕ
  | [] => 0
  | bc :: P' => if bc.2 < 0 then max bc.1 (maxNegBase P') else maxNegBase P'
/-- Definitional unfolding of `IntExpPoly.maxNegBase`. -/
theorem maxNegBase_def (P : IntExpPoly) :
    maxNegBase P = match P with
      | [] => 0
      | bc :: P' => if bc.2 < 0 then max bc.1 (maxNegBase P') else maxNegBase P' := by
  cases P <;> rfl

private lemma le_maxNegBase_of_neg {P : IntExpPoly} {bc : ℕ × ℤ} (hmem : bc ∈ P) (hneg : bc.2 < 0) :
    bc.1 ≤ maxNegBase P := by
  induction P with
  | nil => cases hmem
  | cons p P' ih =>
    rw [maxNegBase]
    rcases List.mem_cons.mp hmem with rfl | hP'
    · simp [hneg]
    · split_ifs
      · exact le_trans (ih hP') (Nat.le_max_right _ _)
      · exact ih hP'

/-- Single-pass sum of dominating positive terms `bc.2 * bc.1 ^ (ℓ₀ - 1)` with `B₀ < bc.1`. -/
@[expose] def posDomSum (B₀ ℓ₀ : ℕ) : IntExpPoly → ℤ
  | [] => 0
  | bc :: P' =>
    (if B₀ < bc.1 ∧ 0 < bc.2 then bc.2 * ((bc.1 ^ (ℓ₀ - 1) : ℕ) : ℤ) else 0) +
      posDomSum B₀ ℓ₀ P'

/-- Single-pass sum of negated negative terms `(-bc.2) * bc.1 ^ (ℓ₀ - 1)`. -/
@[expose] def negTotSum (ℓ₀ : ℕ) : IntExpPoly → ℤ
  | [] => 0
  | bc :: P' =>
    (if bc.2 < 0 then (-bc.2) * ((bc.1 ^ (ℓ₀ - 1) : ℕ) : ℤ) else 0) + negTotSum ℓ₀ P'

/-- Decidable monotone dominance test at threshold `ℓ₀` using single-pass structural recursions. -/
@[expose] def dominatesFrom (P : IntExpPoly) (ℓ₀ : ℕ) : Bool :=
  decide (1 ≤ ℓ₀) && P.all (fun bc ↦ decide (1 ≤ bc.1)) &&
    decide (negTotSum ℓ₀ P < posDomSum (maxNegBase P) ℓ₀ P)
/-- Definitional unfolding of `IntExpPoly.dominatesFrom`. -/
theorem dominatesFrom_def (P : IntExpPoly) (ℓ₀ : ℕ) :
    dominatesFrom P ℓ₀ =
      (decide (1 ≤ ℓ₀) && P.all (fun bc ↦ decide (1 ≤ bc.1)) &&
        decide (negTotSum ℓ₀ P < posDomSum (maxNegBase P) ℓ₀ P)) := rfl

private lemma posDomSum_sub_negTotSum_le_eval (P : IntExpPoly) (B₀ ℓ : ℕ) :
    posDomSum B₀ ℓ P - negTotSum ℓ P ≤ eval P ℓ := by
  induction P with
  | nil => simp [posDomSum, negTotSum]
  | cons bc P' ih =>
    rcases bc with ⟨b, c⟩
    simp only [posDomSum, negTotSum, eval_cons, Nat.cast_pow]
    split_ifs with h1 h2 h2'
    · omega
    · linarith
    · linarith
    · have hc0 : 0 ≤ c := not_lt.mp h2'
      have := mul_nonneg hc0 (pow_nonneg (Nat.cast_nonneg b) (ℓ - 1)); linarith

private lemma posDomSum_mono_scale {P : IntExpPoly} {B₀ ℓ₀ ℓ : ℕ} (M : ℤ) (k : ℕ)
    (hb : ∀ bc ∈ P, 1 ≤ bc.1)
    (hcmp : ∀ bc ∈ P, B₀ < bc.1 → 0 < bc.2 → M ^ k ≤ (bc.1 : ℤ) ^ k) (hℓ : ℓ - 1 = (ℓ₀ - 1) + k) :
    M ^ k * posDomSum B₀ ℓ₀ P ≤ posDomSum B₀ ℓ P := by
  induction P with
  | nil => simp [posDomSum]
  | cons bc P' ih =>
    rcases bc with ⟨b, c⟩
    have ih' := ih (fun x hx ↦ hb x (List.mem_cons_of_mem _ hx))
      (fun x hx h1 h2 ↦ hcmp x (List.mem_cons_of_mem _ hx) h1 h2)
    simp only [posDomSum, Nat.cast_pow, mul_add]
    split_ifs with h
    · have hle := hcmp (b, c) List.mem_cons_self h.1 h.2
      have hfac : (0 : ℤ) ≤ c * (b : ℤ) ^ (ℓ₀ - 1) :=
        mul_nonneg h.2.le (pow_nonneg (Nat.cast_nonneg b) _)
      have hpow : (b : ℤ) ^ (ℓ - 1) = (b : ℤ) ^ (ℓ₀ - 1) * (b : ℤ) ^ k := by
        rw [hℓ, pow_add]
      have hmul : M ^ k * (c * (b : ℤ) ^ (ℓ₀ - 1)) ≤ c * (b : ℤ) ^ (ℓ - 1) := by
        rw [hpow, show c * ((b : ℤ) ^ (ℓ₀ - 1) * (b : ℤ) ^ k) =
          (b : ℤ) ^ k * (c * (b : ℤ) ^ (ℓ₀ - 1)) by ring]
        exact mul_le_mul_of_nonneg_right hle hfac
      linarith
    · simp only [mul_zero, zero_add]; exact ih'

private lemma negTotSum_mono_scale {P : IntExpPoly} {ℓ₀ ℓ : ℕ} (M : ℤ) (k : ℕ)
    (hcmp : ∀ bc ∈ P, bc.2 < 0 → (bc.1 : ℤ) ^ k ≤ M ^ k) (hℓ : ℓ - 1 = (ℓ₀ - 1) + k) :
    negTotSum ℓ P ≤ M ^ k * negTotSum ℓ₀ P := by
  induction P with
  | nil => simp [negTotSum]
  | cons bc P' ih =>
    rcases bc with ⟨b, c⟩
    have ih' := ih fun x hx hc ↦ hcmp x (List.mem_cons_of_mem _ hx) hc
    simp only [negTotSum, Nat.cast_pow, mul_add]
    split_ifs with h
    · have hle := hcmp (b, c) List.mem_cons_self h
      have hfac : (0 : ℤ) ≤ (-c) * (b : ℤ) ^ (ℓ₀ - 1) :=
        mul_nonneg (by omega) (pow_nonneg (Nat.cast_nonneg b) _)
      have hpow : (b : ℤ) ^ (ℓ - 1) = (b : ℤ) ^ (ℓ₀ - 1) * (b : ℤ) ^ k := by
        rw [hℓ, pow_add]
      have hmul : (-c) * (b : ℤ) ^ (ℓ - 1) ≤ M ^ k * ((-c) * (b : ℤ) ^ (ℓ₀ - 1)) := by
        rw [hpow, show (-c) * ((b : ℤ) ^ (ℓ₀ - 1) * (b : ℤ) ^ k) =
          (b : ℤ) ^ k * ((-c) * (b : ℤ) ^ (ℓ₀ - 1)) by ring]
        exact mul_le_mul_of_nonneg_right hle hfac
      linarith
    · simp only [mul_zero, zero_add]; exact ih'

/-- Mathematical soundness of the monotone dominance criterion for every `ℓ ≥ ℓ₀`. -/
theorem eval_pos_of_posDom_gt_negTot {P : IntExpPoly} {ℓ₀ ℓ : ℕ} (hℓ₀ : 1 ≤ ℓ₀)
    (hb : ∀ bc ∈ P, 1 ≤ bc.1)
    (hgt : negTotSum ℓ₀ P < posDomSum (maxNegBase P) ℓ₀ P)
    (hℓ : ℓ₀ ≤ ℓ) : 0 < eval P ℓ := by
  set B₀ := maxNegBase P; set M := max B₀ 1; set k := ℓ - ℓ₀
  have hexp : ℓ - 1 = (ℓ₀ - 1) + k := by omega
  have hM0 : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
  have hM1 : 1 ≤ (M : ℤ) ^ k := one_le_pow₀ (by exact_mod_cast Nat.le_max_right B₀ 1)
  have hpos_scale := posDomSum_mono_scale (P := P) (B₀ := B₀) (ℓ₀ := ℓ₀) (ℓ := ℓ) (M : ℤ) k hb
    (fun bc hmem h1 _ ↦ pow_le_pow_left₀ hM0
      (Nat.cast_le.mpr (max_le (le_of_lt h1) (hb bc hmem))) k) hexp
  have hneg_scale := negTotSum_mono_scale (P := P) (ℓ₀ := ℓ₀) (ℓ := ℓ) (M : ℤ) k
    (fun bc hmem hc ↦ pow_le_pow_left₀ (Nat.cast_nonneg bc.1)
      (Nat.cast_le.mpr (le_trans (le_maxNegBase_of_neg hmem hc) (Nat.le_max_left B₀ 1))) k) hexp
  have hdiff := posDomSum_sub_negTotSum_le_eval P B₀ ℓ; nlinarith

/-- Soundness of `IntExpPoly.dominatesFrom`: if `P.dominatesFrom ℓ₀ = true`, then `0 < P.eval ℓ`
for every `ℓ ≥ ℓ₀`. -/
theorem eval_pos_of_dominatesFrom {P : IntExpPoly} {ℓ₀ ℓ : ℕ}
    (hdom : P.dominatesFrom ℓ₀ = true) (hℓ : ℓ₀ ≤ ℓ) : 0 < P.eval ℓ := by
  rw [dominatesFrom_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, decide_eq_true_eq] at hdom
  exact eval_pos_of_posDom_gt_negTot hdom.1.1
    (fun bc hbc ↦ decide_eq_true_eq.mp (hdom.1.2 bc hbc)) hdom.2 hℓ

end IntExpPoly

end Papers.arxiv_2403_01441
