module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Papers.arxiv_2404_10651.Basic
public import Papers.arxiv_2404_10651.GsncExtensions
public import Papers.arxiv_2404_10651.GsncQuotientAlgebras

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Alternating Quotient Algebras, Trivial Extensions, and GSNC Equivalences

This module formalizes Lemma 4.28(iii), Example 4.29,
and Example 4.30 of Peter Danchev, Omid Hasanzadeh, Arash Javan, and Ahmad
Moussavi, *Rings whose Non-Invertible Elements are Strongly Nil-Clean* (`arXiv:2404.10651v1`),
over an arbitrary associative unital ring $R$.

## Main declarations

- `Papers.arxiv_2404_10651.AlternatingNilQuotient`: the alternating quotient algebra
  $\mathrm{C}_n(R) = R\langle x, y \mid x^2 = xyx\cdots_{n-1} = y^2 = 0 \rangle$.
- `Papers.arxiv_2404_10651.alternatingNilQuotientRingEquiv`: ring isomorphism
  $\mathrm{C}_n(R) \cong \mathrm{U}_n(R)$ for $n \ge 2$ (`\label{lem3.27}`(iii)).
- `Papers.arxiv_2404_10651.lem3_27_counterexample_zero_one`: counterexamples showing the
  index bounds $n, m \ge 1$ in parts (i)–(ii) and $n \ge 2$ in part (iii) cannot be dropped.
- `Papers.arxiv_2404_10651.commNilQuotientTwoTwoEquiv`,
  `Papers.arxiv_2404_10651.freeNilQuotientTwoTwoEquiv`,
  `Papers.arxiv_2404_10651.alternatingNilQuotientFourEquiv`: the $2\times 2$/$4\times 4$
  specializations of Example 4.29.
- `Papers.arxiv_2404_10651.Matrix2Bimodule`,
  `Papers.arxiv_2404_10651.alternatingUpperSubringFourEquivTrivSqZeroExt`,
  `Papers.arxiv_2404_10651.alternatingNilQuotientFourEquivTrivSqZeroExt`: the canonical
  $(\mathrm{T}(R, R), \mathrm{T}(R, R))$-bimodule structure on $\mathrm{M}_2(R)$ and the
  isomorphisms $\mathrm{U}_4(R) \cong \mathrm{T}(\mathrm{T}(R, R), \mathrm{M}_2(R))$ and
  $\mathrm{C}_4(R) \cong \mathrm{T}(\mathrm{T}(R, R), \mathrm{M}_2(R))$ (`\label{exa3.28}`(iii)).
- `Papers.arxiv_2404_10651.isGSNC_wangUpperSubring_iff`,
  `Papers.arxiv_2404_10651.isGSNC_blockToeplitzPairSubring_iff`,
  `Papers.arxiv_2404_10651.isGSNC_alternatingUpperSubring_iff`,
  `Papers.arxiv_2404_10651.exa3_29_equivalences`: Example 4.30, showing
  that $R$, $\mathrm{S}_{n,m}(R)$, $\mathrm{T}_{n,m}(R)$, and $\mathrm{U}_n(R)$ are simultaneously
  GSNC for $n, m \ge 1$.

## Source correspondence

- Section 4, Lemma 4.28 (`\label{lem3.27}`, `main.tex:990–1062`): part (iii) and boundary
  counterexamples for parts (i)–(iii).
- Section 4, Example 4.29 (`\label{exa3.28}`, `main.tex:1066–1092`): parts (i)–(iii).
- Section 4, Example 4.30 (`\label{exa3.29}`, `main.tex:1094–1108`): four-way GSNC equivalence.
-/

public section

namespace Papers.arxiv_2404_10651

universe u

section AlternatingQuotientSection

/-- Alternating word of length $d$ in generators $0, 1 \in \mathrm{Fin}\,2$ starting with $0$ in
`FreeMonoid (Fin 2)`. -/
def altMonoidWordX : ℕ → FreeMonoid (Fin 2)
  | 0 => 1
  | d + 1 => FreeMonoid.of 0 * altMonoidWordY d
where
  /-- Alternating word of length $d$ in generators $0, 1 \in \mathrm{Fin}\,2$ starting with $1$ in
  `FreeMonoid (Fin 2)`. -/
  altMonoidWordY : ℕ → FreeMonoid (Fin 2)
  | 0 => 1
  | d + 1 => FreeMonoid.of 1 * altMonoidWordX d

/-- Alternating word of length $d$ in generators $x, y$ starting with $x$ inside
`MonoidAlgebra R (FreeMonoid (Fin 2))`. -/
noncomputable def altWordX (R : Type u) [Ring R] (d : ℕ) :
    MonoidAlgebra R (FreeMonoid (Fin 2)) :=
  MonoidAlgebra.single (altMonoidWordX d) 1

/-- Alternating word of length $d$ in generators $x, y$ starting with $y$ inside
`MonoidAlgebra R (FreeMonoid (Fin 2))`. -/
noncomputable def altWordY (R : Type u) [Ring R] (d : ℕ) :
    MonoidAlgebra R (FreeMonoid (Fin 2)) :=
  MonoidAlgebra.single (altMonoidWordX.altMonoidWordY d) 1

private lemma altWordX_zero (R : Type u) [Ring R] : altWordX R 0 = 1 := by
  rw [altWordX, altMonoidWordX, MonoidAlgebra.one_def]

private lemma altWordY_zero (R : Type u) [Ring R] : altWordY R 0 = 1 := by
  rw [altWordY, altMonoidWordX.altMonoidWordY, MonoidAlgebra.one_def]

private lemma altWordX_succ (R : Type u) [Ring R] (d : ℕ) :
    altWordX R (d + 1) = MonoidAlgebra.single (FreeMonoid.of 0) (1 : R) * altWordY R d := by
  rw [altWordX, altMonoidWordX, altWordY, MonoidAlgebra.single_mul_single, one_mul]

private lemma altWordY_succ (R : Type u) [Ring R] (d : ℕ) :
    altWordY R (d + 1) = MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) * altWordX R d := by
  rw [altWordY, altMonoidWordX.altMonoidWordY, altWordX, MonoidAlgebra.single_mul_single, one_mul]

private lemma altWordX_one (R : Type u) [Ring R] :
    altWordX R 1 = MonoidAlgebra.single (FreeMonoid.of 0) (1 : R) := by
  rw [altWordX_succ, altWordY_zero, mul_one]

private lemma altWordY_one (R : Type u) [Ring R] :
    altWordY R 1 = MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) := by
  rw [altWordY_succ, altWordX_zero, mul_one]

/-- The alternating quotient
$\mathrm{C}_n(R) = R\langle x, y \mid x^2 = xyx\cdots_{n-1} = y^2 = 0 \rangle$
over an arbitrary ring $R$. -/
abbrev AlternatingNilQuotient (R : Type u) [Ring R] (n : ℕ) :=
  MonoidAlgebra R (FreeMonoid (Fin 2)) ⧸
    (TwoSidedIdeal.span
      {(MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : R)) ^ 2,
       altWordX R (n - 1),
       (MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : R)) ^ 2}).asIdeal

private lemma alt_step_mul {n : ℕ} {R : Type u} [Ring R] (M1 M2 : Matrix (Fin n) (Fin n) R)
    (p d : ℕ) (hp : p ≤ 1)
    (h1 : ∀ i j, M1 i j = if i.val % 2 = p ∧ i.val + 1 = j.val then 1 else 0)
    (h2 : ∀ i j, M2 i j = if i.val % 2 = 1 - p ∧ i.val + d = j.val then 1 else 0) :
    M1 * M2 = Matrix.of fun i j ↦ if i.val % 2 = p ∧ i.val + (d + 1) = j.val then 1 else 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases hc : i.val % 2 = p ∧ i.val + (d + 1) = j.val
  · let k₀ : Fin n := ⟨i.val + 1, by have := j.isLt; omega⟩
    have hk₀ : k₀.val = i.val + 1 := rfl
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀, h1, h2, hc]; omega
    · intro k _ hk; have : k.val ≠ i.val + 1 := Fin.val_ne_of_ne hk; simp [h1]; omega
    · intro hnot; exact False.elim (hnot (Finset.mem_univ k₀))
  · simp only [hc, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [h1, h2]; split_ifs <;> first | exact mul_zero _ | exact zero_mul _ | omega

private lemma alt_word_form {R : Type u} [Ring R] {n : ℕ} (hn : 2 ≤ n)
    (I : TwoSidedIdeal (MonoidAlgebra R (FreeMonoid (Fin 2))))
    (xQ yQ : MonoidAlgebra R (FreeMonoid (Fin 2)) ⧸ I.asIdeal)
    (bX bY : ℕ → MonoidAlgebra R (FreeMonoid (Fin 2)) ⧸ I.asIdeal)
    (hxQ : xQ = Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single (FreeMonoid.of 0) 1))
    (hyQ : yQ = Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single (FreeMonoid.of 1) 1))
    (hxQ2 : xQ ^ 2 = 0) (hyQ2 : yQ ^ 2 = 0) (hbY0 : bY 0 = 1) (hbX0 : bX 0 = 1)
    (hbY1 : bY 1 = yQ) (hbX1 : bX 1 = xQ)
    (hxQ_mul_bY : ∀ d : ℕ, xQ * bY d = bX (d + 1)) (hyQ_mul_bX : ∀ d : ℕ, yQ * bX d = bY (d + 1))
    (hbXn1 : bX (n - 1) = 0) (hbX_ge : ∀ d, n - 1 ≤ d → bX d = 0)
    (hbY_ge : ∀ d, n ≤ d → bY d = 0) (w : FreeMonoid (Fin 2)) :
    Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single w (1 : R)) = 0 ∨
      (∃ d : Fin n, Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single w (1 : R)) = bY d.1) ∨
      (∃ d : Fin (n - 1),
        Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single w (1 : R)) = bX d.1) := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    refine Or.inr (Or.inl ⟨⟨0, by omega⟩, ?_⟩)
    rw [hbY0]; exact map_one _
  | of_mul c w ih =>
    have hsingle : MonoidAlgebra.single (FreeMonoid.of c * w) (1 : R) =
        MonoidAlgebra.single (FreeMonoid.of c) (1 : R) * MonoidAlgebra.single w (1 : R) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hsingle, map_mul]
    rcases ih with h0 | ⟨d, ih⟩ | ⟨d, ih⟩
    · exact Or.inl (by simp [h0])
    · rw [ih]; fin_cases c
      · dsimp only
        have hx0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hx0, ← hxQ, hxQ_mul_bY]
        by_cases hdn : d.1 + 1 < n - 1
        · exact Or.inr (Or.inr ⟨⟨d.1 + 1, hdn⟩, rfl⟩)
        · rw [hbX_ge (d.1 + 1) (by omega)]; exact Or.inl rfl
      · dsimp only
        have hy0 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
        rw [hy0, ← hyQ]
        rcases Nat.eq_zero_or_pos d.1 with hd0 | hd1
        · rw [hd0, hbY0, mul_one, ← hbY1]; exact Or.inr (Or.inl ⟨⟨1, hn⟩, rfl⟩)
        · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d.1 ≠ 0)
          exact Or.inl (by rw [hd', ← hyQ_mul_bX d', ← mul_assoc, ← sq, hyQ2, zero_mul])
    · rw [ih]; fin_cases c
      · dsimp only
        have hx0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hx0, ← hxQ]
        rcases Nat.eq_zero_or_pos d.1 with hd0 | hd1
        · rw [hd0, hbX0, mul_one, ← hbX1]
          by_cases hn2 : 1 < n - 1
          · exact Or.inr (Or.inr ⟨⟨1, hn2⟩, rfl⟩)
          · exact Or.inl (by convert hbXn1 using 2; omega)
        · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d.1 ≠ 0)
          exact Or.inl (by rw [hd', ← hxQ_mul_bY d', ← mul_assoc, ← sq, hxQ2, zero_mul])
      · dsimp only
        have hy0 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
        rw [hy0, ← hyQ, hyQ_mul_bX]
        by_cases hdn : d.1 + 1 < n
        · exact Or.inr (Or.inl ⟨⟨d.1 + 1, hdn⟩, rfl⟩)
        · rw [hbY_ge (d.1 + 1) (by omega)]; exact Or.inl rfl

/-- **Lemma 4.28(iii)**: $\mathrm{C}_n(R) \cong \mathrm{U}_n(R)$ for any
ring $R$ and $n \ge 2$. -/
noncomputable def alternatingNilQuotientRingEquiv (R : Type u) [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    AlternatingNilQuotient R n ≃+* AlternatingUpperSubring R n := by
  let xAlg : MonoidAlgebra R (FreeMonoid (Fin 2)) :=
    MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : R)
  let yAlg : MonoidAlgebra R (FreeMonoid (Fin 2)) :=
    MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : R)
  let I := TwoSidedIdeal.span {xAlg ^ 2, altWordX R (n - 1), yAlg ^ 2}
  let EX : AlternatingUpperSubring R n :=
    ⟨Matrix.of fun i j ↦ if i.val % 2 = 1 ∧ i.val + 1 = j.val then 1 else 0,
     mem_alternatingUpperSubring_iff.mpr
       ⟨fun _ _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> first | rfl | omega,
        fun _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> first | rfl | omega,
        fun _ _ _ _ _ _ _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> first | rfl | omega⟩⟩
  let EY : AlternatingUpperSubring R n :=
    ⟨Matrix.of fun i j ↦ if i.val % 2 = 0 ∧ i.val + 1 = j.val then 1 else 0,
     mem_alternatingUpperSubring_iff.mpr
       ⟨fun _ _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> first | rfl | omega,
        fun _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> first | rfl | omega,
        fun _ _ _ _ _ _ _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> first | rfl | omega⟩⟩
  have hEX2 : EX ^ 2 = 0 := Subtype.ext (by
    ext i j; rw [pow_two, Subring.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [EX]; omega)
  have hEY2 : EY ^ 2 = 0 := Subtype.ext (by
    ext i j; rw [pow_two, Subring.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [EY]; omega)
  let cHom := scalarSubringHom (AlternatingUpperSubring R n) scalar_mem_alternatingUpper
  have hc_comm := freeMonoid_lift_commute_scalar scalar_mem_alternatingUpper EX EY
    (fun i j ↦ by dsimp [EX]; split_ifs <;> simp) (fun i j ↦ by dsimp [EY]; split_ifs <;> simp)
  let eval := MonoidAlgebra.liftNCRingHom cHom (FreeMonoid.lift ![EX, EY]) hc_comm
  have heval_x : eval xAlg = EX := by simp [eval, xAlg]
  have heval_y : eval yAlg = EY := by simp [eval, yAlg]
  have heval_alt : ∀ d : ℕ, 1 ≤ d →
      ((eval (altWordX R d)).1 =
        Matrix.of fun i j ↦ if i.val % 2 = 1 ∧ i.val + d = j.val then 1 else 0) ∧
      ((eval (altWordY R d)).1 =
        Matrix.of fun i j ↦ if i.val % 2 = 0 ∧ i.val + d = j.val then 1 else 0) := by
    intro d hd; induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · exact ⟨by rw [altWordX_one, heval_x], by rw [altWordY_one, heval_y]⟩
      · obtain ⟨ihX, ihY⟩ := ih hdpos
        refine ⟨?_, ?_⟩
        · rw [altWordX_succ, map_mul, heval_x, Subring.coe_mul]
          exact alt_step_mul _ _ 1 d (by omega)
            (fun i j ↦ by simp [EX]) (fun i j ↦ by rw [ihY]; rfl)
        · rw [altWordY_succ, map_mul, heval_y, Subring.coe_mul]
          exact alt_step_mul _ _ 0 d (by omega)
            (fun i j ↦ by simp [EY]) (fun i j ↦ by rw [ihX]; rfl)
  have heval_altX_n1 : eval (altWordX R (n - 1)) = 0 := by
    apply Subtype.ext; ext i j; rw [(heval_alt (n - 1) (by omega)).1]
    simp only [Matrix.of_apply, ZeroMemClass.coe_zero, Matrix.zero_apply, ite_eq_right_iff]
    intro _; have := j.isLt; omega
  let φ : AlternatingNilQuotient R n →+* AlternatingUpperSubring R n :=
    liftTwoSidedIdealQuotient {xAlg ^ 2, altWordX R (n - 1), yAlg ^ 2} eval fun _ hx ↦ by
      rcases hx with rfl | rfl | rfl
      · simp [map_pow, heval_x, hEX2]
      · exact heval_altX_n1
      · simp [map_pow, heval_y, hEY2]
  let mkR : R →+* AlternatingNilQuotient R n :=
    (Ideal.Quotient.mk I.asIdeal).comp MonoidAlgebra.singleOneRingHom
  let bY : ℕ → AlternatingNilQuotient R n := fun d ↦ Ideal.Quotient.mk I.asIdeal (altWordY R d)
  let bX : ℕ → AlternatingNilQuotient R n := fun d ↦ Ideal.Quotient.mk I.asIdeal (altWordX R d)
  let colY : ℕ → Fin n := fun d ↦ ⟨min d (n - 1), by omega⟩
  let colX : ℕ → Fin n := fun d ↦ ⟨min (1 + d) (n - 1), by omega⟩
  let ψ : AlternatingUpperSubring R n → AlternatingNilQuotient R n := fun M ↦
    mkR (M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) +
    (∑ d ∈ Finset.Ioo 0 n, mkR (M.1 ⟨0, by omega⟩ (colY d)) * bY d) +
    (∑ d ∈ Finset.Ioo 0 (n - 1), mkR (M.1 ⟨1, by omega⟩ (colX d)) * bX d)
  have hψ_add : ∀ A B, ψ (A + B) = ψ A + ψ B := fun A B ↦ by
    dsimp only [ψ]; simp only [Subring.coe_add, Matrix.add_apply, map_add, add_mul,
      Finset.sum_add_distrib]; abel
  have hψ_zero : ψ 0 = 0 := by simp [ψ]
  have hbXn1 : bX (n - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (by simp)))
  have haltX_right : ∀ m : ℕ,
      altWordX R (m + 1) = altWordX R m * (if m % 2 = 1 then yAlg else xAlg) := by
    intro m; induction m using Nat.twoStepInduction with
    | zero => rw [altWordX_one, altWordX_zero, one_mul, ite_eq_right (by decide)]
    | one => rw [altWordX_succ, altWordY_one, altWordX_one, ite_eq_left rfl]
    | more m ih _ =>
      have hmod : (m + 2) % 2 = m % 2 := by omega
      calc altWordX R (m + 2 + 1)
          = xAlg * (yAlg * altWordX R (m + 1)) := by rw [altWordX_succ, altWordY_succ]
        _ = xAlg * (yAlg * (altWordX R m * (if m % 2 = 1 then yAlg else xAlg))) := by rw [ih]
        _ = (xAlg * (yAlg * altWordX R m)) * (if (m + 2) % 2 = 1 then yAlg else xAlg) := by
            rw [hmod]; simp only [mul_assoc]
        _ = altWordX R (m + 2) * (if (m + 2) % 2 = 1 then yAlg else xAlg) := by
            rw [← altWordY_succ, ← altWordX_succ]
  have hbX_ge : ∀ d, n - 1 ≤ d → bX d = 0 := by
    intro d hd; obtain ⟨k, rfl⟩ : ∃ k, d = k + (n - 1) := ⟨d - (n - 1), by omega⟩
    induction k with
    | zero => simpa using hbXn1
    | succ k ih =>
      have hidx : k + 1 + (n - 1) = (k + (n - 1)) + 1 := by omega
      dsimp only [bX] at ih ⊢
      rw [hidx, haltX_right (k + (n - 1)), map_mul]; exact mul_eq_zero_of_left (ih (by omega)) _
  have hbY_ge : ∀ d, n ≤ d → bY d = 0 := by
    intro d hd; obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    dsimp only [bY]; rw [altWordY_succ, map_mul]; exact mul_eq_zero_of_right _ (hbX_ge k (by omega))
  have hφ_mkR : ∀ r : R, φ (mkR r) = cHom r := fun r ↦ by
    dsimp only [φ, mkR, eval]
    rw [RingHom.comp_apply, MonoidAlgebra.singleOneRingHom_apply, liftTwoSidedIdealQuotient_mk]
    change MonoidAlgebra.liftNCRingHom cHom (FreeMonoid.lift ![EX, EY]) hc_comm
      (MonoidAlgebra.single 1 r) = cHom r
    rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
  refine RingEquiv.mk ⟨φ, ψ, fun z ↦ ?_, fun M ↦ ?_⟩ φ.map_mul φ.map_add
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    let xQ : AlternatingNilQuotient R n := Ideal.Quotient.mk I.asIdeal xAlg
    let yQ : AlternatingNilQuotient R n := Ideal.Quotient.mk I.asIdeal yAlg
    have hbY0 : bY 0 = 1 := by dsimp only [bY]; rw [altWordY_zero]; exact map_one _
    have hbX0 : bX 0 = 1 := by dsimp only [bX]; rw [altWordX_zero]; exact map_one _
    have hword_form := alt_word_form hn I xQ yQ bX bY rfl rfl
      (Ideal.Quotient.eq_zero_iff_mem.mpr
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (by simp [xAlg]))))
      (Ideal.Quotient.eq_zero_iff_mem.mpr
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (by simp [yAlg]))))
      hbY0 hbX0 (by dsimp only [yQ, bY]; rw [altWordY_one])
      (by dsimp only [xQ, bX]; rw [altWordX_one])
      (fun d ↦ by dsimp only [xQ, bY, bX]; rw [← map_mul, ← altWordX_succ])
      (fun d ↦ by dsimp only [yQ, bX, bY]; rw [← map_mul, ← altWordY_succ])
      hbXn1 hbX_ge hbY_ge
    have hψ_smul : ∀ (r : R) A, ψ (cHom r * A) = mkR r * ψ A := fun r A ↦ by
      dsimp only [ψ]; rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · rw [upperDiagSubring_mul_apply scalar_mem_alternatingUpper, map_mul]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [upperDiagSubring_mul_apply scalar_mem_alternatingUpper, map_mul, mul_assoc]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [upperDiagSubring_mul_apply scalar_mem_alternatingUpper, map_mul, mul_assoc]
    have hψ_one : ψ 1 = 1 := by
      dsimp only [ψ]
      have s1 : ∑ d ∈ Finset.Ioo 0 n, mkR ((1 : AlternatingUpperSubring R n).1 ⟨0, by omega⟩
          (colY d)) * bY d = 0 := Finset.sum_eq_zero fun d hd ↦ by
        have hd0 := (Finset.mem_Ioo.mp hd).1; have hdn := (Finset.mem_Ioo.mp hd).2
        have hcol : colY d = ⟨d, hdn⟩ := Fin.ext (by dsimp [colY]; omega)
        rw [hcol]
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨d, hdn⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [Matrix.one_apply_ne hne]
      have s2 : ∑ d ∈ Finset.Ioo 0 (n - 1), mkR ((1 : AlternatingUpperSubring R n).1 ⟨1, by omega⟩
          (colX d)) * bX d = 0 := Finset.sum_eq_zero fun d hd ↦ by
        have hd0 := (Finset.mem_Ioo.mp hd).1; have hdn := (Finset.mem_Ioo.mp hd).2
        have hcol : colX d = ⟨1 + d, by omega⟩ := Fin.ext (by dsimp [colX]; omega)
        rw [hcol]
        have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨1 + d, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [Matrix.one_apply_ne hne]
      rw [s1, s2]; simp
    have hψ_bY : ∀ d : Fin n, ψ (φ (bY d.1)) = bY d.1 := fun ⟨d, hdn⟩ ↦ by
      rcases Nat.eq_zero_or_pos d with rfl | hd1
      · rw [hbY0, map_one φ, hψ_one]
      · have hφY : φ (bY d) = eval (altWordY R d) := by
          dsimp only [φ, bY]; rw [liftTwoSidedIdealQuotient_mk]
        rw [hφY]; dsimp only [ψ]
        have s1 : ∑ d' ∈ Finset.Ioo 0 n,
            mkR ((eval (altWordY R d)).1 ⟨0, by omega⟩ (colY d')) * bY d' = bY d := by
          have hrw : ∀ d' ∈ Finset.Ioo 0 n,
              mkR ((eval (altWordY R d)).1 ⟨0, by omega⟩ (colY d')) * bY d' =
              if d' = d then bY d' else 0 := fun d' hd' ↦ by
            have hd'n := (Finset.mem_Ioo.mp hd').2
            rw [(heval_alt d hd1).2, Matrix.of_apply,
              show colY d' = ⟨d', hd'n⟩ from Fin.ext (by dsimp [colY]; omega)]
            by_cases hd'd : d' = d
            · rw [ite_eq_left ⟨rfl, by dsimp; omega⟩, ite_eq_left hd'd, map_one, one_mul]
            · rw [ite_eq_right (by dsimp; omega), ite_eq_right hd'd, map_zero, zero_mul]
          rw [Finset.sum_congr rfl hrw, sum_Ioo_ite]; simp [hd1, hdn]
        have s2 : ∑ d' ∈ Finset.Ioo 0 (n - 1),
            mkR ((eval (altWordY R d)).1 ⟨1, by omega⟩ (colX d')) * bX d' = 0 :=
          Finset.sum_eq_zero fun d' _ ↦ by
            rw [(heval_alt d hd1).2, Matrix.of_apply,
              ite_eq_right (fun h ↦ by dsimp at h; omega), map_zero, zero_mul]
        rw [s1, s2, (heval_alt d hd1).2, Matrix.of_apply,
          ite_eq_right (by dsimp; omega), map_zero, add_zero, zero_add]
    have hψ_bX : ∀ d : Fin (n - 1), ψ (φ (bX d.1)) = bX d.1 := fun ⟨d, hdn⟩ ↦ by
      rcases Nat.eq_zero_or_pos d with rfl | hd1
      · rw [hbX0, map_one φ, hψ_one]
      · have hφX : φ (bX d) = eval (altWordX R d) := by
          dsimp only [φ, bX]; rw [liftTwoSidedIdealQuotient_mk]
        rw [hφX]; dsimp only [ψ]
        have s1 : ∑ d' ∈ Finset.Ioo 0 n,
            mkR ((eval (altWordX R d)).1 ⟨0, by omega⟩ (colY d')) * bY d' = 0 :=
          Finset.sum_eq_zero fun d' _ ↦ by
            rw [(heval_alt d hd1).1, Matrix.of_apply,
              ite_eq_right (fun h ↦ by dsimp at h; omega), map_zero, zero_mul]
        have s2 : ∑ d' ∈ Finset.Ioo 0 (n - 1),
            mkR ((eval (altWordX R d)).1 ⟨1, by omega⟩ (colX d')) * bX d' = bX d := by
          have hrw : ∀ d' ∈ Finset.Ioo 0 (n - 1),
              mkR ((eval (altWordX R d)).1 ⟨1, by omega⟩ (colX d')) * bX d' =
              if d' = d then bX d' else 0 := fun d' hd' ↦ by
            have hd'n := (Finset.mem_Ioo.mp hd').2
            rw [(heval_alt d hd1).1, Matrix.of_apply,
              show colX d' = ⟨1 + d', by omega⟩ from Fin.ext (by dsimp [colX]; omega)]
            by_cases hd'd : d' = d
            · rw [ite_eq_left ⟨rfl, by dsimp; omega⟩, ite_eq_left hd'd, map_one, one_mul]
            · rw [ite_eq_right (by dsimp; omega), ite_eq_right hd'd, map_zero, zero_mul]
          rw [Finset.sum_congr rfl hrw, sum_Ioo_ite]; simp [hd1, hdn]
        rw [s1, s2, (heval_alt d hd1).1, Matrix.of_apply,
          ite_eq_right (fun h ↦ by dsimp at h; omega), map_zero, add_zero, zero_add]
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp [hψ_zero]
    | add f g ihf ihg => rw [map_add, map_add, hψ_add, ihf, ihg]
    | single w r =>
      rw [mk_single_split I w r, map_mul]
      rcases hword_form w with h0 | ⟨d, hw⟩ | ⟨d, hw⟩
      · exact (by simp [h0, hψ_zero])
      · rw [hw]; change ψ (φ (mkR r) * φ (bY d.1)) = mkR r * bY d.1
        rw [hφ_mkR, hψ_smul, hψ_bY d]
      · rw [hw]; change ψ (φ (mkR r) * φ (bX d.1)) = mkR r * bX d.1
        rw [hφ_mkR, hψ_smul, hψ_bX d]
  · apply Subtype.ext; ext i j; have hi := i.2; have hj := j.2
    let hM := mem_alternatingUpperSubring_iff.mp M.2
    have hφψ : φ (ψ M) = cHom (M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) +
        (∑ d ∈ Finset.Ioo 0 n, cHom (M.1 ⟨0, by omega⟩ (colY d)) * eval (altWordY R d)) +
        (∑ d ∈ Finset.Ioo 0 (n - 1), cHom (M.1 ⟨1, by omega⟩ (colX d)) * eval (altWordX R d)) := by
      simp only [ψ, map_add, map_sum, hφ_mkR]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun d _ ↦ by
          rw [map_mul, hφ_mkR]; dsimp only [φ, bY]; rw [liftTwoSidedIdealQuotient_mk]
      · exact Finset.sum_congr rfl fun d _ ↦ by
          rw [map_mul, hφ_mkR]; dsimp only [φ, bX]; rw [liftTwoSidedIdealQuotient_mk]
    rw [hφψ, Subring.coe_add, Subring.coe_add, Matrix.add_apply, Matrix.add_apply,
      sum_subring_val _ _, sum_subring_val _ _, Matrix.sum_apply i j, Matrix.sum_apply i j]
    have s1 : ∑ d ∈ Finset.Ioo 0 n,
        ((cHom (M.1 ⟨0, by omega⟩ (colY d)) * eval (altWordY R d)).1 i j) =
        if h : 0 < j.val - i.val ∧ j.val - i.val < n ∧ i.val % 2 = 0 then
          M.1 ⟨0, by omega⟩ ⟨j.val - i.val, by omega⟩ else 0 := by
      have hrw : ∀ d ∈ Finset.Ioo 0 n,
          (cHom (M.1 ⟨0, by omega⟩ (colY d)) * eval (altWordY R d)).1 i j =
          if d = j.val - i.val then
            (if h : i.val % 2 = 0 ∧ i.val + d = j.val then
              M.1 ⟨0, by omega⟩ ⟨d, by have := Nat.sub_le j.val i.val; omega⟩ else 0)
          else 0 := fun d hd ↦ by
        have hdn := (Finset.mem_Ioo.mp hd).2
        rw [upperDiagSubring_mul_apply scalar_mem_alternatingUpper,
          (heval_alt d (Finset.mem_Ioo.mp hd).1).2, Matrix.of_apply]
        have hmin : colY d = ⟨d, hdn⟩ := Fin.ext (by dsimp [colY]; omega)
        rw [hmin]
        by_cases h1 : i.val % 2 = 0 ∧ i.val + d = j.val
        · rw [ite_eq_left h1, mul_one, dite_eq_left h1, ite_eq_left (by omega : d = j.val - i.val)]
        · rw [ite_eq_right h1, mul_zero, dite_eq_right h1, ite_self]
      rw [Finset.sum_congr rfl hrw, sum_Ioo_ite]
      by_cases h : 0 < j.val - i.val ∧ j.val - i.val < n ∧ i.val % 2 = 0
      · rw [dite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩, dite_eq_left ⟨h.2.2, by omega⟩]
      · rw [dite_eq_right h]; split_ifs with ha hb
        · exfalso; apply h; exact ⟨ha.1, ha.2, hb.1⟩
        · rfl
        · rfl
    have s2 : ∑ d ∈ Finset.Ioo 0 (n - 1),
        ((cHom (M.1 ⟨1, by omega⟩ (colX d)) * eval (altWordX R d)).1 i j) =
        if h : 0 < j.val - i.val ∧ j.val - i.val < n - 1 ∧ i.val % 2 = 1 then
          M.1 ⟨1, by omega⟩ ⟨1 + (j.val - i.val), by omega⟩ else 0 := by
      have hrw : ∀ d ∈ Finset.Ioo 0 (n - 1),
          (cHom (M.1 ⟨1, by omega⟩ (colX d)) * eval (altWordX R d)).1 i j =
          if d = j.val - i.val then
            (if h : i.val % 2 = 1 ∧ i.val + d = j.val then
              M.1 ⟨1, by omega⟩ ⟨1 + d, by have := Nat.sub_le j.val i.val; omega⟩ else 0)
          else 0 := fun d hd ↦ by
        have hdn := (Finset.mem_Ioo.mp hd).2
        rw [upperDiagSubring_mul_apply scalar_mem_alternatingUpper,
          (heval_alt d (Finset.mem_Ioo.mp hd).1).1, Matrix.of_apply]
        have hmin : colX d = ⟨1 + d, by omega⟩ := Fin.ext (by dsimp [colX]; omega)
        rw [hmin]
        by_cases h1 : i.val % 2 = 1 ∧ i.val + d = j.val
        · rw [ite_eq_left h1, mul_one, dite_eq_left h1, ite_eq_left (by omega : d = j.val - i.val)]
        · rw [ite_eq_right h1, mul_zero, dite_eq_right h1, ite_self]
      rw [Finset.sum_congr rfl hrw, sum_Ioo_ite]
      by_cases h : 0 < j.val - i.val ∧ j.val - i.val < n - 1 ∧ i.val % 2 = 1
      · rw [dite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩, dite_eq_left ⟨h.2.2, by omega⟩]
      · rw [dite_eq_right h]; split_ifs with ha hb
        · exfalso; apply h; exact ⟨ha.1, ha.2, hb.1⟩
        · rfl
        · rfl
    rw [s1, s2]
    by_cases hji : j < i
    · rw [hM.1 i j hji]
      simp only [cHom, scalarSubringHom_val, Matrix.smul_apply,
        Matrix.one_apply_ne (ne_of_gt hji), smul_zero, zero_add]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), add_zero]
    · rcases eq_or_lt_of_le (not_lt.mp hji) with rfl | hij
      · simp [cHom, hM.2.1 ⟨0, by omega⟩ i]
      · have hne : i ≠ j := ne_of_lt hij
        simp only [cHom, scalarSubringHom_val, Matrix.smul_apply, Matrix.one_apply_ne hne,
          smul_zero, zero_add]
        by_cases hev : i.val % 2 = 0
        · rw [dite_eq_left (by omega), dite_eq_right (by omega), add_zero]
          exact hM.2.2 ⟨0, by omega⟩ ⟨j.val - i.val, by omega⟩ i j (Nat.zero_le _)
            (le_of_lt hij) (by simp [hev]) (Nat.sub_zero _)
        · rw [dite_eq_right (by omega), dite_eq_left (by omega), zero_add]
          exact hM.2.2 ⟨1, by omega⟩ ⟨1 + (j.val - i.val), by omega⟩ i j (Nat.le_add_right 1 _)
            (le_of_lt hij) (by dsimp; omega) (Nat.add_sub_cancel_left 1 _)

/-- Counterexample showing that the lower bounds $n, m \ge 1$ in Lemma 4.28(i)–(ii) and
$n \ge 2$ in Lemma 4.28(iii) are sharp for any nontrivial ring $R$. -/
theorem lem3_27_counterexample_zero_one (R : Type u) [Ring R] [Nontrivial R] :
    IsEmpty (CommNilQuotient R 0 1 ≃+* BlockToeplitzPairSubring R 0 1) ∧
    IsEmpty (FreeNilQuotient R 0 2 ≃+* WangUpperSubring R 0 2) ∧
    IsEmpty (AlternatingNilQuotient R 1 ≃+* AlternatingUpperSubring R 1) := by
  refine ⟨⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have h1 : (1 : CommNilQuotient R 0 1) = 0 := by
      change Ideal.Quotient.mk _ (1 : Polynomial (Polynomial R)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact TwoSidedIdeal.subset_span (Or.inl (pow_zero _).symm)
    have he1 : (1 : BlockToeplitzPairSubring R 0 1) = 0 := by
      rw [← map_one e, h1, map_zero]
    have h00 : (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) R) 0 0 =
        (0 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) R) 0 0 :=
      congrFun (congrFun (congrArg Subtype.val he1) 0) 0
    simp at h00
  · have h1 : (1 : FreeNilQuotient R 0 2) = 0 := by
      change Ideal.Quotient.mk _ (1 : MonoidAlgebra R (FreeMonoid (Fin 2))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact TwoSidedIdeal.subset_span (Or.inl (pow_zero _).symm)
    have he1 : (1 : WangUpperSubring R 0 2) = 0 := by
      rw [← map_one e, h1, map_zero]
    have h00 :
        (1 : Matrix (Fin (0 + 2 - 1)) (Fin (0 + 2 - 1)) R) ⟨0, by omega⟩ ⟨0, by omega⟩ =
        (0 : Matrix (Fin (0 + 2 - 1)) (Fin (0 + 2 - 1)) R) ⟨0, by omega⟩ ⟨0, by omega⟩ :=
      congrFun (congrFun (congrArg Subtype.val he1) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h00
  · have h1 : (1 : AlternatingNilQuotient R 1) = 0 := by
      change Ideal.Quotient.mk _ (1 : MonoidAlgebra R (FreeMonoid (Fin 2))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact TwoSidedIdeal.subset_span (Or.inr (Or.inl (altWordX_zero R).symm))
    have he1 : (1 : AlternatingUpperSubring R 1) = 0 := by
      rw [← map_one e, h1, map_zero]
    have h00 : (1 : Matrix (Fin 1) (Fin 1) R) 0 0 = (0 : Matrix (Fin 1) (Fin 1) R) 0 0 :=
      congrFun (congrFun (congrArg Subtype.val he1) 0) 0
    simp at h00

end AlternatingQuotientSection

section ConcreteExamplesAndTrivSqZeroExt

/-- **Example 4.29(i)**:
$R[x, y \mid x^2 = xy = y^2 = 0] \cong \mathrm{T}_{2,2}(R)$ for any ring $R$. -/
noncomputable def commNilQuotientTwoTwoEquiv (R : Type u) [Ring R] :
    CommNilQuotient R 2 2 ≃+* BlockToeplitzPairSubring R 2 2 :=
  commNilQuotientRingEquiv R (by omega) (by omega)

/-- **Example 4.29(ii)**:
$R\langle x, y \mid x^2 = xy = y^2 = 0 \rangle \cong \mathrm{S}_{2,2}(R)$ for any ring $R$. -/
noncomputable def freeNilQuotientTwoTwoEquiv (R : Type u) [Ring R] :
    FreeNilQuotient R 2 2 ≃+* WangUpperSubring R 2 2 :=
  freeNilQuotientRingEquiv R (by omega) (by omega)

/-- **Example 4.29(iii), first isomorphism**:
$R\langle x, y \mid x^2 = xyx = y^2 = 0 \rangle \cong \mathrm{U}_4(R)$ for any ring $R$. -/
noncomputable def alternatingNilQuotientFourEquiv (R : Type u) [Ring R] :
    AlternatingNilQuotient R 4 ≃+* AlternatingUpperSubring R 4 :=
  alternatingNilQuotientRingEquiv R (by omega)

/-- The canonical embedding of $\mathrm{T}(R, R)$ into $\mathrm{M}_2(R)$ as upper-triangular
matrices with equal diagonal entries. -/
def trivSqZeroExtToMatrix2 (R : Type u) [Ring R] :
    TrivSqZeroExt R R →+* Matrix (Fin 2) (Fin 2) R where
  toFun x := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => x.fst
    | 0, 1 => x.snd
    | 1, 0 => 0
    | 1, 1 => x.fst
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Type synonym for $\mathrm{M}_2(R)$ equipped with the $(\mathrm{T}(R, R), \mathrm{T}(R, R))$-
bimodule structure induced by `trivSqZeroExtToMatrix2 R`. -/
@[ext]
structure Matrix2Bimodule (R : Type u) : Type u where
  /-- Underlying $2 \times 2$ matrix over $R$. -/
  toMatrix : Matrix (Fin 2) (Fin 2) R

instance instAddCommGroupMatrix2Bimodule {R : Type u} [Ring R] :
    AddCommGroup (Matrix2Bimodule R) where
  add X Y := ⟨X.toMatrix + Y.toMatrix⟩
  zero := ⟨0⟩
  neg X := ⟨-X.toMatrix⟩
  sub X Y := ⟨X.toMatrix - Y.toMatrix⟩
  nsmul n X := ⟨n • X.toMatrix⟩
  zsmul z X := ⟨z • X.toMatrix⟩
  add_assoc _ _ _ := Matrix2Bimodule.ext (add_assoc _ _ _)
  zero_add _ := Matrix2Bimodule.ext (zero_add _)
  add_zero _ := Matrix2Bimodule.ext (add_zero _)
  nsmul_zero _ := Matrix2Bimodule.ext (zero_smul ℕ _)
  nsmul_succ n _ := Matrix2Bimodule.ext (succ_nsmul _ n)
  neg_add_cancel _ := Matrix2Bimodule.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Matrix2Bimodule.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Matrix2Bimodule.ext (zero_zsmul _)
  zsmul_succ' n _ := Matrix2Bimodule.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := Matrix2Bimodule.ext (SubNegMonoid.zsmul_neg' n _)
  add_comm _ _ := Matrix2Bimodule.ext (add_comm _ _)

/-- Additive equivalence identifying `Matrix2Bimodule R` with `Matrix (Fin 2) (Fin 2) R`. -/
def Matrix2Bimodule.equivMatrix (R : Type u) [Ring R] :
    Matrix2Bimodule R ≃+ Matrix (Fin 2) (Fin 2) R where
  toFun := Matrix2Bimodule.toMatrix
  invFun := Matrix2Bimodule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance instModuleTrivSqZeroExtMatrix2Bimodule {R : Type u} [Ring R] :
    Module (TrivSqZeroExt R R) (Matrix2Bimodule R) where
  smul t X := ⟨trivSqZeroExtToMatrix2 R t * X.toMatrix⟩
  one_smul _ := Matrix2Bimodule.ext (by change trivSqZeroExtToMatrix2 R 1 * _ = _; simp)
  mul_smul t s X := Matrix2Bimodule.ext (by
    change trivSqZeroExtToMatrix2 R (t * s) * _ =
      trivSqZeroExtToMatrix2 R t * (trivSqZeroExtToMatrix2 R s * X.toMatrix)
    rw [map_mul, mul_assoc])
  smul_zero t := Matrix2Bimodule.ext (by
    change trivSqZeroExtToMatrix2 R t * (0 : Matrix (Fin 2) (Fin 2) R) = 0; exact mul_zero _)
  smul_add t X Y := Matrix2Bimodule.ext (by
    change trivSqZeroExtToMatrix2 R t * (X.toMatrix + Y.toMatrix) =
      trivSqZeroExtToMatrix2 R t * X.toMatrix + trivSqZeroExtToMatrix2 R t * Y.toMatrix
    exact mul_add _ _ _)
  add_smul t s X := Matrix2Bimodule.ext (by
    change trivSqZeroExtToMatrix2 R (t + s) * X.toMatrix =
      trivSqZeroExtToMatrix2 R t * X.toMatrix + trivSqZeroExtToMatrix2 R s * X.toMatrix
    rw [map_add, add_mul])
  zero_smul X := Matrix2Bimodule.ext (by
    change trivSqZeroExtToMatrix2 R 0 * X.toMatrix = 0; rw [map_zero, zero_mul])

instance instModuleTrivSqZeroExtOppositeMatrix2Bimodule {R : Type u} [Ring R] :
    Module (TrivSqZeroExt R R)ᵐᵒᵖ (Matrix2Bimodule R) where
  smul t X := ⟨X.toMatrix * trivSqZeroExtToMatrix2 R t.unop⟩
  one_smul _ := Matrix2Bimodule.ext (by change _ * trivSqZeroExtToMatrix2 R 1 = _; simp)
  mul_smul t s X := Matrix2Bimodule.ext (by
    change X.toMatrix * trivSqZeroExtToMatrix2 R (t * s).unop =
      (X.toMatrix * trivSqZeroExtToMatrix2 R s.unop) * trivSqZeroExtToMatrix2 R t.unop
    rw [MulOpposite.unop_mul, map_mul, mul_assoc])
  smul_zero t := Matrix2Bimodule.ext (by
    change (0 : Matrix (Fin 2) (Fin 2) R) * trivSqZeroExtToMatrix2 R t.unop = 0; exact zero_mul _)
  smul_add t X Y := Matrix2Bimodule.ext (by
    change (X.toMatrix + Y.toMatrix) * trivSqZeroExtToMatrix2 R t.unop =
      X.toMatrix * trivSqZeroExtToMatrix2 R t.unop + Y.toMatrix * trivSqZeroExtToMatrix2 R t.unop
    exact add_mul _ _ _)
  add_smul t s X := Matrix2Bimodule.ext (by
    change X.toMatrix * trivSqZeroExtToMatrix2 R (t + s).unop =
      X.toMatrix * trivSqZeroExtToMatrix2 R t.unop + X.toMatrix * trivSqZeroExtToMatrix2 R s.unop
    rw [MulOpposite.unop_add, map_add, mul_add])
  zero_smul X := Matrix2Bimodule.ext (by
    change X.toMatrix * trivSqZeroExtToMatrix2 R 0 = 0; rw [map_zero, mul_zero])

instance instSMulCommClassMatrix2Bimodule {R : Type u} [Ring R] :
    SMulCommClass (TrivSqZeroExt R R) (TrivSqZeroExt R R)ᵐᵒᵖ (Matrix2Bimodule R) where
  smul_comm t s X := Matrix2Bimodule.ext (by
    change trivSqZeroExtToMatrix2 R t * (X.toMatrix * trivSqZeroExtToMatrix2 R s.unop) =
      (trivSqZeroExtToMatrix2 R t * X.toMatrix) * trivSqZeroExtToMatrix2 R s.unop
    exact (mul_assoc _ _ _).symm)

private def alternatingUpperFourMat {R : Type u} [Ring R]
    (p : TrivSqZeroExt (TrivSqZeroExt R R) (Matrix2Bimodule R)) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.fst.fst | 0, 1 => p.fst.snd | 0, 2 => p.snd.toMatrix 0 0
    | 0, 3 => p.snd.toMatrix 0 1 | 1, 0 => 0 | 1, 1 => p.fst.fst
    | 1, 2 => p.snd.toMatrix 1 0 | 1, 3 => p.snd.toMatrix 1 1 | 2, 0 => 0 | 2, 1 => 0
    | 2, 2 => p.fst.fst | 2, 3 => p.fst.snd | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0
    | 3, 3 => p.fst.fst

private lemma alternatingUpperFourMat_mem {R : Type u} [Ring R]
    (p : TrivSqZeroExt (TrivSqZeroExt R R) (Matrix2Bimodule R)) :
    alternatingUpperFourMat p ∈ AlternatingUpperSubring R 4 := by
  rw [mem_alternatingUpperSubring_iff]
  refine ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun i₁ j₁ i₂ j₂ h1 h2 hp hd ↦ ?_⟩
  have hi1 := i₁.isLt; have hj1 := j₁.isLt; have hi2 := i₂.isLt; have hj2 := j₂.isLt
  by_cases heq : i₁ = i₂
  · subst heq; have : j₁ = j₂ := Fin.ext (by omega); subst this; rfl
  · have hcases : (i₁ = 0 ∧ i₂ = 2) ∨ (i₁ = 2 ∧ i₂ = 0) ∨
        (i₁ = 1 ∧ i₂ = 3) ∨ (i₁ = 3 ∧ i₂ = 1) := by
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hj2' : j₂ = 2 ∨ j₂ = 3 := by fin_cases j₂ <;> simp_all
      rcases hj2' with rfl | rfl
      · have : j₁ = 0 := Fin.ext (by dsimp at hd ⊢; omega); subst this; rfl
      · have : j₁ = 1 := Fin.ext (by dsimp at hd ⊢; omega); subst this; rfl
    · have hj1' : j₁ = 2 ∨ j₁ = 3 := by fin_cases j₁ <;> simp_all
      rcases hj1' with rfl | rfl
      · have : j₂ = 0 := Fin.ext (by dsimp at hd ⊢; omega); subst this; rfl
      · have : j₂ = 1 := Fin.ext (by dsimp at hd ⊢; omega); subst this; rfl
    · have : j₂ = 3 := Fin.ext (by dsimp at hj2 ⊢; omega); subst this
      have : j₁ = 1 := Fin.ext (by dsimp at hd ⊢; omega); subst this; rfl
    · have : j₁ = 3 := Fin.ext (by dsimp at hj1 ⊢; omega); subst this
      have : j₂ = 1 := Fin.ext (by dsimp at hd ⊢; omega); subst this; rfl

private def alternatingUpperFourToTriv {R : Type u} [Ring R]
    (A : AlternatingUpperSubring R 4) :
    TrivSqZeroExt (TrivSqZeroExt R R) (Matrix2Bimodule R) :=
  ((A.1 0 0, A.1 0 1),
    ⟨Matrix.of fun i j ↦ match i, j with
      | 0, 0 => A.1 0 2 | 0, 1 => A.1 0 3 | 1, 0 => A.1 1 2 | 1, 1 => A.1 1 3⟩)

private lemma alternatingUpperFour_left_inv {R : Type u} [Ring R]
    (A : AlternatingUpperSubring R 4) :
    (⟨alternatingUpperFourMat (alternatingUpperFourToTriv A),
      alternatingUpperFourMat_mem _⟩ : AlternatingUpperSubring R 4) = A := by
  let hA := mem_alternatingUpperSubring_iff.mp A.2
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hA.1 _ _ (by decide)).symm
    | exact (hA.2.1 _ 0).symm
    | exact (hA.2.2 2 3 0 1 (by decide) (by decide) (by decide) (by decide)).symm

private lemma alternatingUpperFour_map_mul {R : Type u} [Ring R]
    (A B : AlternatingUpperSubring R 4) :
    alternatingUpperFourToTriv (A * B) =
      alternatingUpperFourToTriv A * alternatingUpperFourToTriv B := by
  let hA := mem_alternatingUpperSubring_iff.mp A.2
  let hB := mem_alternatingUpperSubring_iff.mp B.2
  have hA10 : A.1 1 0 = 0 := hA.1 1 0 (by decide)
  have hB10 : B.1 1 0 = 0 := hB.1 1 0 (by decide)
  have hB20 : B.1 2 0 = 0 := hB.1 2 0 (by decide)
  have hB21 : B.1 2 1 = 0 := hB.1 2 1 (by decide)
  have hB30 : B.1 3 0 = 0 := hB.1 3 0 (by decide)
  have hB31 : B.1 3 1 = 0 := hB.1 3 1 (by decide)
  have hB32 : B.1 3 2 = 0 := hB.1 3 2 (by decide)
  have hA11 : A.1 1 1 = A.1 0 0 := hA.2.1 1 0
  have hB11 : B.1 1 1 = B.1 0 0 := hB.2.1 1 0
  have hB22 : B.1 2 2 = B.1 0 0 := hB.2.1 2 0
  have hB33 : B.1 3 3 = B.1 0 0 := hB.2.1 3 0
  have hB23 : B.1 2 3 = B.1 0 1 := hB.2.2 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (Matrix2Bimodule.ext ?_)
  · change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_four, hB10, hB20, hB30]
  · change (A.1 * B.1) 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_four, hB11, hB21, hB31]
  · change (Matrix2Bimodule.mk _).toMatrix =
      (trivSqZeroExtToMatrix2 R (A.1 0 0, A.1 0 1) * _ +
       _ * trivSqZeroExtToMatrix2 R (B.1 0 0, B.1 0 1))
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
        trivSqZeroExtToMatrix2, hA10, hB32, hA11, hB22, hB33, hB23] <;> abel

/-- Explicit ring isomorphism $\mathrm{U}_4(R) \cong \mathrm{T}(\mathrm{T}(R, R), \mathrm{M}_2(R))$
for any ring $R$ (`\label{exa3.28}`(iii)). -/
def alternatingUpperSubringFourEquivTrivSqZeroExt (R : Type u) [Ring R] :
    AlternatingUpperSubring R 4 ≃+*
      TrivSqZeroExt (TrivSqZeroExt R R) (Matrix2Bimodule R) where
  toFun := alternatingUpperFourToTriv
  invFun p := ⟨alternatingUpperFourMat p, alternatingUpperFourMat_mem p⟩
  left_inv := alternatingUpperFour_left_inv
  right_inv p := by
    refine TrivSqZeroExt.ext (Prod.ext rfl rfl) (Matrix2Bimodule.ext ?_)
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' := alternatingUpperFour_map_mul
  map_add' _ _ := by
    refine TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl rfl) (Matrix2Bimodule.ext ?_)
    ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **Example 4.29(iii), second isomorphism**:
$R\langle x, y \mid x^2 = xyx = y^2 = 0 \rangle \cong
\mathrm{T}(\mathrm{T}(R, R), \mathrm{M}_2(R))$ for any ring $R$. -/
noncomputable def alternatingNilQuotientFourEquivTrivSqZeroExt (R : Type u) [Ring R] :
    AlternatingNilQuotient R 4 ≃+*
      TrivSqZeroExt (TrivSqZeroExt R R) (Matrix2Bimodule R) :=
  (alternatingNilQuotientFourEquiv R).trans (alternatingUpperSubringFourEquivTrivSqZeroExt R)

end ConcreteExamplesAndTrivSqZeroExt

section Exa3_29Section

/-- **Example 4.30(ii)**: For $n + m \ge 2$, $\mathrm{S}_{n,m}(R)$ is GSNC
if and only if $R$ is GSNC. -/
theorem isGSNC_wangUpperSubring_iff {R : Type u} [Ring R] {n m : ℕ} (hnm : 2 ≤ n + m) :
    IsGSNC (WangUpperSubring R n m) ↔ IsGSNC R :=
  (isGSNC_equalDiagMatrixSubring_iff (by omega) (WangUpperSubring R n m)
    (fun _ hA i j hij ↦ (mem_wangUpperSubring_iff.mp hA).1 i j hij)
    (fun _ hA i j ↦ (mem_wangUpperSubring_iff.mp hA).2.1 i j)
    scalar_mem_wangUpper).symm

/-- **Example 4.30(iii)**: For $n + m \ge 1$, $\mathrm{T}_{n,m}(R)$ is GSNC
if and only if $R$ is GSNC. -/
theorem isGSNC_blockToeplitzPairSubring_iff {R : Type u} [Ring R] {n m : ℕ} (hnm : 1 ≤ n + m) :
    IsGSNC (BlockToeplitzPairSubring R n m) ↔ IsGSNC R :=
  (isGSNC_equalDiagMatrixSubring_iff hnm (BlockToeplitzPairSubring R n m)
    (fun _ hA i j hij ↦ (mem_blockToeplitzPairSubring_iff.mp hA).1 i j hij)
    (fun _ hA i j ↦ (mem_blockToeplitzPairSubring_iff.mp hA).2.1 i j)
    scalar_mem_blockToeplitz).symm

/-- **Example 4.30(iv)**: For $n \ge 1$, $\mathrm{U}_n(R)$ is GSNC
if and only if $R$ is GSNC. -/
theorem isGSNC_alternatingUpperSubring_iff {R : Type u} [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    IsGSNC (AlternatingUpperSubring R n) ↔ IsGSNC R :=
  (isGSNC_equalDiagMatrixSubring_iff hn (AlternatingUpperSubring R n)
    (fun _ hA i j hij ↦ (mem_alternatingUpperSubring_iff.mp hA).1 i j hij)
    (fun _ hA i j ↦ (mem_alternatingUpperSubring_iff.mp hA).2.1 i j)
    scalar_mem_alternatingUpper).symm

/-- For $n, m \ge 1$, $\mathrm{A}_{n,m}(R)$ is GSNC if and only if $R$ is GSNC. -/
theorem isGSNC_commNilQuotient_iff {R : Type u} [Ring R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsGSNC (CommNilQuotient R n m) ↔ IsGSNC R :=
  let e := commNilQuotientRingEquiv R hn hm
  Iff.trans ⟨isGSNC_of_ringEquiv e, isGSNC_of_ringEquiv e.symm⟩
    (isGSNC_blockToeplitzPairSubring_iff (by omega))

/-- For $n, m \ge 1$, $\mathrm{B}_{n,m}(R)$ is GSNC if and only if $R$ is GSNC. -/
theorem isGSNC_freeNilQuotient_iff {R : Type u} [Ring R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsGSNC (FreeNilQuotient R n m) ↔ IsGSNC R :=
  let e := freeNilQuotientRingEquiv R hn hm
  Iff.trans ⟨isGSNC_of_ringEquiv e, isGSNC_of_ringEquiv e.symm⟩
    (isGSNC_wangUpperSubring_iff (by omega))

/-- For $n \ge 2$, $\mathrm{C}_n(R)$ is GSNC if and only if $R$ is GSNC. -/
theorem isGSNC_alternatingNilQuotient_iff {R : Type u} [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    IsGSNC (AlternatingNilQuotient R n) ↔ IsGSNC R :=
  let e := alternatingNilQuotientRingEquiv R hn
  Iff.trans ⟨isGSNC_of_ringEquiv e, isGSNC_of_ringEquiv e.symm⟩
    (isGSNC_alternatingUpperSubring_iff (by omega))

/-- **Example 4.30**: For any ring $R$ and $n, m \ge 1$, the GSNC property
for $R$, $\mathrm{S}_{n,m}(R)$, $\mathrm{T}_{n,m}(R)$, and $\mathrm{U}_n(R)$ are equivalent. -/
theorem exa3_29_equivalences {R : Type u} [Ring R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (IsGSNC R ↔ IsGSNC (WangUpperSubring R n m)) ∧
    (IsGSNC (WangUpperSubring R n m) ↔ IsGSNC (BlockToeplitzPairSubring R n m)) ∧
    (IsGSNC (BlockToeplitzPairSubring R n m) ↔ IsGSNC (AlternatingUpperSubring R n)) := by
  have h1 := isGSNC_wangUpperSubring_iff (R := R) (n := n) (m := m) (by omega)
  have h2 := isGSNC_blockToeplitzPairSubring_iff (R := R) (n := n) (m := m) (by omega)
  have h3 := isGSNC_alternatingUpperSubring_iff (R := R) (n := n) hn
  exact ⟨h1.symm, h1.trans h2.symm, h2.trans h3.symm⟩

/-- For $n = 0, m = 0$, $\mathrm{S}_{0,0}(R)$, $\mathrm{T}_{0,0}(R)$, and $\mathrm{U}_0(R)$ are
$0 \times 0$ matrix rings (the zero ring) and hence trivially GSNC even when $R =
\mathrm{M}_3(\mathbb{Z}_2)$ is not GSNC. -/
theorem trivial_isGSNC_quotient_matrix_zero :
    IsGSNC (WangUpperSubring (Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 0) ∧
    IsGSNC (BlockToeplitzPairSubring (Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 0) ∧
    IsGSNC (AlternatingUpperSubring (Matrix (Fin 3) (Fin 3) (ZMod 2)) 0) ∧
    ¬ IsGSNC (Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
  refine ⟨?_, ?_, ?_, not_isGSNC_matrix_three⟩
  · intro A hA; exfalso; apply hA
    have : A = 1 := Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)
    rw [this]; exact isUnit_one
  · intro A hA; exfalso; apply hA
    have : A = 1 := Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)
    rw [this]; exact isUnit_one
  · intro A hA; exfalso; apply hA
    have : A = 1 := Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)
    rw [this]; exact isUnit_one

end Exa3_29Section

end Papers.arxiv_2404_10651
