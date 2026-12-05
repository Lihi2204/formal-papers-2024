module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Ye. Minaiev, O. O. Pypka, and
I. V. Shyshenko, "On some relationships between the center and the derived subalgebra in
Poisson (2-3)-algebras", arXiv:2404.17741 (v1), https://arxiv.org/abs/2404.17741v1.
Original paper copyright (c) 2024 P. Ye. Minaiev, O. O. Pypka, and I. V. Shyshenko, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.NambuPoisson.Basic
public import PaperLib.Algebra.Lie.NambuPoisson.Examples
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Analogue of the Schur Theorem for Poisson $(2\text{-}3)$-Algebras

This module formalizes Section 3 ("Analogue of Schur theorem for Poisson (2-3)-algebras") of
P. Ye. Minaiev, O. O. Pypka, and I. V. Shyshenko, *On some relationships between the center and
the derived subalgebra in Poisson (2-3)-algebras* (`arXiv:2404.17741v1`,
`main.tex`, lines 488–529):

1. **Central-quotient basis spanning and dimension bound for Filippov $3$-Lie algebras**:
   When $L / \zeta(L)$ admits a `Fin d`-basis lifted by $e_1, \dots, e_d \in L$, the derived ideal
   $[L, L, L]$ is spanned over $F$ by $\{[u_1, u_2, u_3] \mid u_j \in \{e_1, \dots, e_d\}\}$ and,
   by $S_3$ skew-symmetry and alternation, by the $\binom{d}{3}$ strictly ordered triples
   $[e_i, e_j, e_k]$ ($i < j < k$). Consequently $\dim_F [L, L, L] \le \binom{d}{3}$.
2. **Explicit Schur ideal and Schur-type theorem for Poisson $(2\text{-}3)$-algebras**:
   For any (not-necessarily-unital, characteristic-free) Poisson $(2\text{-}3)$-algebra $P$ over a
   field $F$, the associative ideal $K = [P, P, P] + [P, P, P] \cdot P$ (`schurIdeal F P`) is the
   least `NambuPoissonIdeal` of $P$ with abelian quotient $P / K$. Using the Leibniz absorption
   identity $z \cdot [x, y, w] = [x, y, w \cdot z]$ for $z \in \zeta(P)$, when
   $\dim_F (P / \zeta(P)) = d$ is finite, $K$ is spanned as an $F$-vector space by the
   $(d + 1)\binom{d}{3}$ elements $[e_i, e_j, e_k]$ and $e_s \cdot [e_i, e_j, e_k]$
   ($1 \le s \le d$, $1 \le i < j < k \le d$), yielding
   $$\dim_F K \le (d + 1)\binom{d}{3} = \frac{d(d^2 - 1)(d - 2)}{6}.$$

## Main declarations

* `Lie3Algebra.derivedIdeal_eq_span_range_basis_triples`,
  `Lie3Algebra.derivedIdeal_eq_span_fin_basis_triples`,
  `Lie3Algebra.derivedIdeal_eq_span_strictMono_fin_triples`: spanning of $[L, L, L]$ by arbitrary
  and strictly increasing central-quotient basis-lift triples.
* `Lie3Algebra.finite_and_finrank_derivedIdeal_le_choose_three`,
  `Lie3Algebra.derivedIdeal_eq_bot_of_codim_center_le_two`: finite-dimensionality and
  $\binom{d}{3}$ dimension bound on $[L, L, L]$ when $\dim_F (L / \zeta(L)) = d$.
* `NambuPoissonAlgebra.schurIdeal`, `NambuPoissonAlgebra.derivedIdeal_le_schurIdeal`,
  `NambuPoissonAlgebra.isLie3Abelian_quotient_schurIdeal`,
  `NambuPoissonAlgebra.isLeast_schurIdeal_abelian_quotient`,
  `NambuPoissonAlgebra.finrank_schurIdeal_le_of_isLie3Abelian_quotient`,
  `NambuPoissonAlgebra.schurIdeal_toSubmodule_eq_mulSubmodule_top`: the canonical Schur ideal
  $[P, P, P] + [P, P, P] \cdot P$, its universal minimality among ideals with abelian quotient, and
  its coincidence with $[P, P, P] \cdot P$ in the unital case.
* `NambuPoissonAlgebra.center_mul_lie3_eq`,
  `NambuPoissonAlgebra.schurIdeal_toSubmodule_eq_span_of_basis`,
  `NambuPoissonAlgebra.schurIdeal_toSubmodule_eq_span_of_isCompl_basis`: central Leibniz absorption
  and explicit vector-space spanning of `schurIdeal F P` by $[e_i, e_j, e_k]$ and
  $e_s \cdot [e_i, e_j, e_k]$ ($i < j < k$).
* `NambuPoissonAlgebra.schur_codim_bound_eq_rat`,
  `NambuPoissonAlgebra.finite_schurIdeal_of_codim_center`,
  `NambuPoissonAlgebra.finrank_schurIdeal_le_choose_of_codim_center`,
  `NambuPoissonAlgebra.finrank_schurIdeal_rat_le_of_codim_center`,
  `NambuPoissonAlgebra.exists_finite_ideal_abelian_quotient_of_codim_center`,
  `NambuPoissonAlgebra.schurIdeal_eq_bot_of_codim_center_le_two`,
  `NambuPoissonAlgebra.isLie3Abelian_of_codim_center_le_two`,
  `NambuPoissonAlgebra.infCodimThreeNambu_schur_witness`: rational polynomial identity, concrete
  dimension bounds on `schurIdeal F P`, main Schur-type existence theorem, automatic abelianness
  when $\dim_F (P / \zeta(P)) \le 2$, and infinite-dimensional non-abelian instantiation at $d = 3$.

## Source correspondence

From `main.tex` (Section 3, lines 488–529):
* Lemma 3.1 (`\label{L3.1}`, lines 489–499):
  `Lie3Algebra.derivedIdeal_eq_span_range_basis_triples`,
  `Lie3Algebra.derivedIdeal_eq_span_fin_basis_triples`,
  `Lie3Algebra.derivedIdeal_eq_span_strictMono_fin_triples`,
  `Lie3Algebra.finite_and_finrank_derivedIdeal_le_choose_three`,
  `Lie3Algebra.derivedIdeal_eq_bot_of_codim_center_le_two`.
* Theorem 3.2 (`\label{T3.2}`, lines 501–528):
  `NambuPoissonAlgebra.schurIdeal`,
  `NambuPoissonAlgebra.schurIdeal_toSubmodule_eq_mulSubmodule_top`,
  `NambuPoissonAlgebra.derivedIdeal_le_schurIdeal`,
  `NambuPoissonAlgebra.isLie3Abelian_quotient_schurIdeal`,
  `NambuPoissonAlgebra.center_mul_lie3_eq` (line 516),
  `NambuPoissonAlgebra.schurIdeal_toSubmodule_eq_span_of_basis` (line 520),
  `NambuPoissonAlgebra.schurIdeal_toSubmodule_eq_span_of_isCompl_basis` (lines 504, 520),
  `NambuPoissonAlgebra.schur_codim_bound_eq_rat` (lines 522–523),
  `NambuPoissonAlgebra.finite_schurIdeal_of_codim_center`,
  `NambuPoissonAlgebra.finrank_schurIdeal_le_choose_of_codim_center`,
  `NambuPoissonAlgebra.finrank_schurIdeal_rat_le_of_codim_center`,
  `NambuPoissonAlgebra.exists_finite_ideal_abelian_quotient_of_codim_center`,
  `NambuPoissonAlgebra.schurIdeal_eq_bot_of_codim_center_le_two`,
  `NambuPoissonAlgebra.isLie3Abelian_of_codim_center_le_two`,
  `NambuPoissonAlgebra.infCodimThreeNambu_schur_witness`.

## Formalization notes

Under the standing unitality reduction from Proposition 2.3 (`line 344`), the associative ideal
generated by $[P, P, P]$ coincides with $[P, P, P] \cdot P$
(`schurIdeal_toSubmodule_eq_mulSubmodule_top`). Defining `NambuPoissonAlgebra.schurIdeal F P` with
underlying submodule $[P, P, P] + [P, P, P] \cdot P$ establishes Theorem 3.2 directly for all
(unital or non-unital) Poisson $(2\text{-}3)$-algebras without requiring a multiplicative identity.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped TernaryBracket IsNambuPoissonAlgebra

/-! ### Combinatorial Indexing of Strictly Ordered Triples in `Fin d` -/

section CombinatorialHelpers

private abbrev FinTripleSet (d : ℕ) : Finset (Finset (Fin d)) :=
  Finset.powersetCard 3 Finset.univ

private def strictMonoTripleGen {α : Type*} {d : ℕ} (g : Fin d → Fin d → Fin d → α)
    (t : FinTripleSet d) : α :=
  let ht : t.1.card = 3 := (Finset.mem_powersetCard.mp t.2).2
  let emb := t.1.orderEmbOfFin ht
  g (emb 0) (emb 1) (emb 2)

private lemma range_strictMonoTripleGen_eq {α : Type*} {d : ℕ} (g : Fin d → Fin d → Fin d → α) :
    Set.range (strictMonoTripleGen g) =
      {x : α | ∃ i j k : Fin d, i < j ∧ j < k ∧ g i j k = x} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    let ht : t.1.card = 3 := (Finset.mem_powersetCard.mp t.2).2
    let emb := t.1.orderEmbOfFin ht
    exact ⟨emb 0, emb 1, emb 2, emb.strictMono (by decide : (0 : Fin 3) < 1),
      emb.strictMono (by decide : (1 : Fin 3) < 2), rfl⟩
  · rintro ⟨i, j, k, hij, hjk, rfl⟩
    have hik : i < k := hij.trans hjk
    let s : Finset (Fin d) := {i, j, k}
    have hi_notMem : i ∉ ({j, k} : Finset (Fin d)) := by simp [hij.ne, hik.ne]
    have hj_notMem : j ∉ ({k} : Finset (Fin d)) := by simp [hjk.ne]
    have hs_card : s.card = 3 := by
      change (insert i (insert j ({k} : Finset (Fin d)))).card = 3
      rw [Finset.card_insert_of_notMem hi_notMem, Finset.card_insert_of_notMem hj_notMem,
        Finset.card_singleton]
    have hs_mem : s ∈ FinTripleSet d :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩
    let f : Fin 3 → Fin d := ![i, j, k]
    have hfs : ∀ a : Fin 3, f a ∈ s := fun a ↦ by fin_cases a <;> simp [f, s]
    have hmono : StrictMono f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact hij | exact hik | exact hjk | nomatch hab
    have hf_eq : f = ⇑(s.orderEmbOfFin hs_card) :=
      Finset.orderEmbOfFin_unique hs_card hfs hmono
    refine ⟨⟨s, hs_mem⟩, ?_⟩
    dsimp only [strictMonoTripleGen]
    rw [(congrFun hf_eq 0).symm, (congrFun hf_eq 1).symm, (congrFun hf_eq 2).symm]
    rfl

private lemma card_finTripleSet (d : ℕ) : Fintype.card (FinTripleSet d) = d.choose 3 := by
  rw [Fintype.card_coe, FinTripleSet, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma choose_two_rat (d : ℕ) :
    (d.choose 2 : ℚ) = (d : ℚ) * ((d : ℚ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; rw [ih]; ring

private lemma choose_three_rat (d : ℕ) :
    (d.choose 3 : ℚ) = (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) - 2) / 6 := by
  induction d with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ]; push_cast; rw [ih, choose_two_rat]; ring

end CombinatorialHelpers

/-! ### 1. Central-Quotient Basis Spanning and Dimension Bound for $3$-Lie Algebras -/

namespace Lie3Algebra

open PaperLib.Lie3Algebra

section Lie3DerivedSpan

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
  [TernaryBracket L] [IsLie3Algebra F L]

private def idealLinearEquivSubmodule (I : Lie3Ideal F L) : I ≃ₗ[F] I.toSubmodule where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Over a field `F`, if `b` is a `Fin d`-basis of the central quotient `L ⧸ center F L` lifted by
`e : Fin d → L`, then the derived ideal of `L` is spanned over `F` by all indexed triples
`⁅e i, e j, e k⁆` (`i, j, k : Fin d`). -/
theorem derivedIdeal_eq_span_fin_basis_triples {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) F (L ⧸ center F L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center F L) (e i) = b i) :
    (derivedIdeal F L).toSubmodule =
      Submodule.span F {x : L | ∃ i j k : Fin d, ⁅e i, e j, e k⁆ = x} :=
  derivedIdeal_toSubmodule_eq_span_of_basis b he

/-- Over a field `F`, if `b` is a `Fin d`-basis of the central quotient `L ⧸ center F L` lifted by
`e : Fin d → L`, then the derived ideal `[L, L, L]` is spanned over `F` by the elements
`⁅u₁, u₂, u₃⁆` with `u₁, u₂, u₃ ∈ Set.range e`. -/
theorem derivedIdeal_eq_span_range_basis_triples {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) F (L ⧸ center F L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center F L) (e i) = b i) :
    (derivedIdeal F L).toSubmodule =
      Submodule.span F
        {x : L | ∃ u₁ ∈ Set.range e, ∃ u₂ ∈ Set.range e, ∃ u₃ ∈ Set.range e,
          ⁅u₁, u₂, u₃⁆ = x} := by
  rw [derivedIdeal_eq_span_fin_basis_triples b he]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨i, j, k, h⟩ ↦ ⟨e i, ⟨i, rfl⟩, e j, ⟨j, rfl⟩, e k, ⟨k, rfl⟩, h⟩,
    fun ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, _, ⟨k, rfl⟩, h⟩ ↦ ⟨i, j, k, h⟩⟩

/-- Over a field `F`, if `b` is a `Fin d`-basis of `L ⧸ center F L` lifted by `e : Fin d → L`,
then by $S_3$ skew-symmetry and alternation the derived ideal `[L, L, L]` is spanned over `F` by
the strictly ordered triples `⁅e i, e j, e k⁆` with `i < j < k` in `Fin d`. -/
theorem derivedIdeal_eq_span_strictMono_fin_triples {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) F (L ⧸ center F L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center F L) (e i) = b i) :
    (derivedIdeal F L).toSubmodule =
      Submodule.span F {x : L | ∃ i j k : Fin d, i < j ∧ j < k ∧ ⁅e i, e j, e k⁆ = x} :=
  derivedIdeal_toSubmodule_eq_span_strictMono_of_basis b he

/-- If the central quotient `L ⧸ center F L` of a Filippov $3$-Lie algebra `L` over a field `F` is
finite-dimensional of dimension `d`, then the derived ideal `derivedIdeal F L` is
finite-dimensional and has dimension at most `d.choose 3`. -/
theorem finite_and_finrank_derivedIdeal_le_choose_three {d : ℕ}
    (hfin : Module.Finite F (L ⧸ center F L))
    (hd : Module.finrank F (L ⧸ center F L) = d) :
    Module.Finite F (derivedIdeal F L) ∧
      Module.finrank F (derivedIdeal F L) ≤ d.choose 3 := by
  have : Module.Finite F (L ⧸ center F L) := hfin
  let b : Module.Basis (Fin d) F (L ⧸ center F L) :=
    Module.finBasisOfFinrankEq F (L ⧸ center F L) hd
  let hsurj := Lie3Ideal.Quotient.mk_surjective (center F L)
  let e : Fin d → L := fun i ↦ Function.surjInv hsurj (b i)
  have he : ∀ i, Lie3Ideal.Quotient.mk (center F L) (e i) = b i :=
    fun i ↦ Function.surjInv_eq hsurj (b i)
  let gen : FinTripleSet d → L := strictMonoTripleGen fun i j k ↦ ⁅e i, e j, e k⁆
  have hspan : (derivedIdeal F L).toSubmodule = Submodule.span F (Set.range gen) := by
    rw [derivedIdeal_eq_span_strictMono_fin_triples b he, range_strictMonoTripleGen_eq]
  have hfin_sub : Module.Finite F (derivedIdeal F L).toSubmodule := by
    rw [hspan]
    exact Module.Finite.span_of_finite F (Set.finite_range gen)
  have hle_sub : Module.finrank F (derivedIdeal F L).toSubmodule ≤ d.choose 3 := by
    rw [hspan]
    exact (finrank_range_le_card gen).trans_eq (card_finTripleSet d)
  let eqv := idealLinearEquivSubmodule (F := F) (derivedIdeal F L)
  exact ⟨Module.Finite.equiv eqv.symm, eqv.finrank_eq.trans_le hle_sub⟩

/-- If the central quotient `L ⧸ center F L` of a Filippov $3$-Lie algebra over a field `F` is
finite-dimensional of dimension at most `2`, then its derived ideal is `⊥`. -/
theorem derivedIdeal_eq_bot_of_codim_center_le_two
    (hfin : Module.Finite F (L ⧸ center F L))
    (hd : Module.finrank F (L ⧸ center F L) ≤ 2) :
    derivedIdeal F L = ⊥ := by
  have : Module.Finite F (L ⧸ center F L) := hfin
  let b := Module.finBasis F (L ⧸ center F L)
  have hab : IsLie3Abelian L := isLie3Abelian_of_basis_le_two b hd
  exact (isLie3Abelian_iff_derivedIdeal_eq_bot (R := F)).mp hab

end Lie3DerivedSpan

end Lie3Algebra

/-! ### 2. Explicit Schur Ideal and Schur Theorem for Poisson $(2\text{-}3)$-Algebras -/

namespace NambuPoissonAlgebra

open PaperLib.NambuPoissonAlgebra PaperLib.IsNambuPoissonAlgebra

section SchurIdealConstruction

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [TernaryBracket P] [IsNambuPoissonAlgebra F P]

private def rightMulLinearMap (y : P) : P →ₗ[F] P where
  toFun x := x * y
  map_add' a b := add_mul a b y
  map_smul' r a := smul_mul_assoc r a y

private lemma mul_mem_mulSubmodule_top_right {A : Submodule F P} {m : P}
    (hm : m ∈ mulSubmodule F A ⊤) (y : P) :
    m * y ∈ mulSubmodule F A ⊤ := by
  have hle : mulSubmodule F A ⊤ ≤
      (mulSubmodule F A ⊤).comap (rightMulLinearMap (F := F) y) :=
    mulSubmodule_le.mpr fun a ha b _ ↦ by
      change (a * b) * y ∈ mulSubmodule F A ⊤
      rw [mul_assoc]
      exact mul_mem_mulSubmodule ha trivial
  exact hle hm

private def idealLinearEquivSubmodule (K : NambuPoissonIdeal F P) : K ≃ₗ[F] K.toSubmodule where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

variable (F P) in
/-- The Schur ideal `[P, P, P] + [P, P, P] · P` of a Poisson $(2\text{-}3)$-algebra `P` over a
field `F`: the associative-algebra ideal generated by the derived $3$-Lie ideal `[P, P, P]`,
bundled as a `NambuPoissonIdeal F P`. -/
def schurIdeal : NambuPoissonIdeal F P where
  toSubmodule :=
    (Lie3Algebra.derivedIdeal F P).toSubmodule +
      mulSubmodule F (Lie3Algebra.derivedIdeal F P).toSubmodule ⊤
  mul_mem_right' {x} y hx := by
    let D := (Lie3Algebra.derivedIdeal F P).toSubmodule
    let M := mulSubmodule F D ⊤
    change x * y ∈ D ⊔ M
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, m, hm, rfl⟩
    rw [add_mul]
    exact add_mem (Submodule.mem_sup_right (mul_mem_mulSubmodule hu trivial))
      (Submodule.mem_sup_right (mul_mem_mulSubmodule_top_right hm y))
  lie3_mem' {x} y w _ :=
    Submodule.mem_sup_left (Lie3Algebra.lie3_mem_derivedIdeal x y w)

variable (F P) in
/-- Definitional unfolding of `(schurIdeal F P).toSubmodule`. -/
theorem schurIdeal_def :
    (schurIdeal F P).toSubmodule =
      (Lie3Algebra.derivedIdeal F P).toSubmodule +
        mulSubmodule F (Lie3Algebra.derivedIdeal F P).toSubmodule ⊤ := rfl

@[simp] theorem schurIdeal_toSubmodule :
    (schurIdeal F P).toSubmodule =
      (Lie3Algebra.derivedIdeal F P).toSubmodule +
        mulSubmodule F (Lie3Algebra.derivedIdeal F P).toSubmodule ⊤ := rfl

/-- The derived $3$-Lie ideal `[P, P, P]` is contained in `schurIdeal F P`. -/
theorem derivedIdeal_le_schurIdeal :
    (Lie3Algebra.derivedIdeal F P).toSubmodule ≤ (schurIdeal F P).toSubmodule :=
  le_sup_left

/-- Every ternary bracket `⁅a, b, c⁆` in `P` belongs to `schurIdeal F P`. -/
theorem lie3_mem_schurIdeal (a b c : P) : ⁅a, b, c⁆ ∈ schurIdeal F P :=
  derivedIdeal_le_schurIdeal (Lie3Algebra.lie3_mem_derivedIdeal a b c)

/-- Right products `⁅a, b, c⁆ * x` of ternary brackets with arbitrary elements belong to
`schurIdeal F P`. -/
theorem mul_lie3_mem_schurIdeal_right (a b c x : P) : ⁅a, b, c⁆ * x ∈ schurIdeal F P :=
  (schurIdeal F P).mul_mem_right x (lie3_mem_schurIdeal a b c)

/-- Left products `x * ⁅a, b, c⁆` of arbitrary elements with ternary brackets belong to
`schurIdeal F P`. -/
theorem mul_lie3_mem_schurIdeal_left (x a b c : P) : x * ⁅a, b, c⁆ ∈ schurIdeal F P :=
  (schurIdeal F P).mul_mem_left x (lie3_mem_schurIdeal a b c)

@[simp, grind =] theorem schurIdeal_le_iff {I : NambuPoissonIdeal F P} :
    schurIdeal F P ≤ I ↔ (Lie3Algebra.derivedIdeal F P).toSubmodule ≤ I.toSubmodule := by
  refine ⟨fun h ↦ derivedIdeal_le_schurIdeal.trans h, fun h ↦ ?_⟩
  change (schurIdeal F P).toSubmodule ≤ I.toSubmodule
  rw [schurIdeal_toSubmodule, Submodule.add_eq_sup]
  exact sup_le h (mulSubmodule_le.mpr fun a ha b _ ↦ I.mul_mem_right b (h ha))

/-- A quotient `P ⧸ I` by a `NambuPoissonIdeal` is abelian if and only if `schurIdeal F P ≤ I`. -/
theorem isLie3Abelian_quotient_iff_schurIdeal_le {I : NambuPoissonIdeal F P} :
    IsLie3Abelian (P ⧸ I) ↔ schurIdeal F P ≤ I :=
  NambuPoissonIdeal.Quotient.isLie3Abelian_quotient_iff.trans schurIdeal_le_iff.symm

/-- The quotient `P ⧸ schurIdeal F P` of a Poisson $(2\text{-}3)$-algebra by its Schur ideal is
abelian. -/
theorem isLie3Abelian_quotient_schurIdeal : IsLie3Abelian (P ⧸ schurIdeal F P) :=
  NambuPoissonIdeal.Quotient.isLie3Abelian_quotient_iff.mpr derivedIdeal_le_schurIdeal

/-- Typeclass instance witnessing that `P ⧸ schurIdeal F P` is $3$-Lie abelian. -/
instance instIsLie3AbelianQuotientSchurIdeal : IsLie3Abelian (P ⧸ schurIdeal F P) :=
  isLie3Abelian_quotient_schurIdeal

/-- `schurIdeal F P` is the least `NambuPoissonIdeal` `K` of `P` for which `P ⧸ K` is abelian. -/
theorem isLeast_schurIdeal_abelian_quotient :
    IsLeast {K : NambuPoissonIdeal F P | IsLie3Abelian (P ⧸ K)} (schurIdeal F P) :=
  ⟨isLie3Abelian_quotient_schurIdeal, fun _ hK ↦ isLie3Abelian_quotient_iff_schurIdeal_le.mp hK⟩

/-- `schurIdeal F P` has minimum dimension among all finite-dimensional `NambuPoissonIdeal`s of `P`
with abelian quotient. -/
theorem finrank_schurIdeal_le_of_isLie3Abelian_quotient (K : NambuPoissonIdeal F P)
    [Module.Finite F K] (hab : IsLie3Abelian (P ⧸ K)) :
    Module.Finite F (schurIdeal F P) ∧
      Module.finrank F (schurIdeal F P) ≤ Module.finrank F K := by
  have hle : (schurIdeal F P).toSubmodule ≤ K.toSubmodule :=
    isLie3Abelian_quotient_iff_schurIdeal_le.mp hab
  let eqvS := idealLinearEquivSubmodule (F := F) (schurIdeal F P)
  let eqvK := idealLinearEquivSubmodule (F := F) K
  have hfinK : Module.Finite F K.toSubmodule := Module.Finite.equiv eqvK
  have hfinS : Module.Finite F (schurIdeal F P).toSubmodule :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  refine ⟨Module.Finite.equiv eqvS.symm, ?_⟩
  rw [eqvS.finrank_eq, eqvK.finrank_eq]
  exact Submodule.finrank_mono hle

end SchurIdealConstruction

section UnitalSchurIdeal

/-- In a unital Poisson $(2\text{-}3)$-algebra `P` over a field `F`, the underlying submodule of
`schurIdeal F P` coincides with `mulSubmodule F (Lie3Algebra.derivedIdeal F P).toSubmodule ⊤`
(since every element `u` of `[P, P, P]` satisfies `u = u * 1`). -/
theorem schurIdeal_toSubmodule_eq_mulSubmodule_top {F P : Type*} [Field F] [CommRing P]
    [Algebra F P] [TernaryBracket P] [IsNambuPoissonAlgebra F P] :
    (schurIdeal F P).toSubmodule =
      mulSubmodule F (Lie3Algebra.derivedIdeal F P).toSubmodule ⊤ := by
  rw [schurIdeal_toSubmodule, Submodule.add_eq_sup, sup_eq_right]
  intro u hu
  rw [← mul_one u]
  exact mul_mem_mulSubmodule hu trivial

end UnitalSchurIdeal

/-! ### 3. Central Leibniz Absorption, Basis Spanning, and Main Schur Theorem -/

/-- Rational polynomial identity `((d + 1) * d.choose 3 : ℚ) = d * (d ^ 2 - 1) * (d - 2) / 6`,
valid unconditionally for every natural number `d` (including `d = 0, 1, 2`). -/
theorem schur_codim_bound_eq_rat (d : ℕ) :
    ((d + 1) * d.choose 3 : ℚ) = (d : ℚ) * ((d : ℚ) ^ 2 - 1) * ((d : ℚ) - 2) / 6 := by
  rw [choose_three_rat]
  ring

section SchurSpanningAndBounds

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [TernaryBracket P] [IsNambuPoissonAlgebra F P]

/-- Leibniz absorption identity for central factors: if `z ∈ center F P`, then
`z * ⁅x, y, w⁆ = ⁅x, y, w * z⁆` for all `x, y, w : P`. -/
theorem center_mul_lie3_eq {z : P} (hz : z ∈ center F P) (x y w : P) :
    z * ⁅x, y, w⁆ = ⁅x, y, w * z⁆ := by
  have hz' : z ∈ Lie3Algebra.center F P := Lie3Algebra.mem_center_iff.mpr (mem_center_iff.mp hz)
  rw [leibniz_lie3_right (R := F) x y w z,
    Lie3Algebra.lie3_eq_zero_of_mem_center_right hz' x y, mul_zero, add_zero]

private lemma sub_sum_mem_nambuCenter_of_basis {d : ℕ} {e : Fin d → P}
    (b : Module.Basis (Fin d) F (P ⧸ (center F P).toSubmodule))
    (he : ∀ i, (Submodule.Quotient.mk (e i) : P ⧸ (center F P).toSubmodule) = b i) (x : P) :
    x - ∑ s : Fin d,
      b.equivFun (Submodule.Quotient.mk x : P ⧸ (center F P).toSubmodule) s • e s ∈
        center F P := by
  rw [← NambuPoissonSubalgebra.mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero,
    ← (center F P).toSubmodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
  simp_rw [map_smul, Submodule.mkQ_apply, he]
  exact (b.equivFun.symm_apply_apply _).symm.trans (b.equivFun_symm_apply _)

/-- If `b` is a `Fin d`-basis of `P ⧸ (center F P).toSubmodule` lifted by `e : Fin d → P`, then
`(schurIdeal F P).toSubmodule` is spanned as an `F`-vector space by the elements `⁅e i, e j, e k⁆`
and `e s * ⁅e i, e j, e k⁆` with `s : Fin d` and `i < j < k` in `Fin d`. -/
theorem schurIdeal_toSubmodule_eq_span_of_basis {d : ℕ} {e : Fin d → P}
    (b : Module.Basis (Fin d) F (P ⧸ (center F P).toSubmodule))
    (he : ∀ i, (Submodule.Quotient.mk (e i) : P ⧸ (center F P).toSubmodule) = b i) :
    (schurIdeal F P).toSubmodule =
      Submodule.span F
        ({x : P | ∃ i j k : Fin d, i < j ∧ j < k ∧ ⁅e i, e j, e k⁆ = x} ∪
         {x : P | ∃ s i j k : Fin d, i < j ∧ j < k ∧ e s * ⁅e i, e j, e k⁆ = x}) := by
  let S₁ : Set P := {x : P | ∃ i j k : Fin d, i < j ∧ j < k ∧ ⁅e i, e j, e k⁆ = x}
  let S₂ : Set P := {x : P | ∃ s i j k : Fin d, i < j ∧ j < k ∧ e s * ⁅e i, e j, e k⁆ = x}
  let G : Submodule F P := Submodule.span F (S₁ ∪ S₂)
  let qeq : (P ⧸ (center F P).toSubmodule) ≃ₗ[F] (P ⧸ Lie3Algebra.center F P) :=
    (Submodule.quotEquivOfEq (center F P).toSubmodule (Lie3Algebra.center F P).toSubmodule
      center_toSubmodule).trans (Lie3Ideal.Quotient.linearEquiv (Lie3Algebra.center F P)).symm
  let b' : Module.Basis (Fin d) F (P ⧸ Lie3Algebra.center F P) := b.map qeq
  have he' : ∀ i, Lie3Ideal.Quotient.mk (Lie3Algebra.center F P) (e i) = b' i := fun i ↦ by
    change Lie3Ideal.Quotient.mk (Lie3Algebra.center F P) (e i) = qeq (b i)
    rw [← he i]
    dsimp only [qeq]
    rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, Lie3Ideal.Quotient.linearEquiv_symm_mk]
  have hD : (Lie3Algebra.derivedIdeal F P).toSubmodule = Submodule.span F S₁ :=
    Lie3Algebra.derivedIdeal_eq_span_strictMono_fin_triples b' he'
  have hS₁_le : Submodule.span F S₁ ≤ G := Submodule.span_mono Set.subset_union_left
  apply le_antisymm
  · rw [schurIdeal_toSubmodule, Submodule.add_eq_sup]
    refine sup_le (hD.trans_le hS₁_le) (mulSubmodule_le.mpr fun u hu x _ ↦ ?_)
    have hspan_le : Submodule.span F S₁ ≤ G.comap (rightMulLinearMap (F := F) x) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, j, k, hij, hjk, rfl⟩
      change ⁅e i, e j, e k⁆ * x ∈ G
      let c := b.equivFun (Submodule.Quotient.mk x : P ⧸ (center F P).toSubmodule)
      let x' := ∑ s : Fin d, c s • e s
      let zx := x - x'
      have hzx : zx ∈ center F P := sub_sum_mem_nambuCenter_of_basis b he x
      rw [(add_sub_cancel x' x).symm, mul_add, mul_comm ⁅e i, e j, e k⁆ zx,
        center_mul_lie3_eq hzx (e i) (e j) (e k)]
      refine add_mem ?_ (hS₁_le (hD ▸ Lie3Algebra.lie3_mem_derivedIdeal (e i) (e j) (e k * zx)))
      dsimp only [x']
      rw [Finset.mul_sum]
      refine Submodule.sum_mem G fun s _ ↦ ?_
      rw [mul_smul_comm, mul_comm ⁅e i, e j, e k⁆ (e s)]
      exact Submodule.smul_mem G (c s)
        (Submodule.subset_span (Or.inr ⟨s, i, j, k, hij, hjk, rfl⟩))
    exact hspan_le (hD ▸ hu)
  · rw [Submodule.span_le]
    rintro x (⟨i, j, k, _, _, rfl⟩ | ⟨s, i, j, k, _, _, rfl⟩)
    · exact lie3_mem_schurIdeal (e i) (e j) (e k)
    · exact mul_lie3_mem_schurIdeal_left (e s) (e i) (e j) (e k)

/-- Direct-complement formulation of `schurIdeal_toSubmodule_eq_span_of_basis`: if
`P = center F P ⊕ A` as `F`-subspaces (`IsCompl (center F P).toSubmodule A`) and `bA` is a
`Fin d`-basis of `A`, then `(schurIdeal F P).toSubmodule` is spanned by `⁅bA i, bA j, bA k⁆` and
`(bA s : P) * ⁅bA i, bA j, bA k⁆` with `i < j < k` in `Fin d`. -/
theorem schurIdeal_toSubmodule_eq_span_of_isCompl_basis {A : Submodule F P}
    (hA : IsCompl (center F P).toSubmodule A) {d : ℕ} (bA : Module.Basis (Fin d) F A) :
    (schurIdeal F P).toSubmodule =
      Submodule.span F
        ({x : P | ∃ i j k : Fin d, i < j ∧ j < k ∧ ⁅(bA i : P), (bA j : P), (bA k : P)⁆ = x} ∪
         {x : P | ∃ s i j k : Fin d, i < j ∧ j < k ∧
            (bA s : P) * ⁅(bA i : P), (bA j : P), (bA k : P)⁆ = x}) := by
  let b : Module.Basis (Fin d) F (P ⧸ (center F P).toSubmodule) :=
    bA.map ((center F P).toSubmodule.quotientEquivOfIsCompl A hA).symm
  have he : ∀ i, (Submodule.Quotient.mk (bA i : P) : P ⧸ (center F P).toSubmodule) = b i :=
    fun _ ↦ rfl
  exact schurIdeal_toSubmodule_eq_span_of_basis b he

private def schurGenFamily {Q : Type*} [Mul Q] [TernaryBracket Q] {d : ℕ} (e : Fin d → Q) :
    Option (Fin d) × FinTripleSet d → Q
  | (none, t) => strictMonoTripleGen (fun i j k ↦ ⁅e i, e j, e k⁆) t
  | (some s, t) => e s * strictMonoTripleGen (fun i j k ↦ ⁅e i, e j, e k⁆) t

private lemma range_schurGenFamily_eq {Q : Type*} [Mul Q] [TernaryBracket Q] {d : ℕ}
    (e : Fin d → Q) :
    Set.range (schurGenFamily e) =
      {x : Q | ∃ i j k : Fin d, i < j ∧ j < k ∧ ⁅e i, e j, e k⁆ = x} ∪
      {x : Q | ∃ s i j k : Fin d, i < j ∧ j < k ∧ e s * ⁅e i, e j, e k⁆ = x} := by
  have htriple := range_strictMonoTripleGen_eq (fun i j k : Fin d ↦ ⁅e i, e j, e k⁆)
  refine Set.ext fun x ↦ ?_
  simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred_eq, Prod.exists, Option.exists]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨s, t, rfl⟩)
    · exact Or.inl (Set.ext_iff.mp htriple _ |>.mp ⟨t, rfl⟩)
    · rcases (Set.ext_iff.mp htriple _).mp ⟨t, rfl⟩ with ⟨i, j, k, hij, hjk, h_eq⟩
      exact Or.inr ⟨s, i, j, k, hij, hjk, congrArg (e s * ·) h_eq⟩
  · rintro (h | ⟨s, i, j, k, hij, hjk, rfl⟩)
    · exact Or.inl ((Set.ext_iff.mp htriple _).mpr h)
    · rcases (Set.ext_iff.mp htriple _).mpr ⟨i, j, k, hij, hjk, rfl⟩ with ⟨t, ht⟩
      exact Or.inr ⟨s, t, congrArg (e s * ·) ht⟩

private lemma schurIdeal_span_range_of_basis {d : ℕ}
    (b : Module.Basis (Fin d) F (P ⧸ (center F P).toSubmodule)) :
    ∃ gen : Option (Fin d) × FinTripleSet d → P,
      (schurIdeal F P).toSubmodule = Submodule.span F (Set.range gen) := by
  let hsurj := Submodule.Quotient.mk_surjective (center F P).toSubmodule
  let e : Fin d → P := fun i ↦ Function.surjInv hsurj (b i)
  have he : ∀ i, (Submodule.Quotient.mk (e i) : P ⧸ (center F P).toSubmodule) = b i :=
    fun i ↦ Function.surjInv_eq hsurj (b i)
  refine ⟨schurGenFamily e, ?_⟩
  rw [schurIdeal_toSubmodule_eq_span_of_basis b he, range_schurGenFamily_eq]

/-- If the center `center F P` of a Poisson $(2\text{-}3)$-algebra `P` over a field `F` has finite
codimension, then `schurIdeal F P` is finite-dimensional over `F`. -/
theorem finite_schurIdeal_of_codim_center
    (hfin : Module.Finite F (P ⧸ (center F P).toSubmodule)) :
    Module.Finite F (schurIdeal F P) := by
  have : Module.Finite F (P ⧸ (center F P).toSubmodule) := hfin
  let b := Module.finBasis F (P ⧸ (center F P).toSubmodule)
  obtain ⟨gen, hspan⟩ := schurIdeal_span_range_of_basis b
  have hfin_sub : Module.Finite F (schurIdeal F P).toSubmodule := by
    rw [hspan]
    exact Module.Finite.span_of_finite F (Set.finite_range gen)
  exact Module.Finite.equiv (idealLinearEquivSubmodule (F := F) (schurIdeal F P)).symm

/-- If the center `center F P` of a Poisson $(2\text{-}3)$-algebra `P` over a field `F` has finite
codimension `d`, then `Module.finrank F (schurIdeal F P) ≤ (d + 1) * d.choose 3`. -/
theorem finrank_schurIdeal_le_choose_of_codim_center {d : ℕ}
    (hfin : Module.Finite F (P ⧸ (center F P).toSubmodule))
    (hd : Module.finrank F (P ⧸ (center F P).toSubmodule) = d) :
    Module.finrank F (schurIdeal F P) ≤ (d + 1) * d.choose 3 := by
  have : Module.Finite F (P ⧸ (center F P).toSubmodule) := hfin
  let b : Module.Basis (Fin d) F (P ⧸ (center F P).toSubmodule) :=
    Module.finBasisOfFinrankEq F (P ⧸ (center F P).toSubmodule) hd
  obtain ⟨gen, hspan⟩ := schurIdeal_span_range_of_basis b
  have hcard : Fintype.card (Option (Fin d) × FinTripleSet d) = (d + 1) * d.choose 3 := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, card_finTripleSet]
  have hle_sub : Module.finrank F (schurIdeal F P).toSubmodule ≤ (d + 1) * d.choose 3 := by
    rw [hspan]
    exact (finrank_range_le_card gen).trans_eq hcard
  exact (idealLinearEquivSubmodule (F := F) (schurIdeal F P)).finrank_eq.trans_le hle_sub

/-- Rational polynomial dimension bound on `schurIdeal F P` when `center F P` has finite
codimension `d`: `(Module.finrank F (schurIdeal F P) : ℚ) ≤ d * (d ^ 2 - 1) * (d - 2) / 6`. -/
theorem finrank_schurIdeal_rat_le_of_codim_center {d : ℕ}
    (hfin : Module.Finite F (P ⧸ (center F P).toSubmodule))
    (hd : Module.finrank F (P ⧸ (center F P).toSubmodule) = d) :
    (Module.finrank F (schurIdeal F P) : ℚ) ≤
      (d : ℚ) * ((d : ℚ) ^ 2 - 1) * ((d : ℚ) - 2) / 6 := by
  have hnat : (Module.finrank F (schurIdeal F P) : ℚ) ≤ ((d + 1) * d.choose 3 : ℚ) := by
    exact_mod_cast finrank_schurIdeal_le_choose_of_codim_center hfin hd
  exact hnat.trans_eq (schur_codim_bound_eq_rat d)

/-- Analogue of the Schur theorem for Poisson $(2\text{-}3)$-algebras: if the center of a Poisson
$(2\text{-}3)$-algebra `P` over a field `F` has finite codimension `d`, then `P` contains a
finite-dimensional `NambuPoissonIdeal` `K` of dimension at most `d * (d ^ 2 - 1) * (d - 2) / 6`
such that the quotient `P ⧸ K` is abelian. -/
theorem exists_finite_ideal_abelian_quotient_of_codim_center {d : ℕ}
    (hfin : Module.Finite F (P ⧸ (center F P).toSubmodule))
    (hd : Module.finrank F (P ⧸ (center F P).toSubmodule) = d) :
    ∃ K : NambuPoissonIdeal F P,
      Module.Finite F K ∧
      (Module.finrank F K : ℚ) ≤
        (d : ℚ) * ((d : ℚ) ^ 2 - 1) * ((d : ℚ) - 2) / 6 ∧
      IsLie3Abelian (P ⧸ K) :=
  ⟨schurIdeal F P,
   finite_schurIdeal_of_codim_center hfin,
   finrank_schurIdeal_rat_le_of_codim_center hfin hd,
   isLie3Abelian_quotient_schurIdeal⟩

/-- If the center `center F P` of a Poisson $(2\text{-}3)$-algebra `P` over a field `F` has finite
codimension at most `2`, then `schurIdeal F P = ⊥`. -/
theorem schurIdeal_eq_bot_of_codim_center_le_two
    (hfin : Module.Finite F (P ⧸ (center F P).toSubmodule))
    (hd : Module.finrank F (P ⧸ (center F P).toSubmodule) ≤ 2) :
    schurIdeal F P = ⊥ := by
  have : Module.Finite F (P ⧸ (center F P).toSubmodule) := hfin
  let b := Module.finBasis F (P ⧸ (center F P).toSubmodule)
  let hsurj := Submodule.Quotient.mk_surjective (center F P).toSubmodule
  let e := fun i ↦ Function.surjInv hsurj (b i)
  have he : ∀ i, (Submodule.Quotient.mk (e i) : P ⧸ (center F P).toSubmodule) = b i :=
    fun i ↦ Function.surjInv_eq hsurj (b i)
  have hno_triple : ∀ i j k : Fin (Module.finrank F (P ⧸ (center F P).toSubmodule)),
      i < j → j < k → False := fun i j k hij hjk ↦ by
    have h1 : 1 ≤ j.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.val) hij)
    have h2 : 2 ≤ k.val := Nat.le_trans (Nat.succ_le_succ h1) (Nat.succ_le_of_lt hjk)
    have h3 : 3 ≤ Module.finrank F (P ⧸ (center F P).toSubmodule) :=
      Nat.le_trans (Nat.succ_le_succ h2) (Nat.succ_le_of_lt k.isLt)
    exact Nat.not_succ_le_self 2 (Nat.le_trans h3 hd)
  rw [← NambuPoissonIdeal.toSubmodule_inj, NambuPoissonIdeal.bot_toSubmodule,
    schurIdeal_toSubmodule_eq_span_of_basis b he, Submodule.span_eq_bot]
  rintro x (⟨i, j, k, hij, hjk, _⟩ | ⟨_, i, j, k, hij, hjk, _⟩)
  · exact False.elim (hno_triple i j k hij hjk)
  · exact False.elim (hno_triple i j k hij hjk)

/-- If the center `center F P` of a Poisson $(2\text{-}3)$-algebra `P` over a field `F` has finite
codimension at most `2`, then `schurIdeal F P = ⊥` and `P` is itself $3$-Lie abelian. -/
theorem isLie3Abelian_of_codim_center_le_two
    (hfin : Module.Finite F (P ⧸ (center F P).toSubmodule))
    (hd : Module.finrank F (P ⧸ (center F P).toSubmodule) ≤ 2) :
    schurIdeal F P = ⊥ ∧ IsLie3Abelian P := by
  have hbot := schurIdeal_eq_bot_of_codim_center_le_two hfin hd
  refine ⟨hbot, isLie3Abelian_iff.mpr fun a b c ↦ ?_⟩
  have hmem : ⁅a, b, c⁆ ∈ schurIdeal F P := lie3_mem_schurIdeal a b c
  rwa [hbot, NambuPoissonIdeal.mem_bot] at hmem

end SchurSpanningAndBounds

section IntendedDomainWitness

/-- Over any field `F` (arbitrary characteristic), `InfCodimThreeNambu F` is an infinite-dimensional
non-abelian Poisson $(2\text{-}3)$-algebra whose center has exact finite codimension `3`, and its
canonical Schur ideal `schurIdeal F (InfCodimThreeNambu F)` is nonzero, finite-dimensional of
dimension at most `4`, and yields an abelian quotient. -/
theorem infCodimThreeNambu_schur_witness (F : Type*) [Field F] :
    ¬ Module.Finite F (InfCodimThreeNambu F) ∧
    ¬ IsLie3Abelian (InfCodimThreeNambu F) ∧
    Module.Finite F
      (InfCodimThreeNambu F ⧸ (center F (InfCodimThreeNambu F)).toSubmodule) ∧
    Module.finrank F
      (InfCodimThreeNambu F ⧸ (center F (InfCodimThreeNambu F)).toSubmodule) = 3 ∧
    schurIdeal F (InfCodimThreeNambu F) ≠ ⊥ ∧
    Module.Finite F (schurIdeal F (InfCodimThreeNambu F)) ∧
    (Module.finrank F (schurIdeal F (InfCodimThreeNambu F)) : ℚ) ≤ 4 ∧
    IsLie3Abelian (InfCodimThreeNambu F ⧸ schurIdeal F (InfCodimThreeNambu F)) := by
  refine ⟨InfCodimThreeNambu.not_module_finite, InfCodimThreeNambu.not_isLie3Abelian,
    InfCodimThreeNambu.finite_quotient_center, InfCodimThreeNambu.finrank_quotient_center,
    ?_, finite_schurIdeal_of_codim_center InfCodimThreeNambu.finite_quotient_center, ?_,
    isLie3Abelian_quotient_schurIdeal⟩
  · intro hbot
    apply InfCodimThreeNambu.derivedIdeal_ne_bot (F := F)
    rw [← Lie3Ideal.toSubmodule_inj, Lie3Ideal.bot_toSubmodule, ← le_bot_iff]
    exact (derivedIdeal_le_schurIdeal (F := F) (P := InfCodimThreeNambu F)).trans
      (by rw [hbot, NambuPoissonIdeal.bot_toSubmodule])
  · have hbound := finrank_schurIdeal_rat_le_of_codim_center
      (InfCodimThreeNambu.finite_quotient_center (F := F))
      (InfCodimThreeNambu.finrank_quotient_center (F := F))
    exact hbound.trans_eq (by norm_num)

end IntendedDomainWitness

end NambuPoissonAlgebra

