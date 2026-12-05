module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.Multiplicity
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Enumeration of $2 \times 2$ Diagonalizable Matrices over $\mathbb{Z}_{p^k}$

Formalization of Section 4 (`2 × 2` diagonalizable matrices, Theorem 4.1 and Remark) of Falvey,
Hah, Sheppard, Sittinger, and Vicente, *Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$*
(`arXiv:2412.11358v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 4 (`2 × 2` diagonalizable matrices)**:
  `twoScalarType`, `twoScalarType_def`, `twoDistinctType`, `twoDistinctType_def`,
  `matrixType_two_eq_union`, `typeClassCount_twoScalarType`, `typeCentralizerCard_twoScalarType`,
  `two_mul_typeClassCount_twoDistinctType`, `typeClassCount_twoDistinctType_rat`,
  `typeCentralizerCard_twoDistinctType`, `card_diagMatFinset_two_eq`,
  `card_diagMatFinset_two_zmod_prime`, `sectionFour_remark_erratum_zmod_two`.

## Source correspondence

* Section 4 (`arXiv:2412.11358v1`, lines 289–334):
  * Matrix types `T_1`, `T_2^{(i)}`: `twoScalarType`, `twoDistinctType`, `matrixType_two_eq_union`.
  * Theorem 4.1: `card_diagMatFinset_two_eq`.
  * Section 4 Remark (`k = 1`, line 333): `card_diagMatFinset_two_zmod_prime`,
    `sectionFour_remark_erratum_zmod_two`.

## Formalization Notes

* Section 4 Remark (`arXiv:2412.11358v1`, line 333): states that Theorem 4.1 at $k = 1$ reduces
  to $(p^4 - p^2 + p)/2$; the exact reduction is $(p^4 - p^2 + 2p)/2$
  (`card_diagMatFinset_two_zmod_prime`), witnessed at $p = 2$ by
  `sectionFour_remark_erratum_zmod_two` ($8 \neq 7$).
-/

@[expose] public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Valuation, `GL`, and Diagonal-Type Helpers -/

section Helpers

private theorem pVal_mul_pow_cast {p k i r : ℕ} [Fact p.Prime] (hi : i < k) (hnd : ¬ p ∣ r) :
    pVal p k ((r : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ i) = i := by
  have hp : p.Prime := Fact.out
  have hu : IsUnit (r : ZMod (p ^ (k - i))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right _)
  refine (pVal_eq_iff_unit_mul_pow hi.le _).mpr ⟨hu.unit, ?_⟩
  change (r : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ i =
    ((r : ZMod (p ^ (k - i))).val : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ i
  rw [ZMod.val_natCast, show (r : ZMod (p ^ k)) = ((p ^ (k - i) * (r / p ^ (k - i)) +
      r % p ^ (k - i) : ℕ) : ZMod (p ^ k)) from by rw [Nat.div_add_mod], Nat.cast_add, add_mul,
    show ((p ^ (k - i) * (r / p ^ (k - i)) : ℕ) : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ i = 0 from by
      push_cast; rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hi.le, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul], zero_add]

private theorem pow_cast_ne_zero {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    ((p ^ i : ℕ) : ZMod (p ^ k)) ≠ 0 := fun h ↦
  (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h) |>.not_gt hi

private theorem pVal_pow_cast {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    pVal p k ((p ^ i : ℕ) : ZMod (p ^ k)) = i := by
  simpa using pVal_mul_pow_cast (p := p) (k := k) (i := i) (r := 1) hi
    (Fact.out : p.Prime).not_dvd_one

private theorem geom_sum_rat_mul (x : ℚ) (m : ℕ) :
    (∑ t ∈ Finset.range m, x ^ t) * (x - 1) = x ^ m - 1 := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private theorem sum_range_pow_sub_mul_rat (x : ℚ) (hx : x ≠ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, x ^ (k - 1 - i) = (x ^ k - 1) / (x - 1) := by
  rw [Finset.sum_range_reflect (fun i ↦ x ^ i) k, eq_div_iff (sub_ne_zero.mpr hx)]
  exact geom_sum_rat_mul x k

private theorem rat_cast_totient_prime_pow {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (Nat.totient (p ^ m) : ℚ) = (p : ℚ) ^ (m - 1) * ((p : ℚ) - 1) := by
  rw [Nat.totient_prime_pow Fact.out hm, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]

private theorem rat_cast_GL_two (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (Nat.card (GL (Fin 2) (ZMod (p ^ k))) : ℚ) =
      (p : ℚ) ^ (4 * (k - 1)) * ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 2 - p) := by
  have hp : p.Prime := Fact.out
  rw [card_GL_fin_zmod_prime_pow 2 p k hk, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.prod_pair (by decide), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by decide)),
    Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by decide)), pow_zero, pow_one]
  push_cast; ring

private theorem rat_prime_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem rat_prime_pow_sub_one_ne_zero (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    (p : ℚ) ^ m - 1 ≠ 0 := by
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  linarith [one_lt_pow₀ hp (by omega : m ≠ 0)]

private theorem rat_prime_sub_one_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℚ) - 1 ≠ 0 := by
  simpa using rat_prime_pow_sub_one_ne_zero p 1 le_rfl

private theorem hasSameType_of_bij {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n}
    (f g : ZMod (p ^ k) → ZMod (p ^ k))
    (hf : ∀ x ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset, f x ∈ (s₂ : Multiset _).toFinset ∧
      g (f x) = x ∧ (s₂ : Multiset _).count (f x) = (s₁ : Multiset _).count x)
    (hg : ∀ y ∈ (s₂ : Multiset (ZMod (p ^ k))).toFinset, g y ∈ (s₁ : Multiset _).toFinset ∧
      f (g y) = y)
    (hval : ∀ x ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset,
      ∀ y ∈ (s₁ : Multiset _).toFinset, x ≠ y → pVal p k (f x - f y) = pVal p k (x - y)) :
    HasSameType n p k s₁ s₂ := by
  classical
  exact hasSameType_iff.mpr ⟨⟨fun x ↦ ⟨f x.1, (hf x.1 x.2).1⟩, fun y ↦ ⟨g y.1, (hg y.1 y.2).1⟩,
    fun x ↦ Subtype.ext (hf x.1 x.2).2.1, fun y ↦ Subtype.ext (hg y.1 y.2).2⟩,
    fun x ↦ (hf x.1 x.2).2.2, fun x y hxy ↦ hval x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h))⟩

private theorem hasSameType_bij_two {n p k : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ZMod (p ^ k)}
    {s₁ s₂ : Sym (ZMod (p ^ k)) n} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (hf₁ : (s₁ : Multiset (ZMod (p ^ k))).toFinset = {a₁, b₁})
    (hf₂ : (s₂ : Multiset (ZMod (p ^ k))).toFinset = {a₂, b₂})
    (hc₁ : (s₂ : Multiset (ZMod (p ^ k))).count a₂ = (s₁ : Multiset _).count a₁)
    (hc₂ : (s₂ : Multiset (ZMod (p ^ k))).count b₂ = (s₁ : Multiset _).count b₁)
    (hpv : pVal p k (a₁ - b₁) = pVal p k (a₂ - b₂)) : HasSameType n p k s₁ s₂ := by
  let f : ZMod (p ^ k) → ZMod (p ^ k) := fun x ↦ if x = a₁ then a₂ else b₂
  let g : ZMod (p ^ k) → ZMod (p ^ k) := fun y ↦ if y = a₂ then a₁ else b₁
  have hfa : f a₁ = a₂ := by simp [f]
  have hfb : f b₁ = b₂ := by simp [f, h₁.symm]
  have hga : g a₂ = a₁ := by simp [g]
  have hgb : g b₂ = b₁ := by simp [g, h₂.symm]
  refine hasSameType_of_bij f g ?_ ?_ ?_
  · intro x hx; rw [hf₁, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hf₂, Finset.mem_insert, Finset.mem_singleton]; rcases hx with rfl | rfl
    exacts [by rw [hfa, hga]; exact ⟨Or.inl rfl, rfl, hc₁⟩,
      by rw [hfb, hgb]; exact ⟨Or.inr rfl, rfl, hc₂⟩]
  · intro y hy; rw [hf₂, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [hf₁, Finset.mem_insert, Finset.mem_singleton]
    rcases hy with rfl | rfl <;> [rw [hga, hfa]; rw [hgb, hfb]] <;> simp
  · intro x hx y hy hxy; rw [hf₁, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hxy ⊢
    exacts [absurd rfl hxy, by rw [hfa, hfb, hpv],
      by rw [hfb, hfa, ← neg_sub a₂ b₂, pVal_neg, ← neg_sub a₁ b₁, pVal_neg, hpv],
      absurd rfl hxy]

private theorem pairVal_mem_of_hasSameType {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n}
    (hs : HasSameType n p k s₁ s₂) {x y : ZMod (p ^ k)}
    (hx : x ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset)
    (hy : y ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset) (hxy : x ≠ y) :
    ∃ u ∈ (s₂ : Multiset (ZMod (p ^ k))).toFinset, ∃ v ∈ (s₂ : Multiset _).toFinset,
      u ≠ v ∧ pVal p k (u - v) = pVal p k (x - y) := by
  classical
  obtain ⟨e, _, hval⟩ := hasSameType_iff.mp hs
  have hne : (⟨x, hx⟩ : (s₁ : Multiset (ZMod (p ^ k))).toFinset) ≠ ⟨y, hy⟩ :=
    fun h ↦ hxy (congrArg Subtype.val h)
  exact ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, (e ⟨y, hy⟩).1, (e ⟨y, hy⟩).2,
    fun h ↦ hne (e.injective (Subtype.ext h)), hval ⟨x, hx⟩ ⟨y, hy⟩ hne⟩

private theorem toFinset_card_of_typeOfSym_eq {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n}
    (h : typeOfSym s₁ = typeOfSym s₂) :
    (s₁ : Multiset (ZMod (p ^ k))).toFinset.card =
      (s₂ : Multiset (ZMod (p ^ k))).toFinset.card := by
  classical
  obtain ⟨e, _, _⟩ := hasSameType_iff.mp (typeOfSym_eq_iff.mp h)
  simpa [Fintype.card_coe] using Fintype.card_congr e

private theorem diagSym_const_count {n p k : ℕ} (a x : ZMod (p ^ k)) :
    (diagSym (fun _ : Fin n ↦ a) : Multiset (ZMod (p ^ k))).count x = if x = a then n else 0 := by
  classical
  rw [diagSym_coe, Multiset.count_map]; by_cases hx : x = a; { subst hx; simp [Finset.card_val] }
  · simp [hx]

private theorem diagSym_const_toFinset {n p k : ℕ} (hn : 1 ≤ n) (a : ZMod (p ^ k)) :
    (diagSym (fun _ : Fin n ↦ a) : Multiset (ZMod (p ^ k))).toFinset = {a} := by
  ext x; simp only [Multiset.mem_toFinset, Finset.mem_singleton, ← Multiset.count_pos,
    diagSym_const_count]; by_cases h : x = a <;> simp [h]; omega

private theorem hasSameType_const_zero {n p k : ℕ} (hn : 1 ≤ n) (a : ZMod (p ^ k)) :
    HasSameType n p k (diagSym (fun _ : Fin n ↦ a)) (diagSym (fun _ : Fin n ↦ 0)) := by
  classical
  refine hasSameType_of_bij (fun _ ↦ 0) (fun _ ↦ a) ?_ ?_ ?_
  · intro x hx; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hx; subst hx
    rw [diagSym_const_toFinset hn, Finset.mem_singleton]
    exact ⟨rfl, rfl, by rw [diagSym_const_count, diagSym_const_count]; simp⟩
  · intro y hy; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hy; subst hy
    rw [diagSym_const_toFinset hn, Finset.mem_singleton]; exact ⟨rfl, rfl⟩
  · intro x hx y hy hxy; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy

private theorem scalar_eq_const_of_hasSameType {n p k : ℕ} (hn : 1 ≤ n)
    {s : Sym (ZMod (p ^ k)) n} (hs : HasSameType n p k s (diagSym (fun _ : Fin n ↦ 0))) :
    ∃ a : ZMod (p ^ k), s = diagSym (fun _ : Fin n ↦ a) := by
  classical
  obtain ⟨e, hcnt, _⟩ := hasSameType_iff.mp hs
  have h0 : ∀ y : ZMod (p ^ k),
      y ∈ (diagSym (fun _ : Fin n ↦ (0 : ZMod (p ^ k))) : Multiset (ZMod (p ^ k))).toFinset ↔
      y = 0 := fun y ↦ by rw [diagSym_const_toFinset hn, Finset.mem_singleton]
  let a : ZMod (p ^ k) := (e.symm ⟨0, (h0 0).mpr rfl⟩).1
  refine ⟨a, Sym.ext ?_⟩; ext x; rw [diagSym_const_count]; by_cases hx : x = a
  · have ha := (e.symm ⟨0, (h0 0).mpr rfl⟩).2; have hca := hcnt ⟨a, ha⟩
    rw [(h0 _).mp (e ⟨a, ha⟩).2, diagSym_const_count, ite_eq_left rfl] at hca
    rw [hx, ite_eq_left rfl, ← hca]
  · rw [ite_eq_right hx]
    exact Multiset.count_eq_zero.mpr fun hm ↦ hx (by
      have hy : (⟨x, Multiset.mem_toFinset.mpr hm⟩ :
          (s : Multiset (ZMod (p ^ k))).toFinset).1 = a := by
        have heq : e ⟨x, Multiset.mem_toFinset.mpr hm⟩ = ⟨0, (h0 0).mpr rfl⟩ :=
          Subtype.ext ((h0 _).mp (e ⟨x, Multiset.mem_toFinset.mpr hm⟩).2)
        exact congrArg Subtype.val
          (e.symm_apply_apply ⟨x, Multiset.mem_toFinset.mpr hm⟩ ▸ congrArg e.symm heq)
      exact hy)

private theorem scalar_typeClassCount_eq (n p k : ℕ) [NeZero (p ^ k)] (hn : 1 ≤ n) :
    typeClassCount n p k (typeOfSym (diagSym (fun _ : Fin n ↦ 0))) = p ^ k := by
  classical
  rw [typeClassCount_def, show (Finset.univ.filter fun s : Sym (ZMod (p ^ k)) n ↦
      typeOfSym s = typeOfSym (diagSym (fun _ : Fin n ↦ (0 : ZMod (p ^ k))))) =
      (Finset.univ : Finset (ZMod (p ^ k))).image (fun a ↦ diagSym (fun _ : Fin n ↦ a)) from by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      typeOfSym_eq_iff]
    exact ⟨fun hs ↦ let ⟨a, ha⟩ := scalar_eq_const_of_hasSameType hn hs; ⟨a, ha.symm⟩,
      fun ⟨a, ha⟩ ↦ ha ▸ hasSameType_const_zero hn a⟩,
    Finset.card_image_of_injective _ fun a b hab ↦ by
      have hc := congrArg (fun s : Sym (ZMod (p ^ k)) n ↦ (s : Multiset _).count a) hab
      rw [diagSym_const_count, diagSym_const_count, ite_eq_left rfl] at hc
      by_contra hne; rw [ite_eq_right hne] at hc; omega]; simp [ZMod.card]

private theorem scalar_typeCentralizerCard_eq (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hn : 1 ≤ n) :
    typeCentralizerCard n p k hk (typeOfSym (diagSym (fun _ : Fin n ↦ 0))) =
      Nat.card (GL (Fin n) (ZMod (p ^ k))) := by
  classical
  rw [typeCentralizerCard_typeOfSym, card_centralizerGL_diagonal_sym n p k hk,
    diagSym_const_toFinset hn, show ({0} : Finset (ZMod (p ^ k))).offDiag = ∅ from by
      ext ⟨u, v⟩; simp, Finset.prod_empty, mul_one, Finset.prod_singleton, diagSym_const_count,
    ite_eq_left rfl]

private theorem weightedAut_finTwo_eq_top {p k : ℕ} [Fact p.Prime]
    {lam : Fin 2 → ZMod (p ^ k)} (hlam : Function.Injective lam) :
    WeightedAut (diagonalValuationGraph lam hlam) = ⊤ := by
  rw [eq_top_iff]; intro σ _; rw [mem_weightedAut_iff]; intro u v
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  by_cases huv : u = v; { subst huv; simp }
  · have hσ := σ.injective.ne huv
    rw [diagonalValuationGraph_weight_of_ne hlam huv, diagonalValuationGraph_weight_of_ne hlam hσ]
    rcases hfin2 u with rfl | rfl <;> rcases hfin2 v with rfl | rfl <;>
      rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1 <;> try rw [h0, h1]
    all_goals first | exact absurd rfl huv | exact absurd (h0.trans h1.symm) hσ |
      exact absurd (h1.trans h0.symm) hσ | rw [← neg_sub (lam 0) (lam 1), pVal_neg]

private theorem top_isPermissibleSpanningTree_finTwo (G : ValuationGraph (Fin 2)) :
    IsPermissibleSpanningTree G (⊤ : SimpleGraph (Fin 2)) :=
  ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ by
    fin_cases u <;> fin_cases v; exacts [.refl 0, SimpleGraph.Adj.reachable (by decide),
      SimpleGraph.Adj.reachable (by decide), .refl 1]⟩, by
    rw [Nat.card_eq_fintype_card, ← (⊤ : SimpleGraph (Fin 2)).edgeFinset_card,
      show (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} from by decide,
      Finset.card_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]⟩,
    fun a u v ↦ by rw [top_inf_eq]⟩

private theorem card_diagMatFinset_zmod_pow_one (n p : ℕ) [NeZero p] :
    (diagMatFinset n (ZMod p)).card = (diagMatFinset n (ZMod (p ^ 1))).card := by
  classical
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  let hdiag : ∀ {R S : Type} [Semiring R] [Semiring S] (f : R ≃+* S) (d : Fin n → R),
      f.mapMatrix (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ f (d i)) := fun f d ↦ by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  refine Finset.card_bij (fun A _ ↦ e.symm.mapMatrix A) (fun A hA ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.mapMatrix.injective h) (fun B hB ↦ ?_)
  · rw [mem_diagMatFinset_iff, Matrix.isDiagonalizable_iff_exists_isConj] at hA ⊢
    obtain ⟨d, u, hu⟩ := hA
    refine ⟨fun i ↦ e.symm (d i), Units.map e.symm.mapMatrix.toMonoidHom u, ?_⟩
    have hc := congrArg e.symm.mapMatrix hu.eq; rwa [map_mul, map_mul, hdiag e.symm d] at hc
  · rw [mem_diagMatFinset_iff, Matrix.isDiagonalizable_iff_exists_isConj] at hB
    obtain ⟨d, u, hu⟩ := hB
    refine ⟨e.mapMatrix B, (mem_diagMatFinset_iff).mpr
      (Matrix.isDiagonalizable_iff_exists_isConj.mpr ?_), by ext i j; simp⟩
    refine ⟨fun i ↦ e (d i), Units.map e.mapMatrix.toMonoidHom u, ?_⟩
    have hc := congrArg e.mapMatrix hu.eq; rwa [map_mul, map_mul, hdiag e d] at hc

private theorem diagSym_two_coe {α : Type*} (a b : α) :
    (diagSym ![a, b] : Multiset α) = {a, b} := by
  rw [diagSym_coe, show (Finset.univ.val : Multiset (Fin 2)) = {0, 1} from by decide]; simp

private theorem totient_prime_pow_sub {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    p ^ (k - i) - p ^ (k - i - 1) = Nat.totient (p ^ (k - i)) := by
  rw [Nat.totient_prime_pow Fact.out (by omega : 1 ≤ k - i), Nat.mul_sub_left_distrib,
    mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k - i)]

private theorem cast_type_orbit_card (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (T : MatrixType n p k) :
    ((typeClassCount n p k T * (Nat.card (GL (Fin n) (ZMod (p ^ k))) /
      typeCentralizerCard n p k hk T) : ℕ) : ℚ) =
      (typeClassCount n p k T : ℚ) * (Nat.card (GL (Fin n) (ZMod (p ^ k))) : ℚ) /
        (typeCentralizerCard n p k hk T : ℚ) := by
  rw [Nat.cast_mul, Nat.cast_div (typeCentralizerCard_dvd_GL n p k hk T)
    (Nat.cast_ne_zero.mpr (typeCentralizerCard_pos n p k hk T).ne'), mul_div_assoc]

private theorem card_filter_symWeight_const {n : ℕ} (G : ValuationGraph (Fin n))
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (w : ℕ) :
    ((Finset.univ.filter fun e : Sym2 (Fin n) ↦ e ∈ T.edgeFinset ∧ G.symWeight e = w).filter
      fun e ↦ ∀ v ∈ e, (0 : Fin 1) = 0).card =
      (T.edgeFinset.filter fun e ↦ G.symWeight e = w).card := by
  congr 1; ext e; simp

end Helpers

/-! ### 2. Section 4: Enumerating $2 \times 2$ Diagonalizable Matrices -/

section SectionFour

/-- Scalar diagonal matrix type `T_1` in `M_2(ZMod (p ^ k))`. -/
noncomputable def twoScalarType (p k : ℕ) : MatrixType 2 p k :=
  typeOfSym (diagSym ![0, 0])

/-- Definitional unfolding of `twoScalarType`. -/
theorem twoScalarType_def (p k : ℕ) :
    twoScalarType p k = typeOfSym (diagSym ![0, 0]) := rfl

/-- Distinct-eigenvalue diagonal matrix type `T_2^{(i)}` in `M_2(ZMod (p ^ k))` (`i < k`),
represented by `diag(0, p ^ i)`. -/
noncomputable def twoDistinctType (p k i : ℕ) : MatrixType 2 p k :=
  typeOfSym (diagSym ![0, ((p ^ i : ℕ) : ZMod (p ^ k))])

/-- Definitional unfolding of `twoDistinctType`. -/
theorem twoDistinctType_def (p k i : ℕ) :
    twoDistinctType p k i = typeOfSym (diagSym ![0, ((p ^ i : ℕ) : ZMod (p ^ k))]) := rfl

private theorem two_scalar_vec_eq (p k : ℕ) :
    (![0, 0] : Fin 2 → ZMod (p ^ k)) = fun _ ↦ 0 := by ext i; fin_cases i <;> rfl

/-- `typeClassCount` of `twoScalarType p k` is `p ^ k`. -/
theorem typeClassCount_twoScalarType (p k : ℕ) [NeZero (p ^ k)] :
    typeClassCount 2 p k (twoScalarType p k) = p ^ k := by
  rw [twoScalarType_def, two_scalar_vec_eq]; exact scalar_typeClassCount_eq 2 p k (by decide)

/-- `typeCentralizerCard` of `twoScalarType p k` is `|GL_2(ZMod (p ^ k))|`. -/
theorem typeCentralizerCard_twoScalarType (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    typeCentralizerCard 2 p k hk (twoScalarType p k) =
      Nat.card (GL (Fin 2) (ZMod (p ^ k))) := by
  rw [twoScalarType_def, two_scalar_vec_eq]
  exact scalar_typeCentralizerCard_eq 2 p k hk (by decide)

private theorem dTwo_inj {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    Function.Injective (![0, ((p ^ i : ℕ) : ZMod (p ^ k))] : Fin 2 → ZMod (p ^ k)) := by
  have hne : ((p ^ i : ℕ) : ZMod (p ^ k)) ≠ 0 := pow_cast_ne_zero hi
  intro a b h; fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h hne | exact absurd h.symm hne

private theorem diagSym_pair_count {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (x : α) :
    (diagSym ![a, b] : Multiset α).count x = if x = a ∨ x = b then 1 else 0 := by
  rw [diagSym_two_coe]; by_cases ha : x = a <;> by_cases hb : x = b <;> simp [hab, ha, hb, eq_comm]

private theorem diagSym_pair_toFinset {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    (diagSym ![a, b] : Multiset α).toFinset = {a, b} := by
  ext x; simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
    ← Multiset.count_pos, diagSym_pair_count hab]
  by_cases h : x = a ∨ x = b <;> simp [h]

private theorem hasSameType_pair_iff {p k : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ZMod (p ^ k)}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    HasSameType 2 p k (diagSym ![a₁, b₁]) (diagSym ![a₂, b₂]) ↔
      pVal p k (a₁ - b₁) = pVal p k (a₂ - b₂) := by
  classical
  constructor
  · intro h; obtain ⟨u, hu, v, hv, huv, hpv⟩ := pairVal_mem_of_hasSameType h
      ((diagSym_pair_toFinset h₁).symm ▸ Finset.mem_insert_self a₁ _)
      ((diagSym_pair_toFinset h₁).symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)) h₁
    rw [diagSym_pair_toFinset h₂, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv hpv
    · exact absurd rfl huv
    · exact hpv.symm
    · rw [← neg_sub a₂ b₂, pVal_neg] at hpv; exact hpv.symm
    · exact absurd rfl huv
  · intro hpv
    refine hasSameType_bij_two h₁ h₂ (diagSym_pair_toFinset h₁) (diagSym_pair_toFinset h₂) ?_ ?_ hpv
    · rw [diagSym_pair_count h₁, diagSym_pair_count h₂]; simp
    · rw [diagSym_pair_count h₁, diagSym_pair_count h₂]; simp

/-- `2 * typeClassCount 2 p k (twoDistinctType p k i) = p ^ k * Nat.totient (p ^ (k - i))`. -/
theorem two_mul_typeClassCount_twoDistinctType (p k i : ℕ) [Fact p.Prime] (hi : i < k) :
    2 * typeClassCount 2 p k (twoDistinctType p k i) =
      p ^ k * Nat.totient (p ^ (k - i)) := by
  classical
  let d : Fin 2 → ZMod (p ^ k) := ![0, ((p ^ i : ℕ) : ZMod (p ^ k))]
  have hd : Function.Injective d := dTwo_inj hi; let G := diagonalValuationGraph d hd
  have hw01 : G.weight 0 1 = i := by
    rw [diagonalValuationGraph_weight_of_ne hd (by decide)]
    change pVal p k (0 - ((p ^ i : ℕ) : ZMod (p ^ k))) = i
    rw [zero_sub, pVal_neg]; exact pVal_pow_cast hi
  have hTconn : ((⊤ : SimpleGraph (Fin 2)) ⊓ G.thresholdGraph i).Connected := by
    rw [top_inf_eq]; have hadj : (G.thresholdGraph i).Adj 0 1 := ⟨by decide, hw01.ge⟩
    exact ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;>
      first | exact .refl _ | exact hadj.reachable | exact hadj.symm.reachable⟩
  have hprod := card_isoClassCount_eq_linked_prod G p k (by omega)
    (fun u v huv ↦ diagonalValuationGraph_weight_lt hd huv) (top_isPermissibleSpanningTree_finTwo G)
  rw [isoClassCount_eq_typeClassCount hd, show Nat.card (WeightedAut G) = 2 from by
      rw [weightedAut_finTwo_eq_top hd, Subgroup.card_top, Nat.card_eq_fintype_card,
        Fintype.card_perm, Fintype.card_fin]; decide,
    show distinctWeights G = {i} from by
      ext w; rw [mem_distinctWeights_iff, Finset.mem_singleton]
      exact ⟨fun ⟨u, v, huv, hw⟩ ↦ hw ▸ by fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl huv | exact hw01 | exact (G.weight_comm 1 0).trans hw01,
        fun hw ↦ ⟨0, 1, by decide, hw ▸ hw01⟩⟩,
    Finset.prod_singleton,
    prod_linkedCells_eq_prod_of_map i (G := G) (T := (⊤ : SimpleGraph (Fin 2)))
      (fun L ↦ ∏ l ∈ Finset.Icc 1 L.card, (p ^ (k - i) - l * p ^ (k - i - 1))) (by simp)
      (fun _ ↦ (0 : Fin 1)) (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
      (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ hTconn.preconnected u v⟩),
    Fin.prod_univ_one, card_filter_symWeight_const,
    show (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} from by decide,
    show ({s(0, 1)} : Finset (Sym2 (Fin 2))).filter (fun e ↦ G.symWeight e = i) = {s(0, 1)} from
      Finset.filter_true_of_mem fun e he ↦ by
        rw [Finset.mem_singleton.mp he, ValuationGraph.symWeight_mk]; exact hw01,
    Finset.card_singleton, Finset.Icc_self, Finset.prod_singleton, one_mul,
    totient_prime_pow_sub hi] at hprod
  exact hprod

/-- Rational form of `typeClassCount 2 p k (twoDistinctType p k i)`. -/
theorem typeClassCount_twoDistinctType_rat (p k i : ℕ) [Fact p.Prime] (hi : i < k) :
    (typeClassCount 2 p k (twoDistinctType p k i) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (two_mul_typeClassCount_twoDistinctType p k i hi)
  push_cast at h; linarith

/-- `typeCentralizerCard` of `twoDistinctType p k i` (`i < k`) is
`p ^ (2 * i) * Nat.totient (p ^ k) ^ 2`. -/
theorem typeCentralizerCard_twoDistinctType (p k i : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hi : i < k) :
    typeCentralizerCard 2 p k hk (twoDistinctType p k i) =
      p ^ (2 * i) * Nat.totient (p ^ k) ^ 2 := by
  let d : Fin 2 → ZMod (p ^ k) := ![0, ((p ^ i : ℕ) : ZMod (p ^ k))]
  have hd : Function.Injective d := dTwo_inj hi
  rw [twoDistinctType_def, typeCentralizerCard_typeOfSym, diagSymCentralizerCard_eq (d := d) rfl,
    card_centralizerGL_diagonal_distinct hk hd, Fin.prod_univ_two,
    show Finset.Iio (0 : Fin 2) = ∅ from by decide,
    show Finset.Iio (1 : Fin 2) = {0} from by decide,
    Finset.prod_empty, Finset.prod_singleton, one_mul]
  change Nat.totient (p ^ k) ^ 2 * p ^ (2 * pVal p k (0 - ((p ^ i : ℕ) : ZMod (p ^ k)))) = _
  rw [zero_sub, pVal_neg, pVal_pow_cast hi, mul_comm]

private theorem twoScalarType_ne_twoDistinctType (p k i : ℕ) [Fact p.Prime] (hi : i < k) :
    twoScalarType p k ≠ twoDistinctType p k i := fun h ↦ by
  have hc := toFinset_card_of_typeOfSym_eq h
  rw [two_scalar_vec_eq, diagSym_const_toFinset (by decide),
    diagSym_pair_toFinset (pow_cast_ne_zero hi).symm, Finset.card_singleton,
    Finset.card_pair (pow_cast_ne_zero hi).symm] at hc; omega

private theorem twoDistinctType_inj {p k i j : ℕ} [Fact p.Prime] (hi : i < k) (hj : j < k)
    (heq : twoDistinctType p k i = twoDistinctType p k j) : i = j := by
  rw [twoDistinctType_def, twoDistinctType_def, typeOfSym_eq_iff,
    hasSameType_pair_iff (pow_cast_ne_zero hi).symm (pow_cast_ne_zero hj).symm] at heq
  rwa [zero_sub, zero_sub, pVal_neg, pVal_neg, pVal_pow_cast hi, pVal_pow_cast hj] at heq

/-- Complete classification of `MatrixType 2 p k` into `twoScalarType p k` and the
`k` distinct types `twoDistinctType p k i` (`i ∈ Finset.range k`). -/
theorem matrixType_two_eq_union (p k : ℕ) [Fact p.Prime] :
    (Finset.univ : Finset (MatrixType 2 p k)) =
      insert (twoScalarType p k) ((Finset.range k).image (twoDistinctType p k)) := by
  ext T
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_range, true_iff]
  obtain ⟨s, rfl⟩ := exists_sym_of_matrixType T; obtain ⟨d, rfl⟩ := exists_fun_of_sym s
  by_cases h01 : d 0 = d 1
  · left; rw [twoScalarType_def, two_scalar_vec_eq,
      show d = fun _ : Fin 2 ↦ d 0 from by ext a; fin_cases a <;> simp [h01], typeOfSym_eq_iff]
    exact hasSameType_const_zero (by decide) (d 0)
  · right; set l := pVal p k (d 0 - d 1)
    have hi : l < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr h01)
    refine ⟨l, hi, ?_⟩
    rw [twoDistinctType_def, show d = ![d 0, d 1] from by ext a; fin_cases a <;> rfl,
      typeOfSym_eq_iff, hasSameType_pair_iff (pow_cast_ne_zero hi).symm h01, zero_sub, pVal_neg,
      pVal_pow_cast hi]

/-- **Theorem 4.1** (`arXiv:2412.11358v1`, Section 4): exact count of diagonalizable
`2 × 2` matrices over `ZMod (p ^ k)` for prime `p` and `1 ≤ k`. -/
theorem card_diagMatFinset_two_eq (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ((diagMatFinset 2 (ZMod (p ^ k))).card : ℚ) =
      (p : ℚ) ^ k +
        (p : ℚ) ^ (k + 1) * ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ (3 * k) - 1) /
          (2 * ((p : ℚ) ^ 3 - 1)) := by
  have hp_ne := rat_prime_ne_zero p; have hp1_ne := rat_prime_sub_one_ne_zero p
  have hp3_ne := rat_prime_pow_sub_one_ne_zero p 3 (by decide)
  have hsum := congrArg (Nat.cast : ℕ → ℚ) (card_diagMatFinset_eq_sum_matrixType_div 2 p k hk)
  rw [Nat.cast_sum, matrixType_two_eq_union p k, Finset.sum_insert (by
      rw [Finset.mem_image]; rintro ⟨i, hi, heq⟩
      exact twoScalarType_ne_twoDistinctType p k i (Finset.mem_range.mp hi) heq.symm),
    Finset.sum_image (fun i hi j hj heq ↦
      twoDistinctType_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq),
    show ((typeClassCount 2 p k (twoScalarType p k) * (Nat.card (GL (Fin 2) (ZMod (p ^ k))) /
      typeCentralizerCard 2 p k hk (twoScalarType p k)) : ℕ) : ℚ) = (p : ℚ) ^ k from by
      rw [typeClassCount_twoScalarType, typeCentralizerCard_twoScalarType,
        Nat.div_self (natCard_GL_fin_zmod_prime_pow_pos 2 p k hk), mul_one, Nat.cast_pow],
    Finset.sum_congr rfl (show ∀ i ∈ Finset.range k, ((typeClassCount 2 p k
        (twoDistinctType p k i) * (Nat.card (GL (Fin 2) (ZMod (p ^ k))) /
          typeCentralizerCard 2 p k hk (twoDistinctType p k i)) : ℕ) : ℚ) =
        ((p : ℚ) ^ (k + 1) * ((p : ℚ) ^ 2 - 1) / 2) * ((p : ℚ) ^ 3) ^ (k - 1 - i) from
      fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [cast_type_orbit_card,
          typeClassCount_twoDistinctType_rat p k i hi,
          typeCentralizerCard_twoDistinctType p k i hk hi]
        push_cast; rw [rat_cast_GL_two p k hk, rat_cast_totient_prime_pow (by omega : 1 ≤ k - i),
          rat_cast_totient_prime_pow hk, show 4 * (k - 1) = 2 * (k - 1) + 2 * i + 2 * (k - 1 - i)
            from by omega, show k - i - 1 = k - 1 - i from by omega, pow_add, pow_add, pow_mul,
          pow_mul, pow_mul]
        field_simp; ring),
    ← Finset.mul_sum, sum_range_pow_sub_mul_rat ((p : ℚ) ^ 3)
      (by intro h; apply hp3_ne; rw [h, sub_self]) k, ← pow_mul] at hsum
  rw [hsum]; field_simp

/-- Repaired Section 4 Remark (`arXiv:2412.11358v1`, line 333): for prime `p` (`k = 1`),
`|(diagMatFinset 2 (ZMod p))| = ((p : ℚ) ^ 4 - (p : ℚ) ^ 2 + 2 * p) / 2`. -/
theorem card_diagMatFinset_two_zmod_prime (p : ℕ) [Fact p.Prime] :
    ((diagMatFinset 2 (ZMod p)).card : ℚ) =
      ((p : ℚ) ^ 4 - (p : ℚ) ^ 2 + 2 * (p : ℚ)) / 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [card_diagMatFinset_zmod_pow_one 2 p, card_diagMatFinset_two_eq p 1 le_rfl]
  have hp3_ne := rat_prime_pow_sub_one_ne_zero p 3 (by decide)
  field_simp; ring

/-- Concrete witness for the Section 4 Remark (`k = 1`, `arXiv:2412.11358v1`, line 333):
`|(diagMatFinset 2 (ZMod 2))| = 8`, whereas the literal reduced expression
`((2 : ℚ) ^ 4 - (2 : ℚ) ^ 2 + 2) / 2` evaluates to `7`. -/
theorem sectionFour_remark_erratum_zmod_two :
    (diagMatFinset 2 (ZMod 2)).card = 8 ∧
      ((2 : ℚ) ^ 4 - (2 : ℚ) ^ 2 + 2) / 2 = 7 ∧
      ((diagMatFinset 2 (ZMod 2)).card : ℚ) ≠ ((2 : ℚ) ^ 4 - (2 : ℚ) ^ 2 + 2) / 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : ((diagMatFinset 2 (ZMod 2)).card : ℚ) = 8 := by
    rw [card_diagMatFinset_two_zmod_prime 2]; norm_num
  refine ⟨by exact_mod_cast hq, by norm_num, by rw [hq]; norm_num⟩

end SectionFour

end Papers.arxiv_2412_11358
