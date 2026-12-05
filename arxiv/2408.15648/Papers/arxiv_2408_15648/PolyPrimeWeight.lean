module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v5), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2408_15648.CoprimePolynomialElim
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime-Factor Box Weights and Inductive Average Estimates

Formalizes the coordinate integer-box counting definitions (`boxCard`, `coprimeTailCount`),
one-variable modular root bounds in intervals, convergent prime-square tail series, and the
inductive box-average bound for the prime-factor weight `polyPrimeWeight` used in Poonen's tail
sieve estimate (`\cite[Lemma~5.1]{Poonensquarefree}`, invoked in Section 4.3 of
`arXiv:2408.15648v5`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.boxCard`, `Papers.arxiv_2408_15648.boxCard_def`: cardinality of the
  integer box `{C : Fin m → ℤ | ∀ i, |(C i : ℝ)| ≤ r i}`.
* `Papers.arxiv_2408_15648.coprimeTailCount`, `Papers.arxiv_2408_15648.coprimeTailCount_def`:
  number of integer tuples in the box `r` where some prime `p > Z` divides both `f(C)` and `g(C)`.
* `Papers.arxiv_2408_15648.polyPrimeWeight`, `Papers.arxiv_2408_15648.avg_polyPrimeWeight_le`:
  prime-factor box weight for a nonzero integer polynomial `H` and its inductive average bound
  `C₁ * tailPrimeSqSum Z + C₂ / r_min` on antitone boxes.

## Source correspondence

* `arXiv:2408.15648v5`, Section 4.3 (`v5_Submitted.tex:920-923, 965-968`, citing Poonen,
  *Squarefree values of multivariable polynomials*, Lemma 5.1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open scoped Polynomial Topology

/-! ### 1. Integer boxes and public counting definitions -/

/-- Number of integer lattice points `C ∈ ℤ^m` in the coordinate box `∀ i, |(C i : ℝ)| ≤ r i`
(`v5_Submitted.tex:920-923`). -/
noncomputable def boxCard {m : ℕ} (r : Fin m → ℝ) : ℕ :=
  Nat.card {C : Fin m → ℤ | ∀ i, |(C i : ℝ)| ≤ r i}

/-- Definitional unfolding of `boxCard`. -/
theorem boxCard_def {m : ℕ} (r : Fin m → ℝ) :
    boxCard r = Nat.card {C : Fin m → ℤ | ∀ i, |(C i : ℝ)| ≤ r i} :=
  rfl

/-- Number of integer lattice points `C ∈ ℤ^m` in the box `∀ i, |(C i : ℝ)| ≤ r i` at which some
prime `p > Z` simultaneously divides `f(C)` and `g(C)`
(`v5_Submitted.tex:920-923, 965-968`). -/
noncomputable def coprimeTailCount {m : ℕ} (f g : MvPolynomial (Fin m) ℤ) (Z : ℝ)
    (r : Fin m → ℝ) : ℕ :=
  Nat.card {C : Fin m → ℤ | (∀ i, |(C i : ℝ)| ≤ r i) ∧
    ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
      (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g}

/-- Definitional unfolding of `coprimeTailCount`. -/
theorem coprimeTailCount_def {m : ℕ} (f g : MvPolynomial (Fin m) ℤ) (Z : ℝ) (r : Fin m → ℝ) :
    coprimeTailCount f g Z r =
      Nat.card {C : Fin m → ℤ | (∀ i, |(C i : ℝ)| ≤ r i) ∧
        ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
          (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g} :=
  rfl

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Symmetric integer interval `[-⌊t⌋₊, ⌊t⌋₊]` as a `Finset ℤ`. -/
noncomputable def boxSeg (t : ℝ) : Finset ℤ :=
  Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ)

private lemma mem_boxSeg_iff {t : ℝ} (ht : 0 ≤ t) (x : ℤ) :
    x ∈ boxSeg t ↔ |(x : ℝ)| ≤ t := by
  rw [boxSeg, Finset.mem_Icc, abs_intCast_eq_natAbs, ← Nat.le_floor_iff ht]
  omega

private lemma card_boxSeg (t : ℝ) : (boxSeg t).card = 2 * ⌊t⌋₊ + 1 := by
  rw [boxSeg, Int.card_Icc]
  omega

/-- Every symmetric integer interval `boxSeg t` contains `0` and hence has positive cardinality. -/
theorem card_boxSeg_pos (t : ℝ) : 0 < (boxSeg t).card := by
  rw [card_boxSeg]
  omega

private lemma le_card_boxSeg (t : ℝ) : t ≤ ((boxSeg t).card : ℝ) := by
  rw [card_boxSeg]
  push_cast
  have hlt := Nat.lt_floor_add_one t
  have hnn : (0 : ℝ) ≤ (⌊t⌋₊ : ℝ) := Nat.cast_nonneg ⌊t⌋₊
  linarith

/-- Finite coordinate box `∏ i, [-⌊r i⌋₊, ⌊r i⌋₊]` in `ℤ^n`. -/
noncomputable def intBoxFinset {n : ℕ} (r : Fin n → ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦ boxSeg (r i)

/-- Definitional unfolding of `intBoxFinset`. -/
theorem intBoxFinset_def {n : ℕ} (r : Fin n → ℝ) :
    intBoxFinset r = Fintype.piFinset fun i ↦ boxSeg (r i) :=
  rfl

private lemma mem_intBox_iff {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (C : Fin n → ℤ) :
    C ∈ intBoxFinset r ↔ ∀ i, |(C i : ℝ)| ≤ r i := by
  simp only [intBoxFinset, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ mem_boxSeg_iff (hr i) (C i)

private lemma card_intBox {n : ℕ} (r : Fin n → ℝ) :
    (intBoxFinset r).card = ∏ i : Fin n, (boxSeg (r i)).card :=
  Fintype.card_piFinset _

/-- Every coordinate box `intBoxFinset r` contains the origin and hence has positive cardinality. -/
theorem card_intBox_pos {n : ℕ} (r : Fin n → ℝ) : 0 < (intBoxFinset r).card := by
  rw [card_intBox]
  exact Finset.prod_pos fun i _ ↦ card_boxSeg_pos (r i)

/-- Product decomposition of `(intBoxFinset r).card` into first coordinate and tail box. -/
theorem card_intBox_succ {n : ℕ} (r : Fin (n + 1) → ℝ) :
    (intBoxFinset r).card = (boxSeg (r 0)).card * (intBoxFinset (Fin.tail r)).card := by
  rw [card_intBox, Fin.prod_univ_succ, ← card_intBox]
  rfl

/-- Fubini decomposition of a sum over `intBoxFinset r` along `Fin.cons`. -/
theorem sum_intBox_succ {n : ℕ} (r : Fin (n + 1) → ℝ) (g : (Fin (n + 1) → ℤ) → ℝ) :
    ∑ x ∈ intBoxFinset r, g x =
      ∑ y ∈ intBoxFinset (Fin.tail r), ∑ u ∈ boxSeg (r 0), g (Fin.cons u y) := by
  rw [← Finset.sum_product_right']
  refine Finset.sum_bij (fun x _ ↦ (x 0, Fin.tail x)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [intBoxFinset, Fintype.mem_piFinset] at hx
    refine Finset.mem_product.mpr ⟨hx 0, ?_⟩
    rw [intBoxFinset, Fintype.mem_piFinset]
    exact fun j ↦ hx j.succ
  · intro x₁ _ x₂ _ heq
    rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨h0, htail⟩
    rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h0, htail]
  · rintro ⟨u, y⟩ huy
    rcases Finset.mem_product.mp huy with ⟨hu, hy⟩
    rw [intBoxFinset, Fintype.mem_piFinset] at hy
    refine ⟨Fin.cons u y, ?_, by simp⟩
    rw [intBoxFinset, Fintype.mem_piFinset]
    exact Fin.cases hu hy
  · intro x _
    dsimp only
    rw [Fin.cons_self_tail]

/-- For nonnegative radii `r`, `boxCard r` equals `(intBoxFinset r).card`. -/
theorem boxCard_eq_card_intBox {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    boxCard r = (intBoxFinset r).card := by
  rw [boxCard_def]
  have heq : Nat.card {C : Fin m → ℤ | ∀ i, |(C i : ℝ)| ≤ r i} = Nat.card ↥(intBoxFinset r) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ (mem_intBox_iff hr C).symm)
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For nonnegative radii `r`, `coprimeTailCount f g Z r` equals the filtered cardinality of
`intBoxFinset r`. -/
theorem coprimeTailCount_eq_card_filter {m : ℕ} (f g : MvPolynomial (Fin m) ℤ) (Z : ℝ)
    {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i)
    [DecidablePred fun C : Fin m → ℤ ↦
      ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
        (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g] :
    coprimeTailCount f g Z r =
      ((intBoxFinset r).filter fun C ↦
        ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
          (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g).card := by
  let S := (intBoxFinset r).filter fun C ↦
    ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
      (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g
  rw [coprimeTailCount_def]
  have heq : Nat.card {C : Fin m → ℤ | (∀ i, |(C i : ℝ)| ≤ r i) ∧
      ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
        (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g} =
      Nat.card ↥S := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ ?_)
    simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, mem_intBox_iff hr C]
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Ratio `coprimeTailCount f g Z r / boxCard r` of tail-divisible tuples in the box `r`. -/
noncomputable def coprimeBoxRatio {m : ℕ} (f g : MvPolynomial (Fin m) ℤ) (Z : ℝ)
    (r : Fin m → ℝ) : ℝ :=
  (coprimeTailCount f g Z r : ℝ) / (boxCard r : ℝ)

/-- Definitional unfolding of `coprimeBoxRatio`. -/
theorem coprimeBoxRatio_def {m : ℕ} (f g : MvPolynomial (Fin m) ℤ) (Z : ℝ) (r : Fin m → ℝ) :
    coprimeBoxRatio f g Z r = (coprimeTailCount f g Z r : ℝ) / (boxCard r : ℝ) :=
  rfl

/-- For nonnegative box radii `r`, `coprimeBoxRatio f g Z r` lies in `[0, 1]`. -/
theorem coprimeBoxRatio_mem_Icc {m : ℕ} (f g : MvPolynomial (Fin m) ℤ) (Z : ℝ)
    {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    coprimeBoxRatio f g Z r ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [coprimeBoxRatio, boxCard_eq_card_intBox hr, coprimeTailCount_eq_card_filter f g Z hr]
  have hpos : (0 : ℝ) < ((intBoxFinset r).card : ℝ) := Nat.cast_pos.mpr (card_intBox_pos r)
  refine ⟨by positivity, (div_le_one hpos).mpr ?_⟩
  exact_mod_cast Finset.card_filter_le (intBoxFinset r) _

private lemma card_intBox_eval_eq_zero_div_le {k : ℕ} {H : MvPolynomial (Fin k) ℤ} (hH : H ≠ 0)
    {s : Fin k → ℝ} {r_min : ℝ} (hr_pos : 0 < r_min) (hs : ∀ i, r_min ≤ s i) :
    (((intBoxFinset s).filter fun y ↦ MvPolynomial.eval y H = 0).card : ℝ) /
      ((intBoxFinset s).card : ℝ) ≤
      (∑ i : Fin k, (H.degreeOf i : ℝ)) / r_min := by
  have hsz_nnrat := MvPolynomial.schwartz_zippel_sum_degreeOf hH (fun i ↦ boxSeg (s i))
  have hsz_real : (((intBoxFinset s).filter fun y ↦ MvPolynomial.eval y H = 0).card : ℝ) /
      (∏ i : Fin k, ((boxSeg (s i)).card : ℝ)) ≤
      ∑ i : Fin k, (H.degreeOf i : ℝ) / ((boxSeg (s i)).card : ℝ) := by
    have hcast : NNRat.castHom ℝ _ ≤ NNRat.castHom ℝ _ := (NNRat.cast_le (K := ℝ)).mpr hsz_nnrat
    simpa [intBoxFinset] using hcast
  have hprod : (∏ i : Fin k, ((boxSeg (s i)).card : ℝ)) = ((intBoxFinset s).card : ℝ) := by
    exact_mod_cast (card_intBox s).symm
  rw [← hprod]
  refine hsz_real.trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcard_ge : r_min ≤ ((boxSeg (s i)).card : ℝ) :=
    le_trans (hs i) (le_card_boxSeg (s i))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr_pos hcard_ge

/-! ### 2. Modular root counts in intervals and prime-square tail series -/

private lemma card_boxSeg_zmod_eq_le {p : ℕ} (t : ℝ) (a : ZMod p) :
    ((boxSeg t).filter fun u : ℤ ↦ (u : ZMod p) = a).card ≤ (2 * ⌊t⌋₊) / p + 1 := by
  set S := (boxSeg t).filter fun u : ℤ ↦ (u : ZMod p) = a
  by_cases hS : S.Nonempty
  · let u₀ := S.min' hS
    have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hS
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hu₀_mem).1 with ⟨hu₀_lo, _⟩
    have hu₀_mod : (u₀ : ZMod p) = a := (Finset.mem_filter.mp hu₀_mem).2
    have hcard_range : (Finset.range ((2 * ⌊t⌋₊) / p + 1)).card = (2 * ⌊t⌋₊) / p + 1 :=
      Finset.card_range _
    rw [← hcard_range]
    refine Finset.card_le_card_of_injOn (fun u : ℤ ↦ (u - u₀).toNat / p) ?_ ?_
    · intro u hu
      have hu_S := Finset.mem_coe.mp hu
      have hu_ge : u₀ ≤ u := Finset.min'_le S u hu_S
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hu_S).1 with ⟨_, hu_hi⟩
      have hdiff_le : (u - u₀).toNat ≤ 2 * ⌊t⌋₊ := by omega
      have hdiv_le : (u - u₀).toNat / p ≤ (2 * ⌊t⌋₊) / p := Nat.div_le_div_right hdiff_le
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le hdiv_le
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hu₁_S := Finset.mem_coe.mp hu₁
      have hu₂_S := Finset.mem_coe.mp hu₂
      have hge₁ : u₀ ≤ u₁ := Finset.min'_le S u₁ hu₁_S
      have hge₂ : u₀ ≤ u₂ := Finset.min'_le S u₂ hu₂_S
      have hdvd₁ : p ∣ (u₁ - u₀).toNat := by
        have hmod : ((u₁ - u₀ : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [(Finset.mem_filter.mp hu₁_S).2, hu₀_mod, sub_self]
        have hdvdZ : (p : ℤ) ∣ (u₁ - u₀).toNat := by
          have heqZ : ((u₁ - u₀).toNat : ℤ) = u₁ - u₀ := Int.toNat_of_nonneg (by omega)
          rw [heqZ]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
        exact Int.natCast_dvd_natCast.mp hdvdZ
      have hdvd₂ : p ∣ (u₂ - u₀).toNat := by
        have hmod : ((u₂ - u₀ : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [(Finset.mem_filter.mp hu₂_S).2, hu₀_mod, sub_self]
        have hdvdZ : (p : ℤ) ∣ (u₂ - u₀).toNat := by
          have heqZ : ((u₂ - u₀).toNat : ℤ) = u₂ - u₀ := Int.toNat_of_nonneg (by omega)
          rw [heqZ]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
        exact Int.natCast_dvd_natCast.mp hdvdZ
      have hnat_eq : (u₁ - u₀).toNat = (u₂ - u₀).toNat := by
        rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, heq]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- Proportion of integers `u ∈ boxSeg t` reducing modulo a prime `p` to a root of a nonzero
polynomial `P ∈ 𝔽_p[X]` of degree `≤ d₀`. -/
theorem card_boxSeg_poly_eval_zero_div_le {p : ℕ} [Fact p.Prime] {d₀ : ℕ}
    (t : ℝ) {P : (ZMod p)[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ d₀) :
    (((boxSeg t).filter fun u : ℤ ↦ Polynomial.eval (u : ZMod p) P = 0).card : ℝ) /
      ((boxSeg t).card : ℝ) ≤
      (d₀ : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg t).card : ℝ)) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hsub : ((boxSeg t).filter fun u : ℤ ↦ Polynomial.eval (u : ZMod p) P = 0) ⊆
      P.roots.toFinset.biUnion
        (fun a : ZMod p ↦ (boxSeg t).filter fun u : ℤ ↦ (u : ZMod p) = a) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu0⟩
    exact Finset.mem_biUnion.mpr ⟨(u : ZMod p),
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hu0),
      Finset.mem_filter.mpr ⟨hu_mem, rfl⟩⟩
  have hcard_nat :
      ((boxSeg t).filter fun u : ℤ ↦ Polynomial.eval (u : ZMod p) P = 0).card ≤
        d₀ * ((2 * ⌊t⌋₊) / p + 1) := by
    calc ((boxSeg t).filter fun u : ℤ ↦ Polynomial.eval (u : ZMod p) P = 0).card
        ≤ ∑ a ∈ P.roots.toFinset,
            ((boxSeg t).filter fun u : ℤ ↦ (u : ZMod p) = a).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ P.roots.toFinset, ((2 * ⌊t⌋₊) / p + 1) :=
          Finset.sum_le_sum fun a _ ↦ card_boxSeg_zmod_eq_le t a
      _ = P.roots.toFinset.card * ((2 * ⌊t⌋₊) / p + 1) := by simp
      _ ≤ d₀ * ((2 * ⌊t⌋₊) / p + 1) := by
          refine Nat.mul_le_mul_right _ ?_
          exact (Multiset.toFinset_card_le P.roots).trans (P.card_roots'.trans hdeg)
  have hseg_pos : (0 : ℝ) < ((boxSeg t).card : ℝ) := Nat.cast_pos.mpr (card_boxSeg_pos t)
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hquot_le : (((2 * ⌊t⌋₊) / p : ℕ) : ℝ) ≤ ((boxSeg t).card : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_real_pos]
    have hmul_nat : ((2 * ⌊t⌋₊) / p) * p ≤ (boxSeg t).card := by
      rw [card_boxSeg]
      exact (Nat.div_mul_le_self (2 * ⌊t⌋₊) p).trans (Nat.le_succ _)
    exact_mod_cast hmul_nat
  calc (((boxSeg t).filter fun u : ℤ ↦ Polynomial.eval (u : ZMod p) P = 0).card : ℝ) /
          ((boxSeg t).card : ℝ)
      ≤ ((d₀ * ((2 * ⌊t⌋₊) / p + 1) : ℕ) : ℝ) / ((boxSeg t).card : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_nat) hseg_pos.le
    _ = (d₀ : ℝ) * ((((2 * ⌊t⌋₊) / p : ℕ) : ℝ) + 1) / ((boxSeg t).card : ℝ) := by push_cast; ring
    _ ≤ (d₀ : ℝ) * (((boxSeg t).card : ℝ) / (p : ℝ) + 1) / ((boxSeg t).card : ℝ) := by
        gcongr
    _ = (d₀ : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg t).card : ℝ)) := by
        field_simp [hseg_pos.ne', hp_real_pos.ne']

/-- Tail sum `∑_{p > Z} 1 / p²` over primes `p > Z`. -/
noncomputable def tailPrimeSqSum (Z : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0

private lemma summable_primeSq_ite (Z : ℝ) :
    Summable (fun p : ℕ ↦ if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
  have hsum : Summable (fun p : ℕ ↦ 1 / (p : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by omega)
  refine hsum.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
  split_ifs
  · exact le_rfl
  · positivity

/-- The prime-square tail series `tailPrimeSqSum Z` is nonnegative. -/
theorem tailPrimeSqSum_nonneg (Z : ℝ) : 0 ≤ tailPrimeSqSum Z :=
  tsum_nonneg fun p ↦ by split_ifs <;> positivity

private lemma sum_prime_sq_le_tailPrimeSqSum (S : Finset ℕ) (Z : ℝ) :
    (∑ p ∈ S, if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) ≤ tailPrimeSqSum Z :=
  (summable_primeSq_ite Z).sum_le_tsum S fun p _ ↦ by split_ifs <;> positivity

/-- As `Z → ∞`, the prime-square tail sum `tailPrimeSqSum Z` tends to `0`. -/
theorem tendsto_tailPrimeSqSum :
    Filter.Tendsto tailPrimeSqSum Filter.atTop (𝓝 0) := by
  unfold tailPrimeSqSum
  have hsum : Summable (fun p : ℕ ↦ 1 / (p : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by omega)
  have hlim : Filter.Tendsto
      (fun Z : ℝ ↦ ∑' p : ℕ, if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)
      Filter.atTop (𝓝 (∑' _p : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
    · intro p
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (p : ℝ)] with Z hZ
      have hnot : ¬ (p.Prime ∧ Z < (p : ℝ)) := fun ⟨_, hlt⟩ ↦ not_lt_of_ge hZ hlt
      simp [hnot]
    · refine Filter.Eventually.of_forall fun Z p ↦ ?_
      split_ifs <;> simp
  simpa only [tsum_zero] using hlim

/-! ### 3. Polynomial height and large prime-factor bounds on boxes -/

private noncomputable def coeffAbsSum {k : ℕ} (H : MvPolynomial (Fin k) ℤ) : ℕ :=
  ∑ s ∈ H.support, (H.coeff s).natAbs

private lemma natAbs_eval_le_pow {k : ℕ} (H : MvPolynomial (Fin k) ℤ) {R : ℝ}
    (hR1 : 1 ≤ R) (hR_coeff : (coeffAbsSum H : ℝ) ≤ R) {x : Fin k → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ R) :
    ((MvPolynomial.eval x H).natAbs : ℝ) ≤ R ^ (H.totalDegree + 1) := by
  rw [← abs_intCast_eq_natAbs, MvPolynomial.eval_eq']
  push_cast
  calc |∑ s ∈ H.support, (H.coeff s : ℝ) * ∏ i : Fin k, (x i : ℝ) ^ s i|
      ≤ ∑ s ∈ H.support, |(H.coeff s : ℝ) * ∏ i : Fin k, (x i : ℝ) ^ s i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ H.support, ((H.coeff s).natAbs : ℝ) * R ^ H.totalDegree := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [abs_mul, Finset.abs_prod, abs_intCast_eq_natAbs]
        simp only [abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ∏ i : Fin k, |(x i : ℝ)| ^ s i
            ≤ ∏ i : Fin k, R ^ s i := by
              gcongr with i
              exact hx i
          _ = R ^ (∑ i : Fin k, s i) := Finset.prod_pow_eq_pow_sum Finset.univ s R
          _ ≤ R ^ H.totalDegree := by
              refine pow_le_pow_right₀ hR1 ?_
              have hle_deg : (s.sum fun _ e ↦ e) ≤ H.totalDegree := by
                rw [MvPolynomial.totalDegree]
                exact Finset.le_sup (f := fun d : Fin k →₀ ℕ ↦ d.sum fun _ e ↦ e) hs
              simpa [Finsupp.sum_fintype] using hle_deg
    _ = (coeffAbsSum H : ℝ) * R ^ H.totalDegree := by
        rw [← Finset.sum_mul]
        push_cast [coeffAbsSum]
        rfl
    _ ≤ R * R ^ H.totalDegree :=
        mul_le_mul_of_nonneg_right hR_coeff (by positivity)
    _ = R ^ (H.totalDegree + 1) := by ring

private lemma card_primeFactors_gt_le_totalDegree {k : ℕ} (H : MvPolynomial (Fin k) ℤ) {R : ℝ}
    (hR1 : 1 ≤ R) (hR_coeff : (coeffAbsSum H : ℝ) ≤ R) {x : Fin k → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ R) (hne : MvPolynomial.eval x H ≠ 0) :
    ((MvPolynomial.eval x H).natAbs.primeFactors.filter fun p : ℕ ↦ R < (p : ℝ)).card ≤
      H.totalDegree := by
  let n_val := (MvPolynomial.eval x H).natAbs
  have hn_pos : 0 < n_val := Int.natAbs_pos.mpr hne
  set T := n_val.primeFactors.filter fun p : ℕ ↦ R < (p : ℝ)
  by_cases hT : T.Nonempty
  · have hprod_dvd : (∏ p ∈ T, p) ∣ n_val :=
      (Finset.prod_dvd_prod_of_subset T n_val.primeFactors id
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n_val)
    have hprod_le_n : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (n_val : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hn_pos hprod_dvd
    have hpow_lt : R ^ T.card < ((∏ p ∈ T, p : ℕ) : ℝ) := by
      calc R ^ T.card = ∏ _p ∈ T, R := (Finset.prod_const R).symm
        _ < ∏ p ∈ T, (p : ℝ) :=
            Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by linarith)
              (fun p hp ↦ (Finset.mem_filter.mp hp).2) hT
        _ = ((∏ p ∈ T, p : ℕ) : ℝ) := by push_cast; rfl
    have hlt_pow : R ^ T.card < R ^ (H.totalDegree + 1) :=
      (hpow_lt.trans_le hprod_le_n).trans_le (natAbs_eval_le_pow H hR1 hR_coeff hx)
    by_contra hnot_le
    push Not at hnot_le
    exact not_le_of_gt hlt_pow (pow_le_pow_right₀ hR1 hnot_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]
    exact Nat.zero_le _

/-! ### 4. Prime-factor box weight and inductive average estimate -/

/-- Prime-factor box weight at `x ∈ ℤ^k` associated to an integer polynomial `H`, degree bound `D`,
prime cutoff `Z`, and first-coordinate radius `r₀`. -/
noncomputable def polyPrimeWeight {k : ℕ} (H : MvPolynomial (Fin k) ℤ) (D : ℕ)
    (Z r₀ : ℝ) (x : Fin k → ℤ) : ℝ :=
  if MvPolynomial.eval x H = 0 then 1
  else min 1 (∑ p ∈ (MvPolynomial.eval x H).natAbs.primeFactors.filter fun p : ℕ ↦ Z < (p : ℝ),
    (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg r₀).card : ℝ)))

/-- Definitional unfolding of `polyPrimeWeight`. -/
theorem polyPrimeWeight_def {k : ℕ} (H : MvPolynomial (Fin k) ℤ) (D : ℕ)
    (Z r₀ : ℝ) (x : Fin k → ℤ) :
    polyPrimeWeight H D Z r₀ x =
      if MvPolynomial.eval x H = 0 then 1
      else min 1
        (∑ p ∈ (MvPolynomial.eval x H).natAbs.primeFactors.filter fun p : ℕ ↦ Z < (p : ℝ),
          (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg r₀).card : ℝ))) :=
  rfl

/-- Pointwise `[0, 1]` range of `polyPrimeWeight`. -/
theorem polyPrimeWeight_mem_Icc {k : ℕ} (H : MvPolynomial (Fin k) ℤ) (D : ℕ)
    (Z r₀ : ℝ) (x : Fin k → ℤ) :
    polyPrimeWeight H D Z r₀ x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [polyPrimeWeight]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have hseg : (0 : ℝ) < ((boxSeg r₀).card : ℝ) := Nat.cast_pos.mpr (card_boxSeg_pos r₀)
    positivity

private lemma min_one_add_le {a b : ℝ} (hb : 0 ≤ b) :
    min (1 : ℝ) (a + b) ≤ min 1 a + b := by
  rcases le_total 1 a with ha | ha
  · calc min (1 : ℝ) (a + b) ≤ 1 := min_le_left _ _
      _ = min 1 a := (min_eq_left ha).symm
      _ ≤ min 1 a + b := le_add_of_nonneg_right hb
  · calc min (1 : ℝ) (a + b) ≤ a + b := min_le_right _ _
      _ = min 1 a + b := by rw [min_eq_right ha]

/-- Inductive box-average bound for `polyPrimeWeight` over antitone integer boxes `intBoxFinset s`
with side lengths in `[r_min, r₀]`. -/
theorem avg_polyPrimeWeight_le {k : ℕ} {H : MvPolynomial (Fin k) ℤ} (hH : H ≠ 0) (D : ℕ) :
    ∃ (C₁ C₂ R_min : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ R_min ∧
      ∀ {Z r_min r₀ : ℝ} {s : Fin k → ℝ},
        1 ≤ Z → R_min ≤ r_min → r_min ≤ r₀ → Antitone s →
        (∀ i : Fin k, s i ∈ Set.Icc r_min r₀) →
        (∑ x ∈ intBoxFinset s, polyPrimeWeight H D Z r₀ x) / ((intBoxFinset s).card : ℝ) ≤
          C₁ * tailPrimeSqSum Z + C₂ / r_min := by
  induction k with
  | zero =>
    have hc_ne : H.coeff 0 ≠ 0 := fun h0 ↦ hH (by rw [H.eq_C_of_isEmpty, h0, map_zero])
    let c_abs := (H.coeff 0).natAbs
    have hc_pos : 0 < c_abs := Int.natAbs_pos.mpr hc_ne
    refine ⟨(D * c_abs : ℕ), (D * c_abs.primeFactors.card : ℕ), 1,
      Nat.cast_nonneg _, Nat.cast_nonneg _, le_rfl, ?_⟩
    intro Z r_min r₀ s _ hr_min hr_le _ _
    have hr_pos : 0 < r_min := lt_of_lt_of_le zero_lt_one hr_min
    have hseg_ge : r_min ≤ ((boxSeg r₀).card : ℝ) := le_trans hr_le (le_card_boxSeg r₀)
    have hpt : ∀ x : Fin 0 → ℤ,
        polyPrimeWeight H D Z r₀ x ≤
          ((D * c_abs : ℕ) : ℝ) * tailPrimeSqSum Z +
            ((D * c_abs.primeFactors.card : ℕ) : ℝ) / r_min := by
      intro x
      have heval : MvPolynomial.eval x H = H.coeff 0 := by
        conv_lhs => rw [H.eq_C_of_isEmpty]
        rw [MvPolynomial.eval_C]
      dsimp only [polyPrimeWeight]
      rw [heval]
      simp only [hc_ne, ↓reduceIte]
      refine (min_le_right 1 _).trans ?_
      let PF_c := c_abs.primeFactors.filter fun p : ℕ ↦ Z < (p : ℝ)
      have hsplit : (∑ p ∈ PF_c, (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg r₀).card : ℝ))) =
          (∑ p ∈ PF_c, (D : ℝ) / (p : ℝ)) +
            (∑ p ∈ PF_c, (D : ℝ) / ((boxSeg r₀).card : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hsplit]
      refine add_le_add ?_ ?_
      · have hle_sq : (∑ p ∈ PF_c, (D : ℝ) / (p : ℝ)) ≤
            ((D * c_abs : ℕ) : ℝ) *
              (∑ p ∈ c_abs.primeFactors,
                if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
          rw [Finset.mul_sum]
          dsimp only [PF_c]
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
          have hp_le : (p : ℝ) ≤ (c_abs : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hc_pos (Nat.mem_primeFactors.mp hp).2.1
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
          by_cases hZp : Z < (p : ℝ)
          · simp only [hp_pr, hZp, and_self, ↓reduceIte]
            push_cast
            calc (D : ℝ) / (p : ℝ) = (D : ℝ) * (p : ℝ) / (p : ℝ) ^ 2 := by
                  field_simp [hp_pos.ne']
              _ ≤ (D : ℝ) * (c_abs : ℝ) / (p : ℝ) ^ 2 := by gcongr
              _ = (D : ℝ) * (c_abs : ℝ) * (1 / (p : ℝ) ^ 2) := by ring
          · simp only [hZp, and_false, ↓reduceIte]
            positivity
        exact hle_sq.trans (mul_le_mul_of_nonneg_left
          (sum_prime_sq_le_tailPrimeSqSum c_abs.primeFactors Z) (Nat.cast_nonneg _))
      · calc (∑ p ∈ PF_c, (D : ℝ) / ((boxSeg r₀).card : ℝ))
            ≤ ∑ _p ∈ c_abs.primeFactors, (D : ℝ) / r_min := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity).trans ?_
              exact Finset.sum_le_sum fun _ _ ↦
                div_le_div_of_nonneg_left (Nat.cast_nonneg D) hr_pos hseg_ge
          _ = ((D * c_abs.primeFactors.card : ℕ) : ℝ) / r_min := by
              rw [Finset.sum_const, nsmul_eq_mul]
              push_cast
              ring
    have hcard_pos : (0 : ℝ) < ((intBoxFinset s).card : ℝ) :=
      Nat.cast_pos.mpr (card_intBox_pos s)
    rw [div_le_iff₀ hcard_pos]
    calc ∑ x ∈ intBoxFinset s, polyPrimeWeight H D Z r₀ x
        ≤ ∑ _x ∈ intBoxFinset s,
            (((D * c_abs : ℕ) : ℝ) * tailPrimeSqSum Z +
              ((D * c_abs.primeFactors.card : ℕ) : ℝ) / r_min) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (((D * c_abs : ℕ) : ℝ) * tailPrimeSqSum Z +
            ((D * c_abs.primeFactors.card : ℕ) : ℝ) / r_min) * ((intBoxFinset s).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  | succ k ih =>
    let Fℤ := MvPolynomial.finSuccEquiv ℤ k H
    have hFℤ_ne : Fℤ ≠ 0 := (MvPolynomial.finSuccEquiv ℤ k).map_ne_zero_iff.mpr hH
    let d₀ := Fℤ.natDegree
    let L := Fℤ.leadingCoeff
    have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hFℤ_ne
    obtain ⟨C₁_L, C₂_L, R_L, hC₁L_nn, hC₂L_nn, hRL_ge1, hIH_L⟩ := ih hL_ne
    let C_sz : ℝ := ∑ j : Fin k, (L.degreeOf j : ℝ)
    let C₁ : ℝ := C₁_L + 4 * (d₀ : ℝ) * (D : ℝ)
    let C₂ : ℝ := C₂_L + C_sz + (d₀ : ℝ) + 2 * (D : ℝ) * (H.totalDegree : ℝ)
    let R_min : ℝ := max R_L (max 1 (coeffAbsSum H : ℝ))
    refine ⟨C₁, C₂, R_min, by positivity, by positivity,
      le_trans hRL_ge1 (le_max_left _ _), ?_⟩
    intro Z r_min r₀ s hZ1 hr_min hr_le hs_anti hs_mem
    classical
    have hr_pos : 0 < r_min := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hRL_ge1)
      (le_trans (le_max_left _ _) hr_min)
    have hs0_mem := hs_mem 0
    have hs0_ge : r_min ≤ s 0 := hs0_mem.1
    have hs0_le : s 0 ≤ r₀ := hs0_mem.2
    have hs0_pos : 0 < s 0 := lt_of_lt_of_le hr_pos hs0_ge
    have hs0_ge1 : 1 ≤ s 0 :=
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) (le_trans hr_min hs0_ge)
    have hs0_coeff : (coeffAbsSum H : ℝ) ≤ s 0 :=
      le_trans ((le_max_right _ _).trans (le_max_right _ _)) (le_trans hr_min hs0_ge)
    have hseg_r₀_ge_s0 : s 0 ≤ ((boxSeg r₀).card : ℝ) :=
      le_trans hs0_le (le_card_boxSeg r₀)
    have hseg_r₀_ge_rmin : r_min ≤ ((boxSeg r₀).card : ℝ) :=
      le_trans hs0_ge hseg_r₀_ge_s0
    have hseg_s0_ge_rmin : r_min ≤ ((boxSeg (s 0)).card : ℝ) :=
      le_trans hs0_ge (le_card_boxSeg (s 0))
    have hseg_s0_ge_s0 : s 0 ≤ ((boxSeg (s 0)).card : ℝ) := le_card_boxSeg (s 0)
    have hseg_s0_pos : (0 : ℝ) < ((boxSeg (s 0)).card : ℝ) :=
      Nat.cast_pos.mpr (card_boxSeg_pos (s 0))
    have hbox_tail_pos : (0 : ℝ) < ((intBoxFinset (Fin.tail s)).card : ℝ) :=
      Nat.cast_pos.mpr (card_intBox_pos (Fin.tail s))
    have htail_anti : Antitone (Fin.tail s) :=
      fun i j hij ↦ hs_anti (Fin.succ_le_succ_iff.mpr hij)
    have htail_mem : ∀ j : Fin k, Fin.tail s j ∈ Set.Icc r_min r₀ :=
      fun j ↦ hs_mem j.succ
    -- Fiber bound for a fixed y ∈ intBoxFinset (Fin.tail s) when eval y L ≠ 0
    have hfiber_nondeg : ∀ y ∈ intBoxFinset (Fin.tail s), MvPolynomial.eval y L ≠ 0 →
        (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
          ((boxSeg (s 0)).card : ℝ) ≤
        polyPrimeWeight L D Z r₀ y +
          ((d₀ : ℝ) + 2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min +
          4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z := by
      intro y hy hyL_ne
      let P_y : ℤ[X] := Fℤ.map (MvPolynomial.eval₂Hom (RingHom.id ℤ) y)
      have hPy_lc : P_y.coeff d₀ = MvPolynomial.eval y L := by
        rw [Polynomial.coeff_map]
        rfl
      have hPy_ne : P_y ≠ 0 := fun h0 ↦ hyL_ne (by rw [← hPy_lc, h0, Polynomial.coeff_zero])
      have hPy_deg : P_y.natDegree ≤ d₀ := Polynomial.natDegree_map_le
      let U_zero := (boxSeg (s 0)).filter fun u ↦ MvPolynomial.eval (Fin.cons u y) H = 0
      let U_nz := (boxSeg (s 0)).filter fun u ↦ MvPolynomial.eval (Fin.cons u y) H ≠ 0
      have hU_zero_card : U_zero.card ≤ d₀ := by
        calc U_zero.card ≤ P_y.roots.toFinset.card := by
              refine Finset.card_le_card fun u hu ↦ ?_
              have h0 := (Finset.mem_filter.mp hu).2
              change MvPolynomial.eval₂ (RingHom.id ℤ) (Fin.cons u y) H = 0 at h0
              rw [eval₂_cons_eq_eval_map_finSuccEquiv] at h0
              exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPy_ne).mpr h0)
          _ ≤ Multiset.card P_y.roots := Multiset.toFinset_card_le _
          _ ≤ P_y.natDegree := P_y.card_roots'
          _ ≤ d₀ := hPy_deg
      have hU_zero_div : (U_zero.card : ℝ) / ((boxSeg (s 0)).card : ℝ) ≤ (d₀ : ℝ) / r_min := by
        calc (U_zero.card : ℝ) / ((boxSeg (s 0)).card : ℝ)
            ≤ (d₀ : ℝ) / ((boxSeg (s 0)).card : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hU_zero_card) hseg_s0_pos.le
          _ ≤ (d₀ : ℝ) / r_min :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg d₀) hr_pos hseg_s0_ge_rmin
      let wt := fun p : ℕ ↦ (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg r₀).card : ℝ))
      let P_mid := (Finset.Icc 1 ⌊s 0⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ Z < (p : ℝ) ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y L
      have hpt_nz : ∀ u ∈ U_nz,
          polyPrimeWeight H D Z r₀ (Fin.cons u y) ≤
            polyPrimeWeight L D Z r₀ y +
              (∑ p ∈ P_mid, if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) +
              (2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min := by
        intro u hu
        have hu_mem : u ∈ boxSeg (s 0) := (Finset.mem_filter.mp hu).1
        have hu_ne : MvPolynomial.eval (Fin.cons u y) H ≠ 0 := (Finset.mem_filter.mp hu).2
        have hcons_le : ∀ i : Fin (k + 1), |((Fin.cons u y : Fin (k + 1) → ℤ) i : ℝ)| ≤ s 0 := by
          refine Fin.cases ?_ ?_
          · exact (mem_boxSeg_iff hs0_pos.le u).mp hu_mem
          · intro j
            have hyj := (mem_intBox_iff (fun i ↦ le_trans hr_pos.le (htail_mem i).1) y).mp hy j
            exact le_trans hyj (hs_anti (Fin.zero_le j.succ))
        let PF := (MvPolynomial.eval (Fin.cons u y) H).natAbs.primeFactors.filter
          fun p : ℕ ↦ Z < (p : ℝ)
        let PF_L := (MvPolynomial.eval y L).natAbs.primeFactors.filter fun p : ℕ ↦ Z < (p : ℝ)
        let PF_gt := (MvPolynomial.eval (Fin.cons u y) H).natAbs.primeFactors.filter
          fun p : ℕ ↦ s 0 < (p : ℝ)
        have hsub_sum : ∑ p ∈ PF, wt p ≤
            ∑ p ∈ PF_L, wt p +
              ((∑ p ∈ P_mid, if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) +
                ∑ p ∈ PF_gt, wt p) := by
          have hcov : ∀ p ∈ PF, p ∈ PF_L ∨
              (p ∈ P_mid ∧ (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H) ∨ p ∈ PF_gt := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_Z⟩
            have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
            have hp_dvd : (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H :=
              Int.natCast_dvd.mpr (Nat.mem_primeFactors.mp hp_pf).2.1
            by_cases hdvd_L : (p : ℤ) ∣ MvPolynomial.eval y L
            · left
              exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
                ⟨hp_pr, Int.natCast_dvd.mp hdvd_L, Int.natAbs_ne_zero.mpr hyL_ne⟩, hp_Z⟩
            · by_cases hps0 : (p : ℝ) ≤ s 0
              · right; left
                have hp_le_fl : p ≤ ⌊s 0⌋₊ := (Nat.le_floor_iff hs0_pos.le).mpr hps0
                refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, hp_le_fl⟩,
                  hp_pr, hp_Z, hdvd_L⟩, hp_dvd⟩
              · right; right
                push Not at hps0
                exact Finset.mem_filter.mpr ⟨hp_pf, hps0⟩
          have hwt_nn : ∀ p : ℕ, 0 ≤ wt p := fun p ↦ by
            dsimp only [wt]
            have hseg : (0 : ℝ) < ((boxSeg r₀).card : ℝ) := Nat.cast_pos.mpr (card_boxSeg_pos r₀)
            positivity
          let PF_mid := P_mid.filter fun p : ℕ ↦ (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H
          calc ∑ p ∈ PF, wt p
              ≤ ∑ p ∈ PF_L ∪ PF_mid ∪ PF_gt, wt p := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ hwt_nn p)
                rcases hcov p hp with h1 | ⟨h2a, h2b⟩ | h3
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨h2a, h2b⟩))
                · exact Finset.mem_union_right _ h3
            _ ≤ ∑ p ∈ PF_L, wt p + ∑ p ∈ PF_mid, wt p + ∑ p ∈ PF_gt, wt p := by
                have hu1 := Finset.sum_union_inter (s₁ := PF_L ∪ PF_mid) (s₂ := PF_gt) (f := wt)
                have hu2 := Finset.sum_union_inter (s₁ := PF_L) (s₂ := PF_mid) (f := wt)
                have hi1 : 0 ≤ ∑ p ∈ (PF_L ∪ PF_mid) ∩ PF_gt, wt p :=
                  Finset.sum_nonneg fun p _ ↦ hwt_nn p
                have hi2 : 0 ≤ ∑ p ∈ PF_L ∩ PF_mid, wt p :=
                  Finset.sum_nonneg fun p _ ↦ hwt_nn p
                linarith
            _ = ∑ p ∈ PF_L, wt p +
                  ((∑ p ∈ P_mid,
                      if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) +
                    ∑ p ∈ PF_gt, wt p) := by
                have hmid_eq : ∑ p ∈ PF_mid, wt p =
                    ∑ p ∈ P_mid,
                      if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0 := by
                  dsimp only [PF_mid]
                  rw [Finset.sum_filter]
                rw [hmid_eq, add_assoc]
        have hgt_sum_le : ∑ p ∈ PF_gt, wt p ≤ (2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min := by
          have hwt_gt : ∀ p ∈ PF_gt, wt p ≤ (2 * (D : ℝ)) / r_min := by
            intro p hp
            have hp_gt : s 0 < (p : ℝ) := (Finset.mem_filter.mp hp).2
            have hp_ge : r_min ≤ (p : ℝ) := le_trans hs0_ge hp_gt.le
            dsimp only [wt]
            have h1 : 1 / (p : ℝ) ≤ 1 / r_min := one_div_le_one_div_of_le hr_pos hp_ge
            have h2 : 1 / ((boxSeg r₀).card : ℝ) ≤ 1 / r_min :=
              one_div_le_one_div_of_le hr_pos hseg_r₀_ge_rmin
            calc (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg r₀).card : ℝ))
                ≤ (D : ℝ) * (1 / r_min + 1 / r_min) := by gcongr
              _ = (2 * (D : ℝ)) / r_min := by ring
          have hcard_gt : PF_gt.card ≤ H.totalDegree :=
            card_primeFactors_gt_le_totalDegree H hs0_ge1 hs0_coeff hcons_le hu_ne
          calc ∑ p ∈ PF_gt, wt p
              ≤ ∑ _p ∈ PF_gt, (2 * (D : ℝ)) / r_min := Finset.sum_le_sum hwt_gt
            _ = (PF_gt.card : ℝ) * ((2 * (D : ℝ)) / r_min) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (H.totalDegree : ℝ) * ((2 * (D : ℝ)) / r_min) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_gt) (by positivity)
            _ = (2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min := by ring
        have hL_wt : polyPrimeWeight L D Z r₀ y = min 1 (∑ p ∈ PF_L, wt p) := by
          dsimp only [polyPrimeWeight, PF_L, wt]
          simp [hyL_ne]
        have hu_wt : polyPrimeWeight H D Z r₀ (Fin.cons u y) = min 1 (∑ p ∈ PF, wt p) := by
          dsimp only [polyPrimeWeight, PF, wt]
          simp [hu_ne]
        have htail_nn : 0 ≤
            (∑ p ∈ P_mid, if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) +
              (2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min := by
          refine add_nonneg (Finset.sum_nonneg fun p _ ↦ ?_) (by positivity)
          split_ifs
          · dsimp only [wt]
            have hseg : (0 : ℝ) < ((boxSeg r₀).card : ℝ) := Nat.cast_pos.mpr (card_boxSeg_pos r₀)
            positivity
          · exact le_rfl
        rw [hu_wt, hL_wt, add_assoc]
        exact (min_le_min_left 1 (hsub_sum.trans
          (add_le_add le_rfl (add_le_add le_rfl hgt_sum_le)))).trans (min_one_add_le htail_nn)
      have hmid_avg :
          (∑ u ∈ U_nz, ∑ p ∈ P_mid,
            if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) /
            ((boxSeg (s 0)).card : ℝ) ≤
          4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z := by
        rw [Finset.sum_comm, Finset.sum_div]
        have hterm_le : ∀ p ∈ P_mid,
            (∑ u ∈ U_nz, if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) /
              ((boxSeg (s 0)).card : ℝ) ≤
            4 * (d₀ : ℝ) * (D : ℝ) *
              (if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_pr, hp_Z, hp_ndvd⟩
          let _ : NeZero p := ⟨hp_pr.ne_zero⟩
          let _ : Fact p.Prime := ⟨hp_pr⟩
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
          have hp_le_s0 : (p : ℝ) ≤ s 0 := by
            have hp_fl : p ≤ ⌊s 0⌋₊ := (Finset.mem_Icc.mp hp_icc).2
            exact le_trans (by exact_mod_cast hp_fl) (Nat.floor_le hs0_pos.le)
          have hwt_le : wt p ≤ 2 * (D : ℝ) / (p : ℝ) := by
            dsimp only [wt]
            have h1 : 1 / ((boxSeg r₀).card : ℝ) ≤ 1 / (p : ℝ) :=
              one_div_le_one_div_of_le hp_pos (le_trans hp_le_s0 hseg_r₀_ge_s0)
            calc (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg r₀).card : ℝ))
                ≤ (D : ℝ) * (1 / (p : ℝ) + 1 / (p : ℝ)) := by gcongr
              _ = 2 * (D : ℝ) / (p : ℝ) := by ring
          let y_mod : Fin k → ZMod p := fun j ↦ (y j : ZMod p)
          let P_mod : (ZMod p)[X] :=
            Fℤ.map (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) y_mod)
          have heval_hom_eq : MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) y_mod =
              (Int.castRingHom (ZMod p)).comp (MvPolynomial.eval₂Hom (RingHom.id ℤ) y) := by
            ext <;> simp [y_mod]
          have hPmod_ne : P_mod ≠ 0 := by
            intro h0
            have hcs := congr_arg (fun q : (ZMod p)[X] ↦ q.coeff d₀) h0
            dsimp only [P_mod] at hcs
            rw [Polynomial.coeff_map, heval_hom_eq, RingHom.comp_apply,
              Polynomial.coeff_zero] at hcs
            exact hp_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcs)
          have hPmod_deg : P_mod.natDegree ≤ d₀ := Polynomial.natDegree_map_le
          have hcount_le :
              (∑ u ∈ U_nz, if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) ≤
                (((boxSeg (s 0)).filter fun u : ℤ ↦
                  Polynomial.eval (u : ZMod p) P_mod = 0).card : ℝ) * wt p := by
            rw [← Finset.sum_filter]
            have hsub_u : (U_nz.filter fun u ↦ (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H) ⊆
                (boxSeg (s 0)).filter fun u : ℤ ↦ Polynomial.eval (u : ZMod p) P_mod = 0 := by
              intro u hu
              rcases Finset.mem_filter.mp hu with ⟨hu_nz, hdvd_u⟩
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu_nz).1, ?_⟩
              have hzmod : ((MvPolynomial.eval (Fin.cons u y) H : ℤ) : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_u
              have hcons_mod : (fun i ↦ (((Fin.cons u y : Fin (k + 1) → ℤ) i : ℤ) : ZMod p)) =
                  Fin.cons (u : ZMod p) y_mod := by
                ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
              have heval_mod : ((MvPolynomial.eval (Fin.cons u y) H : ℤ) : ZMod p) =
                  MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
                    (Fin.cons (u : ZMod p) y_mod) H := by
                rw [← hcons_mod]
                exact MvPolynomial.hom_eval₂ H (RingHom.id ℤ) (Int.castRingHom (ZMod p))
                  (Fin.cons u y)
              rw [heval_mod, eval₂_cons_eq_eval_map_finSuccEquiv] at hzmod
              exact hzmod
            have hwt_nn : 0 ≤ wt p := by
              dsimp only [wt]
              have hseg : (0 : ℝ) < ((boxSeg r₀).card : ℝ) :=
                Nat.cast_pos.mpr (card_boxSeg_pos r₀)
              positivity
            calc (∑ _u ∈ U_nz.filter fun u ↦ (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H, wt p)
                = ((U_nz.filter fun u ↦ (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H).card : ℝ) *
                    wt p := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (((boxSeg (s 0)).filter fun u : ℤ ↦
                    Polynomial.eval (u : ZMod p) P_mod = 0).card : ℝ) * wt p :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_u) hwt_nn
          have hfrac_le :
              (((boxSeg (s 0)).filter fun u : ℤ ↦
                Polynomial.eval (u : ZMod p) P_mod = 0).card : ℝ) / ((boxSeg (s 0)).card : ℝ) ≤
              2 * (d₀ : ℝ) / (p : ℝ) := by
            have h1 : 1 / ((boxSeg (s 0)).card : ℝ) ≤ 1 / (p : ℝ) :=
              one_div_le_one_div_of_le hp_pos (le_trans hp_le_s0 hseg_s0_ge_s0)
            calc (((boxSeg (s 0)).filter fun u : ℤ ↦
                    Polynomial.eval (u : ZMod p) P_mod = 0).card : ℝ) / ((boxSeg (s 0)).card : ℝ)
                ≤ (d₀ : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg (s 0)).card : ℝ)) :=
                  card_boxSeg_poly_eval_zero_div_le (s 0) hPmod_ne hPmod_deg
              _ ≤ (d₀ : ℝ) * (1 / (p : ℝ) + 1 / (p : ℝ)) := by gcongr
              _ = 2 * (d₀ : ℝ) / (p : ℝ) := by ring
          simp only [hp_pr, hp_Z, and_self, ↓reduceIte]
          have hwt_nn : 0 ≤ wt p := by
            dsimp only [wt]
            have hseg : (0 : ℝ) < ((boxSeg r₀).card : ℝ) := Nat.cast_pos.mpr (card_boxSeg_pos r₀)
            positivity
          calc (∑ u ∈ U_nz, if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) /
                  ((boxSeg (s 0)).card : ℝ)
              ≤ ((((boxSeg (s 0)).filter fun u : ℤ ↦
                    Polynomial.eval (u : ZMod p) P_mod = 0).card : ℝ) /
                  ((boxSeg (s 0)).card : ℝ)) * wt p := by
                rw [div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right hcount_le hseg_s0_pos.le
            _ ≤ (2 * (d₀ : ℝ) / (p : ℝ)) * (2 * (D : ℝ) / (p : ℝ)) :=
                mul_le_mul hfrac_le hwt_le hwt_nn (by positivity)
            _ = 4 * (d₀ : ℝ) * (D : ℝ) * (1 / (p : ℝ) ^ 2) := by ring
        calc ∑ p ∈ P_mid,
              (∑ u ∈ U_nz, if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) /
                ((boxSeg (s 0)).card : ℝ)
            ≤ ∑ p ∈ P_mid, 4 * (d₀ : ℝ) * (D : ℝ) *
                (if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
              Finset.sum_le_sum hterm_le
          _ = 4 * (d₀ : ℝ) * (D : ℝ) *
                ∑ p ∈ P_mid, (if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z :=
              mul_le_mul_of_nonneg_left (sum_prime_sq_le_tailPrimeSqSum P_mid Z) (by positivity)
      have hpart_u : ∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y) =
          ∑ u ∈ U_zero, polyPrimeWeight H D Z r₀ (Fin.cons u y) +
            ∑ u ∈ U_nz, polyPrimeWeight H D Z r₀ (Fin.cons u y) :=
        (Finset.sum_filter_add_sum_filter_not (boxSeg (s 0))
          (fun u ↦ MvPolynomial.eval (Fin.cons u y) H = 0) _).symm
      have hsum_zero_le :
          (∑ u ∈ U_zero, polyPrimeWeight H D Z r₀ (Fin.cons u y)) / ((boxSeg (s 0)).card : ℝ) ≤
            (d₀ : ℝ) / r_min := by
        have h1 : ∑ u ∈ U_zero, polyPrimeWeight H D Z r₀ (Fin.cons u y) ≤ (U_zero.card : ℝ) := by
          calc ∑ u ∈ U_zero, polyPrimeWeight H D Z r₀ (Fin.cons u y)
              ≤ ∑ _u ∈ U_zero, (1 : ℝ) :=
                Finset.sum_le_sum fun u _ ↦ (polyPrimeWeight_mem_Icc H D Z r₀ _).2
            _ = (U_zero.card : ℝ) := by simp
        exact (div_le_div_of_nonneg_right h1 hseg_s0_pos.le).trans hU_zero_div
      have hsum_nz_le :
          (∑ u ∈ U_nz, polyPrimeWeight H D Z r₀ (Fin.cons u y)) / ((boxSeg (s 0)).card : ℝ) ≤
            polyPrimeWeight L D Z r₀ y + (2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min +
              4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z := by
        have hconst_le : (U_nz.card : ℝ) / ((boxSeg (s 0)).card : ℝ) ≤ 1 :=
          (div_le_one hseg_s0_pos).mpr (by exact_mod_cast Finset.card_filter_le _ _)
        have hL_nn : 0 ≤ polyPrimeWeight L D Z r₀ y := (polyPrimeWeight_mem_Icc L D Z r₀ y).1
        calc (∑ u ∈ U_nz, polyPrimeWeight H D Z r₀ (Fin.cons u y)) / ((boxSeg (s 0)).card : ℝ)
            ≤ (∑ u ∈ U_nz,
                (polyPrimeWeight L D Z r₀ y +
                  (∑ p ∈ P_mid,
                    if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) +
                  (2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min)) / ((boxSeg (s 0)).card : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_nz) hseg_s0_pos.le
          _ = ((U_nz.card : ℝ) / ((boxSeg (s 0)).card : ℝ)) * polyPrimeWeight L D Z r₀ y +
              (∑ u ∈ U_nz, ∑ p ∈ P_mid,
                if (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) H then wt p else 0) /
                ((boxSeg (s 0)).card : ℝ) +
              ((U_nz.card : ℝ) / ((boxSeg (s 0)).card : ℝ)) *
                ((2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min) := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              ring
          _ ≤ 1 * polyPrimeWeight L D Z r₀ y +
              4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z +
              1 * ((2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min) := by
              refine add_le_add (add_le_add
                (mul_le_mul_of_nonneg_right hconst_le hL_nn) hmid_avg)
                (mul_le_mul_of_nonneg_right hconst_le (by positivity))
          _ = polyPrimeWeight L D Z r₀ y + (2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min +
                4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z := by ring
      rw [hpart_u, add_div, add_div]
      linarith
    let Y_zero := (intBoxFinset (Fin.tail s)).filter fun y ↦ MvPolynomial.eval y L = 0
    let Y_nz := (intBoxFinset (Fin.tail s)).filter fun y ↦ MvPolynomial.eval y L ≠ 0
    have hY_zero_div :
        (Y_zero.card : ℝ) / ((intBoxFinset (Fin.tail s)).card : ℝ) ≤ C_sz / r_min :=
      card_intBox_eval_eq_zero_div_le hL_ne hr_pos (fun j ↦ (htail_mem j).1)
    have hIH_app : (∑ y ∈ intBoxFinset (Fin.tail s), polyPrimeWeight L D Z r₀ y) /
        ((intBoxFinset (Fin.tail s)).card : ℝ) ≤ C₁_L * tailPrimeSqSum Z + C₂_L / r_min :=
      hIH_L hZ1 (le_trans (le_max_left _ _) hr_min) hr_le htail_anti htail_mem
    have htotal_eq :
        (∑ x ∈ intBoxFinset s, polyPrimeWeight H D Z r₀ x) / ((intBoxFinset s).card : ℝ) =
          (∑ y ∈ intBoxFinset (Fin.tail s),
            (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
              ((boxSeg (s 0)).card : ℝ)) / ((intBoxFinset (Fin.tail s)).card : ℝ) := by
      rw [sum_intBox_succ, card_intBox_succ]
      push_cast
      rw [← Finset.sum_div, div_div, mul_comm ((boxSeg (s 0)).card : ℝ)]
    rw [htotal_eq]
    have hsplit_Y :
        ∑ y ∈ intBoxFinset (Fin.tail s),
            (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
              ((boxSeg (s 0)).card : ℝ) =
          (∑ y ∈ Y_zero,
            (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
              ((boxSeg (s 0)).card : ℝ)) +
          (∑ y ∈ Y_nz,
            (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
              ((boxSeg (s 0)).card : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not (intBoxFinset (Fin.tail s))
        (fun y ↦ MvPolynomial.eval y L = 0) _).symm
    have hY_zero_sum :
        (∑ y ∈ Y_zero,
          (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
            ((boxSeg (s 0)).card : ℝ)) / ((intBoxFinset (Fin.tail s)).card : ℝ) ≤
          C_sz / r_min := by
      have hfib_le1 : ∀ y ∈ Y_zero,
          (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
            ((boxSeg (s 0)).card : ℝ) ≤ 1 := by
        intro y _
        rw [div_le_one hseg_s0_pos]
        calc ∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)
            ≤ ∑ _u ∈ boxSeg (s 0), (1 : ℝ) :=
              Finset.sum_le_sum fun u _ ↦ (polyPrimeWeight_mem_Icc H D Z r₀ _).2
          _ = ((boxSeg (s 0)).card : ℝ) := by simp
      calc (∑ y ∈ Y_zero,
            (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
              ((boxSeg (s 0)).card : ℝ)) / ((intBoxFinset (Fin.tail s)).card : ℝ)
          ≤ (∑ _y ∈ Y_zero, (1 : ℝ)) / ((intBoxFinset (Fin.tail s)).card : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hfib_le1) hbox_tail_pos.le
        _ = (Y_zero.card : ℝ) / ((intBoxFinset (Fin.tail s)).card : ℝ) := by simp
        _ ≤ C_sz / r_min := hY_zero_div
    have hY_nz_sum :
        (∑ y ∈ Y_nz,
          (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
            ((boxSeg (s 0)).card : ℝ)) / ((intBoxFinset (Fin.tail s)).card : ℝ) ≤
          (C₁_L * tailPrimeSqSum Z + C₂_L / r_min) +
            ((d₀ : ℝ) + 2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min +
            4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z := by
      have hcard_Ynz : (Y_nz.card : ℝ) / ((intBoxFinset (Fin.tail s)).card : ℝ) ≤ 1 :=
        (div_le_one hbox_tail_pos).mpr (by exact_mod_cast Finset.card_filter_le _ _)
      have hL_sub : ∑ y ∈ Y_nz, polyPrimeWeight L D Z r₀ y ≤
          ∑ y ∈ intBoxFinset (Fin.tail s), polyPrimeWeight L D Z r₀ y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun y _ _ ↦ (polyPrimeWeight_mem_Icc L D Z r₀ y).1
      have hts_nn : 0 ≤ tailPrimeSqSum Z := tailPrimeSqSum_nonneg Z
      calc (∑ y ∈ Y_nz,
            (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
              ((boxSeg (s 0)).card : ℝ)) / ((intBoxFinset (Fin.tail s)).card : ℝ)
          ≤ (∑ y ∈ Y_nz,
              (polyPrimeWeight L D Z r₀ y +
                ((d₀ : ℝ) + 2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min +
                4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z)) /
              ((intBoxFinset (Fin.tail s)).card : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun y hy ↦
                hfiber_nondeg y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
              hbox_tail_pos.le
        _ = (∑ y ∈ Y_nz, polyPrimeWeight L D Z r₀ y) /
              ((intBoxFinset (Fin.tail s)).card : ℝ) +
              ((Y_nz.card : ℝ) / ((intBoxFinset (Fin.tail s)).card : ℝ)) *
                (((d₀ : ℝ) + 2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min) +
              ((Y_nz.card : ℝ) / ((intBoxFinset (Fin.tail s)).card : ℝ)) *
                (4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ (C₁_L * tailPrimeSqSum Z + C₂_L / r_min) +
              1 * (((d₀ : ℝ) + 2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min) +
              1 * (4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact (div_le_div_of_nonneg_right hL_sub hbox_tail_pos.le).trans hIH_app
            · exact mul_le_mul_of_nonneg_right hcard_Ynz (by positivity)
            · exact mul_le_mul_of_nonneg_right hcard_Ynz (by positivity)
        _ = (C₁_L * tailPrimeSqSum Z + C₂_L / r_min) +
              ((d₀ : ℝ) + 2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min +
              4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z := by ring
    rw [hsplit_Y, add_div]
    calc (∑ y ∈ Y_zero,
            (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
              ((boxSeg (s 0)).card : ℝ)) / ((intBoxFinset (Fin.tail s)).card : ℝ) +
          (∑ y ∈ Y_nz,
            (∑ u ∈ boxSeg (s 0), polyPrimeWeight H D Z r₀ (Fin.cons u y)) /
              ((boxSeg (s 0)).card : ℝ)) / ((intBoxFinset (Fin.tail s)).card : ℝ)
        ≤ C_sz / r_min +
            ((C₁_L * tailPrimeSqSum Z + C₂_L / r_min) +
              ((d₀ : ℝ) + 2 * (D : ℝ) * (H.totalDegree : ℝ)) / r_min +
              4 * (d₀ : ℝ) * (D : ℝ) * tailPrimeSqSum Z) :=
          add_le_add hY_zero_sum hY_nz_sum
      _ = C₁ * tailPrimeSqSum Z + C₂ / r_min := by
          dsimp only [C₁, C₂]
          ring

end Papers.arxiv_2408_15648
