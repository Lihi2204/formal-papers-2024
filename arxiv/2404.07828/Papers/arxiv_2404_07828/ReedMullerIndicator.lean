module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Papers.arxiv_2404_07828.Triorthogonal
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Reed–Muller Duality and Indicator Polynomials of Semi-Triorthogonal Matrices

This module formalizes Section 3 (Definition 3.1, Theorem 3.2 `thm:indicator`) and Appendix A
(`app:indicator`, Definition A.1, Theorem A.2 `thm:rm-dual`, Theorem A.3) of Kissinger and van de
Wetering (`arXiv:2404.07828`), building directly on `Cslib.Code.reedMuller` (`CslibFrontier`) and
`Submodule.euclideanDual` (`TauCeti`):

* **Definition A.1 (`reedMullerBinary`)**: the binary Reed–Muller code `RM(r, m)` as a
  transparent alias for `Cslib.Code.reedMuller (ZMod 2) m r` (plus `reedMullerBinaryInt` for
  integer orders `r : ℤ`, equal to `⊥` when `r < 0`).
* **Theorem A.2 (`thm:rm-dual`, `reedMullerBinary_euclideanDual`)**: for `r < m`,
  `RM(r, m)⊥ = RM(m - r - 1, m)`, proved via multilinear monomial bases and complementation.
* **Definition 3.1 (`indicatorPoly`)**: the indicator polynomial `P_M : (Fin n → ZMod 2) → ZMod 2`
  counting row multiplicities modulo `2`.
* **Formalization note & counterexample (`indicatorPoly_literal_counterexample`)**: the literal
  statement of Theorem 3.2 (`IsSemiTriorthogonal M ↔ P_M ∈ RM(n - 4, n)`) fails when `M` has an
  odd number of rows because the monomials `x_i x_j x_k` omit the constant monomial `1`; both the
  `15 × 4` matrix of Example 1.1 (`sn14Matrix`) and the `1 × 4` zero matrix are triorthogonal
  (hence semi-triorthogonal) while `P_M ∉ RM(0, 4)` (in fact `P_M ∉ RM(3, 4)`).
* **Sharp repaired Theorem 3.2 / A.3**:
  - `isSemiTriorthogonal_iff_indicatorPoly_mem_of_even`: when `M` has an even number of rows,
    `IsSemiTriorthogonal M ↔ indicatorPoly M ∈ reedMullerBinaryInt (n - 4) n` for all `n : ℕ`.
  - `isSemiTriorthogonal_iff_indicatorPoly_mod_zero`: unconditionally for all `k, n : ℕ`,
    `IsSemiTriorthogonal M ↔ ∃ c : ZMod 2, indicatorPoly M + c • zeroIndicator n ∈ RM(n - 4, n)`.
* **Subset monomial decomposition (`exists_finset_subsetMonomial_eq_of_mem_reedMuller`)**: every
  codeword in `reedMullerBinaryInt r n` is a `ZMod 2`-sum of distinct subset monomials of size
  `≤ r`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix MvPolynomial Submodule

/-! ### 1. Binary Reed–Muller codes and subset monomials -/

/-- **Definition A.1 (`app:indicator`)**: the binary Reed–Muller code `RM(r, m)`, defined as a
transparent alias for `Cslib.Code.reedMuller (ZMod 2) m r`. -/
noncomputable abbrev reedMullerBinary (r m : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Cslib.Code.reedMuller (ZMod 2) m r

/-- Integer-order binary Reed–Muller code `RM(r, m)` (`⊥` when `r < 0`). -/
noncomputable def reedMullerBinaryInt (r : ℤ) (m : ℕ) :
    Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  if 0 ≤ r then reedMullerBinary r.toNat m else ⊥

theorem reedMullerBinaryInt_of_nat (r m : ℕ) :
    reedMullerBinaryInt (r : ℤ) m = reedMullerBinary r m := by
  simp [reedMullerBinaryInt]

theorem reedMullerBinaryInt_of_neg {r : ℤ} (hr : r < 0) (m : ℕ) :
    reedMullerBinaryInt r m = ⊥ := by
  have hnot : ¬ (0 : ℤ) ≤ r := by omega
  simp [reedMullerBinaryInt, hnot]

/-- The multilinear monomial `x^S = ∏_{i ∈ S} x_i` on `(Fin n → ZMod 2)`. -/
def subsetMonomial {n : ℕ} (S : Finset (Fin n)) : (Fin n → ZMod 2) → ZMod 2 :=
  fun b ↦ ∏ i ∈ S, b i

@[simp]
theorem subsetMonomial_apply {n : ℕ} (S : Finset (Fin n)) (b : Fin n → ZMod 2) :
    subsetMonomial S b = ∏ i ∈ S, b i := by rfl

@[simp]
theorem subsetMonomial_empty {n : ℕ} :
    subsetMonomial (∅ : Finset (Fin n)) = fun _ ↦ 1 := by
  ext b; simp

theorem subsetMonomial_mul {n : ℕ} (S T : Finset (Fin n)) (b : Fin n → ZMod 2) :
    subsetMonomial S b * subsetMonomial T b = subsetMonomial (S ∪ T) b := by
  simp only [subsetMonomial_apply]
  have hprod : (∏ i ∈ S, b i) * (∏ i ∈ T, b i) =
      (∏ i ∈ S ∪ T, b i) * (∏ i ∈ S ∩ T, b i) := by
    rw [Finset.prod_union_inter]
  have hinter : (∏ i ∈ S ∪ T, b i) * (∏ i ∈ S ∩ T, b i) = ∏ i ∈ S ∪ T, b i := by
    have hsplit : S ∪ T = (S ∩ T) ∪ ((S ∪ T) \ (S ∩ T)) := by
      rw [Finset.union_sdiff_of_subset Finset.inter_subset_union]
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    rw [Finset.prod_union Finset.disjoint_sdiff]
    calc
      (∏ i ∈ S ∩ T, b i) * (∏ i ∈ (S ∪ T) \ (S ∩ T), b i) * (∏ i ∈ S ∩ T, b i) =
          ((∏ i ∈ S ∩ T, b i) * (∏ i ∈ S ∩ T, b i)) * (∏ i ∈ (S ∪ T) \ (S ∩ T), b i) := by ring
      _ = (∏ i ∈ S ∩ T, b i) * (∏ i ∈ (S ∪ T) \ (S ∩ T), b i) := by
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ zmod2_mul_self (b i)
  rw [hprod, hinter]

/-- The indicator vector `1_T : Fin n → ZMod 2` of a subset `T : Finset (Fin n)`. -/
private def setIndicator {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i ↦ if i ∈ T then 1 else 0

private theorem subsetMonomial_setIndicator {n : ℕ} (S T : Finset (Fin n)) :
    subsetMonomial S (setIndicator T) = if S ⊆ T then 1 else 0 := by
  simp only [subsetMonomial_apply, setIndicator]
  by_cases hST : S ⊆ T
  · simp only [hST, ↓reduceIte]
    exact Finset.prod_eq_one fun i hi ↦ by simp [hST hi]
  · simp only [hST, ↓reduceIte]
    rw [Finset.not_subset] at hST
    obtain ⟨i, hiS, hiT⟩ := hST
    exact Finset.prod_eq_zero hiS (by simp [hiT])

/-- All `2^n` subset monomials `x^S` (`S ⊆ Fin n`) are linearly independent over `ZMod 2`. -/
theorem linearIndependent_subsetMonomial (n : ℕ) :
    LinearIndependent (ZMod 2) (fun S : Finset (Fin n) ↦ subsetMonomial S) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  -- Strong induction on `S.card`
  suffices h : ∀ k : ℕ, ∀ T : Finset (Fin n), T.card = k → c T = 0 from h S.card S rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hT
    have hval := congrFun hc (setIndicator T)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      subsetMonomial_setIndicator] at hval
    have hmul : (∑ U : Finset (Fin n), c U * (if U ⊆ T then (1 : ZMod 2) else 0)) =
        ∑ U : Finset (Fin n), if U ⊆ T then c U else 0 := by
      refine Finset.sum_congr rfl fun U _ ↦ by split_ifs <;> simp
    rw [hmul] at hval
    have hpow : (∑ U ∈ T.powerset, c U) = 0 := by
      have hf : (Finset.univ.filter fun U : Finset (Fin n) ↦ U ⊆ T) = T.powerset := by
        ext U; simp
      rw [← hf, Finset.sum_filter]
      exact hval
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T)] at hpow
    have herase : (∑ U ∈ T.powerset.erase T, c U) = 0 := by
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      have hne : U ≠ T := (Finset.mem_erase.mp hU).1
      have hsubU : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
      have hlt : U.card < k := by
        rw [← hT]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubU, hne⟩)
      exact ih U.card hlt U rfl
    rw [herase, add_zero] at hpow
    exact hpow

/-- Every subset monomial `x^S` with `S.card ≤ r` belongs to `RM(r, m)`. -/
theorem subsetMonomial_mem_reedMullerBinary {r m : ℕ} {S : Finset (Fin m)} (hS : S.card ≤ r) :
    subsetMonomial S ∈ reedMullerBinary r m := by
  rw [reedMullerBinary, Cslib.Code.mem_reedMuller]
  refine ⟨∏ i ∈ S, MvPolynomial.X i, ?_, ?_⟩
  · have hdeg : ∀ T : Finset (Fin m),
        (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))).totalDegree ≤ T.card := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a T ha ih =>
        rw [Finset.prod_cons, Finset.card_cons]
        calc
          (MvPolynomial.X a *
              ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))).totalDegree
              ≤ (MvPolynomial.X a : MvPolynomial (Fin m) (ZMod 2)).totalDegree +
                (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + T.card := by
            rw [MvPolynomial.totalDegree_X]
            exact Nat.add_le_add_left ih 1
          _ = T.card + 1 := Nat.add_comm _ _
    exact le_trans (hdeg S) hS
  · ext b
    simp [map_prod, subsetMonomial_apply]

/-- `RM(r, m)` is the `ZMod 2`-span of the subset monomials `x^S` with `S.card ≤ r`. -/
theorem reedMullerBinary_eq_span_subsetMonomial (r m : ℕ) :
    reedMullerBinary r m =
      Submodule.span (ZMod 2)
        ((fun S : Finset (Fin m) ↦ subsetMonomial S) '' {S : Finset (Fin m) | S.card ≤ r}) := by
  apply le_antisymm
  · intro f hf
    rw [reedMullerBinary, Cslib.Code.mem_reedMuller] at hf
    rcases hf with ⟨P, hP, rfl⟩
    rw [P.as_sum]
    have heval : (fun x : Fin m → ZMod 2 ↦ MvPolynomial.eval x
        (∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d))) =
        ∑ d ∈ P.support, P.coeff d • subsetMonomial d.support := by
      ext x
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial, subsetMonomial_apply]
      congr 1
      rw [Finsupp.prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hpow : ∀ (a : ZMod 2) (e : ℕ), 0 < e → a ^ e = a := by
        intro a e he
        induction e with
        | zero => omega
        | succ e' ih =>
          cases e' with
          | zero => simp
          | succ e'' => rw [pow_succ, ih (by omega), zmod2_mul_self]
      exact hpow (x i) (d i) hpos
    rw [heval]
    refine Submodule.sum_mem _ fun d hd ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨d.support, ?_, rfl⟩
    have hcard : d.support.card ≤ d.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      calc d.support.card = ∑ _i ∈ d.support, 1 := by simp
        _ ≤ ∑ i ∈ d.support, d i :=
            Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact le_trans hcard (le_trans (MvPolynomial.le_totalDegree hd) hP)
  · rw [Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    exact subsetMonomial_mem_reedMullerBinary hS

/-- Exact dimension of `RM(r, m)`: the number of subsets of `Fin m` of size at most `r`. -/
theorem finrank_reedMullerBinary (r m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerBinary r m) =
      (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r).card := by
  let I := {S : Finset (Fin m) // S.card ≤ r}
  have hli : LinearIndependent (ZMod 2) (fun i : I ↦ subsetMonomial i.1) :=
    (linearIndependent_subsetMonomial m).comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span (ZMod 2) (Set.range fun i : I ↦ subsetMonomial i.1) =
      reedMullerBinary r m := by
    rw [reedMullerBinary_eq_span_subsetMonomial]
    congr 1; ext f; simp [I]
  rw [← hspan, finrank_span_eq_card hli]
  rw [Fintype.card_subtype]

/-! ### 2. Theorem A.2 (`thm:rm-dual`): Euclidean dual of binary Reed–Muller codes -/

/-- Sum of any subset monomial of degree `< m` over `𝔽₂^m` vanishes in `ZMod 2` (L600-601). -/
private theorem sum_subsetMonomial_eq_zero_of_lt {m : ℕ} {S : Finset (Fin m)} (hS : S.card < m) :
    ∑ b : Fin m → ZMod 2, subsetMonomial S b = 0 := by
  have hne : S ≠ Finset.univ := by
    intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hS; omega
  have hnot_sub : ¬ Finset.univ ⊆ S :=
    fun h ↦ hne (Finset.eq_univ_of_forall fun i ↦ h (Finset.mem_univ i))
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨j, _, hjS⟩ := hnot_sub
  -- Partition `𝔽₂^m` by `b j = 0` vs `b j = 1`
  let s0 := Finset.univ.filter fun b : Fin m → ZMod 2 ↦ b j = 0
  let s1 := Finset.univ.filter fun b : Fin m → ZMod 2 ↦ b j = 1
  have hunion : (Finset.univ : Finset (Fin m → ZMod 2)) = s0 ∪ s1 := by
    ext b
    simp only [s0, s1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    generalize b j = v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro b h0 h1
    simp only [s0, s1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1; exact absurd h1 (by decide)
  rw [hunion, Finset.sum_union hdisj]
  have hbij : (∑ b ∈ s1, subsetMonomial S b) = ∑ b ∈ s0, subsetMonomial S b := by
    symm
    refine Finset.sum_nbij (fun b ↦ b + Pi.single j 1) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [s0, s1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simp [hb]
    · intro b₁ _ b₂ _ h
      have := congrArg (· + Pi.single j (1 : ZMod 2)) h
      simpa [add_assoc, zmod2_add_self] using this
    · intro b hb
      rw [Finset.mem_coe] at hb
      simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨b + Pi.single j 1, ?_, ?_⟩
      · rw [Finset.mem_coe]
        simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and]
        simp [hb, zmod2_add_self]
      · ext i
        simp only [Pi.add_apply]
        by_cases hij : i = j
        · subst hij; simp [add_assoc, zmod2_add_self]
        · simp [Pi.single_eq_of_ne hij]
    · intro b _
      simp only [subsetMonomial_apply]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hjS (h ▸ hi)
      simp [Pi.single_eq_of_ne hij]
  rw [hbij, zmod2_add_self]

/-- **Theorem A.2 (`thm:rm-dual`)**: for any `r < m`, `RM(r, m)⊥ = RM(m - r - 1, m)`. -/
theorem reedMullerBinary_euclideanDual {r m : ℕ} (hr : r < m) :
    (reedMullerBinary r m).euclideanDual = reedMullerBinary (m - r - 1) m := by
  have hle : reedMullerBinary (m - r - 1) m ≤ (reedMullerBinary r m).euclideanDual := by
    rw [reedMullerBinary_eq_span_subsetMonomial (m - r - 1) m, Submodule.span_le]
    rintro _ ⟨T, hT, rfl⟩
    rw [SetLike.mem_coe, reedMullerBinary_eq_span_subsetMonomial r m,
      Submodule.mem_euclideanDual_span]
    rintro _ ⟨S, hS, rfl⟩
    unfold dotProduct
    simp_rw [subsetMonomial_mul]
    apply sum_subsetMonomial_eq_zero_of_lt
    have hcard : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
    have hS' : S.card ≤ r := hS
    have hT' : T.card ≤ m - r - 1 := hT
    omega
  have hdim_sum :
      Module.finrank (ZMod 2) (reedMullerBinary r m) +
        Module.finrank (ZMod 2) (reedMullerBinary (m - r - 1) m) =
      Fintype.card (Fin m → ZMod 2) := by
    rw [finrank_reedMullerBinary, finrank_reedMullerBinary]
    have hcompl :
        (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ m - r - 1).card =
        (Finset.univ.filter fun S : Finset (Fin m) ↦ ¬ S.card ≤ r).card := by
      refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      · intro S₁ _ S₂ _ h; exact compl_injective h
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨Tᶜ, ?_, compl_compl T⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.card_compl, Fintype.card_fin]
        omega
    have hpart :
        (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r).card +
        (Finset.univ.filter fun S : Finset (Fin m) ↦ ¬ S.card ≤ r).card =
        (Finset.univ : Finset (Finset (Fin m))).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext S; simp; omega
      · rw [Finset.disjoint_left]
        intro S h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2 h1
    rw [hcompl, hpart, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (reedMullerBinary r m)
  have hfin_eq : Module.finrank (ZMod 2) (reedMullerBinary (m - r - 1) m) =
      Module.finrank (ZMod 2) (reedMullerBinary r m).euclideanDual := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm

/-- Integer-order binary Reed–Muller duality for `r = 3` and any `n : ℕ`:
`RM(3, n)⊥ = reedMullerBinaryInt (n - 4) n`. -/
theorem reedMullerBinary_three_euclideanDual (n : ℕ) :
    (reedMullerBinary 3 n).euclideanDual = reedMullerBinaryInt ((n : ℤ) - 4) n := by
  by_cases hn : 4 ≤ n
  · have h0 : (0 : ℤ) ≤ (n : ℤ) - 4 := by omega
    have hto : ((n : ℤ) - 4).toNat = n - 3 - 1 := by omega
    simp only [reedMullerBinaryInt, h0, ↓reduceIte, hto]
    exact reedMullerBinary_euclideanDual (by omega)
  · have hneg : (n : ℤ) - 4 < 0 := by omega
    rw [reedMullerBinaryInt_of_neg hneg]
    have htop : reedMullerBinary 3 n = ⊤ := by
      have hfin : Module.finrank (ZMod 2) (reedMullerBinary 3 n) =
          Module.finrank (ZMod 2) ((Fin n → ZMod 2) → ZMod 2) := by
        rw [finrank_reedMullerBinary, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
        have hall : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ 3) = Finset.univ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
          omega
        rw [hall, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      exact Submodule.eq_top_of_finrank_eq hfin
    rw [htop, Submodule.euclideanDual_top_eq_bot]

/-! ### 3. Indicator polynomial and subset-monomial decomposition -/

private theorem zmod2_eq_indicator (u v : ZMod 2) :
    1 + u + v = if u = v then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> decide

private theorem zmod2_vec_eq_indicator {n : ℕ} (u v : Fin n → ZMod 2) :
    (∏ i : Fin n, (1 + u i + v i)) = if u = v then 1 else 0 := by
  classical
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun i _ ↦ by simp [zmod2_eq_indicator]
  · simp only [huv, ↓reduceIte]
    have hex : ∃ i : Fin n, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zmod2_eq_indicator, hi])

/-- **Definition 3.1**: the indicator polynomial `P_M : (Fin n → ZMod 2) → ZMod 2` of a binary
matrix `M`, sending a bitstring `b` to `1` iff `b` appears as a row of `M` an odd number of
times. -/
def indicatorPoly {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) → ZMod 2 :=
  fun b ↦ ∑ l : Fin k, ∏ i : Fin n, (1 + M l i + b i)

theorem indicatorPoly_apply {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) [DecidablePred fun l : Fin k ↦ M l = b] :
    indicatorPoly M b = ((Finset.univ.filter fun l : Fin k ↦ M l = b).card : ZMod 2) := by
  unfold indicatorPoly
  have hterm : ∀ l : Fin k, (∏ i : Fin n, (1 + M l i + b i)) =
      if M l = b then (1 : ZMod 2) else 0 := fun l ↦ by
    rw [zmod2_vec_eq_indicator]
    split_ifs <;> rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The indicator function `δ₀ : (Fin n → ZMod 2) → ZMod 2` of the all-zero bitstring `0`. -/
def zeroIndicator (n : ℕ) : (Fin n → ZMod 2) → ZMod 2 :=
  fun b ↦ ∏ i : Fin n, (1 + b i)

@[simp]
theorem zeroIndicator_zero (n : ℕ) : zeroIndicator n 0 = 1 := by
  simp [zeroIndicator]

theorem zeroIndicator_of_ne_zero {n : ℕ} {b : Fin n → ZMod 2} (hb : b ≠ 0) :
    zeroIndicator n b = 0 := by
  unfold zeroIndicator
  have hex : ∃ i : Fin n, b i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb (funext hall)
  obtain ⟨i, hi⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  generalize hbi : b i = v at hi ⊢
  fin_cases v
  · exact absurd rfl hi
  · decide

/-- Key summation identity: for any function `g : (Fin n → ZMod 2) → ZMod 2`, the dot product
`g ⬝ᵥ indicatorPoly M` equals the sum of `g` over all rows of `M`. -/
theorem dotProduct_indicatorPoly {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (g : (Fin n → ZMod 2) → ZMod 2) :
    g ⬝ᵥ indicatorPoly M = ∑ l : Fin k, g (M l) := by
  unfold dotProduct indicatorPoly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [zmod2_vec_eq_indicator]
  rw [Finset.sum_eq_single (M l)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ (M l)) hm

theorem one_dotProduct_indicatorPoly {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (fun _ : Fin n → ZMod 2 ↦ (1 : ZMod 2)) ⬝ᵥ indicatorPoly M = (k : ZMod 2) := by
  rw [dotProduct_indicatorPoly]
  simp

theorem triple_dotProduct_indicatorPoly {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (i j r : Fin n) :
    (fun b : Fin n → ZMod 2 ↦ b i * b j * b r) ⬝ᵥ indicatorPoly M =
      ∑ l : Fin k, M l i * M l j * M l r :=
  dotProduct_indicatorPoly M (fun b ↦ b i * b j * b r)

/-- Stacking two matrices vertically adds their indicator polynomials in `𝔽₂^{2^n}`. -/
theorem indicatorPoly_fromRows {k₁ k₂ n : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin k₂) (Fin n) (ZMod 2)) :
    indicatorPoly (Matrix.of (Fin.append M₁ M₂)) = indicatorPoly M₁ + indicatorPoly M₂ := by
  ext b
  simp only [indicatorPoly, Pi.add_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Matrix.of_apply]
    rw [congrFun (Fin.append_left M₁ M₂ l) i]
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Matrix.of_apply]
    rw [congrFun (Fin.append_right M₁ M₂ l) i]

/-- Every codeword `f ∈ reedMullerBinaryInt r n` is a `ZMod 2`-sum of distinct subset monomials
of cardinality at most `r`. -/
theorem exists_finset_subsetMonomial_eq_of_mem_reedMuller {n : ℕ} {r : ℤ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : f ∈ reedMullerBinaryInt r n) :
    ∃ 𝒮 : Finset (Finset (Fin n)),
      (∀ S ∈ 𝒮, (S.card : ℤ) ≤ r) ∧ f = ∑ S ∈ 𝒮, subsetMonomial S := by
  by_cases hr : 0 ≤ r
  · simp only [reedMullerBinaryInt, hr, ↓reduceIte] at hf
    rw [reedMullerBinary_eq_span_subsetMonomial] at hf
    let I := {S : Finset (Fin n) // S.card ≤ r.toNat}
    have hspan : Submodule.span (ZMod 2)
        ((fun S : Finset (Fin n) ↦ subsetMonomial S) '' {S : Finset (Fin n) | S.card ≤ r.toNat}) =
        Submodule.span (ZMod 2) (Set.range fun i : I ↦ subsetMonomial i.1) := by
      congr 1; ext g; simp [I]
    rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hf
    rcases hf with ⟨c, rfl⟩
    let 𝒮 : Finset (Finset (Fin n)) :=
      (Finset.univ.filter fun i : I ↦ c i = 1).map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨𝒮, ?_, ?_⟩
    · intro S hS
      simp only [𝒮, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hS
      rcases hS with ⟨i, _, rfl⟩
      have hi : i.1.card ≤ r.toNat := i.2
      omega
    · symm
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv : c i = 0 ∨ c i = 1 := by
        generalize c i = v
        fin_cases v
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hv with h | h <;> simp [h]
  · have hlt : r < 0 := by omega
    rw [reedMullerBinaryInt_of_neg hlt, Submodule.mem_bot] at hf
    exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [hf]⟩

/-! ### 4. Sharp Repaired Theorem 3.2 / A.3 (`thm:indicator`) and Counterexample -/

private theorem mem_reedMullerBinaryInt_sub_four_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    f ∈ reedMullerBinaryInt ((n : ℤ) - 4) n ↔
      (fun _ : Fin n → ZMod 2 ↦ (1 : ZMod 2)) ⬝ᵥ f = 0 ∧
      ∀ i j r : Fin n, (fun b : Fin n → ZMod 2 ↦ b i * b j * b r) ⬝ᵥ f = 0 := by
  rw [← reedMullerBinary_three_euclideanDual, reedMullerBinary_eq_span_subsetMonomial,
    Submodule.mem_euclideanDual_span]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h ⟨∅, by simp, rfl⟩
      simpa using h0
    · intro i j r
      have hcard : ({i, j, r} : Finset (Fin n)).card ≤ 3 := by
        have h1 : ({i, j, r} : Finset (Fin n)).card ≤ ({j, r} : Finset (Fin n)).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : ({j, r} : Finset (Fin n)).card ≤ ({r} : Finset (Fin n)).card + 1 :=
          Finset.card_insert_le _ _
        simp only [Finset.card_singleton] at h2
        omega
      have hdot := h ⟨{i, j, r}, hcard, rfl⟩
      dsimp only at hdot
      have hfun_eq : subsetMonomial ({i, j, r} : Finset (Fin n)) =
          fun b : Fin n → ZMod 2 ↦ b i * b j * b r := by
        ext b
        simp only [subsetMonomial_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hir : i = r
          · subst hir; simp [zmod2_mul_self]
          · rw [Finset.insert_eq_of_mem (by simp), Finset.prod_pair hir, zmod2_mul_self]
        · by_cases hir : i = r
          · subst hir
            rw [Finset.insert_eq_of_mem (by simp), Finset.prod_pair (Ne.symm hij),
              mul_right_comm, zmod2_mul_self, mul_comm]
          · by_cases hjr : j = r
            · subst hjr
              have hpair : ({i, j, j} : Finset (Fin n)) = {i, j} := by
                ext x; simp
              rw [hpair, Finset.prod_pair hij, mul_assoc, zmod2_mul_self]
            · rw [Finset.prod_insert (by simp [hij, hir]), Finset.prod_pair hjr, mul_assoc]
      rw [hfun_eq] at hdot
      exact hdot
  · rintro ⟨h1, h3⟩ _ ⟨S, hS, rfl⟩
    dsimp only
    have hcard : S.card ≤ 3 := hS
    interval_cases hc : S.card
    · rw [Finset.card_eq_zero.mp hc, subsetMonomial_empty]; exact h1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      have hfun : subsetMonomial ({i} : Finset (Fin n)) =
          fun b : Fin n → ZMod 2 ↦ b i * b i * b i := by
        ext b; simp [zmod2_mul_self]
      rw [hfun]; exact h3 i i i
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      have hfun : subsetMonomial ({i, j} : Finset (Fin n)) =
          fun b : Fin n → ZMod 2 ↦ b i * b j * b j := by
        ext b; simp [Finset.prod_pair hij, mul_assoc, zmod2_mul_self]
      rw [hfun]; exact h3 i j j
    · obtain ⟨i, j, r, hij, hir, hjr, rfl⟩ := Finset.card_eq_three.mp hc
      have hfun : subsetMonomial ({i, j, r} : Finset (Fin n)) =
          fun b : Fin n → ZMod 2 ↦ b i * b j * b r := by
        ext b
        simp only [subsetMonomial_apply]
        rw [Finset.prod_insert (by simp [hij, hir]), Finset.prod_pair hjr, mul_assoc]
      rw [hfun]; exact h3 i j r

/-- **Sharp Repaired Theorem 3.2 / A.3 (even row count, all `n : ℕ`)**:
When `M` has an even number of rows, `M` is semi-triorthogonal if and only if its indicator
polynomial `P_M` belongs to `RM(n - 4, n)`. -/
theorem isSemiTriorthogonal_iff_indicatorPoly_mem_of_even {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (hk : Even k) :
    IsSemiTriorthogonal M ↔ indicatorPoly M ∈ reedMullerBinaryInt ((n : ℤ) - 4) n := by
  rw [isSemiTriorthogonal_iff_zmod2, mem_reedMullerBinaryInt_sub_four_iff]
  simp_rw [← triple_dotProduct_indicatorPoly]
  rw [one_dotProduct_indicatorPoly]
  have hk0 : (k : ZMod 2) = 0 := by
    obtain ⟨m, rfl⟩ := hk
    push_cast
    exact zmod2_add_self (m : ZMod 2)
  simp [hk0]

/-- **Sharp Repaired Theorem 3.2 / A.3 (unconditional for all `k, n : ℕ`)**:
A binary matrix `M` with `n` columns is semi-triorthogonal if and only if its indicator
polynomial `P_M` belongs to `RM(n - 4, n)` modulo the zero-bitstring indicator `δ₀`. -/
theorem isSemiTriorthogonal_iff_indicatorPoly_mod_zero {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    IsSemiTriorthogonal M ↔
      ∃ c : ZMod 2,
        indicatorPoly M + c • zeroIndicator n ∈ reedMullerBinaryInt ((n : ℤ) - 4) n := by
  have h1_zero : (fun _ : Fin n → ZMod 2 ↦ (1 : ZMod 2)) ⬝ᵥ zeroIndicator n = 1 := by
    unfold dotProduct
    rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
    · simp [zeroIndicator_zero]
    · intro b _ hb; simp [zeroIndicator_of_ne_zero hb]
    · intro hm; exact absurd (Finset.mem_univ 0) hm
  have h3_zero : ∀ i j r : Fin n,
      (fun b : Fin n → ZMod 2 ↦ b i * b j * b r) ⬝ᵥ zeroIndicator n = 0 := by
    intro i j r
    unfold dotProduct
    rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
    · simp [zeroIndicator_zero]
    · intro b _ hb; simp [zeroIndicator_of_ne_zero hb]
    · intro hm; exact absurd (Finset.mem_univ 0) hm
  constructor
  · intro hSemi
    refine ⟨(k : ZMod 2), ?_⟩
    rw [mem_reedMullerBinaryInt_sub_four_iff]
    refine ⟨?_, ?_⟩
    · rw [dotProduct_add, dotProduct_smul, one_dotProduct_indicatorPoly, h1_zero, smul_eq_mul,
        mul_one]
      exact zmod2_add_self (k : ZMod 2)
    · intro i j r
      rw [dotProduct_add, dotProduct_smul, triple_dotProduct_indicatorPoly, h3_zero, smul_zero,
        add_zero]
      exact (isSemiTriorthogonal_iff_zmod2 M).mp hSemi i j r
  · rintro ⟨c, hc⟩
    rw [mem_reedMullerBinaryInt_sub_four_iff] at hc
    rw [isSemiTriorthogonal_iff_zmod2]
    intro i j r
    have h := hc.2 i j r
    rw [dotProduct_add, dotProduct_smul, triple_dotProduct_indicatorPoly, h3_zero, smul_zero,
      add_zero] at h
    exact h

/-- **Counterexample to the literal statement of Theorem 3.2 (`thm:indicator`)**:
Both the `15 × 4` matrix `sn14Matrix` from Example 1.1 (`eq:sn-1-4-matrix`) and the `1 × 4`
zero matrix are triorthogonal (hence semi-triorthogonal), yet neither indicator polynomial lies
in `RM(0, 4)` (in fact, neither lies even in `RM(3, 4)`). -/
theorem indicatorPoly_literal_counterexample :
    (IsTriorthogonal sn14Matrix ∧ IsSemiTriorthogonal sn14Matrix ∧
      indicatorPoly sn14Matrix ∉ reedMullerBinary 0 4 ∧
      indicatorPoly sn14Matrix ∉ reedMullerBinary 3 4) ∧
    (IsTriorthogonal (0 : Matrix (Fin 1) (Fin 4) (ZMod 2)) ∧
      IsSemiTriorthogonal (0 : Matrix (Fin 1) (Fin 4) (ZMod 2)) ∧
      indicatorPoly (0 : Matrix (Fin 1) (Fin 4) (ZMod 2)) ∉ reedMullerBinary 0 4 ∧
      indicatorPoly (0 : Matrix (Fin 1) (Fin 4) (ZMod 2)) ∉ reedMullerBinary 3 4) := by
  have hnot_rm3_of_odd : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin 4) (ZMod 2)),
      (k : ZMod 2) = 1 → indicatorPoly M ∉ reedMullerBinary 3 4 := by
    intro k M hk hmem
    have hdual : reedMullerBinary 3 4 = (reedMullerBinary 0 4).euclideanDual := by
      rw [reedMullerBinary_euclideanDual (by omega : 0 < 4)]
    rw [hdual, Submodule.mem_euclideanDual] at hmem
    have h1 : (fun _ : Fin 4 → ZMod 2 ↦ (1 : ZMod 2)) ∈ reedMullerBinary 0 4 := by
      simpa using subsetMonomial_mem_reedMullerBinary (r := 0) (m := 4) (S := ∅) (by simp)
    have h0 := hmem _ h1
    rw [one_dotProduct_indicatorPoly, hk] at h0
    exact absurd h0 (by decide)
  have hsub : reedMullerBinary 0 4 ≤ reedMullerBinary 3 4 := by
    rw [reedMullerBinary_eq_span_subsetMonomial 0 4, reedMullerBinary_eq_span_subsetMonomial 3 4]
    exact Submodule.span_mono (Set.image_mono fun S hS ↦ by
      change S.card ≤ 0 at hS; change S.card ≤ 3; omega)
  have hzero_tri : IsTriorthogonal (0 : Matrix (Fin 1) (Fin 4) (ZMod 2)) :=
    (isTriorthogonal_iff _).mpr ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩
  have hsn_not3 := hnot_rm3_of_odd sn14Matrix (by decide)
  have hzero_not3 := hnot_rm3_of_odd (0 : Matrix (Fin 1) (Fin 4) (ZMod 2)) (by decide)
  exact ⟨⟨isTriorthogonal_sn14Matrix, isTriorthogonal_sn14Matrix.isSemiTriorthogonal,
      fun h0 ↦ hsn_not3 (hsub h0), hsn_not3⟩,
    ⟨hzero_tri, hzero_tri.isSemiTriorthogonal,
      fun h0 ↦ hzero_not3 (hsub h0), hzero_not3⟩⟩

end Papers.arxiv_2404_07828
