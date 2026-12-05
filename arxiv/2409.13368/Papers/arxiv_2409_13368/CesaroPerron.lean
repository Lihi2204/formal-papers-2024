module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Combinatorial Identities, Cesàro Iteration, and Main Terms (`§2`)

This module formalizes the combinatorial inclusion-exclusion decomposition and Cesàro main-term
estimates in Section 2 of Thi Thu Nguyen, *Goldbach representations with several primes*
(`arXiv:2409.13368v1`, §2):

* **Circle-method orthogonality and inclusion-exclusion (`\eqref{B_k}`, `\eqref{tong S_k}`)**:
  expansion of `S_0(α, x)^k = ∑_{n ≤ kx} B_k(n, x) e(n α)`, extraction of partial sums via
  `∫_0^1 S_0(α, x)^k I(X, -α) dα`, definition of the partial-weight sums `I_i`, and the
  inclusion-exclusion identity decomposing `S_k(X)` into `I_0, I_1, …, I_k`.
* **Main term of `I_k` (`\eqref{I_k}`)**: exact binomial identity `I_k = \binom{⌊X⌋₊}{k}` and
  asymptotic `I_k = X^k / k! + O(X^{k - 1})`.
* **Iterated Chebyshev sums `ψ_j(x)` and `I_{k-1}` (`\eqref{j+1}`, `\eqref{j}`, `\eqref{I_k-1}`)**:
  integral recursion `ψ_{j+1}(x) = ∫_0^x ψ_j(t) dt`, difference bound
  `ψ_j(x + 1) - ψ_j(x) = O(x^j)` for `j ≥ 1`, unconditional Montgomery–Vaughan explicit formula
  for `ψ_1(x)`, inductive explicit formula for `ψ_j(x)` (`j ≥ 1`), and main term of `I_{k-1}`.
* **Iterated Goldbach sums `T_j(X, m)`, `I_i` (`\eqref{Tj}`, `\eqref{I_i}`), and binomial
  cancellation**: integral recursion `T_{j+1}(X, m) = ∫_0^X T_j(t, m) dt`, approximation
  `I_i = T_i(X, k - i) + O(X^{k - 1})`, inductive main-term propagation, binomial cancellation
  identities, and first-difference bound `|H_k(n) - H_k(n - 1)| ≤ C n^{k - 1}`.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 2 circle-method orthogonality
  `\eqref{B_k}`, inclusion-exclusion `\eqref{tong S_k}`, `\eqref{I_k}`, and `\eqref{j+1}`.
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2409_13368

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Real Topology
open TauCeti TauCeti.Contour RiemannZeta
open scoped BigOperators ArithmeticFunction

private noncomputable def vLine (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * I

private noncomputable def explicitKernel (x s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * x ^ (s + 1) / (s * (s + 1))

private noncomputable def perronDiff (n : ℕ) (c T v : ℝ) : ℂ :=
  truncatedPerronKernel (v / (n : ℝ)) c T - perronStep (v / (n : ℝ))

private noncomputable def lTermΛ (s : ℂ) (n : ℕ) : ℂ := LSeries.term (fun m ↦ (Λ m : ℂ)) s n

/-! ### 1. Circle-method orthogonality and inclusion-exclusion (`\eqref{B_k}`) -/

/-- Finset of `k`-tuples in `{1, …, n}`. -/
abbrev piFin (k n : ℕ) := Fintype.piFinset (fun _ : Fin k ↦ Icc 1 n)

private lemma two_pi_I_ne_zero : 2 * (π : ℂ) * I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

private lemma uIcc_subset_of_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hac : c ≤ a)
    (hbd : b ≤ d) : Set.uIcc a b ⊆ Set.uIcc c d := by
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]; exact Set.Icc_subset_Icc hac hbd

private lemma prod_addChar_mul {ι : Type*} (s : Finset ι) (f : ι → ℕ) (α : ℝ) :
    ∏ i ∈ s, addChar ((f i : ℝ) * α) = addChar (((∑ i ∈ s, f i : ℕ) : ℝ) * α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [addChar_zero]
  | insert a t ha ih =>
    rw [prod_insert ha, ih, ← addChar_add, sum_insert ha]; congr 1; push_cast; ring

lemma sum_pi_univ_eq_piFinset {k : ℕ} {β : Type*} [AddCommMonoid β] (s : Finset ℕ)
    (f : (Fin k → ℕ) → β) :
    (∑ a ∈ (univ : Finset (Fin k)).pi (fun _ ↦ s), f fun r ↦ a r (mem_univ r)) =
      ∑ a ∈ Fintype.piFinset fun _ : Fin k ↦ s, f a :=
  sum_nbij (fun a r ↦ a r (mem_univ r))
    (fun _ ha ↦ Fintype.mem_piFinset.mpr fun r ↦ mem_pi.mp ha r (mem_univ r))
    (fun _ _ _ _ h ↦ funext fun r ↦ funext fun _ ↦ congrFun h r)
    (fun a ha ↦ ⟨fun r _ ↦ a r, mem_pi.mpr fun r _ ↦ Fintype.mem_piFinset.mp ha r, rfl⟩)
    fun _ _ ↦ rfl

lemma mem_piFin_of_sum_eq {k m n : ℕ} {a : Fin k → ℕ}
    (ha : a ∈ piFin k n) (hsum : ∑ r : Fin k, a r = m) : a ∈ piFin k m :=
  Fintype.mem_piFinset.mpr fun j ↦ mem_Icc.mpr ⟨(mem_Icc.mp (Fintype.mem_piFinset.mp ha j)).1, by
    have := single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ j); omega⟩

lemma sum_piFin_eq_of_le {k m n : ℕ} {β : Type*} [AddCommMonoid β] (hmn : m ≤ n)
    (f : (Fin k → ℕ) → β) (hf : ∀ a ∈ piFin k n, a ∉ piFin k m → f a = 0) :
    (∑ a ∈ piFin k n, f a) = ∑ a ∈ piFin k m, f a :=
  (sum_subset (fun _ ha ↦ Fintype.mem_piFinset.mpr fun j ↦ mem_Icc.mpr
    ⟨(mem_Icc.mp (Fintype.mem_piFinset.mp ha j)).1,
     (mem_Icc.mp (Fintype.mem_piFinset.mp ha j)).2.trans hmn⟩) hf).symm

private lemma piFin_zero_eq_singleton {α : Type*} (s : Finset α) :
    Fintype.piFinset (fun _ : Fin 0 ↦ s) = {Fin.elim0} := by
  ext a; simp only [Fintype.mem_piFinset, mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩

private lemma piFin_succ_sum_eq {α β : Type*} [AddCommMonoid β] (k : ℕ) (s : Finset α)
    (F : (Fin (k + 1) → α) → β) :
    (∑ a ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ s), F a) =
      ∑ a' ∈ Fintype.piFinset (fun _ : Fin k ↦ s), ∑ x ∈ s, F (Fin.lastCases x a') := by
  rw [← sum_nbij (fun p : (Fin k → α) × α ↦ Fin.lastCases p.2 p.1)
    (fun p hp ↦ Fintype.mem_piFinset.mpr fun i ↦ by
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      cases i using Fin.lastCases with
      | cast j => simp [Fintype.mem_piFinset.mp hp1]
      | last => simp [hp2])
    (fun _ _ _ _ h ↦ Prod.ext (funext fun j ↦ by simpa using congrFun h j.castSucc)
      (by simpa using congrFun h (Fin.last k)))
    (fun a ha ↦ ⟨(fun j ↦ a j.castSucc, a (Fin.last k)),
      mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp ha _,
        Fintype.mem_piFinset.mp ha _⟩,
      funext fun i ↦ by cases i using Fin.lastCases <;> simp⟩) (fun _ _ ↦ rfl), sum_product]

/-- Expansion `S_0(α, x)^k = ∑_{1 ≤ n ≤ k⌊x⌋₊} B_k(n, x) e(n α)` for `k ≥ 1`. -/
theorem expSumCentered_pow_eq_sum {k : ℕ} (hk : 1 ≤ k) (x α : ℝ) : expSumCentered α x ^ k =
      ∑ n ∈ Icc 1 (k * ⌊x⌋₊), (centeredGoldbachCoeff k n x : ℂ) * addChar ((n : ℝ) * α) := by
  rw [expSumCentered_def,
    show (∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α)) ^ k =
      ∏ _ ∈ (univ : Finset (Fin k)),
        ∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α) by simp,
    Finset.prod_univ_sum]
  have hmaps : ∀ a ∈ piFin k ⌊x⌋₊, (∑ i : Fin k, a i) ∈ Icc 1 (k * ⌊x⌋₊) := fun a ha ↦
    mem_Icc.mpr ⟨hk.trans (by
      simpa [smul_eq_mul] using sum_le_sum (s := univ) (f := fun _ : Fin k ↦ 1) (g := a)
        fun i _ ↦ (mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).1), by
      simpa [smul_eq_mul] using sum_le_sum (s := univ) (f := a) (g := fun _ : Fin k ↦ ⌊x⌋₊)
        fun i _ ↦ (mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).2⟩
  rw [sum_congr rfl (fun _ _ ↦ by rw [prod_mul_distrib, prod_addChar_mul]),
    ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [centeredGoldbachCoeff_def, sum_pi_univ_eq_piFinset (Icc 1 ⌊x⌋₊)
    (fun a : Fin k → ℕ ↦ if ∑ i : Fin k, a i = n then ∏ i : Fin k, vonMangoldtCentered (a i) else
      0),
    ofReal_sum, sum_mul, sum_filter]
  exact sum_congr rfl fun a _ ↦ by by_cases hsum : ∑ i : Fin k, a i = n <;> simp [hsum, ofReal_prod]

private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [sum_insert hi]; rw [intervalIntegral.integral_add (hf i (mem_insert_self i t))
      ((IntervalIntegrable.sum t fun j hj ↦ hf j (mem_insert_of_mem hj)).congr
        fun x _ ↦ Finset.sum_apply x t f), ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

private lemma integral_addChar_intCast_mul (d : ℤ) :
    ∫ α in (0 : ℝ)..1, addChar ((d : ℝ) * α) = if d = 0 then 1 else 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [addChar_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim]; set c : ℂ := 2 * (π : ℂ) * I * (d : ℂ)
    have hc : c ≠ 0 := mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.mpr hd)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ ↦
        (((ofRealCLM.hasDerivAt (x := α)).const_mul c).cexp).div_const c |>.congr_deriv (by
          simp only [ofRealCLM_apply, ofReal_one, mul_one]; rw [mul_div_cancel_right₀ _ hc,
            addChar_def]; congr 1; dsimp only [c]; push_cast; ring))
      ((by simp_rw [addChar_def]; fun_prop : Continuous fun α : ℝ ↦
        addChar ((d : ℝ) * α)).intervalIntegrable 0 1)]
    simp only [ofRealCLM_apply, ofReal_one, ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    rw [show c = (d : ℂ) * (2 * (π : ℂ) * I) by dsimp only [c]; ring,
      exp_int_mul_two_pi_mul_I, sub_self]

/-- Circle-method extraction `∫_0^1 S_0(α, x)^k I(X, -α) dα = ∑_{n ≤ X} B_k(n, x)`
for `k ≥ 1` and `X ≤ x`. -/
theorem integral_expSumCentered_pow_mul_dirichletKernel {k : ℕ} (hk : 1 ≤ k)
    {X x : ℝ} (hXx : X ≤ x) :
    ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α) =
      ∑ n ∈ Icc 1 ⌊X⌋₊, (centeredGoldbachCoeff k n x : ℂ) := by
  have hint : ∀ n m : ℕ, IntervalIntegrable (fun α : ℝ ↦ ((centeredGoldbachCoeff k n x : ℂ) *
      addChar ((n : ℝ) * α)) * addChar ((m : ℝ) * (-α))) volume 0 1 := fun _ _ ↦
    (by simp_rw [addChar_def]; fun_prop : Continuous fun α : ℝ ↦
      ((centeredGoldbachCoeff k _ x : ℂ) * addChar ((_ : ℝ) * α)) *
        addChar ((_ : ℝ) * (-α))).intervalIntegrable 0 1
  have hexp_prod : ∀ α : ℝ, expSumCentered α x ^ k * dirichletKernel X (-α) =
      ∑ n ∈ Icc 1 (k * ⌊x⌋₊), ∑ m ∈ Icc 1 ⌊X⌋₊,
        ((centeredGoldbachCoeff k n x : ℂ) * addChar ((n : ℝ) * α)) * addChar ((m : ℝ) * (-α)) := by
    intro α
    rw [expSumCentered_pow_eq_sum hk x α, dirichletKernel_def, sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  simp_rw [hexp_prod]
  rw [intervalIntegral_finset_sum _ _ 0 1 fun n _ ↦
    (IntervalIntegrable.sum _ fun m _ ↦ hint n m).congr fun α _ ↦ Finset.sum_apply α _ _]
  have hterm : ∀ n ∈ Icc 1 (k * ⌊x⌋₊), (∫ α in (0 : ℝ)..1, ∑ m ∈ Icc 1 ⌊X⌋₊,
        ((centeredGoldbachCoeff k n x : ℂ) * addChar ((n : ℝ) * α)) * addChar ((m : ℝ) * (-α))) =
        if n ∈ Icc 1 ⌊X⌋₊ then (centeredGoldbachCoeff k n x : ℂ) else 0 := fun n _ ↦ by
    rw [intervalIntegral_finset_sum _ _ 0 1 fun m _ ↦ hint n m, sum_congr rfl fun m _ ↦ by
        simp_rw [(fun α : ℝ ↦ by rw [mul_assoc, ← addChar_add]; congr 2; push_cast; ring :
          ∀ α : ℝ, ((centeredGoldbachCoeff k n x : ℂ) * addChar ((n : ℝ) * α)) *
            addChar ((m : ℝ) * (-α)) =
            (centeredGoldbachCoeff k n x : ℂ) * addChar ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))]
        rw [intervalIntegral.integral_const_mul, integral_addChar_intCast_mul], ← mul_sum]
    by_cases hnX : n ∈ Icc 1 ⌊X⌋₊
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hnX).elim), sum_eq_single n]
      · simp
      · intro m _ hmn; simp [show (n : ℤ) - (m : ℤ) ≠ 0 by omega]
      · exact fun hnot ↦ (hnot hnX).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hnX h).elim), sum_eq_zero fun m hm ↦ by
          simp [show (n : ℤ) - (m : ℤ) ≠ 0 by intro h; exact hnX ((by omega : m = n) ▸ hm)],
        mul_zero]
  rw [sum_congr rfl hterm, ← sum_subset fun n hn ↦ mem_Icc.mpr ⟨(mem_Icc.mp hn).1,
    (mem_Icc.mp hn).2.trans ((Nat.floor_mono hXx).trans (Nat.le_mul_of_pos_left ⌊x⌋₊ hk))⟩]
  · exact sum_congr rfl fun _ hn ↦ ite_eq_left_iff.mpr fun h ↦ (h hn).elim
  · exact fun _ _ hnX ↦ ite_eq_right_iff.mpr fun h ↦ (hnX h).elim

/-- Partial-weight sums `I_i = ∑_{n ≤ X} ∑_{n_1 + ⋯ + n_k = n} Λ(n_{i+1}) ⋯ Λ(n_k)`
for `0 ≤ i ≤ k`. -/
noncomputable def subGoldbachSum (k i : ℕ) (X : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    ∑ a ∈ (Finset.univ : Finset (Fin k)).pi (fun _ : Fin k ↦ Finset.Icc 1 n),
      if ∑ r : Fin k, a r (Finset.mem_univ r) = n then
        ∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ i ≤ (r : ℕ)), Λ (a r (Finset.mem_univ r))
      else 0

/-- Definitional unfolding of `subGoldbachSum`. -/
theorem subGoldbachSum_def (k i : ℕ) (X : ℝ) : subGoldbachSum k i X = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ∑ a ∈ (Finset.univ : Finset (Fin k)).pi (fun _ : Fin k ↦ Finset.Icc 1 n),
          if ∑ r : Fin k, a r (Finset.mem_univ r) = n then
            ∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ i ≤ (r : ℕ)), Λ (a r (Finset.mem_univ r))
          else 0 := rfl

lemma subGoldbachSum_eq_sum_piFin (k i : ℕ) (X : ℝ) :
    subGoldbachSum k i X = ∑ n ∈ Icc 1 ⌊X⌋₊, ∑ a ∈ piFin k n,
      if ∑ r, a r = n then ∏ r ∈ univ.filter (fun r : Fin k ↦ i ≤ (r : ℕ)), Λ (a r) else 0 := by
  rw [subGoldbachSum_def]; exact sum_congr rfl fun n _ ↦ sum_pi_univ_eq_piFinset (Icc 1 n)
    (fun a ↦ if ∑ r, a r = n then ∏ r ∈ univ.filter (fun r : Fin k ↦ i ≤ (r : ℕ)), Λ (a r) else 0)

/-- At `i = 0`, `subGoldbachSum k 0 X = S_k(X)`. -/
@[simp, grind =]
theorem subGoldbachSum_zero (k : ℕ) (X : ℝ) : subGoldbachSum k 0 X = goldbachAverage k X := by
  rw [subGoldbachSum_def, goldbachAverage_def]; refine sum_congr rfl fun n _ ↦ ?_
  rw [goldbachWeight_eq_sum_pi]; refine sum_congr rfl fun a _ ↦ ?_
  rw [show univ.filter (fun r : Fin k ↦ 0 ≤ (r : ℕ)) = univ by ext r; simp]

private lemma fiber_sum_prod_sdiff_eq {k i n : ℕ} (hik : i ≤ k) (S : Finset (Fin k))
    (hS : S.card = i) :
    (∑ a ∈ piFin k n, if ∑ r, a r = n then ∏ r ∈ univ \ S, Λ (a r) else 0) =
      ∑ a ∈ piFin k n, if ∑ r, a r = n then
        ∏ r ∈ univ.filter (fun r : Fin k ↦ i ≤ r), Λ (a r) else 0 := by
  let L : Finset (Fin k) := univ.filter (fun r : Fin k ↦ (r : ℕ) < i)
  have hL_card : L.card = i := by
    simpa using card_bij (fun (r : Fin k) _ ↦ (r : ℕ))
      (fun r hr ↦ mem_range.mpr (mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (mem_range.mp hm).trans_le hik⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp
        hm⟩, rfl⟩)
  let σ : Equiv.Perm (Fin k) := Equiv.extendSubtype
    (Finset.equivOfCardEq (hS.trans hL_card.symm))
  have hσ_mem : ∀ r : Fin k, σ r ∈ L ↔ r ∈ S := fun r ↦
    ⟨fun hL ↦ by by_contra hr; exact Equiv.extendSubtype_not_mem _ r hr hL,
     fun hr ↦ Equiv.extendSubtype_mem _ r hr⟩
  have hfilter_L : univ.filter (fun r : Fin k ↦ i ≤ (r : ℕ)) = univ \ L := by
    ext r
    simp only [L, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_lt]
  rw [hfilter_L]
  refine sum_nbij (fun a r ↦ a (σ.symm r))
    (fun _ ha ↦ Fintype.mem_piFinset.mpr fun _ ↦ Fintype.mem_piFinset.mp ha _)
    (fun _ _ _ _ h ↦ funext fun r ↦ by simpa using congrFun h (σ r))
    (fun b hb ↦ ⟨fun r ↦ b (σ r), Fintype.mem_piFinset.mpr fun _ ↦ Fintype.mem_piFinset.mp hb _,
      funext fun r ↦ congrArg b (σ.apply_symm_apply r)⟩) fun a _ ↦ ?_
  rw [Equiv.sum_comp σ.symm a]; split_ifs with h
  · exact prod_nbij σ
      (fun r hr ↦ mem_sdiff.mpr ⟨mem_univ _, fun hL ↦ (mem_sdiff.mp hr).2 ((hσ_mem r).mp hL)⟩)
      (fun _ _ _ _ h' ↦ σ.injective h')
      (fun r' hr' ↦ ⟨σ.symm r', mem_sdiff.mpr ⟨mem_univ _, fun hS' ↦
        (mem_sdiff.mp hr').2 (by simpa using (hσ_mem (σ.symm r')).mpr hS')⟩, σ.apply_symm_apply r'⟩)
      fun r _ ↦ by simp only [Equiv.symm_apply_apply]
  · rfl

private lemma centeredGoldbachCoeff_eq_sum_of_le {k n : ℕ} {x : ℝ} (hnx : n ≤ ⌊x⌋₊) :
    centeredGoldbachCoeff k n x =
      ∑ a ∈ piFin k n, if ∑ r, a r = n then ∏ r, vonMangoldtCentered (a r) else 0 := by
  rw [centeredGoldbachCoeff_def, sum_pi_univ_eq_piFinset (Icc 1 ⌊x⌋₊)
    (fun a ↦ if ∑ r, a r = n then ∏ r, vonMangoldtCentered (a r) else 0)]
  exact sum_piFin_eq_of_le hnx _ fun a ha hnot ↦
    ite_eq_right_iff.mpr fun hsum ↦ (hnot (mem_piFin_of_sum_eq ha hsum)).elim

/-- Inclusion-exclusion identity for centered Goldbach circle integrals: for `k ≥ 2` and `X ≤ x`,
`S_k(X) = ∫_0^1 S_0(α, x)^k I(X, -α) dα + ∑_{i=1}^{k-2} (-1)^{i+1} \binom{k}{i} I_i
+ (-1)^k k I_{k-1} + (-1)^{k+1} I_k`. -/
theorem goldbachAverage_eq_circle_decomp {k : ℕ} (hk : 2 ≤ k) {X x : ℝ} (hXx : X ≤ x) :
    (goldbachAverage k X : ℂ) =
      (∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α)) +
        ∑ i ∈ Finset.Icc 1 (k - 2),
          ((-1 : ℂ) ^ (i + 1) * (k.choose i : ℂ) * (subGoldbachSum k i X : ℂ)) +
        (-1 : ℂ) ^ k * (k : ℂ) * (subGoldbachSum k (k - 1) X : ℂ) +
        (-1 : ℂ) ^ (k + 1) * (subGoldbachSum k k X : ℂ) := by
  have hprod_vm : ∀ f : Fin k → ℕ, (∏ r : Fin k, vonMangoldtCentered (f r)) =
      ∑ S ∈ (univ : Finset (Fin k)).powerset,
        (-1 : ℝ) ^ S.card * ∏ r ∈ univ \ S, Λ (f r) := fun f ↦ by
    rw [show (∏ r : Fin k, vonMangoldtCentered (f r)) = ∏ r ∈ univ, ((-1 : ℝ) + Λ (f r)) from
      prod_congr rfl fun r _ ↦ by rw [vonMangoldtCentered_def]; ring, prod_add]
    exact sum_congr rfl fun _ _ ↦ by simp only [prod_const]
  have hreal : (∑ n ∈ Icc 1 ⌊X⌋₊, centeredGoldbachCoeff k n x) =
      ∑ i ∈ Icc 0 k, (-1 : ℝ) ^ i * (k.choose i : ℝ) * subGoldbachSum k i X := by
    have h1 : (∑ n ∈ Icc 1 ⌊X⌋₊, centeredGoldbachCoeff k n x) =
        ∑ n ∈ Icc 1 ⌊X⌋₊, ∑ a ∈ piFin k n, ∑ S ∈ (univ : Finset (Fin k)).powerset,
          if ∑ r, a r = n then (-1 : ℝ) ^ S.card * ∏ r ∈ univ \ S, Λ (a r) else 0 :=
      sum_congr rfl fun n hn ↦ by
        rw [centeredGoldbachCoeff_eq_sum_of_le ((mem_Icc.mp hn).2.trans (Nat.floor_mono hXx))]
        exact sum_congr rfl fun a _ ↦ by by_cases hsum : ∑ r, a r = n <;> simp [hsum, hprod_vm]
    have h2 :
        (∑ n ∈ Icc 1 ⌊X⌋₊, ∑ a ∈ piFin k n, ∑ S ∈ (univ : Finset (Fin k)).powerset,
          if ∑ r, a r = n then (-1 : ℝ) ^ S.card * ∏ r ∈ univ \ S, Λ (a r) else 0) =
        ∑ S ∈ (univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ S.card *
          ∑ n ∈ Icc 1 ⌊X⌋₊, ∑ a ∈ piFin k n,
            if ∑ r, a r = n then ∏ r ∈ univ \ S, Λ (a r) else 0 := by
      rw [sum_congr rfl (fun _ _ ↦ sum_comm), sum_comm]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    rw [h1, h2, ← sum_fiberwise_of_maps_to fun S (_ : S ∈ (univ : Finset (Fin k)).powerset) ↦
      mem_Icc.mpr ⟨Nat.zero_le _, (card_le_univ S).trans_eq (Fintype.card_fin k)⟩]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_congr rfl fun S hS ↦ by
        have hScard : S.card = i := (mem_filter.mp hS).2
        have hsum_eq :
            (∑ n ∈ Icc 1 ⌊X⌋₊, ∑ a ∈ piFin k n,
              if ∑ r, a r = n then ∏ r ∈ univ \ S, Λ (a r) else 0) =
            subGoldbachSum k i X := by
          rw [subGoldbachSum_eq_sum_piFin]
          exact sum_congr rfl fun n _ ↦ fiber_sum_prod_sdiff_eq (mem_Icc.mp hi).2 S hScard
        rw [hScard, hsum_eq],
      sum_const, ← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hsplit : (∑ i ∈ Icc 0 k, (-1 : ℝ) ^ i * (k.choose i : ℝ) * subGoldbachSum k i X) =
      goldbachAverage k X +
        (∑ i ∈ Icc 1 (k - 2), (-1 : ℝ) ^ i * (k.choose i : ℝ) * subGoldbachSum k i X) +
        (-1 : ℝ) ^ (k - 1) * (k : ℝ) * subGoldbachSum k (k - 1) X +
        (-1 : ℝ) ^ k * subGoldbachSum k k X := by
    have hchoose_pred : (k.choose (k - 1) : ℝ) = (k : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.choose_succ_self_right]
    have hIcc1 : Icc 1 (k - 1) = insert (k - 1) (Icc 1 (k - 2)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [show Icc 0 k = insert 0 (Icc 1 k) by ext i; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp),
      show Icc 1 k = insert k (Icc 1 (k - 1)) by ext i; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp; omega), hIcc1, sum_insert (by simp; omega)]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, subGoldbachSum_zero,
      Nat.choose_self, hchoose_pred]
    ring
  rw [integral_expSumCentered_pow_mul_dirichletKernel (by omega) hXx, ← ofReal_sum, hreal, hsplit]
  push_cast
  have hsign1 :
      (∑ i ∈ Icc 1 (k - 2), (-1 : ℂ) ^ i * (k.choose i : ℂ) * (subGoldbachSum k i X : ℂ)) +
      (∑ i ∈ Icc 1 (k - 2), (-1 : ℂ) ^ (i + 1) * (k.choose i : ℂ) * (subGoldbachSum k i X : ℂ)) =
      0 := by
    rw [← sum_add_distrib]; exact sum_eq_zero fun i _ ↦ by rw [pow_succ]; ring
  have hsign2 : (-1 : ℂ) ^ (k - 1) + (-1 : ℂ) ^ k = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp [pow_succ]
  have hsign3 : (-1 : ℂ) ^ k + (-1 : ℂ) ^ (k + 1) = 0 := by simp [pow_succ]
  linear_combination -hsign1 - (k : ℂ) * (subGoldbachSum k (k - 1) X : ℂ) * hsign2 -
    (subGoldbachSum k k X : ℂ) * hsign3

/-! ### 2. Main term of `I_k` (`\eqref{I_k}`) -/

lemma sum_Icc_choose_eq_choose {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    (∑ m ∈ Icc 1 M, if k ≤ m then ((m - 1).choose (k - 1) : ℝ) else 0) = (M.choose k : ℝ) := by
  induction M with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
  | succ M ih =>
    rw [(by ext m; simp only [mem_Icc, mem_insert]; omega :
      Icc 1 (M + 1) = insert (M + 1) (Icc 1 M)), sum_insert (by simp), ih]
    by_cases hkM : k ≤ M + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hkM).elim]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.choose_succ_succ]
    · simp [hkM, Nat.choose_eq_zero_of_lt (by omega : M < k),
        Nat.choose_eq_zero_of_lt (by omega : M + 1 < k)]

lemma card_pos_tuples_sum_eq (k n : ℕ) :
    (∑ a ∈ piFin k n, if ∑ r, a r = n then (1 : ℝ) else 0) =
      if 1 ≤ k ∧ k ≤ n then ((n - 1).choose (k - 1) : ℝ)
      else if k = 0 ∧ n = 0 then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    dsimp only [piFin]; rw [piFin_zero_eq_singleton, sum_singleton]; simp
    by_cases hn : n = 0 <;> simp [hn, eq_comm]
  | succ k ih =>
    rw [piFin_succ_sum_eq]; rcases eq_or_ne k 0 with rfl | hk0
    · rw [piFin_zero_eq_singleton, sum_singleton]; by_cases hn1 : 1 ≤ n
      · rw [sum_eq_single n]
        · simp [hn1]; rfl
        · intro x _ hxn
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by rw [Fin.sum_univ_one] at h; exact h) hxn
        · exact fun hnot ↦ (hnot (mem_Icc.mpr ⟨hn1, le_rfl⟩)).elim
      · simp [show Icc 1 n = ∅ by ext x; simp; omega, show ¬ (1 ≤ n) by omega]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hterm : ∀ a' ∈ piFin k n,
          (∑ x ∈ Icc 1 n, if ∑ r : Fin (k + 1), Fin.lastCases x a' r = n then (1 : ℝ) else 0) =
            if 1 ≤ ∑ i, a' i ∧ ∑ i, a' i < n then 1 else 0 := fun a' ha' ↦ by
        have hpos : 1 ≤ ∑ i, a' i := by
          have := (mem_Icc.mp (Fintype.mem_piFinset.mp ha' ⟨0, hk1⟩)).1
          have := single_le_sum (f := a') (fun _ _ ↦ Nat.zero_le _) (mem_univ ⟨0, hk1⟩); omega
        simp_rw [(fun x : ℕ ↦ by
          simp [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last, add_comm] :
          ∀ x : ℕ, (∑ r : Fin (k + 1), Fin.lastCases x a' r) = (∑ i, a' i) + x)]
        by_cases hs : 1 ≤ ∑ i, a' i ∧ ∑ i, a' i < n
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hs).elim), sum_eq_single (n - ∑ i, a' i)]
          · simp [show (∑ i, a' i) + (n - ∑ i, a' i) = n by omega]
          · intro x _ hxs; simp [show (∑ i, a' i) + x ≠ n by omega]
          · exact fun hnot ↦ (hnot (mem_Icc.mpr ⟨by omega, by omega⟩)).elim
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]; refine sum_eq_zero fun x hx ↦ ?_
          have := (mem_Icc.mp hx).1; simp [show (∑ i, a' i) + x ≠ n by intro h; exact hs ⟨hpos, by
            omega⟩]
      rw [sum_congr rfl hterm]; by_cases hkn : k + 1 ≤ n
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, hkn⟩).elim)]
        have h1 : (∑ a' ∈ piFin k n, if 1 ≤ ∑ i, a' i ∧ ∑ i, a' i < n then (1 : ℝ) else 0) =
            ∑ m ∈ Icc 1 (n - 1), ∑ a' ∈ piFin k n, if ∑ i, a' i = m then (1 : ℝ) else 0 := by
          rw [sum_comm]; refine sum_congr rfl fun a' _ ↦ ?_; set s := ∑ i, a' i
          by_cases hs : 1 ≤ s ∧ s < n
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hs).elim), sum_eq_single s]
            · simp
            · intro m _ hms; simp [Ne.symm hms]
            · exact fun hnot ↦ (hnot (mem_Icc.mpr ⟨hs.1, by omega⟩)).elim
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]; symm; refine sum_eq_zero fun m hm ↦ ?_
            have := mem_Icc.mp hm; rw [not_and_or, not_le, not_lt] at hs
            simp [show s ≠ m by rcases hs with _ | _ <;> omega]
        rw [h1, sum_congr rfl fun m hm ↦ by
          rw [sum_piFin_eq_of_le (by have := (mem_Icc.mp hm).2; omega) _ fun a' ha' hnot ↦
            ite_eq_right_iff.mpr fun hsum ↦ (hnot (mem_piFin_of_sum_eq ha' hsum)).elim, ih m]]
        have hsum_m :
            (∑ m ∈ Icc 1 (n - 1), if 1 ≤ k ∧ k ≤ m then ((m - 1).choose (k - 1) : ℝ) else
              if k = 0 ∧ m = 0 then 1 else 0) =
            ∑ m ∈ Icc 1 (n - 1), if k ≤ m then ((m - 1).choose (k - 1) : ℝ) else 0 :=
          sum_congr rfl fun m _ ↦ by simp only [hk1, true_and, hk0, false_and, ↓reduceIte]
        rw [hsum_m]
        simpa [Nat.add_sub_cancel] using sum_Icc_choose_eq_choose hk1 (n - 1)
      · rw [ite_eq_right_iff.mpr fun h ↦ (hkn h.2).elim]; simp only [Nat.succ_ne_zero, false_and,
        ↓reduceIte]
        refine sum_eq_zero fun a' ha' ↦ ?_
        have hlo := sum_le_sum (s := univ) (f := fun _ : Fin k ↦ 1) (g := a')
          fun i _ ↦ (mem_Icc.mp (Fintype.mem_piFinset.mp ha' i)).1
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlo
        rw [ite_eq_right_iff]; omega

/-- Exact binomial formula `I_k = \binom{⌊X⌋₊}{k}` for `k ≥ 1`. -/
theorem subGoldbachSum_self_eq_choose {k : ℕ} (hk : 1 ≤ k) (X : ℝ) :
    subGoldbachSum k k X = (⌊X⌋₊.choose k : ℝ) := by
  rw [subGoldbachSum_eq_sum_piFin]
  have hfilt : univ.filter (fun r : Fin k ↦ k ≤ (r : ℕ)) = ∅ := by
    ext r; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]; exact r.2
  rw [sum_congr rfl fun n _ ↦ sum_congr rfl fun a _ ↦ by rw [hfilt, prod_empty]]
  simp_rw [card_pos_tuples_sum_eq]
  have hk0 : k ≠ 0 := by omega
  simp only [hk, true_and, hk0, false_and, ↓reduceIte]
  exact sum_Icc_choose_eq_choose hk ⌊X⌋₊

private lemma nat_pow_sub_descFactorial_le (M k : ℕ) :
    (M : ℝ) ^ k - (M.descFactorial k : ℝ) ≤ (k : ℝ) ^ 2 * (M : ℝ) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hM : M = 0
    · subst hM
      simp only [CharP.cast_eq_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, Nat.descFactorial_succ, zero_tsub, zero_mul, sub_self,
        Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      positivity
    · have hdesc_le : (M.descFactorial k : ℝ) ≤ (M : ℝ) ^ k := by
        exact_mod_cast Nat.descFactorial_le_pow M k
      have hcast : ((M.descFactorial (k + 1) : ℕ) : ℝ) =
          (M.descFactorial k : ℝ) * ((M : ℝ) - (k : ℝ)) := by
        rw [Nat.descFactorial_succ]; by_cases hkM : k ≤ M
        · rw [Nat.cast_mul, Nat.cast_sub hkM, mul_comm]
        · push Not at hkM; simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkM]
      rw [hcast, Nat.add_sub_cancel]; rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have h2 : (M : ℝ) * ((M : ℝ) ^ k - (M.descFactorial k : ℝ)) ≤ (k : ℝ) ^ 2 * (M : ℝ) ^ k :=
          (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg M)).trans_eq (by
            rw [← mul_assoc, mul_comm (M : ℝ) ((k : ℝ) ^ 2), mul_assoc, ← pow_succ',
              Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)])
        have h4 : (k : ℝ) * (M.descFactorial k : ℝ) ≤ (k : ℝ) * (M : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hdesc_le (Nat.cast_nonneg k)
        have h5 : (M : ℝ) ^ (k + 1) - (M.descFactorial k : ℝ) * ((M : ℝ) - (k : ℝ)) ≤
            ((k : ℝ) ^ 2 + (k : ℝ)) * (M : ℝ) ^ k := by rw [pow_succ']; linarith
        refine h5.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg M) k))
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma abs_choose_sub_rpow_div_factorial_le {k : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : 0 ≤ Y) :
    |(⌊Y⌋₊.choose k : ℝ) - Y ^ k / (k.factorial : ℝ)| ≤
      ((k : ℝ) + (k : ℝ) ^ 2) * (max 1 Y) ^ (k - 1) := by
  let U : ℝ := max 1 Y; have hYU : Y ≤ U := le_max_right 1 Y
  have hfl_le : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY
  have hfl_nn : (0 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := Nat.cast_nonneg _
  have hchoose_eq : (⌊Y⌋₊.choose k : ℝ) = (⌊Y⌋₊.descFactorial k : ℝ) / (k.factorial : ℝ) := by
    rw [eq_div_iff (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne', mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose ⌊Y⌋₊ k).symm
  have hdesc_le_Yk : (⌊Y⌋₊.descFactorial k : ℝ) ≤ Y ^ k :=
    (by exact_mod_cast Nat.descFactorial_le_pow ⌊Y⌋₊ k :
      (⌊Y⌋₊.descFactorial k : ℝ) ≤ (⌊Y⌋₊ : ℝ) ^ k).trans (pow_le_pow_left₀ hfl_nn hfl_le k)
  have hle_div : (⌊Y⌋₊.descFactorial k : ℝ) / (k.factorial : ℝ) ≤ Y ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right hdesc_le_Yk (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr (hchoose_eq ▸ hle_div)), neg_sub, hchoose_eq, ← sub_div]
  have hpow_diff : Y ^ k - (⌊Y⌋₊ : ℝ) ^ k ≤ (k : ℝ) * U ^ (k - 1) := by
    rw [show Y ^ k - (⌊Y⌋₊ : ℝ) ^ k =
      (Y - (⌊Y⌋₊ : ℝ)) * ∑ j ∈ range k, Y ^ j * (⌊Y⌋₊ : ℝ) ^ (k - 1 - j) by
        rw [mul_comm]; exact (geom_sum₂_mul Y (⌊Y⌋₊ : ℝ) k).symm]
    have hsum_U : (∑ j ∈ range k, U ^ j * U ^ (k - 1 - j)) = (k : ℝ) * U ^ (k - 1) := by
      rw [sum_congr rfl fun j hj ↦ (by
        have := mem_range.mp hj; rw [← pow_add, Nat.add_sub_cancel' (by omega)] :
        U ^ j * U ^ (k - 1 - j) = U ^ (k - 1))]; simp
    exact (mul_le_mul (by linarith [Nat.lt_floor_add_one Y])
      ((sum_le_sum fun j _ ↦ mul_le_mul (pow_le_pow_left₀ hY hYU j)
        (pow_le_pow_left₀ hfl_nn (hfl_le.trans hYU) _) (by positivity) (by positivity)).trans_eq
          hsum_U)
      (sum_nonneg fun _ _ ↦ by positivity) zero_le_one).trans_eq (one_mul _)
  have hdesc_diff : (⌊Y⌋₊ : ℝ) ^ k - (⌊Y⌋₊.descFactorial k : ℝ) ≤ (k : ℝ) ^ 2 * U ^ (k - 1) :=
    (nat_pow_sub_descFactorial_le ⌊Y⌋₊ k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfl_nn (hfl_le.trans hYU) _) (by positivity))
  have hk_fac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  exact (div_le_self (sub_nonneg.mpr hdesc_le_Yk) hk_fac1).trans (by linarith)

/-- Main term of `I_k`: for `k ≥ 2`, `I_k = X^k / k! + O(X^{k - 1})` for `X ≥ 1`. -/
theorem exists_abs_subGoldbachSum_self_sub_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |subGoldbachSum k k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ (k - 1) := by
  refine ⟨(k : ℝ) + (k : ℝ) ^ 2 + 1, by positivity, fun {X} hX ↦ ?_⟩
  rw [subGoldbachSum_self_eq_choose (by omega) X]
  have h := abs_choose_sub_rpow_div_factorial_le (by omega : 1 ≤ k) ((zero_le_one : (0 : ℝ) ≤
    1).trans hX)
  rw [max_eq_right hX] at h; nlinarith [pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hX) (k - 1)]

/-! ### 3. Iterated Chebyshev sums `ψ_j(x)` and `I_{k-1}` (`\eqref{j+1}`, `\eqref{j}`) -/

private lemma ae_ne (a : ℝ) : ∀ᵐ u : ℝ, u ≠ a := ae_iff.mpr (by simp)

private lemma intervalIntegrable_indicator_Ici (c : ℝ) (j : ℕ) {n : ℕ} (hn0 : 0 ≤ (n : ℝ))
    {x : ℝ} (hnx : (n : ℝ) ≤ x) :
    IntervalIntegrable (Set.indicator (Set.Ici (n : ℝ)) (fun u : ℝ ↦ c * (u - (n : ℝ)) ^ j)) volume
      0 x := by
  let f : ℝ → ℝ := fun u ↦ c * (u - (n : ℝ)) ^ j
  refine ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_).trans
    (((by fun_prop : Continuous f).intervalIntegrable (n : ℝ) x).congr fun u hu ↦ by
      rw [Set.uIoc_of_le hnx] at hu; exact (Set.indicator_of_mem (Set.mem_Ici.mpr hu.1.le) f).symm)
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_ne (n : ℝ)] with u hne hu; rw [Set.uIoc_of_le hn0] at hu
  exact (Set.indicator_of_notMem (Set.notMem_Ici.mpr (lt_of_le_of_ne hu.2 hne)) f).symm

private lemma sum_Icc_floor_eq_sum_indicator (w : ℕ → ℝ) (j : ℕ) {t x : ℝ} (ht : 0 ≤ t) (htx : t ≤
  x) :
    (∑ n ∈ Icc 1 ⌊t⌋₊, w n * (t - (n : ℝ)) ^ j) = ∑ n ∈ Icc 1 ⌊x⌋₊,
        Set.indicator (Set.Ici (n : ℝ)) (fun u : ℝ ↦ w n * (u - (n : ℝ)) ^ j) t := by
  rw [← sum_subset fun n hn ↦ mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans
    (Nat.floor_mono htx)⟩]
  · exact sum_congr rfl fun n hn ↦ (Set.indicator_of_mem
      (Set.mem_Ici.mpr ((Nat.le_floor_iff ht).mp (mem_Icc.mp hn).2))
      (fun u : ℝ ↦ w n * (u - (n : ℝ)) ^ j)).symm
  · intro n hn hnot
    rw [mem_Icc] at hn hnot
    exact Set.indicator_of_notMem (Set.notMem_Ici.mpr
      (not_le.mp fun hle ↦ hnot ⟨hn.1, (Nat.le_floor_iff ht).mpr hle⟩))
      (fun u : ℝ ↦ w n * (u - (n : ℝ)) ^ j)

lemma iteratedSum_succ_eq_integral (w : ℕ → ℝ) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (((j + 1).factorial : ℝ))⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, w n * (x - (n : ℝ)) ^ (j + 1) =
      ∫ t in (0 : ℝ)..x, ((j.factorial : ℝ))⁻¹ * ∑ n ∈ Icc 1 ⌊t⌋₊, w n * (t - (n : ℝ)) ^ j := by
  have hrew : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      (∑ n ∈ Icc 1 ⌊t⌋₊, w n * (t - (n : ℝ)) ^ j) =
        ∑ n ∈ Icc 1 ⌊x⌋₊,
          Set.indicator (Set.Ici (n : ℝ)) (fun u : ℝ ↦ w n * (u - (n : ℝ)) ^ j) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact sum_Icc_floor_eq_sum_indicator w j ht.1 ht.2
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hrew,
    intervalIntegral_finset_sum _ _ 0 x fun n hn ↦ intervalIntegrable_indicator_Ici (w n) j
      (Nat.cast_nonneg n) ((Nat.le_floor_iff hx).mp (mem_Icc.mp hn).2)]
  have hsingle : ∀ n ∈ Icc 1 ⌊x⌋₊, (∫ t in (0 : ℝ)..x,
        Set.indicator (Set.Ici (n : ℝ)) (fun u : ℝ ↦ w n * (u - (n : ℝ)) ^ j) t) =
        w n * ((x - (n : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := fun n hn ↦ by
    let f : ℝ → ℝ := fun u ↦ w n * (u - (n : ℝ)) ^ j
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (mem_Icc.mp hn).2
    have htot := intervalIntegrable_indicator_Ici (w n) j hn0 hnx
    have hae_zero :
        ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) (n : ℝ) →
          Set.indicator (Set.Ici (n : ℝ)) f u = 0 := by
      filter_upwards [ae_ne (n : ℝ)] with u hne hu
      rw [Set.uIoc_of_le hn0] at hu
      exact Set.indicator_of_notMem (Set.notMem_Ici.mpr (lt_of_le_of_ne hu.2 hne)) f
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (htot.mono_set (uIcc_subset_of_le hn0 hx le_rfl hnx))
        (htot.mono_set (uIcc_subset_of_le hnx hx hn0 le_rfl)),
      (intervalIntegral.integral_congr_ae hae_zero).trans intervalIntegral.integral_zero,
      zero_add,
      intervalIntegral.integral_congr (g := f) (fun t ht ↦ by
        rw [Set.uIcc_of_le hnx] at ht; exact Set.indicator_of_mem (Set.mem_Ici.mpr ht.1) f),
      intervalIntegral.integral_const_mul]
    congr 1; have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (((hasDerivAt_id u).sub_const (n : ℝ)).pow (j + 1)).div_const ((j + 1 : ℕ) : ℝ)
        |>.congr_deriv
        (by simp only [id_eq, Nat.add_sub_cancel, mul_one]; field_simp [hj1]))
      ((by fun_prop : Continuous fun u : ℝ ↦ (u - (n : ℝ)) ^ j).intervalIntegrable (n : ℝ) x)]
    simp [zero_pow (Nat.succ_ne_zero j)]
  rw [sum_congr rfl hsingle, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma intervalIntegrable_iteratedSum (w : ℕ → ℝ) (j : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((j.factorial : ℝ))⁻¹ * ∑ n ∈ Icc 1 ⌊t⌋₊, w n * (t - (n : ℝ)) ^ j)
      volume a b := by
  refine IntervalIntegrable.const_mul ?_ _; have hb0 : 0 ≤ b := ha.trans hab
  refine (((IntervalIntegrable.sum (Icc 1 ⌊b⌋₊) fun n hn ↦ intervalIntegrable_indicator_Ici (w n) j
    (Nat.cast_nonneg n) ((Nat.le_floor_iff hb0).mp (mem_Icc.mp hn).2)).congr (fun t _ ↦
      Finset.sum_apply t _ _)).mono_set
    (uIcc_subset_of_le hab hb0 ha le_rfl)).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hab] at ht; exact (sum_Icc_floor_eq_sum_indicator w j (ha.trans ht.1.le)
    ht.2).symm

/-- Integral recursion `ψ_{j+1}(x) = ∫_0^x ψ_j(t) dt` for `j : ℕ` and `0 ≤ x`. -/
theorem psiIterated_succ_eq_integral (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    psiIterated (j + 1) x = ∫ t in (0 : ℝ)..x, psiIterated j t := by
  rw [psiIterated_def]; simpa only [psiIterated_def] using iteratedSum_succ_eq_integral Λ j hx

lemma psiIterated_le_const_mul_rpow (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    psiIterated j x ≤ ((Real.log 4 + 4) / (j.factorial : ℝ)) * x ^ (j + 1) := by
  rw [psiIterated_def]
  have hsum_le : (∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (x - (n : ℝ)) ^ j) ≤ Chebyshev.psi x * x ^ j := by
    rw [Chebyshev.psi, sum_mul]; refine sum_le_sum fun n hn ↦ ?_
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (mem_Icc.mp hn).2
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hnx) (by linarith) j)
      ArithmeticFunction.vonMangoldt_nonneg
  have hpsi_bd := Chebyshev.psi_le_const_mul_self hx
  have hfac_nn : (0 : ℝ) ≤ ((j.factorial : ℝ))⁻¹ := by positivity
  calc ((j.factorial : ℝ))⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (x - (n : ℝ)) ^ j
      ≤ ((j.factorial : ℝ))⁻¹ * (Chebyshev.psi x * x ^ j) := by gcongr
    _ ≤ ((j.factorial : ℝ))⁻¹ * (((Real.log 4 + 4) * x) * x ^ j) := by gcongr
    _ = ((Real.log 4 + 4) / (j.factorial : ℝ)) * x ^ (j + 1) := by rw [pow_succ']; ring

/-- Difference bound for iterated Chebyshev sums: for `j ≥ 1`,
`ψ_j(x + 1) - ψ_j(x) = O(x^j)` for `x ≥ 1`. -/
theorem exists_abs_psiIterated_add_one_sub_le {j : ℕ} (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → |psiIterated j (x + 1) - psiIterated j x| ≤ C * x ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let C : ℝ := ((Real.log 4 + 4) / (m.factorial : ℝ)) * 2 ^ (m + 1) + 1
  refine ⟨C, by positivity, fun {x} hx ↦ ?_⟩; have hx0 : 0 ≤ x := (zero_le_one : (0 : ℝ) ≤ 1).trans
    hx
  have heq_fn : psiIterated m = fun t : ℝ ↦ ((m.factorial : ℝ))⁻¹ * ∑ n ∈ Icc 1 ⌊t⌋₊, Λ n * (t - (n
    : ℝ)) ^ m :=
    funext (psiIterated_def m)
  rw [psiIterated_succ_eq_integral m (by linarith), psiIterated_succ_eq_integral m hx0]
  have hint1 : IntervalIntegrable (psiIterated m) volume 0 (x + 1) := by
    rw [heq_fn]
    exact intervalIntegrable_iteratedSum Λ m le_rfl (by linarith)
  have hint2 : IntervalIntegrable (psiIterated m) volume 0 x := by
    rw [heq_fn]
    exact intervalIntegrable_iteratedSum Λ m le_rfl hx0
  have hint3 := hint1.mono_set (uIcc_subset_of_le (by linarith) (by linarith) hx0 le_rfl)
  rw [(by linarith [intervalIntegral.integral_add_adjacent_intervals hint2 hint3] :
      (∫ t in (0 : ℝ)..(x + 1), psiIterated m t) - (∫ t in (0 : ℝ)..x, psiIterated m t) = ∫ t in
        x..(x + 1), psiIterated m t),
    abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ psiIterated_nonneg m
      (hx0.trans ht.1))]
  have hbd := intervalIntegral.integral_mono_on (by linarith) hint3
    (intervalIntegrable_const (c := ((Real.log 4 + 4) / (m.factorial : ℝ)) * (2 * x) ^ (m + 1)))
    fun t ht ↦ (psiIterated_le_const_mul_rpow m (by linarith [ht.1, hx0])).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx0.trans ht.1) (by linarith [ht.2, hx]) _) (by
        positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hbd
  rw [Nat.succ_eq_add_one]
  exact hbd.trans (by rw [mul_pow]; dsimp only [C]; nlinarith [pow_nonneg hx0 (m + 1)])

/-- Integrand `x^{s + 1} / (s (s + 1))` on the vertical line `s = c + i t` for the Cesàro Perron
formula of `ψ₁(x)`. -/
noncomputable def cesaroPerronIntegrand (x c t : ℝ) : ℂ :=
  (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))

/-- Definitional unfolding of `cesaroPerronIntegrand`. -/
theorem cesaroPerronIntegrand_def (x c t : ℝ) :
    cesaroPerronIntegrand x c t =
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := rfl

lemma rpow_one_add_inv_log {x : ℝ} (hx4 : 4 ≤ x) :
    1 < Real.log x ∧ x ^ (1 + 1 / Real.log x) = x * Real.exp 1 := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 1 < Real.log x := (by rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith
    [Real.exp_one_lt_d9] :
    1 < Real.log 4).trans_le (Real.log_le_log (by norm_num) hx4)
  exact ⟨hlogx, by rw [rpow_add hx_pos, rpow_one, rpow_def_of_pos hx_pos,
    mul_one_div_cancel (zero_lt_one.trans hlogx).ne']⟩

private lemma norm_cesaroPerronIntegrand_le {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (t : ℝ) :
    ‖cesaroPerronIntegrand x c t‖ ≤ x ^ (c + 1) / (c ^ 2 + t ^ 2) := by
  have hsq : 0 < c ^ 2 + t ^ 2 := by positivity
  rw [cesaroPerronIntegrand, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx,
    show ‖(c : ℂ) + (t : ℂ) * I‖ = Real.sqrt (c ^ 2 + t ^ 2) by simpa using norm_add_mul_I c t,
    show ‖(c : ℂ) + (t : ℂ) * I + 1‖ = Real.sqrt ((c + 1) ^ 2 + t ^ 2) by
      rw [show (c : ℂ) + (t : ℂ) * I + 1 = ((c + 1 : ℝ) : ℂ) + (t : ℂ) * I by push_cast; ring]
      simpa using norm_add_mul_I (c + 1) t]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, one_re]
  exact div_le_div_of_nonneg_left (by positivity) hsq ((Real.mul_self_sqrt hsq.le).symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)))

private lemma intervalIntegrable_perronStep_div_nat {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun v : ℝ ↦ perronStep (v / (n : ℝ))) volume 0 x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : ∀ b : ℝ, 0 ≤ b → b ≤ (n : ℝ) → IntervalIntegrable (fun v : ℝ ↦ perronStep (v / (n : ℝ)))
    volume 0 b :=
    fun b hb0 hbn ↦ (intervalIntegrable_const (c := (0 : ℂ))).congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_ne (n : ℝ)] with v hne hv; rw [Set.uIoc_of_le hb0] at hv
      exact (perronStep_of_lt_one ((div_lt_one hn_pos).mpr (lt_of_le_of_ne (hv.2.trans hbn)
        hne))).symm)
  rcases le_or_gt x (n : ℝ) with hxn | hxn
  · exact h0 x hx hxn
  · refine (h0 (n : ℝ) hn_pos.le le_rfl).trans ((intervalIntegrable_const (c := (1 : ℂ))).congr_ae
    ?_)
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with v hv; rw [Set.uIoc_of_le hxn.le] at hv
    exact (perronStep_of_one_lt ((one_lt_div hn_pos).mpr hv.1)).symm

private lemma integral_perronStep_div_nat {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∫ v in (0 : ℝ)..x, perronStep (v / (n : ℝ)) = ((max (0 : ℝ) (x - (n : ℝ)) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hzero : ∀ b : ℝ, 0 ≤ b → b ≤ (n : ℝ) → ∫ v in (0 : ℝ)..b, perronStep (v / (n : ℝ)) = 0 :=
    fun b hb0 hbn ↦ (intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_ne (n : ℝ)] with v hne hv; rw [Set.uIoc_of_le hb0] at hv
      exact perronStep_of_lt_one ((div_lt_one hn_pos).mpr
        (lt_of_le_of_ne (hv.2.trans hbn) hne)))).trans intervalIntegral.integral_zero
  rcases le_or_gt x (n : ℝ) with hxn | hxn
  · rw [max_eq_left (by linarith), ofReal_zero]; exact hzero x hx hxn
  · have hae_one :
        ∀ v ∈ Set.uIoc (n : ℝ) x, perronStep (v / (n : ℝ)) = (1 : ℂ) := by
      intro v hv
      rw [Set.uIoc_of_le hxn.le] at hv
      exact perronStep_of_one_lt ((one_lt_div hn_pos).mpr hv.1)
    rw [max_eq_right (by linarith), ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_perronStep_div_nat hn hn_pos.le)
        ((intervalIntegrable_perronStep_div_nat hn hx).mono_set
          (uIcc_subset_of_le hxn.le hx hn_pos.le le_rfl)),
      hzero (n : ℝ) hn_pos.le le_rfl, zero_add,
      intervalIntegral.integral_congr_ae (Eventually.of_forall hae_one),
      intervalIntegral.integral_const, real_smul, mul_one, ofReal_sub]

private lemma continuous_max_div_cpow_exp {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    Continuous fun p : ℝ × ℝ ↦ ((max 0 p.1 / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (p.2 : ℂ) * I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hre : ∀ p : ℝ × ℝ, 0 < ((c : ℂ) + (p.2 : ℂ) * I).re := fun _ ↦ by simp [hc]
  rw [continuous_iff_continuousAt]; rintro ⟨p1, p2⟩
  rcases lt_trichotomy p1 0 with hp_neg | rfl | hp_pos
  · refine (continuousAt_const (y := (0 : ℂ))).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp_neg] with q hq
    simp [max_eq_left hq.le, zero_cpow (fun h ↦ (hre q).ne' (congrArg Complex.re h))]
  · rw [ContinuousAt, max_self, zero_div, ofReal_zero,
      zero_cpow (fun h ↦ (hre (0, p2)).ne' (congrArg Complex.re h)),
        tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun q : ℝ × ℝ ↦ max 0 q.1 / (n : ℝ)) (𝓝 (0, p2)) (𝓝 0) := by
      have h1' := (((continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ)).max
        continuous_fst).div_const (n : ℝ)).continuousAt (x := (0, p2))
      rwa [ContinuousAt, max_self, zero_div] at h1'
    have hlim := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto.comp h1
    rw [Real.zero_rpow hc.ne'] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ ↦
      norm_nonneg _)
      (.of_forall fun q ↦ ?_)
    rcases le_or_gt q.1 0 with hq0 | hq_pos
    · simp [max_eq_left hq0, zero_cpow (fun h ↦ (hre q).ne' (congrArg Complex.re h)), hc.ne']
    · rw [max_eq_right hq_pos.le, norm_cpow_eq_rpow_re_of_pos (div_pos hq_pos hn_pos)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, Function.comp_apply, max_eq_right hq_pos.le, le_rfl]
  · refine ((continuous_ofReal.comp ((continuous_const.max continuous_fst).div_const (n :
      ℝ))).continuousAt).cpow
      ((continuous_const.add (continuous_ofReal.comp continuous_snd |>.mul
        continuous_const)).continuousAt)
      (Or.inl ?_)
    simp only [Function.comp_apply, ofReal_div, ofReal_natCast, div_natCast_re, ofReal_re]
    rw [max_eq_right hp_pos.le]
    exact div_pos hp_pos hn_pos

private lemma continuousOn_ofReal_div_cpow_const {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : 0 < w.re) (x :
  ℝ) :
    ContinuousOn (fun u : ℝ ↦ ((u / (n : ℝ) : ℝ) : ℂ) ^ w) (Set.Icc 0 x) :=
  (((continuous_max_div_cpow_exp hn hw).comp (continuous_id.prodMk continuous_const)).congr fun u ↦
    by
    change ((max 0 u / (n : ℝ) : ℝ) : ℂ) ^ ((w.re : ℂ) + (w.im : ℂ) * I) = _
    rw [Complex.re_add_im w]).continuousOn.congr fun u hu ↦ by simp [max_eq_right hu.1]

private lemma integral_perronIntegrand_div_nat {n : ℕ} (hn : 1 ≤ n) {x c : ℝ} (hx : 0 ≤ x)
    (hc : 0 < c) (t : ℝ) :
    (∫ v in (0 : ℝ)..x, perronIntegrand (v / (n : ℝ)) c t) = (n : ℂ) * cesaroPerronIntegrand (x / (n
      : ℝ)) c t := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); set s : ℂ := (c : ℂ) + (t : ℂ) * I
  have hs_re : 0 < s.re := by simp [s, hc]
  have hs1_re : 0 < (s + 1).re := by simp [s]; linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  have hs1 : s + 1 ≠ 0 := fun h ↦ by simp [h] at hs1_re
  let K : ℂ := (n : ℂ) / ((n : ℂ) ^ (s + 1) * (s * (s + 1)))
  let F : ℝ → ℂ := fun u ↦ K * ((u : ℝ) : ℂ) ^ (s + 1)
  have hF_cont : ContinuousOn F (Set.Icc 0 x) := continuousOn_const.mul
    ((continuousOn_ofReal_div_cpow_const (n := 1) le_rfl hs1_re x).congr fun u _ ↦ by simp)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [intervalIntegral.integral_same, zero_div, cesaroPerronIntegrand]; simp [s, zero_cpow hs1]
  · have hns1 : (n : ℂ) ^ (s + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn_ne)
    have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) x, HasDerivAt F (perronIntegrand (v / (n : ℝ)) c t) v := by
      intro v hv
      have hre_v : 0 < ((v : ℝ) : ℂ).re := by rw [ofReal_re]; exact hv.1
      have h1 : HasDerivAt F
          (K * ((s + 1) * ((v : ℝ) : ℂ) ^ (s + 1 - 1) * 1 * Complex.ofRealCLM 1)) v :=
        (((hasDerivAt_id ((v : ℝ) : ℂ)).cpow_const (c := s + 1)
          (Complex.mem_slitPlane_iff.mpr (Or.inl hre_v))).comp v
          (Complex.ofRealCLM.hasDerivAt (x := v))).const_mul K
      refine h1.congr_deriv ?_
      rw [ofRealCLM_apply, ofReal_one, perronIntegrand_def, show s + 1 - 1 = s by ring, ofReal_div,
        div_cpow_ofReal_nonneg hv.1.le (Nat.cast_nonneg n), ofReal_natCast,
        show (c : ℂ) + (t : ℂ) * I = s from rfl]
      dsimp only [K]; simp only [mul_one]; rw [cpow_add s 1 hn_ne, cpow_one]
      field_simp [hn_ne, hns1, hs0, hs1]
    have htend0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hx_pos]
      exact (hF_cont 0 ⟨le_rfl, hx_pos.le⟩).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    have htendx : Tendsto F (𝓝[<] x) (𝓝 (F x)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hx_pos]
      exact (hF_cont x ⟨hx_pos.le, le_rfl⟩).mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self)
    have hint_p : IntervalIntegrable (fun v ↦ perronIntegrand (v / (n : ℝ)) c t) volume 0 x :=
      ((continuousOn_ofReal_div_cpow_const hn hs_re x).div_const s).congr
        (fun v _ ↦ by rw [perronIntegrand_def]) |>.intervalIntegrable_of_Icc hx_pos.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx_pos hderiv hint_p
      htend0 htendx]
    dsimp only [F, K]; rw [ofReal_zero, zero_cpow hs1, mul_zero, sub_zero]
    simp only [cesaroPerronIntegrand, s]
    rw [ofReal_div, div_cpow_ofReal_nonneg hx_pos.le (Nat.cast_nonneg n), ofReal_natCast]
    field_simp [hns1, hs0, hs1]

private lemma intervalIntegrable_truncatedPerronKernel_div_nat {n : ℕ} (hn : 1 ≤ n)
    {c T x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    IntervalIntegrable (fun v : ℝ ↦ truncatedPerronKernel (v / (n : ℝ)) c T) volume 0 x := by
  have hpar := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun v t : ℝ ↦ ((max 0 v / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ)
      * I))
    ((continuous_max_div_cpow_exp hn hc).div
      (continuous_const.add (continuous_ofReal.comp continuous_snd |>.mul continuous_const))
      fun p h ↦ hc.ne' (by simpa using congrArg Complex.re h)) (-T) T
  refine ((continuous_const (y := ((2 * π : ℝ) : ℂ)⁻¹)).mul hpar |>.intervalIntegrable (μ := volume)
    0 x).congr_ae (by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with v hv; rw [Set.uIoc_of_le hx] at hv
    change ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, ((max 0 v / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ)
      * I) /
      ((c : ℂ) + (t : ℂ) * I) = truncatedPerronKernel (v / (n : ℝ)) c T
    rw [truncatedPerronKernel_def, max_eq_right hv.1.le]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ (perronIntegrand_def _ _ _).symm)

private lemma integral_inv_sqrt_sq_add_le {c T : ℝ} (hc : 1 ≤ c) (hT1 : 1 ≤ T) :
    ∫ t in (-T)..T, (1 : ℝ) / Real.sqrt (c ^ 2 + t ^ 2) ≤ 2 * (1 + Real.log T) := by
  have hcont : Continuous fun t : ℝ ↦ (1 : ℝ) / Real.sqrt (c ^ 2 + t ^ 2) :=
    continuous_const.div (by fun_prop) fun t ↦ by positivity
  have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)
  have hneg := intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ (1 : ℝ) / Real.sqrt (c ^ 2 + t ^
    2)) (a := 0) (b := T)
  simp only [neg_zero, even_two, Even.neg_pow] at hneg
  have hsp01 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 T)
  have hi01 : ∫ t in (0 : ℝ)..1, (1 : ℝ) / Real.sqrt (c ^ 2 + t ^ 2) ≤ 1 := by
    refine (intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := (1 : ℝ))) fun t ht ↦ ?_).trans_eq (by simp)
    rw [div_le_one (by positivity)]
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c, sq_nonneg t,
      ht.1, ht.2]))
  have hi1T : ∫ t in (1 : ℝ)..T, (1 : ℝ) / Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.log T := by
    have hb := intervalIntegral.integral_mono_on hT1 (hcont.intervalIntegrable 1 T)
      (((by fun_prop : Continuous fun t : ℝ ↦ t).continuousOn.inv₀ fun t ht ↦ by
        rw [Set.uIcc_of_le hT1] at ht; linarith [ht.1]).intervalIntegrable (μ := volume))
      fun t ht ↦ by
        rw [one_div]; refine inv_anti₀ (zero_lt_one.trans_le ht.1) ?_
        exact (Real.sqrt_sq (zero_le_one.trans ht.1)).symm.trans_le
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c, sq_nonneg t]))
    dsimp only [Pi.inv_apply] at hb
    rwa [integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hT1), div_one] at hb
  linarith

private lemma abs_log_div_ge {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (huw : u ≤ w) :
    (w - u) / w ≤ |Real.log (u / w)| := by
  rw [show Real.log (u / w) = -Real.log (w / u) by rw [← Real.log_inv, inv_div],
    abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hu).mpr huw))]
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hw hu)
  rwa [inv_div, show 1 - u / w = (w - u) / w by field_simp [hw.ne']] at h1

private lemma integral_sub_inv_eq_log {n a : ℝ} (ha : 0 < a) (han : a < n) :
    ∫ v in (0 : ℝ)..a, (n - v)⁻¹ = Real.log (n / (n - a)) := by
  have hne : ∀ u ∈ Set.uIcc (0 : ℝ) a, n - u ≠ 0 := by
    intro u hu; rw [Set.uIcc_of_le ha.le] at hu; linarith [hu.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -Real.log (n - u))
    (f' := fun u ↦ (n - u)⁻¹)
    (fun u hu ↦ (((hasDerivAt_id u).const_sub n).log (hne u hu)).neg.congr_deriv (by
      simp only [id_eq]; have h := hne u hu; field_simp [h]))
    (((continuousOn_const.sub continuousOn_id).inv₀ hne).intervalIntegrable),
    neg_sub_neg, sub_zero, ← Real.log_div (by linarith) (by linarith)]

private lemma integral_inv_sub_eq_log {n b x : ℝ} (hnb : n < b) (hbx : b < x) :
    ∫ v in b..x, (v - n)⁻¹ = Real.log ((x - n) / (b - n)) := by
  have hne : ∀ u ∈ Set.uIcc b x, u - n ≠ 0 := by
    intro u hu; rw [Set.uIcc_of_le hbx.le] at hu; linarith [hu.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ Real.log (u - n))
    (f' := fun u ↦ (u - n)⁻¹)
    (fun u hu ↦ (((hasDerivAt_id u).sub_const n).log (hne u hu)).congr_deriv (by
      simp only [id_eq]; have h := hne u hu; field_simp [h]))
    (((continuousOn_id.sub continuousOn_const).inv₀ hne).intervalIntegrable),
    ← Real.log_div (by linarith) (by linarith)]

private lemma log_le_four_mul_of_le_pow_four {y x : ℝ} (hy : 0 < y) (hx : 0 < x)
    (hyx : y ≤ x ^ 4) : Real.log y ≤ 4 * x :=
  ((Real.log_le_log hy hyx).trans_eq (by rw [Real.log_pow]; norm_num)).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self hx.le) (by norm_num))

private lemma norm_integral_perronKernel_sub_step_near_le {x T : ℝ} (hx4 : 4 ≤ x)
    (hT_lo : x ^ 3 ≤ T) (hT_hi : T ≤ x ^ 3 + 1) {n : ℕ} (hn1 : 1 ≤ n)
    (hn_le3x : (n : ℝ) ≤ 3 * x) :
    let c : ℝ := 1 + 1 / Real.log x
    ‖∫ v in (0 : ℝ)..x, perronDiff n c T v‖ ≤ 25 * Real.exp 1 / π + 2 := by
  dsimp only; have hx_pos : 0 < x := by linarith
  obtain ⟨hlogx_gt1, hxc⟩ := rpow_one_add_inv_log hx4; set c : ℝ := 1 + 1 / Real.log x
  have hc_ge1 : 1 ≤ c := by dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlogx_gt1)]
  have hc_pos : 0 < c := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_lo
  have hT1 : 1 ≤ T := le_trans (by nlinarith [sq_nonneg x]) hT_lo
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let δ : ℝ := x⁻¹ ^ 2; have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let a : ℝ := min x (max 0 ((n : ℝ) - δ)); let b : ℝ := min x ((n : ℝ) + δ)
  have ha0 : 0 ≤ a := le_min hx_pos.le (le_max_left _ _); have hbx : b ≤ x := min_le_left _ _
  have hab : a ≤ b := min_le_min_left x (max_le (by linarith) (by linarith))
  have hf_int : ∀ u w, 0 ≤ u → u ≤ w → w ≤ x → IntervalIntegrable (perronDiff n c T) volume u w :=
    fun u w hu0 huw hwx ↦
      ((intervalIntegrable_truncatedPerronKernel_div_nat hn1 hc_pos hx_pos.le).mono_set
        (uIcc_subset_of_le huw hx_pos.le hu0 hwx)).sub
        ((intervalIntegrable_perronStep_div_nat hn1 hx_pos.le).mono_set
          (uIcc_subset_of_le huw hx_pos.le hu0 hwx))
  have hrpow_x : ∀ v, 0 ≤ v → v ≤ x → (v / (n : ℝ)) ^ c ≤ x ^ c := fun v hv0 hvx ↦
    rpow_le_rpow (div_nonneg hv0 hn_pos.le)
      ((div_le_iff₀ hn_pos).mpr (hvx.trans (le_mul_of_one_le_right hx_pos.le hn_ge1))) hc_pos.le
  have hmid : ‖∫ v in a..b, perronDiff n c T v‖ ≤ 10 * Real.exp 1 / π + 2 := by
    have hlogT : 1 + Real.log T ≤ 5 * x := by
      have := log_le_four_mul_of_le_pow_four hT_pos hx_pos
        (by have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith); nlinarith)
      linarith [Real.log_nonneg hT1]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (f := perronDiff n c T)
      (C := x ^ c * (1 + Real.log T) / π + 1) fun v hv ↦ by
        rw [Set.uIoc_of_le hab] at hv
        have hvn_pos : 0 < v / (n : ℝ) := div_pos (ha0.trans_lt hv.1) hn_pos
        refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_perronStep_le_one _))
        rw [truncatedPerronKernel_def, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        refine (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
          (by linarith)).trans ((by
            rw [intervalIntegral.integral_congr fun t _ ↦ norm_perronIntegrand hvn_pos c t]
            simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]; ring :
            (∫ t in (-T)..T, ‖perronIntegrand (v / (n : ℝ)) c t‖) =
              (v / (n : ℝ)) ^ c * ∫ t in (-T)..T, 1 / Real.sqrt (c ^ 2 + t ^ 2)).trans_le
            (mul_le_mul (hrpow_x v (ha0.trans hv.1.le) (hv.2.trans hbx))
              (integral_inv_sqrt_sq_add_le hc_ge1 hT1)
              (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity)
              (by positivity)))) (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])
    have hlen : b - a ≤ 2 * δ := by
      rcases le_or_gt ((n : ℝ) - δ) x with hnd | hnd
      · have := le_min hnd (le_max_right (0 : ℝ) ((n : ℝ) - δ))
        have := min_le_right x ((n : ℝ) + δ); linarith
      · have : a = x := min_eq_left (hnd.le.trans (le_max_right _ _))
        have : b = x := min_eq_left (by linarith); linarith
    rw [mul_comm, abs_of_nonneg (sub_nonneg.mpr hab), hxc] at hbd
    have h1 : 2 * δ * (x * Real.exp 1 * (1 + Real.log T) / π) ≤ 10 * Real.exp 1 / π :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogT (by positivity)) Real.pi_pos.le) (by positivity)).trans_eq
        (by dsimp only [δ]; field_simp [hx_pos.ne']; ring)
    have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : 2 * δ * 1 ≤ 2 := by dsimp only [δ]; nlinarith [inv_pos.mpr hx_pos, sq_nonneg x⁻¹]
    have := Real.log_nonneg hT1
    exact hbd.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans (by linarith))
  have hleft : ‖∫ v in (0 : ℝ)..a, perronDiff n c T v‖ ≤ 12 * Real.exp 1 / π := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
    · rw [← ha_eq, intervalIntegral.integral_same, norm_zero]; positivity
    · have ha_sub : δ ≤ (n : ℝ) - a := by
        have := (min_le_right x (max 0 ((n : ℝ) - δ))).trans_eq (max_eq_right_of_lt (by
          by_contra hle; push Not at hle; dsimp only [a] at ha_pos
          rw [max_eq_left hle, min_eq_right hx_pos.le] at ha_pos; linarith))
        linarith
      have hne : ∀ u ∈ Set.uIcc (0 : ℝ) a, (n : ℝ) - u ≠ 0 := by
        intro u hu; rw [Set.uIcc_of_le ha_pos.le] at hu; linarith [hu.2, ha_sub]
      have hmono := intervalIntegral.integral_mono_on ha_pos.le
        (hf_int 0 a le_rfl ha_pos.le (hab.trans hbx)).norm
        (((continuousOn_const.sub continuousOn_id).inv₀ hne).intervalIntegrable.const_mul
          (3 * Real.exp 1 / (π * x))) fun v hv ↦ by
        have hv_lt_n : v < (n : ℝ) := by linarith [hv.2, ha_sub]
        have hvn_lt1 : v / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hv_lt_n
        dsimp only [perronDiff]; rw [perronStep_of_lt_one hvn_lt1, sub_zero]
        rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
        · rw [zero_div, truncatedPerronKernel_zero, norm_zero]
          have : 0 ≤ ((n : ℝ) - 0)⁻¹ := by positivity
          exact mul_nonneg (by positivity) this
        · have hlog_ge := (div_le_div_of_nonneg_left (by linarith) hn_pos hn_le3x).trans
            (abs_log_div_ge hv_pos hn_pos hv_lt_n.le)
          have hvn_le_x := hrpow_x v hv.1 (hv.2.trans (hab.trans hbx))
          exact (norm_truncatedPerronKernel_le_of_lt_one (div_pos hv_pos hn_pos) hvn_lt1 hc_pos
            hT_pos).trans ((by gcongr : (v / (n : ℝ)) ^ c / (π * T * |Real.log (v / (n : ℝ))|) ≤
              x ^ c / (π * x ^ 3 * (((n : ℝ) - v) / (3 * x)))).trans_eq (by
            rw [hxc]; change x * Real.exp 1 / (π * x ^ 3 * (((n : ℝ) - v) / (3 * x))) =
              (3 * Real.exp 1 / (π * x)) * ((n : ℝ) - v)⁻¹
            field_simp [hx_pos.ne', (show (n : ℝ) - v ≠ 0 by linarith)]))
      rw [intervalIntegral.integral_const_mul,
        show (∫ u in (0 : ℝ)..a, (((fun _ : ℝ ↦ (n : ℝ)) - id : ℝ → ℝ)⁻¹ u)) =
          ∫ v in (0 : ℝ)..a, ((n : ℝ) - v)⁻¹ from intervalIntegral.integral_congr fun _ _ ↦ rfl,
        integral_sub_inv_eq_log ha_pos (by linarith)] at hmono
      have hlog_bd := log_le_four_mul_of_le_pow_four (div_pos hn_pos (by linarith)) hx_pos
        ((div_le_div_of_nonneg_left hn_pos.le hδ_pos ha_sub).trans (by
          dsimp only [δ]; rw [div_eq_mul_inv, inv_pow, inv_inv]
          nlinarith [show (0 : ℝ) ≤ x ^ 2 by positivity]))
      exact ((intervalIntegral.norm_integral_le_integral_norm ha_pos.le).trans hmono).trans
        ((mul_le_mul_of_nonneg_left hlog_bd (by positivity)).trans_eq
          (by field_simp [hx_pos.ne']; norm_num))
  have hright : ‖∫ v in b..x, perronDiff n c T v‖ ≤ 3 * Real.exp 1 / π := by
    rcases eq_or_lt_of_le hbx with hb_eq | hb_lt
    · rw [hb_eq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hb_val : b = (n : ℝ) + δ := min_eq_right_of_lt (by
        by_contra hle; push Not at hle; dsimp only [b] at hb_lt
        rw [min_eq_left hle] at hb_lt; linarith)
      have hne : ∀ u ∈ Set.uIcc b x, u - (n : ℝ) ≠ 0 := by
        intro u hu; rw [Set.uIcc_of_le hb_lt.le] at hu; linarith [hu.1, hb_val, hδ_pos]
      have hmono := intervalIntegral.integral_mono_on hb_lt.le
        (hf_int b x (ha0.trans hab) hb_lt.le le_rfl).norm
        (((continuousOn_id.sub continuousOn_const).inv₀ hne).intervalIntegrable.const_mul
          (Real.exp 1 / (π * x))) fun v hv ↦ by
        have hn_lt_v : (n : ℝ) < v := by linarith [hv.1, hb_val, hδ_pos]
        have hvn_gt1 : 1 < v / (n : ℝ) := (one_lt_div hn_pos).mpr hn_lt_v
        dsimp only [perronDiff]; rw [perronStep_of_one_lt hvn_gt1]
        have hlog_ge : (v - (n : ℝ)) / x ≤ |Real.log (v / (n : ℝ))| := by
          rw [show Real.log (v / (n : ℝ)) = -Real.log ((n : ℝ) / v) by
            rw [← Real.log_inv, inv_div], abs_neg]
          exact (div_le_div_of_nonneg_left (by linarith) (hn_pos.trans hn_lt_v) hv.2).trans
            (abs_log_div_ge hn_pos (hn_pos.trans hn_lt_v) hn_lt_v.le)
        have hvn_le_x := hrpow_x v (hn_pos.trans hn_lt_v).le hv.2
        exact (norm_truncatedPerronKernel_sub_one_le_of_one_lt hvn_gt1 hc_pos hT_pos).trans ((by
          gcongr : (v / (n : ℝ)) ^ c / (π * T * |Real.log (v / (n : ℝ))|) ≤
            x ^ c / (π * x ^ 3 * ((v - (n : ℝ)) / x))).trans_eq (by
          rw [hxc]; change x * Real.exp 1 / (π * x ^ 3 * ((v - (n : ℝ)) / x)) =
            (Real.exp 1 / (π * x)) * (v - (n : ℝ))⁻¹
          field_simp [hx_pos.ne', (show v - (n : ℝ) ≠ 0 by linarith)]))
      rw [intervalIntegral.integral_const_mul,
        show (∫ u in b..x, ((id - fun _ : ℝ ↦ (n : ℝ) : ℝ → ℝ)⁻¹ u)) =
          ∫ v in b..x, (v - (n : ℝ))⁻¹ from intervalIntegral.integral_congr fun _ _ ↦ rfl,
        integral_inv_sub_eq_log (by linarith) hb_lt, hb_val, add_sub_cancel_left] at hmono
      have hlog_bd : Real.log ((x - (n : ℝ)) / δ) ≤ 3 * x := by
        have hle_x3 : (x - (n : ℝ)) / δ ≤ x ^ 3 := by
          dsimp only [δ]; rw [div_eq_mul_inv, inv_pow, inv_inv]
          nlinarith [show (0 : ℝ) ≤ x ^ 2 by positivity]
        calc Real.log ((x - (n : ℝ)) / δ) ≤ Real.log (x ^ 3) :=
              Real.log_le_log (div_pos (by linarith) hδ_pos) hle_x3
          _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
          _ ≤ 3 * x := mul_le_mul_of_nonneg_left (Real.log_le_self hx_pos.le) (by norm_num)
      rw [hb_val] at hb_lt ⊢
      exact ((intervalIntegral.norm_integral_le_integral_norm hb_lt.le).trans hmono).trans
        ((mul_le_mul_of_nonneg_left hlog_bd (by positivity)).trans_eq
          (by field_simp [hx_pos.ne']))
  have hsplit : (∫ v in (0 : ℝ)..x, perronDiff n c T v) =
      ((∫ v in (0 : ℝ)..a, perronDiff n c T v) + (∫ v in a..b, perronDiff n c T v)) +
        (∫ v in b..x, perronDiff n c T v) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_int 0 a le_rfl ha0 (hab.trans hbx))
        (hf_int a b ha0 hab hbx),
      intervalIntegral.integral_add_adjacent_intervals (hf_int 0 b le_rfl (ha0.trans hab) hbx)
        (hf_int b x (ha0.trans hab) hbx le_rfl)]
  exact (hsplit ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hleft hmid) hright).trans_eq (by ring))

theorem exists_cesaro_perron_error_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T : ℝ}, 4 ≤ x → x ^ 3 ≤ T → T ≤ x ^ 3 + 1 →
      let c : ℝ := 1 + 1 / Real.log x
      ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
            cesaroPerronIntegrand x c t) - (psiIterated 1 x : ℂ)‖ ≤ C * x := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_L : ℝ := 2 + |C₀|; let C_near : ℝ := 25 * Real.exp 1 / π + 2
  refine ⟨Real.exp 1 * C_L / (π * Real.log 2) + 3 * (Real.log 4 + 4) * C_near + 1, by positivity,
    fun {x T} hx4 hT_lo hT_hi ↦ ?_⟩
  dsimp only; have hx_pos : 0 < x := by linarith
  obtain ⟨hlogx_gt1, hxc⟩ := rpow_one_add_inv_log hx4
  have hlogx_pos : 0 < Real.log x := by linarith
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_pos : 0 < c := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_lo
  have hLsum : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (c : ℂ) := by
    simpa only [LSeriesSummable, LSeries.term] using
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc_gt1)
  have hterm_norm : ∀ n : ℕ, ‖lTermΛ (c : ℂ) n‖ = (Λ n : ℝ) / (n : ℝ) ^ c := fun n ↦ by
    rw [lTermΛ, LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*, abs_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg]
  have hLsum_real := hLsum.norm.congr hterm_norm
  have htsum_Λ : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_L * Real.log x := by
    have hre : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c = (-logDeriv riemannZeta (c : ℂ)).re := by
      have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := (c : ℂ)) (by simpa using hc_gt1)
      have hlog : -deriv riemannZeta (c : ℂ) / riemannZeta (c : ℂ) =
          -logDeriv riemannZeta (c : ℂ) := by
        rw [logDeriv_apply, neg_div]
      have hcoe : ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ) =
          -logDeriv riemannZeta (c : ℂ) := by
        rw [ofReal_tsum, ← hlog, ← h, LSeries]
        refine tsum_congr fun n ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · simp [LSeries.term_of_ne_zero hn, ofReal_cpow (Nat.cast_nonneg n)]
      simpa using congrArg Complex.re hcoe
    have hbd := hC₀ (1 / Real.log x) (div_pos one_pos hlogx_pos)
      ((div_le_one hlogx_pos).mpr hlogx_gt1.le)
    have hc_eq : (c : ℂ) = 1 + (((Real.log x)⁻¹ : ℝ) : ℂ) := by
      dsimp only [c]; push_cast; simp [one_div]
    rw [hc_eq] at hre
    rw [hre]
    have htri := norm_add_le (-logDeriv riemannZeta (1 + (((Real.log x)⁻¹ : ℝ) : ℂ)) -
      (((Real.log x)⁻¹ : ℝ) : ℂ)⁻¹) (((Real.log x)⁻¹ : ℝ) : ℂ)⁻¹
    rw [sub_add_cancel, norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hlogx_pos), inv_inv] at htri
    have hbd' : ‖-logDeriv riemannZeta (1 + (((Real.log x)⁻¹ : ℝ) : ℂ)) -
        (((Real.log x)⁻¹ : ℝ) : ℂ)⁻¹‖ ≤ C₀ := by simpa only [one_div, ofReal_inv] using hbd
    have := Complex.re_le_norm (-logDeriv riemannZeta (1 + (((Real.log x)⁻¹ : ℝ) : ℂ)))
    have := (le_abs_self C₀).trans (le_mul_of_one_le_right (abs_nonneg _) hlogx_gt1.le)
    dsimp only [C_L]; nlinarith
  set F : ℕ → ℝ → ℂ := fun n t ↦ lTermΛ (vLine c t) n * cesaroPerronIntegrand x c t
  have hdom_norm : ∀ n t, ‖F n t‖ ≤ ((Λ n : ℝ) / (n : ℝ) ^ c) * (x ^ (c + 1) / (c ^ 2 + t ^ 2)) :=
    fun n t ↦ by
      dsimp only [F]; rw [norm_mul, show ‖lTermΛ (vLine c t) n‖ = ‖lTermΛ (c : ℂ) n‖ by
        simp [lTermΛ, vLine, LSeries.norm_term_eq], hterm_norm]
      exact mul_le_mul_of_nonneg_left (norm_cesaroPerronIntegrand_le hx_pos hc_pos t) (by
        positivity)
  have hline : Continuous fun t : ℝ ↦ vLine c t :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hint_tsum : (∫ t in (-T)..T, (-logDeriv riemannZeta (vLine c t)) *
      cesaroPerronIntegrand x c t) = ∑' n : ℕ, ∫ t in (-T)..T, F n t := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hnn_term : ∀ n : ℕ, 0 ≤ ((Λ n : ℝ) / (n : ℝ) ^ c) * (x ^ (c + 1) / c ^ 2) :=
      fun n ↦ by have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    refine (MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)).trans
      (integral_tsum (fun n ↦ ?_) (ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun n ↦
        ENNReal.ofReal (((Λ n : ℝ) / (n : ℝ) ^ c) * (x ^ (c + 1) / c ^ 2) * (2 * T))) fun n ↦ ?_)
          ?_)))
    · have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := vLine c t) (by simpa [vLine] using hc_gt1)
      dsimp only [F]; rw [logDeriv_apply, ← neg_div, ← h, LSeries, tsum_mul_right]; rfl
    · rcases eq_or_ne n 0 with rfl | hn
      · simpa [F, lTermΛ] using continuous_const.aestronglyMeasurable
      · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        dsimp only [F, lTermΛ]; simp only [LSeries.term_of_ne_zero hn]
        refine ((continuous_const.div (hline.const_cpow (Or.inl hn0)) fun t h ↦
          hn0 ((cpow_eq_zero_iff _ _).mp h).1).mul
          (((hline.add (continuous_const (y := (1 : ℂ)))).const_cpow
            (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).div
            (hline.mul (hline.add (continuous_const (y := (1 : ℂ))))) fun t ↦ by
              simp only [Pi.mul_apply, Pi.add_apply, vLine]
              exact mul_ne_zero
                (fun h ↦ hc_pos.ne' (by simpa using congrArg Complex.re h))
                (fun h ↦ by
                  have hre := congrArg Complex.re h
                  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                    mul_one, sub_self, add_zero, one_re, zero_re] at hre
                  linarith))).aestronglyMeasurable
    · dsimp only
      rw [ENNReal.ofReal_mul (hnn_term n), show (2 : ℝ) * T = T - -T by ring,
        ← Real.volume_Ioc (a := -T) (b := T), ← setLIntegral_const (s := Set.Ioc (-T) T)]
      refine lintegral_mono fun t ↦ ?_; rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hdom_norm n t).trans ?_)
      have hsq : c ^ 2 ≤ c ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
      have hΛ : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_pos) hsq)
        (div_nonneg hΛ (by positivity))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hnn_term n) (by positivity))
        ((hLsum_real.mul_right _).mul_right (2 * T))]; exact ENNReal.ofReal_lt_top
  have hterm_perron : ∀ n : ℕ, ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, F n t =
      (Λ n : ℂ) * ∫ v in (0 : ℝ)..x, truncatedPerronKernel (v / (n : ℝ)) c T := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, lTermΛ]
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hterm_id : ∀ t, F n t =
          (Λ n : ℂ) * ∫ v in (0 : ℝ)..x, perronIntegrand (v / n) c t := fun t ↦ by
        rw [integral_perronIntegrand_div_nat hn hx_pos.le hc_pos t]
        dsimp only [F, lTermΛ]; simp only [LSeries.term_of_ne_zero hn.ne', cesaroPerronIntegrand,
          vLine]
        set s : ℂ := (c : ℂ) + (t : ℂ) * I
        have hns : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn_ne)
        rw [ofReal_div, div_cpow_ofReal_nonneg hx_pos.le (Nat.cast_nonneg n), ofReal_natCast,
          show (n : ℂ) ^ (s + 1) = (n : ℂ) ^ s * (n : ℂ) by rw [cpow_add _ _ hn_ne, cpow_one]]
        field_simp [hn_ne, hns]
      have hswap : (∫ t in (-T)..T, ∫ v in (0 : ℝ)..x, perronIntegrand (v / (n : ℝ)) c t) =
            ∫ v in (0 : ℝ)..x, ∫ t in (-T)..T, perronIntegrand (v / (n : ℝ)) c t := by
        simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
          intervalIntegral.integral_of_le hx_pos.le]; refine integral_integral_swap ?_
        have hcont_num : Continuous fun p : ℝ × ℝ ↦
            (((max 0 p.2 / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (p.1 : ℂ) * I)) :=
          (continuous_max_div_cpow_exp hn hc_pos).comp continuous_swap
        have hcont_den : Continuous fun p : ℝ × ℝ ↦ ((c : ℂ) + (p.1 : ℂ) * I) :=
          (continuous_const (y := (c : ℂ))).add
            ((continuous_ofReal.comp continuous_fst).mul (continuous_const (y := I)))
        have hden_ne : ∀ p : ℝ × ℝ, (c : ℂ) + (p.1 : ℂ) * I ≠ 0 := fun p h ↦ by
          have hre := congrArg Complex.re h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, zero_re] at hre
          exact hc_pos.ne' hre
        have hion := ((hcont_num.div hcont_den hden_ne).continuousOn.integrableOn_compact
          (μ := volume) ((isCompact_Icc (a := -T) (b := T)).prod
            (isCompact_Icc (a := (0 : ℝ)) (b := x)))
          |>.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).congr_fun
          (fun p hp ↦ by
            change ((max 0 p.2 / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (p.1 : ℂ) * I) /
              ((c : ℂ) + (p.1 : ℂ) * I) = perronIntegrand (p.2 / (n : ℝ)) c p.1
            rw [perronIntegrand_def, max_eq_right hp.2.1.le])
          (measurableSet_Ioc.prod measurableSet_Ioc)
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hion
      simp_rw [hterm_id, intervalIntegral.integral_const_mul, hswap, truncatedPerronKernel_def,
        intervalIntegral.integral_const_mul]; ring
  let S_near : Finset ℕ := Icc 1 (2 * ⌊x⌋₊ + 2)
  have hx_lt_of_not_S : ∀ {n : ℕ}, 1 ≤ n → n ∉ S_near → 2 * x < (n : ℝ) := fun {n} hn1 hn ↦ by
    have hgt : ((2 * ⌊x⌋₊ + 2 : ℕ) : ℝ) < (n : ℝ) :=
      Nat.cast_lt.mpr (by by_contra hle; push Not at hle; exact hn (mem_Icc.mpr ⟨hn1, hle⟩))
    push_cast at hgt; linarith [Nat.lt_floor_add_one x]
  have hfar_zero : ∀ n : ℕ, n ∉ S_near →
      (Λ n : ℂ) * ∫ v in (0 : ℝ)..x, perronStep (v / (n : ℝ)) = 0 := fun n hn ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp
    · have := hx_lt_of_not_S hn1 hn; rw [integral_perronStep_div_nat hn1 hx_pos.le, max_eq_left (by
      linarith)]; simp
  have hpsi1_tsum : (psiIterated 1 x : ℂ) =
      ∑' n : ℕ, (Λ n : ℂ) * ∫ v in (0 : ℝ)..x, perronStep (v / (n : ℝ)) := by
    rw [tsum_eq_sum hfar_zero, psiIterated_def]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one, ofReal_sum]
    have hsum_lhs : (∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) * ∫ v in (0 : ℝ)..x, perronStep (v / (n : ℝ))) =
        ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) * ((x : ℂ) - (n : ℂ)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [integral_perronStep_div_nat (mem_Icc.mp hn).1 hx_pos.le,
          max_eq_right (by have := (Nat.le_floor_iff hx_pos.le).mp (mem_Icc.mp hn).2; linarith)]
        push_cast; ring
    push_cast; rw [← hsum_lhs]
    exact Finset.sum_subset
      (fun n hn ↦ mem_Icc.mpr ⟨(mem_Icc.mp hn).1, by have := (mem_Icc.mp hn).2; omega⟩)
      (fun n hn hnot ↦ by
        have hgt : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr
          (by by_contra hle; push Not at hle; exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, by
            omega⟩))
        push_cast at hgt
        rw [integral_perronStep_div_nat (mem_Icc.mp hn).1 hx_pos.le,
          max_eq_left (by linarith [Nat.lt_floor_add_one x])]; simp)
  have hsummable_int : Summable fun n : ℕ ↦ ∫ t in (-T)..T, F n t := by
    refine .of_norm (((hLsum_real.mul_right (x ^ (c + 1) / c ^ 2)).mul_right (2 *
      T)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) (f := F n)
      (C := ((Λ n : ℝ) / (n : ℝ) ^ c) * (x ^ (c + 1) / c ^ 2)) fun (t : ℝ) _ ↦ by
        refine (hdom_norm n t).trans ?_
        have hsq : c ^ 2 ≤ c ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
        have hΛ : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_pos) hsq)
          (div_nonneg hΛ (by positivity))
    rwa [show |T - -T| = 2 * T by rw [show T - -T = 2 * T by ring, abs_of_pos (by positivity)]] at
      hb
  have hsummable_lhs := (hsummable_int.mul_left ((2 * π : ℝ) : ℂ)⁻¹).congr hterm_perron
  have hsummable_rhs : Summable fun n : ℕ ↦ (Λ n : ℂ) * ∫ v in (0 : ℝ)..x,
      perronStep (v / (n : ℝ)) := summable_of_ne_finset_zero (s := S_near) hfar_zero
  dsimp only [vLine] at hint_tsum
  rw [hint_tsum, ← hsummable_int.tsum_mul_left]; simp_rw [hterm_perron]
  rw [hpsi1_tsum, ← hsummable_lhs.tsum_sub hsummable_rhs]
  let err : ℕ → ℝ := fun n ↦ Λ n * ‖∫ v in (0 : ℝ)..x, perronDiff n c T v‖
  have herr_eq : ∀ n : ℕ, ‖(Λ n : ℂ) * (∫ v in (0 : ℝ)..x, truncatedPerronKernel (v / (n : ℝ)) c T)
    -
        (Λ n : ℂ) * (∫ v in (0 : ℝ)..x, perronStep (v / (n : ℝ)))‖ = err n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [err]
    · rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← intervalIntegral.integral_sub
          (intervalIntegrable_truncatedPerronKernel_div_nat hn hc_pos hx_pos.le)
          (intervalIntegrable_perronStep_div_nat hn hx_pos.le)]; rfl
  let b_maj : ℕ → ℝ := fun n ↦ (if n ∈ S_near then Λ n * C_near else 0) +
    (x ^ (c + 1) / (π * T * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ c)
  have herr_le_b : ∀ n : ℕ, err n ≤ b_maj n := fun n ↦ by
    dsimp only [b_maj]; by_cases hn : n ∈ S_near
    · simp only [hn, ↓reduceIte]
      have hn_le3x : (n : ℝ) ≤ 3 * x := by
        have h1 : (n : ℝ) ≤ ((2 * ⌊x⌋₊ + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (mem_Icc.mp hn).2
        push_cast at h1; linarith [Nat.floor_le hx_pos.le]
      have := mul_le_mul_of_nonneg_left
        (norm_integral_perronKernel_sub_step_near_le hx4 hT_lo hT_hi (mem_Icc.mp hn).1 hn_le3x)
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      nlinarith [show (0 : ℝ) ≤ (x ^ (c + 1) / (π * T * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ c) by
        positivity]
    · simp only [hn, ↓reduceIte, zero_add]; rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp [err]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1; have h2x_lt := hx_lt_of_not_S hn1 hn
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (x ^ c / (π * T * Real.log 2)) * (1 / (n : ℝ) ^ c)) fun v hv ↦ by
          rw [Set.uIoc_of_le hx_pos.le] at hv; have hvn_pos : 0 < v / (n : ℝ) := div_pos hv.1 hn_pos
          have hvn_lt1 : v / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith [hv.2])
          change ‖truncatedPerronKernel (v / (n : ℝ)) c T - perronStep (v / (n : ℝ))‖ ≤ _
          rw [perronStep_of_lt_one (x := v / (n : ℝ)) hvn_lt1, sub_zero]
          have hlog_ge : Real.log 2 ≤ |Real.log (v / (n : ℝ))| := by
            rw [show Real.log (v / (n : ℝ)) = -Real.log ((n : ℝ) / v) by rw [← Real.log_inv,
              inv_div],
              abs_neg, abs_of_nonneg (Real.log_nonneg (by rw [one_le_div hv.1]; linarith [hv.2]))]
            exact Real.log_le_log (by norm_num) ((le_div_iff₀ hv.1).mpr (by linarith [hv.2]))
          exact (norm_truncatedPerronKernel_le_of_lt_one hvn_pos hvn_lt1 hc_pos hT_pos).trans ((by
              rw [Real.div_rpow hv.1.le hn_pos.le]; gcongr <;> linarith [hv.1, hv.2] :
              (v / (n : ℝ)) ^ c / (π * T * |Real.log (v / (n : ℝ))|) ≤
              x ^ c / (n : ℝ) ^ c / (π * T * Real.log 2)).trans_eq (by ring))
      rw [sub_zero, abs_of_pos hx_pos] at hint_bd; dsimp only [err]
      refine (mul_le_mul_of_nonneg_left hint_bd ArithmeticFunction.vonMangoldt_nonneg).trans_eq ?_
      calc Λ n * (x ^ c / (π * T * Real.log 2) * (1 / (n : ℝ) ^ c) * x)
          = ((x ^ c * x ^ (1 : ℝ)) / (π * T * Real.log 2)) * (Λ n / (n : ℝ) ^ c) := by
            rw [rpow_one]; ring
        _ = x ^ (c + 1) / (π * T * Real.log 2) * (Λ n / (n : ℝ) ^ c) := by
            rw [← rpow_add hx_pos]
  have htsum_b : ∑' n : ℕ, b_maj n ≤
      (Real.exp 1 * C_L / (π * Real.log 2) + 3 * (Real.log 4 + 4) * C_near) * x := by
    rw [Summable.tsum_add (summable_of_ne_finset_zero (s := S_near) fun n hn ↦ by simp [hn])
      (hLsum_real.mul_left _), tsum_eq_sum (s := S_near) fun n hn ↦ by simp [hn],
      Summable.tsum_mul_left _ hLsum_real]
    have hsum_in : ∑ n ∈ S_near, (if n ∈ S_near then Λ n * C_near else 0) ≤
        3 * (Real.log 4 + 4) * C_near * x := by
      rw [show ∑ n ∈ S_near, (if n ∈ S_near then Λ n * C_near else 0) = (∑ n ∈ S_near, Λ n) * C_near
        by
          rw [sum_mul]; exact sum_congr rfl fun n hn ↦ by simp [hn],
        show ∑ n ∈ S_near, Λ n = Chebyshev.psi ((2 * ⌊x⌋₊ + 2 : ℕ) : ℝ) by
          dsimp only [S_near]; rw [Chebyshev.psi, Nat.floor_natCast]; congr 1]
      have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (2 * ⌊x⌋₊ + 2))
      have h2 : ((2 * ⌊x⌋₊ + 2 : ℕ) : ℝ) ≤ 3 * x := by push_cast; linarith [Nat.floor_le hx_pos.le]
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hCn_nn : 0 ≤ C_near := by dsimp only [C_near]; positivity
      exact (mul_le_mul_of_nonneg_right h1 hCn_nn).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by linarith)) hCn_nn).trans_eq (by ring))
    have hsum_out : (x ^ (c + 1) / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤
        (Real.exp 1 * C_L / (π * Real.log 2)) * x := by
      have : 0 ≤ C_L * Real.log x := by positivity
      have h1 : (x ^ (c + 1) / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤
          (x ^ (c + 1) / (π * x ^ 3 * Real.log 2)) * (C_L * Real.log x) :=
        (mul_le_mul_of_nonneg_left htsum_Λ (by positivity)).trans (by gcongr)
      have h2 : (x ^ (c + 1) / (π * x ^ 3 * Real.log 2)) * (C_L * Real.log x) =
          (Real.exp 1 * C_L / (π * Real.log 2)) * (Real.log x / x) := by
        rw [show x ^ (c + 1) = x ^ 2 * Real.exp 1 by rw [rpow_add hx_pos, rpow_one, hxc]; ring]
        field_simp [hx_pos.ne']
      have : Real.log x / x ≤ 1 := by rw [div_le_one hx_pos]; exact Real.log_le_self hx_pos.le
      have : 0 ≤ Real.exp 1 * C_L / (π * Real.log 2) := by positivity
      nlinarith
    linarith
  exact ((norm_tsum_le_tsum_norm (hsummable_lhs.sub hsummable_rhs).norm).trans_eq
    (tsum_congr herr_eq)).trans (((hsummable_lhs.sub hsummable_rhs).norm.congr herr_eq).tsum_le_tsum
      herr_le_b ((summable_of_ne_finset_zero (s := S_near) fun n hn ↦ by simp [hn]).add
        (hLsum_real.mul_left _)) |>.trans (by linarith))


end Papers.arxiv_2409_13368
