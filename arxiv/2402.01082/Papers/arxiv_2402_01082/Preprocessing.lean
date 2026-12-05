module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Stevens, Emily Wenger, Cathy Li,
   Niklas Nolte, Eshika Saxena, François Charton, Kristin Lauter, "Salsa Fresca: Angular
   Embeddings and Pre-Training for ML Attacks on Learning With Errors", arXiv:2402.01082,
   https://arxiv.org/abs/2402.01082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2402_01082.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Secrets, Lattice-Reduction Preprocessing, and Sample-Count Bounds (`arXiv:2402.01082`)

This module formalizes the algebraic and combinatorial properties of sparse-secret LWE and
lattice-reduction preprocessing stated in Sections 1, 2.1, 3, and 5 of *Salsa Fresca*
(`arXiv:2402.01082`):

- **Sparse binary and ternary secrets** (`main.tex:158`): reducing `n`-dimensional inner products
  `a ⬝ᵥ s` to `h = hammingNorm s` additions/subtractions, and exact counts `C(n, h)` and
  `C(n, h) · 2^h` of binary and ternary secrets of Hamming weight `h`.
- **Dual lattice-reduction block identity and secret preservation** (`main.tex:247-255, 376-379`):
  `[C | R] · Λ = [ω R | R A + q C]`, preservation of the LWE secret under `(R, C)` simultaneously
  across arbitrary secrets, Frobenius-norm tradeoff controlled by `ω`, `L₁`/`L₂` bounds on the
  amplified error `R *ᵥ e`, scale invariance of `ρ`, and zero distinguisher advantage under uniform
  noise via `Cslib.Crypto.LWE.advantage_uniform_error_eq_zero` and
  `Cslib.Crypto.PrimeLWE.uniform_bind_publicMatrix` (`main.tex:254`).
- **Reduced-matrix sample bounds** (`main.tex:553-557`).

All declarations live in `namespace Papers.arxiv_2402_01082` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_01082

open scoped Matrix

/-! ## Sparse Binary and Ternary Secrets (§1, `main.tex:158`) -/

private lemma one_ne_zero_zmod {q : ℕ} (hq : 1 < q) : (1 : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt hq] at hv
  exact Nat.one_ne_zero hv

private lemma one_ne_neg_one_zmod {q : ℕ} (hq : 2 < q) : (1 : ZMod q) ≠ -1 := by
  have : NeZero q := ⟨by omega⟩
  intro hEq
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by
    have : (1 : ZMod q) + 1 = 0 := by
      calc
        (1 : ZMod q) + 1 = 1 + (-1) := by rw [← hEq]
        _ = 0 := add_neg_cancel 1
    simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hq] at hv
  omega

/-- For a binary secret `s`, the `n`-dimensional scalar product `a ⬝ᵥ s` reduces to summing
`a i` over the `hammingNorm s` support indices (Section 1, `main.tex:158`). -/
theorem dotProduct_binary_eq_sum_support {n q : ℕ} (a : Fin n → ZMod q)
    {s : Fin n → ZMod q} (hs : IsBinarySecret s) :
    dotProduct a s = ∑ i ∈ secretSupport s, a i := by
  classical
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ s i ≠ 0)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬s i ≠ 0), a i * s i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hzero, add_zero]
  have hsupp : Finset.univ.filter (fun i ↦ s i ≠ 0) = secretSupport s := by
    ext i
    simp
  rw [hsupp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_secretSupport] at hi
  rcases (isBinarySecret_iff.mp hs) i with h0 | h1
  · exact absurd h0 hi
  · simp [h1]

/-- For a ternary secret `s` with modulus `q > 2` (so `1 ≠ -1` in `ZMod q`), the scalar product
`a ⬝ᵥ s` reduces to the difference of sums over the `+1` and `-1` coordinates, whose total count
equals `hammingNorm s` (Section 1, `main.tex:158`). -/
theorem dotProduct_ternary_eq_sub_sum {n q : ℕ} (hq : 2 < q) (a : Fin n → ZMod q)
    {s : Fin n → ZMod q} (hs : IsTernarySecret s) :
    dotProduct a s =
      (∑ i ∈ Finset.univ.filter (fun i ↦ s i = 1), a i) -
      (∑ i ∈ Finset.univ.filter (fun i ↦ s i = -1), a i) ∧
    (Finset.univ.filter (fun i ↦ s i = 1)).card +
      (Finset.univ.filter (fun i ↦ s i = -1)).card = hammingNorm s := by
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero_zmod (by omega)
  have h1neg1 : (1 : ZMod q) ≠ -1 := one_ne_neg_one_zmod hq
  have hneg10 : (-1 : ZMod q) ≠ 0 := fun h0 ↦ h10 (neg_eq_zero.mp h0)
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ s i = 1)
      (Finset.univ.filter fun i : Fin n ↦ s i = -1) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact h1neg1 (hi1.symm.trans hi2)
  have hunion : (Finset.univ.filter fun i : Fin n ↦ s i = 1) ∪
      (Finset.univ.filter fun i : Fin n ↦ s i = -1) = secretSupport s := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_secretSupport]
    constructor
    · rintro (h | h) <;> simp [h, h10, hneg10]
    · intro hne
      rcases (isTernarySecret_iff.mp hs) i with h0 | h1 | hneg
      · exact absurd h0 hne
      · exact Or.inl h1
      · exact Or.inr hneg
  constructor
  · classical
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ s i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬s i ≠ 0), a i * s i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    rw [hzero, add_zero]
    have hsupp : Finset.univ.filter (fun i ↦ s i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ s i = 1) ∪
          (Finset.univ.filter fun i : Fin n ↦ s i = -1) := by
      rw [hunion]
      ext i
      simp
    rw [hsupp, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
  · rw [← Finset.card_union_of_disjoint hdisj, hunion, card_secretSupport_eq_hammingNorm]

/-- The number of binary secrets `s : Fin n → ZMod q` of Hamming weight `h` is `n.choose h`
whenever `1 < q`. -/
theorem ncard_binarySecrets_hammingNorm {n q h : ℕ} (hq : 1 < q) :
    {s : Fin n → ZMod q | IsBinarySecret s ∧ hammingNorm s = h}.ncard = n.choose h := by
  classical
  have : NeZero q := ⟨by omega⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero_zmod hq
  let B : Finset (Fin n → ZMod q) :=
    Finset.univ.filter fun s ↦ IsBinarySecret s ∧ hammingNorm s = h
  have hset : ({s : Fin n → ZMod q | IsBinarySecret s ∧ hammingNorm s = h} :
      Set (Fin n → ZMod q)) = (B : Set (Fin n → ZMod q)) := by
    ext s
    simp [B]
  rw [hset, Set.ncard_coe_finset]
  have hcard : B.card = (Finset.powersetCard h (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun s _ ↦ secretSupport s) ?_ ?_ ?_
    · intro s hs
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [card_secretSupport_eq_hammingNorm, hs.2]⟩
    · intro s₁ hs₁ s₂ hs₂ hEq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      funext i
      have hi : i ∈ secretSupport s₁ ↔ i ∈ secretSupport s₂ := by rw [hEq]
      simp only [mem_secretSupport] at hi
      rcases (isBinarySecret_iff.mp hs₁.1) i with h₁0 | h₁1 <;>
        rcases (isBinarySecret_iff.mp hs₂.1) i with h₂0 | h₂1
      · rw [h₁0, h₂0]
      · exact absurd h₁0 (hi.mpr (by rw [h₂1]; exact h10))
      · exact absurd h₂0 (hi.mp (by rw [h₁1]; exact h10))
      · rw [h₁1, h₂1]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i ↦ if i ∈ S then 1 else 0, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hbin : IsBinarySecret (fun i : Fin n ↦ if i ∈ S then (1 : ZMod q) else 0) :=
          isBinarySecret_iff.mpr fun i ↦ by split_ifs <;> simp
        have hsupp : secretSupport (fun i : Fin n ↦ if i ∈ S then (1 : ZMod q) else 0) = S := by
          ext i
          simp only [mem_secretSupport]
          split_ifs with hi
          · exact ⟨fun _ ↦ hi, fun _ ↦ h10⟩
          · simp [hi]
        exact ⟨hbin, by rw [← card_secretSupport_eq_hammingNorm, hsupp, hS.2]⟩
      · ext i
        simp only [mem_secretSupport]
        split_ifs with hi
        · exact ⟨fun _ ↦ hi, fun _ ↦ h10⟩
        · simp [hi]
  rw [hcard, Finset.card_powersetCard, Finset.card_fin]

/-- The number of ternary secrets `s : Fin n → ZMod q` of Hamming weight `h` is
`n.choose h * 2 ^ h` whenever `2 < q`. -/
theorem ncard_ternarySecrets_hammingNorm {n q h : ℕ} (hq : 2 < q) :
    {s : Fin n → ZMod q | IsTernarySecret s ∧ hammingNorm s = h}.ncard =
      n.choose h * 2 ^ h := by
  classical
  have : NeZero q := ⟨by omega⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero_zmod (by omega)
  have h1neg1 : (1 : ZMod q) ≠ -1 := one_ne_neg_one_zmod hq
  have hneg10 : (-1 : ZMod q) ≠ 0 := fun h0 ↦ h10 (neg_eq_zero.mp h0)
  let T : Finset (Fin n → ZMod q) :=
    Finset.univ.filter fun s ↦ IsTernarySecret s ∧ hammingNorm s = h
  have hset : ({s : Fin n → ZMod q | IsTernarySecret s ∧ hammingNorm s = h} :
      Set (Fin n → ZMod q)) = (T : Set (Fin n → ZMod q)) := by
    ext s
    simp [T]
  rw [hset, Set.ncard_coe_finset]
  let P := Finset.powersetCard h (Finset.univ : Finset (Fin n))
  have hfib : T.card = ∑ S ∈ P, (T.filter fun s ↦ secretSupport s = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_filter, P, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · intro hs
        refine ⟨secretSupport s, ?_, hs, rfl⟩
        rw [card_secretSupport_eq_hammingNorm]
        exact (Finset.mem_filter.mp hs).2.2
      · rintro ⟨_, _, hs, _⟩
        exact hs
    · intro S₁ _ S₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_filter] at hs₁ hs₂
      exact hne (hs₁.2.symm.trans hs₂.2)
  have hfiber_card : ∀ S ∈ P, (T.filter fun s ↦ secretSupport s = S).card = 2 ^ h := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hbij :
        (T.filter fun s ↦ secretSupport s = S).card = (Finset.univ : Finset (S → Bool)).card := by
      refine Finset.card_bij (fun s _ i ↦ decide (s i.1 = 1)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ hs₁ s₂ hs₂ hEq
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        funext i
        by_cases hi : i ∈ S
        · have hi1 : s₁ i ≠ 0 := by rw [← mem_secretSupport, hs₁.2]; exact hi
          have hi2 : s₂ i ≠ 0 := by rw [← mem_secretSupport, hs₂.2]; exact hi
          have hbool := congrFun hEq ⟨i, hi⟩
          rcases (isTernarySecret_iff.mp hs₁.1.1) i with h0 | h1 | hn1
          · exact absurd h0 hi1
          · rcases (isTernarySecret_iff.mp hs₂.1.1) i with h0' | h1' | hn1'
            · exact absurd h0' hi2
            · rw [h1, h1']
            · simp [h1, hn1', h1neg1.symm] at hbool
          · rcases (isTernarySecret_iff.mp hs₂.1.1) i with h0' | h1' | hn1'
            · exact absurd h0' hi2
            · simp [hn1, h1', h1neg1.symm] at hbool
            · rw [hn1, hn1']
        · have hi1 : s₁ i = 0 := by
            by_contra hne
            exact hi (hs₁.2 ▸ mem_secretSupport.mpr hne)
          have hi2 : s₂ i = 0 := by
            by_contra hne
            exact hi (hs₂.2 ▸ mem_secretSupport.mpr hne)
          rw [hi1, hi2]
      · intro b _
        let f : Fin n → ZMod q :=
          fun i ↦ if hi : i ∈ S then (if b ⟨i, hi⟩ then (1 : ZMod q) else -1) else 0
        refine ⟨f, ?_, ?_⟩
        · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          have hsupp : secretSupport f = S := by
            ext i
            simp only [mem_secretSupport, f]
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte, iff_true]
              cases b ⟨i, hi⟩
              · simpa using hneg10
              · simpa using h10
            · simp [hi]
          have htern : IsTernarySecret f := isTernarySecret_iff.mpr fun i ↦ by
            simp only [f]
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte]
              cases b ⟨i, hi⟩ <;> simp
            · simp [hi]
          exact ⟨⟨htern, by rw [← card_secretSupport_eq_hammingNorm, hsupp, hS.2]⟩, hsupp⟩
        · funext ⟨i, hi⟩
          simp only [f, hi, ↓reduceDIte]
          cases b ⟨i, hi⟩
          · simp [h1neg1.symm]
          · simp
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hS.2]
  rw [hfib, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_fin]

/-! ## Dual Lattice-Reduction Block Matrix and Secret Preservation (§2.1, §3) -/

/-- Horizontal block concatenation `[C | R]` of two matrices with the same row index `Fin k`. -/
def rowBlockConcat {k m n : ℕ} {α : Type*} (C : Matrix (Fin k) (Fin n) α)
    (R : Matrix (Fin k) (Fin m) α) : Matrix (Fin k) (Fin n ⊕ Fin m) α :=
  fun i ↦ Sum.elim (C i) (R i)

/-- Left block lookup for `rowBlockConcat`. -/
@[simp]
theorem rowBlockConcat_inl {k m n : ℕ} {α : Type*} (C : Matrix (Fin k) (Fin n) α)
    (R : Matrix (Fin k) (Fin m) α) (i : Fin k) (j : Fin n) :
    rowBlockConcat C R i (Sum.inl j) = C i j := by
  rfl

/-- Right block lookup for `rowBlockConcat`. -/
@[simp]
theorem rowBlockConcat_inr {k m n : ℕ} {α : Type*} (C : Matrix (Fin k) (Fin n) α)
    (R : Matrix (Fin k) (Fin m) α) (i : Fin k) (j : Fin m) :
    rowBlockConcat C R i (Sum.inr j) = R i j := by
  rfl

/-- Block-matrix identity `[C | R] · Λ = [ω · R | R · A + q · C]` from Section 2.1
(`main.tex:247-253`). -/
theorem rowBlockConcat_mul_reductionLatticeMatrix {k m n : ℕ} (q ω : ℤ)
    (C : Matrix (Fin k) (Fin n) ℤ) (R : Matrix (Fin k) (Fin m) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    rowBlockConcat C R * reductionLatticeMatrix q ω A =
      rowBlockConcat (ω • R) (R * A + q • C) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  cases j with
  | inl j =>
    simp only [rowBlockConcat_inl, rowBlockConcat_inr, reductionLatticeMatrix_inl_inl,
      reductionLatticeMatrix_inr_inl, mul_zero, Finset.sum_const_zero, zero_add,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro l _ hlj
      simp [hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  | inr j =>
    simp only [rowBlockConcat_inl, rowBlockConcat_inr, reductionLatticeMatrix_inl_inr,
      reductionLatticeMatrix_inr_inr, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro l _ hlj
      simp [hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- Applying any integer reduction operator `(R, C)` preserves the LWE secret `s` across arbitrary
secrets and scales the error vector linearly to `R *ᵥ e` (Section 2.1, `main.tex:247, 253`;
Section 3 experimental reuse across secrets, `main.tex:376-379`). -/
theorem reduced_lweSample_eq {k m n q : ℕ}
    (R : Matrix (Fin k) (Fin m) ℤ) (C : Matrix (Fin k) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (s : Fin n → ZMod q) (e : Fin m → ZMod q) :
    R.map (Int.cast : ℤ → ZMod q) *ᵥ lweSample (A.map (Int.cast : ℤ → ZMod q)) s e =
      lweSample ((R * A + (q : ℤ) • C).map (Int.cast : ℤ → ZMod q)) s
        (R.map (Int.cast : ℤ → ZMod q) *ᵥ e) := by
  rw [lweSample_eq_mulVec_add, lweSample_eq_mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  congr 1
  have hmat :
      R.map (Int.cast : ℤ → ZMod q) * A.map (Int.cast : ℤ → ZMod q) =
        (R * A + (q : ℤ) • C).map (Int.cast : ℤ → ZMod q) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero, Int.cast_sum]
  rw [hmat]

/-- Squared Frobenius norm decomposition of `[C | R] · Λ = [ω · R | R · A + q · C]`, quantifying
the `ω`-controlled tradeoff between norm reduction of `R · A + q · C` and error amplification
through `R` (Section 2.1, `main.tex:252-255`; Section 3, `main.tex:372`). -/
theorem frobeniusNormSq_reducedBlock {k m n : ℕ} (q ω : ℤ)
    (C : Matrix (Fin k) (Fin n) ℤ) (R : Matrix (Fin k) (Fin m) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    ∑ i : Fin k, ∑ j : Fin m ⊕ Fin n,
        (((rowBlockConcat C R * reductionLatticeMatrix q ω A) i j : ℤ) : ℝ) ^ 2 =
      (ω : ℝ) ^ 2 * (∑ i : Fin k, ∑ j : Fin m, (R i j : ℝ) ^ 2) +
      ∑ i : Fin k, ∑ j : Fin n, ((R * A + q • C) i j : ℝ) ^ 2 := by
  rw [rowBlockConcat_mul_reductionLatticeMatrix]
  calc
    ∑ i : Fin k, ∑ j : Fin m ⊕ Fin n,
        (((rowBlockConcat (ω • R) (R * A + q • C) i j : ℤ) : ℝ) ^ 2)
      = ∑ i : Fin k,
          ((∑ j : Fin m, (((ω • R) i j : ℤ) : ℝ) ^ 2) +
           (∑ j : Fin n, (((R * A + q • C) i j : ℤ) : ℝ) ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_sum_type]
            simp
    _ = (∑ i : Fin k, ∑ j : Fin m, (ω : ℝ) ^ 2 * (R i j : ℝ) ^ 2) +
        ∑ i : Fin k, ∑ j : Fin n, ((R * A + q • C) i j : ℝ) ^ 2 := by
            rw [Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.smul_apply, mul_pow]
    _ = (ω : ℝ) ^ 2 * (∑ i : Fin k, ∑ j : Fin m, (R i j : ℝ) ^ 2) +
        ∑ i : Fin k, ∑ j : Fin n, ((R * A + q • C) i j : ℝ) ^ 2 := by
            congr 1
            simp only [← Finset.mul_sum]

/-- `L₁` amplification bound on the transformed integer error `(R *ᵥ e) i`. -/
theorem abs_reducedError_le_l1 {k m : ℕ} (R : Matrix (Fin k) (Fin m) ℤ)
    (e : Fin m → ℤ) {B : ℤ} (he : ∀ j : Fin m, |e j| ≤ B) (i : Fin k) :
    |(R *ᵥ e) i| ≤ (∑ j : Fin m, |R i j|) * B := by
  calc
    |(R *ᵥ e) i| = |∑ j : Fin m, R i j * e j| := by rfl
    _ ≤ ∑ j : Fin m, |R i j * e j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |R i j| * |e j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin m, |R i j| * B := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
    _ = (∑ j : Fin m, |R i j|) * B := (Finset.sum_mul _ _ _).symm

/-- Cauchy–Schwarz `L₂` amplification bound on the transformed error `(R *ᵥ e) i`. -/
theorem sq_reducedError_le_l2 {k m : ℕ} (R : Matrix (Fin k) (Fin m) ℤ)
    (e : Fin m → ℤ) (i : Fin k) :
    ((R *ᵥ e) i : ℝ) ^ 2 ≤ (∑ j : Fin m, (R i j : ℝ) ^ 2) * (∑ j : Fin m, (e j : ℝ) ^ 2) := by
  have hcast : ((R *ᵥ e) i : ℝ) = ∑ j : Fin m, (R i j : ℝ) * (e j : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (R i j : ℝ)) (fun j ↦ (e j : ℝ))

/-- Scaling a real row vector by `c` scales its standard deviation by `|c|`. -/
theorem rowStddev_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    rowStddev (c • v) = |c| * rowStddev v := by
  have hmean : rowMean (c • v) = c * rowMean v := by
    rw [rowMean_eq, rowMean_eq]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
  have hvar : rowVariance (c • v) = c ^ 2 * rowVariance v := by
    rw [rowVariance_eq, rowVariance_eq, hmean]
    have hsum :
        ∑ j : Fin n, ((c • v) j - c * rowMean v) ^ 2 =
          c ^ 2 * ∑ j : Fin n, (v j - rowMean v) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, mul_div_assoc]
  rw [rowStddev_eq, rowStddev_eq, hvar, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- The reduction ratio `ρ = σ(M) / σ(A)` is invariant under nonzero global rescaling of both
matrices (Section 2.1, `main.tex:255`). -/
theorem reductionFactor_smul_invariant {k m n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (M : Matrix (Fin k) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    reductionFactor (c • M) (c • A) = reductionFactor M A := by
  have hM : meanRowStddev (c • M) = |c| * meanRowStddev M := by
    rw [meanRowStddev_eq, meanRowStddev_eq]
    have hrows : ∀ i : Fin k, rowStddev ((c • M) i) = |c| * rowStddev (M i) := fun i ↦
      rowStddev_smul c (M i)
    simp_rw [hrows, ← Finset.mul_sum, mul_div_assoc]
  have hA : meanRowStddev (c • A) = |c| * meanRowStddev A := by
    rw [meanRowStddev_eq, meanRowStddev_eq]
    have hrows : ∀ i : Fin m, rowStddev ((c • A) i) = |c| * rowStddev (A i) := fun i ↦
      rowStddev_smul c (A i)
    simp_rw [hrows, ← Finset.mul_sum, mul_div_assoc]
  rw [reductionFactor_eq, reductionFactor_eq, hM, hA]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

/-- Excessive noise making the reduced error uniform on `ZMod q` eliminates any distinguisher's
advantage (Section 2.1, `main.tex:254`), invoking upstream `Cslib.Crypto.LWE`. -/
theorem lwe_advantage_zero_of_uniform_error {k n q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin n → ZMod q))
    (distinguisher : Matrix (Fin k) (Fin n) (ZMod q) → (Fin k → ZMod q) →
      Cslib.ProbComp Bool) :
    Cslib.Crypto.LWE.advantage secretLaw
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)) distinguisher = 0 :=
  Cslib.Crypto.LWE.advantage_uniform_error_eq_zero secretLaw distinguisher

/-- For prime modulus `q`, a uniform matrix `A` paired with uniform error yields an exactly
uniform public matrix `[A * s + e | A]` regardless of secret `s` (Section 2.1, `main.tex:254`),
invoking upstream `Cslib.Crypto.PrimeLWE`. -/
theorem primeLWE_publicMatrix_uniform_of_uniform_error {k n q : ℕ} [Fact (Nat.Prime q)]
    (s : Fin n → ZMod q) :
    ((Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin k) (Fin n) (ZMod q))).bind fun A ↦
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).bind fun e ↦
        PMF.pure (Cslib.Crypto.LWE.publicMatrix A s e)) =
      Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin k) (Fin (n + 1)) (ZMod q)) :=
  Cslib.Crypto.PrimeLWE.uniform_bind_publicMatrix s

/-! ## Sample-Count Matrix Reduction Bounds (§5) -/

/-- Integer bounds on total kept samples when `K` reduced matrices each keep between `m` and
`m + n` nonzero rows (Section 5, Footnote 2, `main.tex:556`). -/
theorem reducedMatrixCount_bounds_nat {K m n : ℕ} (r : Fin K → ℕ)
    (hr : ∀ i : Fin K, m ≤ r i ∧ r i ≤ m + n) :
    K * m ≤ (∑ i : Fin K, r i) ∧ (∑ i : Fin K, r i) ≤ K * (m + n) := by
  constructor
  · calc
      K * m = ∑ _i : Fin K, m := by simp
      _ ≤ ∑ i : Fin K, r i := Finset.sum_le_sum fun i _ ↦ (hr i).1
  · calc
      ∑ i : Fin K, r i ≤ ∑ _i : Fin K, (m + n) := Finset.sum_le_sum fun i _ ↦ (hr i).2
      _ = K * (m + n) := by simp

/-- Real-valued matrix count bounds `N / (m + n) ≤ K ≤ N / m` when `K` reduced matrices yield
`N = ∑ i, r i` total samples with `m ≤ r i ≤ m + n` and `0 < m`
(Section 5, Footnote 2, `main.tex:553-557`). -/
theorem reducedMatrixCount_bounds_real {K m n : ℕ} (hm : 0 < m) (r : Fin K → ℕ)
    (hr : ∀ i : Fin K, m ≤ r i ∧ r i ≤ m + n) :
    let N : ℕ := ∑ i : Fin K, r i
    (N : ℝ) / ((m + n : ℕ) : ℝ) ≤ (K : ℝ) ∧ (K : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
  obtain ⟨hlo, hhi⟩ := reducedMatrixCount_bounds_nat r hr
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmnR : (0 : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · rw [div_le_iff₀ hmnR]
    exact_mod_cast hhi
  · rw [le_div_iff₀ hmR]
    exact_mod_cast hlo

/-- Unconditional non-degenerate witness inhabiting `IsBinarySecret` and `IsTernarySecret`
(strictly non-binary, weight `2` in dimension `n = 4` over `ZMod 5`) jointly with
`dotProduct_binary_eq_sum_support` and `dotProduct_ternary_eq_sub_sum`. -/
theorem sparse_secrets_nondegenerate_witness :
    ∃ (sBin sTern : Fin 4 → ZMod 5),
      IsBinarySecret sBin ∧ hammingNorm sBin = 2 ∧
      IsTernarySecret sTern ∧ ¬IsBinarySecret sTern ∧ hammingNorm sTern = 2 := by
  refine ⟨![1, 0, 1, 0], ![1, 0, -1, 0], ?_, ?_, ?_, ?_, ?_⟩
  · exact isBinarySecret_iff.mpr fun i ↦ by fin_cases i <;> simp
  · decide
  · exact isTernarySecret_iff.mpr fun i ↦ by fin_cases i <;> simp
  · intro hbin
    have h2 := (isBinarySecret_iff.mp hbin) 2
    have : (-1 : ZMod 5) ≠ 0 ∧ (-1 : ZMod 5) ≠ 1 := by decide
    simp only [Matrix.cons_val_two] at h2
    rcases h2 with h0 | h1
    · exact this.1 h0
    · exact this.2 h1
  · decide

end Papers.arxiv_2402_01082
