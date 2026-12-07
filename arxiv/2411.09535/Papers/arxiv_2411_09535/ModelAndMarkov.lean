module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v2), https://arxiv.org/abs/2411.09535v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2411_09535.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Memory-$N$ Markov Chain, Recursive Constructions, and Press-Dyson Payoff Formula

Formalizes Section 2 (`main.tex:239-425`) and Lemma 5.3 (`main.tex:1683-1696`) of
`arXiv:2411.09535v2` under standard Lean axioms: row-stochasticity, primitivity, irreducibility,
unique positive `stationaryDist`, and `expectedPayoff`; Lemmas 2.4–2.5 and Remark 2.6 recursive
constructions of $\mathbf{M}_N$ and $\mathbf{f}_N$; Lemma 2.7 Press-Dyson determinant payoff
formula and $4 \times 4$ memory-1 reduction; and strict negativity of the Press-Dyson denominator
on $C_N = (0, 1)^{2^{2N}}$ (`pressDysonDet_onesVec_lt_zero`) together with an interior
counterexample (`counterexample_lemma5_3_not_pos`) to the sign printed in Lemma 5.3.
-/

public section
namespace Papers.arxiv_2411_09535
open Matrix BigOperators

/-! ### Row-Stochasticity, Primitivity, Irreducibility, and Stationary Distribution -/

private theorem two_pow_two_mul_succ' (N : ℕ) : 2 ^ (2 * (N + 1)) = 4 * 2 ^ (2 * N) := by
  rw [Nat.mul_add, pow_add]; ring
private theorem two_pow_two_mul_eq_four_mul {N : ℕ} (hN : 1 ≤ N) :
    2 ^ (2 * N) = 4 * 2 ^ (2 * (N - 1)) := by
  conv_lhs => rw [show N = N - 1 + 1 by omega]
  exact two_pow_two_mul_succ' (N - 1)
private theorem four_pow_eq_two_pow_two_mul (m : ℕ) : 4 ^ m = 2 ^ (2 * m) := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]

/-- Equivalence splitting a memory-$N$ state ($N \ge 1$) into its $(N - 1)$-round prefix and its
most recent round outcome in `Fin 4`. -/
def splitNewestRound {N : ℕ} (hN : 1 ≤ N) :
    Fin (2 ^ (2 * N)) ≃ Fin (2 ^ (2 * (N - 1))) × Fin 4 where
  toFun j := ⟨⟨j.val / 4, by
    have := lt_of_lt_of_eq j.isLt (two_pow_two_mul_eq_four_mul hN); omega⟩, ⟨j.val % 4, by omega⟩⟩
  invFun p := ⟨4 * p.1.val + p.2.val, by
    rw [two_pow_two_mul_eq_four_mul hN]; have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv j := by ext; dsimp; omega
  right_inv p := by ext <;> dsimp <;> omega
@[simp] theorem splitNewestRound_fst_val {N : ℕ} (hN : 1 ≤ N) (j : Fin (2 ^ (2 * N))) :
    ((splitNewestRound hN j).1).val = j.val / 4 := by rfl
@[simp] theorem splitNewestRound_snd_val {N : ℕ} (hN : 1 ≤ N) (j : Fin (2 ^ (2 * N))) :
    ((splitNewestRound hN j).2).val = j.val % 4 := by rfl
@[simp] theorem splitNewestRound_symm_val {N : ℕ} (hN : 1 ≤ N)
    (r : Fin (2 ^ (2 * (N - 1)))) (d : Fin 4) :
    ((splitNewestRound hN).symm (r, d)).val = 4 * r.val + d.val := by rfl

private theorem quadrupleProb_nonneg {y z : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (d : Fin 4) : 0 ≤ quadrupleProb y z d := by
  fin_cases d <;> simp <;> nlinarith
private theorem quadrupleProb_pos {y z : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (d : Fin 4) : 0 < quadrupleProb y z d := by
  fin_cases d <;> simp <;> nlinarith

/-- Nonnegativity of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ on $[0, 1]^{2^{2N}}$
(`main.tex:242`). -/
theorem transitionMatrix_nonneg {N : ℕ} {p q : StrategySpace N} (hp : p ∈ closedStrategyCube N)
    (hq : q ∈ closedStrategyCube N) (i j : Fin (2 ^ (2 * N))) : 0 ≤ transitionMatrix N p q i j := by
  rw [transitionMatrix_apply]; split_ifs
  · rw [mem_closedStrategyCube_iff] at hp hq
    exact quadrupleProb_nonneg (hp i).1 (hp i).2 (hq (dualState N i)).1 (hq (dualState N i)).2 _
  · exact le_rfl
/-- Every row of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ sums to $1$ (`main.tex:242`). -/
theorem sum_transitionMatrix_row {N : ℕ} (hN : 1 ≤ N) (p q : StrategySpace N)
    (i : Fin (2 ^ (2 * N))) : ∑ j : Fin (2 ^ (2 * N)), transitionMatrix N p q i j = 1 := by
  rw [← Equiv.sum_comp (splitNewestRound hN).symm, Fintype.sum_prod_type]
  let r₀ : Fin (2 ^ (2 * (N - 1))) := ⟨i.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩
  have hterm : ∀ (r : Fin (2 ^ (2 * (N - 1)))) (d : Fin 4),
      transitionMatrix N p q i ((splitNewestRound hN).symm (r, d)) =
        if r = r₀ then quadrupleProb (p.ofLp i) (q.ofLp (dualState N i)) d else 0 := by
    intro r d; rw [transitionMatrix_apply]
    have hdiv : ((splitNewestRound hN).symm (r, d)).val / 4 = r.val := by
      rw [splitNewestRound_symm_val]; omega
    have hmod : ⟨((splitNewestRound hN).symm (r, d)).val % 4, Nat.mod_lt _ (by decide)⟩ = d := by
      apply Fin.ext; dsimp only; rw [splitNewestRound_symm_val]; omega
    have hcond : (r.val = i.val % 2 ^ (2 * (N - 1))) ↔ r = r₀ := by simp [r₀, Fin.ext_iff]
    simp only [hdiv, hmod, hcond]
  simp_rw [hterm]; rw [Finset.sum_comm]; simp [sum_quadrupleProb]
/-- $\mathbf{M}_N(\mathbf{p}, \mathbf{q}) \mathbf{1}_N = \mathbf{1}_N$ (`main.tex:242`). -/
theorem transitionMatrix_mulVec_ones {N : ℕ} (hN : 1 ≤ N) (p q : StrategySpace N) :
    transitionMatrix N p q *ᵥ (onesVec N).ofLp = (onesVec N).ofLp := by
  ext i; simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
  exact sum_transitionMatrix_row hN p q i
/-- Row-stochasticity of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ on $[0, 1]^{2^{2N}}$
(`main.tex:242`). -/
theorem transitionMatrix_mem_rowStochastic {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ closedStrategyCube N) (hq : q ∈ closedStrategyCube N) :
    transitionMatrix N p q ∈ Matrix.rowStochastic ℝ (Fin (2 ^ (2 * N))) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨transitionMatrix_nonneg hp hq, sum_transitionMatrix_row hN p q⟩

private def shiftStep {N : ℕ} (hN : 1 ≤ N) (x : Fin (2 ^ (2 * N))) (d : Fin 4) :
    Fin (2 ^ (2 * N)) :=
  (splitNewestRound hN).symm (⟨x.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩, d)
private theorem transitionMatrix_shiftStep_pos {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) (x : Fin (2 ^ (2 * N)))
    (d : Fin 4) : 0 < transitionMatrix N p q x (shiftStep hN x d) := by
  rw [transitionMatrix_apply]
  have hdiv : (shiftStep hN x d).val / 4 = x.val % 2 ^ (2 * (N - 1)) := by
    rw [shiftStep, splitNewestRound_symm_val]; dsimp only; omega
  have hmod : ⟨(shiftStep hN x d).val % 4, Nat.mod_lt _ (by decide)⟩ = d := by
    apply Fin.ext; dsimp only; rw [shiftStep, splitNewestRound_symm_val]; omega
  simp only [hdiv, ↓reduceIte, hmod]; rw [mem_openStrategyCube_iff] at hp hq
  exact quadrupleProb_pos (hp x).1 (hp x).2 (hq (dualState N x)).1 (hq (dualState N x)).2 d
private theorem four_mul_add_mod_four_mul (a B d : ℕ) (hB : 0 < B) (hd : d < 4) :
    (4 * a + d) % (4 * B) = 4 * (a % B) + d := by
  have h1 : 4 * a + d = 4 * B * (a / B) + (4 * (a % B) + d) := by
    have := Nat.div_add_mod a B; linarith
  rw [h1, Nat.add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by have := Nat.mod_lt a hB; omega)]
private theorem pow_transitionMatrix_pos_aux {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    ∀ k : ℕ, k ≤ N → ∀ i j : Fin (2 ^ (2 * N)),
      i.val % 2 ^ (2 * (N - k)) = j.val / 2 ^ (2 * k) → 0 < ((transitionMatrix N p q) ^ k) i j := by
  have hnonneg := transitionMatrix_nonneg (openStrategyCube_subset_closedStrategyCube N hp)
    (openStrategyCube_subset_closedStrategyCube N hq)
  intro k; induction k with
  | zero =>
    intro _ i j hij; have hj : j = i := by ext; simpa [Nat.mod_eq_of_lt i.isLt] using hij.symm
    subst hj; simp
  | succ k ih =>
    intro hk i j hij
    let d : Fin 4 := ⟨(j.val / 2 ^ (2 * k)) % 4, by omega⟩
    let i' : Fin (2 ^ (2 * N)) := shiftStep hN i d
    have hstep1 : 0 < ((transitionMatrix N p q) ^ 1) i i' := by
      simpa using transitionMatrix_shiftStep_pos hN hp hq i d
    have hi' : i'.val % 2 ^ (2 * (N - k)) = j.val / 2 ^ (2 * k) := by
      have hi'_val : i'.val = 4 * (i.val % 2 ^ (2 * (N - 1))) + d.val := rfl
      have hd_eq : 4 * (j.val / 2 ^ (2 * (k + 1))) + d.val = j.val / 2 ^ (2 * k) := by
        have hdiv : j.val / 2 ^ (2 * (k + 1)) = (j.val / 2 ^ (2 * k)) / 4 := by
          rw [two_pow_two_mul_succ', Nat.mul_comm 4, ← Nat.div_div_eq_div_mul]
        rw [hdiv]; dsimp [d]; omega
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Nat.sub_zero, Nat.mod_eq_of_lt i'.isLt]
        rw [hi'_val]; simpa using (congrArg (fun t ↦ 4 * t + d.val) hij).trans hd_eq
      · rw [hi'_val, show N - k = (N - (k + 1)) + 1 by omega, two_pow_two_mul_succ',
          four_mul_add_mod_four_mul _ _ _ (by positivity) d.isLt,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), hij, hd_eq]
    simpa [Nat.add_comm 1 k] using
      Matrix.pow_apply_add_pos_of_pos hnonneg hstep1 (ih (by omega) i' j hi')

/-- Strict positivity of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})^N$ on $C_N = (0, 1)^{2^{2N}}$. -/
theorem pow_transitionMatrix_pos {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N)
    (i j : Fin (2 ^ (2 * N))) : 0 < ((transitionMatrix N p q) ^ N) i j := by
  refine pow_transitionMatrix_pos_aux hN hp hq N le_rfl i j ?_
  rw [Nat.sub_self, mul_zero, pow_zero, Nat.mod_one, Nat.div_eq_of_lt j.isLt]
/-- Primitivity of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ on $C_N$ (`main.tex:242`). -/
theorem isPrimitive_transitionMatrix {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    (transitionMatrix N p q).IsPrimitive :=
  ⟨transitionMatrix_nonneg (openStrategyCube_subset_closedStrategyCube N hp)
      (openStrategyCube_subset_closedStrategyCube N hq),
    ⟨N, by omega, pow_transitionMatrix_pos hN hp hq⟩⟩
/-- Irreducibility of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ on $C_N$ (`main.tex:242`). -/
theorem isIrreducible_transitionMatrix {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    (transitionMatrix N p q).IsIrreducible :=
  (isPrimitive_transitionMatrix hN hp hq).isIrreducible
/-- Right fixed vectors of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ on $C_N$ are multiples of
$\mathbf{1}_N$. -/
theorem exists_eq_smul_ones_of_transitionMatrix_mulVec {N : ℕ} (hN : 1 ≤ N)
    {p q : StrategySpace N} (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N)
    {w : Fin (2 ^ (2 * N)) → ℝ} (hw : transitionMatrix N p q *ᵥ w = w) :
    ∃ c : ℝ, w = c • (onesVec N).ofLp :=
  (isIrreducible_transitionMatrix hN hp hq).exists_eq_smul_of_mulVec_eq_smul (r := 1)
    (v := (onesVec N).ofLp) (fun i ↦ by simp) (by simp [transitionMatrix_mulVec_ones hN])
    (by simpa using hw)

private theorem exists_pos_stationary_aux {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    ∃ ν : StrategySpace N, (∀ i, 0 < ν.ofLp i) ∧
      ν.ofLp ᵥ* transitionMatrix N p q = ν.ofLp ∧ ∑ i, ν.ofLp i = 1 := by
  have hirr := isIrreducible_transitionMatrix hN hp hq
  let i₀ : Fin (2 ^ (2 * N)) := ⟨0, by positivity⟩
  have : Nonempty (Fin (2 ^ (2 * N))) := ⟨i₀⟩
  obtain ⟨r, u, v, _, hu, hv, hMu, hvM, _⟩ := Matrix.exists_left_right_perron_eigenvectors hirr
  have hw0 : (onesVec N).ofLp ≠ 0 := fun h ↦ by simpa using congr_fun h i₀
  have hr1 : (1 : ℝ) = r := hirr.eq_of_mulVec_eq_smul_of_nonneg hu hMu (fun i ↦ by simp) hw0
    (by simp [transitionMatrix_mulVec_ones hN])
  subst hr1; have hvM1 : v ᵥ* transitionMatrix N p q = v := by simpa using hvM
  have hsum : 0 < ∑ i, v i := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  refine ⟨toStrategy ((∑ i, v i)⁻¹ • v), fun i ↦ ?_, ?_, ?_⟩
  · simp only [toStrategy_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hsum) (hv i)
  · rw [funext (toStrategy_apply _), Matrix.smul_vecMul, hvM1]
  · simp [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']

/-- Unique stationary distribution $\nu$ on $C_N$ (`main.tex:242-244`). -/
theorem existsUnique_stationaryDist {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    ∃! ν : StrategySpace N,
      ν.ofLp ᵥ* transitionMatrix N p q = ν.ofLp ∧ ∑ i, ν.ofLp i = 1 := by
  obtain ⟨ν₀, hν₀pos, hν₀vec, hν₀sum⟩ := exists_pos_stationary_aux hN hp hq
  refine ⟨ν₀, ⟨hν₀vec, hν₀sum⟩, fun ν ⟨hνvec, hνsum⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ :=
    (isIrreducible_transitionMatrix hN hp hq).transpose.exists_eq_smul_of_mulVec_eq_smul (r := 1)
      hν₀pos (by simpa [Matrix.mulVec_transpose] using hν₀vec)
      (by simpa [Matrix.mulVec_transpose] using hνvec)
  have hc1 : c = 1 := by
    have hs : ∑ i, ν.ofLp i = c * ∑ i, ν₀.ofLp i := by simp [hc, ← Finset.mul_sum]
    rw [hνsum, hν₀sum, mul_one] at hs; exact hs.symm
  exact strategySpace_ext fun i ↦ by simp [hc, hc1]

/-- Stationary distribution $\nu(\mathbf{p}, \mathbf{q}) \in \mathbb{R}^{2^{2N}}$ on $C_N$
(`main.tex:242-244`), defaulting to $0$ outside $C_N$ or when $N = 0$. -/
noncomputable def stationaryDist (N : ℕ) (p q : StrategySpace N) : StrategySpace N := by
  classical
  exact if h : 1 ≤ N ∧ p ∈ openStrategyCube N ∧ q ∈ openStrategyCube N then
    (existsUnique_stationaryDist h.1 h.2.1 h.2.2).choose else 0
theorem stationaryDist_vecMul {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    (stationaryDist N p q).ofLp ᵥ* transitionMatrix N p q = (stationaryDist N p q).ofLp := by
  classical
  simpa [stationaryDist, hN, hp, hq] using (existsUnique_stationaryDist hN hp hq).choose_spec.1.1
theorem sum_stationaryDist_eq_one {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    ∑ i, (stationaryDist N p q).ofLp i = 1 := by
  classical
  simpa [stationaryDist, hN, hp, hq] using (existsUnique_stationaryDist hN hp hq).choose_spec.1.2
theorem stationaryDist_unique {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) {ν : StrategySpace N}
    (hvec : ν.ofLp ᵥ* transitionMatrix N p q = ν.ofLp) (hsum : ∑ i, ν.ofLp i = 1) :
    ν = stationaryDist N p q :=
  (existsUnique_stationaryDist hN hp hq).unique ⟨hvec, hsum⟩
    ⟨stationaryDist_vecMul hN hp hq, sum_stationaryDist_eq_one hN hp hq⟩
/-- Strict positivity of every entry of $\nu(\mathbf{p}, \mathbf{q})$ on $C_N$ (`main.tex:1695`). -/
theorem stationaryDist_pos {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N)
    (i : Fin (2 ^ (2 * N))) : 0 < (stationaryDist N p q).ofLp i := by
  obtain ⟨ν₀, hν₀pos, hν₀vec, hν₀sum⟩ := exists_pos_stationary_aux hN hp hq
  rw [← stationaryDist_unique hN hp hq hν₀vec hν₀sum]; exact hν₀pos i
theorem stationaryDist_ne_zero {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    (stationaryDist N p q).ofLp ≠ 0 := fun h ↦
  (stationaryDist_pos hN hp hq ⟨0, by positivity⟩).ne' (congr_fun h ⟨0, by positivity⟩)

/-- Expected repeated-game payoff $A(\mathbf{p}, \mathbf{q}) = \langle \nu(\mathbf{p}, \mathbf{q}),
\mathbf{f} \rangle$ (`main.tex:249`). -/
noncomputable def expectedPayoff (N : ℕ) (f p q : StrategySpace N) : ℝ :=
  inner ℝ (stationaryDist N p q) f
theorem expectedPayoff_def (N : ℕ) (f p q : StrategySpace N) :
    expectedPayoff N f p q = inner ℝ (stationaryDist N p q) f := by rfl
theorem expectedPayoff_eq_dotProduct (N : ℕ) (f p q : StrategySpace N) :
    expectedPayoff N f p q = (stationaryDist N p q).ofLp ⬝ᵥ f.ofLp := by
  rw [expectedPayoff_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

/-! ### Lemma 2.4: Recursive Construction of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ -/

private theorem div_lt_four_of_lt {N : ℕ} (hN : 1 ≤ N) (i : Fin (2 ^ (2 * N))) :
    i.val / 2 ^ (2 * (N - 1)) < 4 := by
  have hi := lt_of_lt_of_eq i.isLt (two_pow_two_mul_eq_four_mul hN)
  have : 0 < 2 ^ (2 * (N - 1)) := by positivity
  exact Nat.div_lt_of_lt_mul (by linarith)
/-- Oldest-round outcome (`0 = CC, 1 = CD, 2 = DC, 3 = DD`) of a memory-$N$ state ($N \ge 1$). -/
def oldestRoundIdx {N : ℕ} (hN : 1 ≤ N) (i : Fin (2 ^ (2 * N))) : Fin 4 :=
  ⟨i.val / 2 ^ (2 * (N - 1)), div_lt_four_of_lt hN i⟩
@[simp] theorem val_oldestRoundIdx {N : ℕ} (hN : 1 ≤ N) (i : Fin (2 ^ (2 * N))) :
    (oldestRoundIdx hN i).val = i.val / 2 ^ (2 * (N - 1)) := by rfl
/-- Suffix of the $(N - 1)$ most recent rounds of a memory-$N$ state. -/
def dropOldestRound (N : ℕ) (i : Fin (2 ^ (2 * N))) : Fin (2 ^ (2 * (N - 1))) :=
  ⟨i.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩
@[simp] theorem val_dropOldestRound (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    (dropOldestRound N i).val = i.val % 2 ^ (2 * (N - 1)) := by rfl
@[simp] theorem prependOldestRound_oldest_drop {N : ℕ} (hN : 1 ≤ N) (i : Fin (2 ^ (2 * N))) :
    prependOldestRound hN (oldestRoundIdx hN i) (dropOldestRound N i) = i := by
  apply Fin.ext; rw [val_prependOldestRound, val_oldestRoundIdx, val_dropOldestRound]
  have := Nat.div_add_mod i.val (2 ^ (2 * (N - 1))); linarith
/-- Restriction of a memory-$N$ strategy $\mathbf{p}$ by prepending `d : Fin 4` (`main.tex:338`). -/
noncomputable def prependStrategy {N : ℕ} (hN : 1 ≤ N) (d : Fin 4)
    (p : StrategySpace N) : StrategySpace (N - 1) :=
  toStrategy fun r ↦ p.ofLp (prependOldestRound hN d r)
theorem prependStrategy_def {N : ℕ} (hN : 1 ≤ N) (d : Fin 4) (p : StrategySpace N) :
    prependStrategy hN d p = toStrategy fun r ↦ p.ofLp (prependOldestRound hN d r) := by rfl
@[simp] theorem prependStrategy_apply {N : ℕ} (hN : 1 ≤ N) (d : Fin 4) (p : StrategySpace N)
    (r : Fin (2 ^ (2 * (N - 1)))) :
    (prependStrategy hN d p).ofLp r = p.ofLp (prependOldestRound hN d r) := by
  rw [prependStrategy_def, toStrategy_apply]

private theorem splitOldestRound_prependOldestRound (n : ℕ) (d : Fin 4) (r : Fin (2 ^ (2 * n))) :
    splitOldestRound n (prependOldestRound (Nat.succ_pos n) d r) = (d, r) := by
  have hpos : 0 < 2 ^ (2 * n) := by positivity
  apply Prod.ext <;> apply Fin.ext
  · rw [splitOldestRound_fst_val, val_prependOldestRound]
    change (d.val * 2 ^ (2 * n) + r.val) / 2 ^ (2 * n) = d.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, zero_add]
  · rw [splitOldestRound_snd_val, val_prependOldestRound]
    change (d.val * 2 ^ (2 * n) + r.val) % 2 ^ (2 * n) = r.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
/-- Prepending `d` commutes with `dualState` via `swapCDDC` (`main.tex:294-300, 360`). -/
theorem dualState_prependOldestRound {N : ℕ} (hN : 1 ≤ N) (d : Fin 4)
    (r : Fin (2 ^ (2 * (N - 1)))) :
    dualState N (prependOldestRound hN d r) =
      prependOldestRound hN (swapCDDC d) (dualState (N - 1) r) := by
  cases N with
  | zero => omega
  | succ n =>
    let r' : Fin (2 ^ (2 * n)) := r
    change dualState (n + 1) (prependOldestRound (Nat.succ_pos n) d r') =
      prependOldestRound (Nat.succ_pos n) (swapCDDC d) (dualState n r')
    rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply, splitOldestRound_prependOldestRound]
    apply Fin.ext; simp [Equiv.prodCongr_apply]

/-- **Lemma 2.4** (`\label{lem: construction matrix}`, `main.tex:302-339`): recursive 16-block /
4-diagonal decomposition of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ for $N \ge 2$. -/
theorem transitionMatrix_eq_block_rec {N : ℕ} (hN : 2 ≤ N) (p q : StrategySpace N)
    (i j : Fin (2 ^ (2 * N))) :
    transitionMatrix N p q i j =
      if j.val / 2 ^ (2 * (N - 1)) = (i.val % 2 ^ (2 * (N - 1))) / 2 ^ (2 * (N - 2)) then
        transitionMatrix (N - 1)
          (prependStrategy (by omega) (oldestRoundIdx (by omega) i) p)
          (prependStrategy (by omega) (swapCDDC (oldestRoundIdx (by omega) i)) q)
          (dropOldestRound N i) (dropOldestRound N j)
      else 0 := by
  have hsub : N - 1 - 1 = N - 2 := by omega
  let B := 2 ^ (2 * (N - 2))
  have hpow1 : 2 ^ (2 * (N - 1)) = 4 * B := by
    simpa [hsub, B] using two_pow_two_mul_eq_four_mul (N := N - 1) (by omega)
  let ri : ℕ := i.val % 2 ^ (2 * (N - 1))
  let rj : ℕ := j.val % 2 ^ (2 * (N - 1))
  have hj_decomp : j.val = rj + ((j.val / (4 * B)) * B) * 4 := by
    dsimp [rj]; rw [hpow1]; have := Nat.div_add_mod j.val (4 * B); linarith
  have hrj_div4_lt : rj / 4 < B := by
    have : rj < 4 * B := by dsimp [rj]; rw [hpow1]; exact Nat.mod_lt _ (by positivity)
    omega
  have hj4_div : (j.val / 4) / B = j.val / (4 * B) := Nat.div_div_eq_div_mul j.val 4 B
  have hj4_mod : (j.val / 4) % B = rj / 4 := by
    have hdiv4 : j.val / 4 = rj / 4 + (j.val / (4 * B)) * B := by
      conv_lhs => rw [hj_decomp]
      exact Nat.add_mul_div_right _ _ (by decide)
    rw [hdiv4, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrj_div4_lt]
  have hcond_iff : (j.val / 4 = ri) ↔ (j.val / (4 * B) = ri / B ∧ rj / 4 = ri % B) := by
    rw [← hj4_div, ← hj4_mod]
    exact ⟨fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨h1, h2⟩ ↦ by
      have := Nat.div_add_mod (j.val / 4) B; have := Nat.div_add_mod ri B
      rw [h1, h2] at *; linarith⟩
  have hj_mod4 : j.val % 4 = rj % 4 := by
    conv_lhs => rw [hj_decomp]
    exact Nat.add_mul_mod_self_right _ _ _
  have hc_iff : (j.val / 2 ^ (2 * (N - 1)) = ri / B) ↔ (j.val / (4 * B) = ri / B) := by rw [hpow1]
  rw [transitionMatrix_apply, transitionMatrix_apply]
  simp only [prependStrategy_apply, ← dualState_prependOldestRound, prependOldestRound_oldest_drop,
    val_dropOldestRound, hsub]
  change (if j.val / 4 = ri then _ else 0) =
    if j.val / 2 ^ (2 * (N - 1)) = ri / B then (if rj / 4 = ri % B then _ else 0) else 0
  by_cases hc : j.val / (4 * B) = ri / B
  · simp only [hc_iff.mpr hc, ↓reduceIte]
    by_cases hr : rj / 4 = ri % B
    · simp only [hcond_iff.mpr ⟨hc, hr⟩, hr, ↓reduceIte]; congr 1; apply Fin.ext; exact hj_mod4
    · simp only [show ¬ (j.val / 4 = ri) from fun h ↦ hr (hcond_iff.mp h).2, hr, ↓reduceIte]
  · simp only [mt hc_iff.mp hc, show ¬ (j.val / 4 = ri) from fun h ↦ hc (hcond_iff.mp h).1,
      ↓reduceIte]
/-- Off-diagonal zero blocks in Lemma 2.4 (`main.tex:319-338`). -/
theorem transitionMatrix_block_offDiag_eq_zero {N : ℕ} (hN : 2 ≤ N) (p q : StrategySpace N)
    (i j : Fin (2 ^ (2 * N)))
    (hne : j.val / 2 ^ (2 * (N - 1)) ≠ (i.val % 2 ^ (2 * (N - 1))) / 2 ^ (2 * (N - 2))) :
    transitionMatrix N p q i j = 0 := by
  rw [transitionMatrix_eq_block_rec hN]; simp only [hne, ↓reduceIte]
/-- Diagonal subblock equality in Lemma 2.4 (`main.tex:319-338`). -/
theorem transitionMatrix_block_diag_eq {N : ℕ} (hN : 2 ≤ N) (p q : StrategySpace N)
    (i j : Fin (2 ^ (2 * N)))
    (heq : j.val / 2 ^ (2 * (N - 1)) = (i.val % 2 ^ (2 * (N - 1))) / 2 ^ (2 * (N - 2))) :
    transitionMatrix N p q i j =
      transitionMatrix (N - 1)
        (prependStrategy (by omega) (oldestRoundIdx (by omega) i) p)
        (prependStrategy (by omega) (swapCDDC (oldestRoundIdx (by omega) i)) q)
        (dropOldestRound N i) (dropOldestRound N j) := by
  rw [transitionMatrix_eq_block_rec hN]; simp only [heq, ↓reduceIte]
/-- One-step Markov distribution update identity $\nu(k)^T \mathbf{M}_N = \nu(k+1)^T$
(`main.tex:353-364`). -/
theorem vecMul_transitionMatrix_apply {N : ℕ} (hN : 1 ≤ N)
    (ν : Fin (2 ^ (2 * N)) → ℝ) (p q : StrategySpace N) (j : Fin (2 ^ (2 * N))) :
    (ν ᵥ* transitionMatrix N p q) j =
      ∑ d : Fin 4, ν (prependOldestRound hN d (splitNewestRound hN j).1) *
        quadrupleProb (p.ofLp (prependOldestRound hN d (splitNewestRound hN j).1))
          (q.ofLp (dualState N (prependOldestRound hN d (splitNewestRound hN j).1)))
          (splitNewestRound hN j).2 := by
  cases N with
  | zero => omega
  | succ n =>
    let r₀ : Fin (2 ^ (2 * n)) := ⟨j.val / 4, by
      have hj := lt_of_lt_of_eq j.isLt (two_pow_two_mul_succ' n); omega⟩
    let d₀ : Fin 4 := ⟨j.val % 4, by omega⟩
    let idx (d : Fin 4) (r : Fin (2 ^ (2 * n))) := prependOldestRound (Nat.succ_pos n) d r
    change (ν ᵥ* transitionMatrix (n + 1) p q) j = ∑ d : Fin 4, ν (idx d r₀) *
      quadrupleProb (p.ofLp (idx d r₀)) (q.ofLp (dualState (n + 1) (idx d r₀))) d₀
    simp only [Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp (splitOldestRound n).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hterm : ∀ r : Fin (2 ^ (2 * n)),
        ν ((splitOldestRound n).symm (d, r)) *
          transitionMatrix (n + 1) p q ((splitOldestRound n).symm (d, r)) j =
        if r = r₀ then ν (idx d r₀) *
          quadrupleProb (p.ofLp (idx d r₀)) (q.ofLp (dualState (n + 1) (idx d r₀))) d₀ else 0 := by
      intro r
      have hsymm : (splitOldestRound n).symm (d, r) = idx d r := by
        apply Fin.ext; rw [splitOldestRound_symm_val, val_prependOldestRound]; rfl
      have hmod : (idx d r).val % 2 ^ (2 * (n + 1 - 1)) = r.val := by
        rw [val_prependOldestRound]; change (d.val * 2 ^ (2 * n) + r.val) % 2 ^ (2 * n) = r.val
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      have hcond : (j.val / 4 = r.val) ↔ r = r₀ := by simp [r₀, Fin.ext_iff, eq_comm]
      rw [hsymm, transitionMatrix_apply, hmod]; simp only [hcond]
      split_ifs with hr
      · subst hr; rfl
      · exact mul_zero _
    simp_rw [hterm]; simp

/-! ### Lemma 2.5 & Remark 2.6: Recursive Construction of the Payoff Vector $\mathbf{f}_N$ -/

private theorem roundPair_succ_zero (n : ℕ) (i : Fin (2 ^ (2 * (n + 1)))) :
    roundPair (n + 1) i 0 = (splitOldestRound n i).1 := by
  apply Fin.ext; rw [val_roundPair, splitOldestRound_fst_val]
  simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, four_pow_eq_two_pow_two_mul]
  exact Nat.mod_eq_of_lt (div_lt_four_of_lt (Nat.succ_pos n) i)
private theorem roundPair_succ_succ (n : ℕ) (i : Fin (2 ^ (2 * (n + 1)))) (k : Fin n) :
    roundPair (n + 1) i k.succ = roundPair n (splitOldestRound n i).2 k := by
  apply Fin.ext; rw [val_roundPair, val_roundPair, splitOldestRound_snd_val]
  rw [show n + 1 - 1 - k.succ.val = n - 1 - k.val by rw [Fin.val_succ]; have := k.isLt; omega,
    four_pow_eq_two_pow_two_mul]
  let B := 2 ^ (2 * (n - 1 - k.val))
  have hdvd : 4 * B ∣ 2 ^ (2 * n) := by
    rw [show 4 * B = 2 ^ (2 * (n - 1 - k.val + 1)) from (two_pow_two_mul_succ' _).symm]
    exact Nat.pow_dvd_pow 2 (by have := k.isLt; omega)
  obtain ⟨K, hK⟩ := hdvd
  have hx : i.val = (i.val % 2 ^ (2 * n)) + ((i.val / 2 ^ (2 * n)) * K * 4) * B := by
    calc i.val
      _ = 2 ^ (2 * n) * (i.val / 2 ^ (2 * n)) + i.val % 2 ^ (2 * n) :=
          (Nat.div_add_mod i.val (2 ^ (2 * n))).symm
      _ = (4 * B * K) * (i.val / 2 ^ (2 * n)) + i.val % 2 ^ (2 * n) := by rw [hK]
      _ = (i.val % 2 ^ (2 * n)) + ((i.val / 2 ^ (2 * n)) * K * 4) * B := by ring
  conv_lhs => rw [hx]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
/-- Unnormalized payoff vector entries equal the sum of stage payoffs across all $N$ rounds. -/
theorem rawPayoffVec_apply_eq_sum {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin (2 ^ (2 * N))) :
    (rawPayoffVec N U).ofLp i = ∑ k : Fin N, stageRoundPayoff U (roundPair N i k) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  induction m with
  | zero =>
    rw [Fin.sum_univ_one, rawPayoffVec_one_apply]; congr 1; apply Fin.ext
    have hi : i.val < 4 := i.isLt
    simp only [val_roundPair, Fin.val_zero, Nat.sub_self, pow_zero, Nat.div_one]
    exact (Nat.mod_eq_of_lt hi).symm
  | succ n ih =>
    rw [rawPayoffVec_succ_succ_apply, Fin.sum_univ_succ, roundPair_succ_zero]
    simp_rw [roundPair_succ_succ]; rw [ih (Nat.succ_pos n), add_comm]
/-- **Lemma 2.5** (`\label{st: recursive payoff vector}`, `main.tex:371-392`): for $N \ge 1$,
$\mathbf{f}_N = \frac{1}{N} \widetilde{\mathbf{f}}_N$. -/
theorem payoffVec_eq_smul_rawPayoffVec {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin 2) (Fin 2) ℝ) :
    payoffVec N U = (1 / (N : ℝ)) • rawPayoffVec N U :=
  strategySpace_ext fun i ↦ by simp [payoffVec_apply, rawPayoffVec_apply_eq_sum hN]
/-- **Remark 2.6** (`\label{st: remark payoff recursive}`, `main.tex:398-409`): direct recursive
formula for the four $2^{2(N-1)}$-blocks of $\mathbf{f}_N$. -/
theorem payoffVec_prependOldestRound {N : ℕ} (hN : 2 ≤ N) (U : Matrix (Fin 2) (Fin 2) ℝ)
    (d : Fin 4) (r : Fin (2 ^ (2 * (N - 1)))) :
    (payoffVec N U).ofLp (prependOldestRound (by omega) d r) =
      ((N - 1 : ℝ) / (N : ℝ)) * (payoffVec (N - 1) U).ofLp r +
        (1 / (N : ℝ)) * stageRoundPayoff U d := by
  cases N with
  | zero => omega
  | succ m =>
    let r' : Fin (2 ^ (2 * m)) := r
    change (payoffVec (m + 1) U).ofLp (prependOldestRound (Nat.succ_pos m) d r') =
      (((m + 1 : ℕ) - 1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * (payoffVec m U).ofLp r' +
        (1 / ((m + 1 : ℕ) : ℝ)) * stageRoundPayoff U d
    rw [payoffVec_apply, Fin.sum_univ_succ, roundPair_succ_zero]
    simp_rw [roundPair_succ_succ]; rw [splitOldestRound_prependOldestRound]; dsimp only
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_r : ∑ x : Fin m, stageRoundPayoff U (roundPair m r' x) =
        (m : ℝ) * (payoffVec m U).ofLp r' := by rw [payoffVec_apply]; field_simp
    rw [hsum_r]; push_cast; ring

/-! ### Lemma 2.7 & Memory-1 Formula: Press-Dyson Determinant Payoff Representation -/

/-- `pressDysonMatrix` replaces column `lastState N` of $\mathbf{M}_N - I$ with `v`
(`main.tex:418`). -/
theorem pressDysonMatrix_eq_updateCol (N : ℕ) (p q v : StrategySpace N) :
    pressDysonMatrix N p q v = (transitionMatrix N p q - 1).updateCol (lastState N) v.ofLp := by
  ext i j; simp only [pressDysonMatrix_apply, Matrix.updateCol_apply]
theorem pressDysonDet_add (N : ℕ) (u v p q : StrategySpace N) :
    pressDysonDet N (u + v) p q = pressDysonDet N u p q + pressDysonDet N v p q := by
  simp only [pressDysonDet_def, pressDysonMatrix_eq_updateCol]
  exact Matrix.det_updateCol_add _ _ u.ofLp v.ofLp
theorem pressDysonDet_smul (N : ℕ) (c : ℝ) (v p q : StrategySpace N) :
    pressDysonDet N (c • v) p q = c * pressDysonDet N v p q := by
  simp only [pressDysonDet_def, pressDysonMatrix_eq_updateCol]
  exact Matrix.det_updateCol_smul _ _ c v.ofLp
theorem pressDysonDet_sub (N : ℕ) (u v p q : StrategySpace N) :
    pressDysonDet N (u - v) p q = pressDysonDet N u p q - pressDysonDet N v p q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, pressDysonDet_add, pressDysonDet_smul]; ring

/-- On $C_N = (0, 1)^{2^{2N}}$ ($N \ge 1$), the numerator Press-Dyson determinant factors as
`expectedPayoff` times the denominator Press-Dyson determinant (`main.tex:418-423`). -/
theorem pressDysonDet_eq_expectedPayoff_mul_ones {N : ℕ} (hN : 1 ≤ N)
    {p q : StrategySpace N} (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N)
    (f : StrategySpace N) :
    pressDysonDet N f p q = expectedPayoff N f p q * pressDysonDet N (onesVec N) p q := by
  let c := expectedPayoff N f p q
  let w := f - c • onesVec N
  suffices hw0 : pressDysonDet N w p q = 0 by
    rw [pressDysonDet_sub, pressDysonDet_smul] at hw0; linarith
  rw [pressDysonDet_def, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨(stationaryDist N p q).ofLp, stationaryDist_ne_zero hN hp hq, ?_⟩
  ext j; simp only [Matrix.vecMul, dotProduct, pressDysonMatrix_apply, Pi.zero_apply]
  by_cases hj : j = lastState N
  · simp only [hj, ↓reduceIte, w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
      mul_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_stationaryDist_eq_one hN hp hq]
    have hdot := (expectedPayoff_eq_dotProduct N f p q).symm
    dsimp only [dotProduct] at hdot; linarith
  · simp only [hj, ↓reduceIte]
    have hvec := congr_fun (stationaryDist_vecMul hN hp hq) j
    simp only [Matrix.vecMul, dotProduct] at hvec
    have h1 : ∑ x, (stationaryDist N p q).ofLp x * (1 : Matrix _ _ ℝ) x j =
        (stationaryDist N p q).ofLp j := by simp [Matrix.one_apply]
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]; linarith

/-- Non-vanishing of the Press-Dyson denominator on $C_N = (0, 1)^{2^{2N}}$ (`main.tex:421`). -/
theorem pressDysonDet_onesVec_ne_zero {N : ℕ} (hN : 1 ≤ N)
    {p q : StrategySpace N} (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    pressDysonDet N (onesVec N) p q ≠ 0 := by
  rw [pressDysonDet_def]; intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c := x (lastState N)
  let x' : Fin (2 ^ (2 * N)) → ℝ := Function.update x (lastState N) 0
  have hrel : (transitionMatrix N p q - 1) *ᵥ x' = (-c) • (onesVec N).ofLp := by
    ext i; have hrow := congr_fun hMx i
    simp only [Matrix.mulVec, dotProduct, pressDysonMatrix_apply, Pi.zero_apply] at hrow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastState N))] at hrow
    have htail : ∑ j ∈ Finset.univ.erase (lastState N),
        (if j = lastState N then 1 else (transitionMatrix N p q - 1) i j) * x j =
        ((transitionMatrix N p q - 1) *ᵥ x') i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastState N))]
      have hz : (transitionMatrix N p q - 1) i (lastState N) * x' (lastState N) = 0 := by simp [x']
      rw [hz, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [x', Finset.ne_of_mem_erase hj]
    simp only [↓reduceIte, onesVec_apply, one_mul] at hrow; rw [htail] at hrow
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]; linarith
  have hc0 : c = 0 := by
    have hdot := congrArg ((stationaryDist N p q).ofLp ⬝ᵥ ·) hrel
    rw [Matrix.dotProduct_mulVec] at hdot
    have hνM : (stationaryDist N p q).ofLp ᵥ* (transitionMatrix N p q - 1) = 0 := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, stationaryDist_vecMul hN hp hq, sub_self]
    rw [hνM, zero_dotProduct] at hdot
    have hrhs : (stationaryDist N p q).ofLp ⬝ᵥ ((-c) • (onesVec N).ofLp) = -c := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, mul_neg,
        Finset.sum_neg_distrib, ← Finset.sum_mul, sum_stationaryDist_eq_one hN hp hq, one_mul]
    linarith
  have hx'_eq : x' = x := by dsimp [x']; rw [← hc0, Function.update_eq_self]
  rw [hx'_eq, hc0, neg_zero, zero_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hrel
  obtain ⟨α, hα⟩ := exists_eq_smul_ones_of_transitionMatrix_mulVec hN hp hq hrel
  have hα0 : α = 0 := by
    have h := congr_fun hα (lastState N)
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at h; exact h.symm.trans hc0
  exact hx0 (by simp [hα, hα0])
/-- **Lemma 2.7** (`\label{st: payoff function}`, `main.tex:416-424`): for $N \ge 1$ and
$\mathbf{p}, \mathbf{q} \in (0, 1)^{2^{2N}}$, player 1's expected payoff equals `payoffDet`. -/
theorem expectedPayoff_eq_payoffDet {N : ℕ} (hN : 1 ≤ N)
    {p q : StrategySpace N} (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N)
    (f : StrategySpace N) : expectedPayoff N f p q = payoffDet N f p q := by
  rw [payoffDet_def, pressDysonDet_eq_expectedPayoff_mul_ones hN hp hq f,
    mul_div_cancel_right₀ _ (pressDysonDet_onesVec_ne_zero hN hp hq)]

/-- The reduced $4 \times 4$ memory-1 Press-Dyson matrix from `main.tex:260-275`. -/
noncomputable def pressDysonMatrix1 (p q v : StrategySpace 1) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if j = 3 then v.ofLp i
    else match i.val, j.val with
      | 0, 0 => p.ofLp 0 * q.ofLp 0 - 1 | 0, 1 => p.ofLp 0 - 1 | 0, _ => q.ofLp 0 - 1
      | 1, 0 => p.ofLp 1 * q.ofLp 2 | 1, 1 => p.ofLp 1 - 1 | 1, _ => q.ofLp 2
      | 2, 0 => p.ofLp 2 * q.ofLp 1 | 2, 1 => p.ofLp 2 | 2, _ => q.ofLp 1 - 1
      | _, 0 => p.ofLp 3 * q.ofLp 3 | _, 1 => p.ofLp 3 | _, _ => q.ofLp 3

theorem pressDysonMatrix1_def (p q v : StrategySpace 1) :
    pressDysonMatrix1 p q v = Matrix.of fun i j ↦
      if j = 3 then v.ofLp i
      else match i.val, j.val with
        | 0, 0 => p.ofLp 0 * q.ofLp 0 - 1 | 0, 1 => p.ofLp 0 - 1 | 0, _ => q.ofLp 0 - 1
        | 1, 0 => p.ofLp 1 * q.ofLp 2 | 1, 1 => p.ofLp 1 - 1 | 1, _ => q.ofLp 2
        | 2, 0 => p.ofLp 2 * q.ofLp 1 | 2, 1 => p.ofLp 2 | 2, _ => q.ofLp 1 - 1
        | _, 0 => p.ofLp 3 * q.ofLp 3 | _, 1 => p.ofLp 3 | _, _ => q.ofLp 3 := by rfl

@[simp]
theorem pressDysonMatrix1_apply (p q v : StrategySpace 1) (i j : Fin 4) :
    pressDysonMatrix1 p q v i j =
      if j = 3 then v.ofLp i
      else match i.val, j.val with
        | 0, 0 => p.ofLp 0 * q.ofLp 0 - 1 | 0, 1 => p.ofLp 0 - 1 | 0, _ => q.ofLp 0 - 1
        | 1, 0 => p.ofLp 1 * q.ofLp 2 | 1, 1 => p.ofLp 1 - 1 | 1, _ => q.ofLp 2
        | 2, 0 => p.ofLp 2 * q.ofLp 1 | 2, 1 => p.ofLp 2 | 2, _ => q.ofLp 1 - 1
        | _, 0 => p.ofLp 3 * q.ofLp 3 | _, 1 => p.ofLp 3 | _, _ => q.ofLp 3 := by rfl

private theorem dualState_one_eq_swapCDDC (i : Fin (2 ^ (2 * 1))) :
    dualState 1 i = swapCDDC i := by
  conv_lhs => rw [show i = prependOldestRound (by decide) i ⟨0, by decide⟩ by
    apply Fin.ext; rw [val_prependOldestRound]; omega]
  rw [dualState_prependOldestRound]; apply Fin.ext; rw [val_prependOldestRound]
  have hz : (dualState 0 ⟨0, by decide⟩).val = 0 := by
    have := (dualState 0 ⟨0, by decide⟩).isLt; omega
  rw [hz]; omega
/-- Adding column `0` of `pressDysonMatrix 1 p q v` to columns `1` and `2` yields
`pressDysonMatrix1 p q v` with identical determinant (`main.tex:260-275`). -/
theorem pressDysonDet_one_eq_det_pressDysonMatrix1 (v p q : StrategySpace 1) :
    pressDysonDet 1 v p q = (pressDysonMatrix1 p q v).det := by
  let M₀ : Matrix (Fin 4) (Fin 4) ℝ := pressDysonMatrix 1 p q v
  let M₁ : Matrix (Fin 4) (Fin 4) ℝ := M₀.updateCol 1 fun k ↦ M₀ k 1 + M₀ k 0
  let M₂ : Matrix (Fin 4) (Fin 4) ℝ := M₁.updateCol 2 fun k ↦ M₁ k 2 + M₁ k 0
  have hd1 : M₁.det = M₀.det := Matrix.det_updateCol_add_self M₀ (by decide)
  have hd2 : M₂.det = M₁.det := Matrix.det_updateCol_add_self M₁ (by decide)
  have heq : M₂ = pressDysonMatrix1 p q v := by
    have h0 : dualState 1 0 = 0 := (dualState_one_eq_swapCDDC 0).trans swapCDDC_zero
    have h1 : dualState 1 1 = 2 := (dualState_one_eq_swapCDDC 1).trans swapCDDC_one
    have h2 : dualState 1 2 = 1 := (dualState_one_eq_swapCDDC 2).trans swapCDDC_two
    have h3 : dualState 1 3 = 3 := (dualState_one_eq_swapCDDC 3).trans swapCDDC_three
    ext i j
    fin_cases j <;> simp only [M₂, M₁, Matrix.updateCol_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> fin_cases i <;>
      simp [M₀, pressDysonMatrix1, pressDysonMatrix_apply, transitionMatrix_apply,
        lastState_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3] <;> ring
  rw [pressDysonDet_def, ← hd1, ← hd2, heq]
/-- Memory-1 Press-Dyson $4 \times 4$ determinant ratio formula (`main.tex:260-275`). -/
theorem payoffDet_one_eq_pressDyson4x4 (f p q : StrategySpace 1) :
    payoffDet 1 f p q =
      (pressDysonMatrix1 p q f).det / (pressDysonMatrix1 p q (onesVec 1)).det := by
  rw [payoffDet_def, pressDysonDet_one_eq_det_pressDysonMatrix1,
    pressDysonDet_one_eq_det_pressDysonMatrix1]
/-- On $C_1 = (0, 1)^4$, player 1's expected payoff equals the memory-1 $4 \times 4$ Press-Dyson
ratio (`main.tex:260-275`). -/
theorem expectedPayoff_one_eq_pressDyson4x4 {p q : StrategySpace 1}
    (hp : p ∈ openStrategyCube 1) (hq : q ∈ openStrategyCube 1) (f : StrategySpace 1) :
    expectedPayoff 1 f p q =
      (pressDysonMatrix1 p q f).det / (pressDysonMatrix1 p q (onesVec 1)).det := by
  rw [expectedPayoff_eq_payoffDet (by decide) hp hq, payoffDet_one_eq_pressDyson4x4]

/-! ### Lemma 5.3: Sign of the Press-Dyson Denominator on $C_N = (0, 1)^{2^{2N}}$ -/

private theorem shiftStep_three_iter_mod {N : ℕ} (hN : 1 ≤ N) (x : Fin (2 ^ (2 * N))) :
    ∀ k : ℕ, k ≤ N → ((fun y ↦ shiftStep hN y 3)^[k] x).val % 2 ^ (2 * k) = 2 ^ (2 * k) - 1 := by
  intro k; induction k with
  | zero => intro _; simp [Nat.mod_one]
  | succ k ih =>
    intro hk; rw [Function.iterate_succ_apply']
    let y := (fun z ↦ shiftStep hN z 3)^[k] x
    have hy : y.val % 2 ^ (2 * k) = 2 ^ (2 * k) - 1 := ih (by omega)
    have hval : (shiftStep hN y 3).val = 4 * (y.val % 2 ^ (2 * (N - 1))) + 3 := rfl
    have : 0 < 2 ^ (2 * k) := by positivity
    rcases eq_or_lt_of_le hk with hkeq | hklt
    · have hkN : k = N - 1 := by omega
      have hmod_self : (shiftStep hN y 3).val % 2 ^ (2 * (k + 1)) = (shiftStep hN y 3).val :=
        Nat.mod_eq_of_lt (by have := (shiftStep hN y 3).isLt; simp [hkeq, this])
      rw [hmod_self, hval, ← hkN, hy, two_pow_two_mul_succ']; omega
    · rw [hval, two_pow_two_mul_succ', four_mul_add_mod_four_mul _ _ _ (by positivity) (by decide),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), hy]; omega
private theorem shiftStep_three_iter {N : ℕ} (hN : 1 ≤ N) (x : Fin (2 ^ (2 * N))) :
    (fun y ↦ shiftStep hN y 3)^[N] x = lastState N := by
  apply Fin.ext; have h := shiftStep_three_iter_mod hN x N le_rfl
  rw [Nat.mod_eq_of_lt (((fun y ↦ shiftStep hN y 3)^[N] x).isLt)] at h
  simpa [val_lastState] using h
private theorem transitionMatrix_zero_zero_eq_shiftStep {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin (2 ^ (2 * N))} (hij : transitionMatrix N 0 0 i j ≠ 0) :
    j = shiftStep hN i 3 := by
  rw [transitionMatrix_apply] at hij; split_ifs at hij with hdiv
  swap; · exact absurd rfl hij
  have hd3 : (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 3 := by
    rcases hd : (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) with ⟨k, hk⟩
    interval_cases k <;> simp_all
  apply Fin.ext; rw [shiftStep, splitNewestRound_symm_val]; dsimp only
  have hm3 : j.val % 4 = 3 := congrArg Fin.val hd3
  omega

/-- At $\mathbf{p} = \mathbf{q} = \mathbf{0}$, the Press-Dyson denominator equals $-1$
($N \ge 1$). -/
theorem pressDysonDet_onesVec_zero_zero {N : ℕ} (hN : 1 ≤ N) :
    pressDysonDet N (onesVec N) 0 0 = -1 := by
  let g : Fin (2 ^ (2 * N)) → Fin (2 ^ (2 * N)) := fun x ↦ shiftStep hN x 3
  have hg_iter : ∀ x, g^[N] x = lastState N := shiftStep_three_iter hN
  have hg_last : g (lastState N) = lastState N :=
    (congrArg g (hg_iter (lastState N)).symm).trans <|
      (Function.iterate_succ_apply' g N (lastState N)).symm.trans <|
      (Function.iterate_succ_apply g N (lastState N)).trans (hg_iter _)
  have hg_ne : ∀ i, i ≠ lastState N → g i ≠ i := fun i hne hfix ↦
    hne ((Function.iterate_fixed hfix N).symm.trans (hg_iter i))
  rw [pressDysonDet_def, ← Matrix.det_transpose, Matrix.det_apply,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin (2 ^ (2 * N))))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.transpose_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lastState N))]
    have hlast : pressDysonMatrix N 0 0 (onesVec N) (lastState N) (lastState N) = 1 := by
      simp [pressDysonMatrix_apply]
    have hdiag : ∀ i ∈ Finset.univ.erase (lastState N),
        pressDysonMatrix N 0 0 (onesVec N) i i = -1 := by
      intro i hi; have hine : i ≠ lastState N := Finset.ne_of_mem_erase hi
      have hM0 : transitionMatrix N 0 0 i i = 0 := not_ne_iff.mp fun hnz ↦
        hg_ne i hine (transitionMatrix_zero_zero_eq_shiftStep hN hnz).symm
      rw [pressDysonMatrix_apply]
      simp only [hine, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply, hM0, zero_sub]
    rw [hlast, one_mul, Finset.prod_congr rfl hdiag, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact Odd.neg_one_pow ⟨2 * 2 ^ (2 * (N - 1)) - 1, by
      rw [two_pow_two_mul_eq_four_mul hN]; have : 0 < 2 ^ (2 * (N - 1)) := by positivity
      omega⟩
  · intro σ _ hσ1
    suffices h0 : (∏ i, pressDysonMatrix N 0 0 (onesVec N) i (σ i)) = 0 by
      simp only [Matrix.transpose_apply, h0, smul_zero]
    by_contra hprod_ne; have hprod := Finset.prod_ne_zero_iff.mp hprod_ne
    have hσ_last : σ (lastState N) = lastState N := by
      by_contra hne; have hp := hprod (lastState N) (Finset.mem_univ _)
      simp only [pressDysonMatrix_apply, hne, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply,
        Ne.symm hne, sub_zero] at hp
      exact hne ((transitionMatrix_zero_zero_eq_shiftStep hN hp).trans hg_last)
    have hstep : ∀ i, σ i ≠ i → σ (g i) ≠ g i := by
      intro i hne
      have hi_last : i ≠ lastState N := fun h ↦ hne (h ▸ hσ_last)
      have hσi_last : σ i ≠ lastState N := fun h ↦ hi_last (σ.injective (h.trans hσ_last.symm))
      have hp := hprod i (Finset.mem_univ _)
      simp only [pressDysonMatrix_apply, hσi_last, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply,
        Ne.symm hne, sub_zero] at hp
      exact fun hfix ↦ hne (σ.injective ((transitionMatrix_zero_zero_eq_shiftStep hN hp) ▸ hfix))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, σ i₀ ≠ i₀ := by
      by_contra hall; push Not at hall; exact hσ1 (Equiv.ext hall)
    have hiter : ∀ k, σ (g^[k] i₀) ≠ g^[k] i₀ := fun k ↦ Nat.rec hi₀
      (fun k ih ↦ by rw [Function.iterate_succ_apply']; exact hstep _ ih) k
    exact hiter N (by rw [hg_iter, hσ_last])
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem continuous_quadrupleProb_ray {N : ℕ} (p q : StrategySpace N)
    (i : Fin (2 ^ (2 * N))) (d : Fin 4) :
    Continuous fun s : ℝ ↦ quadrupleProb ((s • p).ofLp i) ((s • q).ofLp (dualState N i)) d := by
  fin_cases d
  · simp only [Fin.zero_eta, quadrupleProb_zero, PiLp.smul_apply, smul_eq_mul]; fun_prop
  · simp only [Fin.mk_one, quadrupleProb_one, PiLp.smul_apply, smul_eq_mul]; fun_prop
  · simp only [Fin.reduceFinMk, quadrupleProb_two, PiLp.smul_apply, smul_eq_mul]; fun_prop
  · simp only [Fin.reduceFinMk, quadrupleProb_three, PiLp.smul_apply, smul_eq_mul]; fun_prop
private theorem continuous_ray_pressDysonDet (N : ℕ) (v p q : StrategySpace N) :
    Continuous fun s : ℝ ↦ pressDysonDet N v (s • p) (s • q) := by
  have hentry : ∀ i j : Fin (2 ^ (2 * N)),
      Continuous fun s : ℝ ↦ pressDysonMatrix N (s • p) (s • q) v i j := by
    intro i j; simp only [pressDysonMatrix_apply]; split_ifs
    · exact continuous_const
    · simp only [Matrix.sub_apply, Matrix.one_apply, transitionMatrix_apply]
      refine Continuous.sub ?_ continuous_const; split_ifs
      · exact continuous_quadrupleProb_ray p q i ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
      · exact continuous_const
  simp only [pressDysonDet_def, Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hentry (σ i) i)
private theorem smul_mem_openStrategyCube {N : ℕ} {p : StrategySpace N}
    (hp : p ∈ openStrategyCube N) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s • p ∈ openStrategyCube N := by
  rw [mem_openStrategyCube_iff] at hp ⊢
  intro i; simp only [PiLp.smul_apply, smul_eq_mul]
  exact ⟨mul_pos hs0 (hp i).1, (mul_lt_mul_of_pos_left (hp i).2 hs0).trans_le (by linarith)⟩
/-- **Sharp form of Lemma 5.3** (`main.tex:1683-1696`): for $N \ge 1$ and strictly stochastic
strategies $\mathbf{p}, \mathbf{q} \in C_N = (0, 1)^{2^{2N}}$, the Press-Dyson denominator
$\det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{q}), \mathbf{1}_N)$ is strictly negative. -/
theorem pressDysonDet_onesVec_lt_zero {N : ℕ} (hN : 1 ≤ N)
    {p q : StrategySpace N} (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    pressDysonDet N (onesVec N) p q < 0 := by
  by_contra hge; push Not at hge
  let g : ℝ → ℝ := fun s ↦ pressDysonDet N (onesVec N) (s • p) (s • q)
  have hg0 : g 0 = -1 := by simpa [g] using pressDysonDet_onesVec_zero_zero hN
  have hg1 : 0 ≤ g 1 := by simpa [g] using hge
  obtain ⟨s, hs, hgs⟩ := isPreconnected_Icc.intermediate_value₂
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (continuous_ray_pressDysonDet N (onesVec N) p q).continuousOn continuousOn_const
    (by linarith) hg1
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
  exact pressDysonDet_onesVec_ne_zero hN (smul_mem_openStrategyCube hp hs_pos hs.2)
    (smul_mem_openStrategyCube hq hs_pos hs.2) hgs
/-- Genuine interior counterexample in $C_1 = (0, 1)^4$ (`p = q = (1/2) • onesVec 1`) showing that
the strict-positivity sign printed in Lemma 5.3 (`main.tex:1683-1690`) does not hold. -/
theorem counterexample_lemma5_3_not_pos :
    ∃ p q : StrategySpace 1, p ∈ openStrategyCube 1 ∧ q ∈ openStrategyCube 1 ∧
      ¬ (0 < pressDysonDet 1 (onesVec 1) p q) := by
  let p₀ : StrategySpace 1 := (1 / 2 : ℝ) • onesVec 1
  have hp₀ : p₀ ∈ openStrategyCube 1 := by
    rw [mem_openStrategyCube_iff]; intro i; simp [p₀]; norm_num
  exact ⟨p₀, p₀, hp₀, hp₀, not_lt_of_gt (pressDysonDet_onesVec_lt_zero (by decide) hp₀ hp₀)⟩

end Papers.arxiv_2411_09535
