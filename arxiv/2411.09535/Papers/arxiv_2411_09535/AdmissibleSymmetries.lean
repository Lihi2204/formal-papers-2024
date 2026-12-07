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

public import Papers.arxiv_2411_09535.ActionPlayerSymmetries
public import Papers.arxiv_2411_09535.AdmissibleMatrices
public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.ModelAndMarkov

/-!
# Classification of Admissible Symmetries for Memory-$N$ Games (Section 3.3, Parts 3–4)

This module formalizes the classification of admissible permutation and orthogonal matrices in
Section 3.3 (`main.tex:842-1251`) of `arXiv:2411.09535v2` under standard Lean axioms:

* **Lemma 3.9, Remark 3.10, Coordinate Changes, and Lemma 3.18 (`main.tex:842-985, 1238-1248`)**:
  memory-1 classification $J^1, \dots, J^8$, subgroup closure and $J^8$-product identities,
  explicit strategy transformations `symmTransformStrategies`, and admissibility of $J_N^1, \dots,
  J_N^8$ for all $N \ge 1$.
* **Lemmas 3.13, 3.14, 3.17, and Theorem 3.11 (`main.tex:988-1251`)**: $4 \times 4$ block structure,
  16-block structure, memory-2 classification and $J_2^2$ example, and full memory-$N$
  classification of admissible permutation and orthogonal matrices.
-/

public section
namespace Papers.arxiv_2411_09535
open Matrix BigOperators

/-! ### Part 3: Lemma 3.9, Remark 3.10, Coordinate Transformations, and Lemma 3.18 -/

private theorem two_pow_two_mul_succ_eq (m : ℕ) : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
  rw [Nat.mul_add, pow_add]; ring

private theorem four_mul_add_mod_four_mul (u c P : ℕ) (hP : 0 < P) (hc : c < 4) :
    (4 * u + c) % (4 * P) = 4 * (u % P) + c := by
  have h1 : 4 * u + c = (4 * (u % P) + c) + (u / P) * (4 * P) := by
    have := Nat.div_add_mod u P; linarith
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := Nat.mod_lt u hP; omega)]

private theorem mul_four_mul_add_div_mod (a M b : ℕ) :
    (a * (4 * M) + b) / 4 = a * M + b / 4 ∧ (a * (4 * M) + b) % 4 = b % 4 := by
  have h : a * (4 * M) + b = b + (a * M) * 4 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by decide), Nat.add_mul_mod_self_right, add_comm]
  exact ⟨rfl, rfl⟩

private def symmPerm1Spec : Fin 8 → Fin 4 → Fin 4
  | ⟨0, _⟩ => ![0, 1, 2, 3] | ⟨1, _⟩ => ![0, 2, 1, 3]
  | ⟨2, _⟩ => ![1, 0, 3, 2] | ⟨3, _⟩ => ![1, 3, 0, 2]
  | ⟨4, _⟩ => ![2, 0, 3, 1] | ⟨5, _⟩ => ![2, 3, 0, 1]
  | ⟨6, _⟩ => ![3, 1, 2, 0] | ⟨7, _⟩ => ![3, 2, 1, 0]

private theorem symmPerm1_eq_spec (k : Fin 8) (x : Fin 4) : symmPerm1 k x = symmPerm1Spec k x := by
  rcases k with ⟨k, hk⟩; interval_cases k
  · change symmPerm1 0 x = _; fin_cases x <;> simp [symmPerm1Spec]
  · change symmPerm1 1 x = _; fin_cases x <;> simp [symmPerm1Spec]
  · change symmPerm1 2 x = _; fin_cases x <;> simp [symmPerm1Spec]
  · change symmPerm1 3 x = _; fin_cases x <;> simp [symmPerm1Spec]
  · change symmPerm1 4 x = _; fin_cases x <;> simp [symmPerm1Spec]
  · change symmPerm1 5 x = _; fin_cases x <;> simp [symmPerm1Spec]
  · change symmPerm1 6 x = _; fin_cases x <;> simp [symmPerm1Spec]
  · change symmPerm1 7 x = _; fin_cases x <;> simp [symmPerm1Spec]

private theorem permMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private theorem permMatrix_mul_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ τ : Equiv.Perm ι) : σ.permMatrix ℝ * τ.permMatrix ℝ = (τ * σ).permMatrix ℝ := by
  ext i j; rw [Matrix.mul_apply, permMatrix_apply]
  simp only [permMatrix_apply, ite_mul, one_mul, zero_mul, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ i) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
  simp only [↓reduceIte, eq_comm]

private theorem permMatrix_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) i j = A (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ j) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single (σ i) (fun a _ ha ↦ by simp [ha.symm]) (by simp)]; simp

private theorem kronPerm_one_apply (σ : Equiv.Perm (Fin 4)) (i : Fin (2 ^ (2 * 1))) :
    kronPerm σ 1 i = σ i := by
  ext; rw [kronPerm_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_apply, splitOldestRound_symm_val, kronPerm_zero]
  have h1 : (splitOldestRound 0 i).1 = i := by ext; rw [splitOldestRound_fst_val]; simp
  simp [h1]

private theorem dualState_one_apply (i : Fin (2 ^ (2 * 1))) : dualState 1 i = swapCDDC i := by
  rw [← kronPerm_swapCDDC, kronPerm_one_apply]

/-- `symmMatrix1 k` is the permutation matrix of `symmPerm1 k`. -/
theorem symmMatrix1_eq_permMatrix (k : Fin 8) : symmMatrix1 k = (symmPerm1 k).permMatrix ℝ := by
  ext i j; rw [symmMatrix1_apply, permMatrix_apply]

/-- `symmMatrix N k` is the permutation matrix of `kronPerm (symmPerm1 k) N`. -/
theorem symmMatrix_eq_permMatrix (N : ℕ) (k : Fin 8) :
    symmMatrix N k = (kronPerm (symmPerm1 k) N).permMatrix ℝ := by
  ext i j; rw [symmMatrix_apply, permMatrix_apply]

theorem isPermutationMatrix_symmMatrix1 (k : Fin 8) : (symmMatrix1 k).IsPermutationMatrix :=
  ⟨symmPerm1 k, symmMatrix1_eq_permMatrix k⟩

theorem isPermutationMatrix_symmMatrix (N : ℕ) (k : Fin 8) :
    (symmMatrix N k).IsPermutationMatrix :=
  ⟨kronPerm (symmPerm1 k) N, symmMatrix_eq_permMatrix N k⟩

theorem symmMatrix_one_eq_symmMatrix1 (k : Fin 8) : symmMatrix 1 k = symmMatrix1 k := by
  ext i j; rw [symmMatrix_apply, symmMatrix1_apply, kronPerm_one_apply]

private theorem symmPerm1_mul_closed (a b : Fin 8) :
    ∃ c : Fin 8, symmPerm1 b * symmPerm1 a = symmPerm1 c := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 8, ∀ x : Fin 4,
      symmPerm1Spec b (symmPerm1Spec a x) = symmPerm1Spec c x := by
    fin_cases a <;> fin_cases b <;> decide
  exact ⟨c, Equiv.ext fun x ↦ by simp only [Equiv.Perm.mul_apply, symmPerm1_eq_spec]; exact hc x⟩

private theorem symmPerm1_inv_closed (a : Fin 8) :
    ∃ b : Fin 8, (symmPerm1 a)⁻¹ = symmPerm1 b := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 8, ∀ x : Fin 4, symmPerm1Spec a (symmPerm1Spec b x) = x := by
    fin_cases a <;> decide
  exact ⟨b, Equiv.ext fun x ↦ (symmPerm1 a).injective (by
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, symmPerm1_eq_spec]; exact (hb x).symm)⟩

private theorem symmMatrix1_eq_mul_of_spec (c a b : Fin 8)
    (h : ∀ x : Fin 4, symmPerm1Spec c x = symmPerm1Spec b (symmPerm1Spec a x)) :
    symmMatrix1 c = symmMatrix1 a * symmMatrix1 b := by
  simp only [symmMatrix1_eq_permMatrix, permMatrix_mul_permMatrix]
  congr 1; exact Equiv.ext fun x ↦ by simp only [Equiv.Perm.mul_apply, symmPerm1_eq_spec]; exact h x

/-- **Remark 3.10 (item 1, `main.tex:917`)**: $J^5 = J^4 \cdot J^8$. -/
theorem symmMatrix1_four_eq : symmMatrix1 4 = symmMatrix1 3 * symmMatrix1 7 :=
  symmMatrix1_eq_mul_of_spec 4 3 7 (by decide)

/-- **Remark 3.10 (item 2, `main.tex:918`)**: $J^6 = J^3 \cdot J^8$. -/
theorem symmMatrix1_five_eq : symmMatrix1 5 = symmMatrix1 2 * symmMatrix1 7 :=
  symmMatrix1_eq_mul_of_spec 5 2 7 (by decide)

/-- **Remark 3.10 (item 3, `main.tex:919`)**: $J^7 = J^2 \cdot J^8$. -/
theorem symmMatrix1_six_eq : symmMatrix1 6 = symmMatrix1 1 * symmMatrix1 7 :=
  symmMatrix1_eq_mul_of_spec 6 1 7 (by decide)

/-- **Remark 3.10 (multiplicative closure, `main.tex:915`)**: $\{J^1, \dots, J^8\}$ is closed under
matrix multiplication. -/
theorem symmMatrix1_mul_mem_range (a b : Fin 8) :
    ∃ c : Fin 8, symmMatrix1 a * symmMatrix1 b = symmMatrix1 c := by
  obtain ⟨c, hc⟩ := symmPerm1_mul_closed a b
  exact ⟨c, by simp only [symmMatrix1_eq_permMatrix, permMatrix_mul_permMatrix, hc]⟩

/-- **Remark 3.10 (inverse/transpose closure, `main.tex:915`)**: $\{J^1, \dots, J^8\}$ is closed
under matrix transposition (inversion). -/
theorem symmMatrix1_transpose_mem_range (a : Fin 8) :
    ∃ b : Fin 8, (symmMatrix1 a)ᵀ = symmMatrix1 b := by
  obtain ⟨b, hb⟩ := symmPerm1_inv_closed a; refine ⟨b, ?_⟩
  ext i j; rw [Matrix.transpose_apply, symmMatrix1_apply, symmMatrix1_apply, ← hb]
  have hiff : (symmPerm1 a j = i) ↔ ((symmPerm1 a)⁻¹ i = j) := by
    rw [Equiv.Perm.inv_def, ← (symmPerm1 a).eq_symm_apply, eq_comm]
  simp only [hiff]

/-- Subgroup of `Equiv.Perm (Fin 4)` of order 8 formed by `symmPerm1 0, ..., symmPerm1 7`
(`main.tex:914-916`). -/
def admissiblePerm1Subgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := Set.range symmPerm1
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; obtain ⟨c, hc⟩ := symmPerm1_mul_closed b a; exact ⟨c, hc.symm⟩
  one_mem' := ⟨0, symmPerm1_zero⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩; obtain ⟨b, hb⟩ := symmPerm1_inv_closed a; exact ⟨b, hb.symm⟩

/-- One-round probability coordinate transformation `(y, z) ↦ (y', z')` associated with $J^{k+1}$
(`main.tex:924-955`). -/
def oneRoundTransform : Fin 8 → ℝ → ℝ → ℝ × ℝ
  | ⟨0, _⟩, y, z => (y, z)         | ⟨1, _⟩, y, z => (z, y)
  | ⟨2, _⟩, y, z => (y, 1 - z)     | ⟨3, _⟩, y, z => (1 - z, y)
  | ⟨4, _⟩, y, z => (z, 1 - y)     | ⟨5, _⟩, y, z => (1 - y, z)
  | ⟨6, _⟩, y, z => (1 - z, 1 - y) | ⟨7, _⟩, y, z => (1 - y, 1 - z)

private theorem quadrupleProb_symmPerm1 (k : Fin 8) (y z : ℝ) (d : Fin 4) :
    quadrupleProb y z (symmPerm1 k d) =
      quadrupleProb (oneRoundTransform k y z).1 (oneRoundTransform k y z).2 d := by
  rw [symmPerm1_eq_spec]
  fin_cases k <;> fin_cases d <;> simp [oneRoundTransform, symmPerm1Spec] <;> ring

/-- Memory-$N$ strategy-pair coordinate transformation $(\mathbf{p}, \mathbf{q}) \mapsto
(\mathbf{p}', \mathbf{q}')$ induced by conjugation with $J_N^{k+1}$ (`main.tex:924-955, 1238`). -/
noncomputable def symmTransformStrategies (N : ℕ) (k : Fin 8) (p q : StrategySpace N) :
    StrategySpace N × StrategySpace N :=
  let σ := kronPerm (symmPerm1 k) N
  (toStrategy fun i ↦ (oneRoundTransform k (p.ofLp (σ i)) (q.ofLp (dualState N (σ i)))).1,
   toStrategy fun j ↦ (oneRoundTransform k (p.ofLp (σ (dualState N j)))
       (q.ofLp (dualState N (σ (dualState N j))))).2)

theorem symmTransformStrategies_mem_openStrategyCube {N : ℕ} (k : Fin 8) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    (symmTransformStrategies N k p q).1 ∈ openStrategyCube N ∧
      (symmTransformStrategies N k p q).2 ∈ openStrategyCube N := by
  simp only [mem_openStrategyCube_iff] at hp hq ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have h1 := hp (kronPerm (symmPerm1 k) N i)
    have h2 := hq (dualState N (kronPerm (symmPerm1 k) N i))
    fin_cases k <;> simp only [symmTransformStrategies, oneRoundTransform, toStrategy_apply] <;>
      exact ⟨by linarith, by linarith⟩
  · have h1 := hp (kronPerm (symmPerm1 k) N (dualState N j))
    have h2 := hq (dualState N (kronPerm (symmPerm1 k) N (dualState N j)))
    fin_cases k <;> simp only [symmTransformStrategies, oneRoundTransform, toStrategy_apply] <;>
      exact ⟨by linarith, by linarith⟩

/-- Explicit memory-1 coordinate transformation induced by $J^3$ (`k = 2`, repairing swapped
$q'_{CD}, q'_{DC}$ in `main.tex:928-938`). -/
theorem symmTransformStrategies_one_two (p q : StrategySpace 1) :
    (symmTransformStrategies 1 2 p q).1 =
        toStrategy ![p.ofLp 1, p.ofLp 0, p.ofLp 3, p.ofLp 2] ∧
      (symmTransformStrategies 1 2 p q).2 =
        toStrategy ![1 - q.ofLp 2, 1 - q.ofLp 3, 1 - q.ofLp 0, 1 - q.ofLp 1] := by
  refine ⟨?_, ?_⟩ <;>
  · ext i
    simp only [symmTransformStrategies, toStrategy_apply, kronPerm_one_apply, dualState_one_apply,
      symmPerm1_eq_spec, oneRoundTransform]
    fin_cases i <;> simp [symmPerm1Spec]

/-- Explicit memory-1 coordinate transformation induced by $J^4$ (`k = 3`, repairing swapped
$q'_{CD}, q'_{DC}$ in `main.tex:943-953`). -/
theorem symmTransformStrategies_one_three (p q : StrategySpace 1) :
    (symmTransformStrategies 1 3 p q).1 =
        toStrategy ![1 - q.ofLp 2, 1 - q.ofLp 3, 1 - q.ofLp 0, 1 - q.ofLp 1] ∧
      (symmTransformStrategies 1 3 p q).2 =
        toStrategy ![p.ofLp 1, p.ofLp 0, p.ofLp 3, p.ofLp 2] := by
  refine ⟨?_, ?_⟩ <;>
  · ext i
    simp only [symmTransformStrategies, toStrategy_apply, kronPerm_one_apply, dualState_one_apply,
      symmPerm1_eq_spec, oneRoundTransform]
    fin_cases i <;> simp [symmPerm1Spec]

/-- Counterexample refuting the literally printed $J^3$ coordinate change (`main.tex:927-938`),
which swaps $q'_{CD} = 1 - q_{CC}$ and $q'_{DC} = 1 - q_{DD}$. -/
theorem counterexample_J3_coord_change_literal :
    ∃ p q : StrategySpace 1, p ∈ openStrategyCube 1 ∧ q ∈ openStrategyCube 1 ∧
      let p' : StrategySpace 1 := toStrategy ![p.ofLp 1, p.ofLp 0, p.ofLp 3, p.ofLp 2]
      let q'_lit : StrategySpace 1 :=
        toStrategy ![1 - q.ofLp 2, 1 - q.ofLp 0, 1 - q.ofLp 3, 1 - q.ofLp 1]
      symmMatrix1 2 * transitionMatrix 1 p q * (symmMatrix1 2)ᵀ ≠
        transitionMatrix 1 p' q'_lit := by
  let p : StrategySpace 1 := toStrategy ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  let q : StrategySpace 1 := toStrategy ![1 / 4, 1 / 2, 1 / 2, 3 / 4]
  refine ⟨p, q, ?_, ?_, ?_⟩
  · simp only [mem_openStrategyCube_iff, p, toStrategy_apply]
    intro i; fin_cases i <;> norm_num
  · simp only [mem_openStrategyCube_iff, q, toStrategy_apply]
    intro i; fin_cases i <;> norm_num
  · dsimp only
    intro heq
    have h10 := congrArg (fun M ↦ M 1 0) heq
    have hlhs :
        (symmMatrix1 2 * transitionMatrix 1 p q * (symmMatrix1 2)ᵀ) 1 0 = 3 / 8 := by
      trans (1 / 2 * (1 - (![1 / 4, 1 / 2, 1 / 2, 3 / 4] : Fin 4 → ℝ) (dualState 1 0)))
      · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, symmMatrix1_apply,
          symmPerm1_eq_spec, symmPerm1Spec, transitionMatrix_apply, p, q]
      · rw [dualState_one_apply]; norm_num
    have hrhs :
        transitionMatrix 1 (toStrategy ![p.ofLp 1, p.ofLp 0, p.ofLp 3, p.ofLp 2])
          (toStrategy ![1 - q.ofLp 2, 1 - q.ofLp 0, 1 - q.ofLp 3, 1 - q.ofLp 1]) 1 0 = 1 / 8 := by
      trans (1 / 2 * (![1 - 1 / 2, 1 - 1 / 4, 1 - 3 / 4, 1 - 1 / 2] : Fin 4 → ℝ) (dualState 1 1))
      · simp [transitionMatrix_apply, p, q]
      · rw [dualState_one_apply]; norm_num
    linarith

/-- Counterexample refuting the literally printed $J^4$ coordinate change (`main.tex:942-953`),
which swaps $q'_{CD} = p_{DD}$ and $q'_{DC} = p_{CC}$. -/
theorem counterexample_J4_coord_change_literal :
    ∃ p q : StrategySpace 1, p ∈ openStrategyCube 1 ∧ q ∈ openStrategyCube 1 ∧
      let p' : StrategySpace 1 :=
        toStrategy ![1 - q.ofLp 2, 1 - q.ofLp 3, 1 - q.ofLp 0, 1 - q.ofLp 1]
      let q'_lit : StrategySpace 1 := toStrategy ![p.ofLp 1, p.ofLp 3, p.ofLp 0, p.ofLp 2]
      symmMatrix1 3 * transitionMatrix 1 p q * (symmMatrix1 3)ᵀ ≠
        transitionMatrix 1 p' q'_lit := by
  let p : StrategySpace 1 := toStrategy ![1 / 4, 1 / 2, 1 / 2, 3 / 4]
  let q : StrategySpace 1 := toStrategy ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  refine ⟨p, q, ?_, ?_, ?_⟩
  · simp only [mem_openStrategyCube_iff, p, toStrategy_apply]
    intro i; fin_cases i <;> norm_num
  · simp only [mem_openStrategyCube_iff, q, toStrategy_apply]
    intro i; fin_cases i <;> norm_num
  · dsimp only
    intro heq
    have h10 := congrArg (fun M ↦ M 1 0) heq
    have hlhs :
        (symmMatrix1 3 * transitionMatrix 1 p q * (symmMatrix1 3)ᵀ) 1 0 = 3 / 8 := by
      trans (3 / 4 * (1 - (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) (dualState 1 3)))
      · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, symmMatrix1_apply,
          symmPerm1_eq_spec, symmPerm1Spec, transitionMatrix_apply, p, q]
      · rw [dualState_one_apply]; norm_num
    have hrhs :
        transitionMatrix 1
          (toStrategy ![1 - q.ofLp 2, 1 - q.ofLp 3, 1 - q.ofLp 0, 1 - q.ofLp 1])
          (toStrategy ![p.ofLp 1, p.ofLp 3, p.ofLp 0, p.ofLp 2]) 1 0 = 1 / 8 := by
      trans ((1 - 1 / 2) * (![1 / 2, 3 / 4, 1 / 4, 1 / 2] : Fin 4 → ℝ) (dualState 1 1))
      · simp [transitionMatrix_apply, p, q]
      · rw [dualState_one_apply]; norm_num
    linarith

private theorem kronPerm_div_mod_four (σ : Equiv.Perm (Fin 4)) (n : ℕ)
    (j : Fin (2 ^ (2 * (n + 1)))) :
    (kronPerm σ (n + 1) j).val / 4 =
        (kronPerm σ n ⟨j.val / 4, by
          have := j.isLt; have := two_pow_two_mul_succ_eq n; omega⟩).val ∧
      (kronPerm σ (n + 1) j).val % 4 = (σ ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩).val := by
  induction n with
  | zero =>
    have hj4 : j.val < 4 := by simp
    have hval : (kronPerm σ 1 j).val = (σ j).val := congrArg Fin.val (kronPerm_one_apply σ j)
    have hmod_eq : (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = j := by
      ext; simp [Nat.mod_eq_of_lt hj4]
    rw [hval, Nat.div_eq_of_lt (σ j).isLt, Nat.mod_eq_of_lt (σ j).isLt, hmod_eq]
    have hd0 : (kronPerm σ 0 ⟨j.val / 4, by omega⟩).val = 0 := by omega
    exact ⟨hd0.symm, rfl⟩
  | succ m ih =>
    set M := 2 ^ (2 * m); have hM : 0 < M := by positivity
    have hP := two_pow_two_mul_succ_eq m
    set d := (splitOldestRound (m + 1) j).1; set r := (splitOldestRound (m + 1) j).2
    obtain ⟨ih_div, ih_mod⟩ := ih r
    have hj_eq : j.val = d.val * (4 * M) + r.val := by
      have h := congrArg Fin.val ((splitOldestRound (m + 1)).symm_apply_apply j)
      rw [splitOldestRound_symm_val] at h; exact h.symm.trans (by rw [congrArg (d.val * ·) hP])
    have hk_eq : (kronPerm σ (m + 2) j).val =
        (σ d).val * (4 * M) + (kronPerm σ (m + 1) r).val := by
      rw [kronPerm_succ (σ := σ) (m + 1), Equiv.trans_apply, Equiv.trans_apply,
        Equiv.prodCongr_apply, Prod.map_apply, splitOldestRound_symm_val]
      exact congrArg (· + _) (congrArg ((σ d).val * ·) hP)
    obtain ⟨lhs_div, lhs_mod⟩ := mul_four_mul_add_div_mod (σ d).val M (kronPerm σ (m + 1) r).val
    obtain ⟨hj_div, hj_mod⟩ := mul_four_mul_add_div_mod d.val M r.val
    rw [← hk_eq] at lhs_div lhs_mod; rw [← hj_eq] at hj_div hj_mod
    have hr_div_lt : r.val / 4 < M := by have := r.isLt; omega
    let qFin : Fin (2 ^ (2 * (m + 1))) := ⟨j.val / 4, by
      have := d.isLt; rcases (by omega : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3) with
        hd | hd | hd | hd <;> rw [hj_div, hd] <;> omega⟩
    have hq1 : (splitOldestRound m qFin).1 = d := by
      ext; rw [splitOldestRound_fst_val]; change (j.val / 4) / M = d.val
      rw [hj_div, add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr_div_lt, zero_add]
    have hq2 : (splitOldestRound m qFin).2 = ⟨r.val / 4, hr_div_lt⟩ := by
      ext; rw [splitOldestRound_snd_val]; change (j.val / 4) % M = r.val / 4
      rw [hj_div, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_div_lt]
    refine ⟨?_, by rw [lhs_mod, ih_mod]; congr 2; ext; exact hj_mod.symm⟩
    rw [lhs_div, ih_div, show (⟨j.val / 4, _⟩ : Fin (2 ^ (2 * (m + 1)))) = qFin from rfl,
      kronPerm_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_apply, splitOldestRound_symm_val, hq1, hq2]

/-- **Lemma 3.18 (conjugation identity, `main.tex:1238-1248`)**: for all $N \ge 1$ and $k \in
\{0, \dots, 7\}$, $J_N^{k+1} \mathbf{M}_N(\mathbf{p}, \mathbf{q}) (J_N^{k+1})^T =
\mathbf{M}_N(\mathbf{p}', \mathbf{q}')$ with $(\mathbf{p}', \mathbf{q}') =
\mathrm{symmTransformStrategies}\, N\, k\, \mathbf{p}\, \mathbf{q}$. -/
theorem symmMatrix_conj_transitionMatrix {N : ℕ} (hN : 1 ≤ N) (k : Fin 8)
    (p q : StrategySpace N) :
    symmMatrix N k * transitionMatrix N p q * (symmMatrix N k)ᵀ =
      transitionMatrix N (symmTransformStrategies N k p q).1
        (symmTransformStrategies N k p q).2 := by
  ext i j; rw [symmMatrix_conj_apply]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [transitionMatrix_apply, Nat.add_sub_cancel]
  obtain ⟨hj_div, hj_mod⟩ := kronPerm_div_mod_four (symmPerm1 k) n j
  have hi_mod : (kronPerm (symmPerm1 k) (n + 1) i).val % 2 ^ (2 * n) =
      (kronPerm (symmPerm1 k) n (splitOldestRound n i).2).val := by
    have h := splitOldestRound_snd_val n (kronPerm (symmPerm1 k) (n + 1) i)
    conv_lhs at h =>
      rw [kronPerm_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.prodCongr_apply, Prod.map_snd]
    exact h.symm
  have hcond : ((kronPerm (symmPerm1 k) (n + 1) j).val / 4 =
      (kronPerm (symmPerm1 k) (n + 1) i).val % 2 ^ (2 * n)) ↔
      (j.val / 4 = i.val % 2 ^ (2 * n)) := by
    rw [hj_div, hi_mod, ← Fin.ext_iff, (kronPerm (symmPerm1 k) n).injective.eq_iff, Fin.ext_iff,
      splitOldestRound_snd_val]
  have hmod_fin : (⟨(kronPerm (symmPerm1 k) (n + 1) j).val % 4, Nat.mod_lt _ (by decide)⟩ :
      Fin 4) = symmPerm1 k ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ := by ext; exact hj_mod
  simp only [hcond]; split_ifs with hc
  · rw [hmod_fin, quadrupleProb_symmPerm1 k]; simp [symmTransformStrategies]
  · rfl

/-- **Lemma 3.18 (game symmetry, `main.tex:1238-1248`)**: every $J_N^{k+1}$ is a game-symmetry
matrix for $N \ge 1$. -/
theorem isGameSymmetryMatrix_symmMatrix {N : ℕ} (hN : 1 ≤ N) (k : Fin 8) :
    IsGameSymmetryMatrix N (symmMatrix N k) :=
  isGameSymmetryMatrix_iff.mpr fun p hp q hq ↦
    ⟨(symmTransformStrategies N k p q).1, (symmTransformStrategies_mem_openStrategyCube k hp hq).1,
     (symmTransformStrategies N k p q).2, (symmTransformStrategies_mem_openStrategyCube k hp hq).2,
     symmMatrix_conj_transitionMatrix hN k p q⟩

/-- **Lemma 3.18 (admissibility, `main.tex:1238-1240`)**: every $J_N^{k+1}$ is admissible for
$N \ge 1$. -/
theorem isAdmissibleMatrix_symmMatrix {N : ℕ} (hN : 1 ≤ N) (k : Fin 8) :
    IsAdmissibleMatrix N (symmMatrix N k) :=
  (isGameSymmetryMatrix_symmMatrix hN k).isAdmissibleMatrix

private def qWeight : Fin 4 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 4

private theorem quadrupleProb_third (x : Fin 4) :
    quadrupleProb (1 / 3) (1 / 3) x = (qWeight x : ℝ) / 9 := by
  fin_cases x <;> simp [qWeight] <;> norm_num

/-- A permutation `π : Equiv.Perm (Fin 4)` sending `(quadrupleProb (1/3) (1/3) ∘ π)` to a
probability quadruple `(y' z', y'(1-z'), (1-y')z', (1-y')(1-z'))` equals `symmPerm1 k` for some
`k : Fin 8`. -/
theorem exists_eq_symmPerm1_of_quadrupleProb {π : Equiv.Perm (Fin 4)}
    (h : ∃ y' z' : ℝ, ∀ d : Fin 4,
      quadrupleProb (1 / 3) (1 / 3) (π d) = quadrupleProb y' z' d) :
    ∃ k : Fin 8, π = symmPerm1 k := by
  obtain ⟨y', z', hπ⟩ := h
  have hprod : quadrupleProb (1 / 3) (1 / 3) (π 0) * quadrupleProb (1 / 3) (1 / 3) (π 3) =
      quadrupleProb (1 / 3) (1 / 3) (π 1) * quadrupleProb (1 / 3) (1 / 3) (π 2) := by
    rw [hπ 0, hπ 3, hπ 1, hπ 2]; simp; ring
  simp only [quadrupleProb_third] at hprod
  have h81 : ((qWeight (π 0) * qWeight (π 3) : ℕ) : ℝ) =
      ((qWeight (π 1) * qWeight (π 2) : ℕ) : ℝ) := by push_cast; linarith
  have hnat : qWeight (π 0) * qWeight (π 3) = qWeight (π 1) * qWeight (π 2) := by exact_mod_cast h81
  have hdec : ∃ k : Fin 8, symmPerm1Spec k 0 = π 0 ∧ symmPerm1Spec k 1 = π 1 ∧
      symmPerm1Spec k 2 = π 2 ∧ symmPerm1Spec k 3 = π 3 := by
    have h01 := π.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have h02 := π.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have h03 := π.injective.ne (by decide : (0 : Fin 4) ≠ 3)
    have h12 := π.injective.ne (by decide : (1 : Fin 4) ≠ 2)
    have h13 := π.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    have h23 := π.injective.ne (by decide : (2 : Fin 4) ≠ 3)
    revert hnat h01 h02 h03 h12 h13 h23
    generalize π 0 = a; generalize π 1 = b; generalize π 2 = c; generalize π 3 = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  obtain ⟨k, h0, h1, h2, h3⟩ := hdec
  exact ⟨k, Equiv.ext fun x ↦ by rw [symmPerm1_eq_spec]; fin_cases x <;> simp [h0, h1, h2, h3]⟩

/-- **Lemma 3.9 (`\label{st: structure conservation memoty 1}`, `main.tex:842-911`)**: for
memory-1 games, the admissible permutation matrices are precisely $J^1, \dots, J^8$. -/
theorem isPermutationMatrix_and_isAdmissible_one_iff
    (O : Matrix (Fin (2 ^ (2 * 1))) (Fin (2 ^ (2 * 1))) ℝ) :
    (Matrix.IsPermutationMatrix O ∧ IsAdmissibleMatrix 1 O) ↔ ∃ k : Fin 8, O = symmMatrix1 k := by
  constructor
  · rintro ⟨⟨σ, rfl⟩, hadm⟩
    let p₁ : StrategySpace 1 := (1 / 3 : ℝ) • onesVec 1
    have hp₁ : p₁ ∈ openStrategyCube 1 := by simp [p₁, mem_openStrategyCube_iff]; norm_num
    obtain ⟨y', _, z', _, hquad⟩ :=
      (hasMemoryNStructure_iff.mp (isAdmissibleMatrix_iff.mp hadm p₁ hp₁ p₁ hp₁)).2 0
    obtain ⟨k, rfl⟩ := exists_eq_symmPerm1_of_quadrupleProb (π := σ) ⟨y', z', fun d ↦ by
      have h1 := hquad d (by simp)
      rw [permMatrix_conj_apply, transitionMatrix_apply] at h1
      have hdiv : (σ d).val / 4 = (σ 0).val % 2 ^ (2 * (1 - 1)) := by
        have := (σ d).isLt; simp; omega
      have hmod : (⟨(σ d).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = σ d := by ext; simp
      have hd' : (⟨d.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = d := by
        ext; simp [Nat.mod_eq_of_lt d.isLt]
      simpa [hdiv, hmod, hd', p₁] using h1⟩
    exact ⟨k, (symmMatrix1_eq_permMatrix k).symm⟩
  · rintro ⟨k, rfl⟩; rw [← symmMatrix_one_eq_symmMatrix1]
    exact ⟨isPermutationMatrix_symmMatrix 1 k, isAdmissibleMatrix_symmMatrix (by decide) k⟩

/-! ### Part 4: Lemmas 3.13–3.14, 3.17 and Theorem 3.11 (`main.tex:988-1251`) -/

/-- **Lemma 3.13 (`\label{st: O consists of blocks}`, `main.tex:1052-1065`)**: if $O =
\sigma.\mathrm{permMatrix}\,\mathbb{R}$ is admissible for $N \ge 1$, then $\sigma$ permutes
quadruples via a permutation $\tau$ on `Fin (2 ^ (2 * (N - 1)))` and permutes each quadruple's
four entries via `symmPerm1 (ks q)` for some $k_q \in \{0, \dots, 7\}$. -/
theorem admissible_perm_blocks_and_mod {N : ℕ} (hN : 1 ≤ N)
    {σ : Equiv.Perm (Fin (2 ^ (2 * N)))} (hadm : IsAdmissibleMatrix N (σ.permMatrix ℝ)) :
    ∃ (τ : Equiv.Perm (Fin (2 ^ (2 * (N - 1))))) (ks : Fin (2 ^ (2 * (N - 1))) → Fin 8),
      (∀ (q : Fin (2 ^ (2 * (N - 1)))) (d : Fin 4),
        (σ ((splitNewestRound hN).symm (q, d))).val =
          4 * (τ q).val + (symmPerm1 (ks q) d).val) ∧
      ∀ i : Fin (2 ^ (2 * N)),
        (σ i).val % 2 ^ (2 * (N - 1)) =
          (τ ⟨i.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩).val := by
  classical
  set M := 2 ^ (2 * (N - 1)); have hM : 0 < M := by positivity
  have hpow : 2 ^ (2 * N) = 4 * M := by
    conv_lhs => rw [← Nat.sub_add_cancel hN]; exact two_pow_two_mul_succ_eq (N - 1)
  let p₁ : StrategySpace N := (1 / 3 : ℝ) • onesVec N
  have hp₁ : p₁ ∈ openStrategyCube N := by simp [p₁, mem_openStrategyCube_iff]; norm_num
  have hstr := hasMemoryNStructure_iff.mp (isAdmissibleMatrix_iff.mp hadm p₁ hp₁ p₁ hp₁)
  have hsupp_imp : ∀ a x : Fin (2 ^ (2 * N)),
      (σ x).val / 4 = (σ a).val % M → x.val / 4 = a.val % M := fun a x hx ↦ by
    by_contra hne
    have h0 := hstr.1 a x hne
    rw [permMatrix_conj_apply, transitionMatrix_apply] at h0
    have hx' : (σ x).val / 4 = (σ a).val % 2 ^ (2 * (N - 1)) := hx
    simp only [hx', ↓reduceIte, p₁, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      quadrupleProb_third] at h0
    have hqw : ∀ y : Fin 4, 0 < qWeight y := fun y ↦ by fin_cases y <;> decide
    have := hqw ⟨(σ x).val % 4, Nat.mod_lt _ (by decide)⟩
    have hpos : (0 : ℝ) < (qWeight ⟨(σ x).val % 4, Nat.mod_lt _ (by decide)⟩ : ℝ) / 9 := by
      positivity
    linarith
  have hsupp_iff : ∀ a b : Fin (2 ^ (2 * N)),
      ((σ b).val / 4 = (σ a).val % M) ↔ (b.val / 4 = a.val % M) := fun a b ↦ by
    refine ⟨hsupp_imp a b, fun hb ↦ ?_⟩
    let rσ : Fin M := ⟨(σ a).val % M, Nat.mod_lt _ hM⟩
    let f : Fin 4 → Fin 4 := fun d ↦
      ⟨(σ.symm ((splitNewestRound hN).symm (rσ, d))).val % 4, Nat.mod_lt _ (by decide)⟩
    have hf_div : ∀ d : Fin 4,
        (σ.symm ((splitNewestRound hN).symm (rσ, d))).val / 4 = a.val % M := fun d ↦
      hsupp_imp a _ (by rw [Equiv.apply_symm_apply, splitNewestRound_symm_val]; dsimp [rσ]; omega)
    have hf_inj : Function.Injective f := fun d₁ d₂ hd ↦ by
      have hv : (σ.symm ((splitNewestRound hN).symm (rσ, d₁))).val =
          (σ.symm ((splitNewestRound hN).symm (rσ, d₂))).val := by
        have := hf_div d₁; have := hf_div d₂; have := congrArg Fin.val hd; dsimp [f] at this; omega
      exact (Prod.mk.inj ((splitNewestRound hN).symm.injective (σ.symm.injective (Fin.ext hv)))).2
    obtain ⟨d, hd⟩ := (Finite.injective_iff_bijective.mp hf_inj).2
      ⟨b.val % 4, Nat.mod_lt _ (by decide)⟩
    have hb_eq : b = σ.symm ((splitNewestRound hN).symm (rσ, d)) := by
      ext; have := hf_div d; have := congrArg Fin.val hd; dsimp [f] at this; omega
    rw [hb_eq, Equiv.apply_symm_apply, splitNewestRound_symm_val]; dsimp [rσ]; omega
  let aOf : Fin M → Fin (2 ^ (2 * N)) := fun q ↦
    ⟨q.val, lt_of_lt_of_eq (by have := q.isLt; omega) hpow.symm⟩
  have haOf_mod : ∀ q : Fin M, (aOf q).val % M = q.val := fun q ↦ Nat.mod_eq_of_lt q.isLt
  let τFun : Fin M → Fin M := fun q ↦ ⟨(σ (aOf q)).val % M, Nat.mod_lt _ hM⟩
  have hdiv_τ : ∀ (q : Fin M) (d : Fin 4), (σ ((splitNewestRound hN).symm (q, d))).val / 4 =
      (τFun q).val := fun q d ↦
    (hsupp_iff (aOf q) _).mpr (by rw [splitNewestRound_symm_val, haOf_mod]; omega)
  have hτ_inj : Function.Injective τFun := fun q₁ q₂ hq ↦ by
    have h2 := (hsupp_iff (aOf q₂) _).mp ((hdiv_τ q₁ 0).trans (congrArg Fin.val hq))
    rw [splitNewestRound_symm_val, haOf_mod] at h2; exact Fin.ext (by omega)
  let τ : Equiv.Perm (Fin M) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  have hmod_τ : ∀ i : Fin (2 ^ (2 * N)),
      (σ i).val % M = (τ ⟨i.val % M, Nat.mod_lt _ hM⟩).val := fun i ↦ by
    let q : Fin M := ⟨i.val % M, Nat.mod_lt _ hM⟩
    exact ((hsupp_iff i ((splitNewestRound hN).symm (q, 0))).mpr
      (by rw [splitNewestRound_symm_val]; dsimp [q]; omega)).symm.trans (hdiv_τ q 0)
  have hblock_perm : ∀ q : Fin M, ∃ k : Fin 8, ∀ d : Fin 4,
      (σ ((splitNewestRound hN).symm (q, d))).val % 4 = (symmPerm1 k d).val := fun q ↦ by
    let πFun : Fin 4 → Fin 4 := fun d ↦
      ⟨(σ ((splitNewestRound hN).symm (q, d))).val % 4, Nat.mod_lt _ (by decide)⟩
    have hπ_inj : Function.Injective πFun := fun d₁ d₂ hd ↦ by
      have hv : (σ ((splitNewestRound hN).symm (q, d₁))).val =
          (σ ((splitNewestRound hN).symm (q, d₂))).val := by
        have := hdiv_τ q d₁; have := hdiv_τ q d₂; have := congrArg Fin.val hd
        dsimp [πFun] at this; omega
      exact (Prod.mk.inj ((splitNewestRound hN).symm.injective (σ.injective (Fin.ext hv)))).2
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
    obtain ⟨y', _, z', _, hquad⟩ := hstr.2 (aOf q)
    obtain ⟨k, hk⟩ := exists_eq_symmPerm1_of_quadrupleProb (π := π) ⟨y', z', fun d ↦ by
      let b := (splitNewestRound hN).symm (q, d)
      have hb_div : b.val / 4 = (aOf q).val % M := by
        rw [splitNewestRound_symm_val, haOf_mod]; omega
      have h1 := hquad b hb_div
      rw [permMatrix_conj_apply, transitionMatrix_apply] at h1
      have hbm : (⟨b.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = d := by
        ext; dsimp only [b]; rw [splitNewestRound_symm_val]; omega
      have hsup' : (σ b).val / 4 = (σ (aOf q)).val % 2 ^ (2 * (N - 1)) :=
        (hsupp_iff _ _).mpr hb_div
      simpa [hsup', hbm, show (⟨(σ b).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = π d from rfl,
        p₁] using h1⟩
    exact ⟨k, fun d ↦ congrArg Fin.val (congrArg (fun e : Equiv.Perm (Fin 4) ↦ e d) hk)⟩
  choose ks hks using hblock_perm
  refine ⟨τ, ks, fun q d ↦ ?_, hmod_τ⟩
  have := hdiv_τ q d; have := hks q d; change _ = 4 * (τFun q).val + _; omega

private theorem eq_kronPerm_of_blocks_and_mod :
    ∀ (m : ℕ) (σ : Equiv.Perm (Fin (2 ^ (2 * (m + 1)))))
      (τ : Equiv.Perm (Fin (2 ^ (2 * m)))) (ks : Fin (2 ^ (2 * m)) → Fin 8),
      (∀ (q : Fin (2 ^ (2 * m))) (d : Fin 4),
        (σ ((splitNewestRound (Nat.succ_pos m)).symm (q, d))).val =
          4 * (τ q).val + (symmPerm1 (ks q) d).val) →
      (∀ i : Fin (2 ^ (2 * (m + 1))),
        (σ i).val % 2 ^ (2 * m) =
          (τ ⟨i.val % 2 ^ (2 * m), Nat.mod_lt _ (by positivity)⟩).val) →
      ∃ k : Fin 8, σ = kronPerm (symmPerm1 k) (m + 1) := by
  intro m; induction m with
  | zero =>
    intro σ τ ks hblk _
    refine ⟨ks 0, Equiv.ext fun i ↦ ?_⟩
    have hτ0 : (τ 0).val = 0 := by omega
    have hi : i = (splitNewestRound (Nat.succ_pos 0)).symm (0, i) := by
      ext; rw [splitNewestRound_symm_val]; simp
    have h1 := hblk 0 i; rw [← hi, hτ0] at h1; rw [kronPerm_one_apply]; exact Fin.ext (by omega)
  | succ m ih =>
    intro σ τ ks hblk hmod
    set P₀ := 2 ^ (2 * m); have hP₀ : 0 < P₀ := by positivity
    have hP₁ := two_pow_two_mul_succ_eq m
    have hmod_P₁ : ∀ x : ℕ, x % 2 ^ (2 * (m + 1)) = x % (4 * P₀) := fun x ↦ congrArg (x % ·) hP₁
    have hrel : ∀ (q : Fin (2 ^ (2 * (m + 1)))) (d : Fin 4),
        (τ ((splitNewestRound (Nat.succ_pos m)).symm
            (⟨q.val % P₀, Nat.mod_lt _ hP₀⟩, d))).val =
          4 * ((τ q).val % P₀) + (symmPerm1 (ks q) d).val := fun q d ↦ by
      let i := (splitNewestRound (Nat.succ_pos (m + 1))).symm (q, d)
      have hi_mod : (⟨i.val % 2 ^ (2 * (m + 1)), Nat.mod_lt _ (by positivity)⟩ :
          Fin (2 ^ (2 * (m + 1)))) =
          (splitNewestRound (Nat.succ_pos m)).symm (⟨q.val % P₀, Nat.mod_lt _ hP₀⟩, d) := by
        ext; dsimp only [i]
        rw [splitNewestRound_symm_val, splitNewestRound_symm_val, hmod_P₁,
          four_mul_add_mod_four_mul _ _ _ hP₀ d.isLt]
      have hm := hmod i
      rw [hi_mod, hblk q d, hmod_P₁,
        four_mul_add_mod_four_mul _ _ _ hP₀ (symmPerm1 (ks q) d).isLt] at hm
      exact hm.symm
    let embed : Fin P₀ → Fin (2 ^ (2 * (m + 1))) := fun r ↦
      ⟨r.val, lt_of_lt_of_eq (by have := r.isLt; omega) hP₁.symm⟩
    have hembed_mod : ∀ r : Fin P₀, (embed r).val % P₀ = r.val := fun r ↦ Nat.mod_eq_of_lt r.isLt
    let τ'Fun : Fin P₀ → Fin P₀ := fun r ↦ ⟨(τ (embed r)).val % P₀, Nat.mod_lt _ hP₀⟩
    let ks' : Fin P₀ → Fin 8 := fun r ↦ ks (embed r)
    have hτ_blk : ∀ (r : Fin P₀) (d : Fin 4),
        (τ ((splitNewestRound (Nat.succ_pos m)).symm (r, d))).val =
          4 * (τ'Fun r).val + (symmPerm1 (ks' r) d).val := fun r d ↦ by
      simpa [hembed_mod, τ'Fun, ks'] using hrel (embed r) d
    have hτ'_inj : Function.Injective τ'Fun := fun r₁ r₂ hr ↦ by
      have hv := congrArg Fin.val hr; have h0 := hτ_blk r₁ 0
      let d := (symmPerm1 (ks' r₂)).symm (symmPerm1 (ks' r₁) 0)
      have hd : (symmPerm1 (ks' r₂) d).val = (symmPerm1 (ks' r₁) 0).val := by simp [d]
      have h2 := hτ_blk r₂ d
      have heq_τ : τ ((splitNewestRound (Nat.succ_pos m)).symm (r₁, 0)) =
          τ ((splitNewestRound (Nat.succ_pos m)).symm (r₂, d)) := Fin.ext (by omega)
      exact (Prod.mk.inj ((splitNewestRound (Nat.succ_pos m)).symm.injective (τ.injective heq_τ))).1
    let τ' : Equiv.Perm (Fin P₀) := Equiv.ofBijective τ'Fun
      (Finite.injective_iff_bijective.mp hτ'_inj)
    have hτ_mod : ∀ q : Fin (2 ^ (2 * (m + 1))),
        (τ q).val % P₀ = (τ' ⟨q.val % P₀, Nat.mod_lt _ hP₀⟩).val := fun q ↦ by
      have h1 := hrel q 0; have h2 := hτ_blk ⟨q.val % P₀, Nat.mod_lt _ hP₀⟩ 0
      change (τ q).val % P₀ = (τ'Fun ⟨q.val % P₀, Nat.mod_lt _ hP₀⟩).val
      have := (symmPerm1 (ks q) 0).isLt
      have := (symmPerm1 (ks' ⟨q.val % P₀, Nat.mod_lt _ hP₀⟩) 0).isLt; omega
    obtain ⟨k, hk_τ⟩ := ih τ τ' ks' hτ_blk hτ_mod
    have hks_const : ∀ q : Fin (2 ^ (2 * (m + 1))), ks q = k := fun q ↦ by
      have hperm_eq : ∀ d : Fin 4, symmPerm1Spec (ks q) d = symmPerm1Spec k d := fun d ↦ by
        rw [← symmPerm1_eq_spec, ← symmPerm1_eq_spec]
        let r : Fin P₀ := ⟨q.val % P₀, Nat.mod_lt _ hP₀⟩
        let idx := (splitNewestRound (Nat.succ_pos m)).symm (r, d)
        have h1 : (kronPerm (symmPerm1 k) (m + 1) idx).val =
            4 * ((kronPerm (symmPerm1 k) (m + 1) q).val % P₀) + (symmPerm1 (ks q) d).val := by
          simpa [hk_τ, idx, r] using hrel q d
        have h2 := (kronPerm_div_mod_four (symmPerm1 k) m idx).2
        have hidx_mod : (⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = d := by
          ext; dsimp only [idx]; rw [splitNewestRound_symm_val]; omega
        rw [hidx_mod] at h2
        ext; have := (symmPerm1 (ks q) d).isLt; have := (symmPerm1 k d).isLt; omega
      exact (by decide : ∀ a b : Fin 8,
        (∀ d : Fin 4, symmPerm1Spec a d = symmPerm1Spec b d) → a = b) (ks q) k hperm_eq
    refine ⟨k, Equiv.ext fun i ↦ Fin.ext ?_⟩
    have hpow2 := two_pow_two_mul_succ_eq (m + 1)
    let q : Fin (2 ^ (2 * (m + 1))) :=
      ⟨i.val / 4, Nat.div_lt_of_lt_mul (by linarith [lt_of_lt_of_eq i.isLt hpow2])⟩
    let d : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    have hi_eq : i = (splitNewestRound (Nat.succ_pos (m + 1))).symm (q, d) := by
      ext; rw [splitNewestRound_symm_val]; dsimp [q, d]; omega
    have hσ_i : (σ i).val = 4 * (kronPerm (symmPerm1 k) (m + 1) q).val + (symmPerm1 k d).val := by
      conv_lhs => rw [hi_eq]; rw [hblk q d, hk_τ, hks_const q]
    obtain ⟨hk_div, hk_mod⟩ := kronPerm_div_mod_four (symmPerm1 k) (m + 1) i
    change _ = (kronPerm (symmPerm1 k) (m + 1) q).val at hk_div
    change _ = (symmPerm1 k d).val at hk_mod; omega

/-- **Theorem 3.11 (`\label{st: symmetries for memory N}`, `main.tex:988-991`)**: for any $N \ge 1$,
the admissible permutation matrices are precisely $J_N^1, \dots, J_N^8$. -/
theorem isPermutationMatrix_and_isAdmissible_iff {N : ℕ} (hN : 1 ≤ N)
    (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    (Matrix.IsPermutationMatrix O ∧ IsAdmissibleMatrix N O) ↔
      ∃ k : Fin 8, O = symmMatrix N k := by
  constructor
  · rintro ⟨⟨σ, rfl⟩, hadm⟩
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    obtain ⟨τ, ks, hblk, hmod⟩ := admissible_perm_blocks_and_mod (Nat.succ_pos m) hadm
    obtain ⟨k, rfl⟩ := eq_kronPerm_of_blocks_and_mod m σ τ ks hblk hmod
    exact ⟨k, (symmMatrix_eq_permMatrix (m + 1) k).symm⟩
  · rintro ⟨k, rfl⟩; exact ⟨isPermutationMatrix_symmMatrix N k, isAdmissibleMatrix_symmMatrix hN k⟩

/-- Full orthogonal classification for $N \ge 1$: an orthogonal matrix $O \in O(2^{2N})$ is
admissible if and only if $O = \pm J_N^{k+1}$ for some `k : Fin 8`. -/
theorem orthogonal_and_isAdmissible_iff {N : ℕ} (hN : 1 ≤ N)
    (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    (O ∈ Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ ∧ IsAdmissibleMatrix N O) ↔
      ∃ k : Fin 8, O = symmMatrix N k ∨ O = -symmMatrix N k := by
  constructor
  · rintro ⟨hO, hadm⟩
    rcases isPermutationMatrix_or_neg_of_isAdmissible hN hO hadm with hpos | hneg
    · obtain ⟨k, rfl⟩ := (isPermutationMatrix_and_isAdmissible_iff hN O).mp ⟨hpos, hadm⟩
      exact ⟨k, Or.inl rfl⟩
    · have hadm_neg : IsAdmissibleMatrix N (-O) := isAdmissibleMatrix_iff.mpr fun p hp q hq ↦ by
        simpa using isAdmissibleMatrix_iff.mp hadm p hp q hq
      obtain ⟨k, hk⟩ := (isPermutationMatrix_and_isAdmissible_iff hN (-O)).mp ⟨hneg, hadm_neg⟩
      exact ⟨k, Or.inr (neg_eq_iff_eq_neg.mp hk)⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨symmMatrix_mem_orthogonalGroup N k, isAdmissibleMatrix_symmMatrix hN k⟩
    · refine ⟨?_, isAdmissibleMatrix_iff.mpr fun p hp q hq ↦ by
        simpa using isAdmissibleMatrix_iff.mp (isAdmissibleMatrix_symmMatrix hN k) p hp q hq⟩
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose] using symmMatrix_mul_transpose N k

/-- For orthogonal $O \in O(2^{2N})$ and $N \ge 1$, structural admissibility `IsAdmissibleMatrix`
and full game-symmetry `IsGameSymmetryMatrix` (`eq: admissible`) are equivalent. -/
theorem isAdmissibleMatrix_iff_isGameSymmetryMatrix_of_orthogonal {N : ℕ} (hN : 1 ≤ N)
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ) :
    IsAdmissibleMatrix N O ↔ IsGameSymmetryMatrix N O := by
  refine ⟨fun hadm ↦ ?_, IsGameSymmetryMatrix.isAdmissibleMatrix⟩
  obtain ⟨k, rfl | rfl⟩ := (orthogonal_and_isAdmissible_iff hN O).mp ⟨hO, hadm⟩
  · exact isGameSymmetryMatrix_symmMatrix hN k
  · exact isGameSymmetryMatrix_iff.mpr fun p hp q hq ↦ by
      simpa using isGameSymmetryMatrix_iff.mp (isGameSymmetryMatrix_symmMatrix hN k) p hp q hq

/-- **Lemma 3.14 (`\label{st: symmetries memory 2}`, `main.tex:1068-1071`)**: memory-2
classification of admissible permutation matrices. -/
theorem isPermutationMatrix_and_isAdmissible_two_iff
    (O : Matrix (Fin (2 ^ (2 * 2))) (Fin (2 ^ (2 * 2))) ℝ) :
    (Matrix.IsPermutationMatrix O ∧ IsAdmissibleMatrix 2 O) ↔ ∃ k : Fin 8, O = symmMatrix 2 k :=
  isPermutationMatrix_and_isAdmissible_iff (by decide) O

/-- **Example 3.15 (`main.tex:1073-1198`)**: an admissible $16 \times 16$ permutation matrix whose
upper-left $4 \times 4$ block equals $J_1^2$ (`symmMatrix1 1`) equals $J_2^2$
(`playerSwapMatrix 2`). -/
theorem admissible_two_eq_playerSwap_of_topLeft_block
    {O : Matrix (Fin (2 ^ (2 * 2))) (Fin (2 ^ (2 * 2))) ℝ}
    (hperm : Matrix.IsPermutationMatrix O) (hadm : IsAdmissibleMatrix 2 O)
    (htop : ∀ r c : Fin 4,
      O ((splitOldestRound 1).symm (0, r)) ((splitOldestRound 1).symm (0, c)) =
        symmMatrix1 1 r c) :
    O = playerSwapMatrix 2 := by
  obtain ⟨k, rfl⟩ := (isPermutationMatrix_and_isAdmissible_two_iff O).mp ⟨hperm, hadm⟩
  have h12 := htop 1 2
  rw [symmMatrix_succ_block, symmMatrix_one_eq_symmMatrix1] at h12
  simp only [symmMatrix1_apply, symmPerm1_eq_spec] at h12
  have hk1 : k = 1 := by
    fin_cases k <;> first | rfl | (exfalso; simp [symmPerm1Spec] at h12)
  subst hk1; rfl

/-- **Lemma 3.17 (`\label{st: O n consists of blocks}`, `main.tex:1213-1228`, Fig. 3.1)**: for
$N \ge 2$, dividing any admissible permutation matrix $O$ into sixteen $2^{2(N-1)} \times
2^{2(N-1)}$ blocks via `prependOldestRound` yields a unique permutation block in each of the four
block-rows and four block-columns (`d₂ = π d₁`) and zero blocks elsewhere. -/
theorem admissible_sixteen_blocks {N : ℕ} (hN : 2 ≤ N)
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ}
    (hperm : Matrix.IsPermutationMatrix O) (hadm : IsAdmissibleMatrix N O) :
    ∃ π : Equiv.Perm (Fin 4), ∀ d₁ d₂ : Fin 4,
      (d₂ = π d₁ →
        Matrix.IsPermutationMatrix
          (Matrix.of fun r₁ r₂ : Fin (2 ^ (2 * (N - 1))) ↦
            O (prependOldestRound (by omega) d₁ r₁) (prependOldestRound (by omega) d₂ r₂))) ∧
      (d₂ ≠ π d₁ →
        (Matrix.of fun r₁ r₂ : Fin (2 ^ (2 * (N - 1))) ↦
          O (prependOldestRound (by omega) d₁ r₁) (prependOldestRound (by omega) d₂ r₂)) = 0) := by
  obtain ⟨k, rfl⟩ := (isPermutationMatrix_and_isAdmissible_iff (by omega) O).mp ⟨hperm, hadm⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hp : ∀ (h : 1 ≤ m + 1) d (r : Fin (2 ^ (2 * m))),
      prependOldestRound h d r = (splitOldestRound m).symm (d, r) := fun _ d r ↦ Fin.ext (by simp)
  refine ⟨symmPerm1 k, fun d₁ d₂ ↦ ⟨fun hd ↦ ?_, fun hne ↦ ?_⟩⟩
  · subst hd
    change Matrix.IsPermutationMatrix (Matrix.of fun r₁ r₂ : Fin (2 ^ (2 * m)) ↦
      symmMatrix (m + 1) k (prependOldestRound (by omega) d₁ r₁)
        (prependOldestRound (by omega) (symmPerm1 k d₁) r₂))
    have hblk : (Matrix.of fun r₁ r₂ : Fin (2 ^ (2 * m)) ↦
        symmMatrix (m + 1) k (prependOldestRound (by omega) d₁ r₁)
          (prependOldestRound (by omega) (symmPerm1 k d₁) r₂)) = symmMatrix m k := by
      ext r₁ r₂; simp only [Matrix.of_apply, hp, symmMatrix_succ_block, symmMatrix1_apply]; simp
    rw [hblk]; exact isPermutationMatrix_symmMatrix m k
  · ext r₁ r₂
    simp only [Matrix.of_apply, Matrix.zero_apply, hp, symmMatrix_succ_block, symmMatrix1_apply]
    simp [Ne.symm hne]

end Papers.arxiv_2411_09535
