module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Yige Hong, Mor
   Harchol-Balter, "Analysis of Markovian Arrivals and Service with Applications to Intermittent
   Overload", arXiv:2405.04102 (v1), https://arxiv.org/abs/2405.04102. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04102.DriftAlgebra
public import Papers.arxiv_2405_04102.MamsIrreducibility

/-!
# Stationary Distribution, Mean Queue Length, and Heavy-Traffic Limit for General MAMS Queues

Steady-state existence, uniqueness, polynomial integrability (`lem:polynomial-finite-expectation`,
`lem:drift-lemma-mams`), product phase marginal $(Y_A, Y_C) \sim \pi_A \otimes \pi_C$, unused
service (`lem:unused`, `app:unused`), expected drift terms (`lem:arrival-expectation`,
`lem:completion-expect`), exact mean queue length (`thm:e-q-exact-mams`), bounds
(`cor:e-q-bounds-mams`), heavy-traffic limit (`cor:heavy-traffic-e-q-mams`), and the $3 \times 3$
cyclic benchmark (`fig:bounds-rho-mams`) for `MamsQueue` (`arXiv:2405.04102v1`).
All declarations hold under standard Lean axioms. Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2405_04102

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

section MamsResults

variable {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [DecidableEq C] [Nonempty C] (M : MamsQueue A C)

/-! ### 1. Stationary distribution existence, uniqueness, and strict positivity -/

/-- Existence and uniqueness of the steady-state distribution of `M.jumpKernel`. -/
theorem MamsQueue.existsUnique_stationary :
    ∃! π : ℕ × A × C → ℝ, IsCountableJumpStationary M.jumpKernel π := by
  have hW_fin : ∀ R : ℝ, {s : ℕ × A × C | (s.1 : ℝ) ≤ R}.Finite := fun R ↦
    (Finset.range (Nat.floor (max R 0) + 1) ×ˢ (Finset.univ : Finset (A × C))).finite_toSet.subset
      fun s hs ↦ Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
        have := (Nat.le_floor_iff (le_max_right R 0)).mpr (le_trans hs (le_max_left R 0)); omega),
        Finset.mem_univ _⟩)
  obtain ⟨K, hK⟩ := M.exists_gen_testFunc_drift_bound
  exact existsUnique_isCountableJumpStationary_of_lyapunov_of_irreducible (C := K)
    M.isBoundedJumpKernel_jumpKernel M.finite_jumpKernel_out M.finite_jumpKernel_in
    (fun s ↦ Nat.cast_nonneg s.1) hW_fin M.testFunc_bddBelow
    (mul_pos zero_lt_two M.compRate_sub_arrRate_pos)
    (fun s ↦ M.gen_def M.testFunc s ▸ by linarith [hK s]) M.jumpKernel_irreducible

/-- Unique stationary probability distribution $\pi$ of the 3D MAMS process. -/
noncomputable def MamsQueue.stationary : ℕ × A × C → ℝ :=
  Classical.choose M.existsUnique_stationary.exists

/-- Global-balance stationarity of `MamsQueue.stationary` for `MamsQueue.jumpKernel`. -/
theorem MamsQueue.isCountableJumpStationary_stationary :
    IsCountableJumpStationary M.jumpKernel M.stationary :=
  Classical.choose_spec M.existsUnique_stationary.exists

/-- Uniqueness: every stationary distribution of `MamsQueue.jumpKernel` equals `M.stationary`. -/
theorem MamsQueue.eq_stationary {π : ℕ × A × C → ℝ}
    (hπ : IsCountableJumpStationary M.jumpKernel π) : π = M.stationary :=
  M.existsUnique_stationary.unique hπ M.isCountableJumpStationary_stationary

/-- Nonnegativity $\pi(s) \ge 0$ of every stationary probability weight. -/
theorem MamsQueue.stationary_nonneg (s : ℕ × A × C) : 0 ≤ M.stationary s :=
  M.isCountableJumpStationary_stationary.nonneg s

/-- Strict positivity $\pi(s) > 0$ at every state $s \in \mathbb{N} \times A \times C$. -/
theorem MamsQueue.stationary_pos (s : ℕ × A × C) : 0 < M.stationary s :=
  M.isCountableJumpStationary_stationary.pos_of_irreducible
    M.isBoundedJumpKernel_jumpKernel M.jumpKernel_irreducible s

/-- Summability of `MamsQueue.stationary` over $\mathbb{N} \times A \times C$. -/
theorem MamsQueue.summable_stationary : Summable M.stationary :=
  M.isCountableJumpStationary_stationary.summable

/-- Total probability mass $\sum_s \pi(s) = 1$ for `MamsQueue.stationary`. -/
theorem MamsQueue.tsum_stationary : ∑' s, M.stationary s = 1 :=
  M.isCountableJumpStationary_stationary.tsum_eq_one

/-- Pointwise upper bound $\pi(s) \le 1$ for `MamsQueue.stationary`. -/
theorem MamsQueue.stationary_le_one (s : ℕ × A × C) : M.stationary s ≤ 1 :=
  M.isCountableJumpStationary_stationary.le_one s

/-! ### 2. Polynomial integrability and stationary drift identity -/

/-- Polynomial integrability (`lem:polynomial-finite-expectation`): every observable $f$ bounded
polynomially in $q$ is stationary integrable. -/
theorem MamsQueue.summable_stationary_mul_poly {f : ℕ × A × C → ℝ} {C₀ : ℝ} {k : ℕ}
    (hC₀ : 0 ≤ C₀) (hf : ∀ s, |f s| ≤ C₀ * (1 + (s.1 : ℝ) ^ k)) :
    Summable (fun s ↦ M.stationary s * |f s|) := by
  have hRk1 : 1 ≤ (1 + 2 * M.relMaxAbs) ^ k := one_le_pow₀ (by linarith [M.relMaxAbs_nonneg])
  have hC₁ : 0 ≤ 2 * C₀ * (1 + 2 * M.relMaxAbs) ^ k :=
    mul_nonneg (mul_nonneg zero_le_two hC₀) (zero_le_one.trans hRk1)
  refine summable_mul_abs_of_poly_bound_lyapunov (k := k) M.isBoundedJumpKernel_jumpKernel
    M.isCountableJumpStationary_stationary M.lyapunovFunc_nonneg
    M.one_add_four_mul_relMaxAbs_pos M.compRate_sub_arrRate_pos M.one_add_four_mul_relMaxAbs_pos
    (fun s hs ↦ M.gen_def M.lyapunovFunc s ▸ M.gen_lyapunovFunc_le hs)
    (fun _ _ hpos ↦ M.abs_lyapunovFunc_sub_le hpos) hC₁ fun s ↦ ?_
  have h1 : (1 : ℝ) ≤ (1 + 2 * M.relMaxAbs) ^ k * (1 + M.lyapunovFunc s ^ k) := by
    nlinarith [pow_nonneg (M.lyapunovFunc_nonneg s) k]
  have hq := M.queue_pow_le_mul_one_add_lyapunovFunc_pow k s
  exact (hf s).trans ((mul_le_mul_of_nonneg_left (show 1 + (s.1 : ℝ) ^ k ≤
    2 * ((1 + 2 * M.relMaxAbs) ^ k * (1 + M.lyapunovFunc s ^ k)) from by linarith)
    hC₀).trans_eq (by ring))

/-- Stationary first moment summability $\sum_s \pi(s) q < \infty$. -/
theorem MamsQueue.summable_stationary_mul_id :
    Summable (fun s : ℕ × A × C ↦ M.stationary s * (s.1 : ℝ)) :=
  (M.summable_stationary_mul_poly (f := fun s ↦ (s.1 : ℝ)) (C₀ := 1) (k := 1) zero_le_one
    fun s ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _), pow_one, one_mul]; linarith).congr
    fun s ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _)]

/-- Stationary integrability of the quadratic MAMS test function `M.testFunc`. -/
theorem MamsQueue.summable_stationary_mul_testFunc :
    Summable (fun s ↦ M.stationary s * |M.testFunc s|) := by
  refine M.summable_stationary_mul_poly (C₀ := 1 + 4 * M.relMaxAbs) (k := 2)
    M.one_add_four_mul_relMaxAbs_pos.le fun ⟨q, iA, iC⟩ ↦ ?_
  rw [M.testFunc_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
  have hA := abs_le.mp (M.abs_relArrival_le_relMaxAbs iA)
  have hC := abs_le.mp (M.abs_relCompletion_le_relMaxAbs iC)
  have hlin : |(q : ℝ) + 2 * M.relArrival iA - 2 * M.relCompletion iC| ≤
      (q : ℝ) + 4 * M.relMaxAbs := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq_le : (q : ℝ) ≤ 1 + (q : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
  exact (mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg q)).trans
    (by nlinarith [M.relMaxAbs_nonneg, Nat.cast_nonneg (α := ℝ) q])

/-- Stationary integrability of every uniformly bounded observable $f$. -/
theorem MamsQueue.summable_stationary_mul_of_bdd {f : ℕ × A × C → ℝ} {B : ℝ}
    (hf : ∀ s, |f s| ≤ B) : Summable (fun s ↦ M.stationary s * |f s|) :=
  Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (M.stationary_nonneg s) (abs_nonneg _))
    (fun s ↦ mul_le_mul_of_nonneg_left (hf s) (M.stationary_nonneg s))
    (M.summable_stationary.mul_right B)

/-- Stationary drift identity (`lem:drift-lemma-mams`): $\mathbb{E}[G \circ f] = 0$. -/
theorem MamsQueue.expected_gen_eq_zero {f : ℕ × A × C → ℝ}
    (hf : Summable (fun s ↦ M.stationary s * |f s|)) : ∑' s, M.stationary s * M.gen f s = 0 := by
  simp_rw [M.gen_def]; exact tsum_mul_countableJumpGen_eq_zero M.isBoundedJumpKernel_jumpKernel
    M.isCountableJumpStationary_stationary hf

/-- Stationary summability of $\pi(s) (G \circ f)(s)$ for every $\pi$-integrable observable. -/
theorem MamsQueue.summable_stationary_mul_gen {f : ℕ × A × C → ℝ}
    (hf : Summable (fun s ↦ M.stationary s * |f s|)) :
    Summable (fun s ↦ M.stationary s * M.gen f s) := by
  simp_rw [M.gen_def]; exact summable_mul_countableJumpGen M.isBoundedJumpKernel_jumpKernel
    M.isCountableJumpStationary_stationary hf

/-- Stationary drift identity specialized to polynomially bounded test functions. -/
theorem MamsQueue.expected_gen_eq_zero_of_poly {f : ℕ × A × C → ℝ} {C₀ : ℝ} {k : ℕ}
    (hC₀ : 0 ≤ C₀) (hf : ∀ s, |f s| ≤ C₀ * (1 + (s.1 : ℝ) ^ k)) :
    ∑' s, M.stationary s * M.gen f s = 0 :=
  M.expected_gen_eq_zero (M.summable_stationary_mul_poly hC₀ hf)

/-- Zero stationary drift $\mathbb{E}[G \circ f_{\Delta_A, \Delta_C}(Q, Y_A, Y_C)] = 0$. -/
theorem MamsQueue.expected_gen_testFunc_eq_zero :
    ∑' s, M.stationary s * M.gen M.testFunc s = 0 :=
  M.expected_gen_eq_zero M.summable_stationary_mul_testFunc

/-! ### 3. Joint product marginal $(Y_A, Y_C)$ under `M.stationary` -/

private def jointPhaseGen : Matrix (A × C) (A × C) ℝ := Matrix.of fun p₁ p₂ ↦
  if p₁ = p₂ then M.arr.stateGen p₁.1 p₁.1 + M.comp.stateGen p₁.2 p₁.2
  else if p₁.2 = p₂.2 then M.arr.stateGen p₁.1 p₂.1
  else if p₁.1 = p₂.1 then M.comp.stateGen p₁.2 p₂.2 else 0

private lemma jointPhaseGen_apply_eq (p₁ p₂ : A × C) : jointPhaseGen M p₁ p₂ =
    (if p₁.2 = p₂.2 then M.arr.stateGen p₁.1 p₂.1 else 0) +
    (if p₁.1 = p₂.1 then M.comp.stateGen p₁.2 p₂.2 else 0) := by
  dsimp only [jointPhaseGen, Matrix.of_apply]
  rcases p₁ with ⟨iA, iC⟩; rcases p₂ with ⟨jA, jC⟩
  by_cases hA : iA = jA <;> by_cases hC : iC = jC <;> simp [Prod.ext_iff, hA, hC]

private lemma isIrreducibleGenerator_jointPhaseGen : (jointPhaseGen M).IsIrreducibleGenerator := by
  have hA := M.arr.stateGen_def ▸ M.arr.irreducible.isMarkovGenerator
  have hC := M.comp.stateGen_def ▸ M.comp.irreducible.isMarkovGenerator
  refine ⟨Matrix.isMarkovGenerator_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun p₁ p₂ hp ↦ ?_,
    fun p₁ ↦ ?_⟩, fun ⟨iA, iC⟩ ⟨jA, jC⟩ ↦ ?_⟩
  · rw [jointPhaseGen_apply_eq]; refine add_nonneg ?_ ?_
    · split_ifs with h2 <;> [exact hA.offDiag fun h1 ↦ hp (Prod.ext h1 h2); exact le_rfl]
    · split_ifs with h1 <;> [exact hC.offDiag fun h2 ↦ hp (Prod.ext h1 h2); exact le_rfl]
  · simp [jointPhaseGen_apply_eq, Finset.sum_add_distrib, Fintype.sum_prod_type,
      hA.row_sum, hC.row_sum]
  · exact ((M.arr.irreducible.reachable iA jA).lift (·, iC) fun _ _ h ↦
      ⟨mt (congrArg Prod.fst) h.1, by
        simpa [jointPhaseGen_apply_eq, h.1, M.arr.stateGen_def] using h.2⟩).trans
      ((M.comp.irreducible.reachable iC jC).lift (jA, ·) fun _ _ h ↦
        ⟨mt (congrArg Prod.snd) h.1, by
          simpa [jointPhaseGen_apply_eq, h.1, M.comp.stateGen_def] using h.2⟩)

private lemma sum_pairRate_mul_sub {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (E : MarkovEventChain S) (h : S → ℝ) (i : S) :
    ∑ j : S, E.pairRate i j * (h j - h i) = (E.stateGen *ᵥ h) i := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, mul_zero, zero_add,
    E.stateGen_def, phaseRateMatrix_diag, neg_mul, Finset.sum_mul, ← sub_eq_neg_add,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [phaseRateMatrix_offDiag E.rate (Finset.ne_of_mem_erase hx).symm, E.pairRate_apply]; ring

private lemma gen_phaseOnly_eq (g : A × C → ℝ) (q : ℕ) (iA : A) (iC : C) :
    M.gen (fun s ↦ g s.2) (q, iA, iC) = (jointPhaseGen M *ᵥ g) (iA, iC) := by
  rw [M.gen_eq]
  simp_rw [← Finset.sum_mul, Fin.sum_univ_two, ← M.arr.pairRate_apply, ← M.comp.pairRate_apply]
  rw [sum_pairRate_mul_sub M.arr (fun jA ↦ g (jA, iC)) iA,
    sum_pairRate_mul_sub M.comp (fun jC ↦ g (iA, jC)) iC]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, jointPhaseGen_apply_eq, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun jA _ ↦ by simp
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun jC _ ↦ by simp

/-- Joint stationary phase marginal $\pi_{A,C}(i_A, i_C) = \sum_{q=0}^\infty \pi(q, i_A, i_C)$. -/
noncomputable def MamsQueue.phaseMarginal (p : A × C) : ℝ := ∑' q : ℕ, M.stationary (q, p)

/-- Definitional expansion of `MamsQueue.phaseMarginal`. -/
theorem MamsQueue.phaseMarginal_def (p : A × C) :
    M.phaseMarginal p = ∑' q : ℕ, M.stationary (q, p) := by rfl

private lemma summable_stationary_mul_phaseFun (h : A × C → ℝ) :
    Summable (fun s : ℕ × A × C ↦ M.stationary s * h s.2) :=
  (M.summable_stationary_mul_of_bdd
    (B := Finset.univ.sup' Finset.univ_nonempty (fun p : A × C ↦ |h p|))
    fun s ↦ Finset.le_sup' (fun p : A × C ↦ |h p|) (Finset.mem_univ s.2)).of_norm_bounded
    fun s ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.stationary_nonneg s)]

/-- Reduction of phase-only stationary expectations on $\mathbb{N} \times A \times C$. -/
theorem MamsQueue.tsum_stationary_mul_phase (g : A × C → ℝ) :
    ∑' s : ℕ × A × C, M.stationary s * g s.2 = ∑ p : A × C, M.phaseMarginal p * g p := by
  have hswap : Summable (fun u : (A × C) × ℕ ↦ M.stationary (u.2, u.1) * g u.1) :=
    (Equiv.prodComm (A × C) ℕ).summable_iff.mpr (summable_stationary_mul_phaseFun M g)
  have hrow : ∀ p : A × C, Summable (fun q : ℕ ↦ M.stationary (q, p) * g p) := fun p ↦
    (M.summable_stationary.comp_injective
      (fun _ _ h ↦ congr_arg Prod.fst h : Function.Injective (·, p))).mul_right (g p)
  have heq : ∑' s : ℕ × A × C, M.stationary s * g s.2 =
      ∑' u : (A × C) × ℕ, M.stationary (u.2, u.1) * g u.1 :=
    ((Equiv.prodComm (A × C) ℕ).tsum_eq fun s : ℕ × A × C ↦ M.stationary s * g s.2).symm
  rw [heq, hswap.tsum_prod' hrow, tsum_fintype]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp only; rw [tsum_mul_right, M.phaseMarginal_def]

/-- `MamsQueue.phaseMarginal` is a probability distribution on $A \times C$. -/
theorem MamsQueue.isProbDist_phaseMarginal : IsProbDist M.phaseMarginal :=
  isProbDist_iff.mpr ⟨fun p ↦ tsum_nonneg fun q ↦ M.stationary_nonneg (q, p), by
    simpa [M.tsum_stationary] using (M.tsum_stationary_mul_phase fun _ ↦ (1 : ℝ)).symm⟩

/-- Product-form phase marginal (`phaseMarginal`): $(Y_A, Y_C) \sim \pi_A \otimes \pi_C$. -/
theorem MamsQueue.phaseMarginal_eq (iA : A) (iC : C) :
    M.phaseMarginal (iA, iC) = M.arr.stationary iA * M.comp.stationary iC := by
  let hIrr := isIrreducibleGenerator_jointPhaseGen M
  have hstat_marg : M.phaseMarginal ᵥ* jointPhaseGen M = 0 := by
    ext p'; rw [Pi.zero_apply, Matrix.vecMul, dotProduct, ← M.tsum_stationary_mul_phase]
    have hg : ∀ s : ℕ × A × C, M.gen (fun u ↦ if u.2 = p' then 1 else 0) s =
        jointPhaseGen M s.2 p' := fun ⟨q, jA, jC⟩ ↦ by
      rw [gen_phaseOnly_eq M (fun p ↦ if p = p' then 1 else 0)]; simp [Matrix.mulVec, dotProduct]
    simp_rw [← hg]; exact M.expected_gen_eq_zero
      (M.summable_stationary_mul_of_bdd (B := 1) fun _ ↦ by split_ifs <;> norm_num)
  let prodDist : A × C → ℝ := fun p ↦ M.arr.stationary p.1 * M.comp.stationary p.2
  have hprob_prod : IsProbDist prodDist := isProbDist_iff.mpr
    ⟨fun p ↦ mul_nonneg (M.arr.stationary_nonneg p.1) (M.comp.stationary_nonneg p.2), by
      rw [Fintype.sum_prod_type]; simp_rw [prodDist, ← Finset.sum_mul_sum,
        M.arr.sum_stationary, M.comp.sum_stationary, mul_one]⟩
  have hstat_prod : prodDist ᵥ* jointPhaseGen M = 0 := by
    ext ⟨jA, jC⟩; rw [Pi.zero_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
    simp_rw [prodDist, jointPhaseGen_apply_eq, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x y ↦
      if x = jA then M.arr.stationary x * M.comp.stationary y * M.comp.stateGen y jC else 0)]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_right_comm (M.arr.stationary _) (M.comp.stationary jC), ← Finset.sum_mul,
      mul_assoc (M.arr.stationary jA), ← Finset.mul_sum]
    change (M.arr.stationary ᵥ* M.arr.stateGen) jA * M.comp.stationary jC +
      M.arr.stationary jA * (M.comp.stationary ᵥ* M.comp.stateGen) jC = 0
    rw [M.arr.stationary_vecMul_stateGen, M.comp.stationary_vecMul_stateGen]; simp
  exact congr_fun ((hIrr.eq_ctmcStationary M.isProbDist_phaseMarginal hstat_marg).trans
    (hIrr.eq_ctmcStationary hprob_prod hstat_prod).symm) (iA, iC)

/-- Steady-state expectation of $g(Y_A, Y_C)$ decomposes under $\pi_A \otimes \pi_C$. -/
theorem MamsQueue.expected_phase_eq (g : A × C → ℝ) :
    ∑' s : ℕ × A × C, M.stationary s * g s.2 =
      ∑ iA : A, ∑ iC : C, M.arr.stationary iA * M.comp.stationary iC * g (iA, iC) := by
  rw [M.tsum_stationary_mul_phase g, Fintype.sum_prod_type]; simp_rw [M.phaseMarginal_eq]

/-- Steady-state expectation of any arrival-phase observable $g(Y_A)$. -/
theorem MamsQueue.expected_arrPhase_eq (g : A → ℝ) :
    ∑' s : ℕ × A × C, M.stationary s * g s.2.1 = ∑ iA : A, M.arr.stationary iA * g iA := by
  rw [M.expected_phase_eq (fun p ↦ g p.1)]
  simp_rw [mul_right_comm (M.arr.stationary _) (M.comp.stationary _) (g _),
    ← Finset.mul_sum, M.comp.sum_stationary, mul_one]

/-- Steady-state expectation of any completion-phase observable $g(Y_C)$. -/
theorem MamsQueue.expected_compPhase_eq (g : C → ℝ) :
    ∑' s : ℕ × A × C, M.stationary s * g s.2.2 = ∑ iC : C, M.comp.stationary iC * g iC := by
  rw [M.expected_phase_eq (fun p ↦ g p.2), Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.sum_mul, M.arr.sum_stationary, one_mul]

/-- Steady-state independence factorization $\mathbb{E}[g_A(Y_A) g_C(Y_C)]$. -/
theorem MamsQueue.expected_phase_mul_eq (gA : A → ℝ) (gC : C → ℝ) :
    ∑' s : ℕ × A × C, M.stationary s * (gA s.2.1 * gC s.2.2) =
      (∑ iA : A, M.arr.stationary iA * gA iA) * (∑ iC : C, M.comp.stationary iC * gC iC) := by
  rw [M.expected_phase_eq (fun p ↦ gA p.1 * gC p.2)]
  simp_rw [mul_mul_mul_comm, Finset.sum_mul_sum]

/-! ### 4. Unused service rate (`lem:unused`) and expectations (`app:unused`) -/

private lemma summable_stationary_zero_mul {h : A × C → ℝ} :
    Summable (fun s : ℕ × A × C ↦ M.stationary s * (if s.1 = 0 then h s.2 else 0)) :=
  (summable_stationary_mul_phaseFun M (fun p ↦ |h p|)).of_norm_bounded fun s ↦ by
    split_ifs <;> simp [abs_of_nonneg, M.stationary_nonneg, mul_nonneg]

/-- Unused service (`lem:unused`): $\mathbb{E}[\mu_{Y_C}\mathbf{1}\{Q = 0\}] = \mu - \lambda$. -/
theorem MamsQueue.unused_service_rate_eq :
    ∑' s : ℕ × A × C, M.stationary s * (if s.1 = 0 then M.comp.instRate s.2.2 else 0) =
      M.compRate - M.arrRate := by
  have hzero := M.expected_gen_eq_zero
    (M.summable_stationary_mul_id.congr fun s ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _)])
  have hgen : ∀ s : ℕ × A × C, M.gen (fun u ↦ (u.1 : ℝ)) s =
      M.arr.instRate s.2.1 - M.comp.instRate s.2.2 +
        (if s.1 = 0 then M.comp.instRate s.2.2 else 0) := fun ⟨q, iA, iC⟩ ↦ by
    rw [M.gen_eq, M.arr.instRate_def, M.comp.instRate_def]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, add_zero, sub_self,
      mul_zero, zero_add, Nat.cast_one, postCompQueue_cast_eq]
    by_cases hq : q = 0
    · subst hq; simp
    · simp [hq, unusedService_zero_left, unusedService_one_of_pos (Nat.pos_of_ne_zero hq),
        Finset.sum_neg_distrib]; ring
  have hA := summable_stationary_mul_phaseFun M (fun p ↦ M.arr.instRate p.1)
  have hC := summable_stationary_mul_phaseFun M (fun p ↦ M.comp.instRate p.2)
  have hsplit : (fun s : ℕ × A × C ↦ M.stationary s * M.gen (fun u ↦ (u.1 : ℝ)) s) = fun s ↦
      (M.stationary s * M.arr.instRate s.2.1 - M.stationary s * M.comp.instRate s.2.2) +
        M.stationary s * (if s.1 = 0 then M.comp.instRate s.2.2 else 0) :=
    funext fun s ↦ by rw [hgen]; ring
  have hU := summable_stationary_zero_mul M (h := fun p ↦ M.comp.instRate p.2)
  rw [hsplit, (hA.sub hC).tsum_add hU, hA.tsum_sub hC, M.expected_arrPhase_eq,
    M.expected_compPhase_eq, ← M.arr.avgRate_eq_sum, ← M.comp.avgRate_eq_sum,
    ← M.arrRate_def, ← M.compRate_def] at hzero
  linarith

/-- Unused-service expectation $\mathbb{E}_U[f(Q, Y_A, Y_C)]$ (`app:unused`). -/
noncomputable def MamsQueue.unusedServiceExpect (f : ℕ × A × C → ℝ) : ℝ :=
  (∑' s : ℕ × A × C, M.stationary s * (if s.1 = 0 then M.comp.instRate s.2.2 * f s else 0)) /
    (M.compRate - M.arrRate)

/-- Definitional expansion of `MamsQueue.unusedServiceExpect`. -/
theorem MamsQueue.unusedServiceExpect_def (f : ℕ × A × C → ℝ) : M.unusedServiceExpect f =
    (∑' s : ℕ × A × C, M.stationary s * (if s.1 = 0 then M.comp.instRate s.2.2 * f s else 0)) /
      (M.compRate - M.arrRate) := by rfl

/-- Unused-service completion-state expectation $\mathbb{E}_U[g(Y_C^{\mathrm{comp}})]$. -/
noncomputable def MamsQueue.unusedServiceCompExpect (g : C → ℝ) : ℝ :=
  (∑' s : ℕ × A × C, M.stationary s *
    (if s.1 = 0 then ∑ jC : C, M.comp.rate s.2.2 jC 1 * g jC else 0)) / (M.compRate - M.arrRate)

/-- Definitional expansion of `MamsQueue.unusedServiceCompExpect`. -/
theorem MamsQueue.unusedServiceCompExpect_def (g : C → ℝ) : M.unusedServiceCompExpect g =
    (∑' s : ℕ × A × C, M.stationary s *
      (if s.1 = 0 then ∑ jC : C, M.comp.rate s.2.2 jC 1 * g jC else 0)) /
      (M.compRate - M.arrRate) := by rfl

/-- Guarded denominator link (`appendix_lemmas.tex:20-21`). -/
theorem MamsQueue.sum_rate_one_mul_eq_ite (iC : C) (g : C → ℝ) :
    ∑ jC : C, M.comp.rate iC jC 1 * g jC = if M.comp.instRate iC = 0 then 0
      else M.comp.instRate iC * ∑ jC : C, (M.comp.rate iC jC 1 / M.comp.instRate iC) * g jC := by
  by_cases h0 : M.comp.instRate iC = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun jC _ ↦ M.comp.rate_nonneg iC jC 1).mp
      (M.comp.instRate_def iC ▸ h0)
    exact Finset.sum_eq_zero fun jC hj ↦ by rw [hall jC hj, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun jC _ ↦ by field_simp [h0]

/-- Equivalence of `unusedServiceCompExpect` and `unusedServiceExpect`. -/
theorem MamsQueue.unusedServiceCompExpect_eq_unusedServiceExpect (g : C → ℝ) :
    M.unusedServiceCompExpect g = M.unusedServiceExpect
      (fun s ↦ ∑ jC : C, (M.comp.rate s.2.2 jC 1 / M.comp.instRate s.2.2) * g jC) := by
  rw [M.unusedServiceCompExpect_def, M.unusedServiceExpect_def]; congr 1; congr 1; ext s
  by_cases hq : s.1 = 0
  · simp only [hq, ↓reduceIte]; rw [M.sum_rate_one_mul_eq_ite s.2.2 g]
    split_ifs with h0 <;> simp [h0]
  · simp [hq]

private lemma unused_div_mem_Icc {f : A × C → ℝ} {lo hi : ℝ}
    (hlo : ∀ p : A × C, lo * M.comp.instRate p.2 ≤ f p)
    (hhi : ∀ p : A × C, f p ≤ hi * M.comp.instRate p.2) :
    (∑' s : ℕ × A × C, M.stationary s * (if s.1 = 0 then f s.2 else 0)) /
      (M.compRate - M.arrRate) ∈ Set.Icc lo hi := by
  have hs0 := summable_stationary_zero_mul M (h := fun p ↦ M.comp.instRate p.2)
  have hsf := summable_stationary_zero_mul M (h := f)
  rw [Set.mem_Icc, le_div_iff₀ M.compRate_sub_arrRate_pos, div_le_iff₀ M.compRate_sub_arrRate_pos,
    ← M.unused_service_rate_eq, ← tsum_mul_left, ← tsum_mul_left]
  refine ⟨(hs0.mul_left lo).tsum_le_tsum (fun s ↦ ?_) hsf,
      hsf.tsum_le_tsum (fun s ↦ ?_) (hs0.mul_left hi)⟩
  · by_cases hq : s.1 = 0 <;> simp only [hq, ↓reduceIte, mul_zero, le_rfl]
    exact (mul_le_mul_of_nonneg_left (hlo s.2) (M.stationary_nonneg s)).trans_eq'
      (mul_left_comm lo _ _).symm
  · by_cases hq : s.1 = 0 <;> simp only [hq, ↓reduceIte, mul_zero, le_rfl]
    exact (mul_le_mul_of_nonneg_left (hhi s.2) (M.stationary_nonneg s)).trans_eq
      (mul_left_comm hi _ _).symm

private lemma unusedServiceExpect_phase_mem_Icc {g : A → ℝ} {lo hi : ℝ} (hlo : ∀ iA, lo ≤ g iA)
    (hhi : ∀ iA, g iA ≤ hi) : M.unusedServiceExpect (fun s ↦ g s.2.1) ∈ Set.Icc lo hi :=
  M.unusedServiceExpect_def _ ▸ unused_div_mem_Icc M (f := fun p ↦ M.comp.instRate p.2 * g p.1)
    (fun p ↦ (mul_le_mul_of_nonneg_right (hlo p.1) (M.comp.instRate_nonneg p.2)).trans_eq
      (mul_comm _ _))
    (fun p ↦ (mul_le_mul_of_nonneg_right (hhi p.1) (M.comp.instRate_nonneg p.2)).trans_eq'
      (mul_comm _ _))

private lemma unusedServiceCompExpect_mem_Icc {g : C → ℝ} {lo hi : ℝ} (hlo : ∀ iC, lo ≤ g iC)
    (hhi : ∀ iC, g iC ≤ hi) : M.unusedServiceCompExpect g ∈ Set.Icc lo hi := by
  have hmul : ∀ c : ℝ, ∀ iC : C, c * M.comp.instRate iC = ∑ jC : C, M.comp.rate iC jC 1 * c :=
    fun c iC ↦ by rw [← Finset.sum_mul, ← M.comp.instRate_def]; ring
  exact M.unusedServiceCompExpect_def g ▸ unused_div_mem_Icc M
    (fun p ↦ hmul lo p.2 ▸ Finset.sum_le_sum fun jC _ ↦
      mul_le_mul_of_nonneg_left (hlo jC) (M.comp.rate_nonneg _ _ 1))
    (fun p ↦ hmul hi p.2 ▸ Finset.sum_le_sum fun jC _ ↦
      mul_le_mul_of_nonneg_left (hhi jC) (M.comp.rate_nonneg _ _ 1))

/-! ### 5. Expected drift terms and main MAMS theorems -/

/-- Steady-state mean queue length $\mathbb{E}[Q] = \sum_s \pi(s) q$. -/
noncomputable def MamsQueue.meanQueueLength : ℝ := ∑' s : ℕ × A × C, M.stationary s * (s.1 : ℝ)

/-- Definitional expansion of `MamsQueue.meanQueueLength`. -/
theorem MamsQueue.meanQueueLength_def :
    M.meanQueueLength = ∑' s : ℕ × A × C, M.stationary s * (s.1 : ℝ) := by rfl

/-- Nonnegativity $\mathbb{E}[Q] \ge 0$ of the steady-state mean queue length. -/
theorem MamsQueue.meanQueueLength_nonneg : 0 ≤ M.meanQueueLength :=
  tsum_nonneg fun s ↦ mul_nonneg (M.stationary_nonneg s) (Nat.cast_nonneg s.1)

/-- Expected value of the arrival drift component $g_A$ (`lem:arrival-expectation`). -/
theorem MamsQueue.expected_arrivalDriftTerm :
    ∑' s : ℕ × A × C, M.stationary s * M.arrivalDriftTerm s.1 s.2.1 s.2.2 =
      M.arrRate * (2 * M.meanQueueLength + 2 * M.arr.expectedRelEventsAtEvent + 1) := by
  have hs2 := summable_stationary_mul_phaseFun M
    fun p ↦ (1 - 2 * M.relCompletion p.2) * M.arr.instRate p.1
  have hs3 := summable_stationary_mul_phaseFun M
    fun p ↦ 2 * ∑ jA : A, M.arr.rate p.1 jA 1 * M.relArrival jA
  have hexp : (fun s : ℕ × A × C ↦ M.stationary s * M.arrivalDriftTerm s.1 s.2.1 s.2.2) =
      fun s ↦ 2 * M.arrRate * (M.stationary s * (s.1 : ℝ)) +
        (M.stationary s * ((1 - 2 * M.relCompletion s.2.2) * M.arr.instRate s.2.1) +
        M.stationary s * (2 * ∑ jA : A, M.arr.rate s.2.1 jA 1 * M.relArrival jA)) :=
    funext fun s ↦ by rw [M.arrivalDriftTerm_eq]; ring
  have h2 : ∑' s : ℕ × A × C,
      M.stationary s * ((1 - 2 * M.relCompletion s.2.2) * M.arr.instRate s.2.1) = M.arrRate := by
    simp_rw [mul_comm (1 - 2 * M.relCompletion _),
      M.expected_phase_mul_eq M.arr.instRate (fun iC ↦ 1 - 2 * M.relCompletion iC),
      mul_sub, mul_one, Finset.sum_sub_distrib, M.comp.sum_stationary,
      mul_left_comm (M.comp.stationary _) 2, ← Finset.mul_sum, M.expected_relCompletion_eq_zero,
      mul_zero, sub_zero, mul_one, ← M.arr.avgRate_eq_sum, M.arrRate_def]
  have h3 : ∑' s : ℕ × A × C,
      M.stationary s * (2 * ∑ jA : A, M.arr.rate s.2.1 jA 1 * M.relArrival jA) =
      2 * (M.arrRate * M.arr.expectedRelEventsAtEvent) := by
    rw [M.expected_arrPhase_eq (fun iA ↦ 2 * ∑ jA : A, M.arr.rate iA jA 1 * M.relArrival jA),
      M.arrRate_def, M.arr.mul_expectedRelEventsAtEvent M.arrRate_pos]
    simp_rw [Finset.mul_sum, M.relArrival_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, (M.summable_stationary_mul_id.mul_left (2 * M.arrRate)).tsum_add (hs2.add hs3),
    hs2.tsum_add hs3, tsum_mul_left, ← M.meanQueueLength_def, h2, h3]; ring

/-- Boundary completion kernel $h_{C0}(i_A, i_C)$ (`main.tex:1180`). -/
noncomputable def MamsQueue.completionZeroKernel (iA : A) (iC : C) : ℝ :=
  M.comp.instRate iC * M.relArrival iA - ∑ jC : C, M.comp.rate iC jC 1 * M.relCompletion jC

/-- Evaluational expansion of `MamsQueue.completionZeroKernel`. -/
@[simp, grind =] theorem MamsQueue.completionZeroKernel_apply (iA : A) (iC : C) :
    M.completionZeroKernel iA iC = M.comp.instRate iC * M.relArrival iA -
      ∑ jC : C, M.comp.rate iC jC 1 * M.relCompletion jC := by rfl

/-- Boundary identity $\mathbb{E}[h_{C0}(Y_A, Y_C)\mathbf{1}\{Q=0\}] =
(\mu - \lambda)\mathbb{E}_U[\Delta_A(Y_A) - \Delta_C(Y_C^{\mathrm{comp}})]$. -/
theorem MamsQueue.expected_completionZeroKernel_eq :
    ∑' s : ℕ × A × C, M.stationary s *
        (if s.1 = 0 then M.completionZeroKernel s.2.1 s.2.2 else 0) =
      (M.compRate - M.arrRate) * (M.unusedServiceExpect (fun s ↦ M.relArrival s.2.1) -
        M.unusedServiceCompExpect M.relCompletion) := by
  have hs1 := summable_stationary_zero_mul M (h := fun p ↦ M.comp.instRate p.2 * M.relArrival p.1)
  have hs2 := summable_stationary_zero_mul M
    (h := fun p ↦ ∑ jC : C, M.comp.rate p.2 jC 1 * M.relCompletion jC)
  have heq : (fun s : ℕ × A × C ↦ M.stationary s *
      (if s.1 = 0 then M.completionZeroKernel s.2.1 s.2.2 else 0)) = fun s ↦ M.stationary s *
        (if s.1 = 0 then M.comp.instRate s.2.2 * M.relArrival s.2.1 else 0) - M.stationary s *
          (if s.1 = 0 then ∑ jC, M.comp.rate s.2.2 jC 1 * M.relCompletion jC else 0) :=
    funext fun s ↦ by by_cases hq : s.1 = 0 <;> simp [hq, mul_sub]
  rw [heq, hs1.tsum_sub hs2, M.unusedServiceExpect_def, M.unusedServiceCompExpect_def,
    ← sub_div, mul_div_cancel₀ _ M.compRate_sub_arrRate_pos.ne']

/-- Expected value of the completion drift component $g_C$ (`lem:completion-expect`). -/
theorem MamsQueue.expected_completionDriftTerm :
    ∑' s : ℕ × A × C, M.stationary s * M.completionDriftTerm s.1 s.2.1 s.2.2 =
      -2 * M.compRate * M.meanQueueLength + M.arrRate +
        2 * M.compRate * M.comp.expectedRelEventsAtEvent +
        2 * (M.compRate - M.arrRate) * (M.unusedServiceExpect (fun s ↦ M.relArrival s.2.1) -
          M.unusedServiceCompExpect M.relCompletion) := by
  let B : A × C → ℝ := fun p ↦ (1 - 2 * M.relArrival p.1) * M.comp.instRate p.2 +
    2 * ∑ jC : C, M.comp.rate p.2 jC 1 * M.relCompletion jC
  have hexp : (fun s : ℕ × A × C ↦ M.stationary s * M.completionDriftTerm s.1 s.2.1 s.2.2) =
      fun s ↦ -2 * M.compRate * (M.stationary s * (s.1 : ℝ)) +
        M.stationary s * B s.2 - M.stationary s * (if s.1 = 0 then B s.2 else 0) := by
    ext ⟨q, iA, iC⟩; rw [M.completionDriftTerm_eq]
    by_cases hq : q = 0 <;> simp [B, hq, Nat.pos_of_ne_zero]; ring
  have hs1 := M.summable_stationary_mul_id.mul_left (-2 * M.compRate)
  have hs2 := summable_stationary_mul_phaseFun M B
  have hB_exp : ∑' s : ℕ × A × C, M.stationary s * B s.2 =
      M.compRate + 2 * M.compRate * M.comp.expectedRelEventsAtEvent := by
    rw [M.expected_phase_eq B]; simp_rw [B, mul_add, Finset.sum_add_distrib]; congr 1
    · simp_rw [mul_mul_mul_comm, ← Finset.sum_mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib,
        M.arr.sum_stationary, mul_left_comm (M.arr.stationary _) 2, ← Finset.mul_sum,
        M.expected_relArrival_eq_zero, mul_zero, sub_zero, one_mul, ← M.comp.avgRate_eq_sum,
        M.compRate_def]
    · simp_rw [mul_assoc (M.arr.stationary _), ← Finset.mul_sum, ← Finset.sum_mul,
        M.arr.sum_stationary, one_mul]
      rw [M.compRate_def, mul_assoc,
        M.comp.mul_expectedRelEventsAtEvent (M.compRate_def ▸ M.compRate_pos), Finset.mul_sum]
      simp_rw [Finset.mul_sum, M.relCompletion_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB_zero : ∑' s : ℕ × A × C, M.stationary s * (if s.1 = 0 then B s.2 else 0) =
      (M.compRate - M.arrRate) - 2 * (M.compRate - M.arrRate) *
        (M.unusedServiceExpect (fun s ↦ M.relArrival s.2.1) -
          M.unusedServiceCompExpect M.relCompletion) := by
    have hsplit : (fun s : ℕ × A × C ↦ M.stationary s * (if s.1 = 0 then B s.2 else 0)) =
        fun s ↦ M.stationary s * (if s.1 = 0 then M.comp.instRate s.2.2 else 0) -
          2 * (M.stationary s * (if s.1 = 0 then M.completionZeroKernel s.2.1 s.2.2 else 0)) :=
      funext fun s ↦ by by_cases hq : s.1 = 0 <;> simp [hq, B]; ring
    rw [hsplit, (summable_stationary_zero_mul M (h := fun p ↦ M.comp.instRate p.2)).tsum_sub
      ((summable_stationary_zero_mul M (h := fun p ↦ M.completionZeroKernel p.1 p.2)).mul_left 2),
      tsum_mul_left, M.unused_service_rate_eq, M.expected_completionZeroKernel_eq]; ring
  rw [hexp, (hs1.add hs2).tsum_sub (summable_stationary_zero_mul M), hs1.tsum_add hs2,
    tsum_mul_left, ← M.meanQueueLength_def, hB_exp, hB_zero]; ring

/-- Exact mean queue length formula (`thm:e-q-exact-mams`, `main.tex:886-898`). -/
theorem MamsQueue.meanQueueLength_eq :
    M.meanQueueLength =
      (M.load * M.arr.expectedRelEventsAtEvent + M.comp.expectedRelEventsAtEvent + M.load) /
        (1 - M.load) + (M.unusedServiceExpect (fun s ↦ M.relArrival s.2.1) -
          M.unusedServiceCompExpect M.relCompletion) := by
  have hzero := M.expected_gen_testFunc_eq_zero
  have hsplit : (fun s : ℕ × A × C ↦ M.stationary s * M.gen M.testFunc s) = fun s ↦
      M.stationary s * M.arrivalDriftTerm s.1 s.2.1 s.2.2 +
        M.stationary s * M.completionDriftTerm s.1 s.2.1 s.2.2 :=
    funext fun ⟨q, iA, iC⟩ ↦ by rw [M.gen_testFunc_eq_add, mul_add]
  have hsA : Summable (fun s ↦ M.stationary s * M.arrivalDriftTerm s.1 s.2.1 s.2.2) :=
    ((M.summable_stationary_mul_id.mul_left (2 * M.arrRate)).add
      (summable_stationary_mul_phaseFun M fun p ↦ (1 - 2 * M.relCompletion p.2) *
        M.arr.instRate p.1 + 2 * ∑ jA : A, M.arr.rate p.1 jA 1 * M.relArrival jA)).congr
      fun s ↦ by rw [M.arrivalDriftTerm_eq]; ring
  have hsC : Summable (fun s ↦ M.stationary s * M.completionDriftTerm s.1 s.2.1 s.2.2) :=
    ((M.summable_stationary_mul_gen M.summable_stationary_mul_testFunc).sub hsA).congr
      fun s ↦ by rw [congr_fun hsplit s]; ring
  rw [hsplit, hsA.tsum_add hsC, M.expected_arrivalDriftTerm, M.expected_completionDriftTerm]
    at hzero
  have h1 : M.load * M.compRate = M.arrRate := by
    rw [M.load_def, ← M.arrRate_def, ← M.compRate_def, div_mul_cancel₀ _ M.compRate_pos.ne']
  rw [← h1] at hzero; rw [← mul_left_inj' M.one_sub_load_pos.ne', add_mul,
    div_mul_cancel₀ _ M.one_sub_load_pos.ne', ← mul_left_inj' M.compRate_pos.ne']
  linear_combination -hzero / 2

/-- All-load mean queue length bounds (`cor:e-q-bounds-mams`, `main.tex:909-925`). -/
theorem MamsQueue.meanQueueLength_bounds :
    M.arr.relEventsMin - M.comp.relEventsMax ≤
      M.meanQueueLength -
        (M.load * M.arr.expectedRelEventsAtEvent + M.comp.expectedRelEventsAtEvent + M.load) /
          (1 - M.load) ∧
    M.meanQueueLength -
        (M.load * M.arr.expectedRelEventsAtEvent + M.comp.expectedRelEventsAtEvent + M.load) /
          (1 - M.load) ≤
      M.arr.relEventsMax - M.comp.relEventsMin := by
  have hA := unusedServiceExpect_phase_mem_Icc M
    (fun iA ↦ M.relArrival_apply iA ▸ M.arr.relEventsMin_le iA)
    (fun iA ↦ M.relArrival_apply iA ▸ M.arr.le_relEventsMax iA)
  have hC := unusedServiceCompExpect_mem_Icc M
    (fun iC ↦ M.relCompletion_apply iC ▸ M.comp.relEventsMin_le iC)
    (fun iC ↦ M.relCompletion_apply iC ▸ M.comp.le_relEventsMax iC)
  have heq := M.meanQueueLength_eq
  exact ⟨by linarith [hA.1, hC.2], by linarith [hA.2, hC.1]⟩

end MamsResults

section HeavyTraffic

variable {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [DecidableEq C] [Nonempty C]

/-- Heavy-traffic bias-centered convergence (`cor:heavy-traffic-e-q-mams`). -/
theorem tendsto_one_sub_load_mul_meanQueueLength_sub {ι : Type*} (M : ι → MamsQueue A C)
    {l : Filter ι} (hload : Tendsto (fun x ↦ (M x).load) l (𝓝 1))
    (hbdd : IsBoundedUnder (· ≤ ·) l (fun x ↦ (M x).relMaxAbs)) :
    Tendsto (fun x ↦ (1 - (M x).load) * (M x).meanQueueLength -
        ((M x).load * (M x).arr.expectedRelEventsAtEvent +
          (M x).comp.expectedRelEventsAtEvent + (M x).load))
      l (𝓝 0) := by
  obtain ⟨R, hR⟩ := hbdd
  refine squeeze_zero_norm' (a := fun x ↦ |1 - (M x).load| * (2 * R)) ?_ ?_
  · filter_upwards [hR] with x (hx : (M x).relMaxAbs ≤ R)
    have hdiff : (1 - (M x).load) * (M x).meanQueueLength - ((M x).load *
        (M x).arr.expectedRelEventsAtEvent + (M x).comp.expectedRelEventsAtEvent + (M x).load) =
        (1 - (M x).load) * ((M x).unusedServiceExpect (fun s ↦ (M x).relArrival s.2.1) -
          (M x).unusedServiceCompExpect (M x).relCompletion) := by
      rw [(M x).meanQueueLength_eq, mul_add, mul_div_cancel₀ _ (M x).one_sub_load_pos.ne']; ring
    have hA := unusedServiceExpect_phase_mem_Icc (M x)
      (fun iA ↦ (abs_le.mp ((M x).abs_relArrival_le_relMaxAbs iA)).1)
      (fun iA ↦ (abs_le.mp ((M x).abs_relArrival_le_relMaxAbs iA)).2)
    have hC := unusedServiceCompExpect_mem_Icc (M x)
      (fun iC ↦ (abs_le.mp ((M x).abs_relCompletion_le_relMaxAbs iC)).1)
      (fun iC ↦ (abs_le.mp ((M x).abs_relCompletion_le_relMaxAbs iC)).2)
    rw [hdiff, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hA.1, hC.2], by linarith [hA.2, hC.1]⟩) (abs_nonneg _)
  · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hload).abs.mul_const (2 * R)

/-- Heavy-traffic limit theorem (`cor:heavy-traffic-e-q-mams`, `main.tex:929-934`):
$\lim_{\rho \to 1} (1 - \rho)\mathbb{E}[Q] =
\mathbb{E}[\Delta_A(Y_A^{\mathrm{arrival}})] + \mathbb{E}[\Delta_C(Y_C^{\mathrm{comp}})] + 1$. -/
theorem tendsto_one_sub_load_mul_meanQueueLength {ι : Type*} (M : ι → MamsQueue A C)
    {l : Filter ι} {L_A L_C : ℝ} (hload : Tendsto (fun x ↦ (M x).load) l (𝓝 1))
    (hbdd : IsBoundedUnder (· ≤ ·) l (fun x ↦ (M x).relMaxAbs))
    (hA : Tendsto (fun x ↦ (M x).arr.expectedRelEventsAtEvent) l (𝓝 L_A))
    (hC : Tendsto (fun x ↦ (M x).comp.expectedRelEventsAtEvent) l (𝓝 L_C)) :
    Tendsto (fun x ↦ (1 - (M x).load) * (M x).meanQueueLength) l (𝓝 (L_A + L_C + 1)) := by
  have hsum := (tendsto_one_sub_load_mul_meanQueueLength_sub M hload hbdd).add
    (((hload.mul hA).add hC).add hload)
  rw [zero_add, one_mul] at hsum; exact hsum.congr fun x ↦ by ring

end HeavyTraffic

section ScaleChain

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  (E : MarkovEventChain S) {α : ℝ} (hα : 0 < α)

private lemma phaseRateMatrix_smul (α : ℝ) :
    phaseRateMatrix (fun i j a ↦ α * E.rate i j a) = α • E.stateGen := by
  ext i j; rw [Matrix.smul_apply, smul_eq_mul, E.stateGen_def]
  rcases eq_or_ne i j with rfl | hij
  · simp only [phaseRateMatrix_diag, ← mul_add, ← Finset.mul_sum, mul_neg]
  · simp only [phaseRateMatrix_offDiag _ hij, mul_add]

private def scaleEventChain : MarkovEventChain S where
  rate i j a := α * E.rate i j a
  rate_nonneg i j a := mul_nonneg hα.le (E.rate_nonneg i j a)
  diag_zero i := by rw [E.diag_zero i, mul_zero]
  irreducible := by
    rw [phaseRateMatrix_smul]
    exact ⟨(E.stateGen_def ▸ E.irreducible.isMarkovGenerator).smul hα.le, fun i j ↦
      (E.irreducible.reachable i j).lift (fun x ↦ x)
        fun _ _ huv ↦
          ⟨huv.1, by simpa [Matrix.smul_apply, E.stateGen_def] using mul_pos hα huv.2⟩⟩

private lemma scaleEventChain_stationary : (scaleEventChain E hα).stationary = E.stationary := by
  rw [MarkovEventChain.stationary_def]
  refine ((scaleEventChain E hα).irreducible.eq_ctmcStationary E.isProbDist_stationary ?_).symm
  rw [show (scaleEventChain E hα).rate = fun i j a ↦ α * E.rate i j a from rfl,
    phaseRateMatrix_smul, Matrix.vecMul_smul, E.stationary_vecMul_stateGen, smul_zero]

private lemma scaleEventChain_instRate (i : S) :
    (scaleEventChain E hα).instRate i = α * E.instRate i := by
  simp only [MarkovEventChain.instRate_def, Finset.mul_sum]; rfl

private lemma scaleEventChain_avgRate : (scaleEventChain E hα).avgRate = α * E.avgRate := by
  simp only [MarkovEventChain.avgRate_eq_sum, scaleEventChain_stationary,
    scaleEventChain_instRate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma scaleEventChain_relEvents : (scaleEventChain E hα).relEvents = E.relEvents := by
  symm; rw [(scaleEventChain E hα).relEvents_eq_deviationMatrix_mulVec]
  refine (scaleEventChain E hα).irreducible.eq_ctmcDeviationMatrix_mulVec_of_poisson ?_ ?_
  · rw [← (scaleEventChain E hα).stationary_def, ← (scaleEventChain E hα).avgRate_def,
      scaleEventChain_avgRate, show (scaleEventChain E hα).rate = fun i j a ↦ α * E.rate i j a
        from rfl, phaseRateMatrix_smul, Matrix.smul_mulVec]
    ext i; rw [Pi.smul_apply, smul_eq_mul, E.stateGen_mulVec_relEvents i]
    simp [scaleEventChain_instRate]; ring
  · rw [dotProduct, ← (scaleEventChain E hα).stationary_def, scaleEventChain_stationary]
    exact E.expected_relEvents_eq_zero

private lemma scaleEventChain_expectedRelEventsAtEvent :
    (scaleEventChain E hα).expectedRelEventsAtEvent = E.expectedRelEventsAtEvent := by
  have hdist : (scaleEventChain E hα).eventWeightedDist = E.eventWeightedDist := by
    ext j; simp only [MarkovEventChain.eventWeightedDist_apply,
      scaleEventChain_stationary, scaleEventChain_avgRate]
    simp_rw [show ∀ i, (scaleEventChain E hα).rate i j 1 = α * E.rate i j 1 from fun _ ↦ rfl,
      mul_left_comm _ α, ← Finset.mul_sum, mul_div_mul_left _ _ hα.ne']
  simp only [MarkovEventChain.expectedRelEventsAtEvent_def, hdist, scaleEventChain_relEvents]

end ScaleChain

section MamsScaling

variable {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [DecidableEq C] [Nonempty C] (M : MamsQueue A C)

/-- Scale `M.comp` by $r > \rho$, giving load $\rho / r < 1$ while keeping $\Delta_A$, $\Delta_C$,
and $\mathbb{E}[\Delta_C(Y_C^{\mathrm{comp}})]$ invariant. -/
def MamsQueue.scaleCompChain (r : ℝ) (hr : M.load < r) : MamsQueue A C where
  arr := M.arr
  comp := scaleEventChain M.comp (M.load_pos.trans hr)
  arrRate_pos := M.arrRate_pos
  arrRate_lt_compRate := by
    rw [scaleEventChain_avgRate M.comp (M.load_pos.trans hr), ← M.arrRate_def, ← M.compRate_def]
    rw [M.load_def, ← M.arrRate_def, ← M.compRate_def] at hr
    linarith [(div_lt_iff₀ M.compRate_pos).mp hr]

/-- Load of `M.scaleCompChain r hr` equals $\rho / r$. -/
theorem MamsQueue.scaleCompChain_load (r : ℝ) (hr : M.load < r) :
    (M.scaleCompChain r hr).load = M.load / r := by
  rw [MamsQueue.load_def, scaleCompChain, scaleEventChain_avgRate, M.load_def]; dsimp only
  field_simp [(M.compRate_def ▸ M.compRate_pos).ne', (M.load_pos.trans hr).ne']

/-- Concrete heavy-traffic limit under completion-rate scaling (`cor:heavy-traffic-e-q-mams`). -/
theorem MamsQueue.tendsto_one_sub_load_mul_meanQueueLength_scaleComp :
    Tendsto (fun r : ℝ ↦ if hr : M.load < r then
        (1 - (M.scaleCompChain r hr).load) * (M.scaleCompChain r hr).meanQueueLength else 0)
      (𝓝[>] M.load)
      (𝓝 (M.arr.expectedRelEventsAtEvent + M.comp.expectedRelEventsAtEvent + 1)) := by
  let Q : ℝ → MamsQueue A C := fun r ↦ if hr : M.load < r then M.scaleCompChain r hr else M
  have hload : Tendsto (fun r ↦ (Q r).load) (𝓝[>] M.load) (𝓝 1) := by
    have hdiv : Tendsto (fun r : ℝ ↦ M.load / r) (𝓝[>] M.load) (𝓝 1) :=
      div_self M.load_pos.ne' ▸ ((tendsto_const_nhds.div tendsto_id
        M.load_pos.ne').mono_left nhdsWithin_le_nhds)
    exact hdiv.congr' (eventually_mem_nhdsWithin.mono fun r (hr : M.load < r) ↦ by
      dsimp only [Q]; split_ifs; exact (M.scaleCompChain_load r hr).symm)
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] M.load) (fun r ↦ (Q r).relMaxAbs) :=
    ⟨M.relMaxAbs, Filter.eventually_map.mpr (eventually_mem_nhdsWithin.mono
      fun _ (_ : M.load < _) ↦ by dsimp only [Q]; split_ifs; simp [MamsQueue.relMaxAbs_def,
        MamsQueue.relArrival_apply, MamsQueue.relCompletion_apply, MamsQueue.scaleCompChain,
        scaleEventChain_relEvents])⟩
  refine (tendsto_one_sub_load_mul_meanQueueLength Q hload hbdd ?_ ?_).congr'
    (eventually_mem_nhdsWithin.mono fun _ (_ : M.load < _) ↦ by dsimp only [Q]; split_ifs; rfl)
  · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      fun _ (_ : M.load < _) ↦ by dsimp only [Q]; split_ifs; rfl)
  · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ (hr : M.load < _) ↦ by
      dsimp only [Q]; split_ifs
      exact (scaleEventChain_expectedRelEventsAtEvent M.comp (M.load_pos.trans hr)).symm)

end MamsScaling

/-! ### 6. $3 \times 3$ cyclic MAMS benchmark (`fig:bounds-rho-mams`) -/

private def cyclicRate (rates : Fin 3 → ℝ) (α : ℝ) (i j : Fin 3) (a : Fin 2) : ℝ :=
  if a = 1 then (if j = i then rates i else 0) else (if j = i + 1 then α else 0)

private lemma cyclicRate_nonneg {rates : Fin 3 → ℝ} {α : ℝ} (hr : ∀ i, 0 ≤ rates i) (hα : 0 < α)
    (i j : Fin 3) (a : Fin 2) : 0 ≤ cyclicRate rates α i j a := by
  fin_cases a <;> simp only [cyclicRate] <;> split_ifs <;> linarith [hr i]

/-- Three-state cyclic Markov event chain on `Fin 3` (`fig:bounds-rho-mams`). -/
def cyclicChain (rates : Fin 3 → ℝ) (α : ℝ) (hr : ∀ i, 0 ≤ rates i) (hα : 0 < α) :
    MarkovEventChain (Fin 3) where
  rate := cyclicRate rates α
  rate_nonneg := cyclicRate_nonneg hr hα
  diag_zero i := by fin_cases i <;> simp [cyclicRate]
  irreducible := by
    refine ⟨isMarkovGenerator_phaseRateMatrix (cyclicRate_nonneg hr hα), fun i j ↦ ?_⟩
    let R := fun u v : Fin 3 ↦ u ≠ v ∧ 0 < phaseRateMatrix (cyclicRate rates α) u v
    have hstep : ∀ k : Fin 3, R k (k + 1) := fun k ↦ by
      have hne : k ≠ k + 1 := (by fin_cases k <;> decide)
      exact ⟨hne, by rw [phaseRateMatrix_offDiag _ hne]; simp [cyclicRate, hα]⟩
    fin_cases i <;> fin_cases j <;> first
      | exact Relation.ReflTransGen.refl
      | exact Relation.ReflTransGen.single (hstep _)
      | exact (Relation.ReflTransGen.single (hstep _)).tail (hstep _)

private lemma cyclicChain_stateGen_apply (rates : Fin 3 → ℝ) (α : ℝ) (hr : ∀ i, 0 ≤ rates i)
    (hα : 0 < α) (i j : Fin 3) : (cyclicChain rates α hr hα).stateGen i j =
      if j = i then -α else if j = i + 1 then α else 0 := by
  rw [MarkovEventChain.stateGen_def]
  fin_cases i <;> fin_cases j <;> simp [phaseRateMatrix_diag, phaseRateMatrix_offDiag,
    Finset.sum_erase_eq_sub, Fin.sum_univ_three, cyclicChain, cyclicRate]

/-- Instantaneous event rate of `cyclicChain` in phase `i` equals `rates i`. -/
theorem cyclicChain_instRate (rates : Fin 3 → ℝ) (α : ℝ) (hr : ∀ i, 0 ≤ rates i) (hα : 0 < α)
    (i : Fin 3) : (cyclicChain rates α hr hα).instRate i = rates i := by
  rw [MarkovEventChain.instRate_def, Fin.sum_univ_three]
  fin_cases i <;> simp [cyclicChain, cyclicRate]

/-- Stationary distribution of `cyclicChain` is uniform `(1 / 3)` on `Fin 3`. -/
theorem cyclicChain_stationary (rates : Fin 3 → ℝ) (α : ℝ) (hr : ∀ i, 0 ≤ rates i) (hα : 0 < α) :
    (cyclicChain rates α hr hα).stationary = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
  rw [MarkovEventChain.stationary_def]
  refine ((cyclicChain rates α hr hα).irreducible.eq_ctmcStationary (isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num, by rw [Finset.sum_const, Finset.card_fin]; norm_num⟩) ?_).symm
  ext j; rw [Pi.zero_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  simp_rw [← (cyclicChain rates α hr hα).stateGen_def, cyclicChain_stateGen_apply]
  fin_cases j <;> simp

/-- Long-run average event rate of `cyclicChain` equals `(rates 0 + rates 1 + rates 2) / 3`. -/
theorem cyclicChain_avgRate (rates : Fin 3 → ℝ) (α : ℝ) (hr : ∀ i, 0 ≤ rates i) (hα : 0 < α) :
    (cyclicChain rates α hr hα).avgRate = (rates 0 + rates 1 + rates 2) / 3 := by
  rw [MarkovEventChain.avgRate_eq_sum, cyclicChain_stationary, Fin.sum_univ_three]
  simp_rw [cyclicChain_instRate]; ring

private lemma vec3_eval_sum (a b c : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) 0 + ![a, b, c] 1 + ![a, b, c] 2 = a + b + c := by simp

private lemma vec3_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (i : Fin 3) :
    0 ≤ (![a, b, c] : Fin 3 → ℝ) i := by fin_cases i <;> assumption

/-- Three-level cyclic MAMS benchmark from `fig:bounds-rho-mams` (`main.tex:1544-1549`) with
arrival rates $[0.3\rho, 2\rho, 2.2\rho]$, completion rates $[0.5, 1.0, 3.0]$,
and cycle rate $\alpha$. -/
noncomputable def cyclic3Queue (ρ α : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα : 0 < α) :
    MamsQueue (Fin 3) (Fin 3) where
  arr := cyclicChain ![0.3 * ρ, 2 * ρ, 2.2 * ρ] α
    (vec3_nonneg (by positivity) (by positivity) (by positivity)) hα
  comp := cyclicChain ![0.5, 1.0, 3.0] α
    (vec3_nonneg (by norm_num) (by norm_num) (by norm_num)) hα
  arrRate_pos := by rw [cyclicChain_avgRate, vec3_eval_sum]; linarith
  arrRate_lt_compRate := by
    rw [cyclicChain_avgRate, cyclicChain_avgRate, vec3_eval_sum, vec3_eval_sum]; linarith

/-- Exact load $\rho$ of the $3 \times 3$ cyclic benchmark `cyclic3Queue`. -/
theorem cyclic3Queue_load (ρ α : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα : 0 < α) :
    (cyclic3Queue ρ α hρ0 hρ1 hα).load = ρ := by
  rw [MamsQueue.load_def, cyclic3Queue, cyclicChain_avgRate, cyclicChain_avgRate,
    vec3_eval_sum, vec3_eval_sum]; norm_num; ring

/-- Non-vacuity check instantiating `MamsQueue.meanQueueLength_bounds` on `cyclic3Queue`. -/
theorem cyclic3Queue_half_bounds :
    let M := cyclic3Queue (1 / 2) 1 (by norm_num) (by norm_num) one_pos
    M.arr.relEventsMin - M.comp.relEventsMax ≤ M.meanQueueLength -
      (M.load * M.arr.expectedRelEventsAtEvent + M.comp.expectedRelEventsAtEvent + M.load) /
        (1 - M.load) ∧
    M.meanQueueLength -
      (M.load * M.arr.expectedRelEventsAtEvent + M.comp.expectedRelEventsAtEvent + M.load) /
        (1 - M.load) ≤ M.arr.relEventsMax - M.comp.relEventsMin :=
  (cyclic3Queue (1 / 2) 1 (by norm_num) (by norm_num) one_pos).meanQueueLength_bounds

end Papers.arxiv_2405_04102
