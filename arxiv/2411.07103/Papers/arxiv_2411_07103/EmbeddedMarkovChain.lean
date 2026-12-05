module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "On a connection between
   total positivity and Bernoulli stopping problems", arXiv:2411.07103,
   https://arxiv.org/abs/2411.07103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PaperLib.Analysis.TotalPositivity.Basic
import PaperLib.NumberTheory.Cyclotomic.Evaluation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Embedded Markov Chain of Bernoulli Success Epochs

This module formalizes Section 2.1 of Zakaria Derbazi, *"On a connection between total positivity
and Bernoulli stopping problems"* (`arXiv:2411.07103`), constructing the discrete-time Markov
chain embedded in the success epochs of independent Bernoulli trials with success profile
$p = (p_1, p_2, \dots)$, proving row-stochasticity, establishing total nonnegativity of the
one-step and $n$-step transition kernels on $S = \mathbb{N} \cup \{0\} \cup \{\infty\}$ (modeled
canonically by `WithTop ℕ`), and exhibiting a counterexample to the literal inequality sign in
Eq. `(def.embedded.chain.poissonbinom)`.

## Main declarations

- `Papers.arxiv_2411_07103.embeddedTransition`: one-step transition kernel on `WithTop ℕ`.
- `Papers.arxiv_2411_07103.embeddedTransition_nonneg`: nonnegativity of one-step transition
  probabilities for $p_k \in [0, 1]$ ($k \ge 1$).
- `Papers.arxiv_2411_07103.embeddedTransition_tsum_nat`: telescoping identity
  $\sum_{b \in \mathbb{N}} P(a, b) = 1 - P(a, \infty)$.
- `Papers.arxiv_2411_07103.embeddedTransition_stochastic`: row-stochasticity
  $\sum_{j \in S} P(i, j) = 1$ for every $i \in S$.
- `Papers.arxiv_2411_07103.embeddedTransition_isTotallyNonneg`: total nonnegativity of the
  one-step transition matrix on `WithTop ℕ`.
- `Papers.arxiv_2411_07103.embeddedTransitionPow`: $n$-step transition kernel $P^n$ on
  `WithTop ℕ`.
- `Papers.arxiv_2411_07103.embeddedTransitionPow_stochastic`: row-stochasticity of $P^n$.
- `Papers.arxiv_2411_07103.embeddedTransitionPow_isTotallyNonneg`: total nonnegativity of $P^n$
  via finite truncations and Cauchy–Binet multiplication.
- `Papers.arxiv_2411_07103.exists_literal_le_formula_not_stochastic`: counterexample to the
  literal $i \le j$ zero-branch formula in Eq. `(def.embedded.chain.poissonbinom)`.

## Source correspondence

- `myopic_20251225.tex:221-228`: `embeddedTransition`.
- `myopic_20251225.tex:229-234`:
  `embeddedTransition_tsum_nat`, `embeddedTransition_stochastic`.
- `myopic_20251225.tex:240-261`: `embeddedTransition_isTotallyNonneg`.
- `myopic_20251225.tex:263-268`: `embeddedTransitionPow`,
  `embeddedTransitionPow_stochastic`, `embeddedTransitionPow_isTotallyNonneg`.

## Formalization Notes

- In Eq. `(def.embedded.chain.poissonbinom)` (`myopic_20251225.tex:224`), the first branch writes
  $P(i, j) = 0$ for $i \le j$ instead of $i \ge j$ for finite $j$ (with $P(\infty, \infty) = 1$ at
  the absorbing state $\infty$). Literally applying $i \le j$ assigns $0$ to $(0, 1)$ and
  $(\infty, \infty)$, breaking row-stochasticity at $\infty$. Formalized in
  `exists_literal_le_formula_not_stochastic`.
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset Matrix Topology

/-! ### One-step embedded transition kernel -/

/-- One-step transition kernel $P(i, j)$ on $S = \mathbb{N} \cup \{0\} \cup \{\infty\}$ (modeled
by `WithTop ℕ`) for the Markov chain embedded in success epochs of independent Bernoulli trials
with success profile $p : \mathbb{N} \to \mathbb{R}$, where $p(k)$ is the success probability of
trial $k \ge 1$ ($p(0)$ is unused). State `0` is the initial state, `(k : WithTop ℕ)` for
$k \ge 1$ is the $k$-th trial epoch, and `⊤` is the absorbing terminal state $\infty$. -/
noncomputable def embeddedTransition (p : ℕ → ℝ) : WithTop ℕ → WithTop ℕ → ℝ
  | some a, some b => if a < b then p b * ∏ k ∈ Finset.Ioo a b, (1 - p k) else 0
  | some a, none => ∏' k : ℕ, (1 - p (a + 1 + k))
  | none, some _ => 0
  | none, none => 1

/-- Unfolding formula for `embeddedTransition`. -/
theorem embeddedTransition_def (p : ℕ → ℝ) (i j : WithTop ℕ) :
    embeddedTransition p i j =
      match (i : Option ℕ), (j : Option ℕ) with
      | some a, some b => if a < b then p b * ∏ k ∈ Finset.Ioo a b, (1 - p k) else 0
      | some a, none => ∏' k : ℕ, (1 - p (a + 1 + k))
      | none, some _ => 0
      | none, none => 1 := by
  unfold embeddedTransition
  cases i <;> cases j <;> rfl

/-- Transition probability between two finite trial epochs `a` and `b`. -/
@[simp]
theorem embeddedTransition_coe_coe (p : ℕ → ℝ) (a b : ℕ) :
    embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ) =
      if a < b then p b * ∏ k ∈ Finset.Ioo a b, (1 - p k) else 0 := by
  unfold embeddedTransition
  rfl

/-- Absorption probability from finite state `a` into `⊤` (no subsequent successes). -/
@[simp]
theorem embeddedTransition_coe_top (p : ℕ → ℝ) (a : ℕ) :
    embeddedTransition p (a : WithTop ℕ) ⊤ = ∏' k : ℕ, (1 - p (a + 1 + k)) := by
  unfold embeddedTransition
  rfl

/-- Absorbing state `⊤` never transitions to a finite state `b`. -/
@[simp]
theorem embeddedTransition_top_coe (p : ℕ → ℝ) (b : ℕ) :
    embeddedTransition p ⊤ (b : WithTop ℕ) = 0 := by
  unfold embeddedTransition
  rfl

/-- Absorbing state `⊤` stays at `⊤` with probability `1`. -/
@[simp]
theorem embeddedTransition_top_top (p : ℕ → ℝ) :
    embeddedTransition p ⊤ ⊤ = 1 := by
  unfold embeddedTransition
  rfl

/-- Every entry of `embeddedTransition p` is nonnegative when $p_k \in [0, 1]$ for all $k \ge 1$. -/
theorem embeddedTransition_nonneg {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (i j : WithTop ℕ) : 0 ≤ embeddedTransition p i j := by
  cases i with
  | top =>
    cases j with
    | top => simp
    | coe b => simp
  | coe a =>
    cases j with
    | top =>
      unfold embeddedTransition
      exact tprod_nonneg fun k ↦ by linarith [(hp (a + 1 + k) (by omega)).2]
    | coe b =>
      unfold embeddedTransition
      dsimp
      split_ifs with hab
      · refine mul_nonneg (hp b (by omega)).1 (Finset.prod_nonneg fun k hk ↦ ?_)
        rw [Finset.mem_Ioo] at hk
        linarith [(hp k (by omega)).2]
      · exact le_rfl

/-! ### Stochasticity via telescoping partial products -/

private lemma prod_Ioo_add_one (p : ℕ → ℝ) (a m : ℕ) :
    ∏ k ∈ Finset.Ioo a (a + 1 + m), (1 - p k) =
      ∏ k ∈ Finset.range m, (1 - p (a + 1 + k)) := by
  have himg : Finset.Ioo a (a + 1 + m) = (Finset.range m).image (fun k ↦ a + 1 + k) := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨k - (a + 1), by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [himg, Finset.prod_image (fun i _ j _ h ↦ by omega)]

private lemma embeddedTransition_coe_add_one (p : ℕ → ℝ) (a m : ℕ) :
    embeddedTransition p (a : WithTop ℕ) ((a + 1 + m : ℕ) : WithTop ℕ) =
      (∏ k ∈ Finset.range m, (1 - p (a + 1 + k))) -
        (∏ k ∈ Finset.range (m + 1), (1 - p (a + 1 + k))) := by
  rw [embeddedTransition_coe_coe, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
    prod_Ioo_add_one, Finset.prod_range_succ]
  ring

private lemma sum_range_embeddedTransition (p : ℕ → ℝ) (a N : ℕ) :
    ∑ b ∈ Finset.range (a + 1 + N), embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ) =
      1 - ∏ k ∈ Finset.range N, (1 - p (a + 1 + k)) := by
  have hsplit : Finset.range (a + 1 + N) =
      Finset.range (a + 1) ∪ (Finset.range N).image (fun m ↦ a + 1 + m) := by
    ext b
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hb
      by_cases hba : b < a + 1
      · exact Or.inl hba
      · exact Or.inr ⟨b - (a + 1), by omega, by omega⟩
    · rintro (hb | ⟨m, hm, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range (a + 1)) ((Finset.range N).image (fun m ↦ a + 1 + m)) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [Finset.mem_range] at hb1
    rw [Finset.mem_image] at hb2
    rcases hb2 with ⟨m, _, rfl⟩
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero :
      ∑ b ∈ Finset.range (a + 1), embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ) = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    rw [embeddedTransition_coe_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rw [hzero, zero_add, Finset.sum_image (fun i _ j _ h ↦ by omega)]
  simp_rw [embeddedTransition_coe_add_one]
  rw [Finset.sum_range_sub' (fun m ↦ ∏ k ∈ Finset.range m, (1 - p (a + 1 + k))) N,
    Finset.prod_range_zero]

private lemma hasSum_withTop_of_nat {f : WithTop ℕ → ℝ} {s : ℝ}
    (hf : HasSum (fun n : ℕ ↦ f n) s) : HasSum f (f ⊤ + s) := by
  let g : WithTop ℕ → ℝ := fun x ↦ if x = ⊤ then 0 else f x
  have hsupp : ∀ x : WithTop ℕ, x ∉ Set.range ((↑) : ℕ → WithTop ℕ) → g x = 0 := by
    intro x hx
    cases x with
    | top => simp [g]
    | coe n => exact absurd ⟨n, rfl⟩ hx
  have hcomp : g ∘ ((↑) : ℕ → WithTop ℕ) = fun n : ℕ ↦ f n := by
    ext n
    simp [g]
  have hg : HasSum g s := by
    rw [← hcomp] at hf
    exact (WithTop.coe_injective.hasSum_iff hsupp).mp hf
  have hsingle : HasSum (fun x : WithTop ℕ ↦ if x = ⊤ then f ⊤ else 0) (f ⊤) :=
    hasSum_ite_eq (⊤ : WithTop ℕ) (f ⊤)
  have hsum : HasSum (fun x ↦ (if x = ⊤ then f ⊤ else 0) + g x) (f ⊤ + s) :=
    hsingle.add hg
  refine hsum.congr_fun fun x ↦ ?_
  cases x with
  | top => simp [g]
  | coe n => simp [g]

private lemma tsum_withTop_eq {f : WithTop ℕ → ℝ} (hf : Summable f) :
    ∑' x : WithTop ℕ, f x = f ⊤ + ∑' n : ℕ, f n := by
  have hnat : Summable (fun n : ℕ ↦ f n) := hf.comp_injective WithTop.coe_injective
  exact (hasSum_withTop_of_nat hnat.hasSum).tsum_eq

/-- For every finite state `a : ℕ`, the sum of one-step transition probabilities over all finite
destination states equals $1 - P(a, \infty)$. -/
theorem hasSum_embeddedTransition_nat {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (a : ℕ) :
    HasSum (fun b : ℕ ↦ embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ))
      (1 - embeddedTransition p (a : WithTop ℕ) ⊤) := by
  have hf0 : ∀ k : ℕ, 0 ≤ 1 - p (a + 1 + k) := fun k ↦ by linarith [(hp (a + 1 + k) (by omega)).2]
  have hf1 : ∀ k : ℕ, 1 - p (a + 1 + k) ≤ 1 := fun k ↦ by linarith [(hp (a + 1 + k) (by omega)).1]
  have hprod :
      HasProd (fun k : ℕ ↦ 1 - p (a + 1 + k)) (embeddedTransition p (a : WithTop ℕ) ⊤) := by
    rw [embeddedTransition_coe_top]
    exact (multipliable_of_nonneg_of_le_one hf0 hf1).hasProd
  have htend_sub : Tendsto
      (fun N : ℕ ↦
        ∑ b ∈ Finset.range (a + 1 + N), embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ))
      atTop (𝓝 (1 - embeddedTransition p (a : WithTop ℕ) ⊤)) := by
    simp_rw [sum_range_embeddedTransition]
    exact tendsto_const_nhds.sub hprod.tendsto_prod_nat
  have hnonneg : ∀ b : ℕ, 0 ≤ embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ) :=
    fun b ↦ embeddedTransition_nonneg hp a b
  have hmono : Monotone
      (fun M : ℕ ↦ ∑ b ∈ Finset.range M, embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ)) :=
    fun _ _ hmn ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ hnonneg _
  have htend : Tendsto
      (fun M : ℕ ↦ ∑ b ∈ Finset.range M, embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ))
      atTop (𝓝 (1 - embeddedTransition p (a : WithTop ℕ) ⊤)) := by
    let S : ℕ → ℝ :=
      fun M ↦ ∑ b ∈ Finset.range M, embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ)
    let L : ℝ := 1 - embeddedTransition p (a : WithTop ℕ) ⊤
    have hle_L : ∀ M : ℕ, S M ≤ L := by
      intro M
      have hsub_le : Tendsto (fun N : ℕ ↦ S (a + 1 + (N + M))) atTop (𝓝 L) :=
        htend_sub.comp (tendsto_add_atTop_nat M)
      exact ge_of_tendsto' hsub_le fun N ↦
        show S M ≤ S (a + 1 + (N + M)) from hmono (by omega)
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp htend_sub ε hε with ⟨N₀, hN₀⟩
    refine ⟨a + 1 + N₀, fun M hM ↦ ?_⟩
    have h1 : dist (S (a + 1 + N₀)) L < ε := hN₀ N₀ le_rfl
    rw [Real.dist_eq, abs_lt] at h1 ⊢
    have hSM_ge : S (a + 1 + N₀) ≤ S M := hmono hM
    have hSM_le : S M ≤ L := hle_L M
    constructor <;> linarith
  exact (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr htend

/-- For every finite state `a : ℕ`, $\sum_{b \in \mathbb{N}} P(a, b) = 1 - P(a, \infty)$. -/
theorem embeddedTransition_tsum_nat {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (a : ℕ) :
    ∑' b : ℕ, embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ) =
      1 - embeddedTransition p (a : WithTop ℕ) ⊤ :=
  (hasSum_embeddedTransition_nat hp a).tsum_eq

/-- For every state $i \in S$, `embeddedTransition p i` has sum `1` over `WithTop ℕ`. -/
theorem hasSum_embeddedTransition {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (i : WithTop ℕ) :
    HasSum (embeddedTransition p i) 1 := by
  cases i with
  | top =>
    have h0 : HasSum (fun b : ℕ ↦ embeddedTransition p ⊤ (b : WithTop ℕ)) 0 := by
      simp only [embeddedTransition_top_coe]
      exact hasSum_zero
    have hopt := hasSum_withTop_of_nat h0
    simpa using hopt
  | coe a =>
    have hopt := hasSum_withTop_of_nat (hasSum_embeddedTransition_nat hp a)
    simpa using hopt

/-- For every state $i \in S$, `embeddedTransition p i` is summable on `WithTop ℕ`. -/
theorem summable_embeddedTransition {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (i : WithTop ℕ) :
    Summable (embeddedTransition p i) :=
  (hasSum_embeddedTransition hp i).summable

/-- Row-stochasticity of the embedded transition kernel: $\sum_{j \in S} P(i, j) = 1$ for every
$i \in S$. -/
theorem embeddedTransition_stochastic {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (i : WithTop ℕ) : ∑' j : WithTop ℕ, embeddedTransition p i j = 1 :=
  (hasSum_embeddedTransition hp i).tsum_eq

/-! ### Total nonnegativity of the one-step transition matrix -/

private def orderMatrix (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of fun a b ↦ if a.1 < b.1 ∨ b.1 = N + 1 then 1 else 0

private lemma orderMatrix_isTotallyNonnegRect (N : ℕ) :
    (orderMatrix N).IsTotallyNonnegRect := by
  intro r
  induction r with
  | zero =>
    intro rows cols _ _
    simp
  | succ r ih =>
    cases r with
    | zero =>
      intro rows cols _ _
      rw [Matrix.det_fin_one]
      dsimp [orderMatrix]
      split_ifs <;> norm_num
    | succ m =>
      intro rows cols hrows hcols
      have h01_lt : (0 : Fin (m + 2)) < 1 := by simp
      have h01_ne : (0 : Fin (m + 2)) ≠ 1 := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      have hc01 : (cols 0).1 < (cols 1).1 := hcols h01_lt
      have hc1_le : (cols 1).1 ≤ N + 1 := Nat.lt_succ_iff.mp (cols 1).2
      have hc0_lt : (cols 0).1 < N + 1 := lt_of_lt_of_le hc01 hc1_le
      by_cases hcr : (cols 0).1 ≤ (rows 0).1
      · have hcol0 : ∀ α : Fin (m + 2), ((orderMatrix N).submatrix rows cols) α 0 = 0 := by
          intro α
          have hr0 : (rows 0).1 ≤ (rows α).1 := hrows.monotone (Fin.zero_le α)
          dsimp [orderMatrix]
          exact ite_eq_right_iff.mpr (fun h ↦ by omega)
        rw [Matrix.det_eq_zero_of_column_eq_zero 0 hcol0]
      · push Not at hcr
        by_cases hcr1 : (rows 1).1 < (cols 0).1
        · have hrow01 : ((orderMatrix N).submatrix rows cols) 0 =
              ((orderMatrix N).submatrix rows cols) 1 := by
            ext β
            have hc0β : (cols 0).1 ≤ (cols β).1 := hcols.monotone (Fin.zero_le β)
            dsimp [orderMatrix]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl (lt_of_lt_of_le hcr hc0β)) h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl (lt_of_lt_of_le hcr1 hc0β)) h)]
          rw [Matrix.det_zero_of_row_eq h01_ne hrow01]
        · push Not at hcr1
          rw [Matrix.det_succ_column_zero]
          have h00 : ((orderMatrix N).submatrix rows cols) 0 0 = 1 := by
            dsimp [orderMatrix]
            exact ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hcr) h)
          have hsucc0 : ∀ α : Fin (m + 1),
              ((orderMatrix N).submatrix rows cols) α.succ 0 = 0 := by
            intro α
            have hr1 : (rows 1).1 ≤ (rows α.succ).1 :=
              hrows.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le α))
            dsimp [orderMatrix]
            exact ite_eq_right_iff.mpr (fun h ↦ by omega)
          rw [Fin.sum_univ_succ]
          have hrest : ∑ x : Fin (m + 1),
              (-1 : ℝ) ^ x.succ.1 * ((orderMatrix N).submatrix rows cols) x.succ 0 *
                (((orderMatrix N).submatrix rows cols).submatrix x.succ.succAbove Fin.succ).det =
                  0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rw [hsucc0 x]
            ring
          rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul]
          have hsub : ((orderMatrix N).submatrix rows cols).submatrix
              (0 : Fin (m + 2)).succAbove Fin.succ =
              (orderMatrix N).submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := by
            ext a b
            rfl
          rw [hsub]
          exact ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ)

private noncomputable def truncKernel (N : ℕ) (q : ℕ → ℝ) (c : ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of fun a b ↦
    if a.1 ≤ N then
      if b.1 ≤ N then
        if a.1 < b.1 then q b.1 * ∏ k ∈ Finset.Ioo a.1 b.1, (1 - q k) else 0
      else
        (∏ k ∈ Finset.range (N + 1 - a.1), (1 - q (a.1 + 1 + k))) * c
    else
      if b.1 ≤ N then 0 else 1

private noncomputable def scaleLeft (N : ℕ) (q : ℕ → ℝ) (c : ℝ) (a : Fin (N + 2)) : ℝ :=
  if a.1 ≤ N then ∏ k ∈ Finset.Icc 1 a.1, (1 - q k)
  else (∏ k ∈ Finset.Icc 1 (N + 1), (1 - q k)) * c

private noncomputable def scaleRight (N : ℕ) (q : ℕ → ℝ) (c : ℝ) (b : Fin (N + 2)) : ℝ :=
  if b.1 = 0 then 1
  else if b.1 ≤ N then q b.1 * ∏ k ∈ Finset.Ioo 0 b.1, (1 - q k)
  else (∏ k ∈ Finset.Icc 1 (N + 1), (1 - q k)) * c

private lemma scaleLeft_pos {N : ℕ} {q : ℕ → ℝ} {c : ℝ}
    (hq : ∀ k ∈ Finset.Icc 1 (N + 1), 0 < q k ∧ q k < 1) (hc : 0 < c) (a : Fin (N + 2)) :
    0 < scaleLeft N q c a := by
  dsimp [scaleLeft]
  split_ifs with ha
  · refine Finset.prod_pos fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    linarith [(hq k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)).2]
  · refine mul_pos (Finset.prod_pos fun k hk ↦ ?_) hc
    linarith [(hq k hk).2]

private lemma scaleRight_pos {N : ℕ} {q : ℕ → ℝ} {c : ℝ}
    (hq : ∀ k ∈ Finset.Icc 1 (N + 1), 0 < q k ∧ q k < 1) (hc : 0 < c) (b : Fin (N + 2)) :
    0 < scaleRight N q c b := by
  dsimp [scaleRight]
  split_ifs with hb0 hbN
  · exact zero_lt_one
  · refine mul_pos (hq b.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      (Finset.prod_pos fun k hk ↦ ?_)
    rw [Finset.mem_Ioo] at hk
    linarith [(hq k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
  · refine mul_pos (Finset.prod_pos fun k hk ↦ ?_) hc
    linarith [(hq k hk).2]

private lemma prod_Ioo_zero_split (q : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∏ k ∈ Finset.Ioo 0 b, (1 - q k) =
      (∏ k ∈ Finset.Icc 1 a, (1 - q k)) * ∏ k ∈ Finset.Ioo a b, (1 - q k) := by
  have hunion : Finset.Ioo 0 b = Finset.Icc 1 a ∪ Finset.Ioo a b := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioo a b) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1
    rw [Finset.mem_Ioo] at hk2
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma prod_Icc_split_range (q : ℕ → ℝ) {a N : ℕ} (ha : a ≤ N) :
    ∏ k ∈ Finset.Icc 1 (N + 1), (1 - q k) =
      (∏ k ∈ Finset.Icc 1 a, (1 - q k)) * ∏ k ∈ Finset.range (N + 1 - a), (1 - q (a + 1 + k)) := by
  have hunion : Finset.Icc 1 (N + 1) =
      Finset.Icc 1 a ∪ (Finset.range (N + 1 - a)).image (fun k ↦ a + 1 + k) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hka : k ≤ a
      · exact Or.inl ⟨h1, hka⟩
      · exact Or.inr ⟨k - (a + 1), by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.Icc 1 a)
      ((Finset.range (N + 1 - a)).image (fun k ↦ a + 1 + k)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1
    rw [Finset.mem_image] at hk2
    rcases hk2 with ⟨j, _, rfl⟩
    omega
  rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun i _ j _ h ↦ by omega)]

private lemma truncKernel_eq_diagonal_mul {N : ℕ} {q : ℕ → ℝ} {c : ℝ}
    (hq : ∀ k ∈ Finset.Icc 1 (N + 1), 0 < q k ∧ q k < 1) (hc : 0 < c) :
    truncKernel N q c =
      Matrix.diagonal (fun a ↦ (scaleLeft N q c a)⁻¹) * orderMatrix N *
        Matrix.diagonal (scaleRight N q c) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hd1 : scaleLeft N q c a ≠ 0 := (scaleLeft_pos hq hc a).ne'
  dsimp [truncKernel, orderMatrix]
  have hb_lt : b.1 < N + 2 := b.2
  have ha_lt : a.1 < N + 2 := a.2
  by_cases ha : a.1 ≤ N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
    have hL : scaleLeft N q c a = ∏ k ∈ Finset.Icc 1 a.1, (1 - q k) := by
      dsimp [scaleLeft]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd ha h)
    by_cases hb : b.1 ≤ N
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      by_cases hab : a.1 < b.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hab) h), mul_one]
        have hR : scaleRight N q c b = q b.1 * ∏ k ∈ Finset.Ioo 0 b.1, (1 - q k) := by
          dsimp [scaleRight]
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
        rw [hR, prod_Ioo_zero_split q hab, ← hL]
        calc
          q b.1 * ∏ k ∈ Finset.Ioo a.1 b.1, (1 - q k)
            = (scaleLeft N q c a)⁻¹ *
                (scaleLeft N q c a * (q b.1 * ∏ k ∈ Finset.Ioo a.1 b.1, (1 - q k))) := by
              rw [inv_mul_cancel_left₀ hd1]
          _ = (scaleLeft N q c a)⁻¹ *
                (q b.1 * (scaleLeft N q c a * ∏ k ∈ Finset.Ioo a.1 b.1, (1 - q k))) := by
              ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), ite_eq_right_iff.mpr (fun h ↦ by omega)]
        ring
    · have hb_eq : b.1 = N + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hb_eq) h), mul_one]
      have hR : scaleRight N q c b = (∏ k ∈ Finset.Icc 1 (N + 1), (1 - q k)) * c := by
        dsimp [scaleRight]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      rw [hR, prod_Icc_split_range q ha, ← hL]
      calc
        (∏ k ∈ Finset.range (N + 1 - a.1), (1 - q (a.1 + 1 + k))) * c
          = (scaleLeft N q c a)⁻¹ *
              (scaleLeft N q c a *
                ((∏ k ∈ Finset.range (N + 1 - a.1), (1 - q (a.1 + 1 + k))) * c)) := by
            rw [inv_mul_cancel_left₀ hd1]
        _ = (scaleLeft N q c a)⁻¹ *
              ((scaleLeft N q c a *
                ∏ k ∈ Finset.range (N + 1 - a.1), (1 - q (a.1 + 1 + k))) * c) := by
            ring
  · have ha_eq : a.1 = N + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    by_cases hb : b.1 ≤ N
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h), ite_eq_right_iff.mpr (fun h ↦ by omega)]
      ring
    · have hb_eq : b.1 = N + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hb_eq) h), mul_one]
      have hL : scaleLeft N q c a = (∏ k ∈ Finset.Icc 1 (N + 1), (1 - q k)) * c := by
        dsimp [scaleLeft]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h ha)
      have hR : scaleRight N q c b = (∏ k ∈ Finset.Icc 1 (N + 1), (1 - q k)) * c := by
        dsimp [scaleRight]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      rw [← hL] at hR
      rw [hR, inv_mul_cancel₀ hd1]

private lemma truncKernel_isTotallyNonnegRect_of_strict {N : ℕ} {q : ℕ → ℝ} {c : ℝ}
    (hq : ∀ k ∈ Finset.Icc 1 (N + 1), 0 < q k ∧ q k < 1) (hc : 0 < c) :
    (truncKernel N q c).IsTotallyNonnegRect := by
  rw [truncKernel_eq_diagonal_mul hq hc]
  exact (Matrix.isTotallyNonnegRect_diagonal_mul_mul_diagonal_iff (orderMatrix N)
    (fun a ↦ inv_pos.mpr (scaleLeft_pos hq hc a)) (scaleRight_pos hq hc)).mpr
      (orderMatrix_isTotallyNonnegRect N)

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t : α ↦ ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t : α ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_truncKernel_entry (N : ℕ) (p : ℕ → ℝ) (c : ℝ)
    (a b : Fin (N + 2)) :
    Continuous fun t : ℝ ↦
      truncKernel N (fun k ↦ (1 - t) * p k + t * (1 / 2)) (c + t) a b := by
  dsimp [truncKernel]
  have haff : ∀ k : ℕ, Continuous fun t : ℝ ↦ (1 - t) * p k + t * (1 / 2) := fun k ↦
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  split_ifs with ha hb hab hb'
  · exact (haff b.1).mul (continuous_finset_prod' _ _ fun k _ ↦ continuous_const.sub (haff k))
  · exact continuous_const
  · exact (continuous_finset_prod' _ _ fun k _ ↦
      continuous_const.sub (haff (a.1 + 1 + k))).mul (continuous_const.add continuous_id)
  · exact continuous_const
  · exact continuous_const

private lemma continuous_det_of_entries {α : Type*} [TopologicalSpace α] {n : ℕ}
    {M : α → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, Continuous fun t : α ↦ M t i j) :
    Continuous fun t : α ↦ (M t).det := by
  simp_rw [Matrix.det_apply]
  refine continuous_finset_sum' _ _ fun σ _ ↦ Continuous.const_smul ?_ _
  exact continuous_finset_prod' _ _ fun i _ ↦ hM (σ i) i

private lemma truncKernel_isTotallyNonnegRect (N : ℕ) {p : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    (truncKernel N p c).IsTotallyNonnegRect := by
  intro r rows cols hrows hcols
  let perturb : ℝ → Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
    fun t ↦ truncKernel N (fun k ↦ (1 - t) * p k + t * (1 / 2)) (c + t)
  have hcont_det : Continuous fun t : ℝ ↦ ((perturb t).submatrix rows cols).det :=
    continuous_det_of_entries fun i j ↦ continuous_truncKernel_entry N p c (rows i) (cols j)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ ((perturb t).submatrix rows cols).det := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hq : ∀ k ∈ Finset.Icc 1 (N + 1),
        0 < (1 - t) * p k + t * (1 / 2) ∧ (1 - t) * p k + t * (1 / 2) < 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨hpk0, hpk1⟩ := hp k hk.1
      constructor <;> nlinarith
    exact truncKernel_isTotallyNonnegRect_of_strict hq (by linarith) hrows hcols
  have h0 : perturb 0 = truncKernel N p c := by
    ext a b
    dsimp [perturb, truncKernel]
    simp
  have htend : Tendsto (fun t : ℝ ↦ ((perturb t).submatrix rows cols).det)
      (𝓝[>] (0 : ℝ)) (𝓝 (((truncKernel N p c).submatrix rows cols).det)) := by
    rw [← h0]
    exact hcont_det.continuousWithinAt
  exact ge_of_tendsto htend hev

private def embedState (N : ℕ) : WithTop ℕ → Fin (N + 2)
  | some a => ⟨min a N, by omega⟩
  | none => ⟨N + 1, by omega⟩

private lemma strictMonoOn_embedState (N : ℕ) :
    StrictMonoOn (embedState N) {x : WithTop ℕ | ∀ a : ℕ, x = a → a ≤ N} := by
  intro x hx y hy hxy
  cases x with
  | top =>
    exact absurd hxy not_top_lt
  | coe a =>
    have ha : a ≤ N := hx a rfl
    cases y with
    | top =>
      dsimp [embedState]
      rw [Fin.lt_def]
      dsimp
      omega
    | coe b =>
      have hb : b ≤ N := hy b rfl
      have hab : a < b := WithTop.coe_lt_coe.mp hxy
      dsimp [embedState]
      rw [Fin.lt_def]
      dsimp
      omega

private lemma prod_range_mul_tprod_tail {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    {a N : ℕ} (ha : a ≤ N) :
    (∏ k ∈ Finset.range (N + 1 - a), (1 - p (a + 1 + k))) *
      (∏' k : ℕ, (1 - p (N + 2 + k))) = ∏' k : ℕ, (1 - p (a + 1 + k)) := by
  let f : ℕ → ℝ := fun k ↦ 1 - p (a + 1 + k)
  let g : ℕ → ℝ := fun k ↦ 1 - p (N + 2 + k)
  have hf0 : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by linarith [(hp (a + 1 + k) (by omega)).2]
  have hf1 : ∀ k : ℕ, f k ≤ 1 := fun k ↦ by linarith [(hp (a + 1 + k) (by omega)).1]
  have hg0 : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by linarith [(hp (N + 2 + k) (by omega)).2]
  have hg1 : ∀ k : ℕ, g k ≤ 1 := fun k ↦ by linarith [(hp (N + 2 + k) (by omega)).1]
  have hprod_f : HasProd f (∏' k : ℕ, f k) :=
    (multipliable_of_nonneg_of_le_one hf0 hf1).hasProd
  have hprod_g : HasProd g (∏' k : ℕ, g k) :=
    (multipliable_of_nonneg_of_le_one hg0 hg1).hasProd
  have hphi : Tendsto (fun M : ℕ ↦ (N + 1 - a) + M) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat (N + 1 - a)
  have ht1 : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.range ((N + 1 - a) + M), f k)
      atTop (𝓝 (∏' k : ℕ, f k)) :=
    hprod_f.tendsto_prod_nat.comp hphi
  have ht2 : Tendsto (fun M : ℕ ↦
      (∏ k ∈ Finset.range (N + 1 - a), f k) * ∏ k ∈ Finset.range M, g k)
      atTop (𝓝 ((∏ k ∈ Finset.range (N + 1 - a), f k) * ∏' k : ℕ, g k)) :=
    tendsto_const_nhds.mul hprod_g.tendsto_prod_nat
  have heq_seq : (fun M : ℕ ↦ ∏ k ∈ Finset.range ((N + 1 - a) + M), f k) =
      (fun M : ℕ ↦ (∏ k ∈ Finset.range (N + 1 - a), f k) * ∏ k ∈ Finset.range M, g k) := by
    ext M
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp [f, g]
    congr 2
    omega
  rw [heq_seq] at ht1
  exact tendsto_nhds_unique ht2 ht1

private lemma truncKernel_embedState_eq {N : ℕ} {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    {x y : WithTop ℕ} (hx : ∀ a : ℕ, x = a → a ≤ N) (hy : ∀ b : ℕ, y = b → b ≤ N) :
    truncKernel N p (∏' k : ℕ, (1 - p (N + 2 + k))) (embedState N x) (embedState N y) =
      embeddedTransition p x y := by
  cases x with
  | top =>
    cases y with
    | top =>
      dsimp [truncKernel, embedState]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        embeddedTransition_top_top]
    | coe b =>
      have hb : b ≤ N := hy b rfl
      dsimp [truncKernel, embedState]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.min_le_right b N) h),
        embeddedTransition_top_coe]
  | coe a =>
    have ha : a ≤ N := hx a rfl
    cases y with
    | top =>
      dsimp [truncKernel, embedState]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.min_le_right a N) h),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        embeddedTransition_coe_top]
      simpa [Nat.min_eq_left ha] using prod_range_mul_tprod_tail hp ha
    | coe b =>
      have hb : b ≤ N := hy b rfl
      dsimp [truncKernel, embedState]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.min_le_right a N) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.min_le_right b N) h),
        embeddedTransition_coe_coe]
      simp [Nat.min_eq_left ha, Nat.min_eq_left hb]

/-- Total nonnegativity of the one-step transition kernel on `WithTop ℕ`: every finite minor with
strictly increasing row and column indices has nonnegative determinant. -/
theorem embeddedTransition_isTotallyNonneg {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) :
    (Matrix.of fun i j ↦ embeddedTransition p i j).IsTotallyNonnegRect := by
  intro r rows cols hrows hcols
  let finVals : Finset ℕ :=
    (Finset.univ.biUnion fun a : Fin r ↦ (rows a).toFinset) ∪
      (Finset.univ.biUnion fun b : Fin r ↦ (cols b).toFinset)
  let N : ℕ := finVals.sup id
  have hrows_le : ∀ a : Fin r, ∀ x : ℕ, rows a = x → x ≤ N := by
    intro a x hax
    have hx : x ∈ finVals :=
      Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by
          rw [hax]
          exact Option.mem_toFinset.mpr rfl⟩)
    exact Finset.le_sup (f := id) hx
  have hcols_le : ∀ b : Fin r, ∀ y : ℕ, cols b = y → y ≤ N := by
    intro b y hby
    have hy : y ∈ finVals :=
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by
          rw [hby]
          exact Option.mem_toFinset.mpr rfl⟩)
    exact Finset.le_sup (f := id) hy
  have hrows_emb : StrictMono (embedState N ∘ rows) :=
    fun a₁ a₂ ha ↦ strictMonoOn_embedState N (hrows_le a₁) (hrows_le a₂) (hrows ha)
  have hcols_emb : StrictMono (embedState N ∘ cols) :=
    fun b₁ b₂ hb ↦ strictMonoOn_embedState N (hcols_le b₁) (hcols_le b₂) (hcols hb)
  have hsub : (Matrix.of fun i j ↦ embeddedTransition p i j).submatrix rows cols =
      (truncKernel N p (∏' k : ℕ, (1 - p (N + 2 + k)))).submatrix
        (embedState N ∘ rows) (embedState N ∘ cols) := by
    ext a b
    exact (truncKernel_embedState_eq hp (hrows_le a) (hcols_le b)).symm
  rw [hsub]
  exact truncKernel_isTotallyNonnegRect N hp
    (tprod_nonneg fun k ↦ by linarith [(hp (N + 2 + k) (by omega)).2]) hrows_emb hcols_emb

/-! ### Multistep transition kernel and preservation of total nonnegativity -/

/-- $n$-step transition kernel $P^n(i, j)$ on `WithTop ℕ` defined inductively by
$P^0(i, j) = \delta_{i, j}$ and $P^{n+1}(i, j) = \sum_{k \in S} P(i, k)\,P^n(k, j)$. -/
noncomputable def embeddedTransitionPow (p : ℕ → ℝ) (n : ℕ) : WithTop ℕ → WithTop ℕ → ℝ :=
  Nat.rec (fun i j ↦ if i = j then 1 else 0)
    (fun _ prev i j ↦ ∑' k : WithTop ℕ, embeddedTransition p i k * prev k j) n

/-- Zero-step transition kernel equals the Kronecker delta on `WithTop ℕ`. -/
@[simp]
theorem embeddedTransitionPow_zero (p : ℕ → ℝ) (i j : WithTop ℕ) :
    embeddedTransitionPow p 0 i j = if i = j then 1 else 0 := by
  unfold embeddedTransitionPow
  rfl

/-- Chapman–Kolmogorov one-step recurrence for `embeddedTransitionPow`. -/
@[simp]
theorem embeddedTransitionPow_succ (p : ℕ → ℝ) (n : ℕ) (i j : WithTop ℕ) :
    embeddedTransitionPow p (n + 1) i j =
      ∑' k : WithTop ℕ, embeddedTransition p i k * embeddedTransitionPow p n k j := by
  unfold embeddedTransitionPow
  rfl

/-- Unfolding formula for `embeddedTransitionPow`. -/
theorem embeddedTransitionPow_def (p : ℕ → ℝ) (n : ℕ) (i j : WithTop ℕ) :
    embeddedTransitionPow p n i j =
      match n with
      | 0 => if i = j then 1 else 0
      | m + 1 => ∑' k : WithTop ℕ, embeddedTransition p i k * embeddedTransitionPow p m k j := by
  cases n with
  | zero => exact embeddedTransitionPow_zero p i j
  | succ m => exact embeddedTransitionPow_succ p m i j

/-- Every entry of the $n$-step transition kernel is nonnegative. -/
theorem embeddedTransitionPow_nonneg {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (n : ℕ) (i j : WithTop ℕ) : 0 ≤ embeddedTransitionPow p n i j := by
  induction n generalizing i with
  | zero =>
    rw [embeddedTransitionPow_zero]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [embeddedTransitionPow_succ]
    exact tsum_nonneg fun k ↦ mul_nonneg (embeddedTransition_nonneg hp i k) (ih k)

/-- Every entry of the $n$-step transition kernel is at most `1`, and each row has sum `1`. -/
theorem hasSum_embeddedTransitionPow {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (n : ℕ) (i : WithTop ℕ) : HasSum (embeddedTransitionPow p n i) 1 := by
  induction n generalizing i with
  | zero =>
    have hsingle : HasSum (fun j : WithTop ℕ ↦ if j = i then (1 : ℝ) else 0) 1 :=
      hasSum_ite_eq i 1
    refine hsingle.congr_fun fun j ↦ ?_
    rw [embeddedTransitionPow_zero]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  | succ n ih =>
    let F : WithTop ℕ → WithTop ℕ → ℝ :=
      fun k j ↦ embeddedTransition p i k * embeddedTransitionPow p n k j
    have hf_nonneg : ∀ k j : WithTop ℕ, 0 ≤ F k j :=
      fun k j ↦ mul_nonneg (embeddedTransition_nonneg hp i k)
        (embeddedTransitionPow_nonneg hp n k j)
    have hf_summ_j : ∀ k : WithTop ℕ, Summable (fun j : WithTop ℕ ↦ F k j) :=
      fun k ↦ (ih k).summable.mul_left _
    have h_outer : Summable (fun k : WithTop ℕ ↦ ∑' j : WithTop ℕ, F k j) := by
      have heq : (fun k : WithTop ℕ ↦ ∑' j : WithTop ℕ, F k j) = embeddedTransition p i := by
        ext k
        dsimp [F]
        rw [tsum_mul_left, (ih k).tsum_eq, mul_one]
      rw [heq]
      exact summable_embeddedTransition hp i
    have hprod_summ : Summable (fun q : WithTop ℕ × WithTop ℕ ↦ F q.1 q.2) :=
      (summable_prod_of_nonneg fun q ↦ hf_nonneg q.1 q.2).mpr ⟨hf_summ_j, h_outer⟩
    have hswap_summ : Summable (fun q : WithTop ℕ × WithTop ℕ ↦ F q.2 q.1) :=
      (Equiv.prodComm (WithTop ℕ) (WithTop ℕ)).summable_iff.mpr hprod_summ
    have hf_summ_k : ∀ j : WithTop ℕ, Summable (fun k : WithTop ℕ ↦ F k j) :=
      fun j ↦ hswap_summ.comp_injective (i := fun k : WithTop ℕ ↦ (j, k))
        fun _ _ h ↦ (Prod.mk.inj h).2
    have hsumm_res : Summable (embeddedTransitionPow p (n + 1) i) := by
      have hres : Summable (fun j : WithTop ℕ ↦ ∑' k : WithTop ℕ, F k j) :=
        ((summable_prod_of_nonneg fun q ↦ hf_nonneg q.2 q.1).mp hswap_summ).2
      exact hres.congr fun j ↦ (embeddedTransitionPow_succ p n i j).symm
    rw [hsumm_res.hasSum_iff]
    simp_rw [embeddedTransitionPow_succ]
    change (∑' j : WithTop ℕ, ∑' k : WithTop ℕ, F k j) = 1
    rw [← hswap_summ.tsum_comm' hf_summ_k hf_summ_j]
    have heq : (fun k : WithTop ℕ ↦ ∑' j : WithTop ℕ, F k j) = embeddedTransition p i := by
      ext k
      dsimp [F]
      rw [tsum_mul_left, (ih k).tsum_eq, mul_one]
    rw [heq]
    exact embeddedTransition_stochastic hp i

/-- Row-stochasticity of the $n$-step transition kernel: $\sum_{j \in S} P^n(i, j) = 1$. -/
theorem embeddedTransitionPow_stochastic {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (n : ℕ) (i : WithTop ℕ) : ∑' j : WithTop ℕ, embeddedTransitionPow p n i j = 1 :=
  (hasSum_embeddedTransitionPow hp n i).tsum_eq

private lemma strictMono_eq_of_image_eq {α : Type*} [LinearOrder α] {r : ℕ}
    {f g : Fin r → α} (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  ext a
  rcases a with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let a : Fin r := ⟨k, hk⟩
    have hfa_mem : f a ∈ Finset.univ.image g :=
      himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)
    rcases Finset.mem_image.mp hfa_mem with ⟨b, _, hgb⟩
    have hga_mem : g a ∈ Finset.univ.image f :=
      himg.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ a)
    rcases Finset.mem_image.mp hga_mem with ⟨c, _, hfc⟩
    have hba : a ≤ b := by
      by_contra hlt
      push Not at hlt
      have heq : f b = g b := ih b.1 hlt b.2
      rw [← heq] at hgb
      exact hlt.ne (hf.injective hgb)
    have hca : a ≤ c := by
      by_contra hlt
      push Not at hlt
      have heq : f c = g c := ih c.1 hlt c.2
      rw [heq] at hfc
      exact hlt.ne (hg.injective hfc)
    exact le_antisymm (hfc ▸ hf.monotone hca) (hgb ▸ hg.monotone hba)

private def liftState (M : ℕ) (m : Fin (M + 2)) : WithTop ℕ :=
  if m.1 ≤ M then (m.1 : WithTop ℕ) else ⊤

private lemma strictMono_liftState (M : ℕ) : StrictMono (liftState M) := by
  intro a b hab
  have ha : a.1 < M + 2 := a.2
  have hb : b.1 < M + 2 := b.2
  dsimp [liftState]
  split_ifs with haM hbM hbM
  · exact WithTop.coe_lt_coe.mpr hab
  · exact WithTop.coe_lt_top a.1
  · omega
  · omega

private lemma sum_liftState_eq (M : ℕ) (g : WithTop ℕ → ℝ) :
    ∑ m : Fin (M + 2), g (liftState M m) = g ⊤ + ∑ k ∈ Finset.range (M + 1), g k := by
  rw [Fin.sum_univ_castSucc]
  have hlast : g (liftState M (Fin.last (M + 1))) = g ⊤ := by
    dsimp [liftState]
    rw [ite_eq_right_iff.mpr (by simp)]
  have hinit : ∑ i : Fin (M + 1), g (liftState M i.castSucc) =
      ∑ k ∈ Finset.range (M + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [liftState]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp i.2) h)]
  rw [hlast, hinit, add_comm]

private lemma tendsto_sum_liftState {g : WithTop ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun M : ℕ ↦ ∑ m : Fin (M + 2), g (liftState M m))
      atTop (𝓝 (∑' k : WithTop ℕ, g k)) := by
  have hnat : Summable (fun k : ℕ ↦ g k) := hg.comp_injective WithTop.coe_injective
  have hphi : Tendsto (fun M : ℕ ↦ M + 1) atTop atTop := tendsto_add_atTop_nat 1
  simp_rw [sum_liftState_eq]
  rw [tsum_withTop_eq hg]
  exact tendsto_const_nhds.add (hnat.hasSum.tendsto_sum_nat.comp hphi)

/-- Total nonnegativity of the $n$-step transition kernel on `WithTop ℕ` for all $n \in
\mathbb{N}$. -/
theorem embeddedTransitionPow_isTotallyNonneg {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (n : ℕ) : (Matrix.of fun i j ↦ embeddedTransitionPow p n i j).IsTotallyNonnegRect := by
  induction n with
  | zero =>
    intro r rows cols hrows hcols
    by_cases hrc : rows = cols
    · subst hrc
      have hid :
          ((Matrix.of fun i j ↦ embeddedTransitionPow p 0 i j).submatrix rows rows) = 1 := by
        ext a b
        simp [Matrix.one_apply, hrows.injective.eq_iff]
      rw [hid, Matrix.det_one]
      exact zero_le_one
    · have himg_ne : Finset.univ.image rows ≠ Finset.univ.image cols :=
        fun h ↦ hrc (strictMono_eq_of_image_eq hrows hcols h)
      have hcard : (Finset.univ.image rows).card = (Finset.univ.image cols).card := by
        rw [Finset.card_image_of_injective _ hrows.injective,
          Finset.card_image_of_injective _ hcols.injective]
      have hnot_sub : ¬ (Finset.univ.image rows ⊆ Finset.univ.image cols) :=
        fun hsub ↦ himg_ne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨x, hx_r, hx_not_c⟩
      rcases Finset.mem_image.mp hx_r with ⟨a₀, _, rfl⟩
      have hrow0 : ∀ b : Fin r,
          ((Matrix.of fun i j ↦ embeddedTransitionPow p 0 i j).submatrix rows cols) a₀ b = 0 := by
        intro b
        have hne : rows a₀ ≠ cols b :=
          fun h ↦ hx_not_c (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h.symm⟩)
        simp [embeddedTransitionPow_zero, hne]
      rw [Matrix.det_eq_zero_of_row_eq_zero a₀ hrow0]
  | succ n ih =>
    intro r rows cols hrows hcols
    let truncL (M : ℕ) : Matrix (Fin r) (Fin (M + 2)) ℝ :=
      Matrix.of fun a m ↦ embeddedTransition p (rows a) (liftState M m)
    let truncR (M : ℕ) : Matrix (Fin (M + 2)) (Fin r) ℝ :=
      Matrix.of fun m b ↦ embeddedTransitionPow p n (liftState M m) (cols b)
    have hnonneg_prod : ∀ M : ℕ, 0 ≤ (truncL M * truncR M).det := by
      intro M
      have hL : (truncL M).IsTotallyNonnegRect :=
        (embeddedTransition_isTotallyNonneg hp).submatrix hrows (strictMono_liftState M)
      have hR : (truncR M).IsTotallyNonnegRect :=
        ih.submatrix (strictMono_liftState M) hcols
      exact (hL.mul hR) strictMono_id strictMono_id
    have htend_entry : ∀ a b : Fin r,
        Tendsto (fun M : ℕ ↦ (truncL M * truncR M) a b) atTop
          (𝓝 (((Matrix.of fun i j ↦
            embeddedTransitionPow p (n + 1) i j).submatrix rows cols) a b)) := by
      intro a b
      have hsumm : Summable (fun k : WithTop ℕ ↦
          embeddedTransition p (rows a) k * embeddedTransitionPow p n k (cols b)) := by
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (embeddedTransition_nonneg hp _ _)
            (embeddedTransitionPow_nonneg hp n _ _))
          (fun k ↦ mul_le_of_le_one_right (embeddedTransition_nonneg hp _ _)
            (((hasSum_embeddedTransitionPow hp n k).summable.le_tsum (cols b)
              fun m _ ↦ embeddedTransitionPow_nonneg hp n k m).trans_eq
                (hasSum_embeddedTransitionPow hp n k).tsum_eq))
          (by simpa using summable_embeddedTransition hp (rows a))
      have hpoint : ∀ M : ℕ, (truncL M * truncR M) a b =
          ∑ m : Fin (M + 2),
            embeddedTransition p (rows a) (liftState M m) *
              embeddedTransitionPow p n (liftState M m) (cols b) := by
        intro M
        simp [truncL, truncR, Matrix.mul_apply]
      simp_rw [hpoint, Matrix.submatrix_apply, Matrix.of_apply, embeddedTransitionPow_succ]
      exact tendsto_sum_liftState hsumm
    have htend_mat : Tendsto (fun M : ℕ ↦ truncL M * truncR M) atTop
        (𝓝 ((Matrix.of fun i j ↦ embeddedTransitionPow p (n + 1) i j).submatrix rows cols)) :=
      tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ htend_entry a b
    have hcont_det : Continuous fun M : Matrix (Fin r) (Fin r) ℝ ↦ M.det :=
      continuous_det_of_entries fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    exact ge_of_tendsto' ((hcont_det.tendsto _).comp htend_mat) hnonneg_prod

/-! ### Source erratum witness for Eq. `(def.embedded.chain.poissonbinom)` -/

/-- Literal evaluation of Eq. `(def.embedded.chain.poissonbinom)` (`myopic_20251225.tex:224`),
which sets $P(i, j) = 0$ whenever $i \le j$. -/
noncomputable def literalEmbeddedTransition (p : ℕ → ℝ) (i j : WithTop ℕ) : ℝ :=
  if i ≤ j then 0
  else match (i : Option ℕ), (j : Option ℕ) with
    | some a, some b => if a < b then p b * ∏ k ∈ Finset.Ioo a b, (1 - p k) else 0
    | some a, none => ∏' k : ℕ, (1 - p (a + 1 + k))
    | none, some _ => 0
    | none, none => 1

/-- Counterexample showing that the literal $i \le j$ zero-branch in Eq.
`(def.embedded.chain.poissonbinom)` fails row-stochasticity at $\infty$ and misassigns
$P(0, 1) = 0 \ne p_1$ even for strictly positive success probabilities $p_k \in (0, 1)$. -/
theorem exists_literal_le_formula_not_stochastic :
    ∃ p : ℕ → ℝ, (∀ k ≥ 1, 0 < p k ∧ p k < 1) ∧
      (∑' j : WithTop ℕ, literalEmbeddedTransition p ⊤ j) ≠ 1 ∧
      literalEmbeddedTransition p (0 : ℕ) (1 : ℕ) ≠ p 1 := by
  refine ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · have hzero : ∀ j : WithTop ℕ, literalEmbeddedTransition (fun _ ↦ 1 / 2) ⊤ j = 0 := by
      intro j
      cases j <;> simp [literalEmbeddedTransition]
    simp_rw [hzero]
    simp
  · simp [literalEmbeddedTransition]

end

end Papers.arxiv_2411_07103
