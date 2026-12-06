module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "A note about the discrete
   Riesz potential on $\mathbb{Z}^n$", arXiv:2407.15262, https://arxiv.org/abs/2407.15262.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHardySpace.Atoms
public import PaperLib.Analysis.DiscreteHardySpace.RieszPotential

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.MeanInequalities

/-!
# Preliminaries on Multiple Series, Maximal Operators, and $J_\gamma$ on $\mathbb{Z}^n$

Formalization (under standard Lean axioms) of Section 1 definitions and Section 2 preliminaries of
Pablo Rocha, *A note about the discrete Riesz potential on $\mathbb{Z}^n$* (`arXiv:2407.15262`),
`A_note_Riesz_pot_on_Zn.tex` (lines 100–301):

1. **Section 1 carrier bridges**: Eq. `(\ref{Riesz potential})`
   (`discreteRieszPotential_eq_tsum_ne`) and Definition 1.1 (`isDiscreteAtom_iff_paper`).
2. **Section 2 multiple series**: `linfLatticeNorm`, `quadraticPartialSum`,
   `IsQuadraticallyConvergent`, Remark 2.1 `(\ref{bound series})` (`iteratedCubeSum`,
   `sum_discreteSymmCube_zero_eq_iteratedCubeSum`, `remark_bound_series`), `circularBallFinset`,
   `circularPartialSum`, `IsCircularlyConvergent`, equivalence under absolute convergence
   (`isQuadraticallyConvergent_norm_iff_summable`, `isCircularlyConvergent_norm_iff_summable`,
   `tendsto_quadraticPartialSum_of_summable`, `tendsto_circularPartialSum_of_summable`), and
   non-equivalence without absolute convergence
   (`exists_quadraticallyConvergent_not_circularlyConvergent`).
3. **Lemma 2.2 (`\ref{series}`) & Eqs. `(\ref{estimate norm})`–`(\ref{multinomial ineq})`**:
   `estimate_norm_l1_le_mul_l2`, `multinomial_ineq_prod_max_le`,
   `quadraticPartialSum_inv_latticeNorm_le`, `summable_inv_latticeNorm_series`, and
   `tsum_inv_latticeNorm_series_le`.
4. **Theorem 2.3 (`\ref{maximal}`), Eq. `(\ref{fract max})`, and Proposition 2.4
   (`\ref{fract max 2}`)**: `discreteCenteredMaximalENorm`, `discreteCenteredMaximal`,
   `discreteFractionalMaximal_zero_eq_centeredMaximal`, `discreteCenteredMaximal_weak_one_one`,
   `discreteCenteredMaximal_lp_bound` ($1 < p \le \infty$),
   `discreteCenteredMaximal_lp_bound_ofReal`, `discreteFractionalMaximal_pointwise_le`, and
   `discreteFractionalMaximal_lp_lq`.
5. **Proposition 2.5 (`\ref{op J}`)**: `discreteUnitRieszOp`, `discreteUnitRieszOp_eq_tsum_max`,
   `discreteUnitRieszOp_eq_add_rieszPotential`, and `discreteUnitRieszOp_lp_lq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15262

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Section 1 Carrier Bridges -/

/-- Punctured-lattice series representation of $I_\alpha$:
$(I_\alpha b)(j) = \sum_{i \in \mathbb{Z}^n \setminus \{j\}} b(i) / |i - j|^{n - \alpha}$. -/
theorem discreteRieszPotential_eq_tsum_ne {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteRieszPotential α b j =
      ∑' i : {i : Fin n → ℤ // i ≠ j},
        b i.1 / ((latticeNorm (i.1 - j) ^ ((n : ℝ) - α) : ℝ) : ℂ) := by
  rw [discreteRieszPotential_def, ← tsum_subtype_eq_of_support_subset (s := {i | i ≠ j})
    fun i hi hij ↦ Function.mem_support.mp hi (by simp [hij])]
  refine tsum_congr fun i ↦ ?_
  simp only [discreteRieszKernel_def, sub_ne_zero.mpr i.2, ↓reduceIte]
  rw [show α - (n : ℝ) = -((n : ℝ) - α) by ring, Real.rpow_neg (latticeNorm_nonneg (i.1 - j)),
    Complex.ofReal_inv, inv_mul_eq_div]

/-- Equivalence between `MeasureTheory.IsDiscreteAtom` and the $(p, \infty, d_p)$-atom conditions
`(a1)`–`(a3)` of Definition 1.1. -/
theorem isDiscreteAtom_iff_paper {n : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ}
    {a : (Fin n → ℤ) → ℂ} :
    IsDiscreteAtom p k₀ m a ↔
      Function.support a ⊆ (discreteSymmCube k₀ m : Set (Fin n → ℤ)) ∧
      eLpNorm a ⊤ Measure.count ≤
        ENNReal.ofReal (((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p))) ∧
      (∀ β : Fin n → ℕ, ∑ l : Fin n, β l ≤ Nat.floor ((n : ℝ) * (p⁻¹ - 1)) →
        ∑ j ∈ discreteSymmCube k₀ m, (∏ l : Fin n, (j l : ℂ) ^ β l) * a j = 0) := by
  have hpos : 0 < ((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (discreteSymmCube_nonempty k₀ m).card_pos) _
  rw [isDiscreteAtom_iff, eLpNorm_top_count_eq_iSup]
  refine and_congr ⟨fun h j hj ↦ by_contra fun hnot ↦ hj (h j hnot),
    fun h j hnot ↦ by_contra fun hj ↦ hnot (h hj)⟩ (and_congr ?_ ?_)
  · rw [iSup_le_iff]
    exact forall_congr' fun j ↦ by rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hpos.le]
  · simp_rw [discreteAtomOrder_def, latticeMultiPow_def]

/-! ### 2. Multiple Series: Quadratic and Circular Convergence -/

/-- The $\ell^\infty$ norm $|k|_\infty = \max_{1 \le l \le n} |k_l|$ on $\mathbb{Z}^n$. -/
def linfLatticeNorm {n : ℕ} (k : Fin n → ℤ) : ℕ := Finset.univ.sup fun l ↦ (k l).natAbs

/-- Unfolding formula for `linfLatticeNorm`. -/
theorem linfLatticeNorm_def {n : ℕ} (k : Fin n → ℤ) :
    linfLatticeNorm k = Finset.univ.sup fun l ↦ (k l).natAbs := by rfl

@[simp]
theorem linfLatticeNorm_zero {n : ℕ} : linfLatticeNorm (0 : Fin n → ℤ) = 0 := by
  simp [linfLatticeNorm_def]

/-- Membership in `discreteSymmCube 0 N` is equivalent to $|k|_\infty \le N$. -/
theorem mem_discreteSymmCube_zero_iff_linfLatticeNorm_le {n N : ℕ} {k : Fin n → ℤ} :
    k ∈ discreteSymmCube (0 : Fin n → ℤ) N ↔ linfLatticeNorm k ≤ N := by
  rw [mem_discreteSymmCube_iff_abs, linfLatticeNorm_def, Finset.sup_le_iff]
  exact forall_congr' fun l ↦ by
    simp only [Finset.mem_univ, forall_const, Pi.zero_apply, sub_zero]
    exact ⟨fun h ↦ by zify; exact h, fun h ↦ by zify at h; exact h⟩

/-- The $N$-th quadratic partial sum $S_N = \sum_{|k|_\infty \le N} b(k)$ on $\mathbb{Z}^n$. -/
noncomputable def quadraticPartialSum {n : ℕ} (b : (Fin n → ℤ) → ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ discreteSymmCube 0 N, b k

/-- Unfolding formula for `quadraticPartialSum`. -/
theorem quadraticPartialSum_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (N : ℕ) :
    quadraticPartialSum b N = ∑ k ∈ discreteSymmCube 0 N, b k := by rfl

/-- Quadratic convergence of $\sum_{k \in \mathbb{Z}^n} b(k)$, i.e. existence of
$\lim_{N \to \infty} S_N$. -/
def IsQuadraticallyConvergent {n : ℕ} (b : (Fin n → ℤ) → ℂ) : Prop :=
  ∃ L : ℂ, Tendsto (quadraticPartialSum b) atTop (𝓝 L)

/-- Unfolding equivalence for `IsQuadraticallyConvergent`. -/
@[simp]
theorem isQuadraticallyConvergent_iff {n : ℕ} {b : (Fin n → ℤ) → ℂ} :
    IsQuadraticallyConvergent b ↔ ∃ L : ℂ, Tendsto (quadraticPartialSum b) atTop (𝓝 L) := by
  rfl

/-- Unfolding formula for `IsQuadraticallyConvergent`. -/
theorem isQuadraticallyConvergent_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    IsQuadraticallyConvergent b ↔ ∃ L : ℂ, Tendsto (quadraticPartialSum b) atTop (𝓝 L) := by
  rfl

/-- Iterated symmetric cube sum $\sum_{|k_n| \le N} \cdots \sum_{|k_1| \le N} b(k_1, \dots, k_n)$
on $\mathbb{Z}^n$. -/
def iteratedCubeSum : {n : ℕ} → (N : ℕ) → ((Fin n → ℤ) → ℝ) → ℝ
  | 0, _, b => b 0
  | _ + 1, N, b =>
      ∑ kLast ∈ discreteSymmInterval 0 N,
        iteratedCubeSum N (fun kInit ↦ b (Fin.snoc kInit kLast))

/-- Base-dimension evaluation of `iteratedCubeSum`. -/
@[simp]
theorem iteratedCubeSum_zero (N : ℕ) (b : (Fin 0 → ℤ) → ℝ) :
    iteratedCubeSum N b = b 0 := by rfl

/-- Recursive step for `iteratedCubeSum` peeling the last coordinate $k_{m+1}$. -/
@[simp]
theorem iteratedCubeSum_succ {m : ℕ} (N : ℕ) (b : (Fin (m + 1) → ℤ) → ℝ) :
    iteratedCubeSum N b =
      ∑ kLast ∈ discreteSymmInterval 0 N,
        iteratedCubeSum N (fun kInit ↦ b (Fin.snoc kInit kLast)) := by rfl

/-- Exact Fubini identity equating the sum over $|k|_\infty \le N$ with `iteratedCubeSum N b`. -/
theorem sum_discreteSymmCube_zero_eq_iteratedCubeSum {n : ℕ} (N : ℕ) (b : (Fin n → ℤ) → ℝ) :
    ∑ k ∈ discreteSymmCube 0 N, b k = iteratedCubeSum N b := by
  induction n with
  | zero =>
    rw [show discreteSymmCube (0 : Fin 0 → ℤ) N = {0} by ext k; simp [Subsingleton.elim k 0],
      Finset.sum_singleton, iteratedCubeSum_zero]
  | succ m ih =>
    rw [iteratedCubeSum_succ]; simp_rw [← ih]; rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨kLast, kInit⟩ hp
      rw [Finset.mem_product] at hp; rw [mem_discreteSymmCube]
      exact Fin.lastCases (by simpa using hp.1) fun l ↦
        by simpa using mem_discreteSymmCube.mp hp.2 l
    · rintro ⟨a₁, f₁⟩ _ ⟨a₂, f₂⟩ _ h
      exact Prod.ext (by simpa using congrArg (fun g : Fin (m + 1) → ℤ ↦ g (Fin.last m)) h)
        (funext fun l ↦ by simpa using congrArg (fun g : Fin (m + 1) → ℤ ↦ g l.castSucc) h)
    · intro k hk
      refine ⟨(k (Fin.last m), Fin.init k), Finset.mem_product.mpr ⟨?_, ?_⟩, Fin.snoc_init_self k⟩
      · simpa using mem_discreteSymmCube.mp hk (Fin.last m)
      · exact mem_discreteSymmCube.mpr fun l ↦ by
          simpa [Fin.init] using mem_discreteSymmCube.mp hk l.castSucc

/-- Remark 2.1 (`\ref{bound series}`): nonnegativity and iterated-sum bound for quadratic partial
sums of a nonnegative sequence. -/
theorem remark_bound_series {n : ℕ} {b : (Fin n → ℤ) → ℝ} (hb : ∀ k, 0 ≤ b k) (N : ℕ) :
    0 ≤ ∑ k ∈ discreteSymmCube 0 N, b k ∧
      ∑ k ∈ discreteSymmCube 0 N, b k ≤ iteratedCubeSum N b :=
  ⟨Finset.sum_nonneg fun k _ ↦ hb k, (sum_discreteSymmCube_zero_eq_iteratedCubeSum N b).le⟩

/-- The discrete Euclidean ball $\{k \in \mathbb{Z}^n : |k| \le N\}$ as a `Finset`. -/
noncomputable def circularBallFinset (n N : ℕ) : Finset (Fin n → ℤ) :=
  (discreteSymmCube 0 N).filter fun k ↦ latticeNorm k ≤ (N : ℝ)

/-- Membership in `circularBallFinset n N` is equivalent to $|k| \le N$. -/
@[simp]
theorem mem_circularBallFinset {n N : ℕ} {k : Fin n → ℤ} :
    k ∈ circularBallFinset n N ↔ latticeNorm k ≤ (N : ℝ) := by
  rw [circularBallFinset, Finset.mem_filter, and_iff_right_iff_imp]
  intro hk; rw [mem_discreteSymmCube_iff_abs]; intro l; simp only [Pi.zero_apply, sub_zero]
  exact_mod_cast (abs_coord_le_latticeNorm k l).trans hk

/-- The $N$-th circular partial sum $\widetilde{S}_N = \sum_{|k| \le N} b(k)$ on
$\mathbb{Z}^n$. -/
noncomputable def circularPartialSum {n : ℕ} (b : (Fin n → ℤ) → ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ circularBallFinset n N, b k

/-- Unfolding formula for `circularPartialSum`. -/
theorem circularPartialSum_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (N : ℕ) :
    circularPartialSum b N = ∑ k ∈ circularBallFinset n N, b k := by rfl

/-- Circular convergence of $\sum_{k \in \mathbb{Z}^n} b(k)$, i.e. existence of
$\lim_{N \to \infty} \widetilde{S}_N$. -/
def IsCircularlyConvergent {n : ℕ} (b : (Fin n → ℤ) → ℂ) : Prop :=
  ∃ L : ℂ, Tendsto (circularPartialSum b) atTop (𝓝 L)

/-- Unfolding equivalence for `IsCircularlyConvergent`. -/
@[simp]
theorem isCircularlyConvergent_iff {n : ℕ} {b : (Fin n → ℤ) → ℂ} :
    IsCircularlyConvergent b ↔ ∃ L : ℂ, Tendsto (circularPartialSum b) atTop (𝓝 L) := by
  rfl

/-- Unfolding formula for `IsCircularlyConvergent`. -/
theorem isCircularlyConvergent_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    IsCircularlyConvergent b ↔ ∃ L : ℂ, Tendsto (circularPartialSum b) atTop (𝓝 L) := by
  rfl

private lemma tendsto_discreteSymmCube_zero_atTop (n : ℕ) :
    Tendsto (fun N : ℕ ↦ discreteSymmCube (0 : Fin n → ℤ) N) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ discreteSymmCube_mono 0 h) fun s ↦
    ⟨s.sup linfLatticeNorm, fun _ hk ↦
      mem_discreteSymmCube_zero_iff_linfLatticeNorm_le.mpr (Finset.le_sup hk)⟩

private lemma tendsto_circularBallFinset_atTop (n : ℕ) :
    Tendsto (circularBallFinset n) atTop atTop :=
  tendsto_atTop_atTop_of_monotone
    (fun _ _ hMN _ hk ↦ mem_circularBallFinset.mpr
      ((mem_circularBallFinset.mp hk).trans (by exact_mod_cast hMN)))
    fun s ↦ ⟨s.sup fun k ↦ Nat.ceil (latticeNorm k), fun k hk ↦ mem_circularBallFinset.mpr
      ((Nat.le_ceil (latticeNorm k)).trans
        (by exact_mod_cast Finset.le_sup (f := fun j ↦ Nat.ceil (latticeNorm j)) hk))⟩

/-- If $b : \mathbb{Z}^n \to \mathbb{C}$ is summable, its quadratic partial sums $S_N$ converge to
$\sum_{k \in \mathbb{Z}^n} b(k)$. -/
theorem tendsto_quadraticPartialSum_of_summable {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : Summable b) :
    Tendsto (quadraticPartialSum b) atTop (𝓝 (∑' k, b k)) :=
  (show Tendsto (fun s : Finset (Fin n → ℤ) ↦ ∑ k ∈ s, b k) atTop (𝓝 (∑' k, b k)) by
    simpa [HasSum, SummationFilter.unconditional_filter] using hb.hasSum).comp
    (tendsto_discreteSymmCube_zero_atTop n)

/-- If $b : \mathbb{Z}^n \to \mathbb{C}$ is summable, its circular partial sums $\widetilde{S}_N$
converge to $\sum_{k \in \mathbb{Z}^n} b(k)$. -/
theorem tendsto_circularPartialSum_of_summable {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : Summable b) :
    Tendsto (circularPartialSum b) atTop (𝓝 (∑' k, b k)) :=
  (show Tendsto (fun s : Finset (Fin n → ℤ) ↦ ∑ k ∈ s, b k) atTop (𝓝 (∑' k, b k)) by
    simpa [HasSum, SummationFilter.unconditional_filter] using hb.hasSum).comp
    (tendsto_circularBallFinset_atTop n)

/-- Absolute quadratic convergence is equivalent to unconditional summability of $b$. -/
theorem isQuadraticallyConvergent_norm_iff_summable {n : ℕ} {b : (Fin n → ℤ) → ℂ} :
    IsQuadraticallyConvergent (fun k ↦ (‖b k‖ : ℂ)) ↔ Summable b := by
  refine ⟨?_, fun hb ↦ ⟨_, tendsto_quadraticPartialSum_of_summable
    (Complex.summable_ofReal.mpr hb.norm)⟩⟩
  rintro ⟨L, hL⟩
  have hre : Tendsto (fun N : ℕ ↦ ∑ k ∈ discreteSymmCube (0 : Fin n → ℤ) N, ‖b k‖)
      atTop (𝓝 L.re) :=
    ((Complex.continuous_re.tendsto L).comp hL).congr fun N ↦ by simp [quadraticPartialSum_def]
  rw [← summable_norm_iff]
  refine summable_of_sum_le (c := L.re) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  obtain ⟨N, hN⟩ := ((tendsto_discreteSymmCube_zero_atTop n).eventually
    (Filter.eventually_ge_atTop s)).exists
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ norm_nonneg _).trans
    (ge_of_tendsto hre ((Filter.eventually_ge_atTop N).mono fun _ hM ↦
      Finset.sum_le_sum_of_subset_of_nonneg (discreteSymmCube_mono 0 hM)
        fun _ _ _ ↦ norm_nonneg _))

/-- Absolute circular convergence is equivalent to unconditional summability of $b$. -/
theorem isCircularlyConvergent_norm_iff_summable {n : ℕ} {b : (Fin n → ℤ) → ℂ} :
    IsCircularlyConvergent (fun k ↦ (‖b k‖ : ℂ)) ↔ Summable b := by
  refine ⟨?_, fun hb ↦ ⟨_, tendsto_circularPartialSum_of_summable
    (Complex.summable_ofReal.mpr hb.norm)⟩⟩
  rintro ⟨L, hL⟩
  have hre : Tendsto (fun N : ℕ ↦ ∑ k ∈ circularBallFinset n N, ‖b k‖) atTop (𝓝 L.re) :=
    ((Complex.continuous_re.tendsto L).comp hL).congr fun N ↦ by simp [circularPartialSum_def]
  rw [← summable_norm_iff]
  refine summable_of_sum_le (c := L.re) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  obtain ⟨N, hN⟩ := ((tendsto_circularBallFinset_atTop n).eventually
    (Filter.eventually_ge_atTop s)).exists
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ norm_nonneg _).trans ?_
  refine ge_of_tendsto hre ((Filter.eventually_ge_atTop N).mono fun _ hM ↦ ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk ↦ mem_circularBallFinset.mpr
      ((mem_circularBallFinset.mp hk).trans (by exact_mod_cast hM)))
    fun _ _ _ ↦ norm_nonneg _

/-- Non-equivalence of quadratic and circular convergence without absolute convergence: on
$\mathbb{Z}^2$, $b(k_1, k_2) = 1$ for $k_1 = k_2 \ge 1$, $-1$ for $k_1 \ge 1$ and $k_2 = 0$, and
$0$ otherwise satisfies $S_N = 0$ for all $N \in \mathbb{N}$ (hence is quadratically convergent),
whereas $\widetilde{S}_{2M} \le -M / 2$ for $M \ge 3$ (hence is not circularly convergent). -/
theorem exists_quadraticallyConvergent_not_circularlyConvergent :
    ∃ b : (Fin 2 → ℤ) → ℂ, IsQuadraticallyConvergent b ∧ ¬ IsCircularlyConvergent b := by
  let pD : ℕ → Fin 2 → ℤ := fun m i ↦ if i = 0 then (m + 1 : ℤ) else (m + 1 : ℤ)
  let pA : ℕ → Fin 2 → ℤ := fun m i ↦ if i = 0 then (m + 1 : ℤ) else 0
  let b : (Fin 2 → ℤ) → ℂ := fun k ↦
    if 1 ≤ k 0 ∧ k 1 = k 0 then 1 else if 1 ≤ k 0 ∧ k 1 = 0 then -1 else 0
  have hpD_inj : Function.Injective pD := fun a c h ↦ by
    have h0 := congrArg (fun f : Fin 2 → ℤ ↦ f 0) h; simp only [pD, ↓reduceIte] at h0; omega
  have hpA_inj : Function.Injective pA := fun a c h ↦ by
    have h0 := congrArg (fun f : Fin 2 → ℤ ↦ f 0) h; simp only [pA, ↓reduceIte] at h0; omega
  refine ⟨b, ⟨0, tendsto_const_nhds.congr' ?_⟩, ?_⟩
  · filter_upwards with N
    symm; rw [quadraticPartialSum_def]
    let sD := (Finset.range N).image pD
    let sA := (Finset.range N).image pA
    have hdisj : Disjoint sD sA := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨c, _, hc⟩
      have h1 := congrArg (fun f : Fin 2 → ℤ ↦ f 1) hc
      simp only [pD, pA, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at h1; omega
    have hsub : sD ∪ sA ⊆ discreteSymmCube (0 : Fin 2 → ℤ) N := fun x hx ↦ by
      rw [mem_discreteSymmCube]
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
        rw [Finset.mem_range] at ha; intro l; rw [mem_discreteSymmInterval]
        by_cases hl : l = 0 <;> (simp only [pD, hl, ↓reduceIte, Pi.zero_apply]; omega)
      · rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
        rw [Finset.mem_range] at ha; intro l; rw [mem_discreteSymmInterval]
        by_cases hl : l = 0 <;> (simp only [pA, hl, ↓reduceIte, Pi.zero_apply]; omega)
    have hzero : ∀ k ∈ discreteSymmCube (0 : Fin 2 → ℤ) N, k ∉ sD ∪ sA → b k = 0 := by
      intro k hk hnot
      have hk0 := mem_discreteSymmInterval.mp (mem_discreteSymmCube.mp hk 0)
      simp only [Pi.zero_apply, zero_sub, zero_add] at hk0
      by_cases h1 : 1 ≤ k 0 ∧ k 1 = k 0
      · exfalso; apply hnot; refine Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(k 0).toNat - 1, Finset.mem_range.mpr (by omega), funext fun l ↦ ?_⟩)
        fin_cases l
        · change (if (0 : Fin 2) = 0 then (((k 0).toNat - 1 : ℕ) + 1 : ℤ) else _) = k 0; omega
        · change (if (1 : Fin 2) = 0 then _ else (((k 0).toNat - 1 : ℕ) + 1 : ℤ)) = k 1
          simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; omega
      · by_cases h2 : 1 ≤ k 0 ∧ k 1 = 0
        · exfalso; apply hnot; refine Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(k 0).toNat - 1, Finset.mem_range.mpr (by omega), funext fun l ↦ ?_⟩)
          fin_cases l
          · change (if (0 : Fin 2) = 0 then (((k 0).toNat - 1 : ℕ) + 1 : ℤ) else 0) = k 0; omega
          · change (if (1 : Fin 2) = 0 then _ else (0 : ℤ)) = k 1
            simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, h2.2]
        · simp only [b, h1, h2, ↓reduceIte]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ hpD_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hpA_inj h), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm1 : (1 : ℤ) ≤ (m : ℤ) + 1 := by omega
    have hne : ¬ ((0 : ℤ) = (m : ℤ) + 1) := by omega
    have hvD : b (pD m) = 1 := by
      simp only [b, pD, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hm1, and_self]
    have hvA : b (pA m) = -1 := by
      simp only [b, pA, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hm1, hne,
        and_false, and_self]
    rw [hvD, hvA, add_neg_cancel]
  · rintro ⟨L, hL⟩
    have hre := ((Complex.continuous_re.tendsto L).comp hL).eventually
      (Ioi_mem_nhds (by linarith : L.re - 1 < L.re))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hre
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * |L.re| + 4)
    let M : ℕ := max (max N₀ M₀) 3
    have hgt : L.re - 1 < (circularPartialSum b (2 * M)).re :=
      hN₀ (2 * M) (by
        have : N₀ ≤ M := (le_max_left N₀ M₀).trans (le_max_left _ 3)
        omega)
    have hlarge : 2 * |L.re| + 4 < (M : ℝ) :=
      hM₀.trans_le (by exact_mod_cast (le_max_right N₀ M₀).trans (le_max_left _ 3))
    let sD_ball := (Finset.range (3 * M / 2)).image pD
    let sA_ball := (Finset.range (2 * M)).image pA
    have hdisj2 : Disjoint sD_ball sA_ball := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨c, _, hc⟩
      have h1 := congrArg (fun f : Fin 2 → ℤ ↦ f 1) hc
      simp only [pD, pA, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at h1; omega
    have hsA_sub : sA_ball ⊆ circularBallFinset 2 (2 * M) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [Finset.mem_range] at ha; rw [mem_circularBallFinset, latticeNorm_def,
        PaperLib.Lattice.cast_latticeNormSq, Fin.sum_univ_two]
      simp only [pA, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Int.cast_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Int.cast_add,
        Int.cast_natCast, Int.cast_one]
      rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1)]
      have ha_le : (a : ℝ) + 1 ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ 2 * M)
      exact ha_le
    have hD_bound : ∀ k ∈ circularBallFinset 2 (2 * M),
        1 ≤ k 0 ∧ k 1 = k 0 → k ∈ sD_ball := fun k hk h1 ↦ by
      have hk_ball := mem_circularBallFinset.mp hk
      have hsq : 2 * (k 0 : ℝ) ^ 2 ≤ ((2 * M : ℕ) : ℝ) ^ 2 := by
        have hnsq := latticeNorm_sq k
        rw [PaperLib.Lattice.cast_latticeNormSq, Fin.sum_univ_two] at hnsq
        have hk1R : (k 1 : ℝ) = (k 0 : ℝ) := by exact_mod_cast h1.2
        rw [hk1R] at hnsq
        have hle := pow_le_pow_left₀ (latticeNorm_nonneg k) hk_ball 2
        linarith
      have hlt : (k 0).toNat ≤ 3 * M / 2 := by
        by_contra hge
        have hgeZ : ((3 * M / 2 + 1 : ℕ) : ℤ) ≤ k 0 := by omega
        have hgeR : (((3 * M / 2 + 1 : ℕ) : ℤ) : ℝ) ≤ (k 0 : ℝ) := Int.cast_mono hgeZ
        have hdiv : 3 * M ≤ 2 * (3 * M / 2 + 1) := by omega
        have hdivR : (3 : ℝ) * (M : ℝ) ≤ 2 * (((3 * M / 2 + 1 : ℕ) : ℤ) : ℝ) := by
          exact_mod_cast hdiv
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        push_cast at hsq
        nlinarith
      refine Finset.mem_image.mpr ⟨(k 0).toNat - 1, Finset.mem_range.mpr (by omega),
        funext fun l ↦ ?_⟩
      fin_cases l
      · change (if (0 : Fin 2) = 0 then (((k 0).toNat - 1 : ℕ) + 1 : ℤ) else _) = k 0; omega
      · change (if (1 : Fin 2) = 0 then _ else (((k 0).toNat - 1 : ℕ) + 1 : ℤ)) = k 1
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; omega
    have hre_le : ∀ k ∈ circularBallFinset 2 (2 * M),
        (b k).re ≤ (if k ∈ sD_ball then (1 : ℝ) else 0) +
          (if k ∈ sA_ball then (-1 : ℝ) else 0) := fun k hk ↦ by
      by_cases h1 : 1 ≤ k 0 ∧ k 1 = k 0
      · have hmemD := hD_bound k hk h1
        have hnotA := Finset.disjoint_left.mp hdisj2 hmemD
        have hb1 : b k = 1 := ite_eq_left h1
        simp only [hb1, Complex.one_re, hmemD, hnotA, ↓reduceIte, add_zero, le_refl]
      · by_cases h2 : 1 ≤ k 0 ∧ k 1 = 0
        · have hlZ : |k 0| ≤ (2 * M : ℤ) := by
            exact_mod_cast (abs_coord_le_latticeNorm k 0).trans (mem_circularBallFinset.mp hk)
          have hlo : -(2 * M : ℤ) ≤ k 0 ∧ k 0 ≤ (2 * M : ℤ) := abs_le.mp hlZ
          have hmemA : k ∈ sA_ball := Finset.mem_image.mpr
            ⟨(k 0).toNat - 1, Finset.mem_range.mpr (by omega), funext fun l ↦ by
              fin_cases l
              · change (if (0 : Fin 2) = 0 then (((k 0).toNat - 1 : ℕ) + 1 : ℤ) else 0) = k 0
                omega
              · change (if (1 : Fin 2) = 0 then _ else (0 : ℤ)) = k 1
                simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, h2.2]⟩
          have hnotD := Finset.disjoint_right.mp hdisj2 hmemA
          have hb2 : b k = -1 := by dsimp only [b]; rw [ite_eq_right h1, ite_eq_left h2]
          simp only [hb2, Complex.neg_re, Complex.one_re, hnotD, hmemA, ↓reduceIte, zero_add,
            le_refl]
        · have hnotD : k ∉ sD_ball := fun hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩
            exact h1 ⟨by simp only [pD, ↓reduceIte]; omega,
              by simp only [pD, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]⟩
          have hnotA : k ∉ sA_ball := fun hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩
            exact h2 ⟨by simp only [pA, ↓reduceIte]; omega,
              by simp only [pA, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]⟩
          simp only [b, h1, h2, ↓reduceIte, Complex.zero_re, hnotD, hnotA, add_zero, le_refl]
    have hsum_le : (circularPartialSum b (2 * M)).re ≤
        ((3 * M / 2 : ℕ) : ℝ) - ((2 * M : ℕ) : ℝ) := by
      rw [circularPartialSum_def, Complex.re_sum]
      calc
        ∑ k ∈ circularBallFinset 2 (2 * M), (b k).re
          ≤ ∑ k ∈ circularBallFinset 2 (2 * M),
              ((if k ∈ sD_ball then (1 : ℝ) else 0) +
                (if k ∈ sA_ball then (-1 : ℝ) else 0)) := Finset.sum_le_sum hre_le
        _ ≤ (∑ k ∈ sD_ball, (1 : ℝ)) + ∑ k ∈ sA_ball, (-1 : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
            refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun _ _ _ ↦ zero_le_one) ?_
            rw [Finset.inter_eq_right.mpr hsA_sub]
        _ = ((3 * M / 2 : ℕ) : ℝ) - ((2 * M : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.sum_const,
              Finset.card_image_of_injective _ hpD_inj, Finset.card_image_of_injective _ hpA_inj,
              Finset.card_range, Finset.card_range]
            simp [sub_eq_add_neg]
    have hnat1 : 3 * M / 2 + M / 2 ≤ 2 * M := by omega
    have hnat1R : ((3 * M / 2 : ℕ) : ℝ) + ((M / 2 : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
      exact_mod_cast hnat1
    have hnat2 : M ≤ 2 * (M / 2) + 1 := by omega
    have hnat2R : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat2
    linarith [neg_abs_le L.re]

/-! ### 3. Convergence of $\sum_{k \in \mathbb{Z}^n \setminus \{0\}} |k|^{-(n + \varepsilon)}$ -/

/-- Coordinate $\ell^1$–$\ell^2$ estimate $|k_1| + \cdots + |k_n| \le n |k|$ on $\mathbb{Z}^n$. -/
theorem estimate_norm_l1_le_mul_l2 {n : ℕ} (k : Fin n → ℤ) :
    ∑ l : Fin n, |(k l : ℝ)| ≤ (n : ℝ) * latticeNorm k :=
  sum_abs_coord_le_mul_latticeNorm k

/-- Coordinate product lower-bound estimate: for any $n \in \mathbb{N}$, $\varepsilon > 0$, and
$k \in \mathbb{Z}^n \setminus \{0\}$,
$\prod_{l=1}^n \max(1, |k_l|^{1 + \varepsilon / n}) \le
(\sum_{l=1}^n |k_l|)^{n + \varepsilon}$. -/
theorem multinomial_ineq_prod_max_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) {k : Fin n → ℤ} (hk : k ≠ 0) :
    ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ (1 + ε / (n : ℝ))) ≤
      (∑ l : Fin n, |(k l : ℝ)|) ^ ((n : ℝ) + ε) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim (hk (Subsingleton.elim k 0))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1_nonneg : 0 ≤ 1 + ε / (n : ℝ) := by positivity
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin n, k l₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hk (funext hall)
  set S : ℝ := ∑ l : Fin n, |(k l : ℝ)|
  have hS1 : 1 ≤ S := (show (1 : ℝ) ≤ |(k l₀ : ℝ)| by exact_mod_cast Int.one_le_abs hl₀).trans
    (Finset.single_le_sum (f := fun l : Fin n ↦ |(k l : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l₀))
  calc
    ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ (1 + ε / (n : ℝ)))
      ≤ ∏ _l : Fin n, S ^ (1 + ε / (n : ℝ)) := by
        gcongr with l
        exact max_le (Real.one_le_rpow hS1 hp1_nonneg) (Real.rpow_le_rpow (abs_nonneg _)
          (Finset.single_le_sum (f := fun j : Fin n ↦ |(k j : ℝ)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)) hp1_nonneg)
    _ = S ^ ((n : ℝ) + ε) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (zero_le_one.trans hS1)]
        congr 1; field_simp [hn_pos.ne']

private lemma sum_discreteSymmInterval_even_le (N : ℕ) {g : ℤ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (heven : ∀ z, g (-z) = g z) :
    ∑ z ∈ discreteSymmInterval 0 N, g z ≤ 2 * (g 0 + ∑ k₁ ∈ Finset.Icc 1 N, g k₁) := by
  let posS : Finset ℤ := (Finset.Icc 1 N).image fun k : ℕ ↦ (k : ℤ)
  let negS : Finset ℤ := (Finset.Icc 1 N).image fun k : ℕ ↦ -(k : ℤ)
  have hdisj : Disjoint posS negS := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [posS, negS, Finset.mem_image, Finset.mem_Icc] at hx1 hx2
    rcases hx1 with ⟨a, ⟨_, _⟩, rfl⟩; rcases hx2 with ⟨b, ⟨_, _⟩, _⟩; omega
  have h0_not : (0 : ℤ) ∉ posS ∪ negS := by
    simp only [posS, negS, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨a, ⟨_, _⟩, _⟩ | ⟨b, ⟨_, _⟩, _⟩) <;> omega
  have hdecomp : discreteSymmInterval 0 N = insert 0 (posS ∪ negS) := by
    ext t
    simp only [mem_discreteSymmInterval, zero_sub, zero_add, Finset.mem_insert,
      Finset.mem_union, posS, negS, Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨_, _⟩ ↦ ?_, by rintro (rfl | ⟨k, ⟨_, _⟩, rfl⟩ | ⟨k, ⟨_, _⟩, rfl⟩) <;> omega⟩
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inr (Or.inr ⟨t.natAbs, ⟨by omega, by omega⟩, by omega⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨t.natAbs, ⟨by omega, by omega⟩, by omega⟩)
  have hpos : ∑ z ∈ posS, g z = ∑ k₁ ∈ Finset.Icc 1 N, g k₁ :=
    Finset.sum_image (fun a _ b _ h ↦ by omega)
  have hneg : ∑ z ∈ negS, g z = ∑ k₁ ∈ Finset.Icc 1 N, g k₁ := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ heven k
  rw [hdecomp, Finset.sum_insert h0_not, Finset.sum_union hdisj, hpos, hneg]
  linarith [hg 0]

private lemma iteratedCubeSum_prod_eq {n : ℕ} (N : ℕ) (g : ℤ → ℝ) :
    iteratedCubeSum (n := n) N (fun k : Fin n → ℤ ↦ ∏ l : Fin n, g (k l)) =
      (∑ z ∈ discreteSymmInterval 0 N, g z) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [iteratedCubeSum_succ]
    have hstep : ∀ z : ℤ,
        iteratedCubeSum N
            (fun kInit : Fin m → ℤ ↦ ∏ l : Fin (m + 1), g (Fin.snoc (α := fun _ ↦ ℤ) kInit z l)) =
          g z * (∑ w ∈ discreteSymmInterval 0 N, g w) ^ m := fun z ↦ by
      have hfn : (fun kInit : Fin m → ℤ ↦
          ∏ l : Fin (m + 1), g (Fin.snoc (α := fun _ ↦ ℤ) kInit z l)) =
            fun kInit ↦ g z * ∏ l : Fin m, g (kInit l) :=
        funext fun kInit ↦ by rw [Fin.prod_univ_castSucc]; simp [mul_comm]
      rw [hfn, ← sum_discreteSymmCube_zero_eq_iteratedCubeSum, ← Finset.mul_sum,
        sum_discreteSymmCube_zero_eq_iteratedCubeSum, ih]
    simp_rw [hstep, ← Finset.sum_mul, pow_succ']

/-- Explicit quadratic partial-sum estimate for
$\sum_{0 < |k|_\infty \le N} |k|^{-(n + \varepsilon)}$ when $n \ge 1$ and $\varepsilon > 0$. -/
theorem quadraticPartialSum_inv_latticeNorm_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) :
    ∑ k ∈ (discreteSymmCube (0 : Fin n → ℤ) N).erase 0, latticeNorm k ^ (-((n : ℝ) + ε)) ≤
      (2 : ℝ) ^ n * (n : ℝ) ^ ((n : ℝ) + ε) *
        (1 + ∑ k₁ ∈ Finset.Icc 1 N, (k₁ : ℝ) ^ (-(1 + ε / (n : ℝ)))) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set p1 : ℝ := 1 + ε / (n : ℝ)
  have hp1_pos : 0 < p1 := by positivity
  let g : ℤ → ℝ := fun z ↦ (max (1 : ℝ) (|(z : ℝ)| ^ p1))⁻¹
  have hg_nn : ∀ z : ℤ, 0 ≤ g z := fun _ ↦ inv_nonneg.mpr (le_max_of_le_left zero_le_one)
  have hpt : ∀ k ∈ (discreteSymmCube (0 : Fin n → ℤ) N).erase 0,
      latticeNorm k ^ (-((n : ℝ) + ε)) ≤ (n : ℝ) ^ ((n : ℝ) + ε) * ∏ l : Fin n, g (k l) := by
    intro k hk
    have hkne : k ≠ 0 := Finset.ne_of_mem_erase hk
    have hnorm_pos : 0 < latticeNorm k := latticeNorm_pos_iff.mpr hkne
    have hprod_le : ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) ≤
        (n : ℝ) ^ ((n : ℝ) + ε) * latticeNorm k ^ ((n : ℝ) + ε) := by
      rw [← Real.mul_rpow hn_pos.le hnorm_pos.le]
      exact (multinomial_ineq_prod_max_le hε hkne).trans
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (estimate_norm_l1_le_mul_l2 k) (by positivity))
    have hprod_pos : 0 < ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) :=
      Finset.prod_pos fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hdiv : (n : ℝ) ^ (-((n : ℝ) + ε)) * ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) ≤
        latticeNorm k ^ ((n : ℝ) + ε) := by
      rw [Real.rpow_neg hn_pos.le]
      exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', one_mul])
    have hinv := inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hn_pos _) hprod_pos) hdiv
    rwa [mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg, ← Real.rpow_neg hnorm_pos.le,
      ← Finset.prod_inv_distrib] at hinv
  have h1d : ∑ z ∈ discreteSymmInterval 0 N, g z ≤
      2 * (1 + ∑ k₁ ∈ Finset.Icc 1 N, (k₁ : ℝ) ^ (-p1)) := by
    refine (sum_discreteSymmInterval_even_le N hg_nn (fun z ↦ by simp [g])).trans_eq ?_
    have hg0 : g 0 = 1 := by simp [g, Real.zero_rpow hp1_pos.ne']
    have hgIcc : ∑ k₁ ∈ Finset.Icc 1 N, g k₁ = ∑ k₁ ∈ Finset.Icc 1 N, (k₁ : ℝ) ^ (-p1) :=
      Finset.sum_congr rfl fun k₁ hk₁ ↦ by
        have hk₁_ge : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk₁).1
        dsimp only [g]
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k₁),
          max_eq_right (Real.one_le_rpow hk₁_ge hp1_pos.le),
          Real.rpow_neg (Nat.cast_nonneg k₁)]
    rw [hg0, hgIcc]
  calc
    ∑ k ∈ (discreteSymmCube (0 : Fin n → ℤ) N).erase 0, latticeNorm k ^ (-((n : ℝ) + ε))
      ≤ ∑ k ∈ discreteSymmCube (0 : Fin n → ℤ) N,
          (n : ℝ) ^ ((n : ℝ) + ε) * ∏ l : Fin n, g (k l) :=
        (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ ↦
            mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Finset.prod_nonneg fun _ _ ↦ hg_nn _))
    _ = (n : ℝ) ^ ((n : ℝ) + ε) * (∑ z ∈ discreteSymmInterval 0 N, g z) ^ n := by
        rw [← Finset.mul_sum, sum_discreteSymmCube_zero_eq_iteratedCubeSum,
          iteratedCubeSum_prod_eq]
    _ ≤ (n : ℝ) ^ ((n : ℝ) + ε) * (2 * (1 + ∑ k₁ ∈ Finset.Icc 1 N, (k₁ : ℝ) ^ (-p1))) ^ n := by
        gcongr
    _ = (2 : ℝ) ^ n * (n : ℝ) ^ ((n : ℝ) + ε) *
          (1 + ∑ k₁ ∈ Finset.Icc 1 N, (k₁ : ℝ) ^ (-p1)) ^ n := by rw [mul_pow]; ring

/-- Lemma 2.2 (`\ref{series}`): convergence of
$\sum_{k \in \mathbb{Z}^n \setminus \{0\}} |k|^{-(n + \varepsilon)}$ for every $\varepsilon > 0$,
unconditionally on the punctured lattice and in the quadratic and circular partial-sum senses. -/
theorem summable_inv_latticeNorm_series (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : {k : Fin n → ℤ // k ≠ 0} ↦ latticeNorm k.1 ^ (-((n : ℝ) + ε))) ∧
      IsQuadraticallyConvergent
        (fun k : Fin n → ℤ ↦
          if k = 0 then (0 : ℂ) else ((latticeNorm k ^ (-((n : ℝ) + ε)) : ℝ) : ℂ)) ∧
      IsCircularlyConvergent
        (fun k : Fin n → ℤ ↦
          if k = 0 then (0 : ℂ) else ((latticeNorm k ^ (-((n : ℝ) + ε)) : ℝ) : ℂ)) := by
  have hreal : Summable fun k : Fin n → ℤ ↦
      if k = 0 then (0 : ℝ) else latticeNorm k ^ (-((n : ℝ) + ε)) := by
    simpa [neg_add] using summable_inv_latticeNorm_rpow n hε
  have hsub : Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦ latticeNorm k.1 ^ (-((n : ℝ) + ε)) :=
    (hreal.subtype fun k ↦ k ≠ 0).congr fun k ↦ ite_eq_right_iff.mpr fun hk ↦ False.elim (k.2 hk)
  have hcomp : Summable fun k : Fin n → ℤ ↦
      if k = 0 then (0 : ℂ) else ((latticeNorm k ^ (-((n : ℝ) + ε)) : ℝ) : ℂ) :=
    (Complex.summable_ofReal.mpr hreal).congr fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
  exact ⟨hsub, ⟨_, tendsto_quadraticPartialSum_of_summable hcomp⟩,
    ⟨_, tendsto_circularPartialSum_of_summable hcomp⟩⟩

/-- Infinite-series upper bound for
$\sum_{k \in \mathbb{Z}^n \setminus \{0\}} |k|^{-(n + \varepsilon)}$ obtained by letting
$N \to \infty$ in `quadraticPartialSum_inv_latticeNorm_le` for $n \ge 1$ and $\varepsilon > 0$. -/
theorem tsum_inv_latticeNorm_series_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∑' k : {k : Fin n → ℤ // k ≠ 0}, latticeNorm k.1 ^ (-((n : ℝ) + ε)) ≤
      (2 : ℝ) ^ n * (n : ℝ) ^ ((n : ℝ) + ε) *
        (1 + ∑' k₁ : ℕ, ((k₁ + 1 : ℕ) : ℝ) ^ (-(1 + ε / (n : ℝ)))) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set p1 : ℝ := 1 + ε / (n : ℝ)
  have hp_shift : Summable fun k₁ : ℕ ↦ ((k₁ + 1 : ℕ) : ℝ) ^ (-p1) :=
    (Real.summable_nat_rpow.mpr (by linarith [div_pos hε hn_pos])).comp_injective
      Nat.succ_injective
  let f : (Fin n → ℤ) → ℝ := fun k ↦ if k = 0 then 0 else latticeNorm k ^ (-((n : ℝ) + ε))
  have hf_summ : Summable f := by simpa [f, neg_add] using summable_inv_latticeNorm_rpow n hε
  have htsum_eq :
      (∑' k : {k : Fin n → ℤ // k ≠ 0}, latticeNorm k.1 ^ (-((n : ℝ) + ε))) = ∑' k, f k := by
    rw [← tsum_subtype_eq_of_support_subset (f := f) (s := {k | k ≠ 0})
      fun k hk hk0 ↦ Function.mem_support.mp hk (by simp [f, hk0])]
    exact tsum_congr fun k ↦ by simp [f, k.2]
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ discreteSymmCube 0 N, f k) atTop (𝓝 (∑' k, f k)) :=
    (show Tendsto (fun s : Finset (Fin n → ℤ) ↦ ∑ k ∈ s, f k) atTop (𝓝 (∑' k, f k)) by
      simpa [HasSum, SummationFilter.unconditional_filter] using hf_summ.hasSum).comp
      (tendsto_discreteSymmCube_zero_atTop n)
  rw [htsum_eq]
  refine le_of_tendsto' htend fun N ↦ ?_
  have herase : ∑ k ∈ discreteSymmCube 0 N, f k =
      ∑ k ∈ (discreteSymmCube (0 : Fin n → ℤ) N).erase 0, latticeNorm k ^ (-((n : ℝ) + ε)) := by
    rw [← Finset.add_sum_erase _ _ (self_mem_discreteSymmCube 0 N), show f 0 = 0 by simp [f],
      zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [f, Finset.ne_of_mem_erase hk]
  rw [herase]
  refine (quadraticPartialSum_inv_latticeNorm_le hn hε N).trans ?_
  gcongr
  have himg : Finset.Icc 1 N = (Finset.range N).image Nat.succ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨m - 1, by omega, by omega⟩, by rintro ⟨a, _, rfl⟩; omega⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  exact hp_shift.sum_le_tsum (Finset.range N) fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-! ### 4. Centered Discrete Maximal and Fractional Maximal Operators -/

/-- Extended $\mathbb{R}_{\ge 0}^\infty$-valued centered discrete Hardy–Littlewood maximal
operator $M b(j) = \sup_{Q \ni j} (\# Q)^{-1} \sum_{i \in Q} |b(i)|$. -/
noncomputable def discreteCenteredMaximalENorm {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℝ≥0∞ :=
  discreteCubeMaximalENorm (fun i ↦ ‖b i‖) j

/-- Unfolding formula for `discreteCenteredMaximalENorm`. -/
theorem discreteCenteredMaximalENorm_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteCenteredMaximalENorm b j = discreteCubeMaximalENorm (fun i ↦ ‖b i‖) j := by rfl

/-- Real-valued centered discrete Hardy–Littlewood maximal operator $M b(j)$ on $\mathbb{Z}^n$. -/
noncomputable def discreteCenteredMaximal {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℝ :=
  discreteCubeMaximal (fun i ↦ ‖b i‖) j

/-- Unfolding formula for `discreteCenteredMaximal`. -/
theorem discreteCenteredMaximal_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteCenteredMaximal b j = discreteCubeMaximal (fun i ↦ ‖b i‖) j := by rfl

/-- Nonnegativity of `discreteCenteredMaximal`. -/
theorem discreteCenteredMaximal_nonneg {n : ℕ} (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    0 ≤ discreteCenteredMaximal b j :=
  discreteCubeMaximal_nonneg (fun i ↦ ‖b i‖) j

/-- At order $\alpha = 0$, the fractional maximal operator $M_0$ equals $M$. -/
theorem discreteFractionalMaximal_zero_eq_centeredMaximal {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteFractionalMaximal 0 b j = discreteCenteredMaximal b j := by
  rw [discreteFractionalMaximal_def, discreteFractionalMaximalENorm_zero_order,
    discreteCenteredMaximal_def, discreteCubeMaximal_def]

private lemma enorm_apply_le_eLpNorm_count {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ℝ≥0∞} (hp : p ≠ 0) (b : ι → ℂ) (i : ι) :
    ‖b i‖ₑ ≤ eLpNorm b p Measure.count := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eLpNorm_top_count_eq_iSup]; exact le_iSup (fun k ↦ ‖b k‖ₑ) i
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hptop
    rw [(ENNReal.ofReal_toReal hptop).symm, eLpNorm_ofReal_count_eq_tsum hp_pos]
    conv_lhs => rw [← ENNReal.rpow_one ‖b i‖ₑ, ← mul_one_div_cancel hp_pos.ne', ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow (le_tsum (fun k ↦ ‖b k‖ₑ ^ p.toReal) i)
      (one_div_nonneg.mpr hp_pos.le)

private lemma discreteCenteredMaximalENorm_le_eLpNorm {n : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0)
    {b : (Fin n → ℤ) → ℂ} (hb : eLpNorm b p Measure.count < ⊤) (j : Fin n → ℤ) :
    discreteCenteredMaximalENorm b j ≤ eLpNorm b p Measure.count := by
  rw [discreteCenteredMaximalENorm_def]
  have hle : ∀ k : Fin n → ℤ, |‖b k‖| ≤ (eLpNorm b p Measure.count).toReal := fun k ↦ by
    rw [abs_of_nonneg (norm_nonneg _), ← ENNReal.toReal_ofReal (norm_nonneg (b k)), ofReal_norm]
    exact ENNReal.toReal_mono hb.ne (enorm_apply_le_eLpNorm_count hp b k)
  exact (discreteCubeMaximalENorm_le_of_bdd hle j).trans_eq (ENNReal.ofReal_toReal hb.ne)

/-- Theorem 2.3(a) (`\ref{maximal}`): weak-type $(1, 1)$ inequality for $M$ on
$\ell^1(\mathbb{Z}^n)$. -/
theorem discreteCenteredMaximal_weak_one_one (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ (b : (Fin n → ℤ) → ℂ),
      eLpNorm b 1 Measure.count < ⊤ →
        ∀ α : ℝ, 0 < α →
          Measure.count {j : Fin n → ℤ | α < discreteCenteredMaximal b j} ≤
            ENNReal.ofReal (C / α) * eLpNorm b 1 Measure.count := by
  refine ⟨(3 : ℝ) ^ n, by positivity, fun b hb α hα ↦ ?_⟩
  have hset : {j : Fin n → ℤ | α < discreteCenteredMaximal b j} =
      {j : Fin n → ℤ | ENNReal.ofReal α < discreteCubeMaximalENorm (fun i ↦ ‖b i‖) j} := by
    ext j
    simp only [Set.mem_ofPred_eq, discreteCenteredMaximal_def, discreteCubeMaximal_def]
    have hj : discreteCubeMaximalENorm (fun i ↦ ‖b i‖) j ≠ ⊤ := by
      simpa [discreteCenteredMaximalENorm_def] using
        ((discreteCenteredMaximalENorm_le_eLpNorm one_ne_zero hb j).trans_lt hb).ne
    exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hα.le hj).mpr,
      (ENNReal.ofReal_lt_iff_lt_toReal hα.le hj).mp⟩
  have htsum : (∑' k : Fin n → ℤ, ENNReal.ofReal |‖b k‖|) = eLpNorm b 1 Measure.count := by
    have h1 := eLpNorm_ofReal_count_eq_tsum zero_lt_one b
    simp only [ENNReal.ofReal_one, div_one, ENNReal.rpow_one] at h1
    rw [h1]; exact tsum_congr fun k ↦ by rw [abs_of_nonneg (norm_nonneg _), ofReal_norm]
  rw [hset, ← htsum]
  have hmul := mul_le_mul_right (discreteCubeMaximal_weak_one_one (d := n) (fun i ↦ ‖b i‖) hα)
    (ENNReal.ofReal α)⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top,
    one_mul, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hα,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), inv_mul_eq_div] at hmul
  exact_mod_cast hmul

/-- Theorem 2.3(b) (`\ref{maximal}`): strong-type $(p, p)$ boundedness of $M$ on
$\ell^p(\mathbb{Z}^n)$ for all $1 < p \le \infty$ (`(1 : ℝ≥0∞) < p`). -/
theorem discreteCenteredMaximal_lp_bound (n : ℕ) {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C > (0 : ℝ), ∀ (b : (Fin n → ℤ) → ℂ),
      eLpNorm b p Measure.count < ⊤ →
        eLpNorm (discreteCenteredMaximal b) p Measure.count < ⊤ ∧
          eLpNorm (discreteCenteredMaximal b) p Measure.count ≤
            ENNReal.ofReal C * eLpNorm b p Measure.count := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rcases eq_or_ne p ⊤ with rfl | hptop
  · refine ⟨1, zero_lt_one, fun b hb ↦ ?_⟩
    have hle : eLpNorm (discreteCenteredMaximal b) ⊤ Measure.count ≤
        eLpNorm b ⊤ Measure.count := by
      rw [eLpNorm_top_count_eq_iSup]
      refine iSup_le fun j ↦ ?_
      rw [Real.eNorm_of_nonneg (discreteCenteredMaximal_nonneg b j),
        discreteCenteredMaximal_def, discreteCubeMaximal_def]
      exact ENNReal.ofReal_toReal_le.trans (discreteCenteredMaximalENorm_le_eLpNorm hp0 hb j)
    exact ⟨hle.trans_lt hb, by simpa using hle⟩
  · have hp_gt1 : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp
    have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt1
    have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hptop).symm
    obtain ⟨C, hC_pos, hbound⟩ := discreteCubeMaximal_lp_bound (d := n) hp_gt1
    refine ⟨C, hC_pos, fun b hb ↦ ?_⟩
    have hfin : ∀ j : Fin n → ℤ, discreteCubeMaximalENorm (fun i ↦ ‖b i‖) j < ⊤ := fun j ↦ by
      simpa [discreteCenteredMaximalENorm_def] using
        (discreteCenteredMaximalENorm_le_eLpNorm hp0 hb j).trans_lt hb
    have hLHS : eLpNorm (discreteCenteredMaximal b) p Measure.count =
        (∑' j : Fin n → ℤ, discreteCubeMaximalENorm (fun i ↦ ‖b i‖) j ^ p.toReal) ^
          (1 / p.toReal) := by
      conv_lhs => rw [hp_eq]
      rw [eLpNorm_ofReal_count_eq_tsum hp_pos]; congr 1; refine tsum_congr fun j ↦ ?_
      rw [Real.eNorm_of_nonneg (discreteCenteredMaximal_nonneg b j), discreteCenteredMaximal_def,
        discreteCubeMaximal_def, ENNReal.ofReal_toReal (hfin j).ne]
    have hRHS : (∑' k : Fin n → ℤ, ENNReal.ofReal |‖b k‖| ^ p.toReal) ^ (1 / p.toReal) =
        eLpNorm b p Measure.count := by
      conv_rhs => rw [hp_eq]
      rw [eLpNorm_ofReal_count_eq_tsum hp_pos]; congr 1; refine tsum_congr fun k ↦ ?_
      rw [abs_of_nonneg (norm_nonneg _), ofReal_norm]
    have hle : eLpNorm (discreteCenteredMaximal b) p Measure.count ≤
        ENNReal.ofReal C * eLpNorm b p Measure.count := by
      rw [hLHS, ← hRHS]; exact hbound (fun i ↦ ‖b i‖)
    exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb), hle⟩

/-- Finite-exponent specialization of `discreteCenteredMaximal_lp_bound` for $1 < p < \infty$. -/
theorem discreteCenteredMaximal_lp_bound_ofReal (n : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ C > (0 : ℝ), ∀ (b : (Fin n → ℤ) → ℂ),
      eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤ →
        eLpNorm (discreteCenteredMaximal b) (ENNReal.ofReal p) Measure.count < ⊤ ∧
          eLpNorm (discreteCenteredMaximal b) (ENNReal.ofReal p) Measure.count ≤
            ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count :=
  discreteCenteredMaximal_lp_bound n (ENNReal.one_lt_ofReal.mpr hp)

/-- Eq. `(\ref{fract max})`: pointwise Hedberg domination of $M_\alpha$ by $M$ and the
$\ell^p(\mathbb{Z}^n)$ sum for $0 < \alpha < n$, $1 < p < n / \alpha$,
$q^{-1} = p^{-1} - \alpha / n$, and $b \in \ell^p(\mathbb{Z}^n)$. -/
theorem discreteFractionalMaximal_pointwise_le {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) {b : (Fin n → ℤ) → ℂ}
    (hb : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤) (j : Fin n → ℤ) :
    discreteFractionalMaximal α b j ≤
      (discreteCenteredMaximal
          (fun i ↦ ((‖b i‖ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α))) : ℝ) : ℂ)) j) ^
          (((n : ℝ) - α) / (n : ℝ)) *
        (∑' i : Fin n → ℤ, ‖b i‖ ^ p) ^ (α / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα₀.trans hαn
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hnα_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  have hq_pos : 0 < q := inv_pos.mp (by
    rw [hpq, sub_pos, inv_eq_one_div, div_lt_div_iff₀ hn_pos hp₀]
    linarith [(lt_div_iff₀ hα₀).mp hpα])
  set r : ℝ := (p / q) * ((n : ℝ) / ((n : ℝ) - α))
  have hr_pos : 0 < r := by positivity
  let bPow : (Fin n → ℤ) → ℂ := fun i ↦ ((‖b i‖ ^ r : ℝ) : ℂ)
  have hbPow_apply : ∀ i, ‖bPow i‖ = ‖b i‖ ^ r := fun i ↦ by
    simp [bPow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hbPow_norm : (fun i ↦ ‖bPow i‖) = fun i ↦ ‖b i‖ ^ r := funext hbPow_apply
  have htsum_lt : ∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p < ⊤ := by
    have h1 := hb; rw [eLpNorm_ofReal_count_eq_tsum hp₀] at h1
    by_contra htop; rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp₀)] at h1; exact lt_irrefl ⊤ h1
  have hb_summ : Summable fun i : Fin n → ℤ ↦ ‖b i‖ ^ p := by
    refine summable_of_sum_le (c := (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p).toReal)
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ ?_
    have hsum : ENNReal.ofReal (∑ i ∈ s, ‖b i‖ ^ p) ≤ ∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (sum_le_tsum s)
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le, ofReal_norm]
    have htr := ENNReal.toReal_mono htsum_lt.ne hsum
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)] at htr
  have htsum_toReal : (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p).toReal = ∑' i : Fin n → ℤ, ‖b i‖ ^ p := by
    rw [show (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) = ENNReal.ofReal (∑' i, ‖b i‖ ^ p) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hb_summ]
      exact tsum_congr fun i ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le, ofReal_norm],
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hbPow_bdd : ∀ i, |‖bPow i‖| ≤ (eLpNorm b (ENNReal.ofReal p) Measure.count).toReal ^ r :=
    fun i ↦ by
      rw [hbPow_apply i, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr_pos.le
      have htr := ENNReal.toReal_mono hb.ne
        (enorm_apply_le_eLpNorm_count (ENNReal.ofReal_pos.mpr hp₀).ne' b i)
      rwa [← ofReal_norm (b i), ENNReal.toReal_ofReal (norm_nonneg _)] at htr
  have hmax_lt : discreteCubeMaximalENorm (fun i ↦ ‖b i‖ ^ r) j < ⊤ := by
    rw [← hbPow_norm]
    exact (discreteCubeMaximalENorm_le_of_bdd hbPow_bdd j).trans_lt ENNReal.ofReal_lt_top
  have hrhs_lt : discreteCubeMaximalENorm (fun i ↦ ‖b i‖ ^ r) j ^ (((n : ℝ) - α) / (n : ℝ)) *
      (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (α / (n : ℝ)) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hmax_lt.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) htsum_lt.ne)
  have htr := ENNReal.toReal_mono hrhs_lt.ne
    (discreteFractionalMaximalENorm_le_cubeMaximal hn hα₀ hαn hp₀ hpα hpq b j)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, htsum_toReal] at htr
  rw [discreteFractionalMaximal_def, discreteCenteredMaximal_def, discreteCubeMaximal_def]
  change (discreteFractionalMaximalENorm α b j).toReal ≤
    (discreteCubeMaximalENorm (fun i ↦ ‖bPow i‖) j).toReal ^ (((n : ℝ) - α) / (n : ℝ)) *
      (∑' i : Fin n → ℤ, ‖b i‖ ^ p) ^ (α / (n : ℝ))
  rwa [hbPow_norm]

/-- Proposition 2.4 (`\ref{fract max 2}`): strong-type $(p, q)$ boundedness of $M_\alpha$ from
$\ell^p(\mathbb{Z}^n)$ to $\ell^q(\mathbb{Z}^n)$ for $0 < \alpha < n$, $1 < p < n / \alpha$, and
$q^{-1} = p^{-1} - \alpha / n$. -/
theorem discreteFractionalMaximal_lp_lq {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm (discreteFractionalMaximal α b) (ENNReal.ofReal q) Measure.count ≤
        ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count :=
  eLpNorm_discreteFractionalMaximal_le
    (Nat.succ_le_of_lt (Nat.cast_pos.mp (hα₀.trans hαn))) hα₀ hαn hp₁ hpα hpq

/-! ### 5. Supporting 1D Operator $J_\gamma$ on $\mathbb{Z}$ -/

/-- Conditional $\mathbb{C}$-valued 1D unit-regularized Riesz operator
$(J_\gamma b)(j) = \sum_{i \in \mathbb{Z}} (\max(1, |i - j|^{1 - \gamma}))^{-1} b(i)$ on
$\mathbb{Z}$. -/
noncomputable def discreteUnitRieszOp (γ : ℝ) (b : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑' i : ℤ, (discreteUnitRieszKernel γ (i - j) : ℂ) * b i

/-- Unfolding formula for `discreteUnitRieszOp`. -/
theorem discreteUnitRieszOp_def (γ : ℝ) (b : ℤ → ℂ) (j : ℤ) :
    discreteUnitRieszOp γ b j =
      ∑' i : ℤ, (discreteUnitRieszKernel γ (i - j) : ℂ) * b i := by rfl

/-- Quotient series representation
$(J_\gamma b)(j) = \sum_{i \in \mathbb{Z}} b(i) / \max(1, |i - j|^{1 - \gamma})$. -/
theorem discreteUnitRieszOp_eq_tsum_max (γ : ℝ) (b : ℤ → ℂ) (j : ℤ) :
    discreteUnitRieszOp γ b j =
      ∑' i : ℤ, b i / ((max (1 : ℝ) (|((i - j : ℤ) : ℝ)| ^ (1 - γ)) : ℝ) : ℂ) := by
  rw [discreteUnitRieszOp_def]
  exact tsum_congr fun i ↦ by rw [discreteUnitRieszKernel_def, Complex.ofReal_inv, inv_mul_eq_div]

private lemma discreteUnitRieszKernel_eq_add_rieszKernel {γ : ℝ} (hγ₁ : γ < 1) (k : ℤ) :
    discreteUnitRieszKernel γ k =
      (if k = 0 then 1 else 0) + discreteRieszKernel 1 γ (fun _ ↦ k) := by
  by_cases hk : k = 0
  · subst hk; simp [show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 from rfl]
  · have hk_vec : (fun _ : Fin 1 ↦ k) ≠ 0 := fun h ↦ hk (congrArg (fun f ↦ f 0) h)
    have hpow_ge1 : (1 : ℝ) ≤ |(k : ℝ)| ^ (1 - γ) :=
      Real.one_le_rpow (by exact_mod_cast Int.one_le_abs hk) (sub_pos.mpr hγ₁).le
    have hnorm1 : latticeNorm (fun _ : Fin 1 ↦ k) = |(k : ℝ)| := by
      rw [latticeNorm_def, PaperLib.Lattice.cast_latticeNormSq, Fin.sum_univ_one,
        Real.sqrt_sq_eq_abs]
    simp only [hk, hk_vec, ↓reduceIte, zero_add, discreteUnitRieszKernel_def,
      discreteRieszKernel_def, Nat.cast_one, hnorm1]
    rw [max_eq_right hpow_ge1, ← Real.rpow_neg (abs_nonneg _), neg_sub]

/-- Pointwise summability and decomposition $(J_\gamma b)(j) = b(j) + (I_\gamma b)(j)$ on
$\mathbb{Z}$ for $0 < \gamma < 1$, $1 < p < \gamma^{-1}$, and $b \in \ell^p(\mathbb{Z})$. -/
theorem discreteUnitRieszOp_eq_add_rieszPotential {γ p : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : 1 < p) (hpγ : p < γ⁻¹) {b : ℤ → ℂ}
    (hb : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤) (j : ℤ) :
    Summable (fun i : ℤ ↦ ‖(discreteUnitRieszKernel γ (i - j) : ℂ) * b i‖) ∧
      discreteUnitRieszOp γ b j =
        b j + discreteRieszPotential γ (fun x : Fin 1 → ℤ ↦ b (x 0)) (fun _ ↦ j) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  let b₁ : (Fin 1 → ℤ) → ℂ := fun x ↦ b (x 0)
  have hb₁ : eLpNorm b₁ (ENNReal.ofReal p) Measure.count < ⊤ := by
    refine (?_ : eLpNorm b₁ (ENNReal.ofReal p) Measure.count =
      eLpNorm b (ENNReal.ofReal p) Measure.count).trans_lt hb
    rw [eLpNorm_ofReal_count_eq_tsum hp₀, eLpNorm_ofReal_count_eq_tsum hp₀]
    congr 1; exact e.tsum_eq (fun i : ℤ ↦ ‖b i‖ₑ ^ p)
  have hriesz_abs := discreteRieszPotential_lp_abs_summable (n := 1) le_rfl hγ₀
    (by exact_mod_cast hγ₁) hp₁ (by simpa [one_div] using hpγ) hb₁ (fun _ ↦ j)
  have hriesz_1d : Summable fun i : ℤ ↦ ‖(discreteRieszKernel 1 γ (fun _ ↦ i - j) : ℂ) * b i‖ :=
    (e.symm.summable_iff.mpr hriesz_abs).congr fun i ↦ by
      have hsub : e.symm i - (fun _ : Fin 1 ↦ j) = fun _ ↦ i - j := by ext l; simp [e]
      dsimp only [Function.comp_def]; rw [hsub]; rfl
  have hdelta : Summable fun i : ℤ ↦ ‖(if i = j then (1 : ℂ) else 0) * b i‖ :=
    summable_of_ne_finset_zero (s := {j}) fun i hi ↦ by
      rw [Finset.mem_singleton] at hi; simp [hi]
  have hker : ∀ i : ℤ, (discreteUnitRieszKernel γ (i - j) : ℂ) * b i =
      (if i = j then (1 : ℂ) else 0) * b i +
        (discreteRieszKernel 1 γ (fun _ ↦ i - j) : ℂ) * b i := fun i ↦ by
    rw [discreteUnitRieszKernel_eq_add_rieszKernel hγ₁ (i - j), Complex.ofReal_add, add_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, sub_ne_zero.mpr hij]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ by rw [hker i]; exact norm_add_le _ _) (hdelta.add hriesz_1d), ?_⟩
  rw [discreteUnitRieszOp_def]; simp_rw [hker]
  rw [Summable.tsum_add hdelta.of_norm hriesz_1d.of_norm]
  congr 1
  · rw [tsum_eq_single j fun i hi ↦ by simp [hi]]; simp
  · rw [discreteRieszPotential_def, ← e.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    have hsub : x - (fun _ : Fin 1 ↦ j) = fun _ ↦ x 0 - j := funext fun l ↦ by fin_cases l; rfl
    rw [show e x = x 0 from rfl, hsub]

/-- Proposition 2.5 (`\ref{op J}`): strong-type $(p, q)$ boundedness of $J_\gamma$ on
$\ell^p(\mathbb{Z}) \to \ell^q(\mathbb{Z})$ for $0 < \gamma < 1$, $1 < p < \gamma^{-1}$, and
$q^{-1} = p^{-1} - \gamma$, proved via $J_\gamma b = b + I_\gamma b$, continuous embedding
$\ell^p(\mathbb{Z}) \hookrightarrow \ell^q(\mathbb{Z})$, and boundedness of $I_\gamma$ on
$\mathbb{Z}$. -/
theorem discreteUnitRieszOp_lp_lq {γ p q : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : 1 < p) (hpγ : p < γ⁻¹) (hpq : q⁻¹ = p⁻¹ - γ) :
    ∃ C > (0 : ℝ), ∀ b : ℤ → ℂ,
      eLpNorm (discreteUnitRieszOp γ b) (ENNReal.ofReal q) Measure.count ≤
        ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count := by
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hγp : γ * p < 1 := (mul_lt_mul_of_pos_left hpγ hγ₀).trans_eq (mul_inv_cancel₀ hγ₀.ne')
  have hq_pos : 0 < q := inv_pos.mp (by
    rw [hpq, sub_pos, inv_eq_one_div, lt_div_iff₀ hp₀]; simpa [mul_comm] using hγp)
  have hpq_le : p ≤ q := (inv_le_inv₀ hq_pos hp₀).mp (by linarith)
  obtain ⟨C₀, hC₀_pos, hI⟩ := eLpNorm_discreteRieszPotential_le (n := 1) le_rfl hγ₀
    (by exact_mod_cast hγ₁) hp₁ (by simpa [one_div] using hpγ) (by simpa using hpq)
  refine ⟨1 + C₀, by positivity, fun b ↦ ?_⟩
  rcases eq_or_ne (eLpNorm b (ENNReal.ofReal p) Measure.count) ⊤ with hb_top | hb_ne
  · rw [hb_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hb_lt : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤ := hb_ne.lt_top
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  let b₁ : (Fin 1 → ℤ) → ℂ := fun x ↦ b (x 0)
  let Ib : ℤ → ℂ := fun j ↦ discreteRieszPotential γ b₁ (fun _ ↦ j)
  have hdecomp : discreteUnitRieszOp γ b = b + Ib := funext fun j ↦
    (discreteUnitRieszOp_eq_add_rieszPotential hγ₀ hγ₁ hp₁ hpγ hb_lt j).2
  have hemb : eLpNorm b (ENNReal.ofReal q) Measure.count ≤
      eLpNorm b (ENNReal.ofReal p) Measure.count := by
    rw [eLpNorm_ofReal_count_eq_tsum hq_pos, eLpNorm_ofReal_count_eq_tsum hp₀]
    exact ENNReal.Lq_le_Lp_tsum (fun i ↦ ‖b i‖ₑ) hp₀ hpq_le
  have hIb_eq : eLpNorm Ib (ENNReal.ofReal q) Measure.count =
      eLpNorm (discreteRieszPotential γ b₁) (ENNReal.ofReal q) Measure.count := by
    rw [eLpNorm_ofReal_count_eq_tsum hq_pos, eLpNorm_ofReal_count_eq_tsum hq_pos]
    congr 1; rw [← e.tsum_eq]; refine tsum_congr fun x ↦ ?_
    have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun l ↦ by fin_cases l; rfl
    simp [Ib, e, hx]
  have hb₁_eq : eLpNorm b₁ (ENNReal.ofReal p) Measure.count =
      eLpNorm b (ENNReal.ofReal p) Measure.count := by
    rw [eLpNorm_ofReal_count_eq_tsum hp₀, eLpNorm_ofReal_count_eq_tsum hp₀]
    congr 1; exact e.tsum_eq (fun i : ℤ ↦ ‖b i‖ₑ ^ p)
  calc
    eLpNorm (discreteUnitRieszOp γ b) (ENNReal.ofReal q) Measure.count
      = eLpNorm (b + Ib) (ENNReal.ofReal q) Measure.count := by rw [hdecomp]
    _ ≤ eLpNorm b (ENNReal.ofReal q) Measure.count +
          eLpNorm Ib (ENNReal.ofReal q) Measure.count :=
        eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (hp₁.le.trans hpq_le))
    _ ≤ eLpNorm b (ENNReal.ofReal p) Measure.count +
          ENNReal.ofReal C₀ * eLpNorm b (ENNReal.ofReal p) Measure.count := by
        refine add_le_add hemb ?_; rw [hIb_eq, ← hb₁_eq]; exact hI b₁
    _ = ENNReal.ofReal (1 + C₀) * eLpNorm b (ENNReal.ofReal p) Measure.count := by
        rw [ENNReal.ofReal_add zero_le_one hC₀_pos.le, ENNReal.ofReal_one, add_mul, one_mul]

/-- Concrete intended-domain non-vacuity check on $\mathbb{Z}$ ($\gamma = 1/2$, $p = 3/2$,
$q = 6$): the unit mass $\delta_0 \in \ell^{3/2}(\mathbb{Z})$ satisfies
$(J_{1/2} \delta_0)(0) = 1$, $(J_{1/2} \delta_0)(1) = 1$, and
$\|J_{1/2} \delta_0\|_{\ell^6(\mathbb{Z})} < \infty$. -/
theorem discreteUnitRieszOp_single_zero_nonvacuous :
    discreteUnitRieszOp (1 / 2) (fun i : ℤ ↦ if i = 0 then 1 else 0) 0 = 1 ∧
      discreteUnitRieszOp (1 / 2) (fun i : ℤ ↦ if i = 0 then 1 else 0) 1 = 1 ∧
      eLpNorm (discreteUnitRieszOp (1 / 2) (fun i : ℤ ↦ if i = 0 then 1 else 0))
        (ENNReal.ofReal 6) Measure.count < ⊤ := by
  let δ₀ : ℤ → ℂ := fun i ↦ if i = 0 then 1 else 0
  have heval0 : discreteUnitRieszOp (1 / 2) δ₀ 0 = 1 := by
    rw [discreteUnitRieszOp_def, tsum_eq_single 0 fun i hi ↦ by simp [δ₀, hi]]; simp [δ₀]
  have heval1 : discreteUnitRieszOp (1 / 2) δ₀ 1 = 1 := by
    rw [discreteUnitRieszOp_def, tsum_eq_single 0 fun i hi ↦ by simp [δ₀, hi]]
    simp [δ₀, discreteUnitRieszKernel_def]
  have hδ_lp : eLpNorm δ₀ (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count < ⊤ := by
    rw [eLpNorm_ofReal_count_eq_tsum (by norm_num),
      tsum_eq_single 0 fun i hi ↦ by
        simp [δ₀, hi, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]]
    simp [δ₀]
  obtain ⟨C, _, hbound⟩ := discreteUnitRieszOp_lp_lq (γ := 1 / 2) (p := 3 / 2) (q := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨heval0, heval1,
    (hbound δ₀).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hδ_lp)⟩

end Papers.arxiv_2407_15262
