module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aftab Alam, "A modified proximal
   contraction principle with applications to variational inequality problems",
   arXiv:2405.02635 (arXiv:2405.02635v1), https://arxiv.org/abs/2405.02635. Original paper
   copyright (c) 2024 Aftab Alam, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author or licensor is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_02635.Defs

/-!
# Modified Proximal Contraction Principle (`arXiv:2405.02635v1`)

This module proves the modified proximal contraction principle (Theorem 2) of
Aftab Alam, *A modified proximal contraction principle with applications to variational inequality
problems* (`arXiv:2405.02635v1`, `main.tex`), together with its
inductive orbit construction, geometric displacement and Cauchy bounds (Eqs. (2)–(3)),
both regularity branches (proximal continuity and proximal closedness, Eqs. (4)–(6)),
the deduction of Basha's proximal contraction theorem (Theorem 1), the reduction to the classical
Banach contraction principle on $A = B = X$, and a concrete two-dimensional witness on
`EuclideanSpace ℝ (Fin 2)` with disjoint non-closed, non-complete subsets $A, B$ separating
Theorem 2 from Theorem 1, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_02635.exists_proximalSeq_of_mapsTo_proximalSubset`,
  `Papers.arxiv_2405_02635.eq_of_isProximalSeq_of_isProximalContraction`,
  `Papers.arxiv_2405_02635.existsUnique_proximalSeq`: existence and uniqueness of the
  $T$-proximal sequence starting at $x_0 \in A_0$ (`main.tex:194-206`, Eq. (2)).
- `Papers.arxiv_2405_02635.dist_succ_le_pow_mul_of_isProximalContractionWith`,
  `Papers.arxiv_2405_02635.dist_le_div_one_sub_of_isProximalContractionWith`,
  `Papers.arxiv_2405_02635.cauchySeq_of_isProximalSeq`: geometric step decay, explicit
  triangle-inequality tail bound, and Cauchyness (`main.tex:207-221`, Eq. (3)).
- `Papers.arxiv_2405_02635.isBestProximityPoint_of_tendsto_of_isProximallyContinuous`,
  `Papers.arxiv_2405_02635.isBestProximityPoint_of_tendsto_of_isProximallyClosed`:
  limit optimality under proximal continuity or proximal closedness of $A_0$
  (`main.tex:225-249`, Eqs. (4)–(5)).
- `Papers.arxiv_2405_02635.existsUnique_bestProximityPoint_of_proximallyComplete`:
  modified proximal contraction principle (`main.tex:183-258`, Theorem 2).
- `Papers.arxiv_2405_02635.basha_bestProximityPoint_of_main_theorem`:
  deduction of Basha's Theorem 1 (`main.tex:109-121`, `174-181`) from Theorem 2
  and Proposition 1.
- `Papers.arxiv_2405_02635.banach_contraction_of_main_theorem`:
  reduction of Theorem 2 on $A = B = X$ to the Banach contraction principle (`main.tex:260-261`).
- `Papers.arxiv_2405_02635.stripA`, `Papers.arxiv_2405_02635.stripB`,
  `Papers.arxiv_2405_02635.stripMap`,
  `Papers.arxiv_2405_02635.mainTheorem_witness_euclideanPlane`: non-closed, non-complete
  disjoint-strip witness in `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of Theorem 2.

## Source correspondence

- `main.tex`:
  - Theorem 1 (`main.tex:109-121`, `174-181`):
    `basha_bestProximityPoint_of_main_theorem`.
  - Theorem 2 (`main.tex:183-258`):
    `exists_proximalSeq_of_mapsTo_proximalSubset`, `existsUnique_proximalSeq`,
    `dist_succ_le_pow_mul_of_isProximalContractionWith`,
    `dist_le_div_one_sub_of_isProximalContractionWith`, `cauchySeq_of_isProximalSeq`,
    `isBestProximityPoint_of_tendsto_of_isProximallyContinuous`,
    `isBestProximityPoint_of_tendsto_of_isProximallyClosed`,
    `existsUnique_bestProximityPoint_of_proximallyComplete`.
  - Remark 5 (`main.tex:260-261`): `banach_contraction_of_main_theorem`.
  - See `README.md#formalization-notes` for the Preliminaries $B_0$ display note and Definition 7
    domain note.
-/

public section

open Filter Finset Metric Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2405_02635

/-! ### Inductive Construction, Uniqueness, and Cauchy Bounds for $T$-Proximal Sequences -/

section ProximalOrbit

variable {X : Type*}

private noncomputable def proximalNext [PseudoMetricSpace X] {A B : Set X} {T : A → B}
    (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    (x : {z : A // (z.1 : X) ∈ proximalSubset A B}) :
    {z : A // (z.1 : X) ∈ proximalSubset A B} :=
  let h := exists_mem_proximalSubset_of_mem (hTA₀ x.1 x.2)
  ⟨⟨h.choose, proximalSubset_subset A B h.choose_spec.1⟩, h.choose_spec.1⟩

private theorem proximalNext_dist [PseudoMetricSpace X] {A B : Set X} {T : A → B}
    (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    (x : {z : A // (z.1 : X) ∈ proximalSubset A B}) :
    dist ((proximalNext hTA₀ x).1 : X) (T x.1 : X) = setInfDist A B := by
  dsimp [proximalNext]
  exact (dist_comm _ _).trans
    ((exists_mem_proximalSubset_of_mem (hTA₀ x.1 x.2)).choose_spec.2.trans (setInfDist_comm B A))

/-- Given $T(A_0) \subseteq B_0$ and an initial point $x_0 \in A$ with $x_0 \in A_0$, induction
constructs a $T$-proximal sequence $(x_n)$ in $A$ starting at $x_0$ with $x_n \in A_0$ for all
$n \in \mathbb{N}$. -/
theorem exists_proximalSeq_of_mapsTo_proximalSubset [PseudoMetricSpace X] {A B : Set X}
    {T : A → B} (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    {x₀ : A} (hx₀ : (x₀ : X) ∈ proximalSubset A B) :
    ∃ x : ℕ → A, x 0 = x₀ ∧ (∀ n, (x n : X) ∈ proximalSubset A B) ∧ IsProximalSeq A B T x := by
  let z : ℕ → {w : A // (w.1 : X) ∈ proximalSubset A B} :=
    fun n ↦ (proximalNext hTA₀)^[n] ⟨x₀, hx₀⟩
  refine ⟨fun n ↦ (z n).1, rfl, fun n ↦ (z n).2, isProximalSeq_iff.mpr fun n ↦ ?_⟩
  simpa only [z, Function.iterate_succ_apply'] using proximalNext_dist hTA₀ (z n)

/-- Under a proximal contraction $T : A \to B$ on a metric space, any two $T$-proximal sequences
sharing the same initial point $x_0 \in A$ are identical. -/
theorem eq_of_isProximalSeq_of_isProximalContraction [MetricSpace X] {A B : Set X} {T : A → B}
    (hT : IsProximalContraction A B T) {x y : ℕ → A} (h0 : x 0 = y 0)
    (hx : IsProximalSeq A B T x) (hy : IsProximalSeq A B T y) : x = y := by
  ext n
  have hn : x n = y n := by
    induction n with
    | zero => exact h0
    | succ m ih =>
      have hx_m : dist (x (m + 1) : X) (T (y m) : X) = setInfDist A B := by
        simpa only [ih] using isProximalSeq_iff.mp hx m
      exact hT.eq_of_dist_eq_setInfDist hx_m (isProximalSeq_iff.mp hy m)
  rw [hn]

/-- When $T(A_0) \subseteq B_0$ and $T : A \to B$ is a proximal contraction on a metric space, every
initial point $x_0 \in A$ with $x_0 \in A_0$ determines a unique $T$-proximal sequence starting at
$x_0$. -/
theorem existsUnique_proximalSeq [MetricSpace X] {A B : Set X} {T : A → B}
    (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    (hT : IsProximalContraction A B T) {x₀ : A} (hx₀ : (x₀ : X) ∈ proximalSubset A B) :
    ∃! x : ℕ → A, x 0 = x₀ ∧ IsProximalSeq A B T x := by
  obtain ⟨x, hx0, _, hx⟩ := exists_proximalSeq_of_mapsTo_proximalSubset hTA₀ hx₀
  exact ⟨x, ⟨hx0, hx⟩, fun y ⟨hy0, hy⟩ ↦
    eq_of_isProximalSeq_of_isProximalContraction hT (hy0.trans hx0.symm) hy hx⟩

/-- Along any $T$-proximal sequence of a $k$-proximal contraction, consecutive distances satisfy
$d(x_n, x_{n+1}) \le k^n \, d(x_0, x_1)$ for all $n \in \mathbb{N}$. -/
theorem dist_succ_le_pow_mul_of_isProximalContractionWith [PseudoMetricSpace X] {A B : Set X}
    {k : ℝ} {T : A → B} {x : ℕ → A} (hT : IsProximalContractionWith A B k T)
    (hx : IsProximalSeq A B T x) (n : ℕ) :
    dist (x n) (x (n + 1)) ≤ k ^ n * dist (x 0) (x 1) := by
  obtain ⟨hk0, _, hcon⟩ := isProximalContractionWith_iff.mp hT
  have hx_eq := isProximalSeq_iff.mp hx
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : dist (x (m + 1) : X) (x (m + 2) : X) ≤ k * dist (x m : X) (x (m + 1) : X) :=
      hcon (x m) (x (m + 1)) (x (m + 1)) (x (m + 2)) (hx_eq m) (hx_eq (m + 1))
    calc dist (x (m + 1)) (x (m + 2))
        ≤ k * dist (x m) (x (m + 1)) := hstep
      _ ≤ k * (k ^ m * dist (x 0) (x 1)) := mul_le_mul_of_nonneg_left ih hk0
      _ = k ^ (m + 1) * dist (x 0) (x 1) := by ring

/-- Explicit geometric tail bound along a $T$-proximal sequence of a $k$-proximal contraction: for
all $m \le n$, $d(x_m, x_n) \le \frac{k^m}{1 - k} \, d(x_0, x_1)$. -/
theorem dist_le_div_one_sub_of_isProximalContractionWith [PseudoMetricSpace X] {A B : Set X}
    {k : ℝ} {T : A → B} {x : ℕ → A} (hT : IsProximalContractionWith A B k T)
    (hx : IsProximalSeq A B T x) {m n : ℕ} (hmn : m ≤ n) :
    dist (x m) (x n) ≤ k ^ m / (1 - k) * dist (x 0) (x 1) := by
  obtain ⟨hk0, hk1, _⟩ := isProximalContractionWith_iff.mp hT
  have h1mk : 0 < 1 - k := sub_pos.mpr hk1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  have hsum_le : dist (x m) (x (m + d)) ≤
      (∑ i ∈ range d, k ^ (m + i)) * dist (x 0) (x 1) := by
    induction d with
    | zero => simp
    | succ j ih =>
      calc dist (x m) (x (m + (j + 1)))
          ≤ dist (x m) (x (m + j)) + dist (x (m + j)) (x (m + j + 1)) := dist_triangle _ _ _
        _ ≤ (∑ i ∈ range j, k ^ (m + i)) * dist (x 0) (x 1) +
              k ^ (m + j) * dist (x 0) (x 1) :=
            add_le_add ih (dist_succ_le_pow_mul_of_isProximalContractionWith hT hx (m + j))
        _ = (∑ i ∈ range (j + 1), k ^ (m + i)) * dist (x 0) (x 1) := by
            rw [sum_range_succ, add_mul]
  have hgeom_id : ∀ t : ℕ, (1 - k) * (∑ i ∈ range t, k ^ i) = 1 - k ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, mul_add, ih]
      ring
  have hgeom_le : ∑ i ∈ range d, k ^ i ≤ 1 / (1 - k) := by
    rw [le_div_iff₀' h1mk]
    linarith [hgeom_id d, pow_nonneg hk0 d]
  have hfactor : ∑ i ∈ range d, k ^ (m + i) = k ^ m * ∑ i ∈ range d, k ^ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ pow_add k m i
  calc dist (x m) (x (m + d))
      ≤ (k ^ m * ∑ i ∈ range d, k ^ i) * dist (x 0) (x 1) := by rwa [hfactor] at hsum_le
    _ ≤ (k ^ m * (1 / (1 - k))) * dist (x 0) (x 1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg hk0 m)) dist_nonneg
    _ = k ^ m / (1 - k) * dist (x 0) (x 1) := by ring

/-- Every $T$-proximal sequence of a proximal contraction $T : A \to B$ is a Cauchy sequence in
$(A, d)$. -/
theorem cauchySeq_of_isProximalSeq [PseudoMetricSpace X] {A B : Set X} {T : A → B} {x : ℕ → A}
    (hT : IsProximalContraction A B T) (hx : IsProximalSeq A B T x) : CauchySeq x := by
  obtain ⟨k, hk⟩ := isProximalContraction_iff.mp hT
  obtain ⟨_, hk1, _⟩ := isProximalContractionWith_iff.mp hk
  refine cauchySeq_of_le_geometric k (dist (x 0) (x 1)) hk1 fun n ↦ ?_
  simpa only [mul_comm (k ^ n)] using dist_succ_le_pow_mul_of_isProximalContractionWith hk hx n

end ProximalOrbit

/-! ### Limit Optimality and the Modified Proximal Contraction Principle -/

section MainTheorem

/-- If $T : A \to B$ is proximally continuous, the limit in $A$ of any convergent $T$-proximal
sequence is a best proximity point of $T$. -/
theorem isBestProximityPoint_of_tendsto_of_isProximallyContinuous {X : Type*}
    [PseudoMetricSpace X] {A B : Set X} {T : A → B} {x : ℕ → A} {xBar : A}
    (hx : IsProximalSeq A B T x) (hlim : Tendsto x atTop (𝓝 xBar))
    (hT_cont : IsProximallyContinuous A B T) :
    IsBestProximityPoint A B T xBar := by
  have hTx : Tendsto (fun n ↦ (T (x n) : X)) atTop (𝓝 (T xBar : X)) :=
    tendsto_subtype_rng.mp ((isProximallyContinuousAt_iff.mp
      (isProximallyContinuous_iff.mp hT_cont xBar)) x hx hlim)
  have hx_succ : Tendsto (fun n ↦ (x (n + 1) : X)) atTop (𝓝 (xBar : X)) :=
    (tendsto_subtype_rng.mp hlim).comp (tendsto_add_atTop_nat 1)
  have hd_lim : Tendsto (fun n ↦ dist (x (n + 1) : X) (T (x n) : X)) atTop
      (𝓝 (dist (xBar : X) (T xBar : X))) :=
    hx_succ.dist hTx
  have hd_const : Tendsto (fun n ↦ dist (x (n + 1) : X) (T (x n) : X)) atTop
      (𝓝 (setInfDist A B)) :=
    tendsto_const_nhds.congr fun n ↦ (isProximalSeq_iff.mp hx n).symm
  exact isBestProximityPoint_iff.mpr (tendsto_nhds_unique hd_lim hd_const)

/-- On a metric space, if $T(A_0) \subseteq B_0$, $T$ is a proximal contraction, and $A_0$ is
proximally closed in $A$, then the limit in $A$ of any $T$-proximal sequence starting in $A_0$ is a
best proximity point of $T$. -/
theorem isBestProximityPoint_of_tendsto_of_isProximallyClosed {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B} {x : ℕ → A} {xBar : A}
    (hx0 : (x 0 : X) ∈ proximalSubset A B) (hx : IsProximalSeq A B T x)
    (hlim : Tendsto x atTop (𝓝 xBar))
    (hTA₀ : ∀ z : A, (z : X) ∈ proximalSubset A B → (T z : X) ∈ proximalSubset B A)
    (hT : IsProximalContraction A B T)
    (hA₀_closed : IsProximallyClosed A B T (proximalSubset A B)) :
    IsBestProximityPoint A B T xBar := by
  have hxBar_A₀ : (xBar : X) ∈ proximalSubset A B :=
    (isProximallyClosed_iff.mp hA₀_closed).2 x xBar hx (hx.mem_proximalSubset hx0) hlim
  obtain ⟨w_val, hwA₀, hw_dist⟩ := exists_mem_proximalSubset_of_mem (hTA₀ xBar hxBar_A₀)
  let w : A := ⟨w_val, proximalSubset_subset A B hwA₀⟩
  have hw_eq : dist (w : X) (T xBar : X) = setInfDist A B :=
    (dist_comm _ _).trans (hw_dist.trans (setInfDist_comm B A))
  obtain ⟨k, hk⟩ := isProximalContraction_iff.mp hT
  obtain ⟨_, _, hcon⟩ := isProximalContractionWith_iff.mp hk
  have hw_lim : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun n ↦ k * dist (x n) xBar) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hlim).const_mul k
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hcon (x n) xBar (x (n + 1)) w (isProximalSeq_iff.mp hx n) hw_eq) h0
  have hw_xBar : w = xBar :=
    tendsto_nhds_unique hw_lim (hlim.comp (tendsto_add_atTop_nat 1))
  simpa only [isBestProximityPoint_iff, hw_xBar] using hw_eq

/-- **Modified proximal contraction principle**: let $(X, d)$ be a metric space, $A, B \subseteq X$,
and $T : A \to B$. Assume:
1. $A_0$ is nonempty;
2. $T(A_0) \subseteq B_0$;
3. $T$ is a proximal contraction;
4. $A$ is proximally complete;
5. either $T$ is proximally continuous or $A_0$ is proximally closed in $A$.

Then $T$ admits a unique best proximity point $x^* \in A$, and for every $x_0 \in A$ with
$x_0 \in A_0$, there exists a unique $T$-proximal sequence starting at $x_0$, and every
$T$-proximal sequence starting at $x_0$ converges to $x^*$. -/
theorem existsUnique_bestProximityPoint_of_proximallyComplete {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B}
    (hA₀ : (proximalSubset A B).Nonempty)
    (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    (hT : IsProximalContraction A B T)
    (hA_comp : IsProximallyComplete A B T)
    (h_reg : IsProximallyContinuous A B T ∨ IsProximallyClosed A B T (proximalSubset A B)) :
    ∃ xStar : A,
      IsBestProximityPoint A B T xStar ∧
      (∀ y : A, IsBestProximityPoint A B T y → y = xStar) ∧
      ∀ x₀ : A, (x₀ : X) ∈ proximalSubset A B →
        (∃! x : ℕ → A, x 0 = x₀ ∧ IsProximalSeq A B T x) ∧
          ∀ x : ℕ → A, x 0 = x₀ → IsProximalSeq A B T x → Tendsto x atTop (𝓝 xStar) := by
  have horbit : ∀ x₀ : A, (x₀ : X) ∈ proximalSubset A B →
      ∃ x : ℕ → A, x 0 = x₀ ∧ IsProximalSeq A B T x ∧
        ∃ xBar : A, IsBestProximityPoint A B T xBar ∧ Tendsto x atTop (𝓝 xBar) := by
    intro x₀ hx₀
    obtain ⟨x, hx0, _, hx⟩ := exists_proximalSeq_of_mapsTo_proximalSubset hTA₀ hx₀
    have hcauchy : CauchySeq x := cauchySeq_of_isProximalSeq hT hx
    obtain ⟨xBar, hlim⟩ := (isProximallyComplete_iff.mp hA_comp) x hx hcauchy
    have hxBar : IsBestProximityPoint A B T xBar := by
      rcases h_reg with hcont | hclosed
      · exact isBestProximityPoint_of_tendsto_of_isProximallyContinuous hx hlim hcont
      · exact isBestProximityPoint_of_tendsto_of_isProximallyClosed (hx0.symm ▸ hx₀)
          hx hlim hTA₀ hT hclosed
    exact ⟨x, hx0, hx, xBar, hxBar, hlim⟩
  obtain ⟨z₀, hz₀⟩ := hA₀
  obtain ⟨_, _, _, xStar, hxStar, _⟩ := horbit ⟨z₀, proximalSubset_subset A B hz₀⟩ hz₀
  refine ⟨xStar, hxStar, fun y hy ↦ hT.eq_of_isBestProximityPoint hy hxStar, fun x₀ hx₀ ↦ ?_⟩
  refine ⟨existsUnique_proximalSeq hTA₀ hT hx₀, fun y hy0 hy ↦ ?_⟩
  obtain ⟨x, hx0, hx, xBar, hxBar, hlim⟩ := horbit x₀ hx₀
  have hyx : y = x := eq_of_isProximalSeq_of_isProximalContraction hT (hy0.trans hx0.symm) hy hx
  have hxBar_eq : xBar = xStar := hT.eq_of_isBestProximityPoint hxBar hxStar
  rwa [hyx, ← hxBar_eq]

/-- Deduction of Basha's proximal contraction theorem directly from the modified proximal
contraction principle: completeness of $X$ and closedness of $A$ yield proximal completeness of
$A$, while approximative compactness of $B$ with respect to $A$ yields proximal closedness of
$A_0$ in $A$. -/
theorem basha_bestProximityPoint_of_main_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    {A B : Set X} {T : A → B}
    (hA₀ : (proximalSubset A B).Nonempty)
    (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    (hT : IsProximalContraction A B T) (hA_closed : IsClosed A)
    (hB_ac : IsApproximativelyCompactWRT B A) :
    ∃ xStar : A,
      IsBestProximityPoint A B T xStar ∧
      (∀ y : A, IsBestProximityPoint A B T y → y = xStar) ∧
      ∀ x₀ : A, (x₀ : X) ∈ proximalSubset A B →
        (∃! x : ℕ → A, x 0 = x₀ ∧ IsProximalSeq A B T x) ∧
          ∀ x : ℕ → A, x 0 = x₀ → IsProximalSeq A B T x → Tendsto x atTop (𝓝 xStar) :=
  existsUnique_bestProximityPoint_of_proximallyComplete hA₀ hTA₀ hT
    (isProximallyComplete_of_isComplete T hA_closed.isComplete)
    (Or.inr (isProximallyClosed_proximalSubset_of_isApproximativelyCompactWRT T hB_ac))

/-- Specialization of the modified proximal contraction principle to $A = B = X$, recovering the
classical Banach contraction principle on any nonempty complete metric space. -/
theorem banach_contraction_of_main_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) :
    ∃ xStar : X,
      Function.IsFixedPt f xStar ∧
      (∀ y : X, Function.IsFixedPt f y → y = xStar) ∧
      ∀ x₀ : X, Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 xStar) := by
  let T : ↥(univ : Set X) → ↥(univ : Set X) := fun x ↦ ⟨f x.1, trivial⟩
  have hA₀ : (proximalSubset (univ : Set X) (univ : Set X)).Nonempty := by
    rw [proximalSubset_self]
    exact univ_nonempty
  have hTA₀ : ∀ x : ↥(univ : Set X),
      (x : X) ∈ proximalSubset (univ : Set X) (univ : Set X) →
        (T x : X) ∈ proximalSubset (univ : Set X) (univ : Set X) := by
    simp [proximalSubset_self]
  have hT : IsProximalContraction (univ : Set X) (univ : Set X) T :=
    isProximalContraction_univ_iff_exists_contractingWith.mpr ⟨K, hf⟩
  have hcomp : IsProximallyComplete (univ : Set X) (univ : Set X) T :=
    isProximallyComplete_of_isComplete T isClosed_univ.isComplete
  have hclosed : IsProximallyClosed (univ : Set X) (univ : Set X) T
      (proximalSubset (univ : Set X) (univ : Set X)) := by
    rw [proximalSubset_self]
    exact isProximallyClosed_of_isClosed T Subset.rfl isClosed_univ
  obtain ⟨xStar, hxStar, huniq, hconv⟩ :=
    existsUnique_bestProximityPoint_of_proximallyComplete hA₀ hTA₀ hT hcomp (Or.inr hclosed)
  have hfix : Function.IsFixedPt f xStar.1 := by
    have heq := isBestProximityPoint_self_iff.mp hxStar
    exact Subtype.ext_iff.mp heq
  refine ⟨xStar.1, hfix, fun y hy ↦ ?_, fun x₀ ↦ ?_⟩
  · have hy_bp : IsBestProximityPoint (univ : Set X) (univ : Set X) T ⟨y, trivial⟩ :=
      isBestProximityPoint_self_iff.mpr (Subtype.ext hy)
    exact congrArg Subtype.val (huniq ⟨y, trivial⟩ hy_bp)
  · have hx₀ : ((⟨x₀, trivial⟩ : ↥(univ : Set X)) : X) ∈
        proximalSubset (univ : Set X) (univ : Set X) := by
      simp [proximalSubset_self]
    have hseq : IsProximalSeq (univ : Set X) (univ : Set X) T
        (fun n ↦ ⟨f^[n] x₀, trivial⟩) :=
      isProximalSeq_univ_iff_iterate.mpr fun _ ↦ rfl
    have htend := (hconv ⟨x₀, trivial⟩ hx₀).2 (fun n ↦ ⟨f^[n] x₀, trivial⟩) rfl hseq
    exact tendsto_subtype_rng.mp htend

end MainTheorem

/-! ### Non-Closed, Non-Complete 2D Witness Separating Theorem 2 from Theorem 1 -/

section NonVacuityWitness

/-- Lower horizontal half-open segment $[0, 1) \times \{0\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
def stripA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ico (0 : ℝ) 1 ∧ x 1 = 0}

/-- Definitional unfolding of `stripA`. -/
theorem stripA_def :
    stripA = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ico (0 : ℝ) 1 ∧ x 1 = 0} := by
  rfl

/-- Membership characterization of `stripA`. -/
@[simp, grind =]
theorem mem_stripA_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stripA ↔ (0 ≤ x 0 ∧ x 0 < 1) ∧ x 1 = 0 :=
  Iff.rfl

/-- Upper horizontal half-open segment $[0, 1) \times \{1\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
def stripB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 = 1}

/-- Definitional unfolding of `stripB`. -/
theorem stripB_def :
    stripB = {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 = 1} := by
  rfl

/-- Membership characterization of `stripB`. -/
@[simp, grind =]
theorem mem_stripB_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ stripB ↔ (0 ≤ y 0 ∧ y 0 < 1) ∧ y 1 = 1 :=
  Iff.rfl

private theorem single_pair_mem_stripA {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    a • EuclideanSpace.single 0 (1 : ℝ) ∈ stripA := by
  refine mem_stripA_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [ha0, ha1]

private theorem single_pair_mem_stripB {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    a • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) ∈ stripB := by
  refine mem_stripB_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [ha0, ha1]

private theorem dist_sq_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem eq_single_of_mem_stripA {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ stripA) :
    x = x 0 • EuclideanSpace.single 0 (1 : ℝ) := by
  have hx1 := (mem_stripA_iff.mp hx).2
  ext i
  fin_cases i <;> simp [hx1]

/-- Non-self mapping $T : [0, 1) \times \{0\} \to [0, 1) \times \{1\}$ sending
$(x_0, 0) \mapsto (x_0 / 2, 1)$. -/
noncomputable def stripMap : stripA → stripB :=
  fun x ↦ ⟨(x.1 0 / 2) • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ), by
    have hx := mem_stripA_iff.mp x.2
    exact single_pair_mem_stripB (by linarith [hx.1.1]) (by linarith [hx.1.2])⟩

/-- Definitional unfolding of `stripMap`. -/
theorem stripMap_def :
    stripMap = fun x : stripA ↦
      ⟨(x.1 0 / 2) • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ), by
        have hx := mem_stripA_iff.mp x.2
        exact single_pair_mem_stripB (by linarith [hx.1.1]) (by linarith [hx.1.2])⟩ := by
  rfl

/-- First coordinate of `stripMap x`. -/
@[simp, grind =]
theorem stripMap_apply_zero (x : stripA) :
    (stripMap x : EuclideanSpace ℝ (Fin 2)) 0 = x.1 0 / 2 := by
  simp [stripMap]

/-- Second coordinate of `stripMap x`. -/
@[simp, grind =]
theorem stripMap_apply_one (x : stripA) :
    (stripMap x : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by
  simp [stripMap]

/-- Joint intended-domain witness in `EuclideanSpace ℝ (Fin 2)` showing that `stripA` and `stripB`
are disjoint, neither closed nor complete (so Basha's classical closed-subset proximal contraction
theorem does not apply), have positive separation $d(A, B) = 1$, and satisfy all hypotheses of the
modified proximal contraction principle simultaneously with unique best proximity point
$(0, 0)$. -/
theorem mainTheorem_witness_euclideanPlane :
    Disjoint stripA stripB ∧
    ¬ IsClosed stripA ∧
    ¬ IsClosed stripB ∧
    ¬ IsComplete stripA ∧
    setInfDist stripA stripB = 1 ∧
    (proximalSubset stripA stripB).Nonempty ∧
    (∀ x : stripA,
      (x : EuclideanSpace ℝ (Fin 2)) ∈ proximalSubset stripA stripB →
        (stripMap x : EuclideanSpace ℝ (Fin 2)) ∈ proximalSubset stripB stripA) ∧
    IsProximalContraction stripA stripB stripMap ∧
    IsProximallyComplete stripA stripB stripMap ∧
    IsProximallyContinuous stripA stripB stripMap ∧
    IsProximallyClosed stripA stripB stripMap (proximalSubset stripA stripB) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h0_memA : (0 : EuclideanSpace ℝ (Fin 2)) ∈ stripA := by simp
  have he₁_memB : e₁ ∈ stripB := by simp [e₁]
  have hdisj : Disjoint stripA stripB := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    linarith [(mem_stripA_iff.mp hxA).2, (mem_stripB_iff.mp hxB).2]
  have h0_tend : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hshift := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine hshift.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      push_cast
      ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have h_ico : ∀ n : ℕ, 0 ≤ 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 := fun n ↦ by
    constructor
    · have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_le_one_of_le₀ this (by positivity)]
    · linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hnot_clA : ¬ IsClosed stripA := by
    intro hcl
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • e₀
    have hs_mem : ∀ n, s n ∈ stripA := fun n ↦
      single_pair_mem_stripA (h_ico n).1 (h_ico n).2
    have hs_lim : Tendsto s atTop (𝓝 e₀) := by
      simpa [s] using h0_tend.smul_const e₀
    have hmem := hcl.mem_of_tendsto hs_lim (Eventually.of_forall hs_mem)
    have hlt := (mem_stripA_iff.mp hmem).1.2
    simp [e₀] at hlt
  have hnot_clB : ¬ IsClosed stripB := by
    intro hcl
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • e₀ + e₁
    have hs_mem : ∀ n, s n ∈ stripB := fun n ↦
      single_pair_mem_stripB (h_ico n).1 (h_ico n).2
    have hs_lim : Tendsto s atTop (𝓝 (e₀ + e₁)) := by
      simpa [s] using (h0_tend.smul_const e₀).add tendsto_const_nhds
    have hmem := hcl.mem_of_tendsto hs_lim (Eventually.of_forall hs_mem)
    have hlt := (mem_stripB_iff.mp hmem).1.2
    simp [e₀, e₁] at hlt
  have hnot_compA : ¬ IsComplete stripA := fun hcomp ↦ hnot_clA hcomp.isClosed
  have hdist_sq : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ stripA → y ∈ stripB →
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + 1 := by
    intro x y hx hy
    rw [dist_sq_fin2, (mem_stripA_iff.mp hx).2, (mem_stripB_iff.mp hy).2]
    ring
  have hsep : setInfDist stripA stripB = 1 := by
    apply le_antisymm
    · calc setInfDist stripA stripB
          ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) e₁ := setInfDist_le_dist h0_memA he₁_memB
        _ = 1 := by simp [e₁]
    · refine (le_setInfDist_iff ⟨0, h0_memA⟩ ⟨e₁, he₁_memB⟩).mpr fun x hx y hy ↦ ?_
      have hsq := hdist_sq hx hy
      nlinarith [sq_nonneg (x 0 - y 0), (dist_nonneg : 0 ≤ dist x y)]
  have hA₀_eq : proximalSubset stripA stripB = stripA := by
    refine Subset.antisymm (proximalSubset_subset _ _) fun x hx ↦ ?_
    have hx' := mem_stripA_iff.mp hx
    let y : EuclideanSpace ℝ (Fin 2) := (x 0) • e₀ + e₁
    have hy : y ∈ stripB := single_pair_mem_stripB hx'.1.1 hx'.1.2
    refine mem_proximalSubset_iff.mpr ⟨hx, y, hy, ?_⟩
    rw [hsep]
    have hsq := hdist_sq hx hy
    have hy0 : y 0 = x 0 := by simp [y, e₀, e₁]
    rw [hy0] at hsq
    nlinarith [(dist_nonneg : 0 ≤ dist x y)]
  have hB₀_eq : proximalSubset stripB stripA = stripB := by
    refine Subset.antisymm (proximalSubset_subset _ _) fun y hy ↦ ?_
    have hy' := mem_stripB_iff.mp hy
    let x : EuclideanSpace ℝ (Fin 2) := (y 0) • e₀
    have hx : x ∈ stripA := single_pair_mem_stripA hy'.1.1 hy'.1.2
    refine mem_proximalSubset_symm_iff.mpr ⟨hy, x, hx, ?_⟩
    rw [hsep]
    have hsq := hdist_sq hx hy
    have hx0 : x 0 = y 0 := by simp [x, e₀]
    rw [hx0] at hsq
    nlinarith [(dist_nonneg : 0 ≤ dist x y)]
  have hA₀_ne : (proximalSubset stripA stripB).Nonempty := by
    rw [hA₀_eq]
    exact ⟨0, h0_memA⟩
  have hTA₀ : ∀ x : stripA,
      (x : EuclideanSpace ℝ (Fin 2)) ∈ proximalSubset stripA stripB →
        (stripMap x : EuclideanSpace ℝ (Fin 2)) ∈ proximalSubset stripB stripA := by
    intro x _
    rw [hB₀_eq]
    exact (stripMap x).2
  have hstep_coord : ∀ x u : stripA,
      dist (u : EuclideanSpace ℝ (Fin 2)) (stripMap x : EuclideanSpace ℝ (Fin 2)) = 1 →
        u.1 0 = x.1 0 / 2 := by
    intro x u hd
    have hsq := hdist_sq u.2 (stripMap x).2
    rw [hd, one_pow, stripMap_apply_zero] at hsq
    nlinarith [sq_nonneg (u.1 0 - x.1 0 / 2)]
  have hdist_stripA : ∀ u v : stripA,
      dist (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) = |u.1 0 - v.1 0| := by
    intro u v
    have hsq : dist (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) ^ 2 =
        (u.1 0 - v.1 0) ^ 2 := by
      rw [dist_sq_fin2, (mem_stripA_iff.mp u.2).2, (mem_stripA_iff.mp v.2).2]
      ring
    calc dist (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2))
        = Real.sqrt (dist (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ = Real.sqrt ((u.1 0 - v.1 0) ^ 2) := by rw [hsq]
      _ = |u.1 0 - v.1 0| := Real.sqrt_sq_eq_abs _
  have hT_con : IsProximalContraction stripA stripB stripMap := by
    refine isProximalContraction_iff.mpr ⟨1 / 2, isProximalContractionWith_iff.mpr
      ⟨by norm_num, by norm_num, fun x y u v hu hv ↦ ?_⟩⟩
    rw [hsep] at hu hv
    rw [hdist_stripA u v, hdist_stripA x y, hstep_coord x u hu, hstep_coord y v hv]
    have hsub : x.1 0 / 2 - y.1 0 / 2 = (1 / 2 : ℝ) * (x.1 0 - y.1 0) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hseq_lim : ∀ x : ℕ → stripA, IsProximalSeq stripA stripB stripMap x →
      Tendsto x atTop (𝓝 ⟨0, h0_memA⟩) := by
    intro x hx
    have hrec : ∀ n, (x n).1 0 = (x 0).1 0 * (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hm := isProximalSeq_iff.mp hx m
        rw [hsep] at hm
        rw [hstep_coord (x m) (x (m + 1)) hm, ih]
        ring
    rw [tendsto_subtype_rng]
    have hpow : Tendsto (fun n : ℕ ↦ (x 0).1 0 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((x 0).1 0)
    have hvec : Tendsto (fun n : ℕ ↦ ((x 0).1 0 * (1 / 2 : ℝ) ^ n) • e₀) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      simpa using hpow.smul_const e₀
    refine hvec.congr fun n ↦ ?_
    rw [← hrec n]
    exact (eq_single_of_mem_stripA (x n).2).symm
  have hcomp : IsProximallyComplete stripA stripB stripMap :=
    isProximallyComplete_iff.mpr fun x hx _ ↦ ⟨⟨0, h0_memA⟩, hseq_lim x hx⟩
  have hcont_map : Continuous stripMap := by
    refine Continuous.subtype_mk ?_ _
    have hc0 : Continuous (fun x : stripA ↦ x.1 0 / 2) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val).div_const 2)
    exact (hc0.smul continuous_const).add continuous_const
  have hprox_cont : IsProximallyContinuous stripA stripB stripMap :=
    isProximallyContinuous_of_continuous hcont_map
  have hprox_closed : IsProximallyClosed stripA stripB stripMap (proximalSubset stripA stripB) := by
    rw [hA₀_eq]
    exact isProximallyClosed_iff.mpr ⟨Subset.rfl, fun _ a _ _ _ ↦ a.2⟩
  exact ⟨hdisj, hnot_clA, hnot_clB, hnot_compA, hsep, hA₀_ne, hTA₀, hT_con, hcomp,
    hprox_cont, hprox_closed⟩

end NonVacuityWitness

end Papers.arxiv_2405_02635
