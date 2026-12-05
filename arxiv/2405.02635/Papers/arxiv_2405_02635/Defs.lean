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

public import PaperLib.Topology.FixedPoint.BestProximity

/-!
# Proximal Sequences, Proximal Completeness, Closedness, and Continuity (`arXiv:2405.02635v1`)

This module formalizes the preliminary correspondence, the typographical note on $B_0$, and the
metrical definitions and Proposition 1 of Aftab Alam, *A modified proximal contraction principle
with applications to variational inequality problems* (`arXiv:2405.02635v1`,
`main.tex`), proved under standard Lean axioms over canonical
`Mathlib` and `PaperLib` metric carriers (`Metric.infDist`, `Metric.setInfDist`,
`Metric.proximalSubset`, `Metric.IsBestProximityPoint`, `Metric.IsProximalContraction`, and
`Metric.IsApproximativelyCompactWRT`).

## Main declarations

- `Papers.arxiv_2405_02635.literalB0`, `Papers.arxiv_2405_02635.errata_literalB0_empty_Icc`:
  the literal formula $\{y \in A : \exists x \in A,\, d(x, y) = d(A, B)\}$ printed for $B_0$ in
  Preliminaries (`main.tex:79`) and a non-degenerate compact-interval counterexample on
  $[0, 1], [3, 4] \subseteq \mathbb{R}$ refuting `main.tex:82-83` and `main.tex:106-107` unless
  repaired to `Metric.proximalSubset B A`.
- `Papers.arxiv_2405_02635.isProximalContraction_univ_iff_exists_contractingWith`:
  equivalence between proximal contractions on $A = B = X$ and `ContractingWith` (`main.tex:94-95`).
- `Papers.arxiv_2405_02635.IsProximalSeq`, `Papers.arxiv_2405_02635.isProximalSeq_self_iff`,
  `Papers.arxiv_2405_02635.isProximalSeq_univ_iff_iterate`: $T$-proximal sequences and their
  reduction to Picard iterations when $A = B = X$ (`main.tex:127-133`).
- `Papers.arxiv_2405_02635.IsProximallyComplete`,
  `Papers.arxiv_2405_02635.isProximallyComplete_of_isComplete`: proximally complete subspaces and
  implication from metric completeness (`main.tex:135-137`).
- `Papers.arxiv_2405_02635.IsProximallyClosed`,
  `Papers.arxiv_2405_02635.isProximallyClosed_of_isClosed`,
  `Papers.arxiv_2405_02635.isProximallyClosed_of_isClosed_preimage`,
  `Papers.arxiv_2405_02635.infDist_le_dist_apply_le_add`,
  `Papers.arxiv_2405_02635.tendsto_dist_apply_infDist_of_isProximalSeq`,
  `Papers.arxiv_2405_02635.isProximallyClosed_proximalSubset_of_isApproximativelyCompactWRT`:
  proximally closed subspaces and Proposition 1 (`main.tex:139-163`, Eq. (1)).
- `Papers.arxiv_2405_02635.IsProximallyContinuousAt`,
  `Papers.arxiv_2405_02635.IsProximallyContinuous`,
  `Papers.arxiv_2405_02635.isProximallyContinuousAt_of_continuousAt`,
  `Papers.arxiv_2405_02635.isProximallyContinuous_of_continuous`: proximal continuity at a point
  and on $A$, and implication from continuity (`main.tex:165-172`).

## Source correspondence

- `main.tex`:
  - Preliminaries (`main.tex:74-108`): set separation `Metric.setInfDist`, point-to-set distance
    `Metric.infDist`, proximal subsets `Metric.proximalSubset A B` ($A_0$) and
    `Metric.proximalSubset B A` ($B_0$), `Metric.IsBestProximityPoint`,
    `Metric.IsProximalContraction`, `isProximalContraction_univ_iff_exists_contractingWith`,
    `Metric.IsApproximativelyCompactWRT`.
  - Section 3 definitions & Proposition 1 (`main.tex:127-172`, Eq. (1)): `IsProximalSeq`,
    `isProximalSeq_univ_iff_iterate`, `IsProximallyComplete`, `isProximallyComplete_of_isComplete`,
    `IsProximallyClosed`, `isProximallyClosed_of_isClosed`,
    `isProximallyClosed_proximalSubset_of_isApproximativelyCompactWRT`,
    `IsProximallyContinuousAt`, `IsProximallyContinuous`, `isProximallyContinuous_of_continuous`.
  - See `README.md#formalization-notes` for the typographical domain notes on $B_0$ (`main.tex:79`)
    and Definition 7 (`main.tex:170`).
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2405_02635

/-! ### Section 2 Correspondence and Typographical Counterexample for $B_0$ -/

section Preliminaries

/-- The literal set $\{y \in A \mid \exists x \in A,\, d(x, y) = d(A, B)\}$ printed with the
typographical domain $y \in A$ in the display for $B_0$. -/
def literalB0 {X : Type*} [PseudoMetricSpace X] (A B : Set X) : Set X :=
  {y ∈ A | ∃ x ∈ A, dist x y = setInfDist A B}

/-- Definitional unfolding of `literalB0`. -/
theorem literalB0_def {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    literalB0 A B = {y ∈ A | ∃ x ∈ A, dist x y = setInfDist A B} := by
  rfl

/-- Membership characterization of `literalB0`. -/
@[simp, grind =]
theorem mem_literalB0_iff {X : Type*} [PseudoMetricSpace X] {A B : Set X} {y : X} :
    y ∈ literalB0 A B ↔ y ∈ A ∧ ∃ x ∈ A, dist x y = setInfDist A B :=
  Iff.rfl

/-- Counterexample on non-degenerate compact intervals $A = [0, 1]$ and $B = [3, 4]$ in $\mathbb{R}$
showing that $A$ is compact, $B$ is approximatively compact with respect to $A$, and
$A_0 = \{1\}$ is nonempty (with $d(A, B) = 2$), whereas `literalB0 A B` is empty because
$|x - y| \le 1 < 2$ for all $x, y \in [0, 1]$. -/
theorem errata_literalB0_empty_Icc :
    let A : Set ℝ := Icc 0 1
    let B : Set ℝ := Icc 3 4
    A.Nontrivial ∧ B.Nontrivial ∧ IsCompact A ∧ IsApproximativelyCompactWRT B A ∧
      setInfDist A B = 2 ∧ (proximalSubset A B).Nonempty ∧ literalB0 A B = ∅ := by
  dsimp only
  have hA_nt : (Icc (0 : ℝ) 1).Nontrivial := ⟨0, by norm_num, 1, by norm_num, by norm_num⟩
  have hB_nt : (Icc (3 : ℝ) 4).Nontrivial := ⟨3, by norm_num, 4, by norm_num, by norm_num⟩
  have hAc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hBac : IsApproximativelyCompactWRT (Icc (3 : ℝ) 4) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.isApproximativelyCompactWRT _
  have hsep : setInfDist (Icc (0 : ℝ) 1) (Icc (3 : ℝ) 4) = 2 := by
    apply le_antisymm
    · calc setInfDist (Icc (0 : ℝ) 1) (Icc (3 : ℝ) 4)
          ≤ dist (1 : ℝ) 3 := setInfDist_le_dist (by norm_num) (by norm_num)
        _ = 2 := by norm_num [Real.dist_eq]
    · refine (le_setInfDist_iff hA_nt.nonempty hB_nt.nonempty).mpr fun x hx y hy ↦ ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2, hy.1])]
      linarith [hx.2, hy.1]
  have hA₀ : (proximalSubset (Icc (0 : ℝ) 1) (Icc (3 : ℝ) 4)).Nonempty := by
    refine ⟨1, mem_proximalSubset_iff.mpr ⟨by norm_num, 3, by norm_num, ?_⟩⟩
    rw [hsep, Real.dist_eq]
    norm_num
  have hempty : literalB0 (Icc (0 : ℝ) 1) (Icc (3 : ℝ) 4) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    obtain ⟨hyA, x, hxA, hdist⟩ := mem_literalB0_iff.mp hy
    rw [hsep, Real.dist_eq] at hdist
    have habs : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hxA.1, hyA.2], by linarith [hxA.2, hyA.1]⟩
    linarith
  exact ⟨hA_nt, hB_nt, hAc, hBac, hsep, hA₀, hempty⟩

/-- On a metric space $X$, the restriction of a self-mapping $f : X \to X$ to $A = B = X$ is a
proximal contraction if and only if $f$ satisfies `ContractingWith K f` for some
$K : \mathbb{R}_{\ge 0}$. -/
theorem isProximalContraction_univ_iff_exists_contractingWith {X : Type*} [MetricSpace X]
    {f : X → X} :
    IsProximalContraction (univ : Set X) (univ : Set X) (fun x ↦ ⟨f x.1, trivial⟩) ↔
      ∃ K : ℝ≥0, ContractingWith K f := by
  rw [isProximalContraction_univ_iff]
  constructor
  · rintro ⟨k, hk0, hk1, hlip⟩
    refine ⟨⟨k, hk0⟩, ?_, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ hlip x y⟩
    exact Subtype.mk_lt_mk.mpr hk1
  · rintro ⟨K, hK1, hlip⟩
    exact ⟨(K : ℝ), K.2, hK1, fun x y ↦ lipschitzWith_iff_dist_le_mul.mp hlip x y⟩

end Preliminaries

/-! ### Section 3: Proximal Sequences, Completeness, Closedness, and Continuity -/

section ProximalNotions

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence $x : \mathbb{N} \to A$ in $A$ is *$T$-proximal* for $T : A \to B$ if
$d(x_{n+1}, T x_n) = d(A, B)$ for every $n \in \mathbb{N}$. -/
def IsProximalSeq (A B : Set X) (T : A → B) (x : ℕ → A) : Prop :=
  ∀ n : ℕ, dist (x (n + 1) : X) (T (x n) : X) = setInfDist A B

/-- Definitional unfolding of `IsProximalSeq`. -/
theorem isProximalSeq_def (A B : Set X) (T : A → B) (x : ℕ → A) :
    IsProximalSeq A B T x = ∀ n : ℕ, dist (x (n + 1) : X) (T (x n) : X) = setInfDist A B := by
  rfl

/-- Logical equivalence unfolding `IsProximalSeq`. -/
@[simp, grind =]
theorem isProximalSeq_iff {A B : Set X} {T : A → B} {x : ℕ → A} :
    IsProximalSeq A B T x ↔ ∀ n : ℕ, dist (x (n + 1) : X) (T (x n) : X) = setInfDist A B :=
  Iff.rfl

/-- Every positive-index term $x_{n+1}$ of a $T$-proximal sequence belongs to $A_0$. -/
theorem IsProximalSeq.succ_mem_proximalSubset {A B : Set X} {T : A → B} {x : ℕ → A}
    (hx : IsProximalSeq A B T x) (n : ℕ) :
    (x (n + 1) : X) ∈ proximalSubset A B :=
  mem_proximalSubset_iff.mpr ⟨(x (n + 1)).2, (T (x n) : X), (T (x n)).2, hx n⟩

/-- If a $T$-proximal sequence starts at $x_0 \in A_0$, then every term $x_n$ belongs to $A_0$. -/
theorem IsProximalSeq.mem_proximalSubset {A B : Set X} {T : A → B} {x : ℕ → A}
    (hx : IsProximalSeq A B T x) (hx0 : (x 0 : X) ∈ proximalSubset A B) :
    ∀ n : ℕ, (x n : X) ∈ proximalSubset A B
  | 0 => hx0
  | n + 1 => hx.succ_mem_proximalSubset n

/-- Shifting a $T$-proximal sequence by $k$ steps preserves $T$-proximality. -/
theorem IsProximalSeq.shift {A B : Set X} {T : A → B} {x : ℕ → A}
    (hx : IsProximalSeq A B T x) (k : ℕ) :
    IsProximalSeq A B T (fun n ↦ x (n + k)) :=
  fun n ↦ by simpa only [Nat.add_right_comm n k 1] using hx (n + k)

/-- The subspace $(A, d)$ is *proximally complete* with respect to $B$ and $T : A \to B$ if every
$T$-proximal Cauchy sequence in $A$ converges to a point of $A$. -/
def IsProximallyComplete (A B : Set X) (T : A → B) : Prop :=
  ∀ x : ℕ → A, IsProximalSeq A B T x → CauchySeq x → ∃ a : A, Tendsto x atTop (𝓝 a)

/-- Definitional unfolding of `IsProximallyComplete`. -/
theorem isProximallyComplete_def (A B : Set X) (T : A → B) :
    IsProximallyComplete A B T =
      (∀ x : ℕ → A, IsProximalSeq A B T x → CauchySeq x → ∃ a : A, Tendsto x atTop (𝓝 a)) := by
  rfl

/-- Logical equivalence unfolding `IsProximallyComplete`. -/
@[simp, grind =]
theorem isProximallyComplete_iff {A B : Set X} {T : A → B} :
    IsProximallyComplete A B T ↔
      ∀ x : ℕ → A, IsProximalSeq A B T x → CauchySeq x → ∃ a : A, Tendsto x atTop (𝓝 a) :=
  Iff.rfl

/-- Every complete subspace $A \subseteq X$ of a pseudometric space is proximally complete for any
$B \subseteq X$ and $T : A \to B$. -/
theorem isProximallyComplete_of_isComplete {A B : Set X} (T : A → B) (hA : IsComplete A) :
    IsProximallyComplete A B T := by
  have _ : CompleteSpace ↥A := completeSpace_coe_iff_isComplete.mpr hA
  exact fun _ _ hcauchy ↦ cauchySeq_tendsto_of_complete hcauchy

/-- A subset $E \subseteq A$ is a *proximally closed* subspace of $A$ with respect to $B$ and
$T : A \to B$ if $E \subseteq A$ and the limit in $A$ of every $T$-proximal sequence in $E$
converging in $A$ belongs to $E$. -/
def IsProximallyClosed (A B : Set X) (T : A → B) (E : Set X) : Prop :=
  E ⊆ A ∧ ∀ (x : ℕ → A) (a : A),
    IsProximalSeq A B T x → (∀ n, (x n : X) ∈ E) → Tendsto x atTop (𝓝 a) → (a : X) ∈ E

/-- Definitional unfolding of `IsProximallyClosed`. -/
theorem isProximallyClosed_def (A B : Set X) (T : A → B) (E : Set X) :
    IsProximallyClosed A B T E =
      (E ⊆ A ∧ ∀ (x : ℕ → A) (a : A),
        IsProximalSeq A B T x → (∀ n, (x n : X) ∈ E) → Tendsto x atTop (𝓝 a) → (a : X) ∈ E) := by
  rfl

/-- Logical equivalence unfolding `IsProximallyClosed`. -/
@[simp, grind =]
theorem isProximallyClosed_iff {A B : Set X} {T : A → B} {E : Set X} :
    IsProximallyClosed A B T E ↔
      E ⊆ A ∧ ∀ (x : ℕ → A) (a : A),
        IsProximalSeq A B T x → (∀ n, (x n : X) ∈ E) → Tendsto x atTop (𝓝 a) → (a : X) ∈ E :=
  Iff.rfl

/-- Every subset $E \subseteq A$ closed in the ambient space $X$ is proximally closed in $A$. -/
theorem isProximallyClosed_of_isClosed {A B E : Set X} (T : A → B) (hEA : E ⊆ A)
    (hE : IsClosed E) : IsProximallyClosed A B T E :=
  ⟨hEA, fun _ _ _ hxE hlim ↦ hE.mem_of_tendsto (tendsto_subtype_rng.mp hlim)
    (Eventually.of_forall hxE)⟩

/-- Every subset $E \subseteq A$ that is closed in the subspace topology of $A$ is proximally
closed in $A$. -/
theorem isProximallyClosed_of_isClosed_preimage {A B E : Set X} (T : A → B) (hEA : E ⊆ A)
    (hE : IsClosed ((↑) ⁻¹' E : Set A)) : IsProximallyClosed A B T E :=
  ⟨hEA, fun _ _ _ hxE hlim ↦ hE.mem_of_tendsto hlim (Eventually.of_forall hxE)⟩

/-- Point-to-set distance sandwich along any $T$-proximal sequence: for every $a \in A$ and
$n \in \mathbb{N}$, $d(a, B) \le d(a, T x_n) \le d(a, x_{n+1}) + d(a, B)$. -/
theorem infDist_le_dist_apply_le_add {A B : Set X} {T : A → B} {x : ℕ → A}
    (hx : IsProximalSeq A B T x) (a : A) (n : ℕ) :
    infDist (a : X) B ≤ dist (a : X) (T (x n) : X) ∧
      dist (a : X) (T (x n) : X) ≤ dist (a : X) (x (n + 1) : X) + infDist (a : X) B := by
  have hB_ne : B.Nonempty := ⟨(T (x n) : X), (T (x n)).2⟩
  refine ⟨infDist_le_dist_of_mem (T (x n)).2, ?_⟩
  calc dist (a : X) (T (x n) : X)
      ≤ dist (a : X) (x (n + 1) : X) + dist (x (n + 1) : X) (T (x n) : X) :=
        dist_triangle _ _ _
    _ = dist (a : X) (x (n + 1) : X) + setInfDist A B := by rw [hx n]
    _ ≤ dist (a : X) (x (n + 1) : X) + infDist (a : X) B :=
        add_le_add_right (setInfDist_le_infDist a.2 hB_ne) _

/-- If a $T$-proximal sequence $(x_n)$ in $A$ converges to $a \in A$, then
$d(a, T x_n) \to d(a, B)$ and $d(a, B) = d(A, B)$. -/
theorem tendsto_dist_apply_infDist_of_isProximalSeq {A B : Set X} {T : A → B} {x : ℕ → A}
    {a : A} (hx : IsProximalSeq A B T x) (hlim : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n ↦ dist (a : X) (T (x n) : X)) atTop (𝓝 (infDist (a : X) B)) ∧
      infDist (a : X) B = setInfDist A B := by
  have hB_ne : B.Nonempty := ⟨(T (x 0) : X), (T (x 0)).2⟩
  have hsucc : Tendsto (fun n ↦ dist (a : X) (x (n + 1) : X)) atTop (𝓝 0) := by
    have hsub := (tendsto_subtype_rng.mp hlim).comp (tendsto_add_atTop_nat 1)
    exact (tendsto_iff_dist_tendsto_zero.mp hsub).congr fun n ↦ dist_comm _ _
  have hsand := fun n ↦ infDist_le_dist_apply_le_add hx a n
  have htend_inf : Tendsto (fun n ↦ dist (a : X) (T (x n) : X)) atTop (𝓝 (infDist (a : X) B)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hsucc.add tendsto_const_nhds) (fun n ↦ (hsand n).1) (fun n ↦ (hsand n).2)
  have hle_sep : ∀ n, dist (a : X) (T (x n) : X) ≤ dist (a : X) (x (n + 1) : X) + setInfDist A B :=
    fun n ↦ by simpa only [hx n] using dist_triangle (a : X) (x (n + 1) : X) (T (x n) : X)
  have hinf_le : infDist (a : X) B ≤ setInfDist A B :=
    le_of_tendsto_of_tendsto htend_inf (by simpa using hsucc.add tendsto_const_nhds)
      (Eventually.of_forall hle_sep)
  exact ⟨htend_inf, le_antisymm hinf_le (setInfDist_le_infDist a.2 hB_ne)⟩

/-- If $B$ is approximatively compact with respect to $A$, then the proximal subset $A_0$ is
proximally closed in $A$ for every mapping $T : A \to B$. -/
theorem isProximallyClosed_proximalSubset_of_isApproximativelyCompactWRT {A B : Set X}
    (T : A → B) (hB : IsApproximativelyCompactWRT B A) :
    IsProximallyClosed A B T (proximalSubset A B) := by
  refine ⟨proximalSubset_subset A B, fun x a hx _ hlim ↦ ?_⟩
  obtain ⟨htend_inf, hinf_eq⟩ := tendsto_dist_apply_infDist_of_isProximalSeq hx hlim
  obtain ⟨b, hbB, φ, hφ, hb_lim⟩ :=
    (isApproximativelyCompactWRT_iff.mp hB) (fun n ↦ (T (x n) : X)) (fun n ↦ (T (x n)).2)
      ⟨(a : X), a.2, htend_inf⟩
  have h1 : Tendsto (fun k ↦ dist (a : X) (T (x (φ k)) : X)) atTop (𝓝 (dist (a : X) b)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hb_lim
  have h2 : Tendsto (fun k ↦ dist (a : X) (T (x (φ k)) : X)) atTop (𝓝 (setInfDist A B)) :=
    (hinf_eq ▸ htend_inf).comp hφ.tendsto_atTop
  exact mem_proximalSubset_iff.mpr ⟨a.2, b, hbB, tendsto_nhds_unique h1 h2⟩

/-- A mapping $T : A \to B$ is *proximally continuous at $a \in A$* if for every $T$-proximal
sequence $(x_n)$ in $A$ converging to $a$, the image sequence $(T x_n)$ converges to $T a$. -/
def IsProximallyContinuousAt (A B : Set X) (T : A → B) (a : A) : Prop :=
  ∀ x : ℕ → A, IsProximalSeq A B T x → Tendsto x atTop (𝓝 a) → Tendsto (T ∘ x) atTop (𝓝 (T a))

/-- Definitional unfolding of `IsProximallyContinuousAt`. -/
theorem isProximallyContinuousAt_def (A B : Set X) (T : A → B) (a : A) :
    IsProximallyContinuousAt A B T a =
      (∀ x : ℕ → A, IsProximalSeq A B T x → Tendsto x atTop (𝓝 a) →
        Tendsto (T ∘ x) atTop (𝓝 (T a))) := by
  rfl

/-- Logical equivalence unfolding `IsProximallyContinuousAt`. -/
@[simp, grind =]
theorem isProximallyContinuousAt_iff {A B : Set X} {T : A → B} {a : A} :
    IsProximallyContinuousAt A B T a ↔
      ∀ x : ℕ → A, IsProximalSeq A B T x → Tendsto x atTop (𝓝 a) →
        Tendsto (T ∘ x) atTop (𝓝 (T a)) :=
  Iff.rfl

/-- A mapping $T : A \to B$ is *proximally continuous* if it is proximally continuous at every
point of $A$. -/
def IsProximallyContinuous (A B : Set X) (T : A → B) : Prop :=
  ∀ a : A, IsProximallyContinuousAt A B T a

/-- Definitional unfolding of `IsProximallyContinuous`. -/
theorem isProximallyContinuous_def (A B : Set X) (T : A → B) :
    IsProximallyContinuous A B T = ∀ a : A, IsProximallyContinuousAt A B T a := by
  rfl

/-- Logical equivalence unfolding `IsProximallyContinuous`. -/
@[simp, grind =]
theorem isProximallyContinuous_iff {A B : Set X} {T : A → B} :
    IsProximallyContinuous A B T ↔ ∀ a : A, IsProximallyContinuousAt A B T a :=
  Iff.rfl

/-- If $T : A \to B$ is continuous at $a \in A$, then $T$ is proximally continuous at $a$. -/
theorem isProximallyContinuousAt_of_continuousAt {A B : Set X} {T : A → B} {a : A}
    (hT : ContinuousAt T a) : IsProximallyContinuousAt A B T a :=
  fun _ _ hlim ↦ hT.tendsto.comp hlim

/-- Every continuous mapping $T : A \to B$ is proximally continuous. -/
theorem isProximallyContinuous_of_continuous {A B : Set X} {T : A → B} (hT : Continuous T) :
    IsProximallyContinuous A B T :=
  isProximallyContinuous_iff.mpr fun _ ↦ isProximallyContinuousAt_of_continuousAt hT.continuousAt

end ProximalNotions

section MetricProximalSeq

variable {X : Type*} [MetricSpace X]

/-- For a self-mapping $T : A \to A$ on a metric space, a sequence $(x_n)$ in $A$ is $T$-proximal
if and only if $x_{n+1} = T x_n$ for every $n \in \mathbb{N}$. -/
theorem isProximalSeq_self_iff {A : Set X} {T : A → A} {x : ℕ → A} :
    IsProximalSeq A A T x ↔ ∀ n : ℕ, x (n + 1) = T (x n) := by
  rw [isProximalSeq_iff]
  exact forall_congr' fun n ↦ by rw [setInfDist_self, dist_eq_zero, Subtype.ext_iff]

/-- Under the restriction $A = B = X$, a sequence $(x_n)$ in $X$ is $T$-proximal for $f : X \to X$
if and only if it is the Picard iteration $x_n = f^{[n]}(x_0)$ for all $n \in \mathbb{N}$. -/
theorem isProximalSeq_univ_iff_iterate {f : X → X} {x : ℕ → X} :
    IsProximalSeq (univ : Set X) (univ : Set X) (fun a ↦ ⟨f a.1, trivial⟩)
      (fun n ↦ ⟨x n, trivial⟩) ↔ ∀ n : ℕ, x n = f^[n] (x 0) := by
  rw [isProximalSeq_self_iff]
  simp only [Subtype.ext_iff]
  constructor
  · intro hstep n
    induction n with
    | zero => simp
    | succ m ih => rw [hstep m, ih, Function.iterate_succ_apply']
  · intro hiter n
    rw [hiter (n + 1), hiter n, Function.iterate_succ_apply']

end MetricProximalSeq

end Papers.arxiv_2405_02635
