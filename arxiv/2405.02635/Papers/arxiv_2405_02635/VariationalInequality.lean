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

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2405_02635.MainTheorem

/-!
# Application to Variational Inequality Problems (`arXiv:2405.02635v1`)

This module formalizes Section 4 (*An Application to Variational Inequality Problem*,
`main.tex:263-288`) of Aftab Alam, *A modified proximal contraction principle with applications to
variational inequality problems* (`arXiv:2405.02635v1`, `main.tex`),
stated directly over the canonical shared `Mathlib` and `PaperLib` carriers
`GameTheory.hilbertProjection` and `GameTheory.IsVariationalInequalitySol` on arbitrary real
Hilbert spaces and proved under standard Lean axioms:

1. **Unique nearest-point and obtuse-angle characterizations of $P_K$**:
   `existsUnique_nearestPoint_hilbertProjection` (`main.tex:268-269`) and Proposition 2
   (`mem_and_inner_sub_nonneg_iff_eq_hilbertProjection`,
   `inner_sub_nonneg_iff_eq_hilbertProjection`, `main.tex:274-277`).
2. **Projected fixed-point equivalence for variational inequalities**:
   Lemma 1 (`isVariationalInequalitySol_iff_eq_hilbertProjection`,
   `main.tex:279-280`).
3. **Existence, uniqueness, and recursive-projection convergence**:
   Theorem 3 (`existsUnique_isVariationalInequalitySol_of_isProximalContraction`,
   `main.tex:284-288`, `\eqref{vi0}`), proved by applying the modified proximal contraction
   principle (`existsUnique_bestProximityPoint_of_proximallyComplete`) on $A = B = K$.
4. **Non-degenerate 2D boundary-active witness**: a concrete operator on the closed unit disk in
   `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of Theorem 3 whose unique variational
   inequality solution lies on the boundary with nonzero operator value $S(u^*) \ne 0$.

## Main declarations

- `Papers.arxiv_2405_02635.existsUnique_nearestPoint_hilbertProjection`:
  unique nearest-point characterization $\|u - P_K u\| \le \|u - v\|$ (`main.tex:268-269`).
- `Papers.arxiv_2405_02635.mem_and_inner_sub_nonneg_iff_eq_hilbertProjection`,
  `Papers.arxiv_2405_02635.inner_sub_nonneg_iff_eq_hilbertProjection`:
  Proposition 2 characterizing $u = P_K(z)$ via $\langle u - z, y - u \rangle \ge 0$
  (`main.tex:274-277`).
- `Papers.arxiv_2405_02635.isVariationalInequalitySol_iff_eq_hilbertProjection`:
  Lemma 1 (`\label{lem}`, `main.tex:279-280`) equating `GameTheory.IsVariationalInequalitySol K S u`
  with $u = P_K(u - \lambda S u)$ for $\lambda > 0$.
- `Papers.arxiv_2405_02635.projForwardMap`, `Papers.arxiv_2405_02635.viRecursiveSeq`,
  `Papers.arxiv_2405_02635.existsUnique_isVariationalInequalitySol_of_isProximalContraction`:
  projected forward-step map $P_K(I - \lambda S) : K \to K$, recursive projection sequence
  $u_{n+1} = P_K(u_n - \lambda S u_n)$, and Theorem 3 (`main.tex:284-288`).
- `Papers.arxiv_2405_02635.shiftedIdOperator`,
  `Papers.arxiv_2405_02635.variationalInequality_witness_closedBall_fin2`:
  non-degenerate 2D closed-ball witness with active boundary constraint $S(u^*) \ne 0$.

## Source correspondence

- `main.tex`:
  - Problem `(vi0)` & metric projection (`main.tex:265-270`):
    `GameTheory.IsVariationalInequalitySol`, `GameTheory.hilbertProjection`,
    `existsUnique_nearestPoint_hilbertProjection`.
  - Proposition 2 (`main.tex:274-277`): `mem_and_inner_sub_nonneg_iff_eq_hilbertProjection`,
    `inner_sub_nonneg_iff_eq_hilbertProjection`.
  - Lemma 1 (`\label{lem}`, `main.tex:279-280`):
    `isVariationalInequalitySol_iff_eq_hilbertProjection`.
  - Theorem 3 (`main.tex:284-288`): `projForwardMap`, `viRecursiveSeq`,
    `existsUnique_isVariationalInequalitySol_of_isProximalContraction`.

## Formalization Notes

None in Section 4; see `README.md#formalization-notes` for the Preliminaries $B_0$ display note.
-/

public section

open Filter GameTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2405_02635

/-! ### Metric Projection, Proposition 2, Lemma 1, and Theorem 3 -/

section HilbertVariationalInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For any nonempty closed convex subset $K$ of a real Hilbert space $H$ and any $u \in H$, the
metric projection $P_K(u)$ is the unique point $p \in K$ satisfying $\|u - p\| \le \|u - v\|$ for
every $v \in K$. -/
theorem existsUnique_nearestPoint_hilbertProjection {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (u : H) :
    hilbertProjection K hK_ne hK_closed.isComplete hK_conv u ∈ K ∧
      (∀ v ∈ K, ‖u - hilbertProjection K hK_ne hK_closed.isComplete hK_conv u‖ ≤ ‖u - v‖) ∧
      ∀ p ∈ K, (∀ v ∈ K, ‖u - p‖ ≤ ‖u - v‖) →
        p = hilbertProjection K hK_ne hK_closed.isComplete hK_conv u := by
  set p₀ := hilbertProjection K hK_ne hK_closed.isComplete hK_conv u
  have hp₀_mem : p₀ ∈ K := hilbertProjection_mem K hK_ne hK_closed.isComplete hK_conv u
  have hp₀_eq : ‖u - p₀‖ = ⨅ w : ↥K, ‖u - w.1‖ :=
    norm_sub_hilbertProjection_eq_iInf K hK_ne hK_closed.isComplete hK_conv u
  have hbdd : BddBelow (range fun w : ↥K ↦ ‖u - w.1‖) :=
    ⟨0, forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have hp₀_le : ∀ v ∈ K, ‖u - p₀‖ ≤ ‖u - v‖ := fun v hv ↦ by
    rw [hp₀_eq]
    exact ciInf_le hbdd ⟨v, hv⟩
  refine ⟨hp₀_mem, hp₀_le, fun p hp hmin ↦ ?_⟩
  have h_nonempty_K : Nonempty ↥K := hK_ne.to_subtype
  have hp_iInf : ‖u - p‖ = ⨅ w : ↥K, ‖u - w.1‖ :=
    le_antisymm (le_ciInf fun w : ↥K ↦ hmin w.1 w.2) (ciInf_le hbdd ⟨p, hp⟩)
  have hinner : ∀ y ∈ K, inner ℝ (u - p) (y - p) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hp).mp hp_iInf
  exact (eq_hilbertProjection_iff hK_ne hK_closed.isComplete hK_conv).mpr ⟨hp, hinner⟩

/-- Variational characterization of the Hilbert metric projection $P_K$: a point $u \in H$ belongs
to $K$ and satisfies $\langle u - z, y - u \rangle \ge 0$ for all $y \in K$ if and only if
$u = P_K(z)$. -/
theorem mem_and_inner_sub_nonneg_iff_eq_hilbertProjection {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (z u : H) :
    (u ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (u - z) (y - u)) ↔
      u = hilbertProjection K hK_ne hK_closed.isComplete hK_conv z := by
  rw [eq_hilbertProjection_iff hK_ne hK_closed.isComplete hK_conv]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hneg : u - z = -(z - u) := by abel
  rw [hneg, inner_neg_left, neg_nonneg]

/-- Variational characterization of the Hilbert metric projection $P_K(z)$ for a point $u$ already
assumed to lie in $K$: $\langle u - z, y - u \rangle \ge 0$ for all $y \in K$ holds if and only if
$u = P_K(z)$. -/
theorem inner_sub_nonneg_iff_eq_hilbertProjection {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (z : H) {u : H} (hu : u ∈ K) :
    (∀ y ∈ K, 0 ≤ inner ℝ (u - z) (y - u)) ↔
      u = hilbertProjection K hK_ne hK_closed.isComplete hK_conv z := by
  rw [← mem_and_inner_sub_nonneg_iff_eq_hilbertProjection hK_ne hK_closed hK_conv z u]
  exact (and_iff_right hu).symm

/-- Fixed-point characterization of the variational inequality problem: for any operator
$S : H \to H$ and step size $\lambda > 0$, $u$ solves $\langle S u, v - u \rangle \ge 0$ for all
$v \in K$ with $u \in K$ if and only if $u = P_K(u - \lambda S u)$. -/
theorem isVariationalInequalitySol_iff_eq_hilbertProjection {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (S : H → H) {lam : ℝ} (hlam : 0 < lam)
    {u : H} :
    IsVariationalInequalitySol K S u ↔
      u = hilbertProjection K hK_ne hK_closed.isComplete hK_conv (u - lam • S u) := by
  rw [isVariationalInequalitySol_iff,
    ← mem_and_inner_sub_nonneg_iff_eq_hilbertProjection hK_ne hK_closed hK_conv (u - lam • S u) u]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  have hsub : u - (u - lam • S u) = lam • S u := by abel
  rw [hsub, real_inner_smul_left]
  exact (mul_nonneg_iff_of_pos_left hlam).symm

/-- Projected forward-step self-mapping $P_K(I - \lambda S) : K \to K$ sending $x \in K$ to
$P_K(x - \lambda S x) \in K$. -/
noncomputable def projForwardMap (K : Set H) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (S : H → H) (lam : ℝ) : K → K :=
  fun x ↦ ⟨hilbertProjection K hK_ne hK_closed.isComplete hK_conv ((x : H) - lam • S (x : H)),
    hilbertProjection_mem K hK_ne hK_closed.isComplete hK_conv _⟩

/-- Definitional unfolding of `projForwardMap`. -/
theorem projForwardMap_def (K : Set H) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (S : H → H) (lam : ℝ) :
    projForwardMap K hK_ne hK_closed hK_conv S lam = fun x : K ↦
      ⟨hilbertProjection K hK_ne hK_closed.isComplete hK_conv ((x : H) - lam • S (x : H)),
        hilbertProjection_mem K hK_ne hK_closed.isComplete hK_conv _⟩ := by
  rfl

/-- Ambient Hilbert-space value of `projForwardMap`. -/
@[simp, grind =]
theorem coe_projForwardMap (K : Set H) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (S : H → H) (lam : ℝ) (x : K) :
    (projForwardMap K hK_ne hK_closed hK_conv S lam x : H) =
      hilbertProjection K hK_ne hK_closed.isComplete hK_conv ((x : H) - lam • S (x : H)) := by
  rfl

/-- Recursive projected-gradient sequence $u_0$ and $u_{n+1} := P_K(u_n - \lambda S u_n)$ for all
$n \in \mathbb{N}$. -/
noncomputable def viRecursiveSeq (K : Set H) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (S : H → H) (lam : ℝ) (u₀ : H) : ℕ → H :=
  fun n ↦ ((fun z : H ↦
    hilbertProjection K hK_ne hK_closed.isComplete hK_conv (z - lam • S z))^[n]) u₀

/-- Definitional unfolding of `viRecursiveSeq`. -/
theorem viRecursiveSeq_def (K : Set H) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (S : H → H) (lam : ℝ) (u₀ : H) :
    viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀ = fun n ↦ ((fun z : H ↦
      hilbertProjection K hK_ne hK_closed.isComplete hK_conv (z - lam • S z))^[n]) u₀ := by
  rfl

/-- Initial term of `viRecursiveSeq`. -/
@[simp, grind =]
theorem viRecursiveSeq_zero (K : Set H) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (S : H → H) (lam : ℝ) (u₀ : H) :
    viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀ 0 = u₀ := by
  rfl

/-- Recursive step $u_{n+1} = P_K(u_n - \lambda S u_n)$ of `viRecursiveSeq`. -/
@[simp, grind =]
theorem viRecursiveSeq_succ (K : Set H) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (S : H → H) (lam : ℝ) (u₀ : H) (n : ℕ) :
    viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀ (n + 1) =
      hilbertProjection K hK_ne hK_closed.isComplete hK_conv
        (viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀ n -
          lam • S (viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀ n)) := by
  dsimp [viRecursiveSeq]
  exact Function.iterate_succ_apply' _ n u₀

/-- If $u_0 \in K$, every term of `viRecursiveSeq` belongs to $K$. -/
theorem viRecursiveSeq_mem {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (S : H → H) (lam : ℝ) {u₀ : H} (hu₀ : u₀ ∈ K) (n : ℕ) :
    viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀ n ∈ K := by
  induction n with
  | zero => simpa using hu₀
  | succ m _ =>
    rw [viRecursiveSeq_succ]
    exact hilbertProjection_mem K hK_ne hK_closed.isComplete hK_conv _

/-- **Unique solvability and iterative convergence for variational inequalities via proximal
contractions**: let $K$ be a nonempty closed convex subset of a real Hilbert space $H$. If
$S : H \to H$ and $\lambda > 0$ are such that $P_K(I - \lambda S) : K \to K$ is a proximal
contraction, then the variational inequality $\langle S u, v - u \rangle \ge 0$ ($\forall v \in K$)
has a unique solution $u^* \in K$, and for every $u_0 \in K$ the recursive sequence
$u_{n+1} = P_K(u_n - \lambda S u_n)$ stays in $K$ and converges to $u^*$. -/
theorem existsUnique_isVariationalInequalitySol_of_isProximalContraction {K : Set H}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {S : H → H} {lam : ℝ} (hlam : 0 < lam)
    (hcon : IsProximalContraction K K (projForwardMap K hK_ne hK_closed hK_conv S lam)) :
    ∃ uStar : H,
      IsVariationalInequalitySol K S uStar ∧
      (∀ v : H, IsVariationalInequalitySol K S v → v = uStar) ∧
      ∀ u₀ ∈ K,
        (∀ n, viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀ n ∈ K) ∧
          Tendsto (viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀) atTop (𝓝 uStar) := by
  let T : K → K := projForwardMap K hK_ne hK_closed hK_conv S lam
  have hK₀ : (proximalSubset K K).Nonempty := by
    rwa [proximalSubset_self]
  have hTK₀ : ∀ x : K, (x : H) ∈ proximalSubset K K → (T x : H) ∈ proximalSubset K K := by
    intro x _
    rw [proximalSubset_self]
    exact (T x).2
  have hcomp : IsProximallyComplete K K T :=
    isProximallyComplete_of_isComplete T hK_closed.isComplete
  have hclosed : IsProximallyClosed K K T (proximalSubset K K) := by
    rw [proximalSubset_self]
    exact isProximallyClosed_of_isClosed T Subset.rfl hK_closed
  obtain ⟨uStar, huStar_bp, huniq_bp, hconv⟩ :=
    existsUnique_bestProximityPoint_of_proximallyComplete hK₀ hTK₀ hcon hcomp (Or.inr hclosed)
  have huStar_fix : (uStar : H) =
      hilbertProjection K hK_ne hK_closed.isComplete hK_conv
        ((uStar : H) - lam • S (uStar : H)) := by
    have heq : T uStar = uStar := isBestProximityPoint_self_iff.mp huStar_bp
    exact (congrArg Subtype.val heq).symm
  have huStar_sol : IsVariationalInequalitySol K S (uStar : H) :=
    (isVariationalInequalitySol_iff_eq_hilbertProjection hK_ne hK_closed hK_conv S hlam).mpr
      huStar_fix
  refine ⟨(uStar : H), huStar_sol, fun v hv ↦ ?_, fun u₀ hu₀ ↦ ?_⟩
  · have hvK : v ∈ K := hv.mem
    have hv_eq : v = hilbertProjection K hK_ne hK_closed.isComplete hK_conv (v - lam • S v) :=
      (isVariationalInequalitySol_iff_eq_hilbertProjection hK_ne hK_closed hK_conv S hlam).mp hv
    have hv_bp : IsBestProximityPoint K K T ⟨v, hvK⟩ := by
      refine isBestProximityPoint_self_iff.mpr (Subtype.ext ?_)
      simpa only [T, coe_projForwardMap] using hv_eq.symm
    exact congrArg Subtype.val (huniq_bp ⟨v, hvK⟩ hv_bp)
  · have hmem := viRecursiveSeq_mem hK_ne hK_closed hK_conv S lam hu₀
    refine ⟨hmem, ?_⟩
    let uSub : ℕ → K := fun n ↦ ⟨viRecursiveSeq K hK_ne hK_closed hK_conv S lam u₀ n, hmem n⟩
    have hu₀_prox : ((⟨u₀, hu₀⟩ : K) : H) ∈ proximalSubset K K := by
      rwa [proximalSubset_self]
    have huSub_prox : IsProximalSeq K K T uSub := by
      refine isProximalSeq_self_iff.mpr fun n ↦ Subtype.ext ?_
      simp [uSub, T]
    have htend := (hconv ⟨u₀, hu₀⟩ hu₀_prox).2 uSub (Subtype.ext (by simp [uSub])) huSub_prox
    exact tendsto_subtype_rng.mp htend

end HilbertVariationalInequality

/-! ### Non-Degenerate 2D Closed-Ball Witness with Active Boundary Constraint -/

section ClosedBallWitness

/-- Affine-drift operator $S(x) = x - (2, 0)$ on `EuclideanSpace ℝ (Fin 2)` whose unconstrained
zero $(2, 0)$ lies strictly outside the closed unit disk. -/
noncomputable def shiftedIdOperator (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x - (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `shiftedIdOperator`. -/
theorem shiftedIdOperator_def :
    shiftedIdOperator = fun x : EuclideanSpace ℝ (Fin 2) ↦
      x - (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
  rfl

/-- Pointwise evaluation of `shiftedIdOperator`. -/
@[simp, grind =]
theorem shiftedIdOperator_apply (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedIdOperator x = x - (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
  rfl

/-- Intended-domain variational inequality witness on `EuclideanSpace ℝ (Fin 2)`: on the closed
unit disk $K = \overline{B}(0, 1)$ with step size $\lambda = 1 / 2$ and operator
$S(x) = x - (2, 0)$, the projected forward-step map $P_K(I - \lambda S)$ is a proximal contraction
on $K$, and the unique variational inequality solution is the boundary point $u^* = (1, 0) \in K$
where $S(u^*) = (-1, 0) \ne 0$. -/
theorem variationalInequality_witness_closedBall_fin2 :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self (by norm_num)⟩
    have hK_closed : IsClosed K := isClosed_closedBall
    have hK_conv : Convex ℝ K := convex_closedBall 0 1
    let uStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsProximalContraction K K
        (projForwardMap K hK_ne hK_closed hK_conv shiftedIdOperator (1 / 2)) ∧
      IsVariationalInequalitySol K shiftedIdOperator uStar ∧
      ‖uStar‖ = 1 ∧
      shiftedIdOperator uStar ≠ 0 := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self (by norm_num)⟩
  have hK_closed : IsClosed K := isClosed_closedBall
  have hK_conv : Convex ℝ K := convex_closedBall 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hcon : IsProximalContraction K K
      (projForwardMap K hK_ne hK_closed hK_conv shiftedIdOperator (1 / 2)) := by
    refine isProximalContraction_iff.mpr ⟨1 / 2, isProximalContractionWith_iff.mpr
      ⟨by norm_num, by norm_num, fun x y u v hu hv ↦ ?_⟩⟩
    rw [setInfDist_self, dist_eq_zero] at hu hv
    rw [hu, hv, coe_projForwardMap, coe_projForwardMap]
    have hlip := (lipschitzWith_one_hilbertProjection K hK_ne hK_closed.isComplete hK_conv)
    have h1 := lipschitzWith_iff_dist_le_mul.mp hlip
      ((x : EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • shiftedIdOperator x)
      ((y : EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • shiftedIdOperator y)
    rw [NNReal.coe_one, one_mul] at h1
    have hdiff : ((x : EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • shiftedIdOperator x) -
        ((y : EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • shiftedIdOperator y) =
        (1 / 2 : ℝ) • ((x : EuclideanSpace ℝ (Fin 2)) - (y : EuclideanSpace ℝ (Fin 2))) := by
      rw [shiftedIdOperator_apply, shiftedIdOperator_apply]
      module
    have h2 : dist ((x : EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • shiftedIdOperator x)
        ((y : EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • shiftedIdOperator y) =
        (1 / 2 : ℝ) * dist (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) := by
      rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact h1.trans_eq h2
  have he₀_mem : e₀ ∈ K := by
    rw [mem_closedBall, dist_zero_right, he₀_norm]
  have hsol : IsVariationalInequalitySol K shiftedIdOperator e₀ := by
    refine isVariationalInequalitySol_iff.mpr ⟨he₀_mem, fun y hy ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ 1 := by simpa [K, mem_closedBall, dist_zero_right] using hy
    have hy0_le : y 0 ≤ 1 := (Real.le_norm_self (y 0)).trans
      ((PiLp.norm_apply_le y 0).trans hy_norm)
    have hshift : shiftedIdOperator e₀ = -e₀ := by
      rw [shiftedIdOperator_apply]
      module
    rw [hshift, EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₀]
    linarith
  have hne0 : shiftedIdOperator e₀ ≠ 0 := by
    intro h0
    have hshift : shiftedIdOperator e₀ = -e₀ := by
      rw [shiftedIdOperator_apply]
      module
    rw [hshift, neg_eq_zero] at h0
    rw [h0, norm_zero] at he₀_norm
    norm_num at he₀_norm
  exact ⟨hcon, hsol, he₀_norm, hne0⟩

end ClosedBallWitness

end Papers.arxiv_2405_02635
