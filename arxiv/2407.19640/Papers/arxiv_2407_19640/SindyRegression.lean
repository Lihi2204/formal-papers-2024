module

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Sym.Card

/-!
# Sparse Identification of Nonlinear Dynamics and Delayed Libraries

Formalization of Section 3 (`\label{sec:sindy}` and `\label{sec:knowndelay}`, lines 167–266,
Footnote 1, equations `\eqref{eq:fi}`, `\eqref{eq:sindyknown}`, `\eqref{eq:optknown}`, and
`\eqref{eq:sindyunknown}`) together with the Section 6 (`\label{sec:results}`) library and grid
structures from Alessandro Pecile, Nicola Demo, Marco Tezzele, Gianluigi Rozza, and Dimitri Breda,
*Data-driven Discovery of Delay Differential Equations with Discrete Delays* (`arXiv:2407.19640`),
staged in `main_with_bib.tex`.

## Main declarations

* Snapshot, derivative, and library matrices: `Papers.arxiv_2407_19640.snapshotMatrix`,
  `Papers.arxiv_2407_19640.derivSnapshotMatrix`,
  `Papers.arxiv_2407_19640.derivSnapshotMatrix_eq_of_hasDerivAt`,
  `Papers.arxiv_2407_19640.derivSnapshotMatrix_eq_of_hasDerivAt_vec`,
  `Papers.arxiv_2407_19640.libraryMatrix`,
  `Papers.arxiv_2407_19640.libraryMatrix_snapshotMatrix`.
* Polynomial & nonlinear basis libraries and stars-and-bars combinatorics:
  `Papers.arxiv_2407_19640.monomialEval`, `Papers.arxiv_2407_19640.PolyExponent`,
  `Papers.arxiv_2407_19640.polyExponentEquivSym`, `Papers.arxiv_2407_19640.card_polyExponent`,
  `Papers.arxiv_2407_19640.card_polyExponent_delayed`,
  `Papers.arxiv_2407_19640.choose_lt_delayed_choose`,
  `Papers.arxiv_2407_19640.card_polyExponent_lt_delayed`,
  `Papers.arxiv_2407_19640.polyLibraryMatrix`, `Papers.arxiv_2407_19640.sinLibraryMatrix`.
* Representation equivalence: `Papers.arxiv_2407_19640.sindyMatrixEq_iff_cols`,
  `Papers.arxiv_2407_19640.sindyMatrixEq_iff_norm_residual_zero`,
  `Papers.arxiv_2407_19640.sum_norm_sq_residual_eq`,
  `Papers.arxiv_2407_19640.derivSnapshotMatrix_eq_libraryMatrix_mul`.
* Convex $\ell_1$-regularized sparse regression: `Papers.arxiv_2407_19640.sindyObjective`,
  `Papers.arxiv_2407_19640.sindyObjective_nonneg`,
  `Papers.arxiv_2407_19640.convexOn_sindyObjective`,
  `Papers.arxiv_2407_19640.continuous_sindyObjective`, `Papers.arxiv_2407_19640.norm_le_sum_abs`,
  `Papers.arxiv_2407_19640.norm_le_sindyObjective_of_pos`,
  `Papers.arxiv_2407_19640.exists_isMinOn_sindyObjective_of_pos`,
  `Papers.arxiv_2407_19640.sindyObjective_zero_eq_zero_of_mulVec_eq`,
  `Papers.arxiv_2407_19640.isMinOn_sindyObjective_zero_of_mulVec_eq`,
  `Papers.arxiv_2407_19640.eq_of_isMinOn_sindyObjective_zero`,
  `Papers.arxiv_2407_19640.norm_residual_le_of_isMinOn_sindyObjective`,
  `Papers.arxiv_2407_19640.sum_abs_le_of_isMinOn_sindyObjective`,
  `Papers.arxiv_2407_19640.tendsto_residual_isMinOn_sindyObjective`,
  `Papers.arxiv_2407_19640.collinear_sindyObjective_nonunique`,
  `Papers.arxiv_2407_19640.trigPolyLibrary_collinear_witness`.
* Delayed snapshots, uniform grids, and linear interpolation:
  `Papers.arxiv_2407_19640.delaySnapshotMatrix`,
  `Papers.arxiv_2407_19640.augmentedSnapshotMatrix`,
  `Papers.arxiv_2407_19640.multiDelayAugmentedMatrix`,
  `Papers.arxiv_2407_19640.card_polyLibrary_multiDelay`, `Papers.arxiv_2407_19640.uniformGrid`,
  `Papers.arxiv_2407_19640.delaySnapshotMatrix_uniformGrid_shift`,
  `Papers.arxiv_2407_19640.delaySnapshotMatrix_history_eq`,
  `Papers.arxiv_2407_19640.piecewiseLinearInterp`,
  `Papers.arxiv_2407_19640.abs_sub_piecewiseLinearInterp_le_quad`,
  `Papers.arxiv_2407_19640.abs_sub_piecewiseLinearInterp_le`,
  `Papers.arxiv_2407_19640.norm_sub_piecewiseLinearInterp_le`,
  `Papers.arxiv_2407_19640.uniformGridInterp`,
  `Papers.arxiv_2407_19640.uniformGridInterp_grid_node`,
  `Papers.arxiv_2407_19640.abs_sub_uniformGridInterp_le`.
* Section 6 library and grid structures: `Papers.arxiv_2407_19640.sec6_logistic_library_card`,
  `Papers.arxiv_2407_19640.sec6_sir_and_mg_library_card`,
  `Papers.arxiv_2407_19640.sec6_multiDelay_library_card`,
  `Papers.arxiv_2407_19640.logistic_sindy_exact`, `Papers.arxiv_2407_19640.sirFeatureMatrix`,
  `Papers.arxiv_2407_19640.sir_sindy_exact`, `Papers.arxiv_2407_19640.mackeyGlassFeatureMatrix`,
  `Papers.arxiv_2407_19640.mackeyGlass_sindy_exact`,
  `Papers.arxiv_2407_19640.multiDelay_sindy_exact`,
  `Papers.arxiv_2407_19640.card_orderedDelayPair`,
  `Papers.arxiv_2407_19640.sec6_orderedDelayPair_counts`.

## Source correspondence

- Section 3 (`\label{sec:sindy}`, lines 167–236): `snapshotMatrix`, `derivSnapshotMatrix`,
  `libraryMatrix`, `monomialEval`, `PolyExponent`, `polyExponentEquivSym`, `card_polyExponent`,
  `polyLibraryMatrix`, `sinLibraryMatrix`; `\eqref{eq:fi}` ↔ `\eqref{eq:sindyknown}` via
  `sindyMatrixEq_iff_cols` and `derivSnapshotMatrix_eq_libraryMatrix_mul`; `\eqref{eq:optknown}` via
  `sindyObjective`, `convexOn_sindyObjective`, `continuous_sindyObjective`,
  `exists_isMinOn_sindyObjective_of_pos`, `eq_of_isMinOn_sindyObjective_zero`,
  `norm_residual_le_of_isMinOn_sindyObjective`, `tendsto_residual_isMinOn_sindyObjective`, and
  `collinear_sindyObjective_nonunique`.
- Section 3.1 (`\label{sec:knowndelay}`, lines 237–266, Footnote 1, `\eqref{eq:sindyunknown}`):
  `delaySnapshotMatrix`, `augmentedSnapshotMatrix`, `multiDelayAugmentedMatrix`,
  `card_polyExponent_delayed`, `choose_lt_delayed_choose`, `card_polyExponent_lt_delayed`,
  `card_polyLibrary_multiDelay`, `uniformGrid`, `delaySnapshotMatrix_uniformGrid_shift`,
  `piecewiseLinearInterp`, `abs_sub_piecewiseLinearInterp_le`, `uniformGridInterp`, and
  `abs_sub_uniformGridInterp_le`.
- Section 6 (`\label{sec:results}`, lines 344–425) & Footnote 4: `sec6_logistic_library_card`,
  `sec6_sir_and_mg_library_card`, `sec6_multiDelay_library_card`, `logistic_sindy_exact`,
  `sir_sindy_exact`, `mackeyGlass_sindy_exact`, `multiDelay_sindy_exact`, `card_orderedDelayPair`,
  `sec6_orderedDelayPair_counts`, and `trigPolyLibrary_collinear_witness`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2407_19640

/-! ### 1. Snapshot, derivative, and general library matrices -/

section SnapshotMatrices

/-- State snapshot matrix $X \in \mathbb{R}^{m \times n}$ collecting measurements
$X_{i,j} = x_j(t_i)$ across time instants $t_0, \dots, t_{m-1}$. -/
def snapshotMatrix {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x (t i) j

/-- Definitional formula for `snapshotMatrix`. -/
lemma snapshotMatrix_def {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) :
    snapshotMatrix x t = Matrix.of fun i j ↦ x (t i) j := rfl

@[simp, grind =]
lemma snapshotMatrix_apply {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (i : Fin m) (j : Fin n) : snapshotMatrix x t i j = x (t i) j := rfl

/-- Row `i` of `snapshotMatrix x t` equals the state vector `x (t i)`. -/
lemma snapshotMatrix_row {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) (i : Fin m) :
    snapshotMatrix x t i = x (t i) := rfl

/-- Derivative snapshot matrix $X' \in \mathbb{R}^{m \times n}$ with entries
$X'_{i,j} = x'_j(t_i)$. -/
noncomputable def derivSnapshotMatrix {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ x s j) (t i)

/-- Definitional formula for `derivSnapshotMatrix`. -/
lemma derivSnapshotMatrix_def {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) :
    derivSnapshotMatrix x t = Matrix.of fun i j ↦ deriv (fun s ↦ x s j) (t i) := rfl

@[simp, grind =]
lemma derivSnapshotMatrix_apply {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (i : Fin m) (j : Fin n) : derivSnapshotMatrix x t i j = deriv (fun s ↦ x s j) (t i) := rfl

/-- When each coordinate $s \mapsto x_j(s)$ is differentiable at $t_i$ with derivative
$f_j(x(t_i))$, `derivSnapshotMatrix x t` evaluates $f_j(x(t_i))$ without `deriv` defaults. -/
theorem derivSnapshotMatrix_eq_of_hasDerivAt {m n : ℕ} {x : ℝ → Fin n → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} {t : Fin m → ℝ}
    (hderiv : ∀ i j, HasDerivAt (fun s ↦ x s j) (f (x (t i)) j) (t i)) :
    derivSnapshotMatrix x t = Matrix.of fun i j ↦ f (x (t i)) j := by
  ext i j; exact (hderiv i j).deriv

/-- Vector-valued `HasDerivAt` specialization for `derivSnapshotMatrix` along an ODE trajectory
$x'(t_i) = f(x(t_i))$. -/
theorem derivSnapshotMatrix_eq_of_hasDerivAt_vec {m n : ℕ} {x : ℝ → Fin n → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} {t : Fin m → ℝ}
    (hderiv : ∀ i, HasDerivAt x (f (x (t i))) (t i)) :
    derivSnapshotMatrix x t = Matrix.of fun i j ↦ f (x (t i)) j :=
  derivSnapshotMatrix_eq_of_hasDerivAt fun i j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
      (t i) (hderiv i)

/-- General SINDy library matrix $\Theta(X) \in \mathbb{R}^{m \times p}$ evaluating each basis
function $\theta_j$ on every row $X_i \in \mathbb{R}^n$ of the snapshot matrix $X$. -/
def libraryMatrix {m n : ℕ} {p : Type*} (θ : (Fin n → ℝ) → p → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) p ℝ :=
  Matrix.of fun i j ↦ θ (X i) j

/-- Definitional formula for `libraryMatrix`. -/
lemma libraryMatrix_def {m n : ℕ} {p : Type*} (θ : (Fin n → ℝ) → p → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : libraryMatrix θ X = Matrix.of fun i j ↦ θ (X i) j := rfl

@[simp, grind =]
lemma libraryMatrix_apply {m n : ℕ} {p : Type*} (θ : (Fin n → ℝ) → p → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : p) : libraryMatrix θ X i j = θ (X i) j := rfl

/-- Evaluating a library matrix on `snapshotMatrix x t` evaluates $\theta_j(x(t_i))$ directly. -/
theorem libraryMatrix_snapshotMatrix {m n : ℕ} {p : Type*} (θ : (Fin n → ℝ) → p → ℝ)
    (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) (i : Fin m) (j : p) :
    libraryMatrix θ (snapshotMatrix x t) i j = θ (x (t i)) j := rfl

end SnapshotMatrices

/-! ### 2. Polynomial and trigonometric libraries & stars-and-bars combinatorics -/

section BasisLibraries

/-- Multivariate monomial evaluation $v^{\alpha} = \prod_{j=0}^{n-1} v_j^{\alpha_j}$. -/
def monomialEval {n : ℕ} (v : Fin n → ℝ) (α : Fin n → ℕ) : ℝ := ∏ j : Fin n, v j ^ α j

/-- Definitional formula for `monomialEval`. -/
lemma monomialEval_def {n : ℕ} (v : Fin n → ℝ) (α : Fin n → ℕ) :
    monomialEval v α = ∏ j : Fin n, v j ^ α j := rfl

@[simp, grind =]
lemma monomialEval_zero {n : ℕ} (v : Fin n → ℝ) : monomialEval v (0 : Fin n → ℕ) = 1 := by
  simp [monomialEval_def]

@[simp, grind =]
lemma monomialEval_single {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (r : ℕ) :
    monomialEval v (Pi.single k r) = v k ^ r := by
  classical
  rw [monomialEval_def, Finset.prod_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Multiplicativity of `monomialEval` under exponent addition. -/
lemma monomialEval_add {n : ℕ} (v : Fin n → ℝ) (α β : Fin n → ℕ) :
    monomialEval v (α + β) = monomialEval v α * monomialEval v β := by
  simp only [monomialEval_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Multi-index exponents $\alpha \in \mathbb{N}^n$ of total degree
$\sum_{j=0}^{n-1} \alpha_j \le d$. -/
abbrev PolyExponent (n d : ℕ) := {α : Fin n → ℕ // ∑ j, α j ≤ d}

private lemma card_sum_replicate_some {n : ℕ} (α : Fin n → ℕ) (s : Finset (Fin n)) :
    Multiset.card (∑ i ∈ s, Multiset.replicate (α i) (some i)) = ∑ i ∈ s, α i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.card_add, ih, Multiset.card_replicate,
        Finset.sum_insert ha]

private lemma count_sum_replicate_some {n : ℕ} (α : Fin n → ℕ) (s : Finset (Fin n))
    (j : Fin n) :
    Multiset.count (some j) (∑ i ∈ s, Multiset.replicate (α i) (some i)) =
      if j ∈ s then α j else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate]
      by_cases hja : a = j
      · subst hja; simp [ha]
      · simp [hja, Ne.symm hja]

private lemma count_sum_replicate_none {n : ℕ} (α : Fin n → ℕ) (s : Finset (Fin n)) :
    Multiset.count (none : Option (Fin n)) (∑ i ∈ s, Multiset.replicate (α i) (some i)) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate]; simp

private lemma card_eq_count_none_add_sum_count_some {n : ℕ}
    (m : Multiset (Option (Fin n))) :
    m.count none + ∑ j : Fin n, m.count (some j) = Multiset.card m := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      cases a with
      | none =>
          have hsum : ∑ j : Fin n, (none ::ₘ m).count (some j) = ∑ j : Fin n, m.count (some j) :=
            Finset.sum_congr rfl fun j _ ↦ Multiset.count_cons_of_ne (Option.some_ne_none j) m
          rw [Multiset.count_cons_self, hsum, Multiset.card_cons, ← ih]; omega
      | some k =>
          have hnone : (some k ::ₘ m).count none = m.count none :=
            Multiset.count_cons_of_ne (Option.some_ne_none k).symm m
          have hsplit : ∀ j : Fin n,
              (some k ::ₘ m).count (some j) = m.count (some j) + (if j = k then 1 else 0) :=
            fun j ↦ by
              by_cases hjk : j = k
              · subst hjk; simp [Multiset.count_cons_self]
              · rw [Multiset.count_cons_of_ne (by simp [hjk]), ite_eq_right hjk, add_zero]
          have hsum : ∑ j : Fin n, (some k ::ₘ m).count (some j) =
              (∑ j : Fin n, m.count (some j)) + 1 := by
            simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
          rw [hnone, hsum, Multiset.card_cons, ← ih]; omega

/-- Explicit homogenization bijection between bounded-degree multi-indices
`PolyExponent n d` and multisets of size `d` over `Option (Fin n)` (`Sym (Option (Fin n)) d`),
sending `α` to `d - ∑ j, α j` copies of `none` plus `α j` copies of `some j`. -/
def polyExponentEquivSym (n d : ℕ) : PolyExponent n d ≃ Sym (Option (Fin n)) d where
  toFun α :=
    ⟨Multiset.replicate (d - ∑ j : Fin n, α.1 j) none +
        ∑ j : Fin n, Multiset.replicate (α.1 j) (some j),
      by
        rw [Multiset.card_add, Multiset.card_replicate, card_sum_replicate_some]
        exact Nat.sub_add_cancel α.2⟩
  invFun s :=
    ⟨fun j ↦ Multiset.count (some j) s.1, by
      have hcard := card_eq_count_none_add_sum_count_some s.1
      rw [s.2] at hcard
      dsimp only
      omega⟩
  left_inv α := by
    apply Subtype.ext
    ext j
    change Multiset.count (some j)
        (Multiset.replicate (d - ∑ i : Fin n, α.1 i) none +
          ∑ i : Fin n, Multiset.replicate (α.1 i) (some i)) = α.1 j
    simp [Multiset.count_replicate, count_sum_replicate_some]
  right_inv s := by
    apply Subtype.ext
    ext x
    change Multiset.count x
        (Multiset.replicate (d - ∑ j : Fin n, Multiset.count (some j) s.1) none +
          ∑ j : Fin n, Multiset.replicate (Multiset.count (some j) s.1) (some j)) =
      Multiset.count x s.1
    cases x with
    | none =>
        rw [Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl,
          count_sum_replicate_none, add_zero]
        have hcard := card_eq_count_none_add_sum_count_some s.1
        rw [s.2] at hcard
        omega
    | some j =>
        simp [Multiset.count_replicate, count_sum_replicate_some]

/-- Coordinate `j` of `(polyExponentEquivSym n d).symm s` counts `some j` in `s`. -/
@[simp, grind =]
lemma polyExponentEquivSym_symm_apply (n d : ℕ) (s : Sym (Option (Fin n)) d) (j : Fin n) :
    ((polyExponentEquivSym n d).symm s).1 j = Multiset.count (some j) s.1 := rfl

/-- Multiplicity of `some j` in `polyExponentEquivSym n d α` equals `α.1 j`. -/
@[simp, grind =]
lemma polyExponentEquivSym_apply_count_some (n d : ℕ) (α : PolyExponent n d) (j : Fin n) :
    Multiset.count (some j) (polyExponentEquivSym n d α : Multiset (Option (Fin n))) = α.1 j := by
  have h := congrArg (fun β : PolyExponent n d ↦ β.1 j)
    ((polyExponentEquivSym n d).symm_apply_apply α)
  simpa only [polyExponentEquivSym_symm_apply, Sym.val_eq_coe] using h

/-- Multiplicity of `none` in `polyExponentEquivSym n d α` equals `d - ∑ j, α.1 j`. -/
@[simp, grind =]
lemma polyExponentEquivSym_apply_count_none (n d : ℕ) (α : PolyExponent n d) :
    Multiset.count (none : Option (Fin n))
        (polyExponentEquivSym n d α : Multiset (Option (Fin n))) =
      d - ∑ j : Fin n, α.1 j := by
  have hcard := card_eq_count_none_add_sum_count_some
    (polyExponentEquivSym n d α : Multiset (Option (Fin n)))
  have hcard_eq : Multiset.card (polyExponentEquivSym n d α : Multiset (Option (Fin n))) = d :=
    (polyExponentEquivSym n d α).2
  rw [hcard_eq] at hcard
  have hsum :
      ∑ j : Fin n,
          Multiset.count (some j) (polyExponentEquivSym n d α : Multiset (Option (Fin n))) =
        ∑ j : Fin n, α.1 j :=
    Finset.sum_congr rfl fun j _ ↦ polyExponentEquivSym_apply_count_some n d α j
  rw [hsum] at hcard
  have hle := α.2
  omega

/-- Canonical `Fintype` instance on `PolyExponent n d` via `polyExponentEquivSym`. -/
instance instFintypePolyExponent (n d : ℕ) : Fintype (PolyExponent n d) :=
  Fintype.ofEquiv (Sym (Option (Fin n)) d) (polyExponentEquivSym n d).symm

/-- Stars-and-bars cardinality of a degree-`d` polynomial library in `n` variables:
$|\mathrm{PolyExponent}(n, d)| = \binom{n + d}{d}$. -/
theorem card_polyExponent (n d : ℕ) :
    Fintype.card (PolyExponent n d) = Nat.choose (n + d) d := by
  rw [Fintype.card_congr (polyExponentEquivSym n d), Sym.card_sym_eq_choose]
  simp only [Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

/-- Footnote 1 delayed polynomial library cardinality: with `k` delays in dimension `n` and
polynomial degree `d`, the augmented library has $\binom{(k + 1) n + d}{d}$ monomials. -/
theorem card_polyExponent_delayed (n k d : ℕ) :
    Fintype.card (PolyExponent ((k + 1) * n) d) = Nat.choose ((k + 1) * n + d) d :=
  card_polyExponent ((k + 1) * n) d

/-- Strict combinatorial growth of $\binom{n + d}{d}$ under augmenting `n` state variables with
`k` delays for $n \ge 1$, $k \ge 1$, and $d \ge 1$. -/
theorem choose_lt_delayed_choose {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    Nat.choose (n + d) d < Nat.choose ((k + 1) * n + d) d := by
  have hkn : n + d < (k + 1) * n + d := by nlinarith
  have hstep : ∀ m : ℕ, d ≤ m → Nat.choose m d < Nat.choose (m + 1) d := fun m hm ↦ by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
    have hpos : 0 < Nat.choose m d' := Nat.choose_pos (by omega)
    rw [Nat.choose_succ_succ']
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hkn.le
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · omega
  · have h1 : Nat.choose (n + d) d < Nat.choose (n + d + 1) d := hstep (n + d) (by omega)
    have h2 : Nat.choose (n + d + 1) d ≤ Nat.choose ((k + 1) * n + d) d :=
      Nat.choose_le_choose d (by omega)
    exact lt_of_lt_of_le h1 h2

/-- Strict cardinality growth `Fintype.card (PolyExponent n d) <
Fintype.card (PolyExponent ((k + 1) * n) d)` for $n \ge 1$, $k \ge 1$, and $d \ge 1$. -/
theorem card_polyExponent_lt_delayed {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    Fintype.card (PolyExponent n d) < Fintype.card (PolyExponent ((k + 1) * n) d) := by
  rw [card_polyExponent, card_polyExponent_delayed]
  exact choose_lt_delayed_choose hn hk hd

/-- Polynomial SINDy library matrix $\Theta_{\le d}(X) \in \mathbb{R}^{m \times \binom{n+d}{d}}$
consisting of all monomials of total degree at most `d` in the columns of `X`. -/
def polyLibraryMatrix {m n : ℕ} (d : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (PolyExponent n d) ℝ :=
  libraryMatrix (fun v α ↦ monomialEval v α.1) X

/-- Definitional formula for `polyLibraryMatrix`. -/
lemma polyLibraryMatrix_def {m n : ℕ} (d : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    polyLibraryMatrix d X = libraryMatrix (fun v α ↦ monomialEval v α.1) X := rfl

@[simp, grind =]
lemma polyLibraryMatrix_apply {m n : ℕ} (d : ℕ) (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (α : PolyExponent n d) :
    polyLibraryMatrix d X i α = monomialEval (X i) α.1 := rfl

/-- The zero-exponent column `⟨0, _⟩` of `polyLibraryMatrix d X` is identically `1`. -/
lemma polyLibraryMatrix_const_col {m n : ℕ} (d : ℕ) (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) :
    polyLibraryMatrix d X i ⟨0, by simp⟩ = 1 := by
  simp

/-- Trigonometric sine library matrix $\sin(X) \in \mathbb{R}^{m \times n}$ with entries
$\sin(X_{i,j})$. -/
noncomputable def sinLibraryMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  libraryMatrix (fun v j ↦ Real.sin (v j)) X

/-- Definitional formula for `sinLibraryMatrix`. -/
lemma sinLibraryMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    sinLibraryMatrix X = libraryMatrix (fun v j ↦ Real.sin (v j)) X := rfl

@[simp, grind =]
lemma sinLibraryMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    sinLibraryMatrix X i j = Real.sin (X i j) := rfl

end BasisLibraries

/-! ### 3. Matrix vs. column-wise SINDy representation -/

section RepresentationEquivalence

/-- Exact equivalence between the compact SINDy matrix equation $X' = \Theta(X)\Xi$ and the
column-wise linear systems $X'_c = \Theta(X)\xi_c$ evaluated on snapshots. -/
theorem sindyMatrixEq_iff_cols {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ) (Ξ : Matrix ι (Fin n) ℝ) :
    X' = Θ * Ξ ↔ ∀ c : Fin n, X'ᵀ c = Θ *ᵥ Ξᵀ c := by
  constructor
  · intro h c; ext i
    have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i c) h
    simpa only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
  · intro h; ext i c
    have hi := congrArg (fun v : Fin m → ℝ ↦ v i) (h c)
    simpa only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi

/-- $X' = \Theta(X)\Xi$ holds if and only if every Euclidean column residual
$\|X'_c - \Theta(X)\xi_c\|_2$ vanishes. -/
theorem sindyMatrixEq_iff_norm_residual_zero {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ) (Ξ : Matrix ι (Fin n) ℝ) :
    X' = Θ * Ξ ↔
      ∀ c : Fin n, ‖WithLp.toLp 2 (X'ᵀ c) - WithLp.toLp 2 (Θ *ᵥ Ξᵀ c)‖ = 0 := by
  rw [sindyMatrixEq_iff_cols]
  refine forall_congr' fun c ↦ ?_
  rw [norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ congrArg (WithLp.toLp 2) h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Exact Frobenius squared-residual identity connecting column-wise Euclidean regression
residuals to entrywise snapshot residuals of $X' = \Theta(X)\Xi$. -/
theorem sum_norm_sq_residual_eq {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ) (Ξ : Matrix ι (Fin n) ℝ) :
    ∑ c : Fin n, ‖WithLp.toLp 2 (X'ᵀ c) - WithLp.toLp 2 (Θ *ᵥ Ξᵀ c)‖ ^ 2 =
      ∑ c : Fin n, ∑ i : Fin m, (X' i c - ∑ j : ι, Θ i j * Ξ j c) ^ 2 := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]

/-- If a trajectory $x$ solves $x'(t_i) = f(x(t_i))$ at the sample times and every component
$f_c$ lies in the linear span $\sum_j \theta_j \Xi_{j,c}$, then the snapshot matrices satisfy the
exact SINDy factorization $X' = \Theta(X)\Xi$. -/
theorem derivSnapshotMatrix_eq_libraryMatrix_mul {m n : ℕ} {ι : Type*} [Fintype ι]
    {x : ℝ → Fin n → ℝ} {f : (Fin n → ℝ) → Fin n → ℝ} {t : Fin m → ℝ}
    {θ : (Fin n → ℝ) → ι → ℝ} {Ξ : Matrix ι (Fin n) ℝ}
    (hderiv : ∀ i c, HasDerivAt (fun s ↦ x s c) (f (x (t i)) c) (t i))
    (hrep : ∀ v c, f v c = ∑ j : ι, θ v j * Ξ j c) :
    derivSnapshotMatrix x t = libraryMatrix θ (snapshotMatrix x t) * Ξ := by
  rw [derivSnapshotMatrix_eq_of_hasDerivAt hderiv]; ext i c
  simp only [Matrix.of_apply, Matrix.mul_apply, libraryMatrix_snapshotMatrix, hrep]

end RepresentationEquivalence

/-! ### 4. Convex $\ell_1$-regularized sparse regression (`\eqref{eq:optknown}`) -/

section SparseRegression

private lemma sum_mul_ite_one {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (a : ι) (c : ℝ) :
    (∑ x : ι, f x * (if x = a then c else 0)) = f a * c := by
  have hsplit : ∀ x : ι, f x * (if x = a then c else 0) = if x = a then f a * c else 0 :=
    fun x ↦ by by_cases h : x = a <;> simp [h]
  simp_rw [hsplit]
  simp

private lemma sum_mul_ite_two {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    {a b : ι} (hab : a ≠ b) (c₁ c₂ : ℝ) :
    (∑ x : ι, f x * (if x = a then c₁ else if x = b then c₂ else 0)) = f a * c₁ + f b * c₂ := by
  have hsplit : ∀ x : ι,
      f x * (if x = a then c₁ else if x = b then c₂ else 0) =
        (if x = a then f a * c₁ else 0) + (if x = b then f b * c₂ else 0) := fun x ↦ by
    by_cases h1 : x = a
    · subst h1; simp [hab]
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma sum_mul_ite_three {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (c₁ c₂ c₃ : ℝ) :
    (∑ x : ι, f x * (if x = a then c₁ else if x = b then c₂ else if x = c then c₃ else 0)) =
      f a * c₁ + f b * c₂ + f c * c₃ := by
  have hsplit : ∀ x : ι,
      f x * (if x = a then c₁ else if x = b then c₂ else if x = c then c₃ else 0) =
        (if x = a then f a * c₁ else 0) + (if x = b then f b * c₂ else 0) +
          (if x = c then f c * c₃ else 0) := fun x ↦ by
    by_cases h1 : x = a
    · subst h1; simp [hab, hac]
    · by_cases h2 : x = b
      · subst h2; simp [h1, hbc]
      · by_cases h3 : x = c
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Column-wise convex $\ell_1$-regularized SINDy regression objective
$J(\xi) = \|b - \Theta \xi\|_2 + \lambda \|\xi\|_1$ using `Optimization.weightedL1`. -/
noncomputable def sindyObjective {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (ξ : EuclideanSpace ℝ ι) : ℝ :=
  ‖b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)‖ + Optimization.weightedL1 lam ξ

/-- Definitional formula for `sindyObjective`. -/
lemma sindyObjective_def {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (ξ : EuclideanSpace ℝ ι) :
    sindyObjective Θ b lam ξ =
      ‖b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)‖ + Optimization.weightedL1 lam ξ := rfl

@[simp, grind =]
lemma sindyObjective_zero_weight {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ ι) :
    sindyObjective Θ b 0 ξ = ‖b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)‖ := by
  rw [sindyObjective_def, Optimization.weightedL1_zero_weight, add_zero]

@[simp, grind =]
lemma sindyObjective_zero {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    sindyObjective Θ b lam 0 = ‖b‖ := by
  simp [sindyObjective_def]

/-- Nonnegativity of `sindyObjective Θ b lam` when `0 ≤ lam`. -/
lemma sindyObjective_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (ξ : EuclideanSpace ℝ ι) :
    0 ≤ sindyObjective Θ b lam ξ :=
  add_nonneg (norm_nonneg _) (Optimization.weightedL1_nonneg hlam ξ)

/-- Convexity of the $\ell_1$-regularized SINDy objective on `EuclideanSpace ℝ ι` for every
`0 ≤ lam`. -/
theorem convexOn_sindyObjective {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ ι)) (sindyObjective Θ b lam) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  have hlin :
      b - WithLp.toLp 2 (Θ *ᵥ (a • x + c • y).ofLp) =
        a • (b - WithLp.toLp 2 (Θ *ᵥ x.ofLp)) + c • (b - WithLp.toLp 2 (Θ *ᵥ y.ofLp)) := by
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hsum :
        ∑ j : ι, Θ i j * (a * x j + c * y j) =
          a * ∑ j : ι, Θ i j * x j + c * ∑ j : ι, Θ i j * y j := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hsum]
    have hb : b i = a * b i + c * b i := by rw [← add_mul, hac, one_mul]
    conv_lhs => rw [hb]
    ring
  have hnorm :
      ‖b - WithLp.toLp 2 (Θ *ᵥ (a • x + c • y).ofLp)‖ ≤
        a * ‖b - WithLp.toLp 2 (Θ *ᵥ x.ofLp)‖ + c * ‖b - WithLp.toLp 2 (Θ *ᵥ y.ofLp)‖ := by
    rw [hlin]
    calc
      ‖a • (b - WithLp.toLp 2 (Θ *ᵥ x.ofLp)) + c • (b - WithLp.toLp 2 (Θ *ᵥ y.ofLp))‖
          ≤ ‖a • (b - WithLp.toLp 2 (Θ *ᵥ x.ofLp))‖ +
            ‖c • (b - WithLp.toLp 2 (Θ *ᵥ y.ofLp))‖ := norm_add_le _ _
      _ = a * ‖b - WithLp.toLp 2 (Θ *ᵥ x.ofLp)‖ + c * ‖b - WithLp.toLp 2 (Θ *ᵥ y.ofLp)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  have hl1 := (Optimization.convexOn_weightedL1 hlam).2 (Set.mem_univ x) (Set.mem_univ y)
    ha hc hac
  simp only [sindyObjective_def, smul_eq_mul] at hl1 ⊢
  linarith

/-- Continuity of `sindyObjective Θ b lam` on `EuclideanSpace ℝ ι`. -/
@[continuity, fun_prop]
theorem continuous_sindyObjective {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    Continuous (sindyObjective Θ b lam) := by
  have hmul : Continuous fun ξ : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (Θ *ᵥ ξ.ofLp) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hcoord : ∀ j : ι, Continuous fun ξ : EuclideanSpace ℝ ι ↦ Θ i j * ξ j := fun j ↦
      continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)))
    simpa only [Matrix.mulVec, dotProduct] using show Continuous fun ξ : EuclideanSpace ℝ ι ↦
      ∑ j : ι, Θ i j * ξ j by fun_prop
  have hres : Continuous fun ξ : EuclideanSpace ℝ ι ↦ ‖b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)‖ :=
    continuous_norm.comp (continuous_const.sub hmul)
  exact Continuous.add hres (Optimization.continuous_weightedL1 lam)

/-- Euclidean-to-$\ell_1$ norm comparison `‖ξ‖ ≤ ∑ j, |ξ j|` on `EuclideanSpace ℝ ι`. -/
theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (ξ : EuclideanSpace ℝ ι) :
    ‖ξ‖ ≤ ∑ j : ι, |ξ j| := by
  have hsum_nonneg : 0 ≤ ∑ j : ι, |ξ j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (ξ j)
  have hsq_le : ∀ s : Finset ι, ∑ j ∈ s, |ξ j| ^ 2 ≤ (∑ j ∈ s, |ξ j|) ^ 2 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
        have hcross : 0 ≤ 2 * |ξ a| * ∑ j ∈ s, |ξ j| :=
          mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
            (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
        linarith
  rw [← sq_le_sq₀ (norm_nonneg ξ) hsum_nonneg, EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using hsq_le Finset.univ

/-- Coercivity lower bound `lam * ‖ξ‖ ≤ sindyObjective Θ b lam ξ` for `0 < lam`. -/
theorem norm_le_sindyObjective_of_pos {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam)
    (ξ : EuclideanSpace ℝ ι) :
    lam * ‖ξ‖ ≤ sindyObjective Θ b lam ξ := by
  rw [sindyObjective_def, Optimization.weightedL1_def]
  have h1 : lam * ‖ξ‖ ≤ lam * ∑ j : ι, |ξ j| :=
    mul_le_mul_of_nonneg_left (norm_le_sum_abs ξ) hlam.le
  linarith [norm_nonneg (b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp))]

/-- Existence of a global minimizer of the $\ell_1$-regularized SINDy convex objective on
`Set.univ` whenever `0 < lam`. -/
theorem exists_isMinOn_sindyObjective_of_pos {m : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    ∃ ξ₀ : EuclideanSpace ℝ ι, IsMinOn (sindyObjective Θ b lam) Set.univ ξ₀ := by
  let R : ℝ := ‖b‖ / lam + 1
  have hR_nonneg : 0 ≤ R := add_nonneg (div_nonneg (norm_nonneg b) hlam.le) zero_le_one
  let K : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 R
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  obtain ⟨ξ₀, _, hξ₀min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_sindyObjective Θ b lam).continuousOn
  refine ⟨ξ₀, fun ξ _ ↦ ?_⟩
  by_cases hξK : ξ ∈ K
  · exact hξ₀min hξK
  · have hgt : R < ‖ξ‖ := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hξK
    have hmul_gt : ‖b‖ < lam * ‖ξ‖ := by
      calc
        ‖b‖ < ‖b‖ + lam := lt_add_of_pos_right ‖b‖ hlam
        _ = lam * R := by simp only [R]; field_simp [hlam.ne']
        _ < lam * ‖ξ‖ := mul_lt_mul_of_pos_left hgt hlam
    have h0K : (0 : EuclideanSpace ℝ ι) ∈ K := Metric.mem_closedBall_self hR_nonneg
    have h0_le : sindyObjective Θ b lam ξ₀ ≤ sindyObjective Θ b lam 0 := hξ₀min h0K
    rw [sindyObjective_zero] at h0_le
    exact h0_le.trans (hmul_gt.le.trans (norm_le_sindyObjective_of_pos Θ b hlam ξ))

/-- At zero regularization (`lam = 0`), an exact solution `WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b`
attains objective value `0`. -/
theorem sindyObjective_zero_eq_zero_of_mulVec_eq {m : ℕ} {ι : Type*} [Fintype ι]
    {Θ : Matrix (Fin m) ι ℝ} {b : EuclideanSpace ℝ (Fin m)} {ξStar : EuclideanSpace ℝ ι}
    (h : WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b) : sindyObjective Θ b 0 ξStar = 0 := by
  rw [sindyObjective_zero_weight, h, sub_self, norm_zero]

/-- At zero regularization (`lam = 0`), every exact solution `WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b`
is a global minimizer of `sindyObjective Θ b 0`. -/
theorem isMinOn_sindyObjective_zero_of_mulVec_eq {m : ℕ} {ι : Type*} [Fintype ι]
    {Θ : Matrix (Fin m) ι ℝ} {b : EuclideanSpace ℝ (Fin m)} {ξStar : EuclideanSpace ℝ ι}
    (h : WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b) : IsMinOn (sindyObjective Θ b 0) Set.univ ξStar := by
  intro ξ _
  rw [sindyObjective_zero_eq_zero_of_mulVec_eq h]; exact sindyObjective_nonneg Θ b le_rfl ξ

/-- Uniqueness of the zero-regularization SINDy minimizer when `Θ.mulVec` is injective
(full column rank) and `b` lies in the column space of `Θ`. -/
theorem eq_of_isMinOn_sindyObjective_zero {m : ℕ} {ι : Type*} [Fintype ι]
    {Θ : Matrix (Fin m) ι ℝ} {b : EuclideanSpace ℝ (Fin m)} {ξStar ξ₀ : EuclideanSpace ℝ ι}
    (hinj : Function.Injective Θ.mulVec) (h : WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b)
    (hmin : IsMinOn (sindyObjective Θ b 0) Set.univ ξ₀) : ξ₀ = ξStar := by
  have hle : sindyObjective Θ b 0 ξ₀ ≤ sindyObjective Θ b 0 ξStar := hmin (Set.mem_univ ξStar)
  rw [sindyObjective_zero_eq_zero_of_mulVec_eq h, sindyObjective_zero_weight] at hle
  have hnorm0 : ‖b - WithLp.toLp 2 (Θ *ᵥ ξ₀.ofLp)‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hb0 : WithLp.toLp 2 (Θ *ᵥ ξ₀.ofLp) = b := (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  exact WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp (hb0.trans h.symm)))

/-- Residual bound for any global minimizer of `sindyObjective Θ b lam`: when
`WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b` and `0 ≤ lam`, every minimizer `ξ₀` satisfies
`‖b - WithLp.toLp 2 (Θ *ᵥ ξ₀.ofLp)‖ ≤ lam * ∑ j, |ξStar j|`. -/
theorem norm_residual_le_of_isMinOn_sindyObjective {m : ℕ} {ι : Type*} [Fintype ι]
    {Θ : Matrix (Fin m) ι ℝ} {b : EuclideanSpace ℝ (Fin m)} {lam : ℝ} (hlam : 0 ≤ lam)
    {ξStar ξ₀ : EuclideanSpace ℝ ι} (h : WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b)
    (hmin : IsMinOn (sindyObjective Θ b lam) Set.univ ξ₀) :
    ‖b - WithLp.toLp 2 (Θ *ᵥ ξ₀.ofLp)‖ ≤ lam * ∑ j : ι, |ξStar j| := by
  have hle : sindyObjective Θ b lam ξ₀ ≤ sindyObjective Θ b lam ξStar := hmin (Set.mem_univ ξStar)
  rw [sindyObjective_def, sindyObjective_def, h, sub_self, norm_zero, zero_add] at hle
  simp_rw [Optimization.weightedL1_def] at hle
  have hnn := Optimization.weightedL1_nonneg hlam ξ₀
  rw [Optimization.weightedL1_def] at hnn; linarith

/-- Oracle-free $\ell_1$-norm bound: for `0 < lam`, if `WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b`,
every global minimizer `ξ₀` of `sindyObjective Θ b lam` has `∑ j, |ξ₀ j| ≤ ∑ j, |ξStar j|`. -/
theorem sum_abs_le_of_isMinOn_sindyObjective {m : ℕ} {ι : Type*} [Fintype ι]
    {Θ : Matrix (Fin m) ι ℝ} {b : EuclideanSpace ℝ (Fin m)} {lam : ℝ} (hlam : 0 < lam)
    {ξStar ξ₀ : EuclideanSpace ℝ ι} (h : WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b)
    (hmin : IsMinOn (sindyObjective Θ b lam) Set.univ ξ₀) :
    ∑ j : ι, |ξ₀ j| ≤ ∑ j : ι, |ξStar j| := by
  have hle : sindyObjective Θ b lam ξ₀ ≤ sindyObjective Θ b lam ξStar := hmin (Set.mem_univ ξStar)
  rw [sindyObjective_def, sindyObjective_def, h, sub_self, norm_zero, zero_add] at hle
  simp_rw [Optimization.weightedL1_def] at hle
  have hmul : lam * ∑ j : ι, |ξ₀ j| ≤ lam * ∑ j : ι, |ξStar j| := by
    linarith [norm_nonneg (b - WithLp.toLp 2 (Θ *ᵥ ξ₀.ofLp))]
  exact le_of_mul_le_mul_left hmul hlam

/-- Convergence to zero residual as `lam → 0⁺`: along any family of minimizers of
`sindyObjective Θ b lam`, the data residual `‖b - Θ (ξ lam)‖` tends to `0`. -/
theorem tendsto_residual_isMinOn_sindyObjective {m : ℕ} {ι : Type*} [Fintype ι]
    {Θ : Matrix (Fin m) ι ℝ} {b : EuclideanSpace ℝ (Fin m)} {ξStar : EuclideanSpace ℝ ι}
    (h : WithLp.toLp 2 (Θ *ᵥ ξStar.ofLp) = b) (ξ : ℝ → EuclideanSpace ℝ ι)
    (hmin : ∀ lam > 0, IsMinOn (sindyObjective Θ b lam) Set.univ (ξ lam)) :
    Tendsto (fun lam ↦ ‖b - WithLp.toLp 2 (Θ *ᵥ (ξ lam).ofLp)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : Tendsto (fun lam : ℝ ↦ lam * ∑ j : ι, |ξStar j|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun lam : ℝ ↦ lam * ∑ j : ι, |ξStar j|) :=
      continuous_id.mul continuous_const
    simpa only [zero_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    exact norm_residual_le_of_isMinOn_sindyObjective hlam.le h (hmin lam hlam)

/-- Negative non-uniqueness witness on collinear columns: for `Θ = !![1, 1; 1, 1]` and
`b = !₂[1, 1]`, both `!₂[1, 0]` and `!₂[0, 1]` are distinct global minimizers of
`sindyObjective Θ b lam` for every `lam ∈ [0, 1]`. -/
theorem collinear_sindyObjective_nonunique {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let Θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ξ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ξ₀ ≠ ξ₁ ∧ IsMinOn (sindyObjective Θ b lam) Set.univ ξ₀ ∧
      IsMinOn (sindyObjective Θ b lam) Set.univ ξ₁ := by
  intro Θ b ξ₀ ξ₁
  have hne : ξ₀ ≠ ξ₁ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [ξ₀, ξ₁] at h0
  have hval0 : sindyObjective Θ b lam ξ₀ = lam := by
    rw [sindyObjective_def, Optimization.weightedL1_def]
    have hres : b - WithLp.toLp 2 (Θ *ᵥ ξ₀.ofLp) = 0 := by
      ext i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Θ, b, ξ₀, Matrix.of_apply]
      fin_cases i <;> norm_num
    rw [hres, norm_zero, zero_add]
    simp [ξ₀, Fin.sum_univ_two]
  have hval1 : sindyObjective Θ b lam ξ₁ = lam := by
    rw [sindyObjective_def, Optimization.weightedL1_def]
    have hres : b - WithLp.toLp 2 (Θ *ᵥ ξ₁.ofLp) = 0 := by
      ext i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Θ, b, ξ₁, Matrix.of_apply]
      fin_cases i <;> norm_num
    rw [hres, norm_zero, zero_add]
    simp [ξ₁, Fin.sum_univ_two]
  have hlower : ∀ ξ : EuclideanSpace ℝ (Fin 2), lam ≤ sindyObjective Θ b lam ξ := by
    intro ξ
    let s : ℝ := ξ 0 + ξ 1
    have hsq : |1 - s| ^ 2 ≤ ‖b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hc0 : (b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)) 0 = 1 - s := by
        simp [Θ, b, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hc1 : (b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)) 1 = 1 - s := by
        simp [Θ, b, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hc0, hc1, sq_abs]
      linarith [sq_nonneg (1 - s)]
    have habs_le_norm : |1 - s| ≤ ‖b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)‖ :=
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    have htri : 1 ≤ |1 - s| + (|ξ 0| + |ξ 1|) := by
      have h1 : |(1 : ℝ)| ≤ |1 - s| + |s| := by
        simpa only [sub_add_cancel] using abs_add_le (1 - s) s
      rw [abs_one] at h1
      linarith [abs_add_le (ξ 0) (ξ 1)]
    have hmul : lam ≤ lam * |1 - s| + lam * (|ξ 0| + |ξ 1|) := by
      nlinarith [mul_le_mul_of_nonneg_left htri hlam0]
    have hlam_abs : lam * |1 - s| ≤ ‖b - WithLp.toLp 2 (Θ *ᵥ ξ.ofLp)‖ :=
      (mul_le_mul_of_nonneg_right hlam1 (abs_nonneg _)).trans (by linarith)
    rw [sindyObjective_def, Optimization.weightedL1_def, Fin.sum_univ_two]
    linarith
  exact ⟨hne, fun ξ _ ↦ le_trans (le_of_eq hval0) (hlower ξ),
    fun ξ _ ↦ le_trans (le_of_eq hval1) (hlower ξ)⟩

/-- Footnote 4 trigonometric collinearity non-identifiability witness: in a third-degree
polynomial library over `(cos t, sin t)`, the Chebyshev representation of `cos (3 * t)` and the
collinear representation `-2/3 * cos t + 5/3 * cos^3 t - 7/3 * cos t * sin^2 t` produce two
distinct global minimizers of `sindyObjective Θ b 0` on every sample grid `t`. -/
theorem trigPolyLibrary_collinear_witness {m : ℕ} (t : Fin m → ℝ) :
    let x : ℝ → Fin 2 → ℝ := fun s ↦ ![Real.cos s, Real.sin s]
    let Θ : Matrix (Fin m) (PolyExponent 2 3) ℝ := polyLibraryMatrix 3 (snapshotMatrix x t)
    let b : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ Real.cos (3 * t i))
    ∃ ξCheb ξCol : EuclideanSpace ℝ (PolyExponent 2 3),
      ξCheb ≠ ξCol ∧ ¬ Function.Injective Θ.mulVec ∧
      WithLp.toLp 2 (Θ *ᵥ ξCheb.ofLp) = b ∧
      WithLp.toLp 2 (Θ *ᵥ ξCol.ofLp) = b ∧
      IsMinOn (sindyObjective Θ b 0) Set.univ ξCheb ∧
      IsMinOn (sindyObjective Θ b 0) Set.univ ξCol := by
  intro x Θ b
  let e10 : PolyExponent 2 3 := ⟨![1, 0], by simp [Fin.sum_univ_two]⟩
  let e30 : PolyExponent 2 3 := ⟨![3, 0], by simp [Fin.sum_univ_two]⟩
  let e12 : PolyExponent 2 3 := ⟨![1, 2], by simp [Fin.sum_univ_two]⟩
  have h10_30 : e10 ≠ e30 := fun h ↦ by
    have h0 := congrArg (fun e : PolyExponent 2 3 ↦ e.1 0) h
    norm_num [e10, e30] at h0
  have h10_12 : e10 ≠ e12 := fun h ↦ by
    have h1 := congrArg (fun e : PolyExponent 2 3 ↦ e.1 1) h
    norm_num [e10, e12] at h1
  have h30_12 : e30 ≠ e12 := fun h ↦ by
    have h0 := congrArg (fun e : PolyExponent 2 3 ↦ e.1 0) h
    norm_num [e30, e12] at h0
  let ξCheb : EuclideanSpace ℝ (PolyExponent 2 3) :=
    WithLp.toLp 2 (fun α ↦ if α = e10 then -3 else if α = e30 then 4 else 0)
  let ξCol : EuclideanSpace ℝ (PolyExponent 2 3) :=
    WithLp.toLp 2 (fun α ↦
      if α = e10 then -2 / 3 else if α = e30 then 5 / 3 else if α = e12 then -7 / 3 else 0)
  have hne : ξCheb ≠ ξCol := by
    intro h
    have hpt := congrArg (fun ξ : EuclideanSpace ℝ (PolyExponent 2 3) ↦ ξ e12) h
    simp only [ξCheb, ξCol, h10_12.symm, h30_12.symm, ↓reduceIte] at hpt
    norm_num at hpt
  have hEvalCheb : WithLp.toLp 2 (Θ *ᵥ ξCheb.ofLp) = b := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ξCheb]
    rw [sum_mul_ite_two (Θ i) h10_30 (-3) 4]
    simp only [Θ, polyLibraryMatrix_apply, snapshotMatrix_row, monomialEval_def,
      Fin.prod_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one, e10, e30,
      pow_one, pow_zero, mul_one, b]
    rw [Real.cos_three_mul]
    ring
  have hEvalCol : WithLp.toLp 2 (Θ *ᵥ ξCol.ofLp) = b := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ξCol]
    rw [sum_mul_ite_three (Θ i) h10_30 h10_12 h30_12 (-2 / 3) (5 / 3) (-7 / 3)]
    simp only [Θ, polyLibraryMatrix_apply, snapshotMatrix_row, monomialEval_def,
      Fin.prod_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one, e10, e30, e12,
      pow_one, pow_zero, mul_one, b]
    have htrig : Real.sin (t i) ^ 2 = 1 - Real.cos (t i) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (t i)]
    rw [Real.cos_three_mul, htrig]
    ring
  have hnotinj : ¬ Function.Injective Θ.mulVec := fun hinj ↦ by
    have hmv : Θ *ᵥ ξCheb.ofLp = Θ *ᵥ ξCol.ofLp :=
      congrArg WithLp.ofLp (hEvalCheb.trans hEvalCol.symm)
    exact hne (WithLp.ofLp_injective 2 (hinj hmv))
  exact ⟨ξCheb, ξCol, hne, hnotinj, hEvalCheb, hEvalCol,
    isMinOn_sindyObjective_zero_of_mulVec_eq hEvalCheb,
    isMinOn_sindyObjective_zero_of_mulVec_eq hEvalCol⟩

end SparseRegression

/-! ### 5. Delayed snapshot matrices, uniform grids, and linear interpolation (`sec:knowndelay`) -/

section DelayedSnapshotsAndInterp

/-- Delayed snapshot matrix $X_\tau \in \mathbb{R}^{m \times n}$ with $(i, j)$-entry
$x_j(t_i - \tau)$. -/
def delaySnapshotMatrix {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) (τ : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x (t i - τ) j

/-- Definitional formula for `delaySnapshotMatrix`. -/
lemma delaySnapshotMatrix_def {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) (τ : ℝ) :
    delaySnapshotMatrix x t τ = Matrix.of fun i j ↦ x (t i - τ) j := rfl

@[simp, grind =]
lemma delaySnapshotMatrix_apply {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) (τ : ℝ)
    (i : Fin m) (j : Fin n) : delaySnapshotMatrix x t τ i j = x (t i - τ) j := rfl

/-- At zero delay, `delaySnapshotMatrix` reduces to `snapshotMatrix`. -/
lemma delaySnapshotMatrix_zero {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) :
    delaySnapshotMatrix x t 0 = snapshotMatrix x t := by ext i j; simp

/-- `delaySnapshotMatrix x t τ` is `snapshotMatrix` evaluated on `fun i ↦ t i - τ`. -/
lemma delaySnapshotMatrix_eq_snapshotMatrix {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (τ : ℝ) : delaySnapshotMatrix x t τ = snapshotMatrix x (fun i ↦ t i - τ) := rfl

/-- Column-augmented state-delay snapshot matrix `[X | X_τ] : Matrix (Fin m) (Fin n ⊕ Fin n) ℝ`
for single-delay SINDy libraries. -/
def augmentedSnapshotMatrix {m n : ℕ} (X Xtau : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n ⊕ Fin n) ℝ := Matrix.fromCols X Xtau

/-- Definitional formula for `augmentedSnapshotMatrix`. -/
lemma augmentedSnapshotMatrix_def {m n : ℕ} (X Xtau : Matrix (Fin m) (Fin n) ℝ) :
    augmentedSnapshotMatrix X Xtau = Matrix.fromCols X Xtau := rfl

@[simp, grind =]
lemma augmentedSnapshotMatrix_apply_inl {m n : ℕ} (X Xtau : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : augmentedSnapshotMatrix X Xtau i (Sum.inl j) = X i j := rfl

@[simp, grind =]
lemma augmentedSnapshotMatrix_apply_inr {m n : ℕ} (X Xtau : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : augmentedSnapshotMatrix X Xtau i (Sum.inr j) = Xtau i j := rfl

/-- Multi-delay augmented snapshot matrix $[X \mid X_{\tau_0} \mid \cdots \mid X_{\tau_{k-1}}]$
with `((k + 1) * n)` columns, matching Footnote 1. -/
def multiDelayAugmentedMatrix {m n k : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (τ : Fin k → ℝ) : Matrix (Fin m) (Fin ((k + 1) * n)) ℝ :=
  Matrix.of fun i c ↦
    let p := finProdFinEquiv.symm c
    Fin.cases (x (t i)) (fun r ↦ x (t i - τ r)) p.1 p.2

/-- Definitional formula for `multiDelayAugmentedMatrix`. -/
lemma multiDelayAugmentedMatrix_def {m n k : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (τ : Fin k → ℝ) :
    multiDelayAugmentedMatrix x t τ = Matrix.of fun i c ↦
      let p := finProdFinEquiv.symm c
      Fin.cases (x (t i)) (fun r ↦ x (t i - τ r)) p.1 p.2 := rfl

/-- Entrywise evaluation of `multiDelayAugmentedMatrix` at product block `(r, j)`. -/
lemma multiDelayAugmentedMatrix_apply {m n k : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (τ : Fin k → ℝ) (i : Fin m) (r : Fin (k + 1)) (j : Fin n) :
    multiDelayAugmentedMatrix x t τ i (finProdFinEquiv (r, j)) =
      Fin.cases (x (t i)) (fun s ↦ x (t i - τ s)) r j := by
  rw [multiDelayAugmentedMatrix_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

/-- Block `0` of `multiDelayAugmentedMatrix` coincides with `snapshotMatrix x t`. -/
lemma multiDelayAugmentedMatrix_apply_zero {m n k : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (τ : Fin k → ℝ) (i : Fin m) (j : Fin n) :
    multiDelayAugmentedMatrix x t τ i (finProdFinEquiv (0, j)) = snapshotMatrix x t i j := by
  simp [multiDelayAugmentedMatrix_apply]

/-- Block `r.succ` of `multiDelayAugmentedMatrix` coincides with `delaySnapshotMatrix x t (τ r)`. -/
lemma multiDelayAugmentedMatrix_apply_succ {m n k : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (τ : Fin k → ℝ) (i : Fin m) (r : Fin k) (j : Fin n) :
    multiDelayAugmentedMatrix x t τ i (finProdFinEquiv (r.succ, j)) =
      delaySnapshotMatrix x t (τ r) i j := by
  simp [multiDelayAugmentedMatrix_apply]

/-- Footnote 1 column-count theorem: the degree-`d` polynomial library built on
`multiDelayAugmentedMatrix x t τ` has exactly $\binom{(k + 1) n + d}{d}$ columns. -/
theorem card_polyLibrary_multiDelay (n k d : ℕ) :
    Fintype.card (PolyExponent ((k + 1) * n) d) = Nat.choose ((k + 1) * n + d) d :=
  card_polyExponent_delayed n k d

/-- Uniform time or parameter grid $g_i = t_0 + i \cdot \Delta t$ for $i \in \mathrm{Fin}\, m$. -/
def uniformGrid (t₀ dt : ℝ) (m : ℕ) : Fin m → ℝ := fun i ↦ t₀ + (i.1 : ℝ) * dt

/-- Definitional formula for `uniformGrid`. -/
lemma uniformGrid_def (t₀ dt : ℝ) (m : ℕ) :
    uniformGrid t₀ dt m = fun i ↦ t₀ + (i.1 : ℝ) * dt := rfl

@[simp, grind =]
lemma uniformGrid_apply (t₀ dt : ℝ) (m : ℕ) (i : Fin m) :
    uniformGrid t₀ dt m i = t₀ + (i.1 : ℝ) * dt := rfl

/-- Exact index-shift theorem on uniform grids (`sec:knowndelay`, L241–249): when
`t i = t₀ + i.1 * dt` and `τ = r * dt`, every delayed entry with `r ≤ i.1` equals
`snapshotMatrix x t ⟨i.1 - r, _⟩ j`. -/
theorem delaySnapshotMatrix_uniformGrid_shift {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    {t₀ dt τ : ℝ} {r : ℕ} (ht : ∀ i : Fin m, t i = t₀ + (i.1 : ℝ) * dt)
    (hτ : τ = (r : ℝ) * dt) {i : Fin m} (hir : r ≤ i.1) (j : Fin n) :
    delaySnapshotMatrix x t τ i j = snapshotMatrix x t ⟨i.1 - r, by omega⟩ j := by
  simp only [delaySnapshotMatrix_apply, snapshotMatrix_apply, ht, hτ]
  congr 2; rw [Nat.cast_sub hir]; ring

/-- Early-time history evaluation: whenever `t i - τ ∈ [-τ₀, 0]` and `x` matches the initial
history `φ` on `[-τ₀, 0]`, `delaySnapshotMatrix x t τ i j` reads `φ (t i - τ) j`. -/
theorem delaySnapshotMatrix_history_eq {m n : ℕ} {x φ : ℝ → Fin n → ℝ} {t : Fin m → ℝ}
    {τ τ₀ : ℝ} (hhist : EqOn x φ (Icc (-τ₀) 0)) {i : Fin m} (hi : t i - τ ∈ Icc (-τ₀) 0)
    (j : Fin n) : delaySnapshotMatrix x t τ i j = φ (t i - τ) j := congrFun (hhist hi) j

/-- Linear interpolation between `(t₀, y₀)` and `(t₁, y₁)` evaluated at `t`, guarded at `t₁ = t₀`
to return `y₀`. -/
noncomputable def piecewiseLinearInterp (t₀ t₁ y₀ y₁ t : ℝ) : ℝ :=
  if t₁ = t₀ then y₀ else y₀ + ((t - t₀) / (t₁ - t₀)) * (y₁ - y₀)

/-- Definitional formula for `piecewiseLinearInterp`. -/
lemma piecewiseLinearInterp_def (t₀ t₁ y₀ y₁ t : ℝ) :
    piecewiseLinearInterp t₀ t₁ y₀ y₁ t =
      if t₁ = t₀ then y₀ else y₀ + ((t - t₀) / (t₁ - t₀)) * (y₁ - y₀) := rfl

@[simp, grind =]
lemma piecewiseLinearInterp_self (t₀ y₀ y₁ t : ℝ) :
    piecewiseLinearInterp t₀ t₀ y₀ y₁ t = y₀ := by simp [piecewiseLinearInterp_def]

@[simp, grind =]
lemma piecewiseLinearInterp_left (t₀ t₁ y₀ y₁ : ℝ) :
    piecewiseLinearInterp t₀ t₁ y₀ y₁ t₀ = y₀ := by
  by_cases h : t₁ = t₀ <;> simp [piecewiseLinearInterp_def, h]

/-- Right-endpoint exactness of `piecewiseLinearInterp` when `t₁ ≠ t₀`. -/
lemma piecewiseLinearInterp_right {t₀ t₁ : ℝ} (h : t₁ ≠ t₀) (y₀ y₁ : ℝ) :
    piecewiseLinearInterp t₀ t₁ y₀ y₁ t₁ = y₁ := by
  have hsub : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr h
  simp [piecewiseLinearInterp_def, h, div_self hsub]

/-- Convex-combination identity for `piecewiseLinearInterp` when `t₁ ≠ t₀`. -/
lemma piecewiseLinearInterp_eq_convex {t₀ t₁ : ℝ} (h : t₁ ≠ t₀) (y₀ y₁ t : ℝ) :
    piecewiseLinearInterp t₀ t₁ y₀ y₁ t =
      (1 - (t - t₀) / (t₁ - t₀)) * y₀ + ((t - t₀) / (t₁ - t₀)) * y₁ := by
  simp only [piecewiseLinearInterp_def, h, ↓reduceIte]; ring

/-- Exact midpoint average of `piecewiseLinearInterp` when `t₁ ≠ t₀`. -/
lemma piecewiseLinearInterp_midpoint {t₀ t₁ : ℝ} (h : t₁ ≠ t₀) (y₀ y₁ : ℝ) :
    piecewiseLinearInterp t₀ t₁ y₀ y₁ ((t₀ + t₁) / 2) = (y₀ + y₁) / 2 := by
  rw [piecewiseLinearInterp_eq_convex h]
  have hsub : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr h
  have hratio : ((t₀ + t₁) / 2 - t₀) / (t₁ - t₀) = 1 / 2 := by field_simp [hsub]; ring
  rw [hratio]; ring

/-- Quadratic pointwise error bound for linear interpolation of an $L$-Lipschitz scalar function
on $[t_0, t_1]$. -/
theorem abs_sub_piecewiseLinearInterp_le_quad {f : ℝ → ℝ} {t₀ t₁ L t : ℝ} (hlt : t₀ < t₁)
    (ht : t ∈ Icc t₀ t₁) (hlip : ∀ s ∈ Icc t₀ t₁, ∀ u ∈ Icc t₀ t₁, |f s - f u| ≤ L * |s - u|) :
    |f t - piecewiseLinearInterp t₀ t₁ (f t₀) (f t₁) t| ≤
      2 * ((t - t₀) / (t₁ - t₀)) * ((t₁ - t) / (t₁ - t₀)) * L * (t₁ - t₀) := by
  have hne : t₁ ≠ t₀ := hlt.ne'
  have hden : 0 < t₁ - t₀ := sub_pos.mpr hlt
  let θ : ℝ := (t - t₀) / (t₁ - t₀)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hden.le
  have h1θ : 1 - θ = (t₁ - t) / (t₁ - t₀) := by
    simp only [θ]; field_simp [hden.ne']; ring
  have h1θ0 : 0 ≤ 1 - θ := h1θ ▸ div_nonneg (sub_nonneg.mpr ht.2) hden.le
  rw [piecewiseLinearInterp_eq_convex hne]
  have herr :
      f t - ((1 - θ) * f t₀ + θ * f t₁) = (1 - θ) * (f t - f t₀) + θ * (f t - f t₁) := by
    ring
  have ht0_mem : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, hlt.le⟩
  have ht1_mem : t₁ ∈ Icc t₀ t₁ := ⟨hlt.le, le_rfl⟩
  have hL0 : |f t - f t₀| ≤ L * (t - t₀) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using hlip t ht t₀ ht0_mem
  have hL1 : |f t - f t₁| ≤ L * (t₁ - t) := by
    simpa only [abs_sub_comm t t₁, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
      hlip t ht t₁ ht1_mem
  have hstep1 :
      |(1 - θ) * (f t - f t₀) + θ * (f t - f t₁)| ≤
        (1 - θ) * (L * (t - t₀)) + θ * (L * (t₁ - t)) := by
    calc
      |(1 - θ) * (f t - f t₀) + θ * (f t - f t₁)|
          ≤ |(1 - θ) * (f t - f t₀)| + |θ * (f t - f t₁)| := abs_add_le _ _
      _ = (1 - θ) * |f t - f t₀| + θ * |f t - f t₁| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * (L * (t - t₀)) + θ * (L * (t₁ - t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hL0 h1θ0) (mul_le_mul_of_nonneg_left hL1 hθ0)
  have ht_sub : t - t₀ = θ * (t₁ - t₀) := by simp only [θ]; field_simp [hden.ne']
  have ht1_sub : t₁ - t = (1 - θ) * (t₁ - t₀) := by rw [h1θ]; field_simp [hden.ne']
  calc
    |f t - ((1 - (t - t₀) / (t₁ - t₀)) * f t₀ + (t - t₀) / (t₁ - t₀) * f t₁)|
        = |(1 - θ) * (f t - f t₀) + θ * (f t - f t₁)| := by simp only [θ, herr]
    _ ≤ (1 - θ) * (L * (t - t₀)) + θ * (L * (t₁ - t)) := hstep1
    _ = (1 - θ) * (L * (θ * (t₁ - t₀))) + θ * (L * ((1 - θ) * (t₁ - t₀))) := by
          rw [ht_sub, ht1_sub]
    _ = 2 * ((t - t₀) / (t₁ - t₀)) * ((t₁ - t) / (t₁ - t₀)) * L * (t₁ - t₀) := by
          rw [← h1θ]; simp only [θ]; ring

/-- Uniform linear interpolation error bound $L (t_1 - t_0) / 2$ for an $L$-Lipschitz scalar
function on $[t_0, t_1]$. -/
theorem abs_sub_piecewiseLinearInterp_le {f : ℝ → ℝ} {t₀ t₁ L t : ℝ} (hlt : t₀ < t₁)
    (ht : t ∈ Icc t₀ t₁) (hlip : ∀ s ∈ Icc t₀ t₁, ∀ u ∈ Icc t₀ t₁, |f s - f u| ≤ L * |s - u|) :
    |f t - piecewiseLinearInterp t₀ t₁ (f t₀) (f t₁) t| ≤ L * (t₁ - t₀) / 2 := by
  have hden : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have hL : 0 ≤ L := by
    have h10 := hlip t₁ ⟨hlt.le, le_rfl⟩ t₀ ⟨le_rfl, hlt.le⟩
    rw [abs_of_pos hden] at h10
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h10) hden
  let θ : ℝ := (t - t₀) / (t₁ - t₀)
  have hθ_prod : 2 * θ * (1 - θ) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * θ - 1)]
  have h1θ : (t₁ - t) / (t₁ - t₀) = 1 - θ := by
    simp only [θ]; field_simp [hden.ne']; ring
  have hquad := abs_sub_piecewiseLinearInterp_le_quad hlt ht hlip
  rw [h1θ] at hquad
  have hmul : 2 * θ * (1 - θ) * (L * (t₁ - t₀)) ≤ (1 / 2) * (L * (t₁ - t₀)) :=
    mul_le_mul_of_nonneg_right hθ_prod (mul_nonneg hL hden.le)
  calc
    |f t - piecewiseLinearInterp t₀ t₁ (f t₀) (f t₁) t|
        ≤ 2 * θ * (1 - θ) * L * (t₁ - t₀) := hquad
    _ = 2 * θ * (1 - θ) * (L * (t₁ - t₀)) := by ring
    _ ≤ (1 / 2) * (L * (t₁ - t₀)) := hmul
    _ = L * (t₁ - t₀) / 2 := by ring

/-- Euclidean linear interpolation error bound for an $L$-Lipschitz vector trajectory
$x : \mathbb{R} \to \mathbb{R}^n$: componentwise linear interpolation satisfies
$\|x(t) - \hat{x}(t)\|_2 \le \sqrt{n}\, L (t_1 - t_0) / 2$. -/
theorem norm_sub_piecewiseLinearInterp_le {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {t₀ t₁ L t : ℝ} (hlt : t₀ < t₁) (ht : t ∈ Icc t₀ t₁)
    (hlip : ∀ s ∈ Icc t₀ t₁, ∀ u ∈ Icc t₀ t₁, ‖x s - x u‖ ≤ L * |s - u|) :
    let xHat : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun j ↦ piecewiseLinearInterp t₀ t₁ (x t₀ j) (x t₁ j) t)
    ‖x t - xHat‖ ≤ Real.sqrt n * L * (t₁ - t₀) / 2 := by
  intro xHat
  have hL : 0 ≤ L := by
    have h10 := hlip t₁ ⟨hlt.le, le_rfl⟩ t₀ ⟨le_rfl, hlt.le⟩
    have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
    rw [abs_of_pos hpos] at h10
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h10) hpos
  have hcomp : ∀ j : Fin n, |x t j - xHat j| ≤ L * (t₁ - t₀) / 2 := fun j ↦ by
    have h1 := abs_sub_piecewiseLinearInterp_le (f := fun s ↦ x s j) hlt ht fun s hs u hu ↦ by
      have hcoord : |x s j - x u j| ≤ ‖x s - x u‖ := by
        simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using
          PiLp.norm_apply_le (x s - x u) j
      exact hcoord.trans (hlip s hs u hu)
    simpa only [xHat, WithLp.ofLp_toLp] using h1
  have hden : 0 ≤ Real.sqrt n * L * (t₁ - t₀) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL) (sub_nonneg.mpr hlt.le))
      (by norm_num)
  have hsq : ‖x t - xHat‖ ^ 2 ≤ (Real.sqrt n * L * (t₁ - t₀) / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ j : Fin n, (x t - xHat) j ^ 2 ≤
        ∑ _j : Fin n, (L * (t₁ - t₀) / 2) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← sq_abs ((x t - xHat) j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcomp j) 2
    have hsq_eq : (Real.sqrt n * L * (t₁ - t₀) / 2) ^ 2 = (n : ℝ) * (L * (t₁ - t₀) / 2) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_pow, mul_pow]
      ring
    calc
      ∑ j : Fin n, (x t - xHat) j ^ 2 ≤ ∑ _j : Fin n, (L * (t₁ - t₀) / 2) ^ 2 := hsum
      _ = (n : ℝ) * (L * (t₁ - t₀) / 2) ^ 2 := by simp
      _ = (Real.sqrt n * L * (t₁ - t₀) / 2) ^ 2 := hsq_eq.symm
  exact (sq_le_sq₀ (norm_nonneg _) hden).mp hsq

/-- Piecewise linear interpolation of `x` on the uniform sample grid `uniformGrid t₀ dt m`,
selecting the bracketing cell `[t₀ + k·dt, t₀ + (k+1)·dt]` with `k = min ⌊(s - t₀)/dt⌋ (m - 2)`
when `2 ≤ m` and `0 < dt` (and returning `x t₀ j` otherwise). -/
noncomputable def uniformGridInterp {n : ℕ} (x : ℝ → Fin n → ℝ) (t₀ dt : ℝ) (m : ℕ)
    (s : ℝ) (j : Fin n) : ℝ :=
  if 2 ≤ m ∧ 0 < dt then
    let k := min (Nat.floor ((s - t₀) / dt)) (m - 2)
    let a := t₀ + (k : ℝ) * dt
    let b := t₀ + ((k + 1 : ℕ) : ℝ) * dt
    piecewiseLinearInterp a b (x a j) (x b j) s
  else
    x t₀ j

/-- Definitional formula for `uniformGridInterp`. -/
lemma uniformGridInterp_def {n : ℕ} (x : ℝ → Fin n → ℝ) (t₀ dt : ℝ) (m : ℕ)
    (s : ℝ) (j : Fin n) :
    uniformGridInterp x t₀ dt m s j =
      if 2 ≤ m ∧ 0 < dt then
        let k := min (Nat.floor ((s - t₀) / dt)) (m - 2)
        let a := t₀ + (k : ℝ) * dt
        let b := t₀ + ((k + 1 : ℕ) : ℝ) * dt
        piecewiseLinearInterp a b (x a j) (x b j) s
      else
        x t₀ j := rfl

private lemma uniformGrid_cell_mem {t₀ dt s : ℝ} {m : ℕ} (hm : 2 ≤ m) (hdt : 0 < dt)
    (hs : s ∈ Icc t₀ (t₀ + ((m - 1 : ℕ) : ℝ) * dt)) :
    let k := min (Nat.floor ((s - t₀) / dt)) (m - 2)
    s ∈ Icc (t₀ + (k : ℝ) * dt) (t₀ + ((k + 1 : ℕ) : ℝ) * dt) ∧ k + 1 ≤ m - 1 := by
  intro k
  have hdiv_nonneg : 0 ≤ (s - t₀) / dt := div_nonneg (sub_nonneg.mpr hs.1) hdt.le
  have hk_le : k + 1 ≤ m - 1 := by have : k ≤ m - 2 := min_le_right _ _; omega
  refine ⟨⟨?_, ?_⟩, hk_le⟩
  · have hk_floor : (k : ℝ) ≤ Nat.floor ((s - t₀) / dt) := by
      exact_mod_cast min_le_left (Nat.floor ((s - t₀) / dt)) (m - 2)
    have hdiv_ge : (k : ℝ) ≤ (s - t₀) / dt := hk_floor.trans (Nat.floor_le hdiv_nonneg)
    rw [le_div_iff₀ hdt] at hdiv_ge; linarith
  · by_cases hfl : Nat.floor ((s - t₀) / dt) ≤ m - 2
    · have hk_eq : k = Nat.floor ((s - t₀) / dt) := min_eq_left hfl
      have hlt : (s - t₀) / dt < ((k + 1 : ℕ) : ℝ) := by
        push_cast [hk_eq]; exact Nat.lt_floor_add_one ((s - t₀) / dt)
      rw [div_lt_iff₀ hdt] at hlt; linarith
    · have hk1 : k + 1 = m - 1 := by have hk_eq : k = m - 2 := min_eq_right (by omega); omega
      rw [hk1]; exact hs.2

/-- At any grid point `uniformGrid t₀ dt m i`, `uniformGridInterp` reproduces `x` exactly. -/
theorem uniformGridInterp_grid_node {n m : ℕ} (x : ℝ → Fin n → ℝ) {t₀ dt : ℝ}
    (hm : 2 ≤ m) (hdt : 0 < dt) (i : Fin m) (j : Fin n) :
    uniformGridInterp x t₀ dt m (uniformGrid t₀ dt m i) j = x (uniformGrid t₀ dt m i) j := by
  simp only [uniformGridInterp_def, hm, hdt, and_self, ↓reduceIte, uniformGrid_apply]
  have hratio : (t₀ + (i.1 : ℝ) * dt - t₀) / dt = (i.1 : ℝ) := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hdt.ne']
  have hfloor : Nat.floor ((t₀ + (i.1 : ℝ) * dt - t₀) / dt) = i.1 := by
    rw [hratio, Nat.floor_natCast]
  rw [hfloor]
  by_cases hi : i.1 ≤ m - 2
  · rw [min_eq_left hi]; exact piecewiseLinearInterp_left _ _ _ _
  · have him : i.1 = m - 1 := by omega
    have hmin : min i.1 (m - 2) = m - 2 := min_eq_right (by omega)
    have hsucc : m - 2 + 1 = m - 1 := by omega
    rw [hmin]
    have hne : t₀ + ((m - 2 + 1 : ℕ) : ℝ) * dt ≠ t₀ + ((m - 2 : ℕ) : ℝ) * dt := by
      intro heq
      have hcast : ((m - 2 + 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) :=
        mul_right_cancel₀ hdt.ne' (add_left_cancel heq)
      norm_cast at hcast; omega
    have hnode : t₀ + (i.1 : ℝ) * dt = t₀ + ((m - 2 + 1 : ℕ) : ℝ) * dt := by rw [him, hsucc]
    rw [hnode]; exact piecewiseLinearInterp_right hne _ _

/-- Uniform grid linear interpolation error bound: on a grid of stepsize `dt > 0` with `2 ≤ m`,
if each coordinate $s \mapsto x_j(s)$ is $L$-Lipschitz on $[t_0, t_0 + (m - 1)\Delta t]$, then
for every $s$ in that span, `|x s j - uniformGridInterp x t₀ dt m s j| ≤ L * dt / 2`. -/
theorem abs_sub_uniformGridInterp_le {n m : ℕ} {x : ℝ → Fin n → ℝ} {t₀ dt L s : ℝ}
    (hm : 2 ≤ m) (hdt : 0 < dt) (hs : s ∈ Icc t₀ (t₀ + ((m - 1 : ℕ) : ℝ) * dt)) (j : Fin n)
    (hlip : ∀ u ∈ Icc t₀ (t₀ + ((m - 1 : ℕ) : ℝ) * dt),
      ∀ v ∈ Icc t₀ (t₀ + ((m - 1 : ℕ) : ℝ) * dt), |x u j - x v j| ≤ L * |u - v|) :
    |x s j - uniformGridInterp x t₀ dt m s j| ≤ L * dt / 2 := by
  simp only [uniformGridInterp_def, hm, hdt, and_self, ↓reduceIte]
  have hcell := uniformGrid_cell_mem hm hdt hs
  set k := min (Nat.floor ((s - t₀) / dt)) (m - 2)
  set a := t₀ + (k : ℝ) * dt
  set b := t₀ + ((k + 1 : ℕ) : ℝ) * dt
  have hab_lt : a < b := by simp only [a, b, Nat.cast_add, Nat.cast_one]; linarith
  have hsub : Icc a b ⊆ Icc t₀ (t₀ + ((m - 1 : ℕ) : ℝ) * dt) := fun u hu ↦ by
    refine ⟨?_, ?_⟩
    · have ha0 : t₀ ≤ a := by simp only [a]; linarith [mul_nonneg (Nat.cast_nonneg k) hdt.le]
      exact ha0.trans hu.1
    · have hb_le : b ≤ t₀ + ((m - 1 : ℕ) : ℝ) * dt := by
        simp only [b]
        have hk_cast : ((k + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hcell.2
        linarith [mul_le_mul_of_nonneg_right hk_cast hdt.le]
      exact hu.2.trans hb_le
  have hbound := abs_sub_piecewiseLinearInterp_le hab_lt hcell.1 fun u hu v hv ↦
    hlip u (hsub hu) v (hsub hv)
  have hba : b - a = dt := by simp only [a, b, Nat.cast_add, Nat.cast_one]; ring
  rwa [hba] at hbound

end DelayedSnapshotsAndInterp

/-! ### 6. Section 6 benchmark library and grid structures (`\label{sec:results}`) -/

section Section6Structures

/-- Section 6.1 (line 350): delay logistic degree-2 polynomial library in $(X, X_\tau)$
($n = 1, k = 1, d = 2$) has $\binom{2 \cdot 1 + 2}{2} = 6$ basis columns. -/
theorem sec6_logistic_library_card :
    Fintype.card (PolyExponent ((1 + 1) * 1) 2) = 6 ∧ Nat.choose (2 * 1 + 2) 2 = 6 := by
  rw [card_polyExponent]
  norm_num [Nat.choose]

/-- Section 6.2 & 6.3 (lines 366, 390): degree-2 polynomial library in three augmented
features ($(S, I, I_\tau)$ for SIR, $(X, X_\tau, H_{\tau;\alpha})$ for Mackey-Glass) has
$\binom{3 + 2}{2} = 10$ basis columns. -/
theorem sec6_sir_and_mg_library_card :
    Fintype.card (PolyExponent 3 2) = 10 ∧ Nat.choose (3 + 2) 2 = 10 := by
  rw [card_polyExponent]
  norm_num [Nat.choose]

/-- Section 6.4 (line 420): multiple-delay degree-3 polynomial library in $(X, X_{\tau_1},
X_{\tau_2})$ ($n = 1, k = 2, d = 3$) has $\binom{3 \cdot 1 + 3}{3} = 20$ basis columns. -/
theorem sec6_multiDelay_library_card :
    Fintype.card (PolyExponent ((2 + 1) * 1) 3) = 20 ∧ Nat.choose (3 * 1 + 3) 3 = 20 := by
  rw [card_polyExponent]
  norm_num [Nat.choose]

/-- Exact representation of the delay logistic equation $x'(t) = \rho x(t)(1 - x(t - \tau))$
in the 6-column degree-2 delayed polynomial library
`polyLibraryMatrix 2 (multiDelayAugmentedMatrix (fun s _ ↦ x s) t (fun _ ↦ τ))`. -/
theorem logistic_sindy_exact {m : ℕ} {x : ℝ → ℝ} {t : Fin m → ℝ} {ρ τ : ℝ}
    (hderiv : ∀ i : Fin m, HasDerivAt x (ρ * x (t i) * (1 - x (t i - τ))) (t i)) :
    let Xaug := multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ x s) t (fun (_ : Fin 1) ↦ τ)
    let Θ := polyLibraryMatrix 2 Xaug
    ∃ ξ : EuclideanSpace ℝ (PolyExponent ((1 + 1) * 1) 2),
      WithLp.toLp 2 (Θ *ᵥ ξ.ofLp) =
        WithLp.toLp 2 (fun i ↦ derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t i 0) ∧
      IsMinOn (sindyObjective Θ
        (WithLp.toLp 2 (fun i ↦ derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t i 0)) 0)
        Set.univ ξ := by
  intro Xaug Θ
  let c0 : Fin ((1 + 1) * 1) := finProdFinEquiv (0, 0)
  let c1 : Fin ((1 + 1) * 1) := finProdFinEquiv (Fin.succ 0, 0)
  have hc01 : c0 ≠ c1 := fun h ↦ by
    have hp := congrArg (fun c ↦ (finProdFinEquiv.symm c).1) h
    simp [c0, c1] at hp
  let αX : PolyExponent ((1 + 1) * 1) 2 := ⟨Pi.single c0 1, by simp⟩
  let αXXτ : PolyExponent ((1 + 1) * 1) 2 :=
    ⟨Pi.single c0 1 + Pi.single c1 1, by simp [Finset.sum_add_distrib]⟩
  have hα : αX ≠ αXXτ := fun h ↦ by
    have hpt := congrArg (fun α : PolyExponent ((1 + 1) * 1) 2 ↦ α.1 c1) h
    simp [αX, αXXτ, Pi.single_eq_of_ne hc01.symm] at hpt
  let ξ : EuclideanSpace ℝ (PolyExponent ((1 + 1) * 1) 2) :=
    WithLp.toLp 2 (fun α ↦ if α = αX then ρ else if α = αXXτ then -ρ else 0)
  have hEq : WithLp.toLp 2 (Θ *ᵥ ξ.ofLp) =
      WithLp.toLp 2 (fun i ↦ derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t i 0) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ξ]
    rw [sum_mul_ite_two (Θ i) hα ρ (-ρ)]
    have hX0 := multiDelayAugmentedMatrix_apply_zero (fun s (_ : Fin 1) ↦ x s) t
      (fun (_ : Fin 1) ↦ τ) i 0
    have hX1 := multiDelayAugmentedMatrix_apply_succ (fun s (_ : Fin 1) ↦ x s) t
      (fun (_ : Fin 1) ↦ τ) i 0 0
    rw [snapshotMatrix_apply] at hX0
    rw [delaySnapshotMatrix_apply] at hX1
    have hm1 : Θ i αX = x (t i) := by
      simp only [Θ, polyLibraryMatrix_apply, αX, monomialEval_single, pow_one]; exact hX0
    have hm2 : Θ i αXXτ = x (t i) * x (t i - τ) := by
      simp only [Θ, polyLibraryMatrix_apply, αXXτ, monomialEval_add, monomialEval_single, pow_one]
      rw [show Xaug i c0 = x (t i) from hX0, show Xaug i c1 = x (t i - τ) from hX1]
    rw [hm1, hm2, derivSnapshotMatrix_apply, (hderiv i).deriv]; ring
  exact ⟨ξ, hEq, isMinOn_sindyObjective_zero_of_mulVec_eq hEq⟩

/-- Reduced SIR feature matrix $[S, I, I_\tau] \in \mathbb{R}^{m \times 3}$. -/
def sirFeatureMatrix {m : ℕ} (s i : ℝ → ℝ) (t : Fin m → ℝ) (τ : ℝ) :
    Matrix (Fin m) (Fin 3) ℝ :=
  Matrix.of fun k ↦ ![s (t k), i (t k), i (t k - τ)]

/-- Definitional formula for `sirFeatureMatrix`. -/
lemma sirFeatureMatrix_def {m : ℕ} (s i : ℝ → ℝ) (t : Fin m → ℝ) (τ : ℝ) :
    sirFeatureMatrix s i t τ = Matrix.of fun k ↦ ![s (t k), i (t k), i (t k - τ)] := rfl

@[simp, grind =]
lemma sirFeatureMatrix_row {m : ℕ} (s i : ℝ → ℝ) (t : Fin m → ℝ) (τ : ℝ) (k : Fin m) :
    sirFeatureMatrix s i t τ k = ![s (t k), i (t k), i (t k - τ)] := rfl

/-- Exact representation of the delayed SIR system in the 10-column degree-2 polynomial library
`polyLibraryMatrix 2 (sirFeatureMatrix s i t τ)`. -/
theorem sir_sindy_exact {m : ℕ} {s i : ℝ → ℝ} {t : Fin m → ℝ} {β μ τ : ℝ}
    (hs : ∀ k : Fin m, HasDerivAt s (-β * s (t k) * i (t k)) (t k))
    (hi : ∀ k : Fin m, HasDerivAt i (β * s (t k) * i (t k) - μ * i (t k - τ)) (t k)) :
    let Θ := polyLibraryMatrix 2 (sirFeatureMatrix s i t τ)
    let x : ℝ → Fin 2 → ℝ := fun u ↦ ![s u, i u]
    ∃ Ξ : Matrix (PolyExponent 3 2) (Fin 2) ℝ,
      derivSnapshotMatrix x t = Θ * Ξ := by
  intro Θ x
  let αSI : PolyExponent 3 2 := ⟨![1, 1, 0], by simp [Fin.sum_univ_three]⟩
  let αIτ : PolyExponent 3 2 := ⟨![0, 0, 1], by simp [Fin.sum_univ_three]⟩
  have hα : αSI ≠ αIτ := fun h ↦ by
    have h0 := congrArg (fun α : PolyExponent 3 2 ↦ α.1 0) h
    norm_num [αSI, αIτ] at h0
  let Ξ : Matrix (PolyExponent 3 2) (Fin 2) ℝ := Matrix.of fun α c ↦
    Fin.cases (if α = αSI then -β else 0)
      (fun _ ↦ if α = αSI then β else if α = αIτ then -μ else 0) c
  refine ⟨Ξ, ?_⟩
  ext k c
  simp only [derivSnapshotMatrix_apply, Matrix.mul_apply]
  have hSI : Θ k αSI = s (t k) * i (t k) := by
    simp [Θ, polyLibraryMatrix_apply, αSI, monomialEval_def, Fin.prod_univ_three]
  have hIτ : Θ k αIτ = i (t k - τ) := by
    simp [Θ, polyLibraryMatrix_apply, αIτ, monomialEval_def, Fin.prod_univ_three]
  fin_cases c
  · have hcol0 : ∀ α : PolyExponent 3 2, Ξ α 0 = if α = αSI then -β else 0 := fun _ ↦ rfl
    change deriv (fun u ↦ x u 0) (t k) = ∑ j : PolyExponent 3 2, Θ k j * Ξ j 0
    simp_rw [hcol0]
    rw [sum_mul_ite_one (Θ k) αSI (-β), hSI]
    have hd : deriv (fun u ↦ x u 0) (t k) = deriv s (t k) := rfl
    rw [hd, (hs k).deriv]
    ring
  · change deriv (fun u ↦ x u 1) (t k) = ∑ j : PolyExponent 3 2, Θ k j * Ξ j 1
    have hcol1 : ∀ α : PolyExponent 3 2,
        Ξ α 1 = if α = αSI then β else if α = αIτ then -μ else 0 := fun _ ↦ rfl
    simp_rw [hcol1]
    rw [sum_mul_ite_two (Θ k) hα β (-μ), hSI, hIτ]
    have hd : deriv (fun u ↦ x u 1) (t k) = deriv i (t k) := rfl
    rw [hd, (hi k).deriv]
    ring

/-- Physics-informed Mackey-Glass feature matrix $[X, X_\tau, H_{\tau;\alpha}] \in
\mathbb{R}^{m \times 3}$, where $H_{\tau;\alpha}(t_k) = (1 + x(t_k - \tau)^\alpha)^{-1}$. -/
noncomputable def mackeyGlassFeatureMatrix {m : ℕ} (x : ℝ → ℝ) (α : ℕ) (t : Fin m → ℝ)
    (τ : ℝ) : Matrix (Fin m) (Fin 3) ℝ :=
  Matrix.of fun k ↦ ![x (t k), x (t k - τ), (1 + x (t k - τ) ^ α)⁻¹]

/-- Definitional formula for `mackeyGlassFeatureMatrix`. -/
lemma mackeyGlassFeatureMatrix_def {m : ℕ} (x : ℝ → ℝ) (α : ℕ) (t : Fin m → ℝ) (τ : ℝ) :
    mackeyGlassFeatureMatrix x α t τ =
      Matrix.of fun k ↦ ![x (t k), x (t k - τ), (1 + x (t k - τ) ^ α)⁻¹] := rfl

@[simp, grind =]
lemma mackeyGlassFeatureMatrix_row {m : ℕ} (x : ℝ → ℝ) (α : ℕ) (t : Fin m → ℝ) (τ : ℝ)
    (k : Fin m) :
    mackeyGlassFeatureMatrix x α t τ k =
      ![x (t k), x (t k - τ), (1 + x (t k - τ) ^ α)⁻¹] := rfl

/-- Exact representation of the Mackey-Glass equation in the 10-column degree-2 physics-informed
library `polyLibraryMatrix 2 (mackeyGlassFeatureMatrix x α t τ)`. -/
theorem mackeyGlass_sindy_exact {m α : ℕ} {x : ℝ → ℝ} {t : Fin m → ℝ} {β γ τ : ℝ}
    (hderiv : ∀ k : Fin m,
      HasDerivAt x (β * (x (t k - τ) / (1 + x (t k - τ) ^ α)) - γ * x (t k)) (t k)) :
    let Θ := polyLibraryMatrix 2 (mackeyGlassFeatureMatrix x α t τ)
    ∃ ξ : EuclideanSpace ℝ (PolyExponent 3 2),
      WithLp.toLp 2 (Θ *ᵥ ξ.ofLp) =
        WithLp.toLp 2 (fun k ↦ derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t k 0) := by
  intro Θ
  let eX : PolyExponent 3 2 := ⟨![1, 0, 0], by simp [Fin.sum_univ_three]⟩
  let eXH : PolyExponent 3 2 := ⟨![0, 1, 1], by simp [Fin.sum_univ_three]⟩
  have hne : eX ≠ eXH := fun h ↦ by
    have h0 := congrArg (fun e : PolyExponent 3 2 ↦ e.1 0) h
    norm_num [eX, eXH] at h0
  let ξ : EuclideanSpace ℝ (PolyExponent 3 2) :=
    WithLp.toLp 2 (fun e ↦ if e = eX then -γ else if e = eXH then β else 0)
  refine ⟨ξ, ?_⟩
  ext k
  simp only [Matrix.mulVec, dotProduct, ξ]
  rw [sum_mul_ite_two (Θ k) hne (-γ) β]
  have h1 : Θ k eX = x (t k) := by
    simp [Θ, polyLibraryMatrix_apply, eX, monomialEval_def, Fin.prod_univ_three]
  have h2 : Θ k eXH = x (t k - τ) * (1 + x (t k - τ) ^ α)⁻¹ := by
    simp [Θ, polyLibraryMatrix_apply, eXH, monomialEval_def, Fin.prod_univ_three]
  rw [h1, h2, derivSnapshotMatrix_apply, (hderiv k).deriv, div_eq_mul_inv]
  ring

/-- Exact representation of the two-delay equation
$x'(t) = a x(t - \tau_1)^2 + b x(t - \tau_2)^3$ in the 20-column degree-3 delayed polynomial
library. -/
theorem multiDelay_sindy_exact {m : ℕ} {x : ℝ → ℝ} {t : Fin m → ℝ} {a b τ₁ τ₂ : ℝ}
    (hderiv : ∀ k : Fin m, HasDerivAt x (a * x (t k - τ₁) ^ 2 + b * x (t k - τ₂) ^ 3) (t k)) :
    let Xaug := multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ x s) t ![τ₁, τ₂]
    let Θ := polyLibraryMatrix 3 Xaug
    ∃ ξ : EuclideanSpace ℝ (PolyExponent ((2 + 1) * 1) 3),
      WithLp.toLp 2 (Θ *ᵥ ξ.ofLp) =
        WithLp.toLp 2 (fun k ↦ derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t k 0) := by
  intro Xaug Θ
  let c1 : Fin ((2 + 1) * 1) := finProdFinEquiv (1, 0)
  let c2 : Fin ((2 + 1) * 1) := finProdFinEquiv (2, 0)
  have hc12 : c1 ≠ c2 := fun h ↦ by
    have hp := congrArg (fun c ↦ (finProdFinEquiv.symm c).1) h
    simp [c1, c2] at hp
  let α1 : PolyExponent ((2 + 1) * 1) 3 := ⟨Pi.single c1 2, by simp⟩
  let α2 : PolyExponent ((2 + 1) * 1) 3 := ⟨Pi.single c2 3, by simp⟩
  have hα : α1 ≠ α2 := fun h ↦ by
    have hpt := congrArg (fun α : PolyExponent ((2 + 1) * 1) 3 ↦ α.1 c2) h
    simp [α1, α2, Pi.single_eq_of_ne hc12.symm] at hpt
  let ξ : EuclideanSpace ℝ (PolyExponent ((2 + 1) * 1) 3) :=
    WithLp.toLp 2 (fun α ↦ if α = α1 then a else if α = α2 then b else 0)
  refine ⟨ξ, ?_⟩
  ext k
  simp only [Matrix.mulVec, dotProduct, ξ]
  rw [sum_mul_ite_two (Θ k) hα a b]
  have hm1 : Θ k α1 = x (t k - τ₁) ^ 2 := by
    simp only [Θ, polyLibraryMatrix_apply, α1, monomialEval_single]
    rw [show Xaug k c1 = x (t k - τ₁) by
      simpa [Xaug, c1] using multiDelayAugmentedMatrix_apply_succ (fun s (_ : Fin 1) ↦ x s) t
        ![τ₁, τ₂] k 0 0]
  have hm2 : Θ k α2 = x (t k - τ₂) ^ 3 := by
    simp only [Θ, polyLibraryMatrix_apply, α2, monomialEval_single]
    rw [show Xaug k c2 = x (t k - τ₂) by
      simpa [Xaug, c2] using multiDelayAugmentedMatrix_apply_succ (fun s (_ : Fin 1) ↦ x s) t
        ![τ₁, τ₂] k 1 0]
  rw [hm1, hm2, derivSnapshotMatrix_apply, (hderiv k).deriv]
  ring

/-- Cardinality of the ordered delay-pair grid `{p : Fin r × Fin r // p.2 < p.1}` enforcing
`τ₁ > τ₂` in Section 6.4 (line 424):
`Fintype.card {p : Fin r × Fin r // p.2 < p.1} = r.choose 2`. -/
theorem card_orderedDelayPair (r : ℕ) :
    Fintype.card {p : Fin r × Fin r // p.2 < p.1} = Nat.choose r 2 := by
  induction r with
  | zero =>
      have : IsEmpty {p : Fin 0 × Fin 0 // p.2 < p.1} := ⟨fun p ↦ p.1.1.elim0⟩
      simp
  | succ r ih =>
      let e : {p : Fin (r + 1) × Fin (r + 1) // p.2 < p.1} ≃
          Fin r ⊕ {p : Fin r × Fin r // p.2 < p.1} :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
            if h : i.1 = r then
              Sum.inl ⟨j.1, by have : j.1 < i.1 := hij; omega⟩
            else
              Sum.inr ⟨⟨⟨i.1, by omega⟩, ⟨j.1, by have : j.1 < i.1 := hij; omega⟩⟩, hij⟩
          invFun := Sum.elim
            (fun j ↦ ⟨⟨Fin.last r, j.castSucc⟩, j.isLt⟩)
            (fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨⟨i.castSucc, j.castSucc⟩, Fin.castSucc_lt_castSucc_iff.mpr hij⟩)
          left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
            by_cases h : i.1 = r
            · simp only [h, ↓reduceDIte, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq]
              exact ⟨Fin.ext h.symm, rfl⟩
            · simp [h]
          right_inv := fun x ↦ by
            rcases x with j | ⟨⟨i, j⟩, hij⟩
            · simp [Fin.last]
            · simp [i.isLt.ne] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih, Nat.choose_succ_succ',
        Nat.choose_one_right, add_comm]

/-- Section 6.4 (line 424) exact ordered delay-pair candidate counts for grid sizes
$19$, $41$, and $61$: $171$, $820$, and $1\,830$. -/
theorem sec6_orderedDelayPair_counts :
    Fintype.card {p : Fin 19 × Fin 19 // p.2 < p.1} = 171 ∧
      Fintype.card {p : Fin 41 × Fin 41 // p.2 < p.1} = 820 ∧
      Fintype.card {p : Fin 61 × Fin 61 // p.2 < p.1} = 1830 := by
  simp only [card_orderedDelayPair]; norm_num [Nat.choose]

/-- Section 6 uniform grid exact shifts (`dt = 0.01`): delays `τ = 1`, `τ = 2`, and `τ = 0.5`
correspond to integer shifts `r = 100`, `r = 200`, and `r = 50` on `uniformGrid 0 0.01 m`. -/
theorem sec6_uniformGrid_exact_shifts {m n : ℕ} (x : ℝ → Fin n → ℝ) (j : Fin n) :
    (∀ i : Fin m, 100 ≤ i.1 →
      delaySnapshotMatrix x (uniformGrid 0 0.01 m) 1 i j =
        snapshotMatrix x (uniformGrid 0 0.01 m) ⟨i.1 - 100, by omega⟩ j) ∧
    (∀ i : Fin m, 200 ≤ i.1 →
      delaySnapshotMatrix x (uniformGrid 0 0.01 m) 2 i j =
        snapshotMatrix x (uniformGrid 0 0.01 m) ⟨i.1 - 200, by omega⟩ j) ∧
    (∀ i : Fin m, 50 ≤ i.1 →
      delaySnapshotMatrix x (uniformGrid 0 0.01 m) 0.5 i j =
        snapshotMatrix x (uniformGrid 0 0.01 m) ⟨i.1 - 50, by omega⟩ j) :=
  ⟨fun _ hi ↦ delaySnapshotMatrix_uniformGrid_shift x _ (uniformGrid_apply 0 0.01 m)
      (by norm_num) hi j,
   fun _ hi ↦ delaySnapshotMatrix_uniformGrid_shift x _ (uniformGrid_apply 0 0.01 m)
      (by norm_num) hi j,
   fun _ hi ↦ delaySnapshotMatrix_uniformGrid_shift x _ (uniformGrid_apply 0 0.01 m)
      (by norm_num) hi j⟩

end Section6Structures

end Papers.arxiv_2407_19640
