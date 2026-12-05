module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, Maria
   Prandini, "Finite sample learning of moving targets", arXiv:2408.04406,
   https://arxiv.org/abs/2408.04406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2408_04406.Defs

/-!
# Mixed-Integer Linear Program for Minimal-Disagreement Polytope Hypotheses

Formalization of Section 4 of `arXiv:2408.04406` (`4-HypothesisComputation.tex`):

- **Convex polytope representation** (`convexPolytope`, `polytopeHypothesis`,
  `polytopeConceptClass`): closed half-space intersection
  $B_{h_m}(A, b) = \{x \in \mathbb{R}^n : \langle a_j, x \rangle + b_j \le 0,\ \forall j\}$ and
  its binary indicator hypothesis $h_m(x) = \mathbf{1}_{B_{h_m}(A, b)}(x)$.
- **Compact parameter boxes and Big-$M$ bounds** (`IsZeroInteriorCompact`,
  `exists_strict_bigM_smallM`): strict positivity $M_j > 0$ and strict negativity $m_j < 0$
  whenever $C_j \subset \mathbb{R}^n \times \mathbb{R}$ is compact with $0 \in \mathrm{int}(C_j)$
  and $X \subseteq \mathbb{R}^n$ is nonempty.
- **Exact facet and Big-$M$ equivalences** (`mem_convexPolytope_iff`,
  `notMem_convexPolytope_iff_exists_binary`): equivalence between $x_i \notin B_{h_m}(A, b)$ and
  binary facet-violation variables $z_{ij} \in \{0, 1\}$ with $\sum_j z_{ij} \le n_f - 1$.
- **Strict-inequality discrepancy counterexample and MILP exactness** (`StrictMILPFeasible`,
  `strict_milp_suboptimal_counterexample`, `MILPFeasible`, `milp_objective_ge_disagreementCount`,
  `exists_milpFeasible_eq_disagreementCount`, `milp_minimizer_mem_minDisagreementSet`):
  counterexample showing that strict $< 0$ in the $I_0$ violation constraint forces $v_i = 1$ for
  all $i \in I_0$, and proof that relaxing $< 0$ to $\le 0$ (matching the $\varrho = 0$ tolerance
  formulation) makes every optimal MILP solution belong to `minDisagreementSet`.
- **Tolerance-parameterized $\varrho$-MILP** (`TolMILPFeasible`,
  `tolMilp_objective_ge_disagreementCount`): upper-bound guarantee on total disagreements for any
  numerical solver tolerance $\varrho \ge 0$.

## Main declarations

- `Papers.arxiv_2408_04406.convexPolytope`, `Papers.arxiv_2408_04406.polytopeHypothesis`,
  `Papers.arxiv_2408_04406.polytopeConceptClass`
- `Papers.arxiv_2408_04406.mem_convexPolytope_iff`,
  `Papers.arxiv_2408_04406.notMem_convexPolytope_iff_exists_binary`
- `Papers.arxiv_2408_04406.StrictMILPFeasible`,
  `Papers.arxiv_2408_04406.strict_milp_suboptimal_counterexample`
- `Papers.arxiv_2408_04406.MILPFeasible`,
  `Papers.arxiv_2408_04406.milp_objective_ge_disagreementCount`,
  `Papers.arxiv_2408_04406.exists_milpFeasible_eq_disagreementCount`,
  `Papers.arxiv_2408_04406.milp_minimizer_mem_minDisagreementSet`
- `Papers.arxiv_2408_04406.TolMILPFeasible`,
  `Papers.arxiv_2408_04406.tolMilp_objective_ge_disagreementCount`

## Source correspondence

Corresponds to `4-HypothesisComputation.tex` (`arXiv:2408.04406`):
- `\label{eqn:label_fcn}`, `\label{eqn:h_m}`: `convexPolytope`, `polytopeHypothesis`,
  `polytopeConceptClass`.
- `\label{eqn:label1}`: `mem_convexPolytope_iff`.
- `\label{eqn:label0}`: `notMem_convexPolytope_iff_exists_binary`.
- `\label{eqn:cases_dis}`, `\label{eqn:minDissagreement2}`–`\label{eqn:con0}`: `StrictMILPFeasible`,
  `MILPFeasible`, `milp_objective_ge_disagreementCount`, `exists_milpFeasible_eq_disagreementCount`,
  `milp_minimizer_mem_minDisagreementSet`.
- Remark 4 ($\varrho$-tolerance MILP): `TolMILPFeasible`, `tolMilp_objective_ge_disagreementCount`.

## Formalization Notes

In `4-HypothesisComputation.tex` (`\eqref{eqn:cases_dis}` and
`\eqref{eqn:con0}`), the constraint for negative-label indices $i \in I_0$ is written with a
strict inequality $\sum_{j=1}^{n_f} s_{ij} + v_i \sum_{j=1}^{n_f} m_j < 0$. When $s_{ij} = 0$
and $v_i = 0$ (agreement with a negative label), the left-hand side equals $0 \not< 0$, so every
feasible solution is forced to set $v_i = 1$ for all $i \in I_0$. Replacing $< 0$ with $\le 0$
(matching Remark 4 at $\varrho = 0$) restores exact MILP equivalence. See
`README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators RealInnerProductSpace symmDiff

namespace Papers.arxiv_2408_04406

/-! ### 1. Convex Polytope Parameterization and Facet Membership -/

section PolytopeRepresentation

variable {n nf : ℕ}

/-- Convex polytope $B_{h_m}(A, b) = \{x \in \mathbb{R}^n : \forall j,\ \langle a_j, x \rangle +
b_j \le 0\}$ parameterized by facet normals $A : \mathrm{Fin}\,n_f \to \mathbb{R}^n$ and offsets
$b : \mathrm{Fin}\,n_f \to \mathbb{R}$. -/
def convexPolytope (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin nf, inner ℝ (A j) x + b j ≤ 0}

/-- Definitional expansion of `convexPolytope`. -/
lemma convexPolytope_def (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ) :
    convexPolytope A b = {x | ∀ j : Fin nf, inner ℝ (A j) x + b j ≤ 0} := rfl

/-- Facet inequality characterization of membership in `convexPolytope A b`. -/
@[simp, grind =]
theorem mem_convexPolytope_iff {A : Fin nf → EuclideanSpace ℝ (Fin n)} {b : Fin nf → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ convexPolytope A b ↔ ∀ j : Fin nf, inner ℝ (A j) x + b j ≤ 0 := Iff.rfl

/-- `convexPolytope A b` is convex as an intersection of closed half-spaces. -/
theorem convex_convexPolytope (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ) :
    Convex ℝ (convexPolytope A b) := by
  intro x hx y hy u v hu hv huv j
  have hlin : inner ℝ (A j) (u • x + v • y) + b j =
      u * (inner ℝ (A j) x + b j) + v * (inner ℝ (A j) y + b j) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc u * inner ℝ (A j) x + v * inner ℝ (A j) y + b j
        = u * inner ℝ (A j) x + v * inner ℝ (A j) y + (u + v) * b j := by rw [huv, one_mul]
      _ = u * (inner ℝ (A j) x + b j) + v * (inner ℝ (A j) y + b j) := by ring
  rw [hlin]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu (hx j))
    (mul_nonpos_of_nonneg_of_nonpos hv (hy j))

/-- `convexPolytope A b` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_convexPolytope (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ) :
    IsClosed (convexPolytope A b) := by
  have heq : convexPolytope A b =
      ⋂ j : Fin nf, {x : EuclideanSpace ℝ (Fin n) | inner ℝ (A j) x + b j ≤ 0} := by
    ext x; simp
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  exact ((continuous_const.inner continuous_id).add continuous_const)

/-- Binary indicator hypothesis $h_m(x) = \mathbf{1}_{B_{h_m}(A, b)}(x)$ associated with
polytope parameters `(A, b)`. -/
def polytopeHypothesis (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  indicatorOfSupport (convexPolytope A b)

/-- Concept class of all convex polytopes `convexPolytope A b` whose facet parameters `(A j, b j)`
lie in prescribed sets `C j`. -/
def polytopeConceptClass (C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {B | ∃ (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ),
    (∀ j, (A j, b j) ∈ C j) ∧ convexPolytope A b = B}

/-- A compact parameter set `C ⊂ ℝⁿ × ℝ` containing the origin `(0, 0)` in its interior. -/
def IsZeroInteriorCompact (C : Set (EuclideanSpace ℝ (Fin n) × ℝ)) : Prop :=
  IsCompact C ∧ (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ interior C

/-- On any bounded domain `X` and compact parameter set `C` containing `0` in its interior,
there exist strict Big-$M$ and small-$m$ constants $m < 0 < M$ bracketing
$\langle a, x \rangle + b$ strictly below and weakly above for all $x \in X$ and $(a, b) \in C$. -/
theorem exists_strict_bigM_smallM {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_bdd : Bornology.IsBounded X) {C : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hC : IsZeroInteriorCompact C) :
    ∃ mVal MVal : ℝ, mVal < 0 ∧ 0 < MVal ∧
      ∀ x ∈ X, ∀ p ∈ C, mVal < inner ℝ p.1 x + p.2 ∧ inner ℝ p.1 x + p.2 ≤ MVal := by
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hC.2
  have hnorm_half : ‖((0 : EuclideanSpace ℝ (Fin n)), r / 2)‖ < r := by
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos (half_pos hr0),
      max_eq_right (half_pos hr0).le]
    exact half_lt_self hr0
  have _hpos_mem : ((0 : EuclideanSpace ℝ (Fin n)), r / 2) ∈ C :=
    interior_subset (hr_sub (by rwa [Metric.mem_ball, dist_zero_right]))
  obtain ⟨RX, hRX⟩ := hX_bdd.subset_closedBall 0
  obtain ⟨RC, hRC⟩ := hC.1.isBounded.subset_closedBall 0
  let MVal : ℝ := max RX 0 * max RC 0 + max RC 0 + 1
  let mVal : ℝ := -MVal
  have hM_pos : 0 < MVal := by
    have : 0 ≤ max RX 0 * max RC 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    have : 0 ≤ max RC 0 := le_max_right _ _
    dsimp [MVal]; linarith
  refine ⟨mVal, MVal, neg_lt_zero.mpr hM_pos, hM_pos, fun x hx p hp ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ max RX 0 :=
    (mem_closedBall_zero_iff.mp (hRX hx)).trans (le_max_left _ _)
  have hp_norm : ‖p‖ ≤ max RC 0 :=
    (mem_closedBall_zero_iff.mp (hRC hp)).trans (le_max_left _ _)
  have hp1_norm : ‖p.1‖ ≤ max RC 0 := (norm_fst_le p).trans hp_norm
  have hp2_norm : |p.2| ≤ max RC 0 := (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans hp_norm
  have hcs : |inner ℝ p.1 x| ≤ max RC 0 * max RX 0 :=
    (abs_real_inner_le_norm p.1 x).trans
      (mul_le_mul hp1_norm hx_norm (norm_nonneg x) (le_max_right _ _))
  have habs : |inner ℝ p.1 x + p.2| ≤ max RX 0 * max RC 0 + max RC 0 := by
    calc |inner ℝ p.1 x + p.2| ≤ |inner ℝ p.1 x| + |p.2| := abs_add_le _ _
      _ ≤ max RC 0 * max RX 0 + max RC 0 := add_le_add hcs hp2_norm
      _ = max RX 0 * max RC 0 + max RC 0 := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by dsimp [mVal, MVal]; linarith, by dsimp [MVal]; linarith⟩

end PolytopeRepresentation

/-! ### 2. Mixed-Integer Big-M Characterization of Polytope Non-Membership -/

section BigMCharacterization

variable {n nf : ℕ}

/-- Mixed-integer Big-$M$ equivalence for polytope exclusion (`arXiv:2408.04406`, Eq. (22)):
under strict lower bounds $m_j < \langle a_j, x \rangle + b_j$ and upper bounds
$\langle a_j, x \rangle + b_j \le M_j$, $x \notin B_{h_m}(A, b)$ holds if and only if there exist
binary variables $z \in \{0, 1\}^{n_f}$ with $\sum_j z_j \le n_f - 1$,
$\langle a_j, x \rangle + b_j \le M_j(1 - z_j)$, and $m_j z_j < \langle a_j, x \rangle + b_j$. -/
theorem notMem_convexPolytope_iff_exists_binary
    {A : Fin nf → EuclideanSpace ℝ (Fin n)} {b : Fin nf → ℝ}
    {mVec MVec : Fin nf → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hbdd : ∀ j : Fin nf, mVec j < inner ℝ (A j) x + b j ∧ inner ℝ (A j) x + b j ≤ MVec j) :
    x ∉ convexPolytope A b ↔
      ∃ z : Fin nf → ℝ,
        (∀ j, Optimization.IsBinary (z j)) ∧
        (∀ j, inner ℝ (A j) x + b j ≤ MVec j * (1 - z j)) ∧
        (∀ j, mVec j * z j < inner ℝ (A j) x + b j) ∧
        (∑ j : Fin nf, z j ≤ (nf : ℝ) - 1) := by
  classical
  constructor
  · intro hx
    rw [mem_convexPolytope_iff, not_forall] at hx
    obtain ⟨j₀, hj₀⟩ := hx
    push Not at hj₀
    let z : Fin nf → ℝ := fun j ↦ if inner ℝ (A j) x + b j ≤ 0 then 1 else 0
    refine ⟨z, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · dsimp [z]; split_ifs
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
    · dsimp [z]; split_ifs with hle
      · simpa using hle
      · simpa using (hbdd j).2
    · dsimp [z]; split_ifs with hle
      · simpa using (hbdd j).1
      · push Not at hle; simpa using hle
    · have hle_one : ∀ j : Fin nf, z j ≤ 1 := fun j ↦ by
        dsimp [z]; split_ifs <;> norm_num
      have hj₀_zero : z j₀ = 0 := by
        dsimp [z]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj₀)
      have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, z j ≤ ((nf - 1 : ℕ) : ℝ) := by
        calc ∑ j ∈ Finset.univ.erase j₀, z j
            ≤ ∑ _ ∈ Finset.univ.erase j₀, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hle_one j
          _ = ((Finset.univ.erase j₀).card : ℝ) := by simp
          _ = ((nf - 1 : ℕ) : ℝ) := by simp
      have hnf_pos : 1 ≤ nf := Nat.succ_le_of_lt (Fin.pos j₀)
      calc ∑ j : Fin nf, z j
          = z j₀ + ∑ j ∈ Finset.univ.erase j₀, z j :=
            (Finset.add_sum_erase Finset.univ z (Finset.mem_univ j₀)).symm
        _ ≤ 0 + ((nf - 1 : ℕ) : ℝ) := add_le_add (le_of_eq hj₀_zero) hsum_erase
        _ = (nf : ℝ) - 1 := by rw [zero_add, Nat.cast_sub hnf_pos, Nat.cast_one]
  · rintro ⟨z, hz_bin, _, hz_gt, hz_sum⟩ hx_in
    have hnot_all_one : ¬ ∀ j : Fin nf, z j = 1 := by
      intro hall
      have hsum_eq : ∑ j : Fin nf, z j = (nf : ℝ) := by
        simp [hall]
      linarith
    rw [not_forall] at hnot_all_one
    obtain ⟨j₀, hj₀_ne⟩ := hnot_all_one
    have hj₀_zero : z j₀ = 0 := (hz_bin j₀).eq_zero_of_ne_one hj₀_ne
    have hgt := hz_gt j₀
    rw [hj₀_zero, mul_zero] at hgt
    exact not_le.mpr hgt (hx_in j₀)

end BigMCharacterization

/-! ### 3. Discrepancy in Strict-Inequality I₀ Constraint and Repaired Exact MILP -/

section MILPFormulation

variable {n nf m : ℕ}

/-- Disagreement count $\sum_{i=1}^m |\mathbf{1}_{f_i}(x_i) - \mathbf{1}_{B_{h_m}(A, b)}(x_i)|$
of a polytope parameterization `(A, b)` on a labeled $m$-sample. -/
def polytopeDisagreementCount (fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ) : ℝ :=
  ∑ i : Fin m,
    |indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport (convexPolytope A b) (x i)|

/-- Bridge between `polytopeDisagreementCount` and `sampleDisagreement`. -/
lemma sampleDisagreement_convexPolytope_eq (fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ) :
    sampleDisagreement fSeq (convexPolytope A b) x =
      ((m : ℝ)⁻¹) * polytopeDisagreementCount fSeq x A b := rfl

/-- Feasibility predicate for the MILP written with strict `< 0` in the $I_0$ violation
constraint (`arXiv:2408.04406`, Eqs. (27)–(28)). -/
def StrictMILPFeasible (C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (mVec MVec : Fin nf → ℝ) (fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ)
    (z : Fin m → Fin nf → ℝ) (s : Fin m → Fin nf → ℝ) (v : Fin m → ℝ) : Prop :=
  (∀ j, (A j, b j) ∈ C j) ∧
  (∀ i j, 0 ≤ s i j) ∧
  (∀ i j, Optimization.IsBinary (z i j)) ∧
  (∀ i, Optimization.IsBinary (v i)) ∧
  (∀ i, x i ∈ fSeq i →
    (∀ j, inner ℝ (A j) (x i) + b j ≤ s i j) ∧
    ∑ j : Fin nf, s i j - v i * ∑ j : Fin nf, MVec j ≤ 0) ∧
  (∀ i, x i ∉ fSeq i →
    (∀ j, inner ℝ (A j) (x i) + b j ≤ MVec j * (1 - z i j)) ∧
    (∀ j, mVec j * z i j - s i j < inner ℝ (A j) (x i) + b j) ∧
    (∑ j : Fin nf, z i j ≤ (nf : ℝ) - 1) ∧
    (∑ j : Fin nf, s i j + v i * ∑ j : Fin nf, mVec j < 0))

/-- Any feasible point of `StrictMILPFeasible` must set `v i = 1` for every negative-label
sample `x i ∉ fSeq i` (`i ∈ I₀`), because `v i = 0` gives `∑ j, s i j ≥ 0`, violating `< 0`. -/
theorem strict_milp_forces_violation_on_zero_labels
    {C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {mVec MVec : Fin nf → ℝ} {fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {A : Fin nf → EuclideanSpace ℝ (Fin n)} {b : Fin nf → ℝ}
    {z : Fin m → Fin nf → ℝ} {s : Fin m → Fin nf → ℝ} {v : Fin m → ℝ}
    (hfeas : StrictMILPFeasible C mVec MVec fSeq x A b z s v)
    {i : Fin m} (hi0 : x i ∉ fSeq i) :
    v i = 1 := by
  rcases hfeas with ⟨_, hs_nn, _, hv_bin, _, hI0⟩
  rcases hv_bin i with hv0 | hv1
  · exfalso
    have hlt := (hI0 i hi0).2.2.2
    rw [hv0, zero_mul, add_zero] at hlt
    exact not_lt.mpr (Finset.sum_nonneg fun j _ ↦ hs_nn i j) hlt
  · exact hv1

/-- Concrete counterexample on `ℝ¹` (`nf = 1`, `m = 1`) showing that `StrictMILPFeasible` has
objective `∑ i, v i ≥ 1` on a negative-label point even though a zero-disagreement convex polytope
exists in the parameter box. -/
theorem strict_milp_suboptimal_counterexample :
    let C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1) × ℝ) := fun _ ↦ Metric.closedBall 0 1
    let mVec : Fin 1 → ℝ := fun _ ↦ -2
    let MVec : Fin 1 → ℝ := fun _ ↦ 2
    let fSeq : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ∅
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (∀ j, IsZeroInteriorCompact (C j)) ∧
    (∃ A b, (∀ j, (A j, b j) ∈ C j) ∧ polytopeDisagreementCount fSeq x A b = 0) ∧
    (∀ A b z s v, StrictMILPFeasible C mVec MVec fSeq x A b z s v → 1 ≤ ∑ i : Fin 1, v i) := by
  dsimp only
  refine ⟨fun _ ↦ ⟨isCompact_closedBall 0 1, ?_⟩, ?_, ?_⟩
  · rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 1) × ℝ) one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  · refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      simp
    · simp [polytopeDisagreementCount, convexPolytope]
  · intro A b z s v hfeas
    have hv := strict_milp_forces_violation_on_zero_labels hfeas (i := 0) (by simp)
    simp [hv]

/-- Repaired feasibility predicate for the minimal-disagreement MILP (`arXiv:2408.04406`,
Eq. (28) with `≤ 0` in the $I_0$ violation bound, matching Remark 4 at tolerance $\varrho = 0$). -/
def MILPFeasible (C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (mVec MVec : Fin nf → ℝ) (fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ)
    (z : Fin m → Fin nf → ℝ) (s : Fin m → Fin nf → ℝ) (v : Fin m → ℝ) : Prop :=
  (∀ j, (A j, b j) ∈ C j) ∧
  (∀ i j, 0 ≤ s i j) ∧
  (∀ i j, Optimization.IsBinary (z i j)) ∧
  (∀ i, Optimization.IsBinary (v i)) ∧
  (∀ i, x i ∈ fSeq i →
    (∀ j, inner ℝ (A j) (x i) + b j ≤ s i j) ∧
    ∑ j : Fin nf, s i j - v i * ∑ j : Fin nf, MVec j ≤ 0) ∧
  (∀ i, x i ∉ fSeq i →
    (∀ j, inner ℝ (A j) (x i) + b j ≤ MVec j * (1 - z i j)) ∧
    (∀ j, mVec j * z i j - s i j < inner ℝ (A j) (x i) + b j) ∧
    (∑ j : Fin nf, z i j ≤ (nf : ℝ) - 1) ∧
    (∑ j : Fin nf, s i j + v i * ∑ j : Fin nf, mVec j ≤ 0))

/-- Soundness of the repaired MILP: for every `MILPFeasible` solution, the binary violation sum
$\sum_{i=1}^m v_i$ upper-bounds the true empirical disagreement count
$\sum_{i=1}^m |\mathbf{1}_{f_i}(x_i) - \mathbf{1}_{B_{h_m}(A, b)}(x_i)|$. -/
theorem milp_objective_ge_disagreementCount
    {C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {mVec MVec : Fin nf → ℝ} {fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {A : Fin nf → EuclideanSpace ℝ (Fin n)} {b : Fin nf → ℝ}
    {z : Fin m → Fin nf → ℝ} {s : Fin m → Fin nf → ℝ} {v : Fin m → ℝ}
    (hbdd : ∀ i j, mVec j < inner ℝ (A j) (x i) + b j ∧ inner ℝ (A j) (x i) + b j ≤ MVec j)
    (hfeas : MILPFeasible C mVec MVec fSeq x A b z s v) :
    polytopeDisagreementCount fSeq x A b ≤ ∑ i : Fin m, v i := by
  rcases hfeas with ⟨_, hs_nn, hz_bin, hv_bin, hI1, hI0⟩
  rw [polytopeDisagreementCount]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hf : x i ∈ fSeq i
  · rcases hv_bin i with hv0 | hv1
    · have hsum_le : ∑ j : Fin nf, s i j ≤ 0 := by
        have h := (hI1 i hf).2
        rw [hv0, zero_mul, sub_zero] at h
        exact h
      have hs_zero : ∀ j : Fin nf, s i j = 0 := fun j ↦
        le_antisymm ((Finset.single_le_sum (fun k _ ↦ hs_nn i k) (Finset.mem_univ j)).trans hsum_le)
          (hs_nn i j)
      have hx_in : x i ∈ convexPolytope A b := fun j ↦ by
        have h := (hI1 i hf).1 j
        rwa [hs_zero j] at h
      simp [hf, hx_in, hv0]
    · rw [hv1, abs_indicatorOfSupport_sub_eq]
      rcases indicatorOfSupport_zero_or_one (fSeq i ∆ convexPolytope A b) (x i) with h0 | h1 <;>
        linarith
  · rcases hv_bin i with hv0 | hv1
    · have hsum_le : ∑ j : Fin nf, s i j ≤ 0 := by
        have h := (hI0 i hf).2.2.2
        rw [hv0, zero_mul, add_zero] at h
        exact h
      have hs_zero : ∀ j : Fin nf, s i j = 0 := fun j ↦
        le_antisymm ((Finset.single_le_sum (fun k _ ↦ hs_nn i k) (Finset.mem_univ j)).trans hsum_le)
          (hs_nn i j)
      obtain ⟨hc1, hc2, hc3, _⟩ := hI0 i hf
      have hc2' : ∀ j : Fin nf, mVec j * z i j < inner ℝ (A j) (x i) + b j := fun j ↦ by
        have h := hc2 j
        rwa [hs_zero j, sub_zero] at h
      have hx_notMem : x i ∉ convexPolytope A b :=
        (notMem_convexPolytope_iff_exists_binary (hbdd i)).mpr ⟨z i, hz_bin i, hc1, hc2', hc3⟩
      simp [hf, hx_notMem, hv0]
    · rw [hv1, abs_indicatorOfSupport_sub_eq]
      rcases indicatorOfSupport_zero_or_one (fSeq i ∆ convexPolytope A b) (x i) with h0 | h1 <;>
        linarith

/-- Completeness / exact realization of the repaired MILP: for every polytope `(A, b)` in the
parameter box (with at least `1 ≤ nf` facets and $m_j < 0 < M_j$), there exist feasible slack and
binary variables `(z, s, v)` whose objective $\sum_{i=1}^m v_i$ equals
`polytopeDisagreementCount fSeq x A b`. -/
theorem exists_milpFeasible_eq_disagreementCount (hnf : 1 ≤ nf)
    {C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {mVec MVec : Fin nf → ℝ} (hm_neg : ∀ j, mVec j < 0) (hM_pos : ∀ j, 0 < MVec j)
    {fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {A : Fin nf → EuclideanSpace ℝ (Fin n)} {b : Fin nf → ℝ}
    (hAB : ∀ j, (A j, b j) ∈ C j)
    (hbdd : ∀ i j, mVec j < inner ℝ (A j) (x i) + b j ∧ inner ℝ (A j) (x i) + b j ≤ MVec j) :
    ∃ z s v, MILPFeasible C mVec MVec fSeq x A b z s v ∧
      ∑ i : Fin m, v i = polytopeDisagreementCount fSeq x A b := by
  classical
  have hnotMem_witness : ∀ i, x i ∉ convexPolytope A b →
      ∃ zi : Fin nf → ℝ, (∀ j, Optimization.IsBinary (zi j)) ∧
        (∀ j, inner ℝ (A j) (x i) + b j ≤ MVec j * (1 - zi j)) ∧
        (∀ j, mVec j * zi j < inner ℝ (A j) (x i) + b j) ∧
        (∑ j : Fin nf, zi j ≤ (nf : ℝ) - 1) :=
    fun i hxi ↦ (notMem_convexPolytope_iff_exists_binary (hbdd i)).mp hxi
  let z : Fin m → Fin nf → ℝ := fun i ↦
    if hxi : x i ∉ convexPolytope A b then Classical.choose (hnotMem_witness i hxi) else fun _ ↦ 0
  let s : Fin m → Fin nf → ℝ := fun i j ↦
    if x i ∈ fSeq i then
      if x i ∈ convexPolytope A b then 0 else max 0 (inner ℝ (A j) (x i) + b j)
    else
      if x i ∉ convexPolytope A b then 0 else -mVec j
  let v : Fin m → ℝ := fun i ↦
    |indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport (convexPolytope A b) (x i)|
  have hs_mem_in : ∀ i, x i ∈ fSeq i → x i ∈ convexPolytope A b → ∀ j, s i j = 0 :=
    fun i hf hxin j ↦ by simp only [s, hf, hxin, ↓reduceIte]
  have hs_mem_out : ∀ i, x i ∈ fSeq i → x i ∉ convexPolytope A b →
      ∀ j, s i j = max 0 (inner ℝ (A j) (x i) + b j) :=
    fun i hf hxout j ↦ by simp only [s, hf, hxout, ↓reduceIte]
  have hs_notMem_out : ∀ i, x i ∉ fSeq i → x i ∉ convexPolytope A b → ∀ j, s i j = 0 :=
    fun i hf hxout j ↦ by simp only [s, hf, hxout, not_false_eq_true, ↓reduceIte]
  have hs_notMem_in : ∀ i, x i ∉ fSeq i → x i ∈ convexPolytope A b → ∀ j, s i j = -mVec j :=
    fun i hf hxin j ↦ by
      have hnn : ¬ x i ∉ convexPolytope A b := not_not_intro hxin
      simp only [s, hf, hnn, ↓reduceIte]
  have hz_out : ∀ i (hxout : x i ∉ convexPolytope A b),
      z i = Classical.choose (hnotMem_witness i hxout) :=
    fun i hxout ↦ by simp only [z, hxout, not_false_eq_true, ↓reduceDIte]
  have hz_in : ∀ i, x i ∈ convexPolytope A b → z i = fun _ ↦ 0 :=
    fun i hxin ↦ by
      have hnn : ¬ x i ∉ convexPolytope A b := not_not_intro hxin
      simp only [z, hnn, ↓reduceDIte]
  refine ⟨z, s, v, ⟨hAB, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i hf ↦ ?_, fun i hf ↦ ?_⟩, rfl⟩
  · by_cases hfi : x i ∈ fSeq i <;> by_cases hxin : x i ∈ convexPolytope A b
    · rw [hs_mem_in i hfi hxin j]
    · rw [hs_mem_out i hfi hxin j]; exact le_max_left _ _
    · rw [hs_notMem_in i hfi hxin j]; exact le_of_lt (neg_pos.mpr (hm_neg j))
    · rw [hs_notMem_out i hfi hxin j]
  · by_cases hxout : x i ∉ convexPolytope A b
    · rw [hz_out i hxout]; exact (Classical.choose_spec (hnotMem_witness i hxout)).1 j
    · rw [hz_in i (not_not.mp hxout)]; exact Optimization.isBinary_zero
  · dsimp [v]; rw [abs_indicatorOfSupport_sub_eq]
    rcases indicatorOfSupport_zero_or_one (fSeq i ∆ convexPolytope A b) (x i) with h0 | h1
    · rw [h0]; exact Optimization.isBinary_zero
    · rw [h1]; exact Optimization.isBinary_one
  · by_cases hx_in : x i ∈ convexPolytope A b
    · have hv0 : v i = 0 := by simp [v, hf, hx_in]
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [hs_mem_in i hf hx_in j]; exact hx_in j
      · simp [hs_mem_in i hf hx_in, hv0]
    · have hv1 : v i = 1 := by simp [v, hf, hx_in]
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [hs_mem_out i hf hx_in j]; exact le_max_right _ _
      · have hle_M : ∑ j : Fin nf, s i j ≤ ∑ j : Fin nf, MVec j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hs_mem_out i hf hx_in j]
          exact max_le (hM_pos j).le (hbdd i j).2
        rw [hv1, one_mul]
        linarith
  · by_cases hx_notMem : x i ∉ convexPolytope A b
    · have hv0 : v i = 0 := by simp [v, hf, hx_notMem]
      have hz_spec := Classical.choose_spec (hnotMem_witness i hx_notMem)
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
      · rw [hz_out i hx_notMem]; exact hz_spec.2.1 j
      · rw [hz_out i hx_notMem, hs_notMem_out i hf hx_notMem j, sub_zero]; exact hz_spec.2.2.1 j
      · rw [hz_out i hx_notMem]; exact hz_spec.2.2.2
      · simp [hs_notMem_out i hf hx_notMem, hv0]
    · have hx_in : x i ∈ convexPolytope A b := not_not.mp hx_notMem
      have hv1 : v i = 1 := by simp [v, hf, hx_in]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
      · rw [hz_in i hx_in]; simpa using (hbdd i j).2
      · rw [hz_in i hx_in, hs_notMem_in i hf hx_in j]
        have h1 := (hbdd i j).1
        linarith
      · rw [hz_in i hx_in]
        have hnf_cast : (1 : ℝ) ≤ (nf : ℝ) := by exact_mod_cast hnf
        simp; linarith
      · simp [hs_notMem_in i hf hx_in, hv1]

/-- Optimality theorem (`arXiv:2408.04406`, Section 4): if `(A*, b*, z*, s*, v*)` minimizes the
MILP objective $\sum_{i=1}^m v_i$ over all feasible solutions (with `1 ≤ nf` and $m_j < 0 < M_j$),
then $B_{h_m}(A^*, b^*)$ belongs to `minDisagreementSet (polytopeConceptClass C) fSeq x`. -/
theorem milp_minimizer_mem_minDisagreementSet (hnf : 1 ≤ nf)
    {C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {mVec MVec : Fin nf → ℝ} (hm_neg : ∀ j, mVec j < 0) (hM_pos : ∀ j, 0 < MVec j)
    {fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hbdd_all : ∀ (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ),
      (∀ j, (A j, b j) ∈ C j) →
      ∀ i j, mVec j < inner ℝ (A j) (x i) + b j ∧ inner ℝ (A j) (x i) + b j ≤ MVec j)
    {A_opt : Fin nf → EuclideanSpace ℝ (Fin n)} {b_opt : Fin nf → ℝ}
    {z_opt : Fin m → Fin nf → ℝ} {s_opt : Fin m → Fin nf → ℝ} {v_opt : Fin m → ℝ}
    (hopt_feas : MILPFeasible C mVec MVec fSeq x A_opt b_opt z_opt s_opt v_opt)
    (hopt_min : ∀ A b z s v, MILPFeasible C mVec MVec fSeq x A b z s v →
      ∑ i : Fin m, v_opt i ≤ ∑ i : Fin m, v i) :
    convexPolytope A_opt b_opt ∈ minDisagreementSet (polytopeConceptClass C) fSeq x := by
  refine ⟨⟨A_opt, b_opt, hopt_feas.1, rfl⟩, ?_⟩
  rintro _ ⟨A', b', hAB', hB'⟩
  rw [← hB', sampleDisagreement_convexPolytope_eq, sampleDisagreement_convexPolytope_eq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
  obtain ⟨z', s', v', hfeas', heq'⟩ :=
    exists_milpFeasible_eq_disagreementCount hnf hm_neg hM_pos hAB' (hbdd_all A' b' hAB')
  calc polytopeDisagreementCount fSeq x A_opt b_opt
      ≤ ∑ i : Fin m, v_opt i :=
        milp_objective_ge_disagreementCount (hbdd_all A_opt b_opt hopt_feas.1) hopt_feas
    _ ≤ ∑ i : Fin m, v' i := hopt_min A' b' z' s' v' hfeas'
    _ = polytopeDisagreementCount fSeq x A' b' := heq'

/-! ### 4. Numerical Tolerance-Parameterized MILP (Remark 4) -/

/-- Feasibility predicate for the tolerance-parameterized MILP (`arXiv:2408.04406`, Remark 4)
with solver tolerance $\varrho > 0$ replacing strict inequalities in $I_0$ by non-strict ones. -/
def TolMILPFeasible (ϱ : ℝ) (C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (mVec MVec : Fin nf → ℝ) (fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    (A : Fin nf → EuclideanSpace ℝ (Fin n)) (b : Fin nf → ℝ)
    (z : Fin m → Fin nf → ℝ) (s : Fin m → Fin nf → ℝ) (v : Fin m → ℝ) : Prop :=
  (∀ j, (A j, b j) ∈ C j) ∧
  (∀ i j, 0 ≤ s i j) ∧
  (∀ i j, Optimization.IsBinary (z i j)) ∧
  (∀ i, Optimization.IsBinary (v i)) ∧
  (∀ i, x i ∈ fSeq i →
    (∀ j, inner ℝ (A j) (x i) + b j ≤ s i j) ∧
    ∑ j : Fin nf, s i j - v i * ∑ j : Fin nf, MVec j ≤ 0) ∧
  (∀ i, x i ∉ fSeq i →
    (∀ j, inner ℝ (A j) (x i) + b j ≤ MVec j * (1 - z i j)) ∧
    (∀ j, ϱ + (mVec j - ϱ) * z i j - s i j ≤ inner ℝ (A j) (x i) + b j) ∧
    (∑ j : Fin nf, z i j ≤ (nf : ℝ) - 1) ∧
    (∑ j : Fin nf, s i j + v i * ∑ j : Fin nf, (mVec j - ϱ) ≤ 0))

/-- Upper-bound guarantee for the $\varrho$-tolerance MILP (`arXiv:2408.04406`, Remark 4):
for any $\varrho > 0$ and any feasible point of `TolMILPFeasible`, $\sum_{i=1}^m v_i$ upper-bounds
the true empirical disagreement count `polytopeDisagreementCount fSeq x A b`. -/
theorem tolMilp_objective_ge_disagreementCount {ϱ : ℝ} (hϱ : 0 < ϱ)
    {C : Fin nf → Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {mVec MVec : Fin nf → ℝ} {fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {A : Fin nf → EuclideanSpace ℝ (Fin n)} {b : Fin nf → ℝ}
    {z : Fin m → Fin nf → ℝ} {s : Fin m → Fin nf → ℝ} {v : Fin m → ℝ}
    (hbdd : ∀ i j, mVec j < inner ℝ (A j) (x i) + b j ∧ inner ℝ (A j) (x i) + b j ≤ MVec j)
    (hfeas : TolMILPFeasible ϱ C mVec MVec fSeq x A b z s v) :
    polytopeDisagreementCount fSeq x A b ≤ ∑ i : Fin m, v i := by
  rcases hfeas with ⟨_, hs_nn, hz_bin, hv_bin, hI1, hI0⟩
  rw [polytopeDisagreementCount]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hf : x i ∈ fSeq i
  · rcases hv_bin i with hv0 | hv1
    · have hsum_le : ∑ j : Fin nf, s i j ≤ 0 := by
        have h := (hI1 i hf).2
        rw [hv0, zero_mul, sub_zero] at h
        exact h
      have hs_zero : ∀ j : Fin nf, s i j = 0 := fun j ↦
        le_antisymm ((Finset.single_le_sum (fun k _ ↦ hs_nn i k) (Finset.mem_univ j)).trans hsum_le)
          (hs_nn i j)
      have hx_in : x i ∈ convexPolytope A b := fun j ↦ by
        have h := (hI1 i hf).1 j
        rwa [hs_zero j] at h
      simp [hf, hx_in, hv0]
    · rw [hv1, abs_indicatorOfSupport_sub_eq]
      rcases indicatorOfSupport_zero_or_one (fSeq i ∆ convexPolytope A b) (x i) with h0 | h1 <;>
        linarith
  · rcases hv_bin i with hv0 | hv1
    · have hsum_le : ∑ j : Fin nf, s i j ≤ 0 := by
        have h := (hI0 i hf).2.2.2
        rw [hv0, zero_mul, add_zero] at h
        exact h
      have hs_zero : ∀ j : Fin nf, s i j = 0 := fun j ↦
        le_antisymm ((Finset.single_le_sum (fun k _ ↦ hs_nn i k) (Finset.mem_univ j)).trans hsum_le)
          (hs_nn i j)
      obtain ⟨hc1, hc2, hc3, _⟩ := hI0 i hf
      have hc2' : ∀ j : Fin nf, mVec j * z i j < inner ℝ (A j) (x i) + b j := fun j ↦ by
        have h := hc2 j
        rw [hs_zero j, sub_zero] at h
        rcases hz_bin i j with hz0 | hz1
        · rw [hz0, mul_zero] at h ⊢
          linarith
        · rw [hz1, mul_one]
          exact (hbdd i j).1
      have hx_notMem : x i ∉ convexPolytope A b :=
        (notMem_convexPolytope_iff_exists_binary (hbdd i)).mpr ⟨z i, hz_bin i, hc1, hc2', hc3⟩
      simp [hf, hx_notMem, hv0]
    · rw [hv1, abs_indicatorOfSupport_sub_eq]
      rcases indicatorOfSupport_zero_or_one (fSeq i ∆ convexPolytope A b) (x i) with h0 | h1 <;>
        linarith

end MILPFormulation

end Papers.arxiv_2408_04406
