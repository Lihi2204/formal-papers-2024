module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Kaymakov, D. S. Malyshev, "Efficient
   search of a minimum tree on points in a space with the $l_1$-norm", arXiv:2412.08584,
   https://arxiv.org/abs/2412.08584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core $l_1$-Geometry Definitions and Lemma 3.1 (`arXiv:2412.08584`)

This module defines the $d$-dimensional real $l_1$-space `Point d := PiLp 1 (fun _ : Fin d => ℝ)`,
sign vectors `Sign` representing $B_d = \{+1, -1\}^d$, orthants `orthant`, the linear sweep
preorder `alphaLE` ($\preceq_\alpha$), the proximity and strict proximity properties
(`HasProximity`, `HasStrictProximity`), polyhedral cones `coneOfMatrix`, and the $l_1$ edge weight
`l1Weight`. It proves **Lemma 3.1** (`\label{l1}`, `main.tex:170–181`) together with its cone
symmetry and nearest-neighbor consequences (`main.tex:183–185`, `main.tex:199–206`).

## Main definitions

* `Point`: `PiLp 1 (fun _ : Fin d => ℝ)`, canonical $\mathbb{R}^d$ with the $l_1$-norm.
* `l1Weight`: undirected $l_1$-distance weight on `Sym2 (Fin n)` induced by `P : Fin n → Point d`.
* `Sign`: binary sign type `{+1, -1}` indexing the $2^d$ orthants `Fin d → Sign`.
* `orthant`: the orthant $Ort_{d,\alpha}(s) = \{x \mid \forall i, \alpha_i (x_i - s_i) \ge 0\}$.
* `alphaScore`, `alphaLE`: linear functional $\sum_i \alpha_i x_i$ and sweep preorder
  $\preceq_\alpha$.
* `HasProximity`, `HasStrictProximity`: weak and strict $l_1$-proximity properties relative to `s`.
* `coneOfMatrix`: simplicial/polyhedral cone $\{x \mid A (x - s) \ge 0\}$.

## Main results

* `l1_dist_le_of_mem_orthant_of_alphaLE`: **Lemma 3.1** (`\label{l1}`, `main.tex:170–181`).
* `mem_coneOfMatrix_neg_iff`: central symmetry $y \in R(A, x) \iff x \in R(-A, y)$.
* `l1_dist_le_of_mem_coneOfMatrix_neg`, `isNearest_of_minimal_alphaLE_in_cone`: sweep-order
  monotonicity and nearest-neighbor characterization (`main.tex:183–185`).
* `mem_coneOfMatrix_iff_mulVec_le`: equivalence between cone membership and coordinatewise
  dominance in transformed coordinates (`main.tex:199–206`).
-/

public section

namespace Papers.arxiv_2412_08584

/-- Points in $\mathbb{R}^d$ equipped with the canonical Mathlib $l_1$-norm (`PiLp 1`). -/
abbrev Point (d : ℕ) : Type := PiLp 1 (fun _ : Fin d => ℝ)

/-- Construct a `Point d` from a coordinate tuple `Fin d → ℝ`. -/
@[expose] def mkPoint {d : ℕ} (v : Fin d → ℝ) : Point d :=
  WithLp.toLp 1 v

@[simp]
theorem mkPoint_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : mkPoint v i = v i :=
  rfl

/-- Extract the underlying coordinate vector `Fin d → ℝ` of a `Point d`. -/
@[expose] def coordVec {d : ℕ} (x : Point d) : Fin d → ℝ :=
  fun i => x i

@[simp]
theorem coordVec_apply {d : ℕ} (x : Point d) (i : Fin d) : coordVec x i = x i :=
  rfl

/-- Exact $l_1$-norm formula `‖x‖ = ∑ i, |x i|` on `Point d`. -/
theorem point_norm_eq_sum_abs {d : ℕ} (x : Point d) :
    ‖x‖ = ∑ i : Fin d, |x i| := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_eq_of_L1 x

/-- Exact $l_1$-distance formula `dist x y = ∑ i, |x i - y i|` on `Point d`. -/
theorem point_dist_eq_sum_abs {d : ℕ} (x y : Point d) :
    dist x y = ∑ i : Fin d, |x i - y i| := by
  simpa only [Real.dist_eq] using PiLp.dist_eq_of_L1 x y

/-- Classical Boolean decision for `≤` on `ℝ` (avoids declaring a `noncomputable DecidableLE ℝ`
instance). -/
noncomputable def realLeBool (x y : ℝ) : Bool :=
  @decide (x ≤ y) (Classical.propDecidable (x ≤ y))

/-- Characterization of `realLeBool x y = true`. -/
@[simp]
theorem realLeBool_eq_true (x y : ℝ) : realLeBool x y = true ↔ x ≤ y := by
  unfold realLeBool
  exact @decide_eq_true_iff (x ≤ y) (Classical.propDecidable (x ≤ y))

/-- Characterization of `realLeBool x y = false`. -/
@[simp]
theorem realLeBool_eq_false (x y : ℝ) : realLeBool x y = false ↔ y < x := by
  unfold realLeBool
  rw [@decide_eq_false_iff_not (x ≤ y) (Classical.propDecidable (x ≤ y)), not_le]

/-- Undirected $l_1$-distance weight on `Sym2 (Fin n)` for a point configuration
`P : Fin n → Point d`. -/
noncomputable def l1Weight {d n : ℕ} (P : Fin n → Point d) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => dist (P u) (P v), fun u v => dist_comm (P u) (P v)⟩

@[simp]
theorem l1Weight_mk {d n : ℕ} (P : Fin n → Point d) (u v : Fin n) :
    l1Weight P s(u, v) = dist (P u) (P v) := by
  unfold l1Weight
  rfl

/-- All edge weights in `l1Weight P` are nonnegative. -/
theorem l1Weight_nonneg {d n : ℕ} (P : Fin n → Point d) (e : Sym2 (Fin n)) :
    0 ≤ l1Weight P e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [l1Weight_mk]
    exact dist_nonneg

/-! ### Orthant signs `B_d = {+1, -1}^d` -/

/-- Binary sign `{+1, -1}` indexing orthants of $\mathbb{R}^d$. -/
inductive Sign : Type
  /-- Positive sign `+1`. -/
  | pos
  /-- Negative sign `-1`. -/
  | neg
  deriving DecidableEq, Repr

namespace Sign

/-- Real value `+1` or `-1` of a sign. -/
@[expose] def toReal : Sign → ℝ
  | pos => 1
  | neg => -1

/-- Negation of a sign (`+1 ↔ -1`). -/
@[expose] def flip : Sign → Sign
  | pos => neg
  | neg => pos

instance instNeg : Neg Sign := ⟨flip⟩

instance instFintype : Fintype Sign where
  elems := {pos, neg}
  complete := fun s => by cases s <;> simp

@[simp]
theorem toReal_pos : toReal pos = 1 := rfl

@[simp]
theorem toReal_neg : toReal neg = -1 := rfl

@[simp]
theorem neg_pos_eq : -pos = neg := rfl

@[simp]
theorem neg_neg_eq : -neg = pos := rfl

@[simp]
theorem toReal_neg_sign (s : Sign) : (-s).toReal = -s.toReal := by
  cases s <;> norm_num

@[simp]
theorem neg_neg_sign (s : Sign) : -(-s) = s := by
  cases s <;> rfl

@[simp]
theorem abs_toReal (s : Sign) : |s.toReal| = 1 := by
  cases s <;> norm_num

@[simp]
theorem toReal_mul_self (s : Sign) : s.toReal * s.toReal = 1 := by
  cases s <;> norm_num

/-- `Sign` has exactly `2` elements. -/
theorem card_sign : Fintype.card Sign = 2 := rfl

end Sign

/-- Negation of a sign vector `α : Fin d → Sign` (corresponding to `-α ∈ B_d`). -/
@[expose] def negSignVec {d : ℕ} (α : Fin d → Sign) : Fin d → Sign :=
  fun i => -(α i)

@[simp]
theorem negSignVec_apply {d : ℕ} (α : Fin d → Sign) (i : Fin d) :
    negSignVec α i = -(α i) :=
  rfl

@[simp]
theorem negSignVec_negSignVec {d : ℕ} (α : Fin d → Sign) :
    negSignVec (negSignVec α) = α := by
  ext i
  exact Sign.neg_neg_sign (α i)

/-- The cardinality of the sign-vector space $B_d = \{+1, -1\}^d$ is $2^d$. -/
theorem card_signVec (d : ℕ) : Fintype.card (Fin d → Sign) = 2 ^ d := by
  rw [Fintype.card_fun, Sign.card_sign, Fintype.card_fin]

/-! ### Orthants, sweep preorder, and Lemma 3.1 -/

/-- Orthant $Ort_{d,\alpha}(s) = \{x \in \mathbb{R}^d \mid \forall i, \alpha_i (x_i - s_i) \ge 0\}$
(`main.tex:139–141`). -/
@[expose] def orthant {d : ℕ} (α : Fin d → Sign) (s : Point d) : Set (Point d) :=
  {x | ∀ i : Fin d, 0 ≤ (α i).toReal * (x i - s i)}

/-- Membership characterization for `orthant`. -/
theorem mem_orthant_iff {d : ℕ} {α : Fin d → Sign} {s x : Point d} :
    x ∈ orthant α s ↔ ∀ i : Fin d, 0 ≤ (α i).toReal * (x i - s i) :=
  Iff.rfl

/-- Every apex belongs to all of its own orthants. -/
theorem self_mem_orthant {d : ℕ} (α : Fin d → Sign) (s : Point d) :
    s ∈ orthant α s := by
  intro i
  simp

/-- Every point `x ∈ Point d` belongs to some orthant `orthant α s`. -/
theorem exists_mem_orthant {d : ℕ} (s x : Point d) :
    ∃ α : Fin d → Sign, x ∈ orthant α s := by
  classical
  refine ⟨fun i => if s i ≤ x i then Sign.pos else Sign.neg, fun i => ?_⟩
  by_cases h : s i ≤ x i
  · simp [h]
  · simp only [h, ↓reduceIte, Sign.toReal_neg]
    linarith

/-- Linear sweep functional $\sum_{i=1}^d \alpha_i x_i$ (`main.tex:166`). -/
@[expose] def alphaScore {d : ℕ} (α : Fin d → Sign) (x : Point d) : ℝ :=
  ∑ i : Fin d, (α i).toReal * x i

/-- Linear sweep preorder
$x \preceq_\alpha y \iff \sum_{i=1}^d \alpha_i x_i \le \sum_{i=1}^d \alpha_i y_i$
(`main.tex:166`). -/
@[expose] def alphaLE {d : ℕ} (α : Fin d → Sign) (x y : Point d) : Prop :=
  alphaScore α x ≤ alphaScore α y

/-- Reflexivity of `alphaLE`. -/
theorem alphaLE_refl {d : ℕ} (α : Fin d → Sign) (x : Point d) : alphaLE α x x :=
  le_rfl

/-- Transitivity of `alphaLE`. -/
theorem alphaLE_trans {d : ℕ} (α : Fin d → Sign) {x y z : Point d}
    (hxy : alphaLE α x y) (hyz : alphaLE α y z) : alphaLE α x z :=
  le_trans hxy hyz

/-- Totality of `alphaLE`. -/
theorem alphaLE_total {d : ℕ} (α : Fin d → Sign) (x y : Point d) :
    alphaLE α x y ∨ alphaLE α y x :=
  le_total _ _

/-- For `x ∈ orthant α s`, the $l_1$-distance `dist x s` equals
`alphaScore α x - alphaScore α s`. -/
theorem dist_eq_alphaScore_sub_of_mem_orthant {d : ℕ} {α : Fin d → Sign} {x s : Point d}
    (hx : x ∈ orthant α s) :
    dist x s = alphaScore α x - alphaScore α s := by
  rw [point_dist_eq_sum_abs, alphaScore, alphaScore, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnonneg : 0 ≤ (α i).toReal * (x i - s i) := hx i
  have habs : |x i - s i| = |(α i).toReal * (x i - s i)| := by
    rw [abs_mul, Sign.abs_toReal, one_mul]
  rw [habs, abs_of_nonneg hnonneg]
  ring

/-- **Lemma 3.1** (`\label{l1}`, `main.tex:170–181`): for any sign vector $\alpha \in B_d$ and
points $x, y, s \in \mathbb{R}^d$, if $x, y \in Ort_{d,\alpha}(s)$ and $x \preceq_\alpha y$, then
$\|x, s\|_1 \le \|y, s\|_1$. -/
theorem l1_dist_le_of_mem_orthant_of_alphaLE {d : ℕ} (α : Fin d → Sign)
    {x y s : Point d} (hx : x ∈ orthant α s) (hy : y ∈ orthant α s)
    (hle : alphaLE α x y) :
    dist x s ≤ dist y s := by
  rw [dist_eq_alphaScore_sub_of_mem_orthant hx, dist_eq_alphaScore_sub_of_mem_orthant hy]
  exact sub_le_sub_right hle (alphaScore α s)

/-- Strict sweep-order separation inside an orthant: if `x ∈ orthant α s` and `x ≠ s`, then
`alphaScore α s < alphaScore α x`. -/
theorem alphaScore_lt_of_mem_orthant_of_ne {d : ℕ} {α : Fin d → Sign} {x s : Point d}
    (hx : x ∈ orthant α s) (hne : x ≠ s) :
    alphaScore α s < alphaScore α x := by
  have hpos : 0 < dist x s := dist_pos.mpr hne
  rw [dist_eq_alphaScore_sub_of_mem_orthant hx] at hpos
  linarith

/-! ### Proximity property and polyhedral cones -/

/-- The proximity property of a region `R` relative to apex `s` (`main.tex:126–127`):
`s ∈ R` and for all `p, q ∈ R`, `dist p q ≤ max (dist s p) (dist s q)`. -/
@[expose] def HasProximity {d : ℕ} (s : Point d) (R : Set (Point d)) : Prop :=
  s ∈ R ∧ ∀ p ∈ R, ∀ q ∈ R, dist p q ≤ max (dist s p) (dist s q)

/-- Strict $l_1$-proximity property of a region `R` relative to apex `s`: `s ∈ R` and for all
`p, q ∈ R \ {s}`, `dist p q < max (dist s p) (dist s q)`. -/
@[expose] def HasStrictProximity {d : ℕ} (s : Point d) (R : Set (Point d)) : Prop :=
  s ∈ R ∧ ∀ p ∈ R, ∀ q ∈ R, p ≠ s → q ≠ s → dist p q < max (dist s p) (dist s q)

/-- Strict proximity implies weak proximity. -/
theorem HasStrictProximity.hasProximity {d : ℕ} {s : Point d} {R : Set (Point d)}
    (h : HasStrictProximity s R) : HasProximity s R := by
  refine ⟨h.1, fun p hp q hq => ?_⟩
  by_cases hps : p = s
  · subst hps
    exact le_max_right _ _
  · by_cases hqs : q = s
    · subst hqs
      rw [dist_comm]
      exact le_max_left _ _
    · exact (h.2 p hp q hq hps hqs).le

/-- Polyhedral cone $R(A, s) = \{x \in \mathbb{R}^d \mid A (x - s) \ge 0\}$ defined by a
$d \times d$ matrix `A` (`main.tex:149, 200`). -/
@[expose] def coneOfMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (s : Point d) : Set (Point d) :=
  {x | ∀ i : Fin d, 0 ≤ A.mulVec (fun j => x j - s j) i}

/-- Membership characterization for `coneOfMatrix`. -/
theorem mem_coneOfMatrix_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {s x : Point d} :
    x ∈ coneOfMatrix A s ↔ ∀ i : Fin d, 0 ≤ A.mulVec (fun j => x j - s j) i :=
  Iff.rfl

/-- Every apex belongs to its own polyhedral cone `coneOfMatrix A s`. -/
theorem self_mem_coneOfMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (s : Point d) :
    s ∈ coneOfMatrix A s := by
  intro i
  have hzero : (fun j : Fin d => s j - s j) = 0 := by
    ext j
    exact sub_self (s j)
  rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]

/-- Central symmetry of opposite cones (`main.tex:183`):
$y \in R(A, x) \iff x \in R(-A, y)$. -/
theorem mem_coneOfMatrix_neg_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x y : Point d) :
    y ∈ coneOfMatrix A x ↔ x ∈ coneOfMatrix (-A) y := by
  simp only [coneOfMatrix, Set.mem_ofPred_eq, Matrix.neg_mulVec, Pi.neg_apply]
  refine forall_congr' fun i => ?_
  have hsub : (fun j : Fin d => x j - y j) = -(fun j : Fin d => y j - x j) := by
    ext j
    simp
  rw [hsub, Matrix.mulVec_neg, Pi.neg_apply, neg_neg]

/-- Equivalence between cone membership and coordinatewise dominance in transformed coordinates
(`main.tex:199–206`): $x \in R(A, s) \iff \forall i, (A s)_i \le (A x)_i$. -/
theorem mem_coneOfMatrix_iff_mulVec_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (s x : Point d) :
    x ∈ coneOfMatrix A s ↔ ∀ i : Fin d, A.mulVec (coordVec s) i ≤ A.mulVec (coordVec x) i := by
  simp only [coneOfMatrix, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  have hsub : (fun j : Fin d => x j - s j) = coordVec x - coordVec s := rfl
  rw [hsub, Matrix.mulVec_sub, Pi.sub_apply, sub_nonneg]

/-- Monotonicity of $l_1$-distance along opposite cones (`main.tex:183–185`): if $R(A, x) \subseteq
Ort_{d,\alpha}(x)$, $x \in R(-A, y)$, $x \in R(-A, z)$, and $y \preceq_\alpha z$, then
$\|y, x\|_1 \le \|z, x\|_1$. -/
theorem l1_dist_le_of_mem_coneOfMatrix_neg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {α : Fin d → Sign} {x y z : Point d}
    (hsub : coneOfMatrix A x ⊆ orthant α x)
    (hy : x ∈ coneOfMatrix (-A) y) (hz : x ∈ coneOfMatrix (-A) z)
    (hle : alphaLE α y z) :
    dist y x ≤ dist z x := by
  have hy' : y ∈ orthant α x := hsub ((mem_coneOfMatrix_neg_iff A x y).mpr hy)
  have hz' : z ∈ orthant α x := hsub ((mem_coneOfMatrix_neg_iff A x z).mpr hz)
  exact l1_dist_le_of_mem_orthant_of_alphaLE α hy' hz' hle

/-- Nearest-neighbor characterization in sweep order (`main.tex:185`): if $R(A, x) \subseteq
Ort_{d,\alpha}(x)$ and $y \in S \cap (R(A, x) \setminus \{x\})$ is $\preceq_\alpha$-minimal in
$S \cap (R(A, x) \setminus \{x\})$, then $y$ minimizes $\|z, x\|_1$ over
$S \cap (R(A, x) \setminus \{x\})$. -/
theorem isNearest_of_minimal_alphaLE_in_cone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {α : Fin d → Sign} {x y : Point d} {S : Set (Point d)}
    (hsub : coneOfMatrix A x ⊆ orthant α x)
    (hy : y ∈ coneOfMatrix A x)
    (hmin : ∀ z ∈ S, z ∈ coneOfMatrix A x → z ≠ x → alphaLE α y z) :
    ∀ z ∈ S, z ∈ coneOfMatrix A x → z ≠ x → dist y x ≤ dist z x :=
  fun z hzS hzC hzx =>
    l1_dist_le_of_mem_orthant_of_alphaLE α (hsub hy) (hsub hzC) (hmin z hzS hzC hzx)

end Papers.arxiv_2412_08584
