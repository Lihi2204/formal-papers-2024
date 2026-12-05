module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Braun, Jannis Halbey, Sebastian
   Pokutta, Zev Woodstock, "Flexible block-iterative analysis for the Frank-Wolfe algorithm",
   arXiv:2409.06931 (v3), https://arxiv.org/abs/2409.06931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Direct-Sum Block Geometry, Product Constraint Sets, and Block Diameters

Orthogonal coordinate-block projections, single-coordinate injections, coordinatewise block linear
minimization oracle assembly, partial gradients, Cartesian product and partial product constraint
sets, and `L²` Pythagorean block diameters on finite Hilbert direct sums `PiLp 2 H`. All results
in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_06931.blockProj`, `Papers.arxiv_2409_06931.singleBlock`: orthogonal block
  projection `x^J` and single-coordinate injection into `PiLp 2 H`.
* `Papers.arxiv_2409_06931.blockLMO`, `Papers.arxiv_2409_06931.partialGrad`: coordinatewise
  Cartesian block LMO assembly and partial gradient `∇^J f(x) = (g x)^J`.
* `Papers.arxiv_2409_06931.prodSet`, `Papers.arxiv_2409_06931.partialProdSet`: full Cartesian
  product constraint set and active-block partial product constraint set in `PiLp 2 H`.
* `Papers.arxiv_2409_06931.blockDiam`, `Papers.arxiv_2409_06931.fullDiam`,
  `Papers.arxiv_2409_06931.blockDiam_sq_eq_sum`, `Papers.arxiv_2409_06931.fullDiam_sq_eq_sum`:
  `L²` block and full diameters `D_J`, `D` and their Pythagorean squared-diameter decompositions.

## Source correspondence

Section 1 and Section 1.1 of Gábor Braun, Jannis Halbey,
Sebastian Pokutta, and Zev Woodstock, *Flexible block-iterative analysis for the Frank-Wolfe
algorithm*, `arXiv:2409.06931v3` (`block-arxiv3.tex`):

* Problem `\eqref{e:p}` and direct-sum Hilbert geometry (`lines 228–240, 507–536`): `blockProj`,
  `singleBlock`, `prodSet`, `partialProdSet`, `blockDiam`, `fullDiam`, `blockDiam_sq_eq_sum`,
  `fullDiam_sq_eq_sum`, `blockDiam_mono`, `blockDiam_le_fullDiam`,
  `norm_sub_le_fullDiam_of_mem_partialProdSet`.
* Coordinatewise Cartesian LMO assembly eq. `(2)` and partial gradients (`lines 250–268`,
  `540–541`): `blockLMO`, `partialGrad`, `inner_partialGrad_left`, `inner_partialGrad_right`,
  `norm_partialGrad_sq`, `norm_partialGrad_le`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_06931

/-! ### Direct-sum block projections, single-coordinate injections, and Cartesian block LMOs -/

section BlockProjZero

variable {I : Type*} {H : I → Type*} [∀ i, Zero (H i)]

/-- Coordinate block projection `x^J` in `PiLp 2 H`, retaining `i ∈ J` and zeroing `i ∉ J`. -/
def blockProj (J : Finset I) (x : PiLp 2 H) : PiLp 2 H :=
  by classical exact WithLp.toLp 2 fun i ↦ if i ∈ J then x i else 0
/-- Defining formula for `blockProj` given decidable membership in `J`. -/
theorem blockProj_def (J : Finset I) (x : PiLp 2 H) [DecidablePred (· ∈ J)] :
    blockProj J x = WithLp.toLp 2 fun i ↦ if i ∈ J then x i else 0 := by
  ext i; unfold blockProj; rw [PiLp.toLp_apply, PiLp.toLp_apply]; congr
/-- Coordinatewise evaluation of `blockProj J x` at `i : I`. -/
theorem blockProj_apply (J : Finset I) (x : PiLp 2 H) (i : I) [Decidable (i ∈ J)] :
    blockProj J x i = if i ∈ J then x i else 0 := by
  unfold blockProj; rw [PiLp.toLp_apply]; congr
/-- Evaluating `blockProj J x` at `i ∈ J` returns `x i`. -/
@[simp, grind =] theorem blockProj_apply_of_mem {J : Finset I} {i : I} (hi : i ∈ J)
    (x : PiLp 2 H) : blockProj J x i = x i := by
  classical rw [blockProj_apply, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
/-- Evaluating `blockProj J x` at `i ∉ J` returns `0`. -/
@[simp, grind =] theorem blockProj_apply_of_notMem {J : Finset I} {i : I} (hi : i ∉ J)
    (x : PiLp 2 H) : blockProj J x i = 0 := by
  classical rw [blockProj_apply, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
/-- Idempotency of `blockProj J`. -/
@[simp, grind =] theorem blockProj_idem (J : Finset I) (x : PiLp 2 H) :
    blockProj J (blockProj J x) = blockProj J x := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]
/-- Composing two block projections projects onto `J ∩ J'`. -/
@[simp, grind =] theorem blockProj_blockProj [DecidableEq I] (J J' : Finset I) (x : PiLp 2 H) :
    blockProj J (blockProj J' x) = blockProj (J ∩ J') x := by
  ext i; by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp [hi, hi']
/-- Projecting onto `Finset.univ` is the identity on `PiLp 2 H`. -/
@[simp, grind =] theorem blockProj_univ [Fintype I] (x : PiLp 2 H) :
    blockProj Finset.univ x = x := by ext i; simp
/-- Single-coordinate injection placing `u : H i` in coordinate `i` and `0` elsewhere. -/
def singleBlock (i : I) (u : H i) : PiLp 2 H := by classical exact PiLp.single 2 i u
/-- Defining formula for `singleBlock` in terms of `PiLp.single`. -/
theorem singleBlock_def [DecidableEq I] (i : I) (u : H i) :
    singleBlock i u = PiLp.single 2 i u := by
  ext j; unfold singleBlock; by_cases h : j = i
  · subst h; simp
  · simp [h]
/-- Evaluating `singleBlock i u` at coordinate `i` returns `u`. -/
@[simp, grind =] theorem singleBlock_apply_same (i : I) (u : H i) :
    singleBlock i u i = u := by classical rw [singleBlock_def, PiLp.single_eq_same]
/-- Evaluating `singleBlock i u` at `j ≠ i` returns `0`. -/
@[simp, grind =] theorem singleBlock_apply_of_ne {i j : I} (h : j ≠ i) (u : H i) :
    singleBlock i u j = 0 := by classical rw [singleBlock_def, PiLp.single_eq_of_ne 2 h]
/-- Projecting `x` onto `{i}` equals injecting `x i` via `singleBlock i`. -/
theorem blockProj_singleton_eq_singleBlock (i : I) (x : PiLp 2 H) :
    blockProj {i} x = singleBlock i (x i) := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [h]
/-- Projecting `singleBlock i u` onto a block `J` containing `i` leaves it unchanged. -/
@[simp, grind =] theorem blockProj_singleBlock_of_mem {J : Finset I} {i : I} (hi : i ∈ J)
    (u : H i) : blockProj J (singleBlock i u) = singleBlock i u := by
  ext j; by_cases hji : j = i
  · subst hji; simp [hi]
  · by_cases hj : j ∈ J <;> simp [hj, hji]
/-- Canonical Cartesian block LMO assembled coordinatewise from `(lmo i)_{i ∈ I}` on `J`. -/
def blockLMO (lmo : ∀ i, H i → H i) (J : Finset I) (c : PiLp 2 H) : PiLp 2 H :=
  by classical exact WithLp.toLp 2 fun i ↦ if i ∈ J then lmo i (c i) else 0
/-- Defining formula for `blockLMO` given decidable membership in `J`. -/
theorem blockLMO_def (lmo : ∀ i, H i → H i) (J : Finset I) (c : PiLp 2 H)
    [DecidablePred (· ∈ J)] :
    blockLMO lmo J c = WithLp.toLp 2 fun i ↦ if i ∈ J then lmo i (c i) else 0 := by
  ext i; unfold blockLMO; rw [PiLp.toLp_apply, PiLp.toLp_apply]; congr
/-- Coordinatewise evaluation of `blockLMO lmo J c`. -/
theorem blockLMO_apply (lmo : ∀ i, H i → H i) (J : Finset I) (c : PiLp 2 H) (i : I)
    [Decidable (i ∈ J)] : blockLMO lmo J c i = if i ∈ J then lmo i (c i) else 0 := by
  unfold blockLMO; rw [PiLp.toLp_apply]; congr
/-- Evaluating `blockLMO lmo J c` at `i ∈ J` returns `lmo i (c i)`. -/
@[simp, grind =] theorem blockLMO_apply_of_mem (lmo : ∀ i, H i → H i) {J : Finset I} {i : I}
    (hi : i ∈ J) (c : PiLp 2 H) : blockLMO lmo J c i = lmo i (c i) := by
  classical rw [blockLMO_apply, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
/-- Evaluating `blockLMO lmo J c` at `i ∉ J` returns `0`. -/
@[simp, grind =] theorem blockLMO_apply_of_notMem (lmo : ∀ i, H i → H i) {J : Finset I} {i : I}
    (hi : i ∉ J) (c : PiLp 2 H) : blockLMO lmo J c i = 0 := by
  classical rw [blockLMO_apply, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
/-- Projecting `blockLMO lmo J' c` onto `J` yields `blockLMO lmo (J ∩ J') c`. -/
@[simp, grind =] theorem blockProj_blockLMO [DecidableEq I] (lmo : ∀ i, H i → H i)
    (J J' : Finset I) (c : PiLp 2 H) :
    blockProj J (blockLMO lmo J' c) = blockLMO lmo (J ∩ J') c := by
  ext i; by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp [hi, hi']

end BlockProjZero

/-! ### Linearity of block projections and partial gradients -/

section BlockProjNormed

variable {I : Type*} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]

/-- Projecting onto the empty block yields `0`. -/
@[simp, grind =] theorem blockProj_empty (x : PiLp 2 H) : blockProj (∅ : Finset I) x = 0 := by
  ext i; simp
/-- Projecting `0` onto any block `J` yields `0`. -/
@[simp, grind =] theorem blockProj_zero (J : Finset I) : blockProj J (0 : PiLp 2 H) = 0 := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]
/-- Injecting `0` into coordinate `i` yields `0`. -/
@[simp, grind =] theorem singleBlock_zero (i : I) : singleBlock i (0 : H i) = 0 := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [hji]
/-- Projecting `singleBlock i u` onto a block `J` not containing `i` yields `0`. -/
@[simp, grind =] theorem blockProj_singleBlock_of_notMem {J : Finset I} {i : I} (hi : i ∉ J)
    (u : H i) : blockProj J (singleBlock i u) = 0 := by
  ext j; by_cases hj : j ∈ J
  · simp [hj, show j ≠ i from fun h ↦ hi (h ▸ hj)]
  · simp [hj]
/-- Assembling `blockLMO` on the empty block yields `0`. -/
@[simp, grind =] theorem blockLMO_empty (lmo : ∀ i, H i → H i) (c : PiLp 2 H) :
    blockLMO lmo (∅ : Finset I) c = 0 := by ext i; simp
/-- Additivity of `blockProj J`. -/
@[simp, grind =] theorem blockProj_add (J : Finset I) (x y : PiLp 2 H) :
    blockProj J (x + y) = blockProj J x + blockProj J y := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]
/-- Negation compatibility of `blockProj J`. -/
@[simp, grind =] theorem blockProj_neg (J : Finset I) (x : PiLp 2 H) :
    blockProj J (-x) = -blockProj J x := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]
/-- Subtraction compatibility of `blockProj J`. -/
@[simp, grind =] theorem blockProj_sub (J : Finset I) (x y : PiLp 2 H) :
    blockProj J (x - y) = blockProj J x - blockProj J y := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]
/-- Scalar-multiplication linearity of `blockProj J`. -/
@[simp, grind =] theorem blockProj_smul [∀ i, Module ℝ (H i)] (J : Finset I) (c : ℝ)
    (x : PiLp 2 H) : blockProj J (c • x) = c • blockProj J x := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]
/-- Finite-sum linearity of `blockProj J`. -/
theorem blockProj_sum {α : Type*} (J : Finset I) (s : Finset α) (v : α → PiLp 2 H) :
    blockProj J (∑ a ∈ s, v a) = ∑ a ∈ s, blockProj J (v a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, blockProj_add, ih, Finset.sum_insert ha]
/-- Over a disjoint union `J ∪ J'`, `blockProj` splits additively. -/
theorem blockProj_union_disjoint [DecidableEq I] {J J' : Finset I} (h : Disjoint J J')
    (x : PiLp 2 H) : blockProj (J ∪ J') x = blockProj J x + blockProj J' x := by
  ext i; by_cases hi : i ∈ J
  · simp [hi, Finset.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ J' <;> simp [hi, hi']
/-- Decomposition `x^J = ∑ i ∈ J, x^{i}` as a finite sum of singleton projections. -/
theorem blockProj_eq_sum_singleton (J : Finset I) (x : PiLp 2 H) :
    blockProj J x = ∑ i ∈ J, blockProj {i} x := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [← Finset.singleton_union, blockProj_union_disjoint (Finset.disjoint_singleton_left.2 ha),
      Finset.singleton_union, Finset.sum_insert ha, ih]
/-- Orthogonal coordinate complement decomposition `x^J + x^{I \ J} = x`. -/
theorem blockProj_add_sdiff_univ [Fintype I] [DecidableEq I] (J : Finset I) (x : PiLp 2 H) :
    blockProj J x + blockProj (Finset.univ \ J) x = x := by
  rw [← blockProj_union_disjoint disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ J), blockProj_univ]
/-- Full coordinate sum decomposition `∑ i, x^{i} = x`. -/
theorem sum_blockProj_singleton [Fintype I] (x : PiLp 2 H) :
    (∑ i : I, blockProj {i} x) = x := by
  rw [← blockProj_eq_sum_singleton Finset.univ x, blockProj_univ]
/-- Full coordinate sum decomposition `∑ i, singleBlock i (x i) = x`. -/
theorem sum_singleBlock [Fintype I] (x : PiLp 2 H) :
    (∑ i : I, singleBlock i (x i)) = x := by
  nth_rw 2 [← sum_blockProj_singleton x]
  exact Finset.sum_congr rfl fun i _ ↦ (blockProj_singleton_eq_singleBlock i x).symm
/-- Partial gradient `∇^J f(x) := (g x)^J` restricted to coordinate block `J`. -/
def partialGrad (J : Finset I) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : PiLp 2 H :=
  blockProj J (g x)
/-- Defining formula for `partialGrad`. -/
theorem partialGrad_def (J : Finset I) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    partialGrad J g x = blockProj J (g x) := Eq.refl _
/-- Coordinatewise evaluation of `partialGrad J g x`. -/
theorem partialGrad_apply (J : Finset I) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) (i : I)
    [Decidable (i ∈ J)] : partialGrad J g x i = if i ∈ J then g x i else 0 :=
  blockProj_apply J (g x) i
/-- Evaluating `partialGrad J g x` at an active coordinate `i ∈ J` returns `g x i`. -/
@[simp, grind =] theorem partialGrad_apply_of_mem {J : Finset I} {i : I} (hi : i ∈ J)
    (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : partialGrad J g x i = g x i :=
  blockProj_apply_of_mem hi (g x)
/-- Evaluating `partialGrad J g x` at an inactive coordinate `i ∉ J` returns `0`. -/
@[simp, grind =] theorem partialGrad_apply_of_notMem {J : Finset I} {i : I} (hi : i ∉ J)
    (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : partialGrad J g x i = 0 :=
  blockProj_apply_of_notMem hi (g x)
/-- On the empty block `∅`, `partialGrad` vanishes. -/
@[simp, grind =] theorem partialGrad_empty (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    partialGrad ∅ g x = 0 := blockProj_empty (g x)
/-- On `Finset.univ`, `partialGrad` equals the full gradient `g x`. -/
@[simp, grind =] theorem partialGrad_univ [Fintype I] (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    partialGrad Finset.univ g x = g x := blockProj_univ (g x)
/-- Projecting `partialGrad J' g x` onto `J` yields `partialGrad (J ∩ J') g x`. -/
@[simp, grind =] theorem blockProj_partialGrad [DecidableEq I] (J J' : Finset I)
    (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    blockProj J (partialGrad J' g x) = partialGrad (J ∩ J') g x :=
  blockProj_blockProj J J' (g x)

end BlockProjNormed

/-! ### Inner products and `L²` norms of block projections and partial gradients -/

section BlockProjInner

variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Inner product with `blockProj J x` on the left restricts summation to `J`. -/
theorem inner_blockProj_left (J : Finset I) (x y : PiLp 2 H) :
    ⟪blockProj J x, y⟫ = ∑ i ∈ J, ⟪x i, y i⟫ := by
  classical rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ J)]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [blockProj_apply_of_mem hi]
  · intro i _ hi; rw [blockProj_apply_of_notMem hi, inner_zero_left]
/-- Inner product with `blockProj J y` on the right restricts summation to `J`. -/
theorem inner_blockProj_right (x : PiLp 2 H) (J : Finset I) (y : PiLp 2 H) :
    ⟪x, blockProj J y⟫ = ∑ i ∈ J, ⟪x i, y i⟫ := by
  rw [real_inner_comm, inner_blockProj_left]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm (x i) (y i)
/-- Self-adjoint idempotence of `blockProj J` inside the ambient inner product. -/
theorem inner_blockProj_self (J : Finset I) (x y : PiLp 2 H) :
    ⟪blockProj J x, blockProj J y⟫ = ∑ i ∈ J, ⟪x i, y i⟫ := by
  rw [inner_blockProj_left]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [blockProj_apply_of_mem hi]
/-- Disjoint coordinate blocks are mutually orthogonal in `PiLp 2 H`. -/
theorem inner_blockProj_disjoint {J J' : Finset I} (h : Disjoint J J') (x y : PiLp 2 H) :
    ⟪blockProj J x, blockProj J' y⟫ = 0 := by
  rw [inner_blockProj_left]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [blockProj_apply_of_notMem (Finset.disjoint_left.1 h hi), inner_zero_right]
/-- Squared `L²` norm of `blockProj J x` equals `∑ i ∈ J, ‖x i‖ ^ 2`. -/
theorem norm_blockProj_sq (J : Finset I) (x : PiLp 2 H) :
    ‖blockProj J x‖ ^ 2 = ∑ i ∈ J, ‖x i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_blockProj_self]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (x i)
/-- Pythagorean decomposition `‖x‖ ^ 2 = ‖x^J‖ ^ 2 + ‖x^{I \ J}‖ ^ 2`. -/
theorem norm_sq_eq_norm_blockProj_sq_add_compl [DecidableEq I] (J : Finset I) (x : PiLp 2 H) :
    ‖x‖ ^ 2 = ‖blockProj J x‖ ^ 2 + ‖blockProj (Finset.univ \ J) x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, norm_blockProj_sq, norm_blockProj_sq,
    ← Finset.sum_union disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ J)]
/-- Monotonicity of `‖blockProj J x‖` with respect to block inclusion `J ⊆ J'`. -/
theorem norm_blockProj_mono {J J' : Finset I} (h : J ⊆ J') (x : PiLp 2 H) :
    ‖blockProj J x‖ ≤ ‖blockProj J' x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_blockProj_sq, norm_blockProj_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _
/-- Block projection is nonexpansive (`‖blockProj J x‖ ≤ ‖x‖`). -/
theorem norm_blockProj_le (J : Finset I) (x : PiLp 2 H) : ‖blockProj J x‖ ≤ ‖x‖ := by
  simpa using norm_blockProj_mono (Finset.subset_univ J) x
/-- Inner product with `partialGrad J g x` on the left sums coordinate inner products over `J`. -/
theorem inner_partialGrad_left (J : Finset I) (g : PiLp 2 H → PiLp 2 H) (x y : PiLp 2 H) :
    ⟪partialGrad J g x, y⟫ = ∑ i ∈ J, ⟪g x i, y i⟫ :=
  inner_blockProj_left J (g x) y
/-- Inner product with `partialGrad J g y` on the right sums inner products over `J`. -/
theorem inner_partialGrad_right (x : PiLp 2 H) (J : Finset I) (g : PiLp 2 H → PiLp 2 H)
    (y : PiLp 2 H) : ⟪x, partialGrad J g y⟫ = ∑ i ∈ J, ⟪x i, g y i⟫ :=
  inner_blockProj_right x J (g y)
/-- Squared `L²` norm of `partialGrad J g x` equals `∑ i ∈ J, ‖g x i‖ ^ 2`. -/
theorem norm_partialGrad_sq (J : Finset I) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    ‖partialGrad J g x‖ ^ 2 = ∑ i ∈ J, ‖g x i‖ ^ 2 :=
  norm_blockProj_sq J (g x)
/-- Partial gradient norm bound `‖partialGrad J g x‖ ≤ ‖g x‖`. -/
theorem norm_partialGrad_le (J : Finset I) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    ‖partialGrad J g x‖ ≤ ‖g x‖ :=
  norm_blockProj_le J (g x)
/-- Inner product of `singleBlock i u` on the left extracts coordinate `i`. -/
@[simp, grind =] theorem inner_singleBlock_left (i : I) (u : H i) (y : PiLp 2 H) :
    ⟪singleBlock i u, y⟫ = ⟪u, y i⟫ := by
  classical rw [PiLp.inner_apply, Fintype.sum_eq_single i]
  · rw [singleBlock_apply_same]
  · intro j hj; rw [singleBlock_apply_of_ne hj, inner_zero_left]
/-- Inner product of `singleBlock i u` on the right extracts coordinate `i`. -/
@[simp, grind =] theorem inner_singleBlock_right (x : PiLp 2 H) (i : I) (u : H i) :
    ⟪x, singleBlock i u⟫ = ⟪x i, u⟫ := by
  rw [real_inner_comm, inner_singleBlock_left, real_inner_comm]
/-- Single-coordinate injection `singleBlock i` is an isometry. -/
@[simp, grind =] theorem norm_singleBlock (i : I) (u : H i) : ‖singleBlock i u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_singleBlock_left, singleBlock_apply_same,
    real_inner_self_eq_norm_sq]

end BlockProjInner

/-! ### Product and partial product constraint sets -/

section ProdSets

variable {I : Type*} {H : I → Type*}

/-- Full Cartesian product constraint set `{x : PiLp 2 H | ∀ i, x i ∈ C i}`. -/
def prodSet (C : ∀ i, Set (H i)) : Set (PiLp 2 H) := {x | ∀ i, x i ∈ C i}
/-- Defining formula for `prodSet`. -/
theorem prodSet_def (C : ∀ i, Set (H i)) : prodSet C = {x | ∀ i, x i ∈ C i} := Eq.refl _
/-- Membership in `prodSet C` holds iff each coordinate `x i` belongs to `C i`. -/
@[simp, grind =] theorem mem_prodSet_iff {C : ∀ i, Set (H i)} {x : PiLp 2 H} :
    x ∈ prodSet C ↔ ∀ i, x i ∈ C i := Iff.rfl
/-- Nonemptiness equivalence for `prodSet C`. -/
@[simp, grind =] theorem prodSet_nonempty_iff {C : ∀ i, Set (H i)} :
    (prodSet C).Nonempty ↔ ∀ i, (C i).Nonempty :=
  ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, hx i⟩, fun h ↦ by choose v hv using h; exact ⟨WithLp.toLp 2 v, hv⟩⟩
/-- Partial Cartesian product set `{x : PiLp 2 H | (∀ i ∈ J, x i ∈ C i) ∧ ∀ i ∉ J, x i = 0}`. -/
def partialProdSet [∀ i, Zero (H i)] (C : ∀ i, Set (H i)) (J : Finset I) : Set (PiLp 2 H) :=
  {x | (∀ i ∈ J, x i ∈ C i) ∧ ∀ i ∉ J, x i = 0}
/-- Defining formula for `partialProdSet`. -/
theorem partialProdSet_def [∀ i, Zero (H i)] (C : ∀ i, Set (H i)) (J : Finset I) :
    partialProdSet C J = {x | (∀ i ∈ J, x i ∈ C i) ∧ ∀ i ∉ J, x i = 0} := Eq.refl _
/-- Coordinatewise membership characterization of `partialProdSet C J`. -/
@[simp, grind =] theorem mem_partialProdSet_iff [∀ i, Zero (H i)] {C : ∀ i, Set (H i)}
    {J : Finset I} {x : PiLp 2 H} :
    x ∈ partialProdSet C J ↔ (∀ i ∈ J, x i ∈ C i) ∧ ∀ i ∉ J, x i = 0 := Iff.rfl
/-- Nonemptiness equivalence for `partialProdSet C J`. -/
@[simp, grind =] theorem partialProdSet_nonempty_iff [∀ i, Zero (H i)] {C : ∀ i, Set (H i)}
    {J : Finset I} : (partialProdSet C J).Nonempty ↔ ∀ i ∈ J, (C i).Nonempty := by
  classical
  refine ⟨fun ⟨x, hx, _⟩ i hi ↦ ⟨x i, hx i hi⟩, fun h ↦
    ⟨WithLp.toLp 2 fun i ↦ if hi : i ∈ J then (h i hi).choose else 0,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · simp only [hi, ↓reduceDIte]; exact (h i hi).choose_spec
  · simp only [hi, ↓reduceDIte]
/-- Projecting `x ∈ prodSet C` onto `J` lands in `partialProdSet C J`. -/
theorem blockProj_mem_partialProdSet [∀ i, Zero (H i)] {C : ∀ i, Set (H i)} (J : Finset I)
    {x : PiLp 2 H} (hx : x ∈ prodSet C) : blockProj J x ∈ partialProdSet C J :=
  ⟨fun i hi ↦ by rw [blockProj_apply_of_mem hi]; exact hx i,
    fun i hi ↦ blockProj_apply_of_notMem hi x⟩
/-- Every point of `partialProdSet C J` is fixed by `blockProj J`. -/
theorem blockProj_eq_self_of_mem_partialProdSet [∀ i, Zero (H i)] {C : ∀ i, Set (H i)}
    {J : Finset I} {v : PiLp 2 H} (hv : v ∈ partialProdSet C J) : blockProj J v = v := by
  ext i; by_cases hi : i ∈ J
  · exact blockProj_apply_of_mem hi v
  · rw [blockProj_apply_of_notMem hi, hv.2 i hi]
/-- On the empty block `∅`, `partialProdSet C ∅` is `{0}`. -/
@[simp, grind =] theorem partialProdSet_empty [∀ i, NormedAddCommGroup (H i)]
    (C : ∀ i, Set (H i)) : partialProdSet C (∅ : Finset I) = {0} := by
  ext x; simp [PiLp.ext_iff]
/-- On `Finset.univ`, `partialProdSet C Finset.univ` coincides with `prodSet C`. -/
@[simp, grind =] theorem partialProdSet_univ [Fintype I] [∀ i, Zero (H i)]
    (C : ∀ i, Set (H i)) : partialProdSet C Finset.univ = prodSet C := by ext x; simp
/-- Adding vectors from `partialProdSet` over disjoint blocks lands in the union block set. -/
theorem add_mem_partialProdSet_union [DecidableEq I] [∀ i, NormedAddCommGroup (H i)]
    {C : ∀ i, Set (H i)} {J J' : Finset I} (h : Disjoint J J') {v v' : PiLp 2 H}
    (hv : v ∈ partialProdSet C J) (hv' : v' ∈ partialProdSet C J') :
    v + v' ∈ partialProdSet C (J ∪ J') := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [PiLp.add_apply]; rcases Finset.mem_union.1 hi with hiJ | hiJ'
    · rw [hv'.2 i (Finset.disjoint_left.1 h hiJ), add_zero]; exact hv.1 i hiJ
    · rw [hv.2 i (Finset.disjoint_right.1 h hiJ'), zero_add]; exact hv'.1 i hiJ'
  · rw [Finset.mem_union, not_or] at hi
    rw [PiLp.add_apply, hv.2 i hi.1, hv'.2 i hi.2, add_zero]
/-- Splicing `v ∈ partialProdSet C J` with `z^{I \ J}` for `z ∈ prodSet C` gives `prodSet C`. -/
theorem add_compl_mem_prodSet [Fintype I] [DecidableEq I] [∀ i, NormedAddCommGroup (H i)]
    {C : ∀ i, Set (H i)} {J : Finset I} {v z : PiLp 2 H} (hv : v ∈ partialProdSet C J)
    (hz : z ∈ prodSet C) : v + blockProj (Finset.univ \ J) z ∈ prodSet C := by
  intro i; rw [PiLp.add_apply]; by_cases hi : i ∈ J
  · rw [blockProj_apply_of_notMem (by simp [hi]), add_zero]; exact hv.1 i hi
  · rw [hv.2 i hi, blockProj_apply_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩), zero_add]
    exact hz i
/-- Convexity of `prodSet C` when every factor `C i` is convex. -/
theorem convex_prodSet [∀ i, NormedAddCommGroup (H i)] [∀ i, Module ℝ (H i)]
    {C : ∀ i, Set (H i)} (hC : ∀ i, Convex ℝ (C i)) : Convex ℝ (prodSet C) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ hC i (hx i) (hy i) ha hb hab
/-- Convexity of `partialProdSet C J` when every active factor `C i` (`i ∈ J`) is convex. -/
theorem convex_partialProdSet [∀ i, NormedAddCommGroup (H i)] [∀ i, Module ℝ (H i)]
    {C : ∀ i, Set (H i)} {J : Finset I} (hC : ∀ i ∈ J, Convex ℝ (C i)) :
    Convex ℝ (partialProdSet C J) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨fun i hi ↦ hC i hi (hx.1 i hi) (hy.1 i hi) ha hb hab,
    fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
/-- Compactness of `prodSet C` when every factor `C i` is compact. -/
theorem isCompact_prodSet [∀ i, TopologicalSpace (H i)] {C : ∀ i, Set (H i)}
    (hC : ∀ i, IsCompact (C i)) : IsCompact (prodSet C) := by
  have heq : prodSet C = (PiLp.homeomorph 2 H).symm '' (Set.univ.pi C) := by
    ext x; simp only [mem_prodSet_iff, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [heq]; exact (isCompact_univ_pi hC).image (PiLp.homeomorph 2 H).symm.continuous
/-- Compactness of `partialProdSet C J` when every active factor `C i` (`i ∈ J`) is compact. -/
theorem isCompact_partialProdSet [∀ i, TopologicalSpace (H i)] [∀ i, Zero (H i)]
    {C : ∀ i, Set (H i)} {J : Finset I} (hC : ∀ i ∈ J, IsCompact (C i)) :
    IsCompact (partialProdSet C J) := by
  classical
  let C' : ∀ i, Set (H i) := fun i ↦ if i ∈ J then C i else {0}
  have heq : partialProdSet C J = prodSet C' := by
    ext x; simp only [mem_partialProdSet_iff, mem_prodSet_iff, C']
    refine ⟨fun ⟨h1, h2⟩ i ↦ by by_cases hi : i ∈ J <;> simp [hi, h1, h2],
      fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
    · simpa [hi] using h i
    · simpa [hi] using h i
  rw [heq]; exact isCompact_prodSet fun i ↦ by
    by_cases hi : i ∈ J
    · simpa [C', hi] using hC i hi
    · simp [C', hi]

private lemma dist_le_sqrt_sum_diam_sq [Fintype I] [∀ i, NormedAddCommGroup (H i)]
    {C : ∀ i, Set (H i)} {J : Finset I} (hC : ∀ i ∈ J, Bornology.IsBounded (C i))
    {x y : PiLp 2 H} (hx : x ∈ partialProdSet C J) (hy : y ∈ partialProdSet C J) :
    dist x y ≤ Real.sqrt (∑ i ∈ J, Metric.diam (C i) ^ 2) := by
  classical rw [← sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), PiLp.dist_sq_eq_of_L2,
    ← Finset.sum_subset (Finset.subset_univ J)]
  · exact Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ dist_nonneg
      (Metric.dist_le_diam_of_mem (hC i hi) (hx.1 i hi) (hy.1 i hi)) 2
  · intro i _ hi; rw [hx.2 i hi, hy.2 i hi, dist_self, zero_pow two_ne_zero]
/-- Boundedness of `partialProdSet C J` when every active factor `C i` (`i ∈ J`) is bounded. -/
theorem isBounded_partialProdSet [Finite I] [∀ i, NormedAddCommGroup (H i)]
    {C : ∀ i, Set (H i)} {J : Finset I} (hC : ∀ i ∈ J, Bornology.IsBounded (C i)) :
    Bornology.IsBounded (partialProdSet C J) := by
  let _ := Fintype.ofFinite I
  exact Metric.isBounded_iff.2 ⟨_, fun _ hx _ hy ↦ dist_le_sqrt_sum_diam_sq hC hx hy⟩
/-- Boundedness of `prodSet C` when every factor `C i` is bounded. -/
theorem isBounded_prodSet [Finite I] [∀ i, NormedAddCommGroup (H i)] {C : ∀ i, Set (H i)}
    (hC : ∀ i, Bornology.IsBounded (C i)) : Bornology.IsBounded (prodSet C) := by
  let _ := Fintype.ofFinite I
  rw [← partialProdSet_univ]; exact isBounded_partialProdSet fun i _ ↦ hC i

end ProdSets

/-! ### Block and full product diameters and Pythagorean squared-diameter identities -/

section Diameters

variable {I : Type*} [Fintype I] {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]

/-- Metric diameter `D_J` of `partialProdSet C J` in `PiLp 2 H`. -/
def blockDiam (C : ∀ i, Set (H i)) (J : Finset I) : ℝ := Metric.diam (partialProdSet C J)
/-- Metric diameter `D` of the full product constraint set `prodSet C` in `PiLp 2 H`. -/
def fullDiam (C : ∀ i, Set (H i)) : ℝ := Metric.diam (prodSet C)
/-- Defining formula for `blockDiam`. -/
theorem blockDiam_def (C : ∀ i, Set (H i)) (J : Finset I) :
    blockDiam C J = Metric.diam (partialProdSet C J) := Eq.refl _
/-- Defining formula for `fullDiam`. -/
theorem fullDiam_def (C : ∀ i, Set (H i)) : fullDiam C = Metric.diam (prodSet C) := Eq.refl _
/-- The empty block has diameter `0`. -/
@[simp, grind =] theorem blockDiam_empty (C : ∀ i, Set (H i)) : blockDiam C ∅ = 0 := by
  rw [blockDiam_def, partialProdSet_empty, Metric.diam_singleton]
/-- Equality `D = D_I` between `fullDiam C` and `blockDiam C Finset.univ`. -/
theorem fullDiam_eq_blockDiam_univ (C : ∀ i, Set (H i)) :
    fullDiam C = blockDiam C Finset.univ := by
  rw [fullDiam_def, blockDiam_def, partialProdSet_univ]
/-- Nonnegativity of `blockDiam C J`. -/
theorem blockDiam_nonneg (C : ∀ i, Set (H i)) (J : Finset I) : 0 ≤ blockDiam C J :=
  Metric.diam_nonneg
/-- Nonnegativity of `fullDiam C`. -/
theorem fullDiam_nonneg (C : ∀ i, Set (H i)) : 0 ≤ fullDiam C := Metric.diam_nonneg
/-- Norm bound `‖u - v‖ ≤ blockDiam C J` for `u, v ∈ partialProdSet C J`. -/
theorem norm_sub_le_blockDiam {C : ∀ i, Set (H i)} {J : Finset I}
    (hC : ∀ i ∈ J, Bornology.IsBounded (C i)) {u v : PiLp 2 H}
    (hu : u ∈ partialProdSet C J) (hv : v ∈ partialProdSet C J) : ‖u - v‖ ≤ blockDiam C J := by
  rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem (isBounded_partialProdSet hC) hu hv
/-- Norm bound `‖x - y‖ ≤ fullDiam C` for `x, y ∈ prodSet C`. -/
theorem norm_sub_le_fullDiam {C : ∀ i, Set (H i)} (hC : ∀ i, Bornology.IsBounded (C i))
    {x y : PiLp 2 H} (hx : x ∈ prodSet C) (hy : y ∈ prodSet C) : ‖x - y‖ ≤ fullDiam C := by
  rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem (isBounded_prodSet hC) hx hy
/-- Norm bound `‖x^J - y^J‖ ≤ blockDiam C J` for `x, y ∈ prodSet C`. -/
theorem norm_blockProj_sub_le_blockDiam {C : ∀ i, Set (H i)} {J : Finset I}
    (hC : ∀ i ∈ J, Bornology.IsBounded (C i)) {x y : PiLp 2 H}
    (hx : x ∈ prodSet C) (hy : y ∈ prodSet C) :
    ‖blockProj J x - blockProj J y‖ ≤ blockDiam C J :=
  norm_sub_le_blockDiam hC (blockProj_mem_partialProdSet J hx) (blockProj_mem_partialProdSet J hy)
/-- Pythagorean squared-diameter identity `D_J^2 = ∑ i ∈ J, diam(C_i)^2` for nonempty bounded
coordinate sets. -/
theorem blockDiam_sq_eq_sum {C : ∀ i, Set (H i)} {J : Finset I}
    (hC_ne : ∀ i ∈ J, (C i).Nonempty) (hC_bdd : ∀ i ∈ J, Bornology.IsBounded (C i)) :
    blockDiam C J ^ 2 = ∑ i ∈ J, Metric.diam (C i) ^ 2 := by
  classical
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  · exact (pow_le_pow_left₀ (blockDiam_nonneg C J)
      (Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun _ hx _ hy ↦
        dist_le_sqrt_sum_diam_sq hC_bdd hx hy) 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · set S : ℝ := 2 * ∑ i ∈ J, Metric.diam (C i) + 1
    have hS_pos : 0 < S := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ J) ↦ Metric.diam_nonneg (s := C i)]
    set ε : ℝ := δ / S
    have hex : ∀ i (hi : i ∈ J), ∃ p : H i × H i,
        p.1 ∈ C i ∧ p.2 ∈ C i ∧ Metric.diam (C i) - ε ≤ dist p.1 p.2 := fun i hi ↦ by
      by_contra! hlt; linarith [div_pos hδ hS_pos,
        Metric.diam_le_of_forall_dist_le_of_nonempty (hC_ne i hi)
          fun a ha b hb ↦ (hlt (a, b) ha hb).le]
    let u : PiLp 2 H := WithLp.toLp 2 fun i ↦ if hi : i ∈ J then (hex i hi).choose.1 else 0
    let v : PiLp 2 H := WithLp.toLp 2 fun i ↦ if hi : i ∈ J then (hex i hi).choose.2 else 0
    have hu : u ∈ partialProdSet C J :=
      ⟨fun i hi ↦ by simp only [u, hi, ↓reduceDIte]; exact (hex i hi).choose_spec.1,
        fun i hi ↦ by simp only [u, hi, ↓reduceDIte]⟩
    have hv : v ∈ partialProdSet C J :=
      ⟨fun i hi ↦ by simp only [v, hi, ↓reduceDIte]; exact (hex i hi).choose_spec.2.1,
        fun i hi ↦ by simp only [v, hi, ↓reduceDIte]⟩
    have hdist_le : dist u v ^ 2 ≤ blockDiam C J ^ 2 := pow_le_pow_left₀ dist_nonneg
      (by rw [dist_eq_norm]; exact norm_sub_le_blockDiam hC_bdd hu hv) 2
    have hsum_low : (∑ i ∈ J, Metric.diam (C i) ^ 2) -
        (2 * ∑ i ∈ J, Metric.diam (C i)) * ε ≤ dist u v ^ 2 := by
      rw [PiLp.dist_sq_eq_of_L2, ← Finset.sum_subset (Finset.subset_univ J)]
      · rw [show (∑ i ∈ J, Metric.diam (C i) ^ 2) - (2 * ∑ i ∈ J, Metric.diam (C i)) * ε =
          ∑ i ∈ J, (Metric.diam (C i) ^ 2 - 2 * Metric.diam (C i) * ε) by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hspec := (hex i hi).choose_spec.2.2
        have hpair : dist (u i) (v i) = dist (hex i hi).choose.1 (hex i hi).choose.2 := by
          simp only [u, v, hi, ↓reduceDIte]
        rw [hpair]; by_cases hdε : 0 ≤ Metric.diam (C i) - ε
        · nlinarith [pow_le_pow_left₀ hdε hspec 2, sq_nonneg ε]
        · nlinarith [Metric.diam_nonneg (s := C i),
            sq_nonneg (dist (hex i hi).choose.1 (hex i hi).choose.2)]
      · intro i _ hi; rw [hu.2 i hi, hv.2 i hi, dist_self, zero_pow two_ne_zero]
    have hε_bound : (2 * ∑ i ∈ J, Metric.diam (C i)) * ε ≤ δ := by
      rw [show (2 * ∑ i ∈ J, Metric.diam (C i)) * ε =
        ((2 * ∑ i ∈ J, Metric.diam (C i)) * δ) / S from (mul_div_assoc _ _ _).symm,
        div_le_iff₀ hS_pos]
      nlinarith
    linarith
/-- Full Pythagorean diameter identity `D^2 = ∑ i, diam(C_i)^2` for nonempty bounded factors. -/
theorem fullDiam_sq_eq_sum {C : ∀ i, Set (H i)} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) :
    fullDiam C ^ 2 = ∑ i : I, Metric.diam (C i) ^ 2 := by
  rw [fullDiam_eq_blockDiam_univ]
  exact blockDiam_sq_eq_sum (fun i _ ↦ hC_ne i) fun i _ ↦ hC_bdd i
/-- Singleton diameter identity `D_{i} = diam(C_i)`. -/
theorem blockDiam_singleton {C : ∀ i, Set (H i)} {i : I}
    (hne : (C i).Nonempty) (hbdd : Bornology.IsBounded (C i)) :
    blockDiam C {i} = Metric.diam (C i) := by
  refine (sq_eq_sq₀ (blockDiam_nonneg C {i}) Metric.diam_nonneg).1 ?_
  rw [blockDiam_sq_eq_sum (fun j hj ↦ by rwa [Finset.mem_singleton.1 hj])
    (fun j hj ↦ by rwa [Finset.mem_singleton.1 hj]), Finset.sum_singleton]
/-- Disjoint Pythagorean block-diameter identity `D_{J ∪ J'}^2 = D_J^2 + D_{J'}^2`. -/
theorem blockDiam_union_disjoint_sq [DecidableEq I] {C : ∀ i, Set (H i)} {J J' : Finset I}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (h : Disjoint J J') :
    blockDiam C (J ∪ J') ^ 2 = blockDiam C J ^ 2 + blockDiam C J' ^ 2 := by
  rw [blockDiam_sq_eq_sum (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i),
    blockDiam_sq_eq_sum (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i),
    blockDiam_sq_eq_sum (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i), Finset.sum_union h]
/-- Monotonicity `D_J ≤ D_{J'}` of block diameters under `J ⊆ J'`. -/
theorem blockDiam_mono {C : ∀ i, Set (H i)} {J J' : Finset I}
    (hC_ne : ∀ i ∈ J', (C i).Nonempty) (hC_bdd : ∀ i ∈ J', Bornology.IsBounded (C i))
    (h : J ⊆ J') : blockDiam C J ≤ blockDiam C J' := by
  rw [← sq_le_sq₀ (blockDiam_nonneg C J) (blockDiam_nonneg C J'),
    blockDiam_sq_eq_sum (fun i hi ↦ hC_ne i (h hi)) (fun i hi ↦ hC_bdd i (h hi)),
    blockDiam_sq_eq_sum hC_ne hC_bdd]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _
/-- Every block diameter `D_J` is bounded above by the full product diameter `D`. -/
theorem blockDiam_le_fullDiam {C : ∀ i, Set (H i)} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (J : Finset I) :
    blockDiam C J ≤ fullDiam C := by
  rw [fullDiam_eq_blockDiam_univ]
  exact blockDiam_mono (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i) (Finset.subset_univ J)
/-- Norm bound `‖u - v‖ ≤ fullDiam C` for `u, v ∈ partialProdSet C J` on nonempty bounded sets. -/
theorem norm_sub_le_fullDiam_of_mem_partialProdSet {C : ∀ i, Set (H i)} {J : Finset I}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    {u v : PiLp 2 H} (hu : u ∈ partialProdSet C J) (hv : v ∈ partialProdSet C J) :
    ‖u - v‖ ≤ fullDiam C :=
  (norm_sub_le_blockDiam (fun i _ ↦ hC_bdd i) hu hv).trans (blockDiam_le_fullDiam hC_ne hC_bdd J)

end Diameters

end Papers.arxiv_2409_06931

end

end
