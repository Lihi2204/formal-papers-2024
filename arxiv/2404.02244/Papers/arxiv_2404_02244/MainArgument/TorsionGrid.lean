module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.MainArgument.MutualInfoBound

/-!
# Torsion Grid Construction and Pairwise Mutual Information Bounds

Formalization of the Section 5.2 torsion-grid setup, pairwise conditional mutual information
bounds, and Ruzsa calculus estimates for $W$ and $Z_2$ from `arXiv:2404.02244v2`:
- `Papers.arxiv_2404_02244.GridΩ`, `Papers.arxiv_2404_02244.gridPMF`,
  `Papers.arxiv_2404_02244.gridTotalSum` ($W$), `Papers.arxiv_2404_02244.gridZ1` ($Z_1$),
  `Papers.arxiv_2404_02244.gridZ2` ($Z_2$), `Papers.arxiv_2404_02244.gridZ3` ($Z_3$),
  `Papers.arxiv_2404_02244.gridRowSum` ($P_i$), `Papers.arxiv_2404_02244.gridColSum` ($Q_j$),
  and `Papers.arxiv_2404_02244.gridDiagSum` ($R_r$) (`\eqref{pqr-defs}`, `\eqref{eq:is-fn}`).
- `Papers.arxiv_2404_02244.gridZ1_add_gridZ2_add_gridZ3_eq_zero`: the $m$-torsion identity
  $Z_1 + Z_2 + Z_3 = 0$ (`\eqref{eq:sum-zero}`).
- `Papers.arxiv_2404_02244.gridZ1_mem_iterSumSet`,
  `Papers.arxiv_2404_02244.gridZ2_mem_iterSumSet`,
  `Papers.arxiv_2404_02244.gridZ3_mem_iterSumSet`, and
  `Papers.arxiv_2404_02244.gridZ2_support_subset`: containment of $Z_1, Z_2, Z_3$ in $m^3 S$.
- `Papers.arxiv_2404_02244.grid_pairwise_condMutualInfo_le`: pairwise conditional mutual
  information bounds $\mathbf{I}[Z_a : Z_b \mid W] \le 2 m (2m + 1) \eta k$
  (`Proposition \label{prop:52}`).
- `Papers.arxiv_2404_02244.ruzsa_w_z_bounds`: Ruzsa calculus estimates for $W$ and $Z_2$
  (`Lemma \label{lem:ruzsa-w-z}`).

## Source correspondence
- `main.tex`: Section 5.2 (`\eqref{pqr-defs}`, `\eqref{eq:is-fn}`,
  `\eqref{eq:sum-zero}`, `Proposition \label{prop:52}`, and `Lemma \label{lem:ruzsa-w-z}`).

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section TorsionGridCarriers

variable {G : Type*}

/-- Canonical equivalence `Fin m ≃ ZMod m` for `2 ≤ m`. -/
def finEquivZMod {m : ℕ} (hm : 2 ≤ m) : Fin m ≃ ZMod m where
  toFun i := (i.1 : ZMod m)
  invFun x := ⟨x.val, @ZMod.val_lt m ⟨by omega⟩ x⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv x := @ZMod.natCast_zmod_val m ⟨by omega⟩ x

/-- Forward application of `finEquivZMod`. -/
@[simp] theorem finEquivZMod_apply {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    finEquivZMod hm i = (i.1 : ZMod m) := by
  rfl

/-- Inverse application of `finEquivZMod`. -/
theorem finEquivZMod_symm_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : ZMod m) :
    (finEquivZMod hm).symm x = ⟨x.val, x.val_lt⟩ := by
  rfl

/-- Sample space `(ZMod m × ZMod m) → G` for the `m × m` independent torsion grid. -/
abbrev GridΩ (m : ℕ) (G : Type*) : Type _ := (ZMod m × ZMod m) → G

/-- Product probability mass function on `GridΩ m G` where coordinate `(i, j)` has law
`p ((finEquivZMod hm).symm i)`. -/
noncomputable def gridPMF {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i)) : PMF (GridΩ m G) := by
  let _ : NeZero m := ⟨by omega⟩
  exact prodFinsetPMF (fun ij : ZMod m × ZMod m ↦ hp ((finEquivZMod hm).symm ij.1))

/-- Definitional unfolding of `gridPMF`. -/
theorem gridPMF_def {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i)) :
    gridPMF hm hp =
      prodFinsetPMF (fun ij : ZMod m × ZMod m ↦ hp ((finEquivZMod hm).symm ij.1)) := by
  rfl

/-- `gridPMF` has finite support. -/
lemma gridPMF_isFinSupp {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i)) :
    IsFinSupp (gridPMF hm hp) := by
  let _ : NeZero m := ⟨by omega⟩
  exact isFinSupp_prodFinsetPMF _

/-- Coordinate projection `Y_{i,j}(ω) = ω (i, j)` on `GridΩ m G`. -/
def gridCoord {m : ℕ} (i j : ZMod m) (ω : GridΩ m G) : G := ω (i, j)

/-- Definitional unfolding of `gridCoord`. -/
theorem gridCoord_def {m : ℕ} (i j : ZMod m) :
    (gridCoord i j : GridΩ m G → G) = fun ω ↦ ω (i, j) := by
  rfl

/-- Pointwise evaluation of `gridCoord`. -/
@[simp] theorem gridCoord_apply {m : ℕ} (i j : ZMod m) (ω : GridΩ m G) :
    gridCoord i j ω = ω (i, j) := by
  rfl

private lemma gridCoord_mem_support {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S)
    {ω : GridΩ m G} (hω : ω ∈ (gridPMF hm hp).support) (i j : ZMod m) :
    gridCoord i j ω ∈ S := by
  let _ : NeZero m := ⟨by omega⟩
  rw [PMF.mem_support_iff, gridPMF_def, prodFinsetPMF_apply] at hω
  exact hp_supp _ ((p _).mem_support_iff _ |>.2 fun h0 ↦
    hω (Finset.prod_eq_zero (Finset.mem_univ (i, j)) h0))

end TorsionGridCarriers

section TorsionGrid

variable {G : Type*} [AddCommGroup G]

/-- Total sum $W = \sum_{i, j \in \mathbb{Z}/m\mathbb{Z}} Y_{i,j}$ on `GridΩ m G`. -/
def gridTotalSum {m : ℕ} (hm : 2 ≤ m) (ω : GridΩ m G) : G := by
  let _ : NeZero m := ⟨by omega⟩
  exact ∑ i : ZMod m, ∑ j : ZMod m, gridCoord i j ω

/-- Definitional unfolding of `gridTotalSum`. -/
theorem gridTotalSum_def {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (gridTotalSum hm : GridΩ m G → G) =
      fun ω ↦ ∑ i : ZMod m, ∑ j : ZMod m, gridCoord i j ω := by
  rfl

/-- Pointwise evaluation of `gridTotalSum`. -/
theorem gridTotalSum_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ω : GridΩ m G) :
    gridTotalSum hm ω = ∑ i : ZMod m, ∑ j : ZMod m, gridCoord i j ω := by
  rfl

/-- Linear form $Z_1 = \sum_{i, j \in \mathbb{Z}/m\mathbb{Z}} i Y_{i,j}$ on `GridΩ m G`. -/
def gridZ1 {m : ℕ} (hm : 2 ≤ m) (ω : GridΩ m G) : G := by
  let _ : NeZero m := ⟨by omega⟩
  exact ∑ i : ZMod m, ∑ j : ZMod m, (i.val : ℤ) • gridCoord i j ω

/-- Definitional unfolding of `gridZ1`. -/
theorem gridZ1_def {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (gridZ1 hm : GridΩ m G → G) =
      fun ω ↦ ∑ i : ZMod m, ∑ j : ZMod m, (i.val : ℤ) • gridCoord i j ω := by
  rfl

/-- Pointwise evaluation of `gridZ1`. -/
theorem gridZ1_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ω : GridΩ m G) :
    gridZ1 hm ω = ∑ i : ZMod m, ∑ j : ZMod m, (i.val : ℤ) • gridCoord i j ω := by
  rfl

/-- Linear form $Z_2 = \sum_{i, j \in \mathbb{Z}/m\mathbb{Z}} j Y_{i,j}$ on `GridΩ m G`. -/
def gridZ2 {m : ℕ} (hm : 2 ≤ m) (ω : GridΩ m G) : G := by
  let _ : NeZero m := ⟨by omega⟩
  exact ∑ i : ZMod m, ∑ j : ZMod m, (j.val : ℤ) • gridCoord i j ω

/-- Definitional unfolding of `gridZ2`. -/
theorem gridZ2_def {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (gridZ2 hm : GridΩ m G → G) =
      fun ω ↦ ∑ i : ZMod m, ∑ j : ZMod m, (j.val : ℤ) • gridCoord i j ω := by
  rfl

/-- Pointwise evaluation of `gridZ2`. -/
theorem gridZ2_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ω : GridΩ m G) :
    gridZ2 hm ω = ∑ i : ZMod m, ∑ j : ZMod m, (j.val : ℤ) • gridCoord i j ω := by
  rfl

/-- Linear form $Z_3 = \sum_{i, j \in \mathbb{Z}/m\mathbb{Z}} (-i-j) Y_{i,j}$ on `GridΩ m G`. -/
def gridZ3 {m : ℕ} (hm : 2 ≤ m) (ω : GridΩ m G) : G := by
  let _ : NeZero m := ⟨by omega⟩
  exact ∑ i : ZMod m, ∑ j : ZMod m, ((-i - j).val : ℤ) • gridCoord i j ω

/-- Definitional unfolding of `gridZ3`. -/
theorem gridZ3_def {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (gridZ3 hm : GridΩ m G → G) =
      fun ω ↦ ∑ i : ZMod m, ∑ j : ZMod m, ((-i - j).val : ℤ) • gridCoord i j ω := by
  rfl

/-- Pointwise evaluation of `gridZ3`. -/
theorem gridZ3_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ω : GridΩ m G) :
    gridZ3 hm ω = ∑ i : ZMod m, ∑ j : ZMod m, ((-i - j).val : ℤ) • gridCoord i j ω := by
  rfl

/-- Row sum $P_i = \sum_{j \in \mathbb{Z}/m\mathbb{Z}} Y_{i,j}$ on `GridΩ m G`
(`\eqref{pqr-defs}`). -/
def gridRowSum {m : ℕ} (hm : 2 ≤ m) (i : ZMod m) (ω : GridΩ m G) : G := by
  let _ : NeZero m := ⟨by omega⟩
  exact ∑ j : ZMod m, gridCoord i j ω

/-- Definitional unfolding of `gridRowSum`. -/
theorem gridRowSum_def {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : ZMod m) :
    (gridRowSum hm i : GridΩ m G → G) = fun ω ↦ ∑ j : ZMod m, gridCoord i j ω := by
  rfl

/-- Pointwise evaluation of `gridRowSum`. -/
theorem gridRowSum_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : ZMod m) (ω : GridΩ m G) :
    gridRowSum hm i ω = ∑ j : ZMod m, gridCoord i j ω := by
  rfl

/-- Column sum $Q_j = \sum_{i \in \mathbb{Z}/m\mathbb{Z}} Y_{i,j}$ on `GridΩ m G`
(`\eqref{pqr-defs}`). -/
def gridColSum {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) (ω : GridΩ m G) : G := by
  let _ : NeZero m := ⟨by omega⟩
  exact ∑ i : ZMod m, gridCoord i j ω

/-- Definitional unfolding of `gridColSum`. -/
theorem gridColSum_def {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : ZMod m) :
    (gridColSum hm j : GridΩ m G → G) = fun ω ↦ ∑ i : ZMod m, gridCoord i j ω := by
  rfl

/-- Pointwise evaluation of `gridColSum`. -/
theorem gridColSum_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : ZMod m) (ω : GridΩ m G) :
    gridColSum hm j ω = ∑ i : ZMod m, gridCoord i j ω := by
  rfl

/-- Diagonal sum $R_r = \sum_{i \in \mathbb{Z}/m\mathbb{Z}} Y_{i, -r-i}$ on `GridΩ m G`
(`\eqref{pqr-defs}`). -/
def gridDiagSum {m : ℕ} (hm : 2 ≤ m) (r : ZMod m) (ω : GridΩ m G) : G := by
  let _ : NeZero m := ⟨by omega⟩
  exact ∑ i : ZMod m, gridCoord i (-r - i) ω

/-- Definitional unfolding of `gridDiagSum`. -/
theorem gridDiagSum_def {m : ℕ} [NeZero m] (hm : 2 ≤ m) (r : ZMod m) :
    (gridDiagSum hm r : GridΩ m G → G) = fun ω ↦ ∑ i : ZMod m, gridCoord i (-r - i) ω := by
  rfl

/-- Pointwise evaluation of `gridDiagSum`. -/
theorem gridDiagSum_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m) (r : ZMod m) (ω : GridΩ m G) :
    gridDiagSum hm r ω = ∑ i : ZMod m, gridCoord i (-r - i) ω := by
  rfl

private lemma zmod_natCast_zsmul_eq_zero {m : ℕ} (hm : 2 ≤ m)
    (htors : ∀ g : G, m • g = 0) {n : ℕ} (hn : (n : ZMod m) = 0) (g : G) :
    (n : ℤ) • g = 0 := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨q, rfl⟩ := (ZMod.natCast_eq_zero_iff n m).mp hn
  rw [natCast_zsmul, mul_nsmul, htors g, smul_zero]

/-- Identical torsion sum relation $Z_1 + Z_2 + Z_3 = 0$ (`\eqref{eq:sum-zero}`). -/
theorem gridZ1_add_gridZ2_add_gridZ3_eq_zero {m : ℕ} (hm : 2 ≤ m)
    (htors : ∀ g : G, m • g = 0) (ω : GridΩ m G) :
    gridZ1 hm ω + gridZ2 hm ω + gridZ3 hm ω = 0 := by
  let _ : NeZero m := ⟨by omega⟩
  rw [gridZ1_apply, gridZ2_apply, gridZ3_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← add_zsmul, ← add_zsmul]
  have hcast : (((i.val + j.val + (-i - j).val : ℕ) : ZMod m)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel
  have hsum_cast : (i.val : ℤ) + (j.val : ℤ) + ((-i - j).val : ℤ) =
      ((i.val + j.val + (-i - j).val : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hsum_cast]
  exact zmod_natCast_zsmul_eq_zero hm htors hcast (gridCoord i j ω)

/-- Identity $Z_1 = \sum_{i \in \mathbb{Z}/m\mathbb{Z}} i P_i$ (`\eqref{eq:is-fn}`). -/
theorem gridZ1_eq_sum_gridRowSum {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ω : GridΩ m G) :
    gridZ1 hm ω = ∑ i : ZMod m, (i.val : ℤ) • gridRowSum hm i ω := by
  rw [gridZ1_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gridRowSum_apply, Finset.smul_sum]

/-- Identity $Z_2 = \sum_{j \in \mathbb{Z}/m\mathbb{Z}} j Q_j$ (`\eqref{eq:is-fn}`). -/
theorem gridZ2_eq_sum_gridColSum {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ω : GridΩ m G) :
    gridZ2 hm ω = ∑ j : ZMod m, (j.val : ℤ) • gridColSum hm j ω := by
  rw [gridZ2_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gridColSum_apply, Finset.smul_sum]

/-- Identity $Z_3 = \sum_{r \in \mathbb{Z}/m\mathbb{Z}} r R_r$ (`\eqref{eq:is-fn}`). -/
theorem gridZ3_eq_sum_gridDiagSum {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ω : GridΩ m G) :
    gridZ3 hm ω = ∑ r : ZMod m, (r.val : ℤ) • gridDiagSum hm r ω := by
  rw [gridZ3_apply]
  simp_rw [gridDiagSum_apply, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_bij (fun (j : ZMod m) _ ↦ -i - j) (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ sub_right_inj.mp h)
    (fun r _ ↦ ⟨-r - i, Finset.mem_univ _, by abel⟩)
    (fun j _ ↦ by rw [show -(-i - j) - i = j by abel])

private lemma zmod_weighted_sum_mem_iterSumSet {m : ℕ} [NeZero m]
    {S : Set G} (h0 : (0 : G) ∈ S) {ω : GridΩ m G}
    (hω : ∀ i j : ZMod m, gridCoord i j ω ∈ S) (c : ZMod m → ZMod m → ZMod m) :
    (∑ i : ZMod m, ∑ j : ZMod m, ((c i j).val : ℤ) • gridCoord i j ω) ∈
      iterSumSet (m ^ 3) S := by
  have hterm : ∀ i j : ZMod m,
      ((c i j).val : ℤ) • gridCoord i j ω ∈ iterSumSet m S := fun i j ↦ by
    rw [natCast_zsmul]
    exact iterSumSet_mono_nat h0 (le_of_lt (c i j).val_lt)
      (nsmul_mem_iterSumSet (c i j).val (hω i j))
  have hrow : ∀ i : ZMod m,
      (∑ j : ZMod m, ((c i j).val : ℤ) • gridCoord i j ω) ∈ iterSumSet (m * m) S := fun i ↦ by
    have h1 := sum_mem_iterSumSet Finset.univ fun j _ ↦ hterm i j
    rwa [Finset.card_univ, ZMod.card m] at h1
  have hall := sum_mem_iterSumSet Finset.univ fun i _ ↦ hrow i
  rw [Finset.card_univ, ZMod.card m, ← mul_assoc, show m * m * m = m ^ 3 by ring] at hall
  exact hall

/-- `Z₁` takes values in `m^3 S` on the support of `gridPMF`. -/
theorem gridZ1_mem_iterSumSet {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S) (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S)
    {ω : GridΩ m G} (hω : ω ∈ (gridPMF hm hp).support) :
    gridZ1 hm ω ∈ iterSumSet (m ^ 3) S := by
  let _ : NeZero m := ⟨by omega⟩
  rw [gridZ1_apply]
  exact zmod_weighted_sum_mem_iterSumSet h0 (gridCoord_mem_support hm hp hp_supp hω)
    (fun i _ ↦ i)

/-- `Z₂` takes values in `m^3 S` on the support of `gridPMF`. -/
theorem gridZ2_mem_iterSumSet {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S) (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S)
    {ω : GridΩ m G} (hω : ω ∈ (gridPMF hm hp).support) :
    gridZ2 hm ω ∈ iterSumSet (m ^ 3) S := by
  let _ : NeZero m := ⟨by omega⟩
  rw [gridZ2_apply]
  exact zmod_weighted_sum_mem_iterSumSet h0 (gridCoord_mem_support hm hp hp_supp hω)
    (fun _ j ↦ j)

/-- `Z₃` takes values in `m^3 S` on the support of `gridPMF`. -/
theorem gridZ3_mem_iterSumSet {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S) (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S)
    {ω : GridΩ m G} (hω : ω ∈ (gridPMF hm hp).support) :
    gridZ3 hm ω ∈ iterSumSet (m ^ 3) S := by
  let _ : NeZero m := ⟨by omega⟩
  rw [gridZ3_apply]
  exact zmod_weighted_sum_mem_iterSumSet h0 (gridCoord_mem_support hm hp hp_supp hω)
    (fun i j ↦ -i - j)

/-- The pushforward law of `Z₁` under `gridPMF` is supported in `m^3 S`. -/
theorem gridZ1_support_subset {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S) (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S) :
    (((gridPMF hm hp).map (gridZ1 hm)).support : Set G) ⊆ iterSumSet (m ^ 3) S := by
  intro z hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨ω, hω, rfl⟩ := hz
  exact gridZ1_mem_iterSumSet hm hp h0 hp_supp hω

/-- The pushforward law of `Z₂` under `gridPMF` is supported in `m^3 S`. -/
theorem gridZ2_support_subset {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S) (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S) :
    (((gridPMF hm hp).map (gridZ2 hm)).support : Set G) ⊆ iterSumSet (m ^ 3) S := by
  intro z hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨ω, hω, rfl⟩ := hz
  exact gridZ2_mem_iterSumSet hm hp h0 hp_supp hω

/-- The pushforward law of `Z₃` under `gridPMF` is supported in `m^3 S`. -/
theorem gridZ3_support_subset {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S) (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S) :
    (((gridPMF hm hp).map (gridZ3 hm)).support : Set G) ⊆ iterSumSet (m ^ 3) S := by
  intro z hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨ω, hω, rfl⟩ := hz
  exact gridZ3_mem_iterSumSet hm hp h0 hp_supp hω

private lemma grid_reindexed_condMutualInfo_le {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S)
    (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S)
    {η k : ℝ} (hη : 0 < η) (hk : k = multidistPMF p)
    (hno : NoMultidistDecrement p S η k)
    (Φ : Fin m × Fin m ≃ ZMod m × ZMod m)
    (hΦ_col : ∀ b : Fin m, ∃ σ : Equiv.Perm (Fin m),
      ∀ a : Fin m, (Φ (a, b)).1 = finEquivZMod hm (σ a)) :
    condMutualInfoRV (gridPMF hm hp)
      (fun ω (b : Fin m) ↦ ∑ a : Fin m, gridCoord (Φ (a, b)).1 (Φ (a, b)).2 ω)
      (fun ω (a : Fin m) ↦ ∑ b : Fin m, gridCoord (Φ (a, b)).1 (Φ (a, b)).2 ω)
      (gridTotalSum hm) ≤
      2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k := by
  let hq : ∀ ij : ZMod m × ZMod m, IsFinSupp (p ((finEquivZMod hm).symm ij.1)) :=
    fun ij ↦ hp ((finEquivZMod hm).symm ij.1)
  let X' : Fin m → Fin m → GridΩ m G → G := fun a b ω ↦
    gridCoord (Φ (a, b)).1 (Φ (a, b)).2 ω
  have hInd : AreJointlyIndepRV (gridPMF hm hp) (fun q : Fin m × Fin m ↦ X' q.1 q.2) := by
    have hbase : AreJointlyIndepRV (gridPMF hm hp)
        (fun ij : ZMod m × ZMod m ↦ fun ω : GridΩ m G ↦ ω ij) := by
      rw [gridPMF_def]
      exact areJointlyIndepRV_prodFinsetPMF hq
    exact hbase.reindex Φ
  have hcol : ∀ b : Fin m, ∃ σ : Equiv.Perm (Fin m),
      ∀ a : Fin m, (gridPMF hm hp).map (X' a b) = p (σ a) := fun b ↦ by
    obtain ⟨σ, hσ⟩ := hΦ_col b
    refine ⟨σ, fun a ↦ ?_⟩
    have h1 := prodFinsetPMF_map_eval hq (Φ (a, b))
    rw [← gridPMF_def hm hp, hσ a, Equiv.symm_apply_apply] at h1
    exact h1
  have hsum_tot : (fun ω : GridΩ m G ↦ ∑ a : Fin m, ∑ b : Fin m, X' a b ω) =
      gridTotalSum hm := by
    funext ω
    rw [gridTotalSum_apply]
    dsimp only [X', gridCoord]
    rw [← Fintype.sum_prod_type', Equiv.sum_comp Φ (fun ij : ZMod m × ZMod m ↦ ω ij),
      Fintype.sum_prod_type]
  have hkey := (key_mutualInfo_bound hm hp h0 hp_supp hη hk hno
    (gridPMF_isFinSupp hm hp) hInd hcol).2
  rwa [hsum_tot] at hkey

/-- **Pairwise conditional mutual information bounds on the torsion grid**
(`Proposition \label{prop:52}`):
$\mathbf{I}[Z_1 : Z_2 \mid W], \mathbf{I}[Z_2 : Z_3 \mid W], \mathbf{I}[Z_1 : Z_3 \mid W] \le
2 m (2m + 1) \eta k$. -/
theorem grid_pairwise_condMutualInfo_le {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S)
    (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S)
    {η k : ℝ} (hη : 0 < η) (hk : k = multidistPMF p)
    (hno : NoMultidistDecrement p S η k) :
    condMutualInfoRV (gridPMF hm hp) (gridZ1 hm) (gridZ2 hm) (gridTotalSum hm) ≤
      2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k ∧
    condMutualInfoRV (gridPMF hm hp) (gridZ2 hm) (gridZ3 hm) (gridTotalSum hm) ≤
      2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k ∧
    condMutualInfoRV (gridPMF hm hp) (gridZ1 hm) (gridZ3 hm) (gridTotalSum hm) ≤
      2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k := by
  let _ : NeZero m := ⟨by omega⟩
  let e := finEquivZMod hm
  let P_grid := gridPMF hm hp
  have hP_grid : IsFinSupp P_grid := gridPMF_isFinSupp hm hp
  let fZ1 : (Fin m → G) → G := fun v ↦ ∑ a : Fin m, ((e a).val : ℤ) • v a
  let fZ2 : (Fin m → G) → G := fun v ↦ ∑ b : Fin m, ((e b).val : ℤ) • v b
  let fZ3 : (Fin m → G) → G := fun v ↦ ∑ a : Fin m, ((-e a).val : ℤ) • v a
  have hZ1_comp : gridZ1 hm = fZ1 ∘ (fun ω (a : Fin m) ↦ gridRowSum hm (e a) ω) := by
    funext ω
    rw [gridZ1_eq_sum_gridRowSum hm ω]
    dsimp only [Function.comp_apply, fZ1]
    exact (Equiv.sum_comp e (fun i : ZMod m ↦ (i.val : ℤ) • gridRowSum hm i ω)).symm
  have hZ2_comp : gridZ2 hm = fZ2 ∘ (fun ω (b : Fin m) ↦ gridColSum hm (e b) ω) := by
    funext ω
    rw [gridZ2_eq_sum_gridColSum hm ω]
    dsimp only [Function.comp_apply, fZ2]
    exact (Equiv.sum_comp e (fun j : ZMod m ↦ (j.val : ℤ) • gridColSum hm j ω)).symm
  have hZ3_comp : gridZ3 hm = fZ3 ∘ (fun ω (a : Fin m) ↦ gridDiagSum hm (-e a) ω) := by
    funext ω
    rw [gridZ3_eq_sum_gridDiagSum hm ω]
    dsimp only [Function.comp_apply, fZ3]
    rw [Equiv.sum_comp e (fun r : ZMod m ↦ ((-r).val : ℤ) • gridDiagSum hm (-r) ω)]
    exact Finset.sum_bij (fun (r : ZMod m) _ ↦ -r) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ neg_injective h) (fun r _ ↦ ⟨-r, Finset.mem_univ _, neg_neg r⟩)
      (fun r _ ↦ by rw [neg_neg])
  have hstep_comp : ∀ (Z_A Z_B : GridΩ m G → G) (U_A U_B : GridΩ m G → Fin m → G)
      (gA gB : (Fin m → G) → G) (_ : Z_A = gA ∘ U_A) (_ : Z_B = gB ∘ U_B)
      (Φ : Fin m × Fin m ≃ ZMod m × ZMod m)
      (_ : ∀ b : Fin m, ∃ σ : Equiv.Perm (Fin m),
        ∀ a : Fin m, (Φ (a, b)).1 = finEquivZMod hm (σ a))
      (_ : (fun ω (b : Fin m) ↦ ∑ a : Fin m, gridCoord (Φ (a, b)).1 (Φ (a, b)).2 ω) = U_A)
      (_ : (fun ω (a : Fin m) ↦ ∑ b : Fin m, gridCoord (Φ (a, b)).1 (Φ (a, b)).2 ω) = U_B),
      condMutualInfoRV P_grid Z_A Z_B (gridTotalSum hm) ≤
        2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k := by
    intro Z_A Z_B U_A U_B gA gB hZA hZB Φ hΦ hcol hrow
    have hkey := grid_reindexed_condMutualInfo_le hm hp h0 hp_supp hη hk hno Φ hΦ
    have hdp := condMutualInfoRV_comp_le_of_isFinSupp hP_grid U_A U_B (gridTotalSum hm) gA gB
    rw [← hZA, ← hZB] at hdp
    rw [hcol, hrow] at hkey
    exact hdp.trans hkey
  have h12 : condMutualInfoRV P_grid (gridZ1 hm) (gridZ2 hm) (gridTotalSum hm) ≤
      2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k := by
    let Φ₁ : Fin m × Fin m ≃ ZMod m × ZMod m :=
      { toFun := fun q ↦ (e q.1, e q.2)
        invFun := fun ij ↦ (e.symm ij.1, e.symm ij.2)
        left_inv := fun q ↦ Prod.ext (e.symm_apply_apply q.1) (e.symm_apply_apply q.2)
        right_inv := fun ij ↦ Prod.ext (e.apply_symm_apply ij.1) (e.apply_symm_apply ij.2) }
    rw [condMutualInfoRV_comm P_grid hP_grid]
    refine hstep_comp (gridZ2 hm) (gridZ1 hm) _ _ fZ2 fZ1 hZ2_comp hZ1_comp Φ₁
      (fun _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl⟩) ?_ ?_
    · funext ω b
      rw [gridColSum_apply]
      simp only [Φ₁, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e (fun i : ZMod m ↦ gridCoord i (e b) ω)
    · funext ω a
      rw [gridRowSum_apply]
      simp only [Φ₁, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e (fun j : ZMod m ↦ gridCoord (e a) j ω)
  have h23 : condMutualInfoRV P_grid (gridZ2 hm) (gridZ3 hm) (gridTotalSum hm) ≤
      2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k := by
    let Φ₂ : Fin m × Fin m ≃ ZMod m × ZMod m :=
      { toFun := fun q ↦ (e q.1 - e q.2, e q.2)
        invFun := fun ij ↦ (e.symm (ij.1 + ij.2), e.symm ij.2)
        left_inv := fun q ↦ by
          dsimp only; rw [sub_add_cancel, e.symm_apply_apply, e.symm_apply_apply]
        right_inv := fun ij ↦ by
          dsimp only; rw [e.apply_symm_apply, e.apply_symm_apply, add_sub_cancel_right] }
    refine hstep_comp (gridZ2 hm) (gridZ3 hm) _ _ fZ2 fZ3 hZ2_comp hZ3_comp Φ₂ (fun b ↦
      ⟨{ toFun := fun a ↦ e.symm (e a - e b)
         invFun := fun a ↦ e.symm (e a + e b)
         left_inv := fun a ↦ by
           dsimp only; rw [e.apply_symm_apply, sub_add_cancel, e.symm_apply_apply]
         right_inv := fun a ↦ by
           dsimp only; rw [e.apply_symm_apply, add_sub_cancel_right, e.symm_apply_apply] },
       fun a ↦ by simp only [Φ₂, Equiv.coe_fn_mk]; rw [e.apply_symm_apply]⟩) ?_ ?_
    · funext ω b
      rw [gridColSum_apply]
      simp only [Φ₂, Equiv.coe_fn_mk]
      rw [Equiv.sum_comp e (fun i : ZMod m ↦ gridCoord (i - e b) (e b) ω)]
      exact Finset.sum_bij (fun (i : ZMod m) _ ↦ i - e b) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun i _ ↦ ⟨i + e b, Finset.mem_univ _, add_sub_cancel_right i (e b)⟩) (fun _ _ ↦ rfl)
    · funext ω a
      rw [gridDiagSum_apply]
      simp only [Φ₂, Equiv.coe_fn_mk]
      rw [Equiv.sum_comp e (fun j : ZMod m ↦ gridCoord (e a - j) j ω)]
      exact Finset.sum_bij (fun (j : ZMod m) _ ↦ e a - j) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ sub_right_inj.mp h)
        (fun i _ ↦ ⟨e a - i, Finset.mem_univ _, sub_sub_cancel (e a) i⟩)
        (fun j _ ↦ by rw [show -(-e a) - (e a - j) = j by abel])
  have h13 : condMutualInfoRV P_grid (gridZ1 hm) (gridZ3 hm) (gridTotalSum hm) ≤
      2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k := by
    let Φ₃ : Fin m × Fin m ≃ ZMod m × ZMod m :=
      { toFun := fun q ↦ (e q.1, e q.2 - e q.1)
        invFun := fun ij ↦ (e.symm ij.1, e.symm (ij.2 + ij.1))
        left_inv := fun q ↦ by
          dsimp only; rw [e.symm_apply_apply, sub_add_cancel, e.symm_apply_apply]
        right_inv := fun ij ↦ by
          dsimp only; rw [e.apply_symm_apply, e.apply_symm_apply, add_sub_cancel_right] }
    rw [condMutualInfoRV_comm P_grid hP_grid]
    refine hstep_comp (gridZ3 hm) (gridZ1 hm) _ _ fZ3 fZ1 hZ3_comp hZ1_comp Φ₃
      (fun _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl⟩) ?_ ?_
    · funext ω b
      rw [gridDiagSum_apply]
      simp only [Φ₃, Equiv.coe_fn_mk]
      rw [Equiv.sum_comp e (fun i : ZMod m ↦ gridCoord i (e b - i) ω)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [show -(-e b) - i = e b - i by abel]
    · funext ω a
      rw [gridRowSum_apply]
      simp only [Φ₃, Equiv.coe_fn_mk]
      rw [Equiv.sum_comp e (fun j : ZMod m ↦ gridCoord (e a) (j - e a) ω)]
      exact Finset.sum_bij (fun (j : ZMod m) _ ↦ j - e a) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun j _ ↦ ⟨j + e a, Finset.mem_univ _, add_sub_cancel_right j (e a)⟩) (fun _ _ ↦ rfl)
  exact ⟨h12, h23, h13⟩

/-- Joint law and independence of the column sums `gridColSum hm j` on `gridPMF hm hp`. -/
private lemma gridColSum_joint_law {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i)) :
    let S_pmf : PMF G := (prodFinsetPMF hp).map (fun x : Fin m → G ↦ ∑ i, x i)
    let hS_fin : IsFinSupp S_pmf := (isFinSupp_prodFinsetPMF hp).map _
    ((gridPMF hm hp).map fun ω j ↦ gridColSum hm j ω) =
      prodFinsetPMF (fun _ : ZMod m ↦ hS_fin) ∧
    (∀ j : ZMod m, (gridPMF hm hp).map (gridColSum hm j) = S_pmf) ∧
    AreJointlyIndepRV (gridPMF hm hp) (gridColSum hm) := by
  let e := finEquivZMod hm
  let P_grid := gridPMF hm hp
  let S_pmf : PMF G := (prodFinsetPMF hp).map (fun x : Fin m → G ↦ ∑ i, x i)
  let hS_fin : IsFinSupp S_pmf := (isFinSupp_prodFinsetPMF hp).map _
  have hmap_q : (P_grid.map fun ω j ↦ gridColSum hm j ω) =
      prodFinsetPMF (fun _ : ZMod m ↦ hS_fin) := by
    let q_col : ZMod m → PMF (ZMod m → G) :=
      fun _ ↦ prodFinsetPMF (fun i : ZMod m ↦ hp (e.symm i))
    have hq_col : ∀ j : ZMod m, IsFinSupp (q_col j) := fun _ ↦ isFinSupp_prodFinsetPMF _
    have hcurry : P_grid.map (fun (ω : GridΩ m G) (j : ZMod m) (i : ZMod m) ↦ ω (i, j)) =
        prodFinsetPMF hq_col := by
      refine PMF.ext fun g ↦ ?_
      rw [PMF.map_apply,
        tsum_eq_single (fun ij : ZMod m × ZMod m ↦ g ij.2 ij.1) (fun ω hω ↦ by
          have hne : g ≠ fun j i ↦ ω (i, j) := fun heq ↦ hω (funext fun ij ↦
            (congrFun (congrFun heq ij.2) ij.1).symm)
          simp [hne])]
      simp only [↓reduceIte, P_grid, gridPMF_def, prodFinsetPMF_apply, q_col]
      rw [Fintype.prod_prod_type, Finset.prod_comm]
    have hcomp : (fun ω j ↦ gridColSum hm j ω) =
        (fun (f : ZMod m → ZMod m → G) (j : ZMod m) ↦ ∑ i : ZMod m, f j i) ∘
          (fun (ω : GridΩ m G) (j : ZMod m) (i : ZMod m) ↦ ω (i, j)) := by
      funext ω j
      simp [gridColSum_apply]
    rw [hcomp, ← PMF.map_comp, hcurry, prodFinsetPMF_map_coord hq_col]
    congr 1; funext j
    let eCol : (Fin m → G) ≃ (ZMod m → G) := Equiv.piCongrLeft' (fun _ ↦ G) e
    have hq_eq : q_col j = (prodFinsetPMF hp).map eCol := by
      refine PMF.ext fun f ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (eCol.symm f) (fun x hx ↦ by
        simp [show f ≠ eCol x from fun h ↦ hx (eCol.symm_apply_eq.mpr h).symm])]
      simp only [q_col, prodFinsetPMF_apply, eCol.apply_symm_apply, ↓reduceIte]
      rw [← Equiv.prod_comp e (fun i : ZMod m ↦ p (e.symm i) (f i))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [eCol]
    rw [hq_eq, PMF.map_comp]
    congr 1; funext x
    dsimp only [Function.comp_apply]
    rw [← Equiv.sum_comp e (fun i : ZMod m ↦ eCol x i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [eCol]
  have hQ_law : ∀ j : ZMod m, P_grid.map (gridColSum hm j) = S_pmf := fun j ↦ by
    rw [show gridColSum hm j =
        (fun (f : ZMod m → G) ↦ f j) ∘ (fun ω r ↦ gridColSum hm r ω) from rfl,
      ← PMF.map_comp, hmap_q, prodFinsetPMF_map_eval]
  have hQ_joint : AreJointlyIndepRV P_grid (gridColSum hm) := by
    rw [areJointlyIndepRV_def]
    intro g
    rw [hmap_q, prodFinsetPMF_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hQ_law j]
  exact ⟨hmap_q, hQ_law, hQ_joint⟩

/-- Parts (i)–(iii) of `Lemma \label{lem:ruzsa-w-z}`: entropy bounds for `W` and `Z₂`
and mutual information bound `I[W : Z₂]`. -/
private lemma grid_entropy_W_and_Z2 {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {k : ℝ} (hk : k = multidistPMF p) :
    entropyRV (gridPMF hm hp) (gridTotalSum hm) ≤
      (2 * (m : ℝ) - 1) * k + (1 / (m : ℝ)) * ∑ i, entropyPMF (p i) ∧
    entropyRV (gridPMF hm hp) (gridZ2 hm) ≤
      (28 * ((m : ℝ) - 1) * (Real.log m / Real.log 2)) * k +
        (1 / (m : ℝ)) * ∑ i, entropyPMF (p i) ∧
    mutualInfoRV (gridPMF hm hp) (gridTotalSum hm) (gridZ2 hm) ≤
      2 * ((m : ℝ) - 1) * k := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let P_grid := gridPMF hm hp
  have hP_grid : IsFinSupp P_grid := gridPMF_isFinSupp hm hp
  let S_pmf : PMF G := (prodFinsetPMF hp).map (fun x : Fin m → G ↦ ∑ i, x i)
  have hS_fin : IsFinSupp S_pmf := (isFinSupp_prodFinsetPMF hp).map _
  obtain ⟨hmap_q, hQ_law, hQ_joint⟩ := gridColSum_joint_law hm hp
  have hS_ent : entropyPMF S_pmf = k + (1 / (m : ℝ)) * ∑ i, entropyPMF (p i) := by
    rw [hk, multidistPMF_eq hp, Fintype.card_fin]; ring
  have hS_self_dist : ruzsaDistPMF S_pmf S_pmf ≤ 2 * k := by
    have h1 := ruzsaDistPMF_sum_neg_le_two_mul_multidist (by simpa using hm) hp
    rwa [← hk] at h1
  have hk_nonneg : 0 ≤ k := by rw [hk]; exact multidistPMF_nonneg hp
  have hQ_indep_pair : ∀ {j₁ j₂ : ZMod m}, j₁ ≠ j₂ →
      AreIndepRV P_grid (gridColSum hm j₁) (gridColSum hm j₂) := fun hne ↦
    hQ_joint.indep_eval_finset hP_grid (s := {_}) (by simp [hne]) id
      (fun v : ({_} : Finset (ZMod m)) → G ↦ v ⟨_, Finset.mem_singleton_self _⟩)
  have hQ_dist : ∀ {j₁ j₂ : ZMod m}, j₁ ≠ j₂ →
      ruzsaDistRV P_grid (gridColSum hm j₁) P_grid (gridColSum hm j₂) ≤ 2 * k := fun _ ↦ by
    rw [ruzsaDistRV_def, hQ_law _, hQ_law _]
    exact hS_self_dist
  have hQ_opt_sub : ∀ (j₀ : ZMod m) (s : Finset (ZMod m)), j₀ ∉ s →
      AreJointlyIndepRV P_grid
        (fun u : Option s ↦ Option.elim u (gridColSum hm j₀) (fun j ↦ gridColSum hm j.1)) := by
    intro j₀ s hj₀
    have hsum : AreJointlyIndepRV P_grid
        (Sum.elim (fun _ : Unit ↦ gridColSum hm j₀) (fun j : s ↦ gridColSum hm j.1)) := by
      let ψ : Unit ⊕ s → ZMod m := fun u ↦ match u with | Sum.inl () => j₀ | Sum.inr j => j.1
      rw [areJointlyIndepRV_def]
      intro g
      have hcomp' : (fun ω (u : Unit ⊕ s) ↦
          Sum.elim (fun _ : Unit ↦ gridColSum hm j₀) (fun j : s ↦ gridColSum hm j.1) u ω) =
          (fun (f : ZMod m → G) (u : Unit ⊕ s) ↦ f (ψ u)) ∘
            (fun ω r ↦ gridColSum hm r ω) := by
        funext ω u; rcases u with ⟨⟩ | j <;> rfl
      rw [hcomp', ← PMF.map_comp, hmap_q]
      let eSub : (Unit ⊕ s) ≃ (insert j₀ s : Finset (ZMod m)) :=
        { toFun := fun u ↦ match u with
            | Sum.inl () => ⟨j₀, Finset.mem_insert_self j₀ s⟩
            | Sum.inr j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
          invFun := fun k ↦ if hk : k.1 = j₀ then Sum.inl () else
            Sum.inr ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩
          left_inv := fun u ↦ by
            rcases u with ⟨⟩ | j
            · simp
            · simp [show j.1 ≠ j₀ from fun h ↦ hj₀ (h ▸ j.2)]
          right_inv := fun k ↦ by
            by_cases hk : k.1 = j₀
            · simp only [hk, ↓reduceDIte]
              exact Subtype.ext hk.symm
            · simp [hk] }
      have hres := prodFinsetPMF_map_equiv_subset (fun _ : ZMod m ↦ hS_fin) eSub
      have hcomp_ψ : ((prodFinsetPMF (fun _ : ZMod m ↦ hS_fin)).map
          (fun (f : ZMod m → G) (u : Unit ⊕ s) ↦ f (ψ u))) =
          prodFinsetPMF (fun _ : Unit ⊕ s ↦ hS_fin) := by
        convert hres using 2; funext f u; rcases u with ⟨⟩ | j <;> rfl
      rw [hcomp_ψ, prodFinsetPMF_apply, Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [Fintype.univ_punit, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr]
      dsimp only [P_grid, S_pmf]
      rw [hQ_law j₀]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hQ_law j.1]
    exact areJointlyIndepRV_option_of_indep
      ((areJointlyIndepRV_sum_elim_decomp hsum).2.2.comp (fun u ↦ u ()) id)
      (areJointlyIndepRV_sum_elim_decomp hsum).2.1
  -- (i) Entropy of W
  have hi : entropyRV P_grid (gridTotalSum hm) ≤
      (2 * (m : ℝ) - 1) * k + (1 / (m : ℝ)) * ∑ i, entropyPMF (p i) := by
    have hW_sum : gridTotalSum (G := G) hm =
        fun ω ↦ gridColSum hm 0 ω + ∑ j ∈ Finset.univ.erase (0 : ZMod m), gridColSum hm j ω := by
      funext ω
      simp_rw [gridTotalSum_apply, gridColSum_apply]
      rw [Finset.sum_comm]
      exact (Finset.add_sum_erase Finset.univ (fun j : ZMod m ↦ ∑ i : ZMod m, gridCoord i j ω)
        (Finset.mem_univ (0 : ZMod m))).symm
    have hkv := entropyRV_add_sum_sub_le hP_grid (gridColSum hm 0) (gridColSum hm)
      (Finset.univ.erase (0 : ZMod m))
      (hQ_opt_sub 0 (Finset.univ.erase (0 : ZMod m)) (Finset.notMem_erase _ _))
    rw [← hW_sum] at hkv
    have hterm : ∀ j ∈ Finset.univ.erase (0 : ZMod m),
        entropyRV P_grid (fun ω ↦ gridColSum hm 0 ω + gridColSum hm j ω) -
          entropyRV P_grid (gridColSum hm 0) ≤ 2 * k := fun j hj ↦ by
      have hne : (0 : ZMod m) ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hd := ruzsaDistRV_eq_of_indep (hQ_indep_pair hne)
      have he0 : entropyRV P_grid (gridColSum hm 0) = entropyPMF S_pmf := by
        rw [entropyRV_def, hQ_law 0]
      have hej : entropyRV P_grid (gridColSum hm j) = entropyPMF S_pmf := by
        rw [entropyRV_def, hQ_law j]
      have hdj := hQ_dist hne
      linarith only [hd, he0, hej, hdj]
    have hsum_le := Finset.sum_le_sum hterm
    have hcard : ((Finset.univ.erase (0 : ZMod m)).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card m,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_le
    have he0 : entropyRV P_grid (gridColSum hm 0) = entropyPMF S_pmf := by
      rw [entropyRV_def, hQ_law 0]
    linarith only [hkv, hsum_le, he0, hS_ent]
  -- (ii) Entropy of Z₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ge_one : 1 ≤ Real.log m / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hnatlog_le : (Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    have hlog := Real.log_le_log (pow_pos (by norm_num) _) hpow
    rwa [Real.log_pow] at hlog
  have hval_one : (1 : ZMod m).val = 1 := by
    have h1 : ((1 : ℕ) : ZMod m).val = 1 := ZMod.val_natCast_of_lt (by omega)
    simpa using h1
  have hii : entropyRV P_grid (gridZ2 hm) ≤
      (28 * ((m : ℝ) - 1) * (Real.log m / Real.log 2)) * k +
        (1 / (m : ℝ)) * ∑ i, entropyPMF (p i) := by
    let s' : Finset (ZMod m) := (Finset.univ.erase (0 : ZMod m)).erase (1 : ZMod m)
    have h01 : (0 : ZMod m) ≠ 1 := fun h ↦ by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, hval_one] at hv
      omega
    have h1_mem : (1 : ZMod m) ∈ Finset.univ.erase (0 : ZMod m) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    have hZ2_sum : gridZ2 (G := G) hm = fun ω ↦
        gridColSum hm 1 ω + ∑ j ∈ s', (j.val : ℤ) • gridColSum hm j ω := by
      funext ω
      rw [gridZ2_eq_sum_gridColSum hm ω,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod m)),
        ← Finset.add_sum_erase (Finset.univ.erase (0 : ZMod m)) _ h1_mem]
      simp [hval_one, s']
    have hopt_s' : AreJointlyIndepRV P_grid
        (fun u : Option s' ↦ Option.elim u (gridColSum hm 1)
          (fun j ↦ fun ω ↦ (j.1.val : ℤ) • gridColSum hm j.1 ω)) := by
      have hcomp := areJointlyIndepRV_comp_coord hP_grid
        (hQ_opt_sub 1 s' (Finset.notMem_erase _ _))
        (fun (u : Option s') (x : G) ↦ Option.elim u x (fun j ↦ (j.1.val : ℤ) • x))
      convert hcomp using 1
      funext u ω; cases u <;> rfl
    have hkv := entropyRV_add_sum_sub_le hP_grid (gridColSum hm 1)
      (fun j ω ↦ (j.val : ℤ) • gridColSum hm j ω) s' hopt_s'
    rw [← hZ2_sum] at hkv
    have hterm : ∀ j ∈ s',
        entropyRV P_grid (fun ω ↦ gridColSum hm 1 ω + (j.val : ℤ) • gridColSum hm j ω) -
          entropyRV P_grid (gridColSum hm 1) ≤
        (4 + 10 * (Nat.log 2 m : ℝ)) * (2 * k) := fun j hj ↦ by
      have h1j : (1 : ZMod m) ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hlin := entropyRV_sub_zsmul_sub_le_log hP_grid
        (gridColSum hm 1) (gridColSum hm j) (hQ_indep_pair h1j) (-(j.val : ℤ))
      rw [show (fun ω ↦ gridColSum hm 1 ω - (-(j.val : ℤ)) • gridColSum hm j ω) =
        (fun ω ↦ gridColSum hm 1 ω + (j.val : ℤ) • gridColSum hm j ω) from
        funext fun ω ↦ by simp [sub_eq_add_neg],
        show (-(j.val : ℤ)).natAbs = j.val by rw [Int.natAbs_neg, Int.natAbs_natCast]] at hlin
      have hlog_le : (Nat.log 2 j.val : ℝ) ≤ (Nat.log 2 m : ℝ) := by
        exact_mod_cast Nat.log_mono_right (le_of_lt j.val_lt)
      have hd_le := hQ_dist h1j
      have hd_nonneg := ruzsaDistRV_nonneg hP_grid (gridColSum hm 1) hP_grid (gridColSum hm j)
      nlinarith only [hlin, hlog_le, hd_le, hd_nonneg, hk_nonneg]
    have hsum_le := Finset.sum_le_sum hterm
    have hcard_s' : (s'.card : ℝ) = (m : ℝ) - 2 := by
      dsimp only [s']
      rw [Finset.card_erase_of_mem h1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card m, Nat.cast_sub (by omega : 1 ≤ m - 1),
        Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast; ring
    rw [Finset.sum_const, nsmul_eq_mul, hcard_s'] at hsum_le
    have he1 : entropyRV P_grid (gridColSum hm 1) = entropyPMF S_pmf := by
      rw [entropyRV_def, hQ_law 1]
    set L := Real.log m / Real.log 2
    have hm2_nonneg : (0 : ℝ) ≤ (m : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith only [this]
    have hcoeff_le : 1 + (4 + 10 * (Nat.log 2 m : ℝ)) * 2 * ((m : ℝ) - 2) ≤
        28 * ((m : ℝ) - 1) * L := by
      have h1 : (4 + 10 * (Nat.log 2 m : ℝ)) * 2 ≤ 28 * L := by
        linarith only [hnatlog_le, hL_ge_one]
      have hL_nonneg : 0 ≤ L := by linarith only [hL_ge_one]
      nlinarith only [h1, hL_ge_one, hm2_nonneg, hL_nonneg]
    have hmul_k := mul_le_mul_of_nonneg_right hcoeff_le hk_nonneg
    rw [show (1 + (4 + 10 * (Nat.log 2 m : ℝ)) * 2 * ((m : ℝ) - 2)) * k =
      k + ((m : ℝ) - 2) * ((4 + 10 * (Nat.log 2 m : ℝ)) * (2 * k)) by ring] at hmul_k
    linarith only [hkv, hsum_le, he1, hS_ent, hmul_k]
  -- (iii) Mutual information I[W : Z₂]
  have hiii : mutualInfoRV P_grid (gridTotalSum hm) (gridZ2 hm) ≤ 2 * ((m : ℝ) - 1) * k := by
    let s₀ := Finset.univ.erase (0 : ZMod m)
    let φZ2 : (s₀ → G) → G := fun v ↦ ∑ j : s₀, (j.1.val : ℤ) • v j
    have hZ2_eq : gridZ2 hm = φZ2 ∘ (fun ω (j : s₀) ↦ gridColSum hm j.1 ω) := by
      funext ω
      rw [gridZ2_eq_sum_gridColSum hm ω,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod m))]
      simp only [ZMod.val_zero, Nat.cast_zero, zero_zsmul, zero_add, Function.comp_apply, φZ2]
      exact (Finset.sum_coe_sort s₀ (fun j : ZMod m ↦ (j.val : ℤ) • gridColSum hm j ω)).symm
    have hce_le : condEntropyRV P_grid (gridTotalSum hm)
        (fun ω (j : s₀) ↦ gridColSum hm j.1 ω) ≤
        condEntropyRV P_grid (gridTotalSum hm) (gridZ2 hm) := by
      rw [hZ2_eq]
      exact condEntropyRV_le_comp_right_of_isFinSupp hP_grid _ _ φZ2
    have hce_eq : condEntropyRV P_grid (gridTotalSum hm)
        (fun ω (j : s₀) ↦ gridColSum hm j.1 ω) = entropyPMF S_pmf := by
      rw [condEntropyRV_def]
      have hjoint_inj : entropyRV P_grid
          (fun ω ↦ (gridTotalSum hm ω, fun j : s₀ ↦ gridColSum hm j.1 ω)) =
          entropyRV P_grid
            (fun ω ↦ (gridColSum hm 0 ω, fun j : s₀ ↦ gridColSum hm j.1 ω)) := by
        let ψ : G × (s₀ → G) → G × (s₀ → G) := fun p ↦ (p.1 + ∑ j : s₀, p.2 j, p.2)
        have hinj : Function.Injective ψ := fun p q h ↦ by
          have h2 : p.2 = q.2 := (Prod.mk.inj h).2
          have h1 : p.1 + ∑ j : s₀, p.2 j = q.1 + ∑ j : s₀, q.2 j := (Prod.mk.inj h).1
          rw [h2] at h1
          exact Prod.ext (add_right_cancel h1) h2
        have hcomp_ψ : (fun ω ↦ (gridTotalSum hm ω, fun j : s₀ ↦ gridColSum hm j.1 ω)) =
            ψ ∘ (fun ω ↦ (gridColSum hm 0 ω, fun j : s₀ ↦ gridColSum hm j.1 ω)) := by
          funext ω
          refine Prod.ext ?_ rfl
          dsimp only [Function.comp_apply, ψ]
          simp_rw [gridTotalSum_apply, gridColSum_apply]
          rw [Finset.sum_comm,
            ← Finset.add_sum_erase Finset.univ (fun j : ZMod m ↦ ∑ i : ZMod m, gridCoord i j ω)
              (Finset.mem_univ (0 : ZMod m)),
            Finset.sum_coe_sort s₀ (fun j : ZMod m ↦ ∑ i : ZMod m, gridCoord i j ω)]
        rw [hcomp_ψ]
        exact entropyRV_comp_of_injOn P_grid hP_grid hinj.injOn
      have hind0 := hQ_joint.indep_eval_finset hP_grid
        (Finset.notMem_erase (0 : ZMod m) Finset.univ) (fun x ↦ x) (fun x ↦ x)
      rw [hjoint_inj, hind0.entropyRV_prod hP_grid, entropyRV_def, hQ_law 0]
      ring
    have hmi_eq : mutualInfoRV P_grid (gridTotalSum hm) (gridZ2 hm) =
        entropyRV P_grid (gridTotalSum hm) -
          condEntropyRV P_grid (gridTotalSum hm) (gridZ2 hm) := by
      rw [mutualInfoRV_def, condEntropyRV_def]
      ring
    linarith only [hi, hS_ent, hce_le, hce_eq, hmi_eq]
  exact ⟨hi, hii, hiii⟩

/-- Unconditioned Ruzsa distance bound `\eqref{in-a-bit-6}` between `p i` and `Z₂` on
`gridPMF hm hp`. -/
private lemma grid_ruzsaDist_Z2_le {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i)) (i : Fin m) :
    ruzsaDistPMF (p i) ((gridPMF hm hp).map (gridZ2 hm)) ≤
      ruzsaDistPMF (p i) (p i) +
        (1 / 2 : ℝ) * (entropyRV (gridPMF hm hp) (gridZ2 hm) - entropyPMF (p i)) := by
  let _ : NeZero m := ⟨by omega⟩
  let e := finEquivZMod hm
  let P_grid := gridPMF hm hp
  have hP_grid : IsFinSupp P_grid := gridPMF_isFinSupp hm hp
  let hq : ∀ ij : ZMod m × ZMod m, IsFinSupp (p (e.symm ij.1)) :=
    fun ij ↦ hp (e.symm ij.1)
  let Y_term : (ZMod m × ZMod m) → GridΩ m G → G :=
    fun ij ω ↦ (ij.2.val : ℤ) • gridCoord ij.1 ij.2 ω
  have hbase : AreJointlyIndepRV P_grid (fun ij (ω : GridΩ m G) ↦ ω ij) := by
    rw [show P_grid = gridPMF hm hp from rfl, gridPMF_def]
    exact areJointlyIndepRV_prodFinsetPMF hq
  have hY_joint : AreJointlyIndepRV P_grid Y_term :=
    areJointlyIndepRV_comp_coord hP_grid hbase (fun ij (x : G) ↦ (ij.2.val : ℤ) • x)
  have hsum_Y : (fun ω ↦ ∑ ij ∈ Finset.univ, Y_term ij ω) = gridZ2 hm := by
    funext ω
    rw [gridZ2_apply, Fintype.sum_prod_type]
  have hlaw_1 : P_grid.map (gridCoord (e i) 1) = p i := by
    have h1 := prodFinsetPMF_map_eval hq (e i, 1)
    rw [← gridPMF_def hm hp, e.symm_apply_apply] at h1
    exact h1
  have hval_one : (1 : ZMod m).val = 1 := by
    have h1 : ((1 : ℕ) : ZMod m).val = 1 := ZMod.val_natCast_of_lt (by omega)
    simpa using h1
  let ij₂ : ZMod m × ZMod m := (e i, 1)
  have hY_ij₂ : Y_term ij₂ = gridCoord (e i) 1 := by
    funext ω
    dsimp only [Y_term, ij₂]
    rw [hval_one]
    simp
  have hcool := ruzsaDistRV_map_add_sum_le hP_grid Y_term hY_joint ij₂ id
  dsimp only [id] at hcool
  rw [hsum_Y, hY_ij₂, ruzsaDistRV_def, ruzsaDistRV_def,
    entropyRV_def P_grid (gridCoord (e i) 1), hlaw_1] at hcool
  exact hcool

/-- **Ruzsa calculus bounds for $W$ and $Z_2$ on the torsion grid** (`Lemma \label{lem:ruzsa-w-z}`):
- (i) $\mathbf{H}[W] \le (2m - 1)k + \frac{1}{m}\sum_{i=1}^m \mathbf{H}[p_i]$;
- (ii) $\mathbf{H}[Z_2] \le 28(m - 1)(\log_2 m)\,k + \frac{1}{m}\sum_{i=1}^m \mathbf{H}[p_i]$;
- (iii) $\mathbf{I}[W : Z_2] \le 2(m - 1)k$;
- (iv) $\sum_{i=1}^m \mathrm{d}[p_i; Z_2 \mid W] \le 15(m^2 \log_2 m)\,k$. -/
theorem ruzsa_w_z_bounds {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {k : ℝ} (hk : k = multidistPMF p) :
    entropyRV (gridPMF hm hp) (gridTotalSum hm) ≤
      (2 * (m : ℝ) - 1) * k + (1 / (m : ℝ)) * ∑ i, entropyPMF (p i) ∧
    entropyRV (gridPMF hm hp) (gridZ2 hm) ≤
      (28 * ((m : ℝ) - 1) * (Real.log m / Real.log 2)) * k +
        (1 / (m : ℝ)) * ∑ i, entropyPMF (p i) ∧
    mutualInfoRV (gridPMF hm hp) (gridTotalSum hm) (gridZ2 hm) ≤
      2 * ((m : ℝ) - 1) * k ∧
    ∑ i, condRuzsaDistRV (p i) id (gridPMF hm hp) (gridPMF_isFinSupp hm hp)
      (gridZ2 hm) (gridTotalSum hm) ≤
        15 * ((m : ℝ) ^ 2 * (Real.log m / Real.log 2)) * k := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hi, hii, hiii⟩ := grid_entropy_W_and_Z2 hm hp hk
  let P_grid := gridPMF hm hp
  have hP_grid : IsFinSupp P_grid := gridPMF_isFinSupp hm hp
  have hk_nonneg : 0 ≤ k := by rw [hk]; exact multidistPMF_nonneg hp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ge_one : 1 ≤ Real.log m / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hself_sum : ∑ i : Fin m, ruzsaDistPMF (p i) (p i) ≤ 2 * (m : ℝ) * k := by
    have h1 := sum_ruzsaDist_self_le_two_mul_multidist (by simpa using hm)
      (isFinSupp_prodFinsetPMF hp) (fun i (f : Fin m → G) ↦ f i)
    have hterm : ∀ i : Fin m,
        ruzsaDistRV (prodFinsetPMF hp) (fun f : Fin m → G ↦ f i)
          (prodFinsetPMF hp) (fun f : Fin m → G ↦ f i) =
          ruzsaDistPMF (p i) (p i) := fun i ↦ by
      rw [ruzsaDistRV_def, prodFinsetPMF_map_eval hp i]
    have hmulti_q : multidistRV (prodFinsetPMF hp) (fun i (f : Fin m → G) ↦ f i) = k := by
      rw [multidistRV_apply, hk]
      congr 1; funext i
      exact prodFinsetPMF_map_eval hp i
    simp_rw [hterm, hmulti_q] at h1
    simpa using h1
  set L := Real.log m / Real.log 2
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hfinal_alg :
      2 * (m : ℝ) * k + (1 / 2 : ℝ) * ((m : ℝ) * (28 * ((m : ℝ) - 1) * L * k)) +
        (m : ℝ) * ((m : ℝ) - 1) * k ≤ 15 * ((m : ℝ) ^ 2 * L) * k := by
    rw [show 2 * (m : ℝ) * k + (1 / 2 : ℝ) * ((m : ℝ) * (28 * ((m : ℝ) - 1) * L * k)) +
        (m : ℝ) * ((m : ℝ) - 1) * k =
      ((m : ℝ) ^ 2 + (m : ℝ) + 14 * (m : ℝ) * ((m : ℝ) - 1) * L) * k by ring]
    have hm_sub_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith only [hm_cast]
    have hcoeff : (m : ℝ) ^ 2 + (m : ℝ) + 14 * (m : ℝ) * ((m : ℝ) - 1) * L ≤
        15 * ((m : ℝ) ^ 2 * L) := by
      nlinarith only [hL_ge_one, hm_nonneg, hm_sub_nonneg]
    exact mul_le_mul_of_nonneg_right hcoeff hk_nonneg
  have hiv : ∑ i : Fin m, condRuzsaDistRV (p i) id P_grid hP_grid
      (gridZ2 hm) (gridTotalSum hm) ≤ 15 * ((m : ℝ) ^ 2 * L) * k := by
    have hterm : ∀ i : Fin m,
        condRuzsaDistRV (p i) id P_grid hP_grid (gridZ2 hm) (gridTotalSum hm) ≤
          ruzsaDistPMF (p i) (p i) +
            (1 / 2 : ℝ) * (entropyRV P_grid (gridZ2 hm) - entropyPMF (p i)) +
            (1 / 2 : ℝ) * mutualInfoRV P_grid (gridTotalSum hm) (gridZ2 hm) := fun i ↦ by
      have hrc8 := condRuzsaDistRV_le_add_half_mutualInfoRV (hp i) id hP_grid
        (gridZ2 hm) (gridTotalSum hm)
      rw [ruzsaDistRV_def, PMF.map_id, mutualInfoRV_comm hP_grid] at hrc8
      have hd1 := grid_ruzsaDist_Z2_le hm hp i
      linarith only [hrc8, hd1]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have hmul_z2 := mul_le_mul_of_nonneg_left hii
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ))
    have hmul_mi := mul_le_mul_of_nonneg_left hiii
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hcancel : (1 / 2 : ℝ) * ((m : ℝ) *
        (28 * ((m : ℝ) - 1) * L * k + (1 / (m : ℝ)) * ∑ i, entropyPMF (p i)) -
        ∑ i, entropyPMF (p i)) =
        (1 / 2 : ℝ) * ((m : ℝ) * (28 * ((m : ℝ) - 1) * L * k)) := by
      field_simp [hm_ne]; ring
    linarith only [hsum, hself_sum, hmul_z2, hmul_mi, hcancel, hfinal_alg]
  exact ⟨hi, hii, hiii, hiv⟩

end TorsionGrid

end Papers.arxiv_2404_02244

end
