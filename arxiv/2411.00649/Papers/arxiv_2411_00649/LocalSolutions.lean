module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Geometric Aspects to
   Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings", arXiv:2411.00649,
   https://arxiv.org/abs/2411.00649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00649.BranchPartitions
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Data.ZMod.Basic

/-!
# Local Solution Theorems and Unit Groups of $z$-Rings

Formalization of the local Diophantine solvability theorems of Section 4.3 (from
`\label{theo_local_branch}` through `\label{theo_no_solution}`) and all of Section 4.4
(unit groups of $\mathbb{Z}[i_z]$) of Chris Busenhart, *Geometric Aspects to Diophantine Equations
of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.00649».theo_local_branch`: Local Solution Theorem 1, reducing integer
  solvability of $x^2 + zxy + y^2 = M$ ($M \ne 0$) to every subbranch $B_\alpha$ ($\alpha \in S_M$)
  meeting $\mathbb{Z}[i_z]$.
- `Papers.«arxiv-2411.00649».theo_no_solution`: Local Solution Theorem 2, proving non-solvability
  when an integer-free closed branch segment $B_{\alpha_1, \alpha_2}$ has oriented area at least
  $|M|$.
- `Papers.«arxiv-2411.00649».theorem_units`: complete classification of `(ZRing z)ˣ` and its
  explicit generators for every $z \in \mathbb{Z}$.
- `Papers.«arxiv-2411.00649».coro_z_eq_three_sol_neg_one`: $x^2 + zxy + y^2 = -1$ is solvable iff
  $z \in \{-3, 3\}$, in which case $M$ and $-M$ are simultaneously solvable.
- `Papers.«arxiv-2411.00649».coro_pos_sol`,
  `Papers.«arxiv-2411.00649».counterexample_coro_pos_sol_square`: existence of non-negative
  solutions for $z \ge 0, M > 0$, uniqueness of the unit representative in $B_{\sqrt{M}}$ (and in
  the closed first quadrant whenever $\alpha$ is not associated to a positive integer), together
  with the boundary check at $z = 3, M = 4, \alpha = 2$.

## Source correspondence

- Sec. 4.3, Thm. 4.29 (`\label{theo_local_branch}`, line 1938) & Ex. 4.30 (line 1961):
  `theo_local_branch`, `example_local_branch_s10`.
- Sec. 4.3, Cor. 4.31 (`\label{coro_pos_sol}`, line 1967), Ex. 4.32 (`\label{example_exist_sol}`,
  line 1990) & Thm. 4.33 (`\label{theo_no_solution}`, line 2005): `coro_pos_sol`,
  `counterexample_coro_pos_sol_square`, `example_exist_sol`, `theo_no_solution`.
- Sec. 4.4, Thm. 4.34 (`\label{theorem_units}`, line 2076), Ex. 4.35 (line 2293), Cor. 4.36
  (`\label{coro_z=3_sol_-1}`, line 2373) & Ex. 4.37 (`\label{exa_z39}`, line 2383):
  `theorem_units`, `example_units_z3`, `coro_z_eq_three_sol_neg_one`, `exa_z39`.

## Formalization notes

- In Corollary 4.31 (`\label{coro_pos_sol}`, line 1968 of `arXiv:2411.00649v1`), positive solutions
  allow boundary coordinates $x = 0$ or $y = 0$ (`x, y \ge 0`). When $\alpha$ is associated to an
  integer $k \ge 1$ ($M = k^2$), both $k$ and $k i_z$ are positive solutions associated by distinct
  units (`counterexample_coro_pos_sol_square`). Uniqueness of $\varepsilon$ in `(ZRing z)ˣ` holds
  unconditionally for $\varepsilon \alpha \in B_{\sqrt{M}}$, and holds for `IsPosSolution`
  iff $\alpha$ is not associated to any positive integer (in particular whenever $M$ is non-square,
  or $M > 1$ and $\alpha$ is primitive).
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra

/-! ### Compatibility of $\mathrm{I}_+$ and $\mathrm{I}_-$ powers with integer units -/

private theorem map_unitOmega_toRealZRing (z : ℤ) :
    Units.map (toRealZRing z).toMonoidHom (unitOmega z) = realUnitOmega z :=
  Units.ext (by simp [toRealZRing_omega])

/-- Integer powers of `Ipos z` on `toRealZRing z γ` correspond to multiplication by
`unitOmega z ^ n` in `ZRing z`. -/
@[simp, grind =] theorem Ipos_zpow_toRealZRing (z n : ℤ) (γ : ZRing z) :
    (Ipos z ^ n) (toRealZRing z γ) =
      toRealZRing z (((unitOmega z ^ n : (ZRing z)ˣ) : ZRing z) * γ) := by
  rw [Ipos_zpow_apply, map_mul, ← map_unitOmega_toRealZRing]
  rw [← map_zpow (Units.map (toRealZRing z).toMonoidHom) (unitOmega z) n]; rfl

/-- Integer powers of `Ineg z` on `toRealZRing z γ` correspond to multiplication by
`(-unitOmega z) ^ n` in `ZRing z`. -/
@[simp, grind =] theorem Ineg_zpow_toRealZRing (z n : ℤ) (γ : ZRing z) :
    (Ineg z ^ n) (toRealZRing z γ) =
      toRealZRing z ((((-unitOmega z) ^ n : (ZRing z)ˣ) : ZRing z) * γ) := by
  have hneg : Units.map (toRealZRing z).toMonoidHom (-unitOmega z) = -realUnitOmega z :=
    Units.ext (by simp [toRealZRing_omega])
  rw [Ineg_zpow_apply, map_mul, ← hneg]
  rw [← map_zpow (Units.map (toRealZRing z).toMonoidHom) (-unitOmega z) n]; rfl

private theorem perm_zpow_cancel {α : Type*} (e : Equiv.Perm α) (n : ℤ) (x : α) :
    (e ^ n) ((e ^ (-n)) x) = x := by
  rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl

/-! ### Section 4.3: Local Solution Theorems 1 and 2 -/

/-- Local Solution Theorem 1: for $z \in \mathbb{Z}$ and $M \ne 0$, the Diophantine equation
$x^2 + zxy + y^2 = M$ is solvable in $\mathbb{Z}[i_z]$ iff $S_M \ne \emptyset$ and every subbranch
$B_\alpha$ ($\alpha \in S_M$) meets $\mathbb{Z}[i_z]$. -/
theorem theo_local_branch {z M : ℤ} (hM : M ≠ 0) :
    IsRepresented z M ↔
      (levelSet z M).Nonempty ∧
        ∀ α ∈ levelSet z M, (subbranch z M α ∩ Set.range (toRealZRing z)).Nonempty := by
  have hnonneg : ∀ {z' : ℤ}, 0 ≤ z' → IsRepresented z' M →
      (levelSet z' M).Nonempty ∧
        ∀ α ∈ levelSet z' M, (subbranch z' M α ∩ Set.range (toRealZRing z')).Nonempty := by
    intro z' hz' hrep'
    obtain ⟨γ, hγ⟩ := isRepresented_iff.mp hrep'
    have hγL : toRealZRing z' γ ∈ levelSet z' M := toRealZRing_mem_levelSet_iff.mpr hγ
    refine ⟨⟨toRealZRing z' γ, hγL⟩, fun α hα ↦ ?_⟩
    have hshift : ∀ (j : ℤ) (δ : ZRing z'),
        toRealZRing z' δ ∈ subbranch z' M ((Ipos z' ^ j) α) →
        (subbranch z' M α ∩ Set.range (toRealZRing z')).Nonempty := fun j δ hmem ↦ by
      refine ⟨(Ipos z' ^ (-j)) (toRealZRing z' δ), ?_,
        Ipos_zpow_mem_range_toRealZRing_iff.mpr ⟨δ, rfl⟩⟩
      rwa [← Ipos_zpow_mem_subbranch_iff (n := j), perm_zpow_cancel]
    rcases eq_or_lt_of_le hz' with rfl | hz_pos
    · have hM_pos : 0 < M := by
        by_contra hle; push Not at hle
        have hM_neg : M < 0 := lt_of_le_of_ne hle hM
        exact (ex_non_neg_sol (by decide : |(0 : ℤ)| ≤ 2) hM_neg).2 (isRepresented_iff.mpr ⟨γ, hγ⟩)
      have hunion := ((prop_part_of_branches hM hα).1 rfl hM_pos).2
      rw [← hunion, Set.mem_iUnion₂] at hγL
      obtain ⟨j, _, hj⟩ := hγL
      exact hshift (j : ℤ) γ hj
    · rcases eq_or_lt_of_le (show 1 ≤ z' by omega) with rfl | hz_gt
      · have hM_pos : 0 < M := by
          by_contra hle; push Not at hle
          have hM_neg : M < 0 := lt_of_le_of_ne hle hM
          exact (ex_non_neg_sol (by decide : |(1 : ℤ)| ≤ 2) hM_neg).2
            (isRepresented_iff.mpr ⟨γ, hγ⟩)
        have hunion := ((prop_part_of_branches hM hα).2.1 rfl hM_pos).2
        rw [← hunion, Set.mem_iUnion₂] at hγL
        obtain ⟨j, _, hj⟩ := hγL
        exact hshift (j : ℤ) γ hj
      · have hunion := ((prop_part_of_branches hM hα).2.2 hz_gt
          (isBranch_branchOf hα) (mem_branchOf_self hα)).2.2
        rw [← hunion] at hγL
        simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hγL
        obtain ⟨j, k, hk, hj⟩ := hγL
        rcases hk with rfl | rfl
        · rw [neg_one_zsmul, show (Ipos z' ^ j) (-α) = -((Ipos z' ^ j) α) by
            rw [Ipos_zpow_apply, Ipos_zpow_apply, mul_neg]] at hj
          have hj' : toRealZRing z' (-γ) ∈ subbranch z' M ((Ipos z' ^ j) α) := by
            rw [map_neg,
              show subbranch z' M ((Ipos z' ^ j) α) = subbranch z' M (- -((Ipos z' ^ j) α)) by
                rw [neg_neg],
              neg_mem_subbranch_neg_iff]
            simpa using hj
          exact hshift j (-γ) hj'
        · rw [one_zsmul] at hj
          exact hshift j γ hj
  refine ⟨fun hrep ↦ ?_, fun ⟨⟨α₀, hα₀⟩, hsub⟩ ↦ ?_⟩
  · rcases le_or_gt 0 z with hz | hz
    · exact hnonneg hz hrep
    · obtain ⟨γ, hγ⟩ := isRepresented_iff.mp hrep
      have hrep' : IsRepresented (-z) M := isRepresented_iff.mpr ⟨phi z γ, by rw [norm_phi, hγ]⟩
      obtain ⟨⟨β₀, hβ₀⟩, hsub'⟩ := hnonneg (by omega) hrep'
      refine ⟨⟨(Phi z).symm β₀, by
        have hβ₀' : Phi z ((Phi z).symm β₀) ∈ levelSet (-z) M := by simpa using hβ₀
        simpa using hβ₀'⟩, fun α hα ↦ ?_⟩
      have hα' : Phi z α ∈ levelSet (-z) M := by simpa using hα
      obtain ⟨_, ⟨hmem, ⟨δ, hδ⟩⟩⟩ := hsub' (Phi z α) hα'
      rw [← hδ, ← Phi_image_subbranch (by omega)] at hmem
      obtain ⟨ξ, hξ, hξ_eq⟩ := hmem
      refine ⟨ξ, hξ, (phi z).symm δ, ?_⟩
      apply (Phi z).injective
      rw [hξ_eq]
      ext <;> simp
  · obtain ⟨_, hmem, ⟨γ, hγ⟩⟩ := hsub α₀ hα₀
    have hL := subbranch_subset_levelSet z M α₀ hmem
    rw [← hγ, toRealZRing_mem_levelSet_iff] at hL
    exact isRepresented_iff.mpr ⟨γ, hL⟩

/-- Verification of `theo_local_branch` on $S_{10} \subset \mathbb{R}[i_0]$ at
$\alpha = \sqrt{6} - 2i$: both $3 + i$ and $3 - i$ lie in $B_\alpha \cap \mathbb{Z}[i]$. -/
theorem example_local_branch_s10 :
    let α : RealZRing 0 := ⟨Real.sqrt 6, -2⟩
    α ∈ levelSet 0 10 ∧
      toRealZRing 0 ⟨3, 1⟩ ∈ subbranch 0 10 α ∩ Set.range (toRealZRing 0) ∧
      toRealZRing 0 ⟨3, -1⟩ ∈ subbranch 0 10 α ∩ Set.range (toRealZRing 0) := by
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hlt : (2 : ℝ) < Real.sqrt 6 := by
    by_contra hle; push Not at hle
    have : Real.sqrt 6 ^ 2 ≤ 2 ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (by norm_num)])
    linarith
  have hα : (⟨Real.sqrt 6, -2⟩ : RealZRing 0) ∈ levelSet 0 10 := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; dsimp only; norm_num
  refine ⟨hα, ⟨?_, ⟨⟨3, 1⟩, rfl⟩⟩, ⟨?_, ⟨⟨3, -1⟩, rfl⟩⟩⟩
  · rw [mem_subbranch_of_nonneg_of_pos le_rfl (by decide), toRealZRing_mem_levelSet_iff,
      zRing_norm_eq, realOrientedArea_def, realOrientedArea_def, re_Ipos, im_Ipos]
    simp only [re_toRealZRing, im_toRealZRing]; norm_num; constructor <;> linarith
  · rw [mem_subbranch_of_nonneg_of_pos le_rfl (by decide), toRealZRing_mem_levelSet_iff,
      zRing_norm_eq, realOrientedArea_def, realOrientedArea_def, re_Ipos, im_Ipos]
    simp only [re_toRealZRing, im_toRealZRing]; norm_num; linarith

/-- Local Solution Theorem 2: if $z \notin \{-1, 0, 1\}$, $M \ne 0$, and $\alpha_1, \alpha_2$ lie on
a branch $B \subseteq S_M$ with $B_{\alpha_1, \alpha_2} \cap \mathbb{Z}[i_z] = \emptyset$ and
$|\langle \alpha_1, \alpha_2 \rangle| \ge |M|$, then $x^2 + zxy + y^2 = M$ has no integer solution.
-/
theorem theo_no_solution {z M : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α₁ α₂ : RealZRing z}
    (hα₁ : α₁ ∈ B) (hα₂ : α₂ ∈ B)
    (hempty : closedBranch B α₁ α₂ ∩ Set.range (toRealZRing z) = ∅)
    (harea : |(M : ℝ)| ≤ |realOrientedArea α₁ α₂|) :
    ¬IsRepresented z M := by
  have hpos_z : ∀ {z' : ℤ}, 2 ≤ z' → ∀ {B' : Set (RealZRing z')}, IsBranch z' M B' →
      ∀ {u₁ u₂ : RealZRing z'}, u₁ ∈ B' → u₂ ∈ B' →
      closedBranch B' u₁ u₂ ∩ Set.range (toRealZRing z') = ∅ →
      |(M : ℝ)| ≤ |realOrientedArea u₁ u₂| → ¬IsRepresented z' M := by
    intro z' hz' B' hB' u₁ u₂ hu₁ hu₂ hemp har
    have hz3 : z' ∉ ({-1, 0, 1} : Set ℤ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; omega
    have hM_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
    have hwlog : ∀ {v₁ v₂ : RealZRing z'}, v₁ ∈ B' → v₂ ∈ B' →
        closedBranch B' v₁ v₂ ∩ Set.range (toRealZRing z') = ∅ →
        |(M : ℝ)| ≤ |realOrientedArea v₁ v₂| →
        0 ≤ (M : ℝ) * realOrientedArea v₁ v₂ → ¬IsRepresented z' M := by
      intro v₁ v₂ hv₁ hv₂ hemp' har' hsign
      have hv₁M : v₁.norm = (M : ℝ) := mem_levelSet_iff.mp (hB'.subset_levelSet hv₁)
      have hIv₁ : Ipos z' v₁ ∈ B' := hB'.Ipos_mem (by omega) hv₁
      have hstep : realOrientedArea v₁ (Ipos z' v₁) = (M : ℝ) := by
        rw [realOrientedArea_self_Ipos, hv₁M]
      have hcb_mem : Ipos z' v₁ ∈ closedBranch B' v₁ v₂ := by
        rw [mem_closedBranch_iff]; refine ⟨hIv₁, ?_⟩
        by_contra hgt; push Not at hgt; rw [hstep] at hgt
        have h2_sign : (M : ℝ) * realOrientedArea (Ipos z' v₁) v₂ < 0 := by
          rw [realOrientedArea_swap, mul_neg]; linarith
        have hv₂_cb : v₂ ∈ closedBranch B' v₁ (Ipos z' v₁) := by
          rw [mem_closedBranch_iff]; refine ⟨hv₂, ?_⟩
          by_contra hp; push Not at hp
          nlinarith [sq_pos_of_ne_zero hM_ne]
        have hineq := abs_realOrientedArea_add_le hz3 hM hB' hv₁ hIv₁ hv₂_cb
        rw [hstep] at hineq
        have h0 : |realOrientedArea v₂ (Ipos z' v₁)| ≤ 0 := by linarith
        have heq0 : realOrientedArea v₂ (Ipos z' v₁) = 0 := abs_nonpos_iff.mp h0
        rw [heq0, mul_zero] at hgt; exact lt_irrefl 0 hgt
      have hsub_cb : subbranch z' M v₁ ⊆ closedBranch B' v₁ v₂ :=
        (subbranch_subset_closedBranch_Ipos (by omega) hM hB' hv₁).trans
          ((closedBranch_subset_of_mem hz3 hM hB' hv₁ hv₂ hcb_mem).1)
      intro hrep
      obtain ⟨_, hforall⟩ := (theo_local_branch hM).mp hrep
      obtain ⟨ξ, hξ₁, hξ₂⟩ := hforall v₁ (hB'.subset_levelSet hv₁)
      have hmem_inter : ξ ∈ closedBranch B' v₁ v₂ ∩ Set.range (toRealZRing z') :=
        ⟨hsub_cb hξ₁, hξ₂⟩
      rw [hemp'] at hmem_inter; exact hmem_inter
    rcases le_or_gt 0 ((M : ℝ) * realOrientedArea u₁ u₂) with hge | hlt
    · exact hwlog hu₁ hu₂ hemp har hge
    · exact hwlog hu₂ hu₁ (closedBranch_comm B' u₁ u₂ ▸ hemp)
        (by rwa [realOrientedArea_swap, abs_neg])
        (by rw [realOrientedArea_swap, mul_neg]; linarith)
  have hz_split : 2 ≤ z ∨ 2 ≤ -z := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz; omega
  rcases hz_split with hz_ge | hz_le
  · exact hpos_z hz_ge hB hα₁ hα₂ hempty harea
  · intro hrep
    obtain ⟨γ, hγ⟩ := isRepresented_iff.mp hrep
    have hemp_phi : closedBranch (Phi z '' B) (Phi z α₁) (Phi z α₂) ∩
        Set.range (toRealZRing (-z)) = ∅ := by
      rw [← Phi_image_closedBranch]; ext β
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_range, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨ξ, hξ, rfl⟩ ⟨δ, hδ⟩
      have hξ_int : ξ ∈ Set.range (toRealZRing z) := by
        refine ⟨(phi z).symm δ, ?_⟩
        apply (Phi z).injective
        rw [← hδ]
        ext <;> simp
      have hmem : ξ ∈ closedBranch B α₁ α₂ ∩ Set.range (toRealZRing z) := ⟨hξ, hξ_int⟩
      rw [hempty] at hmem; exact hmem
    exact hpos_z hz_le hB.Phi_image ⟨α₁, hα₁, rfl⟩ ⟨α₂, hα₂, rfl⟩ hemp_phi
      (by rwa [realOrientedArea_Phi, abs_neg])
      (isRepresented_iff.mpr ⟨phi z γ, by rw [norm_phi, hγ]⟩)

/-! ### Section 4.4: Unit groups of $\mathbb{Z}[i_z]$ -/

/-- Explicit generator $-1 + \omega = (-1, 1)$ of norm $-1$ in `(ZRing 3)ˣ`. -/
def unitGenThree : (ZRing 3)ˣ where
  val := ⟨-1, 1⟩
  inv := ⟨-2, 1⟩
  val_inv := by decide
  inv_val := by decide

/-- Coercion of `unitGenThree` to `ZRing 3` is $(-1, 1) = -1 + \omega$. -/
@[simp, grind =] theorem val_unitGenThree :
    ((unitGenThree : (ZRing 3)ˣ) : ZRing 3) = ⟨-1, 1⟩ := by rfl

/-- In `(ZRing 3)ˣ`, `unitGenThree ^ 2 = unitOmega 3`. -/
@[simp] theorem sq_unitGenThree : unitGenThree ^ 2 = unitOmega 3 :=
  Units.ext (by ext <;> simp [sq])

/-- Explicit generator $-1 - \omega = (-1, -1)$ of norm $-1$ in `(ZRing (-3))ˣ`. -/
def unitGenNegThree : (ZRing (-3))ˣ where
  val := ⟨-1, -1⟩
  inv := ⟨-2, -1⟩
  val_inv := by decide
  inv_val := by decide

/-- Coercion of `unitGenNegThree` to `ZRing (-3)` is $(-1, -1) = -1 - \omega$. -/
@[simp, grind =] theorem val_unitGenNegThree :
    ((unitGenNegThree : (ZRing (-3))ˣ) : ZRing (-3)) = ⟨-1, -1⟩ := by rfl

/-- In `(ZRing (-3))ˣ`, `unitGenNegThree ^ 2 = -unitOmega (-3)`. -/
@[simp] theorem sq_unitGenNegThree : unitGenNegThree ^ 2 = -unitOmega (-3) :=
  Units.ext (by ext <;> simp [sq])

private theorem norm_unitOmega_zpow (z n : ℤ) :
    (((unitOmega z ^ n : (ZRing z)ˣ) : ZRing z)).norm = 1 := by
  have hmap := map_zpow (Units.map (QuadraticAlgebra.norm : ZRing z →* ℤ)) (unitOmega z) n
  have h1 : Units.map (QuadraticAlgebra.norm : ZRing z →* ℤ) (unitOmega z) = 1 :=
    Units.ext (by simp)
  rw [h1, one_zpow] at hmap
  exact congrArg Units.val hmap

private theorem unit_norm_one_or_neg_one {z : ℤ} (u : (ZRing z)ˣ) :
    (u : ZRing z).norm = 1 ∨ (u : ZRing z).norm = -1 :=
  isUnit_zRing_iff.mp u.isUnit

private theorem first_quadrant_norm_one {z : ℤ} (hz : 2 ≤ z) {γ : ZRing z}
    (hnorm : γ.norm = 1) (hre : 0 ≤ γ.re) (him : 0 ≤ γ.im) :
    γ = 1 ∨ γ = ω := by
  rw [zRing_norm_eq] at hnorm
  rcases eq_or_lt_of_le hre with hre0 | hre_pos
  · right
    have him1 : γ.im = 1 := by rw [← hre0] at hnorm; nlinarith
    exact QuadraticAlgebra.ext hre0.symm him1
  · rcases eq_or_lt_of_le him with him0 | him_pos
    · left
      have hre1 : γ.re = 1 := by rw [← him0] at hnorm; nlinarith
      exact QuadraticAlgebra.ext hre1 him0.symm
    · exfalso
      have hprod : 1 ≤ γ.re * γ.im := by nlinarith
      have hzprod : z ≤ z * (γ.re * γ.im) := by nlinarith
      nlinarith

/-- Characterization of the canonical first-quadrant subbranch $B_{\sqrt{M}}$ for $z \ge 0$ and
$M > 0$: $\beta \in B_{\sqrt{M}}$ iff $\beta \in S_M$, $\mathrm{Re}(\beta) > 0$, and
$\mathrm{Im}(\beta) \ge 0$. -/
theorem mem_subbranch_sqrt_iff {z M : ℤ} (hz : 0 ≤ z) (hM : 0 < M) {β : RealZRing z} :
    β ∈ subbranch z M ⟨Real.sqrt (M : ℝ), 0⟩ ↔
      β ∈ levelSet z M ∧ 0 < β.re ∧ 0 ≤ β.im := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hs_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  rw [mem_subbranch_of_nonneg_of_pos hz hM, realOrientedArea_def, realOrientedArea_def,
    re_Ipos, im_Ipos]
  simp only [neg_zero, zero_mul, sub_zero]
  exact ⟨fun ⟨hL, h1, h2⟩ ↦ ⟨hL, by nlinarith, by nlinarith⟩,
    fun ⟨hL, hre, him⟩ ↦ ⟨hL, mul_nonneg hs_pos.le him, by nlinarith⟩⟩

private theorem sqrt_mem_levelSet {z M : ℤ} (hM : 0 < M) :
    (⟨Real.sqrt (M : ℝ), 0⟩ : RealZRing z) ∈ levelSet z M := by
  have hM_pos : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM.le
  rw [mem_levelSet_iff, realZRing_norm_eq]; simp [Real.sq_sqrt hM_pos]

private theorem subbranch_one_inter_zRing {z : ℤ} (hz : 2 ≤ z) {γ : ZRing z} :
    toRealZRing z γ ∈ subbranch z 1 1 ↔ γ = 1 := by
  have h1 : (1 : RealZRing z) = ⟨Real.sqrt ((1 : ℤ) : ℝ), 0⟩ := by simp
  rw [h1, mem_subbranch_sqrt_iff (by omega) (by decide), toRealZRing_mem_levelSet_iff,
    re_toRealZRing, im_toRealZRing]
  refine ⟨fun ⟨hnorm, hre, him⟩ ↦ ?_, by rintro rfl; simp⟩
  have hre' : 0 < γ.re := by exact_mod_cast hre
  have him' : 0 ≤ γ.im := by exact_mod_cast him
  rcases first_quadrant_norm_one hz hnorm hre'.le him' with rfl | rfl
  · rfl
  · simp at hre'

private theorem norm_one_unit_decomp_of_ge_two {z : ℤ} (hz : 2 ≤ z) {u : (ZRing z)ˣ}
    (hu : (u : ZRing z).norm = 1) :
    ∃! p : Bool × ℤ,
      u = (if p.1 then (-1 : (ZRing z)ˣ) else 1) * unitOmega z ^ p.2 := by
  have h1L : (1 : RealZRing z) ∈ levelSet z 1 := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; simp
  obtain ⟨hdisj, hunion⟩ :=
    ((prop_part_of_branches (by decide : (1 : ℤ) ≠ 0) h1L).2.2 (by omega)
      (isBranch_branchOf h1L) (mem_branchOf_self h1L)).2
  have huL : toRealZRing z u ∈ levelSet z 1 := toRealZRing_mem_levelSet_iff.mpr hu
  have hmem_p : ∀ (b : Bool) (n : ℤ),
      toRealZRing z (((if b then (-1 : (ZRing z)ˣ) else 1) * unitOmega z ^ n : (ZRing z)ˣ) :
        ZRing z) ∈
        subbranch z 1 ((Ipos z ^ n) ((if b then (-1 : ℤ) else 1) • (1 : RealZRing z))) := by
    intro b n
    have hself := self_mem_subbranch (z := z) (M := 1) (by decide)
      ((Ipos_zpow_mem_levelSet_iff (n := n)).mpr
        (show (if b then (-1 : ℤ) else 1) • (1 : RealZRing z) ∈
          levelSet z 1 by cases b <;> simp [h1L]))
    convert hself using 1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, one_zsmul]
      have h1 := Ipos_zpow_toRealZRing z n 1
      simpa using h1.symm
    · simp only [↓reduceIte, neg_one_zsmul, Units.val_neg, neg_one_mul, map_neg]
      have h1 := Ipos_zpow_toRealZRing z n 1
      rw [map_one, mul_one] at h1
      rw [← h1, Ipos_zpow_apply, Ipos_zpow_apply, mul_neg, mul_one]
  rw [← hunion] at huL
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at huL
  obtain ⟨n, k, hk, hmem⟩ := huL
  have hex : ∃ p : Bool × ℤ,
      u = (if p.1 then (-1 : (ZRing z)ˣ) else 1) * unitOmega z ^ p.2 := by
    rcases hk with rfl | rfl
    · refine ⟨(true, n), Units.ext ?_⟩
      rw [neg_one_zsmul, show (Ipos z ^ n) (-1 : RealZRing z) = -((Ipos z ^ n) 1) by
        rw [Ipos_zpow_apply, Ipos_zpow_apply, mul_neg]] at hmem
      have hmem' : (Ipos z ^ (-n)) (toRealZRing z (-u : (ZRing z)ˣ)) ∈ subbranch z 1 1 := by
        rw [← Ipos_zpow_mem_subbranch_iff (n := n), perm_zpow_cancel, Units.val_neg, map_neg,
          show subbranch z 1 ((Ipos z ^ n) 1) = subbranch z 1 (- -((Ipos z ^ n) 1)) by
            rw [neg_neg],
          neg_mem_subbranch_neg_iff]
        simpa using hmem
      rw [Ipos_zpow_toRealZRing, subbranch_one_inter_zRing hz] at hmem'
      have hu_eq : ((-u : (ZRing z)ˣ) : ZRing z) = ((unitOmega z ^ n : (ZRing z)ˣ) : ZRing z) := by
        calc ((-u : (ZRing z)ˣ) : ZRing z)
            = ((unitOmega z ^ n : (ZRing z)ˣ) : ZRing z) *
                (((unitOmega z ^ (-n) : (ZRing z)ˣ) : ZRing z) * (-u : (ZRing z)ˣ)) := by
              rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
                Units.val_one, one_mul]
          _ = ((unitOmega z ^ n : (ZRing z)ˣ) : ZRing z) := by rw [hmem', mul_one]
      rw [Units.val_neg, neg_eq_iff_eq_neg] at hu_eq
      simpa [Units.val_mul] using hu_eq
    · refine ⟨(false, n), Units.ext ?_⟩
      rw [one_zsmul] at hmem
      have hmem' : (Ipos z ^ (-n)) (toRealZRing z u) ∈ subbranch z 1 1 := by
        rwa [← Ipos_zpow_mem_subbranch_iff (n := n), perm_zpow_cancel]
      rw [Ipos_zpow_toRealZRing, subbranch_one_inter_zRing hz] at hmem'
      calc (u : ZRing z)
          = ((unitOmega z ^ n : (ZRing z)ˣ) : ZRing z) *
              (((unitOmega z ^ (-n) : (ZRing z)ˣ) : ZRing z) * u) := by
            rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
              Units.val_one, one_mul]
        _ = ((unitOmega z ^ n : (ZRing z)ˣ) : ZRing z) := by rw [hmem', mul_one]
        _ = _ := by simp
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  by_contra hne
  have hp_mem := hmem_p p.1 p.2
  have hq_mem := hmem_p q.1 q.2
  rw [← hp, hq] at hp_mem
  have hpair_ne : (p.2, if p.1 then (-1 : ℤ) else 1) ≠ (q.2, if q.1 then (-1 : ℤ) else 1) := by
    intro heq
    have h2 : p.2 = q.2 := Prod.mk.inj heq |>.1
    have h1 : p.1 = q.1 := by
      have := Prod.mk.inj heq |>.2
      cases hp1 : p.1 <;> cases hq1 : q.1 <;> simp [hp1, hq1] at this ⊢
    exact hne (Prod.ext h1.symm h2.symm)
  have hd := hdisj
    (show (p.2, if p.1 then (-1 : ℤ) else 1) ∈ Set.univ ×ˢ ({-1, 1} : Set ℤ) by
      cases p.1 <;> simp)
    (show (q.2, if q.1 then (-1 : ℤ) else 1) ∈ Set.univ ×ˢ ({-1, 1} : Set ℤ) by
      cases q.1 <;> simp)
    hpair_ne
  exact Set.disjoint_left.mp hd hp_mem hq_mem

/-- For $z \ge 4$, the Diophantine equation $x^2 + zxy + y^2 = -1$ has no integer solution. -/
theorem not_isRepresented_neg_one_of_ge_four {z : ℤ} (hz : 4 ≤ z) :
    ¬IsRepresented z (-1) := by
  have hzR : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  let d : ℝ := Real.sqrt ((z : ℝ) ^ 2 - 8)
  have hd_sq : d ^ 2 = (z : ℝ) ^ 2 - 8 := Real.sq_sqrt (by nlinarith)
  have hd_gt : (z : ℝ) - 2 < d := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ d := Real.sqrt_nonneg _
    have : d ^ 2 ≤ ((z : ℝ) - 2) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hnn, abs_of_pos (by linarith)])
    nlinarith
  have hd_lt : d < (z : ℝ) := by
    by_contra hge; push Not at hge
    have : (z : ℝ) ^ 2 ≤ d ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)])
    linarith
  let xp : ℝ := ((z : ℝ) + d) / 2
  have hxp_gt : (z : ℝ) - 1 < xp := by dsimp only [xp]; linarith
  have hxp_lt : xp < (z : ℝ) := by dsimp only [xp]; linarith
  have hxp_eq : xp ^ 2 - (z : ℝ) * xp + 2 = 0 := by
    dsimp only [xp]
    calc (((z : ℝ) + d) / 2) ^ 2 - (z : ℝ) * (((z : ℝ) + d) / 2) + 2
        = (d ^ 2 - ((z : ℝ) ^ 2 - 8)) / 4 := by ring
      _ = 0 := by rw [hd_sq, sub_self, zero_div]
  let α₁ : RealZRing z := ⟨1, -xp⟩
  let α₂ : RealZRing z := ⟨xp, -1⟩
  have hα₁L : α₁ ∈ levelSet z (-1) := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; dsimp only [α₁]; norm_num; linarith
  have hα₂L : α₂ ∈ levelSet z (-1) := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; dsimp only [α₂]; norm_num; linarith
  have hB := isBranch_branchOf hα₁L
  have hα₁B : α₁ ∈ branchOf z (-1) α₁ := mem_branchOf_self hα₁L
  have hα₂B : α₂ ∈ branchOf z (-1) α₁ := by
    rw [mem_branchOf_iff_re_mul_pos_of_neg (by omega) (by decide) hα₁L hα₂L]
    dsimp only [α₁, α₂]; linarith
  have harea : |((-1 : ℤ) : ℝ)| ≤ |realOrientedArea α₁ α₂| := by
    rw [realOrientedArea_def]; dsimp only [α₁, α₂]
    have hgt3 : (3 : ℝ) < xp := by linarith
    have harea_pos : 8 < 1 * (-1) - (-xp) * xp := by nlinarith
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 * (-1) - (-xp) * xp)]
    norm_num; linarith
  refine theo_no_solution (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; omega)
    (by decide) hB hα₁B hα₂B ?_ harea
  ext ξ
  simp only [Set.mem_inter_iff, mem_closedBranch_iff, Set.mem_range, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨hξB, hprod⟩ ⟨β, rfl⟩
  have hβL : toRealZRing z β ∈ levelSet z (-1) := branchOf_subset_levelSet z (-1) α₁ hξB
  have hre_pos : 0 < (β.re : ℝ) := by
    have := (mem_branchOf_iff_re_mul_pos_of_neg (by omega) (by decide) hα₁L hβL).mp hξB
    dsimp only [α₁] at this; simpa using this
  have him_neg : (β.im : ℝ) < 0 := by
    have := re_mul_im_neg_of_mem_levelSet_neg (by omega) (by decide) hβL
    simp only [re_toRealZRing, im_toRealZRing] at this
    nlinarith
  have ha_ge : 1 ≤ β.re := by
    have : (0 : ℤ) < β.re := by exact_mod_cast hre_pos
    omega
  have hb_le : β.im ≤ -1 := by
    have : β.im < (0 : ℤ) := by exact_mod_cast him_neg
    omega
  set u : ℝ := (β.re : ℝ)
  set v : ℝ := -(β.im : ℝ)
  have hu1 : 1 ≤ u := by dsimp only [u]; exact_mod_cast ha_ge
  have hv1 : 1 ≤ v := by
    dsimp only [v]; have : (1 : ℤ) ≤ -β.im := by omega
    exact_mod_cast this
  have huv_eq : u ^ 2 - (z : ℝ) * u * v + v ^ 2 = -1 := by
    have hnorm := toRealZRing_mem_levelSet_iff.mp hβL
    rw [zRing_norm_eq] at hnorm
    have hnormR : (β.re : ℝ) ^ 2 + (z : ℝ) * (β.re : ℝ) * (β.im : ℝ) + (β.im : ℝ) ^ 2 = -1 := by
      exact_mod_cast hnorm
    dsimp only [u, v]; linarith
  rw [realOrientedArea_def, realOrientedArea_def] at hprod
  dsimp only [α₁, α₂] at hprod
  simp only [re_toRealZRing, im_toRealZRing] at hprod
  have hprod' : (xp * u - v) * (u - xp * v) ≤ 0 := by dsimp only [u, v]; linarith
  have hxp_gt3 : 3 < xp := by linarith
  have h1_nn : 0 ≤ xp * u - v := by
    by_contra hlt; push Not at hlt
    have h2_le : u - xp * v ≤ 0 := by nlinarith
    nlinarith
  have h2_nn : 0 ≤ xp * v - u := by nlinarith
  have hid_u : (xp * u - v) * (xp * v - 2 * u) = xp * (1 - u ^ 2) := by
    calc (xp * u - v) * (xp * v - 2 * u)
        = (xp ^ 2 - (z : ℝ) * xp + 2) * u * v -
            xp * (u ^ 2 - (z : ℝ) * u * v + v ^ 2 + 1) + xp * (1 - u ^ 2) := by ring
      _ = xp * (1 - u ^ 2) := by rw [hxp_eq, huv_eq]; ring
  have hid_v : (xp * v - u) * (xp * u - 2 * v) = xp * (1 - v ^ 2) := by
    calc (xp * v - u) * (xp * u - 2 * v)
        = (xp ^ 2 - (z : ℝ) * xp + 2) * u * v -
            xp * (u ^ 2 - (z : ℝ) * u * v + v ^ 2 + 1) + xp * (1 - v ^ 2) := by ring
      _ = xp * (1 - v ^ 2) := by rw [hxp_eq, huv_eq]; ring
  have hnot_int : ∀ k : ℤ, (k : ℝ) ≠ xp := fun k hk ↦ by
    have hk1 : z - 1 < k := by exact_mod_cast (hk ▸ hxp_gt)
    have hk2 : k < z := by exact_mod_cast (hk ▸ hxp_lt)
    omega
  rcases eq_or_lt_of_le ha_ge with ha1 | ha2
  · have hu_eq1 : u = 1 := by dsimp only [u]; rw [← ha1]; norm_num
    rw [hu_eq1, one_pow, sub_self, mul_zero] at hid_u
    rcases mul_eq_zero.mp hid_u with h0 | h0
    · exact hnot_int (-β.im) (by dsimp only [v] at h0; push_cast; linarith)
    · nlinarith
  · rcases eq_or_lt_of_le (show 1 ≤ -β.im by omega) with hb1 | hb2
    · have hv_eq1 : v = 1 := by
        dsimp only [v]; have : β.im = -1 := by omega
        rw [this]; norm_num
      rw [hv_eq1, one_pow, sub_self, mul_zero] at hid_v
      rcases mul_eq_zero.mp hid_v with h0 | h0
      · exact hnot_int β.re (by dsimp only [u] at h0; linarith)
      · nlinarith
    · have hu2 : 2 ≤ u := by dsimp only [u]; exact_mod_cast (show 2 ≤ β.re by omega)
      have hv2 : 2 ≤ v := by dsimp only [v]; exact_mod_cast (show 2 ≤ -β.im by omega)
      have hrhs_u : xp * (1 - u ^ 2) < 0 := by nlinarith
      have hrhs_v : xp * (1 - v ^ 2) < 0 := by nlinarith
      have hlt_u : xp * v - 2 * u < 0 := by
        by_contra hge; push Not at hge
        linarith [mul_nonneg h1_nn hge]
      have hlt_v : xp * u - 2 * v < 0 := by
        by_contra hge; push Not at hge
        linarith [mul_nonneg h2_nn hge]
      nlinarith

private theorem val_unitOmega_zero_pows :
    ((unitOmega 0 ^ 0 : (ZRing 0)ˣ) : ZRing 0) = ⟨1, 0⟩ ∧
    ((unitOmega 0 ^ 1 : (ZRing 0)ˣ) : ZRing 0) = ⟨0, 1⟩ ∧
    ((unitOmega 0 ^ 2 : (ZRing 0)ˣ) : ZRing 0) = ⟨-1, 0⟩ ∧
    ((unitOmega 0 ^ 3 : (ZRing 0)ˣ) : ZRing 0) = ⟨0, -1⟩ ∧
    ((unitOmega 0 ^ 4 : (ZRing 0)ˣ) : ZRing 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [pow_succ])

private theorem val_unitOmega_one_pows :
    ((unitOmega 1 ^ 0 : (ZRing 1)ˣ) : ZRing 1) = ⟨1, 0⟩ ∧
    ((unitOmega 1 ^ 1 : (ZRing 1)ˣ) : ZRing 1) = ⟨0, 1⟩ ∧
    ((unitOmega 1 ^ 2 : (ZRing 1)ˣ) : ZRing 1) = ⟨-1, 1⟩ ∧
    ((unitOmega 1 ^ 3 : (ZRing 1)ˣ) : ZRing 1) = ⟨-1, 0⟩ ∧
    ((unitOmega 1 ^ 4 : (ZRing 1)ˣ) : ZRing 1) = ⟨0, -1⟩ ∧
    ((unitOmega 1 ^ 5 : (ZRing 1)ˣ) : ZRing 1) = ⟨1, -1⟩ ∧
    ((unitOmega 1 ^ 6 : (ZRing 1)ˣ) : ZRing 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [pow_succ])

private theorem zRingZero_units_exhaust (u : (ZRing 0)ˣ) :
    ∃ k : Fin 4, u = unitOmega 0 ^ (k : ℕ) ∧
      ∀ j : Fin 4, unitOmega 0 ^ (j : ℕ) = unitOmega 0 ^ (k : ℕ) → j = k := by
  obtain ⟨hp0, hp1, hp2, hp3, _⟩ := val_unitOmega_zero_pows
  have hunique : ∀ i j : Fin 4, unitOmega 0 ^ (i : ℕ) = unitOmega 0 ^ (j : ℕ) → i = j := by
    intro i j hij; have hv := congrArg Units.val hij
    fin_cases i <;> fin_cases j <;> dsimp only at hv ⊢ <;> {
      ext; dsimp only
      simp only [hp0, hp1, hp2, hp3] at hv
      have hre := congrArg QuadraticAlgebra.re hv
      have him := congrArg QuadraticAlgebra.im hv
      simp at hre him ⊢ }
  rcases unit_norm_one_or_neg_one u with h1 | hm1
  · rw [zRing_norm_eq] at h1; simp only [zero_mul, add_zero] at h1
    have hre_le : (u : ZRing 0).re ≤ 1 := by nlinarith [sq_nonneg (u : ZRing 0).im]
    have hre_ge : -1 ≤ (u : ZRing 0).re := by nlinarith [sq_nonneg (u : ZRing 0).im]
    have him_le : (u : ZRing 0).im ≤ 1 := by nlinarith [sq_nonneg (u : ZRing 0).re]
    have him_ge : -1 ≤ (u : ZRing 0).im := by nlinarith [sq_nonneg (u : ZRing 0).re]
    have hu_pair : (u : ZRing 0) = ⟨(u : ZRing 0).re, (u : ZRing 0).im⟩ :=
      QuadraticAlgebra.ext rfl rfl
    set a := (u : ZRing 0).re; set b := (u : ZRing 0).im
    interval_cases a <;> interval_cases b <;> norm_num at h1 <;> try omega
    · exact ⟨2, Units.ext (hu_pair.trans hp2.symm), fun j hj ↦ hunique j 2 hj⟩
    · exact ⟨3, Units.ext (hu_pair.trans hp3.symm), fun j hj ↦ hunique j 3 hj⟩
    · exact ⟨1, Units.ext (hu_pair.trans hp1.symm), fun j hj ↦ hunique j 1 hj⟩
    · exact ⟨0, Units.ext (hu_pair.trans hp0.symm), fun j hj ↦ hunique j 0 hj⟩
  · rw [zRing_norm_eq] at hm1; nlinarith [sq_nonneg (u : ZRing 0).re, sq_nonneg (u : ZRing 0).im]

private theorem zRingOne_units_exhaust (u : (ZRing 1)ˣ) :
    ∃ k : Fin 6, u = unitOmega 1 ^ (k : ℕ) ∧
      ∀ j : Fin 6, unitOmega 1 ^ (j : ℕ) = unitOmega 1 ^ (k : ℕ) → j = k := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, _⟩ := val_unitOmega_one_pows
  have hunique : ∀ i j : Fin 6, unitOmega 1 ^ (i : ℕ) = unitOmega 1 ^ (j : ℕ) → i = j := by
    intro i j hij; have hv := congrArg Units.val hij
    fin_cases i <;> fin_cases j <;> dsimp only at hv ⊢ <;> {
      ext; dsimp only
      simp only [hp0, hp1, hp2, hp3, hp4, hp5] at hv
      have hre := congrArg QuadraticAlgebra.re hv
      have him := congrArg QuadraticAlgebra.im hv
      simp at hre him ⊢ }
  rcases unit_norm_one_or_neg_one u with h1 | hm1
  · rw [zRing_norm_eq] at h1; simp only [one_mul] at h1
    have hu_pair : (u : ZRing 1) = ⟨(u : ZRing 1).re, (u : ZRing 1).im⟩ :=
      QuadraticAlgebra.ext rfl rfl
    set a := (u : ZRing 1).re; set b := (u : ZRing 1).im
    have hcomp : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 := by linarith
    have hb_le : b ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
    have hb_ge : -1 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
    have ha_le : a ≤ 1 := by nlinarith [sq_nonneg (a + 2 * b)]
    have ha_ge : -1 ≤ a := by nlinarith [sq_nonneg (a + 2 * b)]
    interval_cases a <;> interval_cases b <;> norm_num at h1 <;> try omega
    · exact ⟨3, Units.ext (hu_pair.trans hp3.symm), fun j hj ↦ hunique j 3 hj⟩
    · exact ⟨2, Units.ext (hu_pair.trans hp2.symm), fun j hj ↦ hunique j 2 hj⟩
    · exact ⟨4, Units.ext (hu_pair.trans hp4.symm), fun j hj ↦ hunique j 4 hj⟩
    · exact ⟨1, Units.ext (hu_pair.trans hp1.symm), fun j hj ↦ hunique j 1 hj⟩
    · exact ⟨5, Units.ext (hu_pair.trans hp5.symm), fun j hj ↦ hunique j 5 hj⟩
    · exact ⟨0, Units.ext (hu_pair.trans hp0.symm), fun j hj ↦ hunique j 0 hj⟩
  · rw [zRing_norm_eq] at hm1
    nlinarith [sq_nonneg (2 * (u : ZRing 1).re + (u : ZRing 1).im), sq_nonneg (u : ZRing 1).im]

private noncomputable def zmodEquivOfExhaust {G : Type*} [CommGroup G] (n : ℕ) [NeZero n]
    (g : G) (hg_pow : g ^ n = 1)
    (hex : ∀ u : G, ∃ k : Fin n, u = g ^ (k : ℕ) ∧
      ∀ j : Fin n, g ^ (j : ℕ) = g ^ (k : ℕ) → j = k) :
    ZMod n ≃+ Additive G := by
  let fn : {φ : ℤ →+ Additive G // φ n = 0} :=
    ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
      rw [zmultiplesHom_apply]; change Additive.ofMul (g ^ (n : ℤ)) = 0
      rw [zpow_natCast, hg_pow]; rfl⟩
  let f : ZMod n →+ Additive G := ZMod.lift n fn
  have hf_val : ∀ x : ZMod n, f x = Additive.ofMul (g ^ x.val) := fun x ↦ by
    have hx : ((x.val : ℤ) : ZMod n) = x := by simp
    conv_lhs => rw [← hx]
    change ZMod.lift n fn (x.val : ℤ) = _
    rw [ZMod.lift_coe]
    dsimp only [fn]
    rw [zmultiplesHom_apply]
    change Additive.ofMul (g ^ (x.val : ℤ)) = _
    rw [zpow_natCast]
  refine AddEquiv.ofBijective f ?_
  constructor
  · intro x y hxy
    rw [hf_val, hf_val] at hxy
    have hpow : g ^ x.val = g ^ y.val := Additive.ofMul.injective hxy
    let fx : Fin n := ⟨x.val, x.val_lt⟩
    let fy : Fin n := ⟨y.val, y.val_lt⟩
    obtain ⟨k, hk_eq, hk⟩ := hex (g ^ y.val)
    have hx_eq : fx = k := hk fx (hpow.trans hk_eq)
    have hy_eq : fy = k := hk fy hk_eq
    exact ZMod.val_injective n (congrArg Fin.val (hx_eq.trans hy_eq.symm))
  · intro u
    obtain ⟨k, hk, _⟩ := hex (Additive.toMul u)
    refine ⟨(k.val : ZMod n), ?_⟩
    rw [hf_val, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt, ← hk]; rfl

private noncomputable def zmodTwoProdIntEquivOfDecomp {G : Type*} [CommGroup G]
    (e g : G) (he2 : e ^ 2 = 1)
    (hdecomp : ∀ u : G, ∃! p : Bool × ℤ, u = (if p.1 then e else 1) * g ^ p.2) :
    (ZMod 2 × ℤ) ≃+ Additive G := by
  let fne : {φ : ℤ →+ Additive G // φ 2 = 0} :=
    ⟨zmultiplesHom (Additive G) (Additive.ofMul e), by
      rw [zmultiplesHom_apply]; change Additive.ofMul (e ^ (2 : ℤ)) = 0
      rw [zpow_ofNat, he2]; rfl⟩
  let fe : ZMod 2 →+ Additive G := ZMod.lift 2 fne
  let fg : ℤ →+ Additive G := zmultiplesHom (Additive G) (Additive.ofMul g)
  have hfe : ∀ x : ZMod 2,
      Additive.toMul (fe x) = if x.val = 1 then e else 1 := fun x ↦ by
    have hx : ((x.val : ℤ) : ZMod 2) = x := by simp
    conv_lhs => rw [← hx]
    change Additive.toMul (ZMod.lift 2 fne (x.val : ℤ)) = _
    rw [ZMod.lift_coe]
    dsimp only [fne]
    rw [zmultiplesHom_apply]
    change e ^ (x.val : ℤ) = if x.val = 1 then e else 1
    rcases (show x.val = 0 ∨ x.val = 1 by have := x.val_lt; omega) with hv | hv <;> simp [hv]
  refine AddEquiv.ofBijective (fe.coprod fg) ?_
  constructor
  · rintro ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ h
    simp only [AddMonoidHom.coprod_apply] at h
    have hmul : Additive.toMul (fe x₁) * g ^ n₁ = Additive.toMul (fe x₂) * g ^ n₂ :=
      Additive.ofMul.injective h
    rw [hfe x₁, hfe x₂] at hmul
    obtain ⟨_, _, huniq⟩ := hdecomp ((if x₂.val = 1 then e else 1) * g ^ n₂)
    have hp := huniq (decide (x₁.val = 1), n₁) (by simp [hmul])
    have hq := huniq (decide (x₂.val = 1), n₂) (by simp)
    have heq := hp.trans hq.symm
    have hx : x₁ = x₂ := by
      have hdec := congrArg Prod.fst heq
      have h1 := x₁.val_lt
      have h2 := x₂.val_lt
      simp only [decide_eq_decide] at hdec
      exact ZMod.val_injective 2 (by omega)
    have hn : n₁ = n₂ := congrArg Prod.snd heq
    exact Prod.ext hx hn
  · intro u
    obtain ⟨⟨b, n⟩, hu, _⟩ := hdecomp (Additive.toMul u)
    refine ⟨(if b then 1 else 0, n), ?_⟩
    apply Additive.toMul.injective
    simp only [AddMonoidHom.coprod_apply, toMul_add]
    have hfg : Additive.toMul (fg n) = g ^ n := rfl
    rw [hfe, hfg, hu]
    cases b <;> rfl

private theorem unitGenThree_pow_even (n : ℤ) :
    unitGenThree ^ (2 * n) = unitOmega 3 ^ n := by
  rw [zpow_mul, zpow_ofNat, sq_unitGenThree]

private theorem norm_unitGenThree_even (n : ℤ) :
    (((unitGenThree ^ (2 * n) : (ZRing 3)ˣ) : ZRing 3)).norm = 1 := by
  rw [unitGenThree_pow_even]; exact norm_unitOmega_zpow 3 n

private theorem norm_unitGenThree_odd (n : ℤ) :
    (((unitGenThree ^ (2 * n + 1) : (ZRing 3)ˣ) : ZRing 3)).norm = -1 := by
  rw [zpow_add_one, Units.val_mul, Nz_lemma_mul, norm_unitGenThree_even n]; decide

private theorem zRingThree_units_decomp (u : (ZRing 3)ˣ) :
    ∃! p : Bool × ℤ,
      u = (if p.1 then (-1 : (ZRing 3)ˣ) else 1) * unitGenThree ^ p.2 := by
  have hsign_norm : ∀ (b : Bool) (v : (ZRing 3)ˣ),
      (((if b then (-1 : (ZRing 3)ˣ) else 1) * v : (ZRing 3)ˣ) : ZRing 3).norm =
        (v : ZRing 3).norm := by
    intro b v; cases b <;> simp
  have hex : ∃ p : Bool × ℤ,
      u = (if p.1 then (-1 : (ZRing 3)ˣ) else 1) * unitGenThree ^ p.2 := by
    rcases unit_norm_one_or_neg_one u with h1 | hm1
    · obtain ⟨⟨b, n⟩, hb, _⟩ := norm_one_unit_decomp_of_ge_two (by decide) h1
      exact ⟨(b, 2 * n), by rw [unitGenThree_pow_even]; exact hb⟩
    · have hu' : (((u * unitGenThree⁻¹ : (ZRing 3)ˣ) : ZRing 3)).norm = 1 := by
        rw [Units.val_mul, Nz_lemma_mul, hm1]
        have : (((unitGenThree⁻¹ : (ZRing 3)ˣ) : ZRing 3)).norm = -1 := by decide
        rw [this]; ring
      obtain ⟨⟨b, n⟩, hb, _⟩ := norm_one_unit_decomp_of_ge_two (by decide) hu'
      refine ⟨(b, 2 * n + 1), ?_⟩
      calc u = (u * unitGenThree⁻¹) * unitGenThree := by simp
        _ = ((if b then -1 else 1) * unitOmega 3 ^ n) * unitGenThree := by rw [hb]
        _ = (if b then -1 else 1) * unitGenThree ^ (2 * n + 1) := by
          rw [zpow_add_one, unitGenThree_pow_even, mul_assoc]
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have hnorm_eq : (((unitGenThree ^ q.2 : (ZRing 3)ˣ) : ZRing 3)).norm =
      (((unitGenThree ^ p.2 : (ZRing 3)ˣ) : ZRing 3)).norm := by
    have hv := congrArg (fun v : (ZRing 3)ˣ ↦ (v : ZRing 3).norm) (hq.symm.trans hp)
    rwa [hsign_norm, hsign_norm] at hv
  rcases Int.even_or_odd p.2 with ⟨mp, hmp⟩ | ⟨mp, hmp⟩ <;>
    rcases Int.even_or_odd q.2 with ⟨mq, hmq⟩ | ⟨mq, hmq⟩
  · rw [show mp + mp = 2 * mp by omega] at hmp
    rw [show mq + mq = 2 * mq by omega] at hmq
    have hnorm1 : (u : ZRing 3).norm = 1 := by
      rw [hp, hsign_norm, hmp, norm_unitGenThree_even]
    obtain ⟨_, _, huniq⟩ := norm_one_unit_decomp_of_ge_two (by decide) hnorm1
    have eq_p := huniq (p.1, mp) (by dsimp only; rw [← unitGenThree_pow_even, ← hmp]; exact hp)
    have eq_q := huniq (q.1, mq) (by dsimp only; rw [← unitGenThree_pow_even, ← hmq]; exact hq)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_q.trans eq_p.symm)
    exact Prod.ext h1 (by omega)
  · exfalso
    rw [show mp + mp = 2 * mp by omega] at hmp
    rw [hmp, hmq, norm_unitGenThree_even, norm_unitGenThree_odd] at hnorm_eq
    omega
  · exfalso
    rw [show mq + mq = 2 * mq by omega] at hmq
    rw [hmp, hmq, norm_unitGenThree_even, norm_unitGenThree_odd] at hnorm_eq
    omega
  · have hu' : (((u * unitGenThree⁻¹ : (ZRing 3)ˣ) : ZRing 3)).norm = 1 := by
      have hm1 : (u : ZRing 3).norm = -1 := by
        rw [hp, hsign_norm, hmp, norm_unitGenThree_odd]
      rw [Units.val_mul, Nz_lemma_mul, hm1]
      have : (((unitGenThree⁻¹ : (ZRing 3)ˣ) : ZRing 3)).norm = -1 := by decide
      rw [this]; ring
    obtain ⟨_, _, huniq⟩ := norm_one_unit_decomp_of_ge_two (by decide) hu'
    have eq_p := huniq (p.1, mp) (by
      dsimp only
      rw [hp, hmp, zpow_add_one, unitGenThree_pow_even, mul_assoc, mul_inv_cancel_right])
    have eq_q := huniq (q.1, mq) (by
      dsimp only
      rw [hq, hmq, zpow_add_one, unitGenThree_pow_even, mul_assoc, mul_inv_cancel_right])
    obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_q.trans eq_p.symm)
    exact Prod.ext h1 (by omega)

/-- Complete classification of `(ZRing z)ˣ` and its explicit generators for all $z \in \mathbb{Z}$:
- $z = 0$: isomorphic to $\mathbb{Z}/4\mathbb{Z}$, generated by $i_0$ (and by $-i_0$);
- $z = \pm 1$: isomorphic to $\mathbb{Z}/6\mathbb{Z}$, generated by $\pm i_{\pm 1}$ respectively;
- $z = 2 \vee z \ge 4$ (resp. $z = -2 \vee z \le -4$): isomorphic to
  $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$, generated by $-1$ and $\pm i_z$ respectively;
- $z = \pm 3$: isomorphic to $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$, generated by $-1$ and
  $-1 \pm i_{\pm 3}$ respectively. -/
theorem theorem_units (z : ℤ) :
    (z = 0 →
      Nonempty (Additive (ZRing z)ˣ ≃+ ZMod 4) ∧
        Subgroup.zpowers (unitOmega z) = ⊤ ∧ Subgroup.zpowers (-unitOmega z) = ⊤) ∧
    (z = 1 →
      Nonempty (Additive (ZRing z)ˣ ≃+ ZMod 6) ∧ Subgroup.zpowers (unitOmega z) = ⊤) ∧
    (z = -1 →
      Nonempty (Additive (ZRing z)ˣ ≃+ ZMod 6) ∧ Subgroup.zpowers (-unitOmega z) = ⊤) ∧
    ((z = 2 ∨ 4 ≤ z) →
      Nonempty (Additive (ZRing z)ˣ ≃+ ZMod 2 × ℤ) ∧
        Subgroup.closure ({-1, unitOmega z} : Set (ZRing z)ˣ) = ⊤) ∧
    ((z = -2 ∨ z ≤ -4) →
      Nonempty (Additive (ZRing z)ˣ ≃+ ZMod 2 × ℤ) ∧
        Subgroup.closure ({-1, -unitOmega z} : Set (ZRing z)ˣ) = ⊤) ∧
    (z = 3 →
      Nonempty (Additive (ZRing 3)ˣ ≃+ ZMod 2 × ℤ) ∧
        Subgroup.closure ({-1, unitGenThree} : Set (ZRing 3)ˣ) = ⊤) ∧
    (z = -3 →
      Nonempty (Additive (ZRing (-3))ˣ ≃+ ZMod 2 × ℤ) ∧
        Subgroup.closure ({-1, unitGenNegThree} : Set (ZRing (-3))ˣ) = ⊤) := by
  have hclosure_two : ∀ {G : Type} [CommGroup G] (e g : G),
      (∀ u : G, ∃ p : Bool × ℤ, u = (if p.1 then e else 1) * g ^ p.2) →
      Subgroup.closure ({e, g} : Set G) = ⊤ := fun {G} _ e g hex ↦ by
    rw [eq_top_iff]; intro u _
    obtain ⟨⟨b, n⟩, rfl⟩ := hex u
    refine Subgroup.mul_mem _ ?_ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) n)
    cases b
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
  have hz_pos_two_or_ge_four : ∀ {z' : ℤ}, (z' = 2 ∨ 4 ≤ z') →
      ∀ u : (ZRing z')ˣ, ∃! p : Bool × ℤ,
        u = (if p.1 then (-1 : (ZRing z')ˣ) else 1) * unitOmega z' ^ p.2 := by
    intro z' hz' u
    have hnorm1 : (u : ZRing z').norm = 1 := by
      rcases unit_norm_one_or_neg_one u with h1 | hm1
      · exact h1
      · exfalso
        rcases hz' with rfl | hz4
        · exact (ex_non_neg_sol (by decide : |(2 : ℤ)| ≤ 2) (by decide : (-1 : ℤ) < 0)).2
            (isRepresented_iff.mpr ⟨u, hm1⟩)
        · exact not_isRepresented_neg_one_of_ge_four hz4 (isRepresented_iff.mpr ⟨u, hm1⟩)
    exact norm_one_unit_decomp_of_ge_two (by omega) hnorm1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨⟨(zmodEquivOfExhaust 4 (unitOmega 0)
      (Units.ext val_unitOmega_zero_pows.2.2.2.2) zRingZero_units_exhaust).symm⟩, ?_, ?_⟩
    · rw [eq_top_iff]; intro u _
      obtain ⟨k, rfl, _⟩ := zRingZero_units_exhaust u
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    · rw [eq_top_iff]; intro u _
      obtain ⟨k, hk, _⟩ := zRingZero_units_exhaust u
      have hinv : unitOmega 0 = (-unitOmega 0)⁻¹ := Units.ext (by ext <;> simp)
      rw [show u = (-unitOmega 0)⁻¹ ^ (k : ℕ) by rw [← hinv, hk]]
      exact Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers (-unitOmega 0))) _
  · rintro rfl
    refine ⟨⟨(zmodEquivOfExhaust 6 (unitOmega 1)
      (Units.ext val_unitOmega_one_pows.2.2.2.2.2.2) zRingOne_units_exhaust).symm⟩, ?_⟩
    rw [eq_top_iff]; intro u _
    obtain ⟨k, rfl, _⟩ := zRingOne_units_exhaust u
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · rintro rfl
    let e := Units.mapEquiv (phi 1).toMulEquiv
    have he_gen : e (unitOmega 1) = -unitOmega (-1) := Units.ext (by ext <;> simp [e])
    have hex_neg1 : ∀ u : (ZRing (-1))ˣ, ∃ k : Fin 6, u = (-unitOmega (-1)) ^ (k : ℕ) ∧
        ∀ j : Fin 6, (-unitOmega (-1)) ^ (j : ℕ) = (-unitOmega (-1)) ^ (k : ℕ) → j = k := by
      intro u
      obtain ⟨k, hk, huniq⟩ := zRingOne_units_exhaust (e.symm u)
      refine ⟨k, ?_, fun j hj ↦ huniq j ?_⟩
      · calc u = e (e.symm u) := (e.apply_symm_apply u).symm
          _ = e (unitOmega 1 ^ (k : ℕ)) := by rw [hk]
          _ = (-unitOmega (-1)) ^ (k : ℕ) := by rw [map_pow, he_gen]
      · apply e.injective; simpa only [map_pow, he_gen] using hj
    have hpow6 : (-unitOmega (-1)) ^ 6 = 1 := by
      have h16 : unitOmega 1 ^ 6 = 1 := Units.ext val_unitOmega_one_pows.2.2.2.2.2.2
      rw [← he_gen, ← map_pow, h16, map_one]
    refine ⟨⟨(zmodEquivOfExhaust 6 (-unitOmega (-1)) hpow6 hex_neg1).symm⟩, ?_⟩
    rw [eq_top_iff]; intro u _
    obtain ⟨k, rfl, _⟩ := hex_neg1 u
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · intro hz'
    have hdecomp := hz_pos_two_or_ge_four hz'
    exact ⟨⟨(zmodTwoProdIntEquivOfDecomp (-1) (unitOmega z) (Units.ext (by simp))
      hdecomp).symm⟩, hclosure_two (-1) (unitOmega z) fun u ↦ ⟨_, (hdecomp u).choose_spec.1⟩⟩
  · intro hz'
    let e : (ZRing z)ˣ ≃* (ZRing (-z))ˣ := Units.mapEquiv (phi z).toMulEquiv
    have he_neg1 : e (-1) = -1 := Units.ext (by ext <;> simp [e])
    have he_om : e (-unitOmega z) = unitOmega (-z) := Units.ext (by ext <;> simp [e])
    have hz_pos : -z = 2 ∨ 4 ≤ -z := by omega
    have hdecomp : ∀ u : (ZRing z)ˣ, ∃! p : Bool × ℤ,
        u = (if p.1 then (-1 : (ZRing z)ˣ) else 1) * (-unitOmega z) ^ p.2 := by
      intro u
      obtain ⟨p, hp, huniq⟩ := hz_pos_two_or_ge_four hz_pos (e u)
      have hmap_p : ∀ q : Bool × ℤ,
          e ((if q.1 then (-1 : (ZRing z)ˣ) else 1) * (-unitOmega z) ^ q.2) =
            (if q.1 then (-1 : (ZRing (-z))ˣ) else 1) * unitOmega (-z) ^ q.2 := by
        intro q; rw [map_mul, map_zpow, he_om]
        cases q.1 <;> simp [he_neg1]
      refine ⟨p, ?_, fun q hq ↦ huniq q ?_⟩
      · apply e.injective; rw [hmap_p, hp]
      · dsimp only at hq ⊢; rw [← hmap_p, ← hq]
    exact ⟨⟨(zmodTwoProdIntEquivOfDecomp (-1) (-unitOmega z) (Units.ext (by simp))
      hdecomp).symm⟩, hclosure_two (-1) (-unitOmega z) fun u ↦ ⟨_, (hdecomp u).choose_spec.1⟩⟩
  · intro _
    exact ⟨⟨(zmodTwoProdIntEquivOfDecomp (-1) unitGenThree (Units.ext (by simp))
      zRingThree_units_decomp).symm⟩,
      hclosure_two (-1) unitGenThree fun u ↦ ⟨_, (zRingThree_units_decomp u).choose_spec.1⟩⟩
  · intro _
    let e : (ZRing 3)ˣ ≃* (ZRing (-3))ˣ := Units.mapEquiv (phi 3).toMulEquiv
    have he_neg1 : e (-1) = -1 := Units.ext (by ext <;> simp [e])
    have he_gen : e unitGenThree = unitGenNegThree := Units.ext (by ext <;> simp [e])
    have hdecomp : ∀ u : (ZRing (-3))ˣ, ∃! p : Bool × ℤ,
        u = (if p.1 then (-1 : (ZRing (-3))ˣ) else 1) * unitGenNegThree ^ p.2 := by
      intro u
      obtain ⟨p, hp, huniq⟩ := zRingThree_units_decomp (e.symm u)
      have hmap_p : ∀ q : Bool × ℤ,
          e ((if q.1 then (-1 : (ZRing 3)ˣ) else 1) * unitGenThree ^ q.2) =
            (if q.1 then (-1 : (ZRing (-3))ˣ) else 1) * unitGenNegThree ^ q.2 := by
        intro q; rw [map_mul, map_zpow, he_gen]
        cases q.1 <;> simp [he_neg1]
      refine ⟨p, ?_, fun q hq ↦ huniq q ?_⟩
      · calc u = e (e.symm u) := (e.apply_symm_apply u).symm
          _ = _ := by rw [hp, hmap_p]
      · apply e.injective; rw [e.apply_symm_apply, hmap_p, hq]
    exact ⟨⟨(zmodTwoProdIntEquivOfDecomp (-1) unitGenNegThree (Units.ext (by simp))
      hdecomp).symm⟩,
      hclosure_two (-1) unitGenNegThree fun u ↦ ⟨_, (hdecomp u).choose_spec.1⟩⟩

/-- Parity characterization of `(ZRing 3)ˣ` under $g = -1 + i_3$: norm-$1$ units are signed even
powers $\pm g^{2n}$ and norm-$-1$ units are signed odd powers $\pm g^{2n+1}$. -/
theorem example_units_z3 :
    Subgroup.closure ({-1, unitGenThree} : Set (ZRing 3)ˣ) = ⊤ ∧
    (∀ u : (ZRing 3)ˣ,
      ((u : ZRing 3).norm = 1 ↔
        ∃ n : ℤ, u = unitGenThree ^ (2 * n) ∨ u = -(unitGenThree ^ (2 * n))) ∧
      ((u : ZRing 3).norm = -1 ↔
        ∃ n : ℤ, u = unitGenThree ^ (2 * n + 1) ∨ u = -(unitGenThree ^ (2 * n + 1)))) := by
  refine ⟨((theorem_units 3).2.2.2.2.2.1 rfl).2, fun u ↦ ⟨?_, ?_⟩⟩
  · refine ⟨fun h1 ↦ ?_, ?_⟩
    · obtain ⟨⟨b, n⟩, hb, _⟩ := norm_one_unit_decomp_of_ge_two (by decide) h1
      rw [← unitGenThree_pow_even] at hb
      cases b
      · exact ⟨n, Or.inl (by simpa using hb)⟩
      · exact ⟨n, Or.inr (by simpa [neg_mul] using hb)⟩
    · rintro ⟨n, rfl | rfl⟩
      · exact norm_unitGenThree_even n
      · rw [Units.val_neg, QuadraticAlgebra.norm_neg]; exact norm_unitGenThree_even n
  · refine ⟨fun hm1 ↦ ?_, ?_⟩
    · obtain ⟨⟨b, k⟩, hk, _⟩ := zRingThree_units_decomp u
      rcases Int.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exfalso
        rw [hk, show n + n = 2 * n by omega] at hm1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, norm_unitGenThree_even] at hm1
          omega
        · simp only [↓reduceIte, neg_one_mul, Units.val_neg, QuadraticAlgebra.norm_neg,
            norm_unitGenThree_even] at hm1
          omega
      · cases b
        · exact ⟨n, Or.inl (by simpa using hk)⟩
        · exact ⟨n, Or.inr (by simpa [neg_mul] using hk)⟩
    · rintro ⟨n, rfl | rfl⟩
      · exact norm_unitGenThree_odd n
      · rw [Units.val_neg, QuadraticAlgebra.norm_neg]; exact norm_unitGenThree_odd n

/-- Solvability of $x^2 + zxy + y^2 = -1$ iff $z \in \{-3, 3\}$, and equivalence of solvability for
$M$ and $-M$ when $z \in \{-3, 3\}$. -/
theorem coro_z_eq_three_sol_neg_one :
    (∀ z : ℤ, IsRepresented z (-1) ↔ z = -3 ∨ z = 3) ∧
    (∀ z ∈ ({-3, 3} : Set ℤ), ∀ M : ℤ, IsRepresented z M ↔ IsRepresented z (-M)) := by
  refine ⟨fun z ↦ ⟨fun hrep ↦ ?_, ?_⟩, fun z hz M ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := isRepresented_iff.mp hrep
    by_contra hne; push Not at hne
    rcases le_or_gt 0 z with hz0 | hz0
    · by_cases hz2 : z ≤ 2
      · exact (ex_non_neg_sol (abs_le.mpr ⟨by omega, hz2⟩) (by decide : (-1 : ℤ) < 0)).2
          (isRepresented_iff.mpr ⟨γ, hγ⟩)
      · exact not_isRepresented_neg_one_of_ge_four (by omega) (isRepresented_iff.mpr ⟨γ, hγ⟩)
    · by_cases hz2 : -2 ≤ z
      · exact (ex_non_neg_sol (abs_le.mpr ⟨hz2, by omega⟩) (by decide : (-1 : ℤ) < 0)).2
          (isRepresented_iff.mpr ⟨γ, hγ⟩)
      · exact not_isRepresented_neg_one_of_ge_four (z := -z) (by omega)
          (isRepresented_iff.mpr ⟨phi z γ, by rw [norm_phi, hγ]⟩)
  · rintro (rfl | rfl)
    · exact isRepresented_iff.mpr ⟨⟨1, 1⟩, by decide⟩
    · exact isRepresented_iff.mpr ⟨⟨1, -1⟩, by decide⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hmul : ∀ {z' N : ℤ} (δ : ZRing z'), δ.norm = -1 → IsRepresented z' N →
        IsRepresented z' (-N) := fun δ hδ hrep ↦ by
      obtain ⟨γ, hγ⟩ := isRepresented_iff.mp hrep
      exact isRepresented_iff.mpr ⟨δ * γ, by rw [Nz_lemma_mul, hδ, hγ]; ring⟩
    rcases hz with rfl | rfl
    · exact ⟨hmul ⟨1, 1⟩ (by decide), fun h ↦ neg_neg M ▸ hmul ⟨1, 1⟩ (by decide) h⟩
    · exact ⟨hmul ⟨1, -1⟩ (by decide), fun h ↦ neg_neg M ▸ hmul ⟨1, -1⟩ (by decide) h⟩

/-- Simultaneous integer representations of $-169$ and $169$ in $\mathbb{Z}[i_{39}]$. -/
theorem exa_z39 :
    (⟨5, -1⟩ : ZRing 39).norm = -169 ∧ IsRepresented 39 (-169) ∧
    (⟨13, 0⟩ : ZRing 39).norm = 169 ∧ IsRepresented 39 169 :=
  ⟨by decide, isRepresented_iff.mpr ⟨⟨5, -1⟩, by decide⟩,
    by decide, isRepresented_iff.mpr ⟨⟨13, 0⟩, by decide⟩⟩

/-! ### Section 4.3 (completed): Positive solutions and uniqueness (`coro_pos_sol`) -/

private theorem unique_unit_in_subbranch_sqrt {z M : ℤ} (hz : 0 ≤ z) (hM : 0 < M)
    {α : ZRing z} (hα : IsDiophantineSolution z M α) :
    ∃! ε : (ZRing z)ˣ,
      toRealZRing z ((ε : ZRing z) * α) ∈ subbranch z M ⟨Real.sqrt (M : ℝ), 0⟩ := by
  have hM_ne : M ≠ 0 := hM.ne'
  have hsL : (⟨Real.sqrt (M : ℝ), 0⟩ : RealZRing z) ∈ levelSet z M := sqrt_mem_levelSet hM
  have hαL : toRealZRing z α ∈ levelSet z M :=
    toRealZRing_mem_levelSet_iff.mpr (isDiophantineSolution_iff.mp hα)
  have hnorm_unit : ∀ ε : (ZRing z)ˣ,
      toRealZRing z ((ε : ZRing z) * α) ∈ subbranch z M ⟨Real.sqrt (M : ℝ), 0⟩ →
      (ε : ZRing z).norm = 1 := fun ε hmem ↦ by
    have hL := toRealZRing_mem_levelSet_iff.mp (subbranch_subset_levelSet z M _ hmem)
    rw [Nz_lemma_mul, isDiophantineSolution_iff.mp hα] at hL
    exact mul_right_cancel₀ hM_ne (by linarith)
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · obtain ⟨hdisj, hunion⟩ := (prop_part_of_branches hM_ne hsL).1 rfl hM
    have hpow4 : unitOmega 0 ^ (4 : ℤ) = 1 := by
      rw [zpow_ofNat]; exact Units.ext val_unitOmega_zero_pows.2.2.2.2
    have hcyc4 : ∀ β : RealZRing 0, (Ipos 0 ^ (4 : ℤ)) β = β := fun β ↦ by
      change (Ipos 0) ((Ipos 0) ((Ipos 0) ((Ipos 0) β))) = β; ext <;> simp
    rw [← hunion, Set.mem_iUnion₂] at hαL
    obtain ⟨j, hj_mem, hj⟩ := hαL
    let ε₀ : (ZRing 0)ˣ := unitOmega 0 ^ (-(j : ℤ))
    refine ⟨ε₀, ?_, fun ε hε ↦ ?_⟩
    · dsimp only [ε₀]
      rw [← Ipos_zpow_toRealZRing, ← Ipos_zpow_mem_subbranch_iff (n := (j : ℤ)), perm_zpow_cancel]
      exact hj
    · obtain ⟨k, rfl, _⟩ := zRingZero_units_exhaust ε
      let j' : ℕ := if (k : ℕ) = 0 then 4 else 4 - (k : ℕ)
      have hj'_mem : j' ∈ Finset.Icc 1 4 := by fin_cases k <;> decide
      have hsum : ((k : ℕ) : ℤ) + (j' : ℤ) = 4 := by fin_cases k <;> decide
      have hα_in_j' : toRealZRing 0 α ∈
          subbranch 0 M ((Ipos 0 ^ (j' : ℤ)) ⟨Real.sqrt (M : ℝ), 0⟩) := by
        rw [← Ipos_zpow_mem_subbranch_iff (n := (k : ℕ)), ← Equiv.Perm.mul_apply, ← zpow_add,
          hsum, hcyc4, Ipos_zpow_toRealZRing, zpow_natCast]
        exact hε
      have hjeq : j' = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hj'_mem hj_mem hne) hα_in_j' hj
      subst hjeq
      dsimp only [ε₀]
      rw [← zpow_natCast, show ((k : ℕ) : ℤ) = 4 - (j' : ℤ) by omega, zpow_sub, hpow4, one_mul,
        ← zpow_neg]
  · rcases eq_or_lt_of_le (show 1 ≤ z by omega) with rfl | hz_gt
    · obtain ⟨hdisj, hunion⟩ := (prop_part_of_branches hM_ne hsL).2.1 rfl hM
      have hpow6 : unitOmega 1 ^ (6 : ℤ) = 1 := by
        rw [zpow_ofNat]; exact Units.ext val_unitOmega_one_pows.2.2.2.2.2.2
      have hcyc6 : ∀ β : RealZRing 1, (Ipos 1 ^ (6 : ℤ)) β = β := fun β ↦ by
        change (Ipos 1) ((Ipos 1) ((Ipos 1) ((Ipos 1) ((Ipos 1) ((Ipos 1) β))))) = β
        ext <;> simp
      rw [← hunion, Set.mem_iUnion₂] at hαL
      obtain ⟨j, hj_mem, hj⟩ := hαL
      let ε₀ : (ZRing 1)ˣ := unitOmega 1 ^ (-(j : ℤ))
      refine ⟨ε₀, ?_, fun ε hε ↦ ?_⟩
      · dsimp only [ε₀]
        rw [← Ipos_zpow_toRealZRing, ← Ipos_zpow_mem_subbranch_iff (n := (j : ℤ)), perm_zpow_cancel]
        exact hj
      · obtain ⟨k, rfl, _⟩ := zRingOne_units_exhaust ε
        let j' : ℕ := if (k : ℕ) = 0 then 6 else 6 - (k : ℕ)
        have hj'_mem : j' ∈ Finset.Icc 1 6 := by fin_cases k <;> decide
        have hsum : ((k : ℕ) : ℤ) + (j' : ℤ) = 6 := by fin_cases k <;> decide
        have hα_in_j' : toRealZRing 1 α ∈
            subbranch 1 M ((Ipos 1 ^ (j' : ℤ)) ⟨Real.sqrt (M : ℝ), 0⟩) := by
          rw [← Ipos_zpow_mem_subbranch_iff (n := (k : ℕ)), ← Equiv.Perm.mul_apply, ← zpow_add,
            hsum, hcyc6, Ipos_zpow_toRealZRing, zpow_natCast]
          exact hε
        have hjeq : j' = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hj'_mem hj_mem hne) hα_in_j' hj
        subst hjeq
        dsimp only [ε₀]
        rw [← zpow_natCast, show ((k : ℕ) : ℤ) = 6 - (j' : ℤ) by omega, zpow_sub, hpow6, one_mul,
          ← zpow_neg]
    · obtain ⟨hdisj, hunion⟩ := ((prop_part_of_branches hM_ne hsL).2.2 hz_gt
        (isBranch_branchOf hsL) (mem_branchOf_self hsL)).2
      rw [← hunion] at hαL
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hαL
      obtain ⟨j, k, hk, hj⟩ := hαL
      let b₀ : Bool := decide (k = -1)
      let ε₀ : (ZRing z)ˣ := (if b₀ then -1 else 1) * unitOmega z ^ (-j)
      have hα_in_p : ∀ (b : Bool) (n : ℤ),
          toRealZRing z ((((if b then (-1 : (ZRing z)ˣ) else 1) *
            unitOmega z ^ (-n) : (ZRing z)ˣ) : ZRing z) * α) ∈
            subbranch z M ⟨Real.sqrt (M : ℝ), 0⟩ ↔
          toRealZRing z α ∈ subbranch z M
            ((Ipos z ^ n) ((if b then (-1 : ℤ) else 1) • ⟨Real.sqrt (M : ℝ), 0⟩)) := by
        intro b n
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, one_zsmul]
          rw [← Ipos_zpow_toRealZRing, ← Ipos_zpow_mem_subbranch_iff (n := n), perm_zpow_cancel]
        · simp only [↓reduceIte, neg_one_zsmul, Units.val_neg, neg_one_mul]
          rw [show -(↑(unitOmega z ^ (-n)) : ZRing z) * α =
              -(((unitOmega z ^ (-n) : (ZRing z)ˣ) : ZRing z) * α) by ring,
            map_neg, ← Ipos_zpow_toRealZRing,
            show (subbranch z M ⟨Real.sqrt (M : ℝ), 0⟩) =
              subbranch z M (-(-⟨Real.sqrt (M : ℝ), 0⟩)) by rw [neg_neg],
            neg_mem_subbranch_neg_iff,
            ← Ipos_zpow_mem_subbranch_iff (n := n), perm_zpow_cancel]
      have hε₀_mem : toRealZRing z ((ε₀ : ZRing z) * α) ∈
          subbranch z M ⟨Real.sqrt (M : ℝ), 0⟩ := by
        dsimp only [ε₀]; rw [hα_in_p]
        rcases hk with rfl | rfl <;> simpa [b₀] using hj
      refine ⟨ε₀, hε₀_mem, fun ε hε ↦ ?_⟩
      obtain ⟨⟨b, m⟩, hε_eq, _⟩ :=
        norm_one_unit_decomp_of_ge_two (by omega) (hnorm_unit ε hε)
      have hε' : ε = (if b then -1 else 1) * unitOmega z ^ (-(-m)) := by simpa using hε_eq
      rw [hε'] at hε ⊢
      have hm_mem := (hα_in_p b (-m)).mp hε
      have h₀_mem := (hα_in_p b₀ j).mp hε₀_mem
      have hpair_eq : (-m, if b then (-1 : ℤ) else 1) = (j, if b₀ then (-1 : ℤ) else 1) := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj
          (by cases b <;> simp) (by cases b₀ <;> simp) hne) hm_mem h₀_mem
      have hj_eq : -m = j := Prod.mk.inj hpair_eq |>.1
      have hb_eq : b = b₀ := by
        have := Prod.mk.inj hpair_eq |>.2
        cases hb : b <;> cases hb₀ : b₀ <;> simp [hb, hb₀] at this ⊢
      rw [hb_eq, hj_eq]

/-- Positive-solution reduction and unit uniqueness (`\label{coro_pos_sol}`): for $z \ge 0$ and
$M > 0$, solvability of $x^2 + zxy + y^2 = M$ is equivalent to existence of a positive solution
($x, y \ge 0$). Every solution $\alpha$ admits a unique unit $\varepsilon$ in `(ZRing z)ˣ`
placing $\varepsilon \alpha$ in the half-open positive subbranch $B_{\sqrt{M}}$ (`x > 0, y \ge 0`),
and $\varepsilon$ is unique among all positive solutions (`x \ge 0, y \ge 0`) iff $\alpha$ is not
associated to a positive integer (in particular whenever $M$ is not a square, or $M > 1$ and
$\alpha$ is primitive). -/
theorem coro_pos_sol {z M : ℤ} (hz : 0 ≤ z) (hM : 0 < M) :
    (IsRepresented z M ↔ ∃ β : ZRing z, IsPosSolution z M β) ∧
    (∀ α : ZRing z, IsDiophantineSolution z M α →
      (∃! ε : (ZRing z)ˣ,
        toRealZRing z ((ε : ZRing z) * α) ∈ subbranch z M ⟨Real.sqrt (M : ℝ), 0⟩) ∧
      (∃ ε : (ZRing z)ˣ, IsPosSolution z M ((ε : ZRing z) * α)) ∧
      ((¬∃ k : ℕ, 0 < k ∧ Associated α (k : ZRing z)) →
        ∃! ε : (ZRing z)ˣ, IsPosSolution z M ((ε : ZRing z) * α))) := by
  have hsub_to_pos : ∀ β : ZRing z,
      toRealZRing z β ∈ subbranch z M ⟨Real.sqrt (M : ℝ), 0⟩ →
      IsPosSolution z M β ∧ 0 < β.re := fun β hβ ↦ by
    rw [mem_subbranch_sqrt_iff hz hM, toRealZRing_mem_levelSet_iff, re_toRealZRing,
      im_toRealZRing] at hβ
    have hre : 0 < β.re := by exact_mod_cast hβ.2.1
    have him : 0 ≤ β.im := by exact_mod_cast hβ.2.2
    exact ⟨isPosSolution_iff.mpr ⟨hβ.1, hre.le, him⟩, hre⟩
  refine ⟨⟨fun hrep ↦ ?_, fun ⟨β, hβ⟩ ↦ isRepresented_iff.mpr ⟨β, (isPosSolution_iff.mp hβ).1⟩⟩,
    fun α hα ↦ ?_⟩
  · obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep
    obtain ⟨ε, hε, _⟩ := unique_unit_in_subbranch_sqrt hz hM (isDiophantineSolution_iff.mpr hα)
    exact ⟨(ε : ZRing z) * α, (hsub_to_pos _ hε).1⟩
  · obtain ⟨ε₀, hε₀, huniq₀⟩ := unique_unit_in_subbranch_sqrt hz hM hα
    refine ⟨⟨ε₀, hε₀, huniq₀⟩, ⟨ε₀, (hsub_to_pos _ hε₀).1⟩, fun hnot_assoc ↦ ?_⟩
    refine ⟨ε₀, (hsub_to_pos _ hε₀).1, fun ε hε ↦ huniq₀ ε ?_⟩
    obtain ⟨hnorm, hre, him⟩ := isPosSolution_iff.mp hε
    rcases eq_or_lt_of_le hre with hre0 | hre_pos
    · exfalso
      have him_pos : 0 < ((ε : ZRing z) * α).im := by
        rw [zRing_norm_eq, ← hre0] at hnorm
        rcases eq_or_lt_of_le him with him0 | hp
        · rw [← him0] at hnorm; simp at hnorm; omega
        · exact hp
      let k : ℕ := ((ε : ZRing z) * α).im.toNat
      have hk_im : (k : ℤ) = ((ε : ZRing z) * α).im := Int.toNat_of_nonneg him
      have hk_pos : 0 < k := by omega
      have hk_cast : (k : ZRing z) = ⟨(k : ℤ), 0⟩ := by
        rw [← Int.cast_natCast]; ext <;> simp
      have hk_eq : ((ε : ZRing z) * α) = (unitOmega z : ZRing z) * (k : ZRing z) := by
        rw [hk_cast]
        ext
        · rw [← hre0, zRing_mul_re]; simp
        · rw [zRing_mul_im]; simp [hk_im]
      refine hnot_assoc ⟨k, hk_pos, ⟨ε * (unitOmega z)⁻¹, ?_⟩⟩
      calc α * (((ε * (unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z))
          = (((ε : ZRing z) * α)) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) := by
            rw [Units.val_mul]; ring
        _ = (k : ZRing z) * (((unitOmega z * (unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z)) := by
            rw [hk_eq, Units.val_mul]; ring
        _ = (k : ZRing z) := by rw [mul_inv_cancel, Units.val_one, mul_one]
    · rw [mem_subbranch_sqrt_iff hz hM, toRealZRing_mem_levelSet_iff, re_toRealZRing,
        im_toRealZRing]
      exact ⟨hnorm, by exact_mod_cast hre_pos, by exact_mod_cast him⟩

/-- Boundary check for `coro_pos_sol`: at $z = 3$, $M = 4$, and $\alpha = 2 \in \mathbb{Z}[i_3]$,
the distinct units $\varepsilon_1 = 1$ and $\varepsilon_2 = i_3$ yield the two non-negative
solutions $(2, 0)$ and $(0, 2)$ of $x^2 + 3xy + y^2 = 4$. -/
theorem counterexample_coro_pos_sol_square :
    let α : ZRing 3 := ⟨2, 0⟩
    0 ≤ (3 : ℤ) ∧ 0 < (4 : ℤ) ∧ IsDiophantineSolution 3 4 α ∧
      (1 : (ZRing 3)ˣ) ≠ unitOmega 3 ∧
      IsPosSolution 3 4 (((1 : (ZRing 3)ˣ) : ZRing 3) * α) ∧
      IsPosSolution 3 4 (((unitOmega 3 : (ZRing 3)ˣ) : ZRing 3) * α) := by
  refine ⟨by decide, by decide, isDiophantineSolution_iff.mpr (by decide), ?_, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun u : (ZRing 3)ˣ ↦ (u : ZRing 3).re) h
    simp at hv
  · exact isPosSolution_iff.mpr (by simp [zRing_norm_eq])
  · exact isPosSolution_iff.mpr (by simp [zRing_norm_eq])

/-- Non-solvability of $x^2 + 6xy + y^2 = 7$ over $\mathbb{Z}$ via `coro_pos_sol`. -/
theorem example_exist_sol : ¬IsRepresented 6 7 := by
  intro hrep
  obtain ⟨β, hβ⟩ := ((coro_pos_sol (by decide) (by decide)).1).mp hrep
  obtain ⟨hnorm, hre, him⟩ := isPosSolution_iff.mp hβ
  rw [zRing_norm_eq] at hnorm
  rcases eq_or_lt_of_le hre with hre0 | hre_pos
  · rw [← hre0] at hnorm; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, zero_add] at hnorm
    by_cases h2 : β.im ≤ 2
    · interval_cases β.im <;> omega
    · nlinarith
  · rcases eq_or_lt_of_le him with him0 | him_pos
    · rw [← him0] at hnorm; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero] at hnorm
      by_cases h2 : β.re ≤ 2
      · interval_cases β.re <;> omega
      · nlinarith
    · have : 1 ≤ β.re * β.im := by nlinarith
      nlinarith

end Papers.arxiv_2411_00649
