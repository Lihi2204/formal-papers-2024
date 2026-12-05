module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19130.Basic
public import Papers.arxiv_2402_19130.SemilinearDuality

import PaperLib.Analysis.OperatorTheory.ElementaryOperator.LocalAlgebraic
import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Classification of Adjacency-Preserving Maps on Rank-One Nilpotents

Formalization of Proposition 2.13 of Hosseinzadeh and Petek
(`arXiv:2402.19130`, Section 2), classifying surjective maps $\psi$ on $\mathcal{N}_1(\mathcal{X})
\cup \{0\}$ preserving linear dependence and rank-one adjacency $\sim$ in both directions on a
real or complex Banach space $\mathcal{X}$ of dimension at least three, together with the
finite-dimensional and $n \times n$ matrix counterparts, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_19130.three_le_rank_of_not_finiteDimensional`,
  `Papers.arxiv_2402_19130.three_le_rank_of_three_le_finrank`:
  lower bounds `3 ≤ Module.rank 𝕜 X` for infinite-dimensional or `3 ≤ finrank` spaces.
- `Papers.arxiv_2402_19130.leftRay`, `Papers.arxiv_2402_19130.rightRay`:
  left and right rays $L_x = \{x \otimes g \in \mathcal{N}_1(\mathcal{X}) : g(x) = 0\}$ and
  $R_f = \{y \otimes f \in \mathcal{N}_1(\mathcal{X}) : f(y) = 0\}$.
- `Papers.arxiv_2402_19130.prop_DHB_infiniteDim`:
  infinite-dimensional Banach space classification into direct and dual linear/conjugate-linear
  forms (with reflexivity in the dual case).
- `Papers.arxiv_2402_19130.prop_DHB_finDim`:
  finite-dimensional ($\dim \mathcal{X} \ge 3$) classification into direct and dual semilinear
  forms over an arbitrary field automorphism $\tau : \mathbb{F} \simeq+* \mathbb{F}$.
- `Papers.arxiv_2402_19130.IsRankOneNilpMat`, `Papers.arxiv_2402_19130.prop_DHB_matrix`:
  $n \times n$ matrix ($n \ge 3$) classification into $\lambda(T) A \tau(T) A^{-1}$ and
  $\lambda(T) A \tau(T)^{\mathrm{tr}} A^{-1}$.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 2, Proposition 2.13, Steps 1–5:
  `leftRay`, `rightRay`, `prop_DHB_infiniteDim`, `prop_DHB_finDim`, `IsRankOneNilpMat`,
  `prop_DHB_matrix`.

## Formalization Notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2402_19130

/-! ### 1. Left and Right Rays in $\mathcal{N}_1(\mathcal{X})$ -/

section Rays

variable (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The left ray $L_x = \{T \in \mathcal{N}_1(X) : \mathrm{im}(T) = \mathbb{F} x\}$. -/
@[expose] def leftRay (x : X) : Set (X →L[𝕜] X) :=
  {T ∈ rankOneNilpotents 𝕜 X | LinearMap.range (T : Module.End 𝕜 X) = 𝕜 ∙ x}

/-- Definitional expansion of `leftRay`. -/
theorem leftRay_def (x : X) :
    leftRay 𝕜 x = {T ∈ rankOneNilpotents 𝕜 X | LinearMap.range (T : Module.End 𝕜 X) = 𝕜 ∙ x} :=
  rfl

/-- Membership characterization of `leftRay`. -/
@[simp, grind =] theorem mem_leftRay_iff_raw (x : X) (T : X →L[𝕜] X) :
    T ∈ leftRay 𝕜 x ↔ T ∈ rankOneNilpotents 𝕜 X ∧ LinearMap.range (T : Module.End 𝕜 X) = 𝕜 ∙ x :=
  Iff.rfl

/-- The right ray $R_f = \{T \in \mathcal{N}_1(X) : \ker(T) = \ker(f)\}$. -/
@[expose] def rightRay (f : StrongDual 𝕜 X) : Set (X →L[𝕜] X) :=
  {T ∈ rankOneNilpotents 𝕜 X |
    LinearMap.ker (T : Module.End 𝕜 X) = LinearMap.ker (f : X →ₗ[𝕜] 𝕜)}

/-- Definitional expansion of `rightRay`. -/
theorem rightRay_def (f : StrongDual 𝕜 X) :
    rightRay 𝕜 f = {T ∈ rankOneNilpotents 𝕜 X |
      LinearMap.ker (T : Module.End 𝕜 X) = LinearMap.ker (f : X →ₗ[𝕜] 𝕜)} :=
  rfl

/-- Membership characterization of `rightRay`. -/
@[simp, grind =] theorem mem_rightRay_iff_raw (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) :
    T ∈ rightRay 𝕜 f ↔ T ∈ rankOneNilpotents 𝕜 X ∧
      LinearMap.ker (T : Module.End 𝕜 X) = LinearMap.ker (f : X →ₗ[𝕜] 𝕜) :=
  Iff.rfl

end Rays

/-! ### 2. Linear Independence, Dual Separation, and Ray Structure Helpers -/

section Helpers

private lemma not_li_pair_iff_exists_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ LinearIndependent K ![x, y] ↔ ∃ c : K, c ≠ 0 ∧ y = c • x := by
  refine ⟨fun hnli ↦ ?_, fun ⟨c, _, hcx⟩ hli ↦ ?_⟩
  · obtain ⟨g, hsum, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hnli
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
    have hg1 : g 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_smul, add_zero, smul_eq_zero] at hsum
      fin_cases i <;> exact hgi (by first | exact hsum.resolve_right hx | exact h1)
    refine ⟨-(g 1)⁻¹ * g 0, mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hg1)) fun h0 ↦ ?_, ?_⟩
    · rw [h0, zero_smul, zero_add, smul_eq_zero] at hsum; exact hg1 (hsum.resolve_right hy)
    · simpa [smul_smul, inv_mul_cancel₀ hg1, neg_smul] using
        congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
  · have h0 := Fintype.linearIndependent_iff.mp hli ![c, (-1 : K)]
      (by simp [Fin.sum_univ_two, hcx]) 1
    simp at h0

private lemma span_singleton_eq_of_eq_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} {c : K} (hc : c ≠ 0) (h : y = c • x) : (K ∙ x) = (K ∙ y) := by
  rw [h]; exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) x).symm

private lemma span_singleton_eq_iff_not_li {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    (K ∙ x) = (K ∙ y) ↔ ¬ LinearIndependent K ![x, y] := by
  rw [not_li_pair_iff_exists_smul hx hy]
  refine ⟨fun hspan ↦ ?_, fun ⟨c, hc, h⟩ ↦ span_singleton_eq_of_eq_smul hc h⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_span_singleton_self y)
  exact ⟨c, fun h0 ↦ hy (by rw [← hc, h0, zero_smul]), hc.symm⟩

private lemma mk_eq_mk_iff_not_li {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk K u hu = Projectivization.mk K v hv ↔ ¬ LinearIndependent K ![u, v] := by
  rw [Projectivization.mk_eq_mk_iff_mem_span hu hv, ← span_singleton_eq_iff_not_li hu hv]
  refine ⟨fun hmem ↦ ?_, fun hspan ↦ hspan ▸ Submodule.mem_span_singleton_self u⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact (span_singleton_eq_of_eq_smul (fun h0 ↦ hu (by rw [← hc, h0, zero_smul])) hc.symm).symm

private lemma li_pair_symm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} (h : LinearIndependent K ![x, y]) : LinearIndependent K ![y, x] := by
  have heq : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [heq]; exact h.comp _ (Equiv.injective _)

private lemma exists_notMem_span_pair_of_three_le_rank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V) (x y : V) :
    ∃ z : V, z ∉ Submodule.span K ({x, y} : Set V) := by
  by_contra! hall
  have hle : Module.rank K V ≤ 2 := by
    rw [← rank_top, ← eq_top_iff.mpr fun z _ ↦ hall z]
    exact (rank_span_le _).trans (Cardinal.mk_insert_le.trans (by
      rw [Cardinal.mk_singleton]; exact one_add_one_eq_two.le))
  exact absurd (hV.trans hle) (by norm_num)

private lemma exists_notMem_span_singleton_of_three_le_rank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V) (x : V) :
    ∃ y : V, y ∉ K ∙ x := by
  obtain ⟨y, hy⟩ := exists_notMem_span_pair_of_three_le_rank hV x x
  exact ⟨y, by simpa using hy⟩

private lemma li_pair_of_notMem_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x) : LinearIndependent K ![x, y] := by
  by_contra hn
  obtain ⟨c, _, rfl⟩ := (not_li_pair_iff_exists_smul hx fun h ↦ hy (by simp [h])).mp hn
  exact hy (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

private lemma li_triple_of_notMem_span_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y z : V} (hxy : LinearIndependent K ![x, y])
    (hz : z ∉ Submodule.span K ({x, y} : Set V)) : LinearIndependent K ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  have hc2 : c 2 = 0 := by
    by_contra hc20
    have h1 : c 2 • z = -(c 0 • x + c 1 • y) := eq_neg_of_add_eq_zero_right hc
    refine hz (Submodule.mem_span_pair.mpr ⟨-(c 2)⁻¹ * c 0, -(c 2)⁻¹ * c 1, ?_⟩)
    calc (-(c 2)⁻¹ * c 0) • x + (-(c 2)⁻¹ * c 1) • y
        = (c 2)⁻¹ • (-(c 0 • x + c 1 • y)) := by
          simp only [smul_neg, smul_add, smul_smul, neg_mul, neg_smul]; rw [neg_add_rev, add_comm]
      _ = (c 2)⁻¹ • (c 2 • z) := by rw [← h1]
      _ = z := inv_smul_smul₀ hc20 z
  rw [hc2, zero_smul, add_zero] at hc
  have h01 := Fintype.linearIndependent_iff.mp hxy ![c 0, c 1] (by rw [Fin.sum_univ_two]; exact hc)
  intro i; fin_cases i <;> [exact h01 0; exact h01 1; exact hc2]

/-- An infinite-dimensional vector space has rank at least $3$. -/
theorem three_le_rank_of_not_finiteDimensional {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (hinf : ¬ FiniteDimensional K V) : 3 ≤ Module.rank K V := by
  by_contra! hlt; exact hinf (Module.rank_lt_aleph0_iff.mp (hlt.trans (by norm_num)))

/-- A finite-dimensional vector space of `finrank ≥ 3` has rank at least $3$. -/
theorem three_le_rank_of_three_le_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : 3 ≤ Module.finrank K V) : 3 ≤ Module.rank K V := by
  rw [← Module.finrank_eq_rank]; exact_mod_cast hV

section NormedDualHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_dual_apply_eq_one_of_ne_zero {x : X} (hx : x ≠ 0) :
    ∃ f : StrongDual 𝕜 X, f x = 1 := by
  have hli : LinearIndependent 𝕜 (fun _ : Fin (0 + 1) ↦ x) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      fin_cases i
      simpa [smul_eq_zero, hx] using hg
  obtain ⟨f, hf1, _⟩ := PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero
    (n := 0) (v := fun _ : Fin (0 + 1) ↦ x) hli
  exact ⟨f, by simpa using hf1⟩

private lemma exists_apply_eq_one_of_dual_ne_zero {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    ∃ x : X, f x = 1 := by
  have hex : ∃ y : X, f y ≠ 0 := by by_contra! hall; exact hf (ContinuousLinearMap.ext hall)
  obtain ⟨y, hy⟩ := hex
  exact ⟨(f y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩

private lemma mem_span_pair_iff_forall_dual_eq_zero (u v x : X) :
    x ∈ Submodule.span 𝕜 ({u, v} : Set X) ↔
      ∀ f : StrongDual 𝕜 X, f u = 0 → f v = 0 → f x = 0 := by
  refine ⟨fun hx f hfu hfv ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx; simp [hfu, hfv]
  · by_contra hx
    by_cases hu : u = 0
    · subst hu
      by_cases hv : v = 0
      · subst hv
        obtain ⟨f, hfx⟩ := exists_dual_apply_eq_one_of_ne_zero (𝕜 := 𝕜) (x := x)
          (fun h ↦ hx (by rw [h]; exact Submodule.zero_mem _))
        exact one_ne_zero (hfx.symm.trans (hall f (map_zero f) (map_zero f)))
      · obtain ⟨f, hfx, hfv⟩ :=
          PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero
            (𝕜 := 𝕜) (li_pair_of_notMem_span (y := x) hv fun hmem ↦ by
              obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hmem
              exact hx (Submodule.mem_span_pair.mpr ⟨0, b, by simp⟩))
        exact one_ne_zero (hfx.symm.trans (hall f (map_zero f) (by simpa using hfv 0)))
    · by_cases hv : v ∈ 𝕜 ∙ u
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        obtain ⟨f, hfx, hfu⟩ :=
          PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero
            (𝕜 := 𝕜) (li_pair_of_notMem_span (y := x) hu fun hmem ↦ by
              obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
              exact hx (Submodule.mem_span_pair.mpr ⟨a, 0, by simp⟩))
        have hfu0 : f u = 0 := by simpa using hfu 0
        exact one_ne_zero (hfx.symm.trans (hall f hfu0 (by rw [map_smul, hfu0, smul_zero])))
      · obtain ⟨f, hfx, huv0⟩ :=
          PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero
            (𝕜 := 𝕜) (li_triple_of_notMem_span_pair (z := x) (li_pair_of_notMem_span hu hv) hx)
        exact one_ne_zero (hfx.symm.trans (hall f (by simpa using huv0 0) (by simpa using huv0 1)))

private lemma exists_dual_ne_zero_apply_eq_zero_two (hX : 3 ≤ Module.rank 𝕜 X) (x y : X) :
    ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ f x = 0 ∧ f y = 0 := by
  obtain ⟨z, hz⟩ := exists_notMem_span_pair_of_three_le_rank hX x y
  rw [mem_span_pair_iff_forall_dual_eq_zero] at hz; push Not at hz
  obtain ⟨f, hfx, hfy, hfz⟩ := hz
  exact ⟨f, fun h0 ↦ hfz (by simp [h0]), hfx, hfy⟩

private lemma exists_ne_zero_apply_eq_zero_two (hX : 3 ≤ Module.rank 𝕜 X)
    (f g : StrongDual 𝕜 X) : ∃ x : X, x ≠ 0 ∧ f x = 0 ∧ g x = 0 := by
  let Φ : X →ₗ[𝕜] (Fin 2 → 𝕜) :=
    { toFun := fun x ↦ ![f x, g x]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hnotinj : ¬ Function.Injective Φ := fun hinj ↦ by
    have hle := Φ.lift_rank_le_of_injective hinj
    rw [rank_fun', Fintype.card_fin] at hle
    have h3 : Cardinal.lift.{u_1, u_2} (3 : Cardinal.{u_2}) ≤ Cardinal.lift.{u_1, u_2} 2 :=
      (Cardinal.lift_le.mpr hX).trans (hle.trans_eq
        (show Cardinal.lift.{u_2, u_1} (↑2 : Cardinal.{u_1}) = Cardinal.lift.{u_1, u_2} 2 by simp))
    rw [Cardinal.lift_le] at h3; norm_num at h3
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnotinj
  exact ⟨x - y, sub_ne_zero.mpr hne, by rw [map_sub, sub_eq_zero]; exact congrFun hxy 0,
    by rw [map_sub, sub_eq_zero]; exact congrFun hxy 1⟩

private lemma dual_mem_span_singleton_of_ker_le {f h : StrongDual 𝕜 X} (hf : f ≠ 0)
    (hker : ∀ x : X, f x = 0 → h x = 0) : h ∈ 𝕜 ∙ f := by
  obtain ⟨x₀, hx₀⟩ := exists_apply_eq_one_of_dual_ne_zero hf
  refine Submodule.mem_span_singleton.mpr ⟨h x₀, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have h0 := hker (x - (f x) • x₀) (by rw [map_sub, map_smul, hx₀, smul_eq_mul, mul_one, sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
  rw [smul_apply, smul_eq_mul, mul_comm, h0]

private lemma dual_ker_eq_iff_not_li {f g : StrongDual 𝕜 X} (hf : f ≠ 0) (hg : g ≠ 0) :
    LinearMap.ker (f : X →ₗ[𝕜] 𝕜) = LinearMap.ker (g : X →ₗ[𝕜] 𝕜) ↔
      ¬ LinearIndependent 𝕜 ![f, g] := by
  rw [← span_singleton_eq_iff_not_li hf hg]
  refine ⟨fun hker ↦ le_antisymm ?_ ?_, fun hspan ↦ ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact dual_mem_span_singleton_of_ker_le hg fun z hgz ↦ by
      have hz : z ∈ LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := hker.symm ▸ hgz; exact hz
  · rw [Submodule.span_singleton_le_iff_mem]
    exact dual_mem_span_singleton_of_ker_le hf fun z hfz ↦ by
      have hz : z ∈ LinearMap.ker (g : X →ₗ[𝕜] 𝕜) := hker ▸ hfz; exact hz
  · obtain ⟨c, hc, rfl⟩ := (not_li_pair_iff_exists_smul hf hg).mp
      ((span_singleton_eq_iff_not_li hf hg).mp hspan)
    ext z; simp [hc]

private lemma dual_not_li_of_ker_eq {f g : StrongDual 𝕜 X} (hf : f ≠ 0) (hg : g ≠ 0)
    (hker : LinearMap.ker (f : X →ₗ[𝕜] 𝕜) = LinearMap.ker (g : X →ₗ[𝕜] 𝕜)) :
    ¬ LinearIndependent 𝕜 ![f, g] :=
  (dual_ker_eq_iff_not_li hf hg).mp hker

private lemma dual_mem_span_pair_iff_forall_apply_eq_zero {f g : StrongDual 𝕜 X}
    (hf : f ≠ 0) (hg : g ≠ 0) (h : StrongDual 𝕜 X) :
    h ∈ Submodule.span 𝕜 ({f, g} : Set (StrongDual 𝕜 X)) ↔
      ∀ x : X, f x = 0 → g x = 0 → h x = 0 := by
  refine ⟨fun hh x hfx hgx ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hh; simp [hfx, hgx]
  · by_cases hgf : g ∈ 𝕜 ∙ f
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hgf
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
        (dual_mem_span_singleton_of_ker_le hf fun x hfx ↦ hall x hfx (by simp [hfx]))
      exact Submodule.mem_span_pair.mpr ⟨a, 0, by simp⟩
    · have hex_pair : ∀ (a b : StrongDual 𝕜 X), a ≠ 0 → b ∉ 𝕜 ∙ a →
          ∃ x : X, a x = 0 ∧ b x = 1 := fun a b ha hba ↦ by
        have hnotle : ¬ ∀ x : X, a x = 0 → b x = 0 := fun hle ↦
          hba (dual_mem_span_singleton_of_ker_le ha hle)
        push Not at hnotle; obtain ⟨y, hay, hby⟩ := hnotle
        exact ⟨(b y)⁻¹ • y, by rw [map_smul, hay, smul_zero],
          by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hby]⟩
      obtain ⟨x₁, hfx₁, hgx₁⟩ := hex_pair f g hf hgf
      obtain ⟨x₂, hgx₂, hfx₂⟩ := hex_pair g f hg fun hmem ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
        have hc0 : c ≠ 0 := fun h0 ↦ hf (by simp [h0])
        exact hgf (Submodule.mem_span_singleton.mpr ⟨c⁻¹, by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)
      refine Submodule.mem_span_pair.mpr ⟨h x₂, h x₁, ContinuousLinearMap.ext fun x ↦ ?_⟩
      have hhz := hall (x - (f x) • x₂ - (g x) • x₁) (by simp [hfx₂, hfx₁]) (by simp [hgx₂, hgx₁])
      simp only [map_sub, map_smul, smul_eq_mul, add_apply, smul_apply] at hhz ⊢
      linear_combination -hhz

private lemma exists_dual_apply_eq_zero_and_li (hX : 3 ≤ Module.rank 𝕜 X)
    {x : X} (hx : x ≠ 0) {f : StrongDual 𝕜 X} (hf : f ≠ 0) (hfx : f x = 0) :
    ∃ f₁ : StrongDual 𝕜 X, f₁ x = 0 ∧ LinearIndependent 𝕜 ![f, f₁] := by
  obtain ⟨y, hfy⟩ := exists_apply_eq_one_of_dual_ne_zero hf
  have hy_notMem : y ∉ 𝕜 ∙ x := fun hmem ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [map_smul, hfx, smul_zero] at hfy; exact zero_ne_one hfy
  obtain ⟨z, hz⟩ := exists_notMem_span_pair_of_three_le_rank hX x y
  obtain ⟨f₁, hf₁z, hf₁xy⟩ :=
    PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero
      (𝕜 := 𝕜) (li_triple_of_notMem_span_pair (li_pair_of_notMem_span hx hy_notMem) hz)
  refine ⟨f₁, by simpa using hf₁xy 0, li_pair_of_notMem_span hf fun hmem ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h2 : f₁ y = 0 := by simpa using hf₁xy 1
  rw [← hc, smul_apply, smul_eq_mul, hfy, mul_one] at h2
  have h0 : f₁ = 0 := by rw [← hc, h2, zero_smul]
  simp [h0] at hf₁z

private lemma exists_apply_eq_zero_and_li (hX : 3 ≤ Module.rank 𝕜 X)
    {x : X} (hx : x ≠ 0) {f : StrongDual 𝕜 X} (hf : f ≠ 0) (_hfx : f x = 0) :
    ∃ x₁ : X, f x₁ = 0 ∧ LinearIndependent 𝕜 ![x, x₁] := by
  obtain ⟨z₀, hfz₀⟩ := exists_apply_eq_one_of_dual_ne_zero hf
  obtain ⟨y, hy⟩ := exists_notMem_span_pair_of_three_le_rank hX x z₀
  refine ⟨y - (f y) • z₀, by simp [hfz₀], li_pair_of_notMem_span hx fun hmem ↦ hy ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact Submodule.mem_span_pair.mpr ⟨c, f y, by rw [hc, sub_add_cancel]⟩

private lemma exists_dual_li_pair (hX : 3 ≤ Module.rank 𝕜 X) {f₁ : StrongDual 𝕜 X}
    (hf₁ : f₁ ≠ 0) : ∃ f₂ : StrongDual 𝕜 X, f₂ ≠ 0 ∧ LinearIndependent 𝕜 ![f₁, f₂] := by
  obtain ⟨x₀, hx₀⟩ := exists_apply_eq_one_of_dual_ne_zero hf₁
  obtain ⟨x₁, hx₁⟩ := exists_notMem_span_singleton_of_three_le_rank hX x₀
  obtain ⟨f₂, hf₂1, hf₂0⟩ :=
    PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero
      (𝕜 := 𝕜) (li_pair_of_notMem_span (fun h ↦ by simp [h] at hx₀) hx₁)
  have hf₂ : f₂ ≠ 0 := fun h0 ↦ by simp [h0] at hf₂1
  refine ⟨f₂, hf₂, li_pair_of_notMem_span hf₁ fun hmem ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : f₂ x₀ = 0 := by simpa using hf₂0 0
  rw [← hc, smul_apply, smul_eq_mul, hx₀, mul_one] at h0
  exact hf₂ (by rw [← hc, h0, zero_smul])

/-- Every element of $L_x$ ($x \ne 0$) has the form $x \otimes f$ with $f \ne 0$ and $f(x) = 0$. -/
theorem mem_leftRay_iff {x : X} (hx : x ≠ 0) (T : X →L[𝕜] X) :
    T ∈ leftRay 𝕜 x ↔ ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ f x = 0 ∧ T = rankOneOp x f := by
  refine ⟨fun ⟨hT, hrng⟩ ↦ ?_, fun ⟨f, hf, hfx, hT⟩ ↦
    hT ▸ ⟨(rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩, range_rankOneOp hf⟩⟩
  obtain ⟨y, g, hy, hg, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp T).mp hT.1
  have hgy : g y = 0 := ((rankOneOp_mem_rankOneNilpotents_iff y g).mp hT).2.2
  rw [range_rankOneOp hg, span_singleton_eq_iff_not_li hy hx] at hrng
  obtain ⟨c, hc, hy_eq⟩ := (not_li_pair_iff_exists_smul hy hx).mp hrng
  refine ⟨c⁻¹ • g, smul_ne_zero (inv_ne_zero hc) hg, ?_, ?_⟩
  · have hgx : g x = 0 := by rw [hy_eq, map_smul, hgy, smul_zero]
    change c⁻¹ * g x = 0; rw [hgx, mul_zero]
  · ext z; simp only [rankOneOp_apply, smul_apply, smul_eq_mul]
    rw [hy_eq, smul_smul, mul_right_comm, inv_mul_cancel₀ hc, one_mul]

/-- Every element of $R_f$ ($f \ne 0$) has the form $x \otimes f$ with $x \ne 0$ and $f(x) = 0$. -/
theorem mem_rightRay_iff {f : StrongDual 𝕜 X} (hf : f ≠ 0) (T : X →L[𝕜] X) :
    T ∈ rightRay 𝕜 f ↔ ∃ x : X, x ≠ 0 ∧ f x = 0 ∧ T = rankOneOp x f := by
  refine ⟨fun ⟨hT, hker⟩ ↦ ?_, fun ⟨x, hx, hfx, hT⟩ ↦
    hT ▸ ⟨(rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩, ker_rankOneOp hx⟩⟩
  obtain ⟨y, g, hy, hg, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp T).mp hT.1
  have hgy : g y = 0 := ((rankOneOp_mem_rankOneNilpotents_iff y g).mp hT).2.2
  rw [ker_rankOneOp hy] at hker
  obtain ⟨c, hc, hg_eq⟩ := (not_li_pair_iff_exists_smul hf hg).mp
    ((dual_ker_eq_iff_not_li hf hg).mp hker.symm)
  refine ⟨c • y, smul_ne_zero hc hy, ?_, ?_⟩
  · have hfy : f y = 0 :=
      (mul_eq_zero.mp (by simpa [hg_eq] using hgy : c * f y = 0)).resolve_left hc
    simp [hfy]
  · ext z; simp only [rankOneOp_apply, hg_eq, smul_apply, smul_eq_mul, smul_smul, mul_comm]

private lemma mem_leftRay_inter_rightRay_imp_smul {x : X} (hx : x ≠ 0)
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) {T : X →L[𝕜] X}
    (hTL : T ∈ leftRay 𝕜 x) (hTR : T ∈ rightRay 𝕜 f) :
    ∃ c : 𝕜, c ≠ 0 ∧ T = c • rankOneOp x f := by
  obtain ⟨g, hg, _, rfl⟩ := (mem_leftRay_iff hx T).mp hTL
  have hker := hTR.2; rw [ker_rankOneOp hx] at hker
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (dual_mem_span_singleton_of_ker_le hf
    fun z hfz ↦ by have hz : z ∈ LinearMap.ker (g : X →ₗ[𝕜] 𝕜) := hker ▸ hfz; exact hz)
  exact ⟨c, fun h0 ↦ hg (by simp [h0]), by ext z; simp [smul_smul]⟩

private lemma leftRay_inter_rightRay_nonempty_iff {x : X} (hx : x ≠ 0)
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    (leftRay 𝕜 x ∩ rightRay 𝕜 f).Nonempty ↔ f x = 0 := by
  refine ⟨fun ⟨T, hTL, hTR⟩ ↦ ?_, fun hfx ↦
    ⟨rankOneOp x f, (mem_leftRay_iff hx _).mpr ⟨f, hf, hfx, rfl⟩,
      (mem_rightRay_iff hf _).mpr ⟨x, hx, hfx, rfl⟩⟩⟩
  obtain ⟨c, hc, hT⟩ := mem_leftRay_inter_rightRay_imp_smul hx hf hTL hTR
  rw [hT] at hTL
  have hmem : rankOneOp x (c • f) ∈ rankOneNilpotents 𝕜 X := by
    convert hTL.1 using 1; ext z; simp [smul_smul]
  exact (mul_eq_zero.mp
    ((rankOneOp_mem_rankOneNilpotents_iff x (c • f)).mp hmem).2.2).resolve_left hc

/-- Intersection $L_x \cap R_f$ consists of nonzero scalar multiples of $x \otimes f$. -/
theorem mem_leftRay_inter_rightRay_iff {x : X} (hx : x ≠ 0)
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) (hfx : f x = 0) (T : X →L[𝕜] X) :
    T ∈ leftRay 𝕜 x ∩ rightRay 𝕜 f ↔ ∃ c : 𝕜, c ≠ 0 ∧ T = c • rankOneOp x f := by
  refine ⟨fun ⟨hTL, hTR⟩ ↦ mem_leftRay_inter_rightRay_imp_smul hx hf hTL hTR, fun ⟨c, hc, hT⟩ ↦ ?_⟩
  rw [hT, show c • rankOneOp x f = rankOneOp x (c • f) by ext z; simp [smul_smul]]
  exact ⟨(mem_leftRay_iff hx _).mpr ⟨c • f, smul_ne_zero hc hf, by simp [hfx], rfl⟩,
    (mem_rightRay_iff hf _).mpr ⟨c • x, smul_ne_zero hc hx, by simp [hfx], by
      ext z; simp [smul_smul, mul_comm]⟩⟩

/-- Nonzero scalar multiples determine the same left ray. -/
theorem leftRay_eq_of_eq_smul {x y : X} {c : 𝕜} (hc : c ≠ 0) (h : y = c • x) :
    leftRay 𝕜 y = leftRay 𝕜 x := by
  have hspan : (𝕜 ∙ y) = (𝕜 ∙ x) := (span_singleton_eq_of_eq_smul hc h).symm
  ext T; simp [leftRay, hspan]

private lemma leftRay_eq_iff_not_li (hX : 3 ≤ Module.rank 𝕜 X) {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    leftRay 𝕜 x = leftRay 𝕜 y ↔ ¬ LinearIndependent 𝕜 ![x, y] := by
  rw [← span_singleton_eq_iff_not_li hx hy]
  refine ⟨fun hray ↦ ?_, fun hspan ↦ by ext T; simp [leftRay, hspan]⟩
  obtain ⟨f, hf, hfx, _⟩ := exists_dual_ne_zero_apply_eq_zero_two hX x x
  rw [← range_rankOneOp (x := x) hf,
    (show rankOneOp x f ∈ leftRay 𝕜 y from hray ▸ (mem_leftRay_iff hx _).mpr ⟨f, hf, hfx, rfl⟩).2]

private lemma rightRay_eq_iff_not_li (hX : 3 ≤ Module.rank 𝕜 X) {f g : StrongDual 𝕜 X}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    rightRay 𝕜 f = rightRay 𝕜 g ↔ ¬ LinearIndependent 𝕜 ![f, g] := by
  rw [← dual_ker_eq_iff_not_li hf hg]
  refine ⟨fun hray ↦ ?_, fun hker ↦ by ext T; simp [rightRay, hker]⟩
  obtain ⟨x, hx, hfx, _⟩ := exists_ne_zero_apply_eq_zero_two hX f f
  rw [← ker_rankOneOp (f := f) hx,
    (show rankOneOp x f ∈ rightRay 𝕜 g from hray ▸ (mem_rightRay_iff hf _).mpr ⟨x, hx, hfx, rfl⟩).2]

private lemma leftRay_ne_rightRay (hX : 3 ≤ Module.rank 𝕜 X) {x : X} (hx : x ≠ 0)
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) : leftRay 𝕜 x ≠ rightRay 𝕜 f := by
  intro heq
  by_cases hfx : f x = 0
  · obtain ⟨f₁, hf₁x, hli⟩ := exists_dual_apply_eq_zero_and_li hX hx hf hfx
    obtain ⟨y, hy, _, hro⟩ := (mem_rightRay_iff hf _).mp
      (show rankOneOp x f₁ ∈ rightRay 𝕜 f from
        heq ▸ (mem_leftRay_iff hx _).mpr ⟨f₁, hli.ne_zero 1, hf₁x, rfl⟩)
    have hker : LinearMap.ker (f₁ : X →ₗ[𝕜] 𝕜) = LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := by
      have h1 := congrArg (fun S : X →L[𝕜] X ↦ LinearMap.ker (S : Module.End 𝕜 X)) hro
      rwa [ker_rankOneOp hx, ker_rankOneOp hy] at h1
    exact dual_not_li_of_ker_eq hf (hli.ne_zero 1) hker.symm hli
  · obtain ⟨g, hg, hgx, _⟩ := exists_dual_ne_zero_apply_eq_zero_two hX x x
    have hL : rankOneOp x g ∈ leftRay 𝕜 x := (mem_leftRay_iff hx _).mpr ⟨g, hg, hgx, rfl⟩
    exact hfx ((leftRay_inter_rightRay_nonempty_iff hx hf).mp ⟨rankOneOp x g, hL, heq ▸ hL⟩)

private lemma rankOneAdj_rankOneOp_mem_iff {x : X} {f : StrongDual 𝕜 X}
    (hx : x ≠ 0) (hf : f ≠ 0) {N : X →L[𝕜] X} (hN : N ∈ rankOneNilpotents 𝕜 X) :
    RankOneAdj (rankOneOp x f) N ↔ N ∈ leftRay 𝕜 x ∨ N ∈ rightRay 𝕜 f := by
  obtain ⟨y, g, hy, hg, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp N).mp hN.1
  have hgy : g y = 0 := ((rankOneOp_mem_rankOneNilpotents_iff y g).mp hN).2.2
  rw [rankOneAdj_rankOneOp_iff hx hf hy hg, mem_leftRay_iff hx, mem_rightRay_iff hf]
  refine ⟨?_, ?_⟩
  · rintro (hnx | hnf)
    · obtain ⟨c, hc, rfl⟩ := (not_li_pair_iff_exists_smul hx hy).mp hnx
      have hgx : g x = 0 :=
        (mul_eq_zero.mp (by simpa [map_smul] using hgy : c * g x = 0)).resolve_left hc
      exact Or.inl ⟨c • g, smul_ne_zero hc hg, by simp [hgx], by ext z; simp [smul_smul, mul_comm]⟩
    · obtain ⟨c, hc, rfl⟩ := (not_li_pair_iff_exists_smul hf hg).mp hnf
      have hfy : f y = 0 := (mul_eq_zero.mp (by simpa using hgy : c * f y = 0)).resolve_left hc
      exact Or.inr ⟨c • y, smul_ne_zero hc hy, by simp [hfy], by ext z; simp [smul_smul, mul_comm]⟩
  · rintro (⟨g', hg', _, heq⟩ | ⟨y', hy', _, heq⟩)
    · left
      have hrng := congrArg (fun S : X →L[𝕜] X ↦ LinearMap.range (S : Module.End 𝕜 X)) heq
      rw [range_rankOneOp hg, range_rankOneOp hg', span_singleton_eq_iff_not_li hy hx] at hrng
      exact fun hli ↦ hrng (li_pair_symm hli)
    · right
      have hker := congrArg (fun S : X →L[𝕜] X ↦ LinearMap.ker (S : Module.End 𝕜 X)) heq
      rw [ker_rankOneOp hy, ker_rankOneOp hy'] at hker
      exact fun hli ↦ dual_not_li_of_ker_eq hf hg hker.symm hli

private lemma rankOneOp_ne_zero_of_mem {T : X →L[𝕜] X} (hT : T ∈ rankOneNilpotents 𝕜 X) :
    T ≠ 0 := by
  rintro rfl; have hrk := hT.1; rw [isRankOneOp_def] at hrk; simp at hrk

private lemma range_smul_rankOneOp {c : 𝕜} (hc : c ≠ 0) (x : X) {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    LinearMap.range ((c • rankOneOp x f : X →L[𝕜] X) : Module.End 𝕜 X) = 𝕜 ∙ x := by
  rw [show c • rankOneOp x f = rankOneOp x (c • f) by ext z; simp [smul_smul],
    range_rankOneOp (smul_ne_zero hc hf)]

private lemma ker_smul_rankOneOp {c : 𝕜} (hc : c ≠ 0) {x : X} (hx : x ≠ 0) (f : StrongDual 𝕜 X) :
    LinearMap.ker ((c • rankOneOp x f : X →L[𝕜] X) : Module.End 𝕜 X) =
      LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := by
  rw [show c • rankOneOp x f = rankOneOp (c • x) f by ext z; simp [smul_smul, mul_comm],
    ker_rankOneOp (smul_ne_zero hc hx)]

end NormedDualHelpers

end Helpers

/-! ### 3. Steps 1–3 of Proposition 2.13: Image of Rays and Dichotomy -/

section StepsOneToThree

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma not_li_of_psi_eq {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    {M N : X →L[𝕜] X} (hM : M ∈ rankOneNilpotents 𝕜 X) (hN : N ∈ rankOneNilpotents 𝕜 X)
    (heq : ψ M = ψ N) : ¬ LinearIndependent 𝕜 ![M, N] := by
  refine (hψ_dep M N hM hN).mpr fun hli ↦ ?_
  have h0 := Fintype.linearIndependent_iff.mp hli ![(1 : 𝕜), (-1 : 𝕜)]
    (by simp [Fin.sum_univ_two, heq]) 0
  simp at h0

private lemma image_leftRay_inter_image_rightRay_nonempty_iff
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    {x : X} (hx : x ≠ 0) {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    ((ψ '' leftRay 𝕜 x) ∩ (ψ '' rightRay 𝕜 f)).Nonempty ↔ f x = 0 := by
  refine ⟨?_, fun hfx ↦ ?_⟩
  · rintro ⟨_, ⟨M, hML, rfl⟩, ⟨N, hNR, heq⟩⟩
    obtain ⟨c, hc, hMeq⟩ := (not_li_pair_iff_exists_smul
      (rankOneOp_ne_zero_of_mem hNR.1) (rankOneOp_ne_zero_of_mem hML.1)).mp
      (not_li_of_psi_eq hψ_dep hNR.1 hML.1 heq)
    obtain ⟨u, hu, hfu, rfl⟩ := (mem_rightRay_iff hf N).mp hNR
    refine (leftRay_inter_rightRay_nonempty_iff hx hf).mp ⟨M, hML, ?_⟩
    have hMeq' : M = rankOneOp (c • u) f := by
      rw [hMeq]; ext z; simp [rankOneOp_apply, smul_smul, mul_comm]
    rw [hMeq']
    exact (mem_rightRay_iff hf _).mpr ⟨c • u, smul_ne_zero hc hu, by simp [hfu], rfl⟩
  · obtain ⟨T, hTL, hTR⟩ := (leftRay_inter_rightRay_nonempty_iff hx hf).mpr hfx
    exact ⟨ψ T, ⟨T, hTL, rfl⟩, ⟨T, hTR, rfl⟩⟩

private lemma rightRay_ne_of_adj_leftRay {y : X} {g g₁ : StrongDual 𝕜 X}
    (hy : y ≠ 0) (hg : g ≠ 0) (hg₁ : g₁ ≠ 0) (hgg₁ : LinearIndependent 𝕜 ![g, g₁])
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_maps : Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N)))
    {M M₁ N : X →L[𝕜] X} (hM : M ∈ rankOneNilpotents 𝕜 X) (hM₁ : M₁ ∈ rankOneNilpotents 𝕜 X)
    (hN : N ∈ rankOneNilpotents 𝕜 X)
    (hψM : ψ M = rankOneOp y g) (hψM₁ : ψ M₁ = rankOneOp y g₁)
    (hadjM : RankOneAdj M N) (hadjM₁ : RankOneAdj M₁ N) : ψ N ∈ leftRay 𝕜 y := by
  have h1 := (hψ_adj M N hM hN).mp hadjM
  have h2 := (hψ_adj M₁ N hM₁ hN).mp hadjM₁
  rw [hψM, rankOneAdj_rankOneOp_mem_iff hy hg (hψ_maps hN)] at h1
  rw [hψM₁, rankOneAdj_rankOneOp_mem_iff hy hg₁ (hψ_maps hN)] at h2
  rcases h1 with hL | hR
  · exact hL
  · rcases h2 with hL | hR₁
    · exact hL
    · exfalso
      obtain ⟨z, hz, _, hEq⟩ := (mem_rightRay_iff hg (ψ N)).mp hR
      obtain ⟨z₁, hz₁, _, hEq₁⟩ := (mem_rightRay_iff hg₁ (ψ N)).mp hR₁
      exact dual_not_li_of_ker_eq hg hg₁
        (by rw [← ker_rankOneOp (f := g) hz, ← hEq, hEq₁, ker_rankOneOp hz₁]) hgg₁

private lemma leftRay_ne_of_adj_rightRay {y y₁ : X} {g : StrongDual 𝕜 X}
    (hy : y ≠ 0) (hy₁ : y₁ ≠ 0) (hg : g ≠ 0) (hyy₁ : LinearIndependent 𝕜 ![y, y₁])
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_maps : Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N)))
    {M M₁ N : X →L[𝕜] X} (hM : M ∈ rankOneNilpotents 𝕜 X) (hM₁ : M₁ ∈ rankOneNilpotents 𝕜 X)
    (hN : N ∈ rankOneNilpotents 𝕜 X)
    (hψM : ψ M = rankOneOp y g) (hψM₁ : ψ M₁ = rankOneOp y₁ g)
    (hadjM : RankOneAdj M N) (hadjM₁ : RankOneAdj M₁ N) : ψ N ∈ rightRay 𝕜 g := by
  have h1 := (hψ_adj M N hM hN).mp hadjM
  have h2 := (hψ_adj M₁ N hM₁ hN).mp hadjM₁
  rw [hψM, rankOneAdj_rankOneOp_mem_iff hy hg (hψ_maps hN)] at h1
  rw [hψM₁, rankOneAdj_rankOneOp_mem_iff hy₁ hg (hψ_maps hN)] at h2
  rcases h1 with hL | hR
  · rcases h2 with hL₁ | hR
    · exfalso; exact ((span_singleton_eq_iff_not_li hy hy₁).mp (hL.2.symm.trans hL₁.2)) hyy₁
    · exact hR
  · exact hR

private lemma step1_ray_core (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_maps : Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N)))
    {R : Set (X →L[𝕜] X)} {M M₁ : X →L[𝕜] X}
    (hMR : M ∈ R) (hM₁R : M₁ ∈ R) (hRsub : R ⊆ rankOneNilpotents 𝕜 X)
    (hM_M₁_adj : RankOneAdj M M₁) (hM_M₁_li : LinearIndependent 𝕜 ![M, M₁])
    (hR_char : ∀ N ∈ rankOneNilpotents 𝕜 X, N ∈ R ↔ RankOneAdj M N ∧ RankOneAdj M₁ N) :
    (∃ y : X, y ≠ 0 ∧ ψ '' R = leftRay 𝕜 y) ∨
      (∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' R = rightRay 𝕜 g) := by
  have hM : M ∈ rankOneNilpotents 𝕜 X := hRsub hMR
  have hM₁ : M₁ ∈ rankOneNilpotents 𝕜 X := hRsub hM₁R
  obtain ⟨y, g, hy, hg, hψM⟩ := (isRankOneOp_iff_exists_rankOneOp (ψ M)).mp (hψ_maps hM).1
  have hgy : g y = 0 := ((rankOneOp_mem_rankOneNilpotents_iff y g).mp (hψM ▸ hψ_maps hM)).2.2
  have hnot_both : ¬ (ψ M₁ ∈ leftRay 𝕜 y ∧ ψ M₁ ∈ rightRay 𝕜 g) := by
    rintro ⟨hL, hR⟩
    obtain ⟨c, hc, hce⟩ := (mem_leftRay_inter_rightRay_iff hy hg hgy (ψ M₁)).mp ⟨hL, hR⟩
    exact ((hψ_dep M M₁ hM hM₁).mpr ((not_li_pair_iff_exists_smul
      (rankOneOp_ne_zero_of_mem (hψ_maps hM)) (rankOneOp_ne_zero_of_mem (hψ_maps hM₁))).mpr
        ⟨c, hc, by rw [hce, hψM]⟩)) hM_M₁_li
  have hadj₁ : RankOneAdj (ψ M) (ψ M₁) := (hψ_adj M M₁ hM hM₁).mp hM_M₁_adj
  rw [hψM, rankOneAdj_rankOneOp_mem_iff hy hg (hψ_maps hM₁)] at hadj₁
  rcases hadj₁ with hM₁L | hM₁R
  · refine Or.inl ⟨y, hy, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨N, hNR, rfl⟩
      obtain ⟨g₁, hg₁, hg₁y, hψM₁_eq⟩ := (mem_leftRay_iff hy (ψ M₁)).mp hM₁L
      have hgg₁ : LinearIndependent 𝕜 ![g, g₁] := by
        by_contra hnli
        exact hnot_both ⟨hM₁L, ((rightRay_eq_iff_not_li hX hg hg₁).mpr hnli) ▸
          (mem_rightRay_iff hg₁ (ψ M₁)).mpr ⟨y, hy, hg₁y, hψM₁_eq⟩⟩
      have hNadj := (hR_char N (hRsub hNR)).mp hNR
      exact rightRay_ne_of_adj_leftRay hy hg hg₁ hgg₁ hψ_maps hψ_adj hM hM₁ (hRsub hNR)
        hψM hψM₁_eq hNadj.1 hNadj.2
    · intro S hSL
      obtain ⟨N, hN, rfl⟩ := hψ_surj hSL.1
      obtain ⟨g₁, hg₁, _, hψM₁_eq⟩ := (mem_leftRay_iff hy (ψ M₁)).mp hM₁L
      exact ⟨N, (hR_char N hN).mpr
        ⟨(hψ_adj M N hM hN).mpr
            (by rw [hψM, rankOneAdj_rankOneOp_mem_iff hy hg hSL.1]; exact Or.inl hSL),
         (hψ_adj M₁ N hM₁ hN).mpr
           (by rw [hψM₁_eq, rankOneAdj_rankOneOp_mem_iff hy hg₁ hSL.1]; exact Or.inl hSL)⟩, rfl⟩
  · refine Or.inr ⟨g, hg, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨N, hNR, rfl⟩
      obtain ⟨y₁, hy₁, hgy₁, hψM₁_eq⟩ := (mem_rightRay_iff hg (ψ M₁)).mp hM₁R
      have hyy₁ : LinearIndependent 𝕜 ![y, y₁] := by
        by_contra hnli
        exact hnot_both ⟨((leftRay_eq_iff_not_li hX hy hy₁).mpr hnli) ▸
          (mem_leftRay_iff hy₁ (ψ M₁)).mpr ⟨g, hg, hgy₁, hψM₁_eq⟩, hM₁R⟩
      have hNadj := (hR_char N (hRsub hNR)).mp hNR
      exact leftRay_ne_of_adj_rightRay hy hy₁ hg hyy₁ hψ_maps hψ_adj hM hM₁ (hRsub hNR)
        hψM hψM₁_eq hNadj.1 hNadj.2
    · intro S hSR
      obtain ⟨N, hN, rfl⟩ := hψ_surj hSR.1
      obtain ⟨y₁, hy₁, _, hψM₁_eq⟩ := (mem_rightRay_iff hg (ψ M₁)).mp hM₁R
      exact ⟨N, (hR_char N hN).mpr
        ⟨(hψ_adj M N hM hN).mpr
            (by rw [hψM, rankOneAdj_rankOneOp_mem_iff hy hg hSR.1]; exact Or.inr hSR),
         (hψ_adj M₁ N hM₁ hN).mpr
           (by rw [hψM₁_eq, rankOneAdj_rankOneOp_mem_iff hy₁ hg hSR.1]; exact Or.inr hSR)⟩, rfl⟩

private lemma step1_leftRay (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_maps : Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N)))
    {x : X} (hx : x ≠ 0) :
    (∃ y : X, y ≠ 0 ∧ ψ '' leftRay 𝕜 x = leftRay 𝕜 y) ∨
      (∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' leftRay 𝕜 x = rightRay 𝕜 g) := by
  obtain ⟨f, hf, hfx, _⟩ := exists_dual_ne_zero_apply_eq_zero_two hX x x
  obtain ⟨f₁, hf₁x, hff₁⟩ := exists_dual_apply_eq_zero_and_li hX hx hf hfx
  have hf₁ : f₁ ≠ 0 := hff₁.ne_zero 1
  have hM := (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩
  have hM₁ := (rankOneOp_mem_rankOneNilpotents_iff x f₁).mpr ⟨hx, hf₁, hf₁x⟩
  refine step1_ray_core hX hψ_maps hψ_surj hψ_dep hψ_adj
    ((mem_leftRay_iff hx _).mpr ⟨f, hf, hfx, rfl⟩)
    ((mem_leftRay_iff hx _).mpr ⟨f₁, hf₁, hf₁x, rfl⟩) (fun _ h ↦ h.1)
    (Or.inl (by rw [range_rankOneOp hf, range_rankOneOp hf₁])) ?_ fun N hN ↦ ⟨fun hNL ↦
      ⟨Or.inl (by rw [range_rankOneOp hf, hNL.2]), Or.inl (by rw [range_rankOneOp hf₁, hNL.2])⟩,
      fun ⟨h1, h2⟩ ↦ rightRay_ne_of_adj_leftRay hx hf hf₁ hff₁ (fun _ h ↦ h)
        (fun _ _ _ _ ↦ Iff.rfl) hM hM₁ hN rfl rfl h1 h2⟩
  by_contra hnli
  obtain ⟨c, hc0, hc⟩ := (not_li_pair_iff_exists_smul
    (rankOneOp_ne_zero_of_mem hM) (rankOneOp_ne_zero_of_mem hM₁)).mp hnli
  have hker := congrArg (fun S : X →L[𝕜] X ↦ LinearMap.ker (S : Module.End 𝕜 X)) hc
  rw [ker_rankOneOp hx, ker_smul_rankOneOp hc0 hx f] at hker
  exact dual_not_li_of_ker_eq hf hf₁ hker.symm hff₁

private lemma step1_rightRay (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_maps : Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N)))
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    (∃ y : X, y ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y) ∨
      (∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g) := by
  obtain ⟨x, hx, hfx, _⟩ := exists_ne_zero_apply_eq_zero_two hX f f
  obtain ⟨x₁, hfx₁, hxx₁⟩ := exists_apply_eq_zero_and_li hX hx hf hfx
  have hx₁ : x₁ ≠ 0 := hxx₁.ne_zero 1
  have hM := (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩
  have hM₁ := (rankOneOp_mem_rankOneNilpotents_iff x₁ f).mpr ⟨hx₁, hf, hfx₁⟩
  refine step1_ray_core hX hψ_maps hψ_surj hψ_dep hψ_adj
    ((mem_rightRay_iff hf _).mpr ⟨x, hx, hfx, rfl⟩)
    ((mem_rightRay_iff hf _).mpr ⟨x₁, hx₁, hfx₁, rfl⟩) (fun _ h ↦ h.1)
    (Or.inr (by rw [ker_rankOneOp hx, ker_rankOneOp hx₁])) ?_ fun N hN ↦ ⟨fun hNR ↦
      ⟨Or.inr (by rw [ker_rankOneOp hx, hNR.2]), Or.inr (by rw [ker_rankOneOp hx₁, hNR.2])⟩,
      fun ⟨h1, h2⟩ ↦ leftRay_ne_of_adj_rightRay hx hx₁ hf hxx₁ (fun _ h ↦ h)
        (fun _ _ _ _ ↦ Iff.rfl) hM hM₁ hN rfl rfl h1 h2⟩
  by_contra hnli
  obtain ⟨c, hc0, hc⟩ := (not_li_pair_iff_exists_smul
    (rankOneOp_ne_zero_of_mem hM) (rankOneOp_ne_zero_of_mem hM₁)).mp hnli
  have hrng := congrArg (fun S : X →L[𝕜] X ↦ LinearMap.range (S : Module.End 𝕜 X)) hc
  rw [range_rankOneOp hf, range_smul_rankOneOp hc0 x hf] at hrng
  exact ((span_singleton_eq_iff_not_li hx₁ hx).mp hrng) (li_pair_symm hxx₁)

private lemma not_li_of_psi_eq_leftRay {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    {x₁ x₂ : X} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) {f : StrongDual 𝕜 X} (hf : f ≠ 0) (hfx₁ : f x₁ = 0)
    {N₂ : X →L[𝕜] X} (hN₂ : N₂ ∈ leftRay 𝕜 x₂) (heq : ψ (rankOneOp x₁ f) = ψ N₂) :
    ¬ LinearIndependent 𝕜 ![x₂, x₁] := by
  have hM₁ := (rankOneOp_mem_rankOneNilpotents_iff x₁ f).mpr ⟨hx₁, hf, hfx₁⟩
  obtain ⟨c, hc, hN₂eq⟩ := (not_li_pair_iff_exists_smul
    (rankOneOp_ne_zero_of_mem hM₁) (rankOneOp_ne_zero_of_mem hN₂.1)).mp
    (not_li_of_psi_eq hψ_dep hM₁ hN₂.1 heq)
  exact (span_singleton_eq_iff_not_li hx₂ hx₁).mp
    (by rw [← hN₂.2, hN₂eq, range_smul_rankOneOp hc x₁ hf])

private lemma not_li_of_psi_eq_rightRay {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    {x : X} (hx : x ≠ 0) {f₁ f₂ : StrongDual 𝕜 X} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₁x : f₁ x = 0)
    {N₂ : X →L[𝕜] X} (hN₂ : N₂ ∈ rightRay 𝕜 f₂) (heq : ψ (rankOneOp x f₁) = ψ N₂) :
    ¬ LinearIndependent 𝕜 ![f₂, f₁] := by
  have hM₁ := (rankOneOp_mem_rankOneNilpotents_iff x f₁).mpr ⟨hx, hf₁, hf₁x⟩
  obtain ⟨c, hc, hN₂eq⟩ := (not_li_pair_iff_exists_smul
    (rankOneOp_ne_zero_of_mem hM₁) (rankOneOp_ne_zero_of_mem hN₂.1)).mp
    (not_li_of_psi_eq hψ_dep hM₁ hN₂.1 heq)
  exact dual_not_li_of_ker_eq hf₂ hf₁ (by rw [← hN₂.2, hN₂eq, ker_smul_rankOneOp hc hx f₁])

private lemma step2_leftRay (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_maps : Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N))) :
    (∀ x : X, x ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' leftRay 𝕜 x = leftRay 𝕜 y) ∨
      (∀ x : X, x ≠ 0 → ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' leftRay 𝕜 x = rightRay 𝕜 g) := by
  by_contra! hboth
  obtain ⟨⟨x₂, hx₂, hnoL₂⟩, ⟨x₁, hx₁, hnoR₁⟩⟩ := hboth
  obtain ⟨y₁, hy₁, hL₁⟩ := (step1_leftRay hX hψ_maps hψ_surj hψ_dep hψ_adj hx₁).resolve_right
    fun ⟨g, hg, hR⟩ ↦ hnoR₁ g hg hR
  obtain ⟨g₂, hg₂, hR₂⟩ := (step1_leftRay hX hψ_maps hψ_surj hψ_dep hψ_adj hx₂).resolve_left
    fun ⟨y, hy, hL⟩ ↦ hnoL₂ y hy hL
  have hx₁x₂ : LinearIndependent 𝕜 ![x₁, x₂] := by
    by_contra hnli
    exact leftRay_ne_rightRay hX hy₁ hg₂
      (hL₁.symm.trans ((congrArg (ψ '' ·) ((leftRay_eq_iff_not_li hX hx₁ hx₂).mpr hnli)).trans hR₂))
  obtain ⟨f, hf, hfx₁, hfx₂⟩ := exists_dual_ne_zero_apply_eq_zero_two hX x₁ x₂
  have hM₁ : rankOneOp x₁ f ∈ leftRay 𝕜 x₁ := (mem_leftRay_iff hx₁ _).mpr ⟨f, hf, hfx₁, rfl⟩
  have hM₂ : rankOneOp x₂ f ∈ leftRay 𝕜 x₂ := (mem_leftRay_iff hx₂ _).mpr ⟨f, hf, hfx₂, rfl⟩
  obtain ⟨g₁, hg₁, hg₁y₁, hψM₁_eq⟩ :=
    (mem_leftRay_iff hy₁ _).mp (show ψ (rankOneOp x₁ f) ∈ leftRay 𝕜 y₁ from hL₁ ▸ ⟨_, hM₁, rfl⟩)
  obtain ⟨y₂, hy₂, hg₂y₂, hψM₂_eq⟩ :=
    (mem_rightRay_iff hg₂ _).mp (show ψ (rankOneOp x₂ f) ∈ rightRay 𝕜 g₂ from hR₂ ▸ ⟨_, hM₂, rfl⟩)
  have hadj := (hψ_adj _ _ hM₁.1 hM₂.1).mp (Or.inr (by rw [ker_rankOneOp hx₁, ker_rankOneOp hx₂]))
  rw [hψM₁_eq, hψM₂_eq, rankOneAdj_rankOneOp_iff hy₁ hg₁ hy₂ hg₂] at hadj
  rcases hadj with hny | hng
  · obtain ⟨N₁, hN₁, heq⟩ : ψ (rankOneOp x₂ f) ∈ ψ '' leftRay 𝕜 x₁ := by
      rw [hL₁, hψM₂_eq]; exact ((leftRay_eq_iff_not_li hX hy₁ hy₂).mpr hny) ▸
        (mem_leftRay_iff hy₂ _).mpr ⟨g₂, hg₂, hg₂y₂, rfl⟩
    exact not_li_of_psi_eq_leftRay hψ_dep hx₂ hx₁ hf hfx₂ hN₁ heq.symm hx₁x₂
  · obtain ⟨N₂, hN₂, heq⟩ : ψ (rankOneOp x₁ f) ∈ ψ '' leftRay 𝕜 x₂ := by
      rw [hR₂, hψM₁_eq]; exact ((rightRay_eq_iff_not_li hX hg₁ hg₂).mpr hng) ▸
        (mem_rightRay_iff hg₁ _).mpr ⟨y₁, hy₁, hg₁y₁, rfl⟩
    exact not_li_of_psi_eq_leftRay hψ_dep hx₁ hx₂ hf hfx₁ hN₂ heq.symm (li_pair_symm hx₁x₂)

private lemma step2_rightRay (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_maps : Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N))) :
    (∀ f : StrongDual 𝕜 X, f ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y) ∨
      (∀ f : StrongDual 𝕜 X, f ≠ 0 →
        ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g) := by
  by_contra! hboth
  obtain ⟨⟨f₂, hf₂, hnoL₂⟩, ⟨f₁, hf₁, hnoR₁⟩⟩ := hboth
  obtain ⟨y₁, hy₁, hL₁⟩ := (step1_rightRay hX hψ_maps hψ_surj hψ_dep hψ_adj hf₁).resolve_right
    fun ⟨g, hg, hR⟩ ↦ hnoR₁ g hg hR
  obtain ⟨g₂, hg₂, hR₂⟩ := (step1_rightRay hX hψ_maps hψ_surj hψ_dep hψ_adj hf₂).resolve_left
    fun ⟨y, hy, hL⟩ ↦ hnoL₂ y hy hL
  have hf₁f₂ : LinearIndependent 𝕜 ![f₁, f₂] := by
    by_contra hnli
    have hR_eq : ψ '' rightRay 𝕜 f₁ = ψ '' rightRay 𝕜 f₂ :=
      congrArg (ψ '' ·) ((rightRay_eq_iff_not_li hX hf₁ hf₂).mpr hnli)
    exact leftRay_ne_rightRay hX hy₁ hg₂ (hL₁.symm.trans (hR_eq.trans hR₂))
  obtain ⟨x, hx, hf₁x, hf₂x⟩ := exists_ne_zero_apply_eq_zero_two hX f₁ f₂
  have hM₁ : rankOneOp x f₁ ∈ rightRay 𝕜 f₁ := (mem_rightRay_iff hf₁ _).mpr ⟨x, hx, hf₁x, rfl⟩
  have hM₂ : rankOneOp x f₂ ∈ rightRay 𝕜 f₂ := (mem_rightRay_iff hf₂ _).mpr ⟨x, hx, hf₂x, rfl⟩
  obtain ⟨g₁, hg₁, hg₁y₁, hψM₁_eq⟩ :=
    (mem_leftRay_iff hy₁ _).mp (show ψ (rankOneOp x f₁) ∈ leftRay 𝕜 y₁ from hL₁ ▸ ⟨_, hM₁, rfl⟩)
  obtain ⟨y₂, hy₂, hg₂y₂, hψM₂_eq⟩ :=
    (mem_rightRay_iff hg₂ _).mp (show ψ (rankOneOp x f₂) ∈ rightRay 𝕜 g₂ from hR₂ ▸ ⟨_, hM₂, rfl⟩)
  have hadj := (hψ_adj _ _ hM₁.1 hM₂.1).mp
    (Or.inl (by rw [range_rankOneOp hf₁, range_rankOneOp hf₂]))
  rw [hψM₁_eq, hψM₂_eq, rankOneAdj_rankOneOp_iff hy₁ hg₁ hy₂ hg₂] at hadj
  rcases hadj with hny | hng
  · obtain ⟨N₁, hN₁, heq⟩ : ψ (rankOneOp x f₂) ∈ ψ '' rightRay 𝕜 f₁ := by
      rw [hL₁, hψM₂_eq]; exact ((leftRay_eq_iff_not_li hX hy₁ hy₂).mpr hny) ▸
        (mem_leftRay_iff hy₂ _).mpr ⟨g₂, hg₂, hg₂y₂, rfl⟩
    exact not_li_of_psi_eq_rightRay hψ_dep hx hf₂ hf₁ hf₂x hN₁ heq.symm hf₁f₂
  · obtain ⟨N₂, hN₂, heq⟩ : ψ (rankOneOp x f₁) ∈ ψ '' rightRay 𝕜 f₂ := by
      rw [hR₂, hψM₁_eq]; exact ((rightRay_eq_iff_not_li hX hg₁ hg₂).mpr hng) ▸
        (mem_rightRay_iff hg₁ _).mpr ⟨y₁, hy₁, hg₁y₁, rfl⟩
    exact not_li_of_psi_eq_rightRay hψ_dep hx hf₁ hf₂ hf₁x hN₂ heq.symm (li_pair_symm hf₁f₂)

/-- **Step 3 ray dichotomy**: either every left ray maps to a left ray and every right ray maps
to a right ray, or every left ray maps to a right ray and every right ray maps to a left ray. -/
theorem step3_dichotomy (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_maps : Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N))) :
    ((∀ x : X, x ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' leftRay 𝕜 x = leftRay 𝕜 y) ∧
      (∀ f : StrongDual 𝕜 X, f ≠ 0 →
        ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g)) ∨
    ((∀ x : X, x ≠ 0 → ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' leftRay 𝕜 x = rightRay 𝕜 g) ∧
      (∀ f : StrongDual 𝕜 X, f ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y)) := by
  rcases step2_leftRay hX hψ_maps hψ_surj hψ_dep hψ_adj with hLL | hLR
  · rcases step2_rightRay hX hψ_maps hψ_surj hψ_dep hψ_adj with hRL | hRR
    · exfalso
      obtain ⟨x₁, hx₁, _, _⟩ := exists_ne_zero_apply_eq_zero_two hX (0 : StrongDual 𝕜 X) 0
      obtain ⟨x₂, hx₂⟩ := exists_notMem_span_singleton_of_three_le_rank hX x₁
      have hx₂0 : x₂ ≠ 0 := fun h ↦ hx₂ (by rw [h]; exact Submodule.zero_mem _)
      obtain ⟨f, hf, hfx₁, hfx₂⟩ := exists_dual_ne_zero_apply_eq_zero_two hX x₁ x₂
      obtain ⟨y₁, _, hL₁⟩ := hLL x₁ hx₁; obtain ⟨y₂, _, hL₂⟩ := hLL x₂ hx₂0
      obtain ⟨yf, _, hRf⟩ := hRL f hf
      have hM₁ : rankOneOp x₁ f ∈ leftRay 𝕜 x₁ := (mem_leftRay_iff hx₁ _).mpr ⟨f, hf, hfx₁, rfl⟩
      have hM₂ : rankOneOp x₂ f ∈ leftRay 𝕜 x₂ := (mem_leftRay_iff hx₂0 _).mpr ⟨f, hf, hfx₂, rfl⟩
      have hr1 : (𝕜 ∙ y₁) = (𝕜 ∙ yf) :=
        (show ψ (rankOneOp x₁ f) ∈ leftRay 𝕜 y₁ from hL₁ ▸ ⟨_, hM₁, rfl⟩).2.symm.trans
          (show ψ (rankOneOp x₁ f) ∈ leftRay 𝕜 yf from
            hRf ▸ ⟨_, (mem_rightRay_iff hf _).mpr ⟨x₁, hx₁, hfx₁, rfl⟩, rfl⟩).2
      have hr2 : (𝕜 ∙ y₂) = (𝕜 ∙ yf) :=
        (show ψ (rankOneOp x₂ f) ∈ leftRay 𝕜 y₂ from hL₂ ▸ ⟨_, hM₂, rfl⟩).2.symm.trans
          (show ψ (rankOneOp x₂ f) ∈ leftRay 𝕜 yf from
            hRf ▸ ⟨_, (mem_rightRay_iff hf _).mpr ⟨x₂, hx₂0, hfx₂, rfl⟩, rfl⟩).2
      have heq12 : ψ '' leftRay 𝕜 x₁ = ψ '' leftRay 𝕜 x₂ := by
        rw [hL₁, hL₂]; ext T; simp [leftRay, hr1, hr2]
      obtain ⟨N₂, hN₂, heq⟩ : ψ (rankOneOp x₁ f) ∈ ψ '' leftRay 𝕜 x₂ := heq12 ▸ ⟨_, hM₁, rfl⟩
      exact not_li_of_psi_eq_leftRay hψ_dep hx₁ hx₂0 hf hfx₁ hN₂ heq.symm
        (li_pair_symm (li_pair_of_notMem_span hx₁ hx₂))
    · exact Or.inl ⟨hLL, hRR⟩
  · rcases step2_rightRay hX hψ_maps hψ_surj hψ_dep hψ_adj with hRL | hRR
    · exact Or.inr ⟨hLR, hRL⟩
    · exfalso
      obtain ⟨f₁, hf₁, _, _⟩ := exists_dual_ne_zero_apply_eq_zero_two hX (0 : X) 0
      obtain ⟨f₂, hf₂0, hff⟩ := exists_dual_li_pair hX hf₁
      obtain ⟨x, hx, hf₁x, hf₂x⟩ := exists_ne_zero_apply_eq_zero_two hX f₁ f₂
      obtain ⟨g₁, _, hR₁⟩ := hRR f₁ hf₁; obtain ⟨g₂, _, hR₂⟩ := hRR f₂ hf₂0
      obtain ⟨gx, _, hLx⟩ := hLR x hx
      have hM₁ : rankOneOp x f₁ ∈ rightRay 𝕜 f₁ := (mem_rightRay_iff hf₁ _).mpr ⟨x, hx, hf₁x, rfl⟩
      have hM₂ : rankOneOp x f₂ ∈ rightRay 𝕜 f₂ :=
        (mem_rightRay_iff hf₂0 _).mpr ⟨x, hx, hf₂x, rfl⟩
      have hk1 : LinearMap.ker (g₁ : X →ₗ[𝕜] 𝕜) = LinearMap.ker (gx : X →ₗ[𝕜] 𝕜) :=
        (show ψ (rankOneOp x f₁) ∈ rightRay 𝕜 g₁ from hR₁ ▸ ⟨_, hM₁, rfl⟩).2.symm.trans
          (show ψ (rankOneOp x f₁) ∈ rightRay 𝕜 gx from
            hLx ▸ ⟨_, (mem_leftRay_iff hx _).mpr ⟨f₁, hf₁, hf₁x, rfl⟩, rfl⟩).2
      have hk2 : LinearMap.ker (g₂ : X →ₗ[𝕜] 𝕜) = LinearMap.ker (gx : X →ₗ[𝕜] 𝕜) :=
        (show ψ (rankOneOp x f₂) ∈ rightRay 𝕜 g₂ from hR₂ ▸ ⟨_, hM₂, rfl⟩).2.symm.trans
          (show ψ (rankOneOp x f₂) ∈ rightRay 𝕜 gx from
            hLx ▸ ⟨_, (mem_leftRay_iff hx _).mpr ⟨f₂, hf₂0, hf₂x, rfl⟩, rfl⟩).2
      have heq12 : ψ '' rightRay 𝕜 f₁ = ψ '' rightRay 𝕜 f₂ := by
        rw [hR₁, hR₂]; ext T; simp [rightRay, hk1, hk2]
      obtain ⟨N₂, hN₂, heq⟩ : ψ (rankOneOp x f₁) ∈ ψ '' rightRay 𝕜 f₂ := heq12 ▸ ⟨_, hM₁, rfl⟩
      exact not_li_of_psi_eq_rightRay hψ_dep hx hf₁ hf₂0 hf₁x hN₂ heq.symm (li_pair_symm hff)

end StepsOneToThree

/-! ### 4. Step 4: Induced Projective Collineations -/

section StepFour

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma leftRay_eq_of_mem_leftRay {y z : X} {g : StrongDual 𝕜 X} (hg : g ≠ 0)
    (hmem : rankOneOp y g ∈ leftRay 𝕜 z) : leftRay 𝕜 z = leftRay 𝕜 y := by
  have hrng : (𝕜 ∙ z) = (𝕜 ∙ y) := by rw [← range_rankOneOp (x := y) hg, hmem.2]
  ext T; simp [leftRay, hrng]

private lemma rightRay_eq_of_mem_rightRay {y : X} (hy : y ≠ 0) {g g' : StrongDual 𝕜 X}
    (hmem : rankOneOp y g ∈ rightRay 𝕜 g') : rightRay 𝕜 g' = rightRay 𝕜 g := by
  have hker : LinearMap.ker (g' : X →ₗ[𝕜] 𝕜) = LinearMap.ker (g : X →ₗ[𝕜] 𝕜) := by
    rw [← ker_rankOneOp (f := g) hy, hmem.2]
  ext T; simp [rightRay, hker]

private lemma surj_rightRay_right (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hRR : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g)
    {g : StrongDual 𝕜 X} (hg : g ≠ 0) :
    ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g := by
  obtain ⟨y, hy, hgy, _⟩ := exists_ne_zero_apply_eq_zero_two hX g g
  obtain ⟨M, hM, hψM⟩ := hψ_surj ((rankOneOp_mem_rankOneNilpotents_iff y g).mpr ⟨hy, hg, hgy⟩)
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp M).mp hM.1
  have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hM).2.2
  obtain ⟨g', hg', hRg'⟩ := hRR f hf
  refine ⟨f, hf, hRg'.trans (rightRay_eq_of_mem_rightRay hy
    (hRg' ▸ ⟨rankOneOp x f, (mem_rightRay_iff hf _).mpr ⟨x, hx, hfx, rfl⟩, hψM⟩))⟩

private lemma surj_rightRay_left (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hRL : ∀ f : StrongDual 𝕜 X, f ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y)
    {y : X} (hy : y ≠ 0) :
    ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y := by
  obtain ⟨g, hg, hgy, _⟩ := exists_dual_ne_zero_apply_eq_zero_two hX y y
  obtain ⟨M, hM, hψM⟩ := hψ_surj ((rankOneOp_mem_rankOneNilpotents_iff y g).mpr ⟨hy, hg, hgy⟩)
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp M).mp hM.1
  have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hM).2.2
  obtain ⟨y', hy', hLy'⟩ := hRL f hf
  refine ⟨f, hf, hLy'.trans (leftRay_eq_of_mem_leftRay hg
    (hLy' ▸ ⟨rankOneOp x f, (mem_rightRay_iff hf _).mpr ⟨x, hx, hfx, rfl⟩, hψM⟩))⟩

private lemma mem_joinLine_mk_iff_dual {u v x : X} (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) :
    Projectivization.mk 𝕜 x hx ∈
      Projectivization.joinLine (Projectivization.mk 𝕜 u hu) (Projectivization.mk 𝕜 v hv) ↔
        ∀ f : StrongDual 𝕜 X, f ≠ 0 → f u = 0 → f v = 0 → f x = 0 := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hx, Projectivization.submodule_joinLine,
    Projectivization.submodule_mk, Projectivization.submodule_mk, ← Submodule.span_insert,
    mem_span_pair_iff_forall_dual_eq_zero]
  exact ⟨fun h f _ hfu hfv ↦ h f hfu hfv, fun h f hfu hfv ↦ by
    by_cases hf : f = 0; · simp [hf]
    · exact h f hf hfu hfv⟩

private lemma inj_of_leftRay_map_eq (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    {x z : X} (hx : x ≠ 0) (hz : z ≠ 0) (heq_img : ψ '' leftRay 𝕜 x = ψ '' leftRay 𝕜 z) :
    Projectivization.mk 𝕜 x hx = Projectivization.mk 𝕜 z hz := by
  obtain ⟨f, hf, hfx, _⟩ := exists_dual_ne_zero_apply_eq_zero_two hX x x
  have hM : rankOneOp x f ∈ leftRay 𝕜 x := (mem_leftRay_iff hx _).mpr ⟨f, hf, hfx, rfl⟩
  obtain ⟨N, hN, heq⟩ : ψ (rankOneOp x f) ∈ ψ '' leftRay 𝕜 z := heq_img ▸ ⟨rankOneOp x f, hM, rfl⟩
  obtain ⟨c, hc, hNeq⟩ := (not_li_pair_iff_exists_smul
    (rankOneOp_ne_zero_of_mem hM.1) (rankOneOp_ne_zero_of_mem hN.1)).mp
    (not_li_of_psi_eq hψ_dep hM.1 hN.1 heq.symm)
  rw [mk_eq_mk_iff_not_li hx hz, ← span_singleton_eq_iff_not_li hx hz, ← hN.2, hNeq,
    range_smul_rankOneOp hc x hf]

private lemma projectivization_collineation_of_ray_map {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {target : (x : X) → x ≠ 0 → W} (htarget_ne : ∀ (x : X) (hx : x ≠ 0), target x hx ≠ 0)
    (hmk_compat : ∀ {x z : X} (hx : x ≠ 0) (hz : z ≠ 0),
      Projectivization.mk 𝕜 (target x hx) (htarget_ne x hx) =
        Projectivization.mk 𝕜 (target z hz) (htarget_ne z hz) ↔
          Projectivization.mk 𝕜 x hx = Projectivization.mk 𝕜 z hz)
    (hsurj : ∀ (w : W) (hw : w ≠ 0), ∃ (x : X) (hx : x ≠ 0),
      Projectivization.mk 𝕜 (target x hx) (htarget_ne x hx) = Projectivization.mk 𝕜 w hw)
    (hline : ∀ {u v x : X} (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0),
      Projectivization.mk 𝕜 x hx ∈
          Projectivization.joinLine (Projectivization.mk 𝕜 u hu) (Projectivization.mk 𝕜 v hv) ↔
        Projectivization.mk 𝕜 (target x hx) (htarget_ne x hx) ∈
          Projectivization.joinLine
            (Projectivization.mk 𝕜 (target u hu) (htarget_ne u hu))
            (Projectivization.mk 𝕜 (target v hv) (htarget_ne v hv))) :
    ∃ eφ : ℙ 𝕜 X ≃ ℙ 𝕜 W, Projectivization.IsCollineation eφ ∧
      ∀ {x : X} (hx : x ≠ 0),
        eφ (Projectivization.mk 𝕜 x hx) =
          Projectivization.mk 𝕜 (target x hx) (htarget_ne x hx) := by
  let φ : ℙ 𝕜 X → ℙ 𝕜 W := fun p ↦
    Projectivization.mk 𝕜 (target p.rep p.rep_ne_zero) (htarget_ne p.rep p.rep_ne_zero)
  have hφ_mk : ∀ {x : X} (hx : x ≠ 0),
      φ (Projectivization.mk 𝕜 x hx) =
        Projectivization.mk 𝕜 (target x hx) (htarget_ne x hx) := fun {x} hx ↦
    (hmk_compat (Projectivization.mk 𝕜 x hx).rep_ne_zero hx).mpr
      (Projectivization.mk 𝕜 x hx).mk_rep
  have hφ_inj : Function.Injective φ := fun p q hpq ↦ by
    induction p using Projectivization.ind with | h x hx =>
    induction q using Projectivization.ind with | h z hz =>
    rw [hφ_mk hx, hφ_mk hz] at hpq
    exact (hmk_compat hx hz).mp hpq
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    induction q using Projectivization.ind with | h w hw =>
    obtain ⟨x, hx, hmk⟩ := hsurj w hw
    exact ⟨Projectivization.mk 𝕜 x hx, (hφ_mk hx).trans hmk⟩
  let eφ : ℙ 𝕜 X ≃ ℙ 𝕜 W := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  refine ⟨eφ, fun p q r ↦ ?_, fun hx ↦ hφ_mk hx⟩
  by_cases hpq : p = q
  · subst hpq; simp only [Projectivization.mem_joinLine_self_iff]; exact eφ.injective.eq_iff.symm
  · induction p using Projectivization.ind with | h u hu =>
    induction q using Projectivization.ind with | h v hv =>
    induction r using Projectivization.ind with | h x hx =>
    rw [show eφ (Projectivization.mk 𝕜 x hx) = φ (Projectivization.mk 𝕜 x hx) from rfl,
      show eφ (Projectivization.mk 𝕜 u hu) = φ (Projectivization.mk 𝕜 u hu) from rfl,
      show eφ (Projectivization.mk 𝕜 v hv) = φ (Projectivization.mk 𝕜 v hv) from rfl,
      hφ_mk hx, hφ_mk hu, hφ_mk hv]
    exact hline hu hv hx

private lemma joinLine_iff_of_ray_pairing {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    {target : (x : X) → x ≠ 0 → W} (htarget_ne : ∀ (x : X) (hx : x ≠ 0), target x hx ≠ 0)
    {Q : W → Set (X →L[𝕜] X)}
    (hQ_img : ∀ (x : X) (hx : x ≠ 0), ψ '' leftRay 𝕜 x = Q (target x hx))
    (P : Type*) (hP : P → Prop) (R : P → Set (X →L[𝕜] X))
    (hR_fwd : ∀ f : StrongDual 𝕜 X, f ≠ 0 → ∃ p : P, hP p ∧ ψ '' rightRay 𝕜 f = R p)
    (hR_bwd : ∀ p : P, hP p → ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ ψ '' rightRay 𝕜 f = R p)
    (hline_iff : ∀ {u v x : X} (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0),
      Projectivization.mk 𝕜 (target x hx) (htarget_ne x hx) ∈
        Projectivization.joinLine
          (Projectivization.mk 𝕜 (target u hu) (htarget_ne u hu))
          (Projectivization.mk 𝕜 (target v hv) (htarget_ne v hv)) ↔
        ∀ p : P, hP p →
          (Q (target u hu) ∩ R p).Nonempty → (Q (target v hv) ∩ R p).Nonempty →
          (Q (target x hx) ∩ R p).Nonempty)
    {u v x : X} (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) :
    Projectivization.mk 𝕜 x hx ∈
        Projectivization.joinLine (Projectivization.mk 𝕜 u hu) (Projectivization.mk 𝕜 v hv) ↔
      Projectivization.mk 𝕜 (target x hx) (htarget_ne x hx) ∈
        Projectivization.joinLine
          (Projectivization.mk 𝕜 (target u hu) (htarget_ne u hu))
          (Projectivization.mk 𝕜 (target v hv) (htarget_ne v hv)) := by
  rw [mem_joinLine_mk_iff_dual hu hv hx, hline_iff hu hv hx]
  refine ⟨fun h p hp hpu hpv ↦ ?_, fun h f hf hfu hfv ↦ ?_⟩
  · obtain ⟨f, hf, hRf⟩ := hR_bwd p hp
    have hfu := (image_leftRay_inter_image_rightRay_nonempty_iff hψ_dep hu hf).mp
      (by rw [hQ_img u hu, hRf]; exact hpu)
    have hfv := (image_leftRay_inter_image_rightRay_nonempty_iff hψ_dep hv hf).mp
      (by rw [hQ_img v hv, hRf]; exact hpv)
    rw [← hQ_img x hx, ← hRf]
    exact (image_leftRay_inter_image_rightRay_nonempty_iff hψ_dep hx hf).mpr (h f hf hfu hfv)
  · obtain ⟨p, hp, hRp⟩ := hR_fwd f hf
    have hpu : (Q (target u hu) ∩ R p).Nonempty := by
      rw [← hQ_img u hu, ← hRp]
      exact (image_leftRay_inter_image_rightRay_nonempty_iff hψ_dep hu hf).mpr hfu
    have hpv : (Q (target v hv) ∩ R p).Nonempty := by
      rw [← hQ_img v hv, ← hRp]
      exact (image_leftRay_inter_image_rightRay_nonempty_iff hψ_dep hv hf).mpr hfv
    refine (image_leftRay_inter_image_rightRay_nonempty_iff hψ_dep hx hf).mp ?_
    rw [hQ_img x hx, hRp]
    exact h p hp hpu hpv

private lemma step4_direct_collineation (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hLL : ∀ x : X, x ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' leftRay 𝕜 x = leftRay 𝕜 y)
    (hRR : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g) :
    ∃ eφ : ℙ 𝕜 X ≃ ℙ 𝕜 X, Projectivization.IsCollineation eφ ∧
      ∀ {x : X} (hx : x ≠ 0) (y : X) (hy : y ≠ 0),
        eφ (Projectivization.mk 𝕜 x hx) = Projectivization.mk 𝕜 y hy ↔
          ψ '' leftRay 𝕜 x = leftRay 𝕜 y := by
  let yOf : ∀ (x : X) (hx : x ≠ 0), X := fun x hx ↦ Classical.choose (hLL x hx)
  have hyOf : ∀ (x : X) (hx : x ≠ 0),
      yOf x hx ≠ 0 ∧ ψ '' leftRay 𝕜 x = leftRay 𝕜 (yOf x hx) :=
    fun x hx ↦ Classical.choose_spec (hLL x hx)
  have hchar : ∀ {x : X} (hx : x ≠ 0) (y : X) (hy : y ≠ 0),
      Projectivization.mk 𝕜 (yOf x hx) (hyOf x hx).1 = Projectivization.mk 𝕜 y hy ↔
        ψ '' leftRay 𝕜 x = leftRay 𝕜 y := fun {x} hx y hy ↦ by
    rw [mk_eq_mk_iff_not_li (hyOf x hx).1 hy, (hyOf x hx).2,
      leftRay_eq_iff_not_li hX (hyOf x hx).1 hy]
  obtain ⟨eφ, hcol, heφ⟩ := projectivization_collineation_of_ray_map (𝕜 := 𝕜)
    (fun x hx ↦ (hyOf x hx).1)
    (fun {x z} hx hz ↦ by
      rw [hchar hx _ (hyOf z hz).1, ← (hyOf z hz).2]
      exact ⟨fun h ↦ inj_of_leftRay_map_eq hX hψ_dep hx hz h, fun h ↦ by
        rw [mk_eq_mk_iff_not_li hx hz, ← leftRay_eq_iff_not_li hX hx hz] at h; rw [h]⟩)
    (fun y hy ↦ by
      obtain ⟨g, hg, hgy, _⟩ := exists_dual_ne_zero_apply_eq_zero_two hX y y
      obtain ⟨M, hM, hψM⟩ := hψ_surj ((rankOneOp_mem_rankOneNilpotents_iff y g).mpr ⟨hy, hg, hgy⟩)
      obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp M).mp hM.1
      have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hM).2.2
      exact ⟨x, hx, (hchar hx y hy).mpr ((hyOf x hx).2.trans (leftRay_eq_of_mem_leftRay hg
        ((hyOf x hx).2 ▸ ⟨rankOneOp x f, (mem_leftRay_iff hx _).mpr ⟨f, hf, hfx, rfl⟩, hψM⟩)))⟩)
    (fun {u v x} hu hv hx ↦ joinLine_iff_of_ray_pairing hψ_dep (fun x hx ↦ (hyOf x hx).1)
      (fun x hx ↦ (hyOf x hx).2) (StrongDual 𝕜 X) (fun g ↦ g ≠ 0) (fun g ↦ rightRay 𝕜 g)
      hRR (fun g hg ↦ surj_rightRay_right hX hψ_surj hRR hg)
      (fun {u v x} hu hv hx ↦ by
        rw [mem_joinLine_mk_iff_dual (hyOf u hu).1 (hyOf v hv).1 (hyOf x hx).1]
        refine forall₂_congr fun g hg ↦ ?_
        rw [leftRay_inter_rightRay_nonempty_iff (hyOf u hu).1 hg,
          leftRay_inter_rightRay_nonempty_iff (hyOf v hv).1 hg,
          leftRay_inter_rightRay_nonempty_iff (hyOf x hx).1 hg]) hu hv hx)
  exact ⟨eφ, hcol, fun hx y hy ↦ by rw [heφ hx]; exact hchar hx y hy⟩

private lemma step4_dual_collineation (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hLR : ∀ x : X, x ≠ 0 → ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' leftRay 𝕜 x = rightRay 𝕜 g)
    (hRL : ∀ f : StrongDual 𝕜 X, f ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y) :
    ∃ eφ : ℙ 𝕜 X ≃ ℙ 𝕜 (StrongDual 𝕜 X), Projectivization.IsCollineation eφ ∧
      ∀ {x : X} (hx : x ≠ 0) (g : StrongDual 𝕜 X) (hg : g ≠ 0),
        eφ (Projectivization.mk 𝕜 x hx) = Projectivization.mk 𝕜 g hg ↔
          ψ '' leftRay 𝕜 x = rightRay 𝕜 g := by
  let gOf : ∀ (x : X) (hx : x ≠ 0), StrongDual 𝕜 X := fun x hx ↦ Classical.choose (hLR x hx)
  have hgOf : ∀ (x : X) (hx : x ≠ 0),
      gOf x hx ≠ 0 ∧ ψ '' leftRay 𝕜 x = rightRay 𝕜 (gOf x hx) :=
    fun x hx ↦ Classical.choose_spec (hLR x hx)
  have hchar : ∀ {x : X} (hx : x ≠ 0) (g : StrongDual 𝕜 X) (hg : g ≠ 0),
      Projectivization.mk 𝕜 (gOf x hx) (hgOf x hx).1 = Projectivization.mk 𝕜 g hg ↔
        ψ '' leftRay 𝕜 x = rightRay 𝕜 g := fun {x} hx g hg ↦ by
    rw [mk_eq_mk_iff_not_li (hgOf x hx).1 hg, (hgOf x hx).2,
      rightRay_eq_iff_not_li hX (hgOf x hx).1 hg]
  obtain ⟨eφ, hcol, heφ⟩ := projectivization_collineation_of_ray_map (𝕜 := 𝕜)
    (fun x hx ↦ (hgOf x hx).1)
    (fun {x z} hx hz ↦ by
      rw [hchar hx _ (hgOf z hz).1, ← (hgOf z hz).2]
      exact ⟨fun h ↦ inj_of_leftRay_map_eq hX hψ_dep hx hz h, fun h ↦ by
        rw [mk_eq_mk_iff_not_li hx hz, ← leftRay_eq_iff_not_li hX hx hz] at h; rw [h]⟩)
    (fun g hg ↦ by
      obtain ⟨y, hy, hgy, _⟩ := exists_ne_zero_apply_eq_zero_two hX g g
      obtain ⟨M, hM, hψM⟩ := hψ_surj ((rankOneOp_mem_rankOneNilpotents_iff y g).mpr ⟨hy, hg, hgy⟩)
      obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp M).mp hM.1
      have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hM).2.2
      exact ⟨x, hx, (hchar hx g hg).mpr ((hgOf x hx).2.trans (rightRay_eq_of_mem_rightRay hy
        ((hgOf x hx).2 ▸ ⟨rankOneOp x f, (mem_leftRay_iff hx _).mpr ⟨f, hf, hfx, rfl⟩, hψM⟩)))⟩)
    (fun {u v x} hu hv hx ↦ joinLine_iff_of_ray_pairing hψ_dep (fun x hx ↦ (hgOf x hx).1)
      (fun x hx ↦ (hgOf x hx).2) X (fun y ↦ y ≠ 0) (fun y ↦ leftRay 𝕜 y)
      hRL (fun y hy ↦ surj_rightRay_left hX hψ_surj hRL hy)
      (fun {u v x} hu hv hx ↦ by
        rw [← Projectivization.Subspace.mem_submodule_iff _ (hgOf x hx).1,
          Projectivization.submodule_joinLine, Projectivization.submodule_mk,
          Projectivization.submodule_mk, ← Submodule.span_insert,
          dual_mem_span_pair_iff_forall_apply_eq_zero (hgOf u hu).1 (hgOf v hv).1]
        refine ⟨fun h y hy hgu hgv ↦ ?_, fun h y hgu hgv ↦ ?_⟩
        · rw [Set.inter_comm, leftRay_inter_rightRay_nonempty_iff hy (hgOf u hu).1] at hgu
          rw [Set.inter_comm, leftRay_inter_rightRay_nonempty_iff hy (hgOf v hv).1] at hgv
          rw [Set.inter_comm, leftRay_inter_rightRay_nonempty_iff hy (hgOf x hx).1]
          exact h y hgu hgv
        · by_cases hy : y = 0; · simp [hy]
          rw [← leftRay_inter_rightRay_nonempty_iff hy (hgOf x hx).1, Set.inter_comm]
          exact h y hy
            (by rw [Set.inter_comm, leftRay_inter_rightRay_nonempty_iff hy (hgOf u hu).1]
                exact hgu)
            (by rw [Set.inter_comm, leftRay_inter_rightRay_nonempty_iff hy (hgOf v hv).1]
                exact hgv))
      hu hv hx)
  exact ⟨eφ, hcol, fun hx g hg ↦ by rw [heφ hx]; exact hchar hx g hg⟩

end StepFour

/-! ### 5. Step 5: Main Banach-Space and Finite-Dimensional Theorems (Proposition 2.13) -/

section MainProposition

open scoped Projectivization

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Direct-case semilinear bijection from ray preservation**: when $\psi$ maps left rays to
left rays and right rays to right rays, the Fundamental Theorem of Projective Geometry yields a
field automorphism $\tau$ and $\tau$-semilinear bijection $A : X \simeq X$ matching rays and
functional kernels. -/
theorem direct_semilinear_data (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hLL : ∀ x : X, x ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' leftRay 𝕜 x = leftRay 𝕜 y)
    (hRR : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g) :
    ∃ (τ : 𝕜 ≃+* 𝕜) (A : X ≃ₛₗ[τ.toRingHom] X),
      (∀ x : X, x ≠ 0 → ψ '' leftRay 𝕜 x = leftRay 𝕜 (A x)) ∧
      (∀ f : StrongDual 𝕜 X, f ≠ 0 →
        ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g ∧
          ∀ z : X, f z = 0 ↔ g (A z) = 0) ∧
      (∀ g : StrongDual 𝕜 X, g ≠ 0 →
        ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ ∀ z : X, f z = 0 ↔ g (A z) = 0) := by
  obtain ⟨eφ, hcol, hφ_char⟩ := step4_direct_collineation hX hψ_surj hψ_dep hLL hRR
  obtain ⟨τ, A, hA⟩ := hcol.exists_semilinearEquiv_apply hX
  have hA_ray : ∀ x : X, x ≠ 0 → ψ '' leftRay 𝕜 x = leftRay 𝕜 (A x) := fun x hx ↦
    (hφ_char hx (A x) (by rwa [map_ne_zero_iff A A.injective])).mp
      (by rw [hA, Projectivization.semilinearMapEquiv_mk])
  have hker_of_R : ∀ {f g : StrongDual 𝕜 X} (hf : f ≠ 0) (hg : g ≠ 0),
      ψ '' rightRay 𝕜 f = rightRay 𝕜 g → ∀ z : X, f z = 0 ↔ g (A z) = 0 := by
    intro f g hf hg hRg z
    by_cases hz : z = 0
    · subst hz; rw [map_zero A, map_zero, map_zero]
    · rw [← image_leftRay_inter_image_rightRay_nonempty_iff hψ_dep hz hf,
        hA_ray z hz, hRg,
        leftRay_inter_rightRay_nonempty_iff (by rwa [map_ne_zero_iff A A.injective]) hg]
  refine ⟨τ, A, hA_ray, fun f hf ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨g, hg, hRg⟩ := hRR f hf; exact ⟨g, hg, hRg, hker_of_R hf hg hRg⟩
  · obtain ⟨f, hf, hRg⟩ := surj_rightRay_right hX hψ_surj hRR hg; exact ⟨f, hf, hker_of_R hf hg hRg⟩

/-- **Dual-case semilinear bijection from ray preservation**: when $\psi$ exchanges left and
right rays, the Fundamental Theorem of Projective Geometry yields a field automorphism $\tau_1$ and
$\tau_1$-semilinear bijection $B : X \simeq X^*$ matching rays and functional kernels. -/
theorem dual_semilinear_data (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hψ_surj : Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hLR : ∀ x : X, x ≠ 0 → ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' leftRay 𝕜 x = rightRay 𝕜 g)
    (hRL : ∀ f : StrongDual 𝕜 X, f ≠ 0 → ∃ y : X, y ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y) :
    ∃ (τ₁ : 𝕜 ≃+* 𝕜) (B : X ≃ₛₗ[τ₁.toRingHom] StrongDual 𝕜 X),
      (∀ x : X, x ≠ 0 → ψ '' leftRay 𝕜 x = rightRay 𝕜 (B x)) ∧
      (∀ f : StrongDual 𝕜 X, f ≠ 0 →
        ∃ y : X, y ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y ∧
          ∀ z : X, f z = 0 ↔ (B z) y = 0) ∧
      (∀ y : X, y ≠ 0 →
        ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ ∀ z : X, f z = 0 ↔ (B z) y = 0) := by
  obtain ⟨eφ, hcol, hφ_char⟩ := step4_dual_collineation hX hψ_surj hψ_dep hLR hRL
  obtain ⟨τ₁, B, hB⟩ := hcol.exists_semilinearEquiv_apply hX
  have hB_ray : ∀ x : X, x ≠ 0 → ψ '' leftRay 𝕜 x = rightRay 𝕜 (B x) := fun x hx ↦
    (hφ_char hx (B x) (by rwa [map_ne_zero_iff B B.injective])).mp
      (by rw [hB, Projectivization.semilinearMapEquiv_mk])
  have hker_of_L : ∀ {f : StrongDual 𝕜 X} {y : X} (hf : f ≠ 0) (hy : y ≠ 0),
      ψ '' rightRay 𝕜 f = leftRay 𝕜 y → ∀ z : X, f z = 0 ↔ (B z) y = 0 := by
    intro f y hf hy hLy z
    by_cases hz : z = 0
    · subst hz; rw [map_zero B, map_zero, zero_apply]
    · rw [← image_leftRay_inter_image_rightRay_nonempty_iff hψ_dep hz hf,
        hB_ray z hz, hLy, Set.inter_comm,
        leftRay_inter_rightRay_nonempty_iff hy (by rwa [map_ne_zero_iff B B.injective])]
  refine ⟨τ₁, B, hB_ray, fun f hf ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨y, hy, hLy⟩ := hRL f hf; exact ⟨y, hy, hLy, hker_of_L hf hy hLy⟩
  · obtain ⟨f, hf, hLy⟩ := surj_rightRay_left hX hψ_surj hRL hy; exact ⟨f, hf, hker_of_L hf hy hLy⟩


end MainProposition

end Papers.arxiv_2402_19130
