module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Ye. Minaiev, O. O. Pypka, "On some
   relationships between the centers and the derived ideal in Leibniz 3-algebras",
   arXiv:2404.17740, https://arxiv.org/abs/2404.17740. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17740.CentersAndAnnihilators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 3: Schur-Type Dimension Bounds for Left Leibniz and Lie $3$-Algebras

This module formalizes Section 3 (*Main result*) of P. Ye. Minaiev and O. O. Pypka,
*On some relationships between the centers and the derived ideal in Leibniz 3-algebras*
(`arXiv:2404.17740`).

## Main declarations

* `Papers.arxiv_2404_17740.derivedIdeal`: the derived ideal $[L, L, L]$ of a left Leibniz
  $3$-algebra $L$.
* `Papers.arxiv_2404_17740.theorem_3_1`: Theorem 3.1, proving that if
  $\mathrm{codim}_F(\zeta^{lm}(L)) = d$ and $\mathrm{codim}_F(\zeta^r(L)) = r$ are finite, then
  $\dim_F([L, L, L]) \le d^2(d + r)$.
* `Papers.arxiv_2404_17740.corollary_3_2`: Corollary 3.2, proving that if
  $\mathrm{codim}_F(\zeta(L)) = d$ is finite, then $\dim_F([L, L, L]) \le d^3$.
* `Papers.arxiv_2404_17740.isLie3Algebra_of_skew_char_ne_two`,
  `Papers.arxiv_2404_17740.lie3Algebra_toLeftLeibniz3Algebra`: Section 3 characterization of
  Filippov $3$-Lie algebras over fields of characteristic $\ne 2$ and inclusion into left
  Leibniz $3$-algebras.
* `Papers.arxiv_2404_17740.corollary_3_3`: Corollary 3.3, proving that for any
  Filippov $3$-Lie algebra $L$ with finite $\mathrm{codim}_F(\zeta(L)) = d$,
  $\dim_F([L, L, L]) \le \frac{d(d - 1)(d - 2)}{6}$.
* `Papers.arxiv_2404_17740.theorem_3_1_nonvacuous`: non-vacuity witness on a $2$-dimensional
  non-Lie left Leibniz $3$-algebra over $\mathbb{Q}$.

## Source correspondence

From `main.tex` (`arXiv:2404.17740`, Section 3):
* `\label{T1}` (Theorem 3.1): `theorem_3_1`.
* `\label{C1}` (Corollary 3.2): `finite_quotient_centers_of_finite_quotient_center`,
  `corollary_3_2`.
* Section 3 characterization of Lie $3$-algebras (p. 4):
  `isLie3Algebra_of_skew_char_ne_two`, `lie3Algebra_toLeftLeibniz3Algebra`.
* `\label{C2}` (Corollary 3.3): `corollary_3_3`.
-/

public section

open PaperLib
open scoped PaperLib.TernaryBracket

namespace Papers.arxiv_2404_17740

/-! ### 1. Helper Lemmas on Quotient Decompositions and Submodule Ranks -/

section Helpers

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- Given a subspace `Z ≤ L` such that `L ⧸ Z` is finite-dimensional of rank `d`, choose
lifts `e : Fin d → L` of a basis of `L ⧸ Z` so every `x : L` decomposes as
`x = (∑ i, α i • e i) + s` with `s ∈ Z`. -/
private theorem exists_complement_lifts_of_finite_quotient (Z : Submodule F L)
    [Module.Finite F (L ⧸ Z)] :
    ∃ e : Fin (Module.finrank F (L ⧸ Z)) → L,
      ∀ x : L, ∃ (α : Fin (Module.finrank F (L ⧸ Z)) → F) (s : L),
        s ∈ Z ∧ x = (∑ i, α i • e i) + s := by
  let d := Module.finrank F (L ⧸ Z)
  let bQ : Module.Basis (Fin d) F (L ⧸ Z) := Module.finBasis F (L ⧸ Z)
  let e : Fin d → L := fun i ↦ Classical.choose (Z.mkQ_surjective (bQ i))
  have he : ∀ i, Z.mkQ (e i) = bQ i := fun i ↦ Classical.choose_spec (Z.mkQ_surjective (bQ i))
  refine ⟨e, fun x ↦ ⟨fun i ↦ bQ.repr (Z.mkQ x) i,
    x - ∑ i, bQ.repr (Z.mkQ x) i • e i, ?_, by abel⟩⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change Z.mkQ (x - ∑ i, bQ.repr (Z.mkQ x) i • e i) = 0
  rw [map_sub, map_sum]
  simp only [map_smul, he, bQ.sum_repr, sub_self]

/-- Inductive finiteness and rank bound for a finite supremum `s.sup W` of subspaces each having
finite dimension `≤ r`. -/
private theorem finite_and_finrank_sup_le {ι : Type*} (s : Finset ι)
    (W : ι → Submodule F L) (r : ℕ)
    (hW : ∀ i ∈ s, Module.Finite F (W i) ∧ Module.finrank F (W i) ≤ r) :
    Module.Finite F (s.sup W : Submodule F L) ∧
      Module.finrank F (s.sup W : Submodule F L) ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.card_empty, zero_mul, finrank_bot]
    exact ⟨inferInstance, le_rfl⟩
  | @insert a s ha ih =>
    have haW := hW a (Finset.mem_insert_self a s)
    have ihW := ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    let B : Submodule F L := s.sup W
    have : Module.Finite F (W a) := haW.1
    have : Module.Finite F B := ihW.1
    refine ⟨inferInstance, ?_⟩
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W a) B
    have hle : Module.finrank F ↥(W a ⊔ B) ≤ Module.finrank F (W a) + Module.finrank F B := by
      omega
    calc
      Module.finrank F ↥(W a ⊔ B)
        ≤ Module.finrank F (W a) + Module.finrank F B := hle
      _ ≤ r + s.card * r := Nat.add_le_add haW.2 ihW.2
      _ = (s.card + 1) * r := by ring

/-- Rank bound for `Submodule.span F (Set.range f)` over a finite index type `ι`. -/
private theorem finite_and_finrank_span_range_le {ι : Type*} [Fintype ι] (f : ι → L) :
    Module.Finite F (Submodule.span F (Set.range f)) ∧
      Module.finrank F (Submodule.span F (Set.range f)) ≤ Fintype.card ι := by
  classical
  refine ⟨Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range f)), ?_⟩
  calc
    Module.finrank F (Submodule.span F (Set.range f))
      ≤ (Set.range f).toFinset.card := finrank_span_le_card _
    _ = (Finset.univ.image f).card := by simp
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card ι := Finset.card_univ

/-- A submodule `A ≤ B` of a finite-dimensional submodule `B` is finite-dimensional. -/
private theorem submodule_finite_of_le {A B : Submodule F L} (hAB : A ≤ B)
    [Module.Finite F B] : Module.Finite F A :=
  Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hAB)

end Helpers

/-! ### 2. Derived Ideal, Theorem 3.1, and Corollary 3.2 -/

section MainTheorems

variable (F L : Type*) [Field F] [AddCommGroup L] [Module F L] [TernaryBracket L]
  [IsLeftLeibniz3Algebra F L]

/-- The derived ideal $[L, L, L]$ of a left Leibniz $3$-algebra $L$, bundled as a three-sided
ideal with underlying subspace `bracketSubspace ⊤ ⊤ ⊤`. -/
@[expose] def derivedIdeal : LeftLeibniz3Ideal F L :=
  LeftLeibniz3Algebra.derivedIdeal F L

variable {F L}

omit [IsLeftLeibniz3Algebra F L] in
@[simp] theorem derivedIdeal_def :
    derivedIdeal F L = LeftLeibniz3Algebra.derivedIdeal F L := rfl

omit [IsLeftLeibniz3Algebra F L] in
theorem derivedIdeal_toSubmodule_eq :
    (derivedIdeal F L).toSubmodule = bracketSubspace ⊤ ⊤ ⊤ :=
  LeftLeibniz3Algebra.derivedIdeal_toSubmodule

omit [IsLeftLeibniz3Algebra F L] in
/-- Bound `(derivedIdeal F L).toSubmodule ≤ M` by checking every triple bracket `[x, y, z] ∈ M`. -/
private theorem derivedIdeal_le_of_forall_lie3_mem
    (M : Submodule F L) (h : ∀ x y z : L, ⁅x, y, z⁆ ∈ M) :
    (derivedIdeal F L).toSubmodule ≤ M := by
  rw [derivedIdeal_toSubmodule_eq, bracketSubspace_def]
  exact Lie3Algebra.bracketSubmodule_le.mpr fun x _ y _ z _ ↦ h x y z

/-- Bracket expansion modulo `lmCenter`: if $x = \sum_i \alpha_i e_i + s_1$,
$y = \sum_j \beta_j e_j + s_2$, and $z = \sum_k \gamma_k e_k + s_3$ with
$s_1, s_2, s_3 \in \zeta^{lm}(L)$, then $[x, y, z]$ expands into the cubic sum in the $e_i$ plus
the quadratic sum in $[e_i, e_j, s_3]$. -/
private theorem lie3_expand_lmCenter {d : ℕ} (e : Fin d → L) (α β γ : Fin d → F)
    {s₁ s₂ s₃ : L} (hs₁ : s₁ ∈ lmCenter F L) (hs₂ : s₂ ∈ lmCenter F L) :
    ⁅(∑ i, α i • e i) + s₁, (∑ j, β j • e j) + s₂, (∑ k, γ k • e k) + s₃⁆ =
      (∑ i, ∑ j, ∑ k, (α i * (β j * γ k)) • ⁅e i, e j, e k⁆) +
        ∑ i, ∑ j, (α i * β j) • ⁅e i, e j, s₃⁆ := by
  rw [lmCenter_def] at hs₁ hs₂
  have hs₁l : ∀ u v : L, ⁅s₁, u, v⁆ = 0 := (LeftLeibniz3Algebra.mem_lmCenter_iff.mp hs₁).1
  have hs₂m : ∀ u v : L, ⁅u, s₂, v⁆ = 0 := (LeftLeibniz3Algebra.mem_lmCenter_iff.mp hs₂).2
  rw [LeftLeibniz3Ring.add_lie3, hs₁l, add_zero, LeftLeibniz3Ring.lie3_add_mid, hs₂m, add_zero,
    LeftLeibniz3Ring.lie3_add]
  congr 1
  · simp_rw [LeftLeibniz3Ring.sum_lie3, LeftLeibniz3Ring.lie3_sum_mid, LeftLeibniz3Ring.lie3_sum,
      LeftLeibniz3Algebra.smul_lie3, LeftLeibniz3Algebra.lie3_smul_mid,
      LeftLeibniz3Algebra.lie3_smul, smul_smul]
  · simp_rw [LeftLeibniz3Ring.sum_lie3, LeftLeibniz3Ring.lie3_sum_mid,
      LeftLeibniz3Algebra.smul_lie3, LeftLeibniz3Algebra.lie3_smul_mid, smul_smul]

/-- Rank bound for the restriction of $l_{a,b}(z) = [a, b, z]$ to $Z = \zeta^{lm}(L)$ when
$\mathrm{codim}_F(\zeta^r(L)) = r$ is finite. -/
private theorem finite_and_finrank_range_leftMul_restrict
    [Module.Finite F (L ⧸ (rightCenter F L).toSubmodule)]
    (Z : Submodule F L) (a b : L) :
    let l : Z →ₗ[F] L := (innerLeftMul F a b).comp Z.subtype
    Module.Finite F (LinearMap.range l) ∧
      Module.finrank F (LinearMap.range l) ≤
        Module.finrank F (L ⧸ (rightCenter F L).toSubmodule) := by
  intro l
  let R₀ : Submodule F L := (rightCenter F L).toSubmodule
  let φ : Z →ₗ[F] L ⧸ R₀ := R₀.mkQ.comp Z.subtype
  have hker : LinearMap.ker φ ≤ LinearMap.ker l := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have hzR : z.1 ∈ (LeftLeibniz3Algebra.rightCenter F L).toSubmodule :=
      (Submodule.Quotient.mk_eq_zero R₀).mp hz
    simp only [l, LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
      innerLeftMul_apply]
    exact LeftLeibniz3Algebra.mem_rightCenter_iff.mp hzR a b
  have hfac : Function.Surjective (Submodule.factor hker) := Submodule.factor_surjective hker
  have : Module.Finite F (LinearMap.range φ) := inferInstance
  have : Module.Finite F (Z ⧸ LinearMap.ker φ) :=
    Module.Finite.equiv φ.quotKerEquivRange.symm
  have : Module.Finite F (Z ⧸ LinearMap.ker l) :=
    Module.Finite.of_surjective _ hfac
  refine ⟨Module.Finite.equiv l.quotKerEquivRange, ?_⟩
  calc
    Module.finrank F (LinearMap.range l)
      = Module.finrank F (Z ⧸ LinearMap.ker l) := l.quotKerEquivRange.symm.finrank_eq
    _ ≤ Module.finrank F (Z ⧸ LinearMap.ker φ) :=
      LinearMap.finrank_le_finrank_of_surjective hfac
    _ = Module.finrank F (LinearMap.range φ) := φ.quotKerEquivRange.finrank_eq
    _ ≤ Module.finrank F (L ⧸ R₀) := Submodule.finrank_le (LinearMap.range φ)

/-- **Theorem 3.1**: Let $L$ be a left Leibniz $3$-algebra over a field $F$.
If $\mathrm{codim}_F(\zeta^{lm}(L)) = d$ and $\mathrm{codim}_F(\zeta^r(L)) = r$ are finite, then
$\dim_F([L, L, L])$ is finite and $\dim_F([L, L, L]) \le d^2(d + r)$. -/
theorem theorem_3_1
    [Module.Finite F (L ⧸ (lmCenter F L).toSubmodule)]
    [Module.Finite F (L ⧸ (rightCenter F L).toSubmodule)] :
    Module.Finite F (derivedIdeal F L).toSubmodule ∧
      Module.finrank F (derivedIdeal F L).toSubmodule ≤
        (Module.finrank F (L ⧸ (lmCenter F L).toSubmodule)) ^ 2 *
          (Module.finrank F (L ⧸ (lmCenter F L).toSubmodule) +
           Module.finrank F (L ⧸ (rightCenter F L).toSubmodule)) := by
  let Z : Submodule F L := (lmCenter F L).toSubmodule
  let d : ℕ := Module.finrank F (L ⧸ Z)
  let r : ℕ := Module.finrank F (L ⧸ (rightCenter F L).toSubmodule)
  obtain ⟨e, he⟩ := exists_complement_lifts_of_finite_quotient Z
  let S_cube : Submodule F L :=
    Submodule.span F (Set.range fun p : Fin d × Fin d × Fin d ↦ ⁅e p.1, e p.2.1, e p.2.2⁆)
  let W : Fin d × Fin d → Submodule F L :=
    fun p ↦ LinearMap.range ((innerLeftMul F (e p.1) (e p.2)).comp Z.subtype)
  let U : Finset (Fin d × Fin d) := Finset.univ
  let S : Submodule F L := S_cube ⊔ U.sup W
  have hSub : (derivedIdeal F L).toSubmodule ≤ S := by
    refine derivedIdeal_le_of_forall_lie3_mem S fun x y z ↦ ?_
    obtain ⟨α, s₁, hs₁, rfl⟩ := he x
    obtain ⟨β, s₂, hs₂, rfl⟩ := he y
    obtain ⟨γ, s₃, hs₃, rfl⟩ := he z
    rw [lie3_expand_lmCenter e α β γ hs₁ hs₂]
    refine Submodule.add_mem_sup ?_ ?_
    · refine Submodule.sum_mem S_cube fun i _ ↦ Submodule.sum_mem S_cube fun j _ ↦
        Submodule.sum_mem S_cube fun k _ ↦
          Submodule.smul_mem S_cube (α i * (β j * γ k)) (Submodule.subset_span (R := F) ?_)
      exact ⟨(i, j, k), rfl⟩
    · refine Submodule.sum_mem (U.sup W) fun i _ ↦ Submodule.sum_mem (U.sup W) fun j _ ↦
        Submodule.smul_mem (U.sup W) (α i * β j) ?_
      exact Finset.le_sup (f := W) (Finset.mem_univ (i, j))
        ⟨⟨s₃, hs₃⟩, innerLeftMul_apply (e i) (e j) s₃⟩
  have hCube := finite_and_finrank_span_range_le (F := F)
    (fun p : Fin d × Fin d × Fin d ↦ ⁅e p.1, e p.2.1, e p.2.2⁆)
  have hCubeRank : Module.finrank F S_cube ≤ d ^ 3 := by
    calc
      Module.finrank F S_cube
        ≤ Fintype.card (Fin d × Fin d × Fin d) := hCube.2
      _ = d ^ 3 := by simp [pow_three]
  have hBiSup := finite_and_finrank_sup_le U W r fun p _ ↦
    finite_and_finrank_range_leftMul_restrict Z (e p.1) (e p.2)
  have : Module.Finite F S_cube := hCube.1
  have : Module.Finite F (U.sup W : Submodule F L) := hBiSup.1
  have : Module.Finite F S := inferInstance
  have hSRank : Module.finrank F S ≤ d ^ 2 * (d + r) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S_cube (U.sup W)
    have hcard : U.card * r = d ^ 2 * r := by
      simp [U, sq]
    have hle : Module.finrank F S ≤
        Module.finrank F S_cube + Module.finrank F (U.sup W : Submodule F L) := by
      change Module.finrank F ↥(S_cube ⊔ U.sup W) ≤ _
      omega
    calc
      Module.finrank F S
        ≤ Module.finrank F S_cube + Module.finrank F (U.sup W : Submodule F L) := hle
      _ ≤ d ^ 3 + U.card * r := Nat.add_le_add hCubeRank hBiSup.2
      _ = d ^ 3 + d ^ 2 * r := by rw [hcard]
      _ = d ^ 2 * (d + r) := by ring
  exact ⟨submodule_finite_of_le hSub, (Submodule.finrank_mono hSub).trans hSRank⟩

/-- Finite codimension of $\zeta(L)$ implies finite codimension of both $\zeta^{lm}(L)$ and
$\zeta^r(L)$ (Section 3, p. 4). -/
theorem finite_quotient_centers_of_finite_quotient_center
    [Module.Finite F (L ⧸ (center F L).toSubmodule)] :
    Module.Finite F (L ⧸ (lmCenter F L).toSubmodule) ∧
      Module.Finite F (L ⧸ (rightCenter F L).toSubmodule) := by
  have h1 : (center F L).toSubmodule ≤ (lmCenter F L).toSubmodule :=
    LeftLeibniz3Algebra.center_le_lmCenter
  have h2 : (center F L).toSubmodule ≤ (rightCenter F L).toSubmodule :=
    LeftLeibniz3Algebra.center_toSubmodule_le_rightCenter
  exact ⟨Module.Finite.of_surjective _ (Submodule.factor_surjective h1),
         Module.Finite.of_surjective _ (Submodule.factor_surjective h2)⟩

/-- **Corollary 3.2**: Let $L$ be a left Leibniz $3$-algebra over a field $F$.
If $\mathrm{codim}_F(\zeta(L)) = d$ is finite, then $\dim_F([L, L, L])$ is finite and
$\dim_F([L, L, L]) \le d^3$. -/
theorem corollary_3_2
    [Module.Finite F (L ⧸ (center F L).toSubmodule)] :
    Module.Finite F (derivedIdeal F L).toSubmodule ∧
      Module.finrank F (derivedIdeal F L).toSubmodule ≤
        (Module.finrank F (L ⧸ (center F L).toSubmodule)) ^ 3 := by
  let C : Submodule F L := (center F L).toSubmodule
  let d : ℕ := Module.finrank F (L ⧸ C)
  obtain ⟨e, he⟩ := exists_complement_lifts_of_finite_quotient C
  let S_cube : Submodule F L :=
    Submodule.span F (Set.range fun p : Fin d × Fin d × Fin d ↦ ⁅e p.1, e p.2.1, e p.2.2⁆)
  have hSub : (derivedIdeal F L).toSubmodule ≤ S_cube := by
    refine derivedIdeal_le_of_forall_lie3_mem S_cube fun x y z ↦ ?_
    obtain ⟨α, s₁, hs₁, rfl⟩ := he x
    obtain ⟨β, s₂, hs₂, rfl⟩ := he y
    obtain ⟨γ, s₃, hs₃, rfl⟩ := he z
    dsimp only [C] at hs₁ hs₂ hs₃
    rw [center_def] at hs₁ hs₂ hs₃
    have hs₁lm : s₁ ∈ lmCenter F L := LeftLeibniz3Algebra.center_le_lmCenter hs₁
    have hs₂lm : s₂ ∈ lmCenter F L := LeftLeibniz3Algebra.center_le_lmCenter hs₂
    have hs₃r : ∀ i j, ⁅e i, e j, s₃⁆ = 0 := fun i j ↦
      LeftLeibniz3Algebra.mem_rightCenter_iff.mp
        (LeftLeibniz3Algebra.center_toSubmodule_le_rightCenter hs₃) (e i) (e j)
    rw [lie3_expand_lmCenter e α β γ hs₁lm hs₂lm]
    simp only [hs₃r, smul_zero, Finset.sum_const_zero, add_zero]
    refine Submodule.sum_mem S_cube fun i _ ↦ Submodule.sum_mem S_cube fun j _ ↦
      Submodule.sum_mem S_cube fun k _ ↦
        Submodule.smul_mem S_cube (α i * (β j * γ k)) (Submodule.subset_span (R := F) ?_)
    exact ⟨(i, j, k), rfl⟩
  have hCube := finite_and_finrank_span_range_le (F := F)
    (fun p : Fin d × Fin d × Fin d ↦ ⁅e p.1, e p.2.1, e p.2.2⁆)
  have hCubeRank : Module.finrank F S_cube ≤ d ^ 3 := by
    calc
      Module.finrank F S_cube
        ≤ Fintype.card (Fin d × Fin d × Fin d) := hCube.2
      _ = d ^ 3 := by simp [pow_three]
  have : Module.Finite F S_cube := hCube.1
  exact ⟨submodule_finite_of_le hSub, (Submodule.finrank_mono hSub).trans hCubeRank⟩

end MainTheorems

/-! ### 3. Filippov $3$-Lie Algebras and Corollary 3.3 -/

section Lie3Section

/-- Section 3 characterization (p. 4): over a field $F$ with $\mathrm{char}(F) \ne 2$, a
trilinear ternary bracket satisfying $S_3$-antisymmetry and the left Leibniz $3$-identity is a
Filippov $3$-Lie algebra (`IsLie3Algebra F L`). -/
theorem isLie3Algebra_of_skew_char_ne_two {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] [TernaryBracket L] [IsLeftLeibniz3Algebra F L]
    (hchar : ringChar F ≠ 2)
    (hskew : ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → L),
      ⁅v (σ 0), v (σ 1), v (σ 2)⁆ = Equiv.Perm.sign σ • ⁅v 0, v 1, v 2⁆) :
    IsLie3Algebra F L where
  toIsLie3Ring := isLie3Ring_of_skew (fun z hz ↦ by
    have h2 : (2 : F) ≠ 0 := by
      intro h
      have hdvd : ringChar F ∣ 2 :=
        (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by exact_mod_cast h)
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
      · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
        · exact absurd h1 hp.ne_one
        · exact hchar h2'
      · rw [h0] at hdvd; exact absurd hdvd (by decide)
    have hz' : (2 : F) • z = 0 := by simpa [two_smul, two_nsmul] using hz
    exact (smul_eq_zero.mp hz').resolve_left h2) hskew
  smul_lie3 := LeftLeibniz3Algebra.smul_lie3
  lie3_smul_mid := LeftLeibniz3Algebra.lie3_smul_mid
  lie3_smul := LeftLeibniz3Algebra.lie3_smul

/-- Every Filippov $3$-Lie algebra is a left Leibniz $3$-algebra (Section 3, p. 4). -/
theorem lie3Algebra_toLeftLeibniz3Algebra (F L : Type*) [Field F] [AddCommGroup L]
    [Module F L] [TernaryBracket L] [IsLie3Algebra F L] :
    IsLeftLeibniz3Algebra F L :=
  inferInstance

/-- Inductive decomposition of strictly increasing pairs in `Fin (d + 1)`. -/
private def strictPairSuccEquiv (d : ℕ) :
    {p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2} ≃
      {p : Fin d × Fin d // p.1 < p.2} ⊕ Fin d where
  toFun p :=
    if h : p.1.2 = Fin.last d then
      Sum.inr (p.1.1.castPred (by
        intro hlast
        have hlt := p.2
        rw [h, hlast] at hlt
        exact lt_irrefl _ hlt))
    else
      Sum.inl ⟨(p.1.1.castPred (by
          intro hlast
          have hlt := p.2
          rw [hlast] at hlt
          exact not_lt_of_ge (Fin.le_last _) hlt),
        p.1.2.castPred h),
        by
          simpa [Fin.castPred_lt_castPred_iff] using p.2⟩
  invFun
    | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr p.2⟩
    | Sum.inr i => ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩
  left_inv p := by
    by_cases h : p.1.2 = Fin.last d
    · simp only [h, ↓reduceDIte]
      ext
      · simp
      · simp [h]
    · simp only [h, ↓reduceDIte]
      ext <;> simp
  right_inv x := by
    rcases x with p | i
    · have hne : p.1.2.castSucc ≠ Fin.last d := Fin.castSucc_ne_last p.1.2
      simp only [hne, ↓reduceDIte]
      congr 1
    · simp only [↓reduceDIte]
      congr 1

private theorem card_strictPair (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d * (d - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fintype.card_congr (strictPairSuccEquiv d), Fintype.card_sum, ih, Fintype.card_fin]
    rcases d with _ | d
    · simp
    · rw [← Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      congr 1
      simp only [Nat.add_sub_cancel]
      ring

/-- Inductive decomposition of strictly increasing triples in `Fin (d + 1)`. -/
private def strictTripleSuccEquiv (d : ℕ) :
    {t : Fin (d + 1) × Fin (d + 1) × Fin (d + 1) // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ≃
      {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ⊕
        {p : Fin d × Fin d // p.1 < p.2} where
  toFun t :=
    if h : t.1.2.2 = Fin.last d then
      Sum.inr ⟨(t.1.1.castPred (by
          intro hlast
          have hlt := t.2.1.trans t.2.2
          rw [hlast] at hlt
          exact not_lt_of_ge (Fin.le_last _) hlt),
        t.1.2.1.castPred (by
          intro hlast
          have hlt := t.2.2
          rw [h, hlast] at hlt
          exact lt_irrefl _ hlt)),
        by simpa [Fin.castPred_lt_castPred_iff] using t.2.1⟩
    else
      Sum.inl ⟨(t.1.1.castPred (by
          intro hlast
          have hlt := t.2.1.trans t.2.2
          rw [hlast] at hlt
          exact not_lt_of_ge (Fin.le_last _) hlt),
        t.1.2.1.castPred (by
          intro hlast
          have hlt := t.2.2
          rw [hlast] at hlt
          exact not_lt_of_ge (Fin.le_last _) hlt),
        t.1.2.2.castPred h),
        ⟨by simpa [Fin.castPred_lt_castPred_iff] using t.2.1,
         by simpa [Fin.castPred_lt_castPred_iff] using t.2.2⟩⟩
  invFun
    | Sum.inl t =>
      ⟨(t.1.1.castSucc, t.1.2.1.castSucc, t.1.2.2.castSucc),
        ⟨Fin.castSucc_lt_castSucc_iff.mpr t.2.1, Fin.castSucc_lt_castSucc_iff.mpr t.2.2⟩⟩
    | Sum.inr p =>
      ⟨(p.1.1.castSucc, p.1.2.castSucc, Fin.last d),
        ⟨Fin.castSucc_lt_castSucc_iff.mpr p.2, Fin.castSucc_lt_last p.1.2⟩⟩
  left_inv t := by
    by_cases h : t.1.2.2 = Fin.last d
    · simp only [h, ↓reduceDIte]
      ext
      · simp
      · simp
      · simp [h]
    · simp only [h, ↓reduceDIte]
      ext <;> simp
  right_inv x := by
    rcases x with t | p
    · have hne : t.1.2.2.castSucc ≠ Fin.last d := Fin.castSucc_ne_last t.1.2.2
      simp only [hne, ↓reduceDIte]
      congr 1
    · simp only [↓reduceDIte]
      congr 1

private theorem card_strictTriple (d : ℕ) :
    Fintype.card {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} =
      d * (d - 1) * (d - 2) / 6 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fintype.card_congr (strictTripleSuccEquiv d), Fintype.card_sum, ih, card_strictPair]
    rcases d with _ | _ | d
    · simp
    · simp
    · have heven : 2 ∣ (d + 2) * (d + 1) := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      have hdiv : ((d + 2) * (d + 1) / 2) * 6 = 3 * ((d + 2) * (d + 1)) := by
        have h2 := Nat.div_mul_cancel heven
        omega
      rw [← Nat.add_mul_div_right _ _ (by decide : 0 < 6)]
      congr 1
      have hsub1 : d + 3 - 1 = d + 2 := by omega
      have hsub2 : d + 3 - 2 = d + 1 := by omega
      have hsub3 : d + 2 - 1 = d + 1 := by omega
      have hsub4 : d + 2 - 2 = d := by omega
      rw [hsub1, hsub2, hsub3, hsub4, hdiv]
      ring

/-- Every triple bracket `⁅e i, e j, e k⁆` in a Filippov $3$-Lie algebra lies in the span of
strictly increasing basis-lift brackets `⁅e i', e j', e k'⁆` (`i' < j' < k'`). -/
private theorem lie3_mem_span_strictTriple {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] [TernaryBracket L] [IsLie3Algebra F L] {d : ℕ} (e : Fin d → L)
    (i j k : Fin d) :
    ⁅e i, e j, e k⁆ ∈
      Submodule.span F
        (Set.range fun t : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ↦
          ⁅e t.1.1, e t.1.2.1, e t.1.2.2⁆) := by
  set S_alt := Submodule.span F
    (Set.range fun t : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ↦
      ⁅e t.1.1, e t.1.2.1, e t.1.2.2⁆)
  have hmem : ∀ a b c : Fin d, a < b → b < c → ⁅e a, e b, e c⁆ ∈ S_alt :=
    fun a b c hab hbc ↦ Submodule.subset_span ⟨⟨(a, b, c), ⟨hab, hbc⟩⟩, rfl⟩
  by_cases hij : i = j
  · subst hij; rw [lie3_self_left_mid]; exact zero_mem S_alt
  by_cases hik : i = k
  · subst hik; rw [lie3_self_left_right]; exact zero_mem S_alt
  by_cases hjk : j = k
  · subst hjk; rw [lie3_self_mid_right]; exact zero_mem S_alt
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · exact hmem i j k hij' hjk'
    · rcases lt_or_gt_of_ne hik with hik' | hki'
      · rw [lie3_swap_mid_right]; exact neg_mem (hmem i k j hik' hkj')
      · rw [lie3_cyclic]; exact hmem k i j hki' hij'
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · rw [lie3_swap_left_mid]; exact neg_mem (hmem j i k hji' hik')
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · rw [lie3_cyclic_twice]; exact hmem j k i hjk' hki'
      · rw [lie3_swap_left_right]; exact neg_mem (hmem k j i hkj' hji')

/-- **Corollary 3.3**: Let $L$ be a Filippov $3$-Lie algebra over a field $F$.
If $\mathrm{codim}_F(\zeta(L)) = d$ is finite, then $\dim_F([L, L, L])$ is finite and
$\dim_F([L, L, L]) \le \frac{d(d - 1)(d - 2)}{6}$. -/
theorem corollary_3_3 {F L : Type*} [Field F] [AddCommGroup L] [Module F L] [TernaryBracket L]
    [IsLie3Algebra F L] [Module.Finite F (L ⧸ (Lie3Algebra.center F L).toSubmodule)] :
    Module.Finite F (Lie3Algebra.derivedIdeal F L).toSubmodule ∧
      Module.finrank F (Lie3Algebra.derivedIdeal F L).toSubmodule ≤
        let d := Module.finrank F (L ⧸ (Lie3Algebra.center F L).toSubmodule)
        d * (d - 1) * (d - 2) / 6 := by
  let C : Submodule F L := (Lie3Algebra.center F L).toSubmodule
  let d : ℕ := Module.finrank F (L ⧸ C)
  obtain ⟨e, he⟩ := exists_complement_lifts_of_finite_quotient C
  let S_alt : Submodule F L :=
    Submodule.span F
      (Set.range fun t : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ↦
        ⁅e t.1.1, e t.1.2.1, e t.1.2.2⁆)
  have hSub : (Lie3Algebra.derivedIdeal F L).toSubmodule ≤ S_alt := by
    rw [← LeftLeibniz3Algebra.derivedIdeal_toSubmodule_eq_lie3DerivedIdeal]
    refine derivedIdeal_le_of_forall_lie3_mem S_alt fun x y z ↦ ?_
    obtain ⟨α, s₁, hs₁, rfl⟩ := he x
    obtain ⟨β, s₂, hs₂, rfl⟩ := he y
    obtain ⟨γ, s₃, hs₃, rfl⟩ := he z
    have hCeq : C = (LeftLeibniz3Algebra.center F L).toSubmodule :=
      (LeftLeibniz3Algebra.center_toSubmodule_eq_lie3Center (R := F) (L := L)).symm
    have hs₁' : s₁ ∈ LeftLeibniz3Algebra.center F L := by
      rwa [← LeftLeibniz3Ideal.mem_toSubmodule, ← hCeq]
    have hs₂' : s₂ ∈ LeftLeibniz3Algebra.center F L := by
      rwa [← LeftLeibniz3Ideal.mem_toSubmodule, ← hCeq]
    have hs₃' : s₃ ∈ LeftLeibniz3Algebra.center F L := by
      rwa [← LeftLeibniz3Ideal.mem_toSubmodule, ← hCeq]
    have hs₃r : ∀ i j, ⁅e i, e j, s₃⁆ = 0 := fun i j ↦
      LeftLeibniz3Algebra.mem_rightCenter_iff.mp
        (LeftLeibniz3Algebra.center_toSubmodule_le_rightCenter hs₃') (e i) (e j)
    have hs₁lm : s₁ ∈ lmCenter F L := by
      rw [lmCenter_def]; exact LeftLeibniz3Algebra.center_le_lmCenter hs₁'
    have hs₂lm : s₂ ∈ lmCenter F L := by
      rw [lmCenter_def]; exact LeftLeibniz3Algebra.center_le_lmCenter hs₂'
    rw [lie3_expand_lmCenter e α β γ hs₁lm hs₂lm]
    simp only [hs₃r, smul_zero, Finset.sum_const_zero, add_zero]
    refine Submodule.sum_mem S_alt fun i _ ↦ Submodule.sum_mem S_alt fun j _ ↦
      Submodule.sum_mem S_alt fun k _ ↦
        Submodule.smul_mem S_alt (α i * (β j * γ k)) (lie3_mem_span_strictTriple (F := F) e i j k)
  have hAlt := finite_and_finrank_span_range_le (F := F)
    (fun t : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ↦
      ⁅e t.1.1, e t.1.2.1, e t.1.2.2⁆)
  have hAltRank : Module.finrank F S_alt ≤ d * (d - 1) * (d - 2) / 6 := by
    calc
      Module.finrank F S_alt
        ≤ Fintype.card {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} := hAlt.2
      _ = d * (d - 1) * (d - 2) / 6 := card_strictTriple d
  have : Module.Finite F S_alt := hAlt.1
  exact ⟨submodule_finite_of_le hSub, (Submodule.finrank_mono hSub).trans hAltRank⟩

end Lie3Section

/-! ### 4. Joint Non-Vacuity Witness -/

section NonVacuity

/-- **Non-vacuity witness for Theorem 3.1 and Corollary 3.2**: on the $2$-dimensional non-Lie
left Leibniz $3$-algebra `LeftLeibniz3Witness ℚ` (which is not a Filippov $3$-Lie ring),
the quotient codimensions $\mathrm{codim}_{\mathbb{Q}}(\zeta^{lm}(L))$ and
$\mathrm{codim}_{\mathbb{Q}}(\zeta^r(L))$ are finite and Theorem 3.1 applies non-trivially
with $\dim_{\mathbb{Q}}([L, L, L]) = 1 > 0$. -/
theorem theorem_3_1_nonvacuous :
    let L := LeftLeibniz3Witness ℚ
    (∃ x : L, ⁅x, x, x⁆ ≠ 0) ∧
    Module.Finite ℚ (L ⧸ (lmCenter ℚ L).toSubmodule) ∧
    Module.Finite ℚ (L ⧸ (rightCenter ℚ L).toSubmodule) ∧
    Module.finrank ℚ (derivedIdeal ℚ L).toSubmodule = 1 ∧
    Module.finrank ℚ (derivedIdeal ℚ L).toSubmodule ≤
      (Module.finrank ℚ (L ⧸ (lmCenter ℚ L).toSubmodule)) ^ 2 *
        (Module.finrank ℚ (L ⧸ (lmCenter ℚ L).toSubmodule) +
         Module.finrank ℚ (L ⧸ (rightCenter ℚ L).toSubmodule)) := by
  intro L
  have : Module.Finite ℚ L :=
    Module.Finite.equiv (LinearEquiv.refl ℚ (ℚ × ℚ))
  have hne : ∃ x : L, ⁅x, x, x⁆ ≠ 0 := LeftLeibniz3Witness.exists_lie3_self_ne_zero
  have hneDer : (derivedIdeal ℚ L).toSubmodule ≠ ⊥ := by
    intro hbot
    have hmem : ⁅LeftLeibniz3Witness.mk (1 : ℚ) 1,
        LeftLeibniz3Witness.mk 1 1, LeftLeibniz3Witness.mk 1 1⁆ ∈
        (derivedIdeal ℚ L).toSubmodule :=
      LeftLeibniz3Algebra.lie3_mem_derivedIdeal _ _ _
    rw [hbot, Submodule.mem_bot] at hmem
    have h2 := congrArg Prod.snd hmem
    change (1 : ℚ) * 1 * 1 = 0 at h2
    norm_num at h2
  have hle1 : Module.finrank ℚ (derivedIdeal ℚ L).toSubmodule ≤ 1 := by
    have hsub : (derivedIdeal ℚ L).toSubmodule ≤
        Submodule.span ℚ ({LeftLeibniz3Witness.mk (0 : ℚ) 1} : Set L) := by
      refine derivedIdeal_le_of_forall_lie3_mem _ fun x y z ↦ ?_
      rw [Submodule.mem_span_singleton]
      refine ⟨x.1 * y.1 * z.2, Prod.ext ?_ ?_⟩
      · change (x.1 * y.1 * z.2) * (0 : ℚ) = 0; ring
      · change (x.1 * y.1 * z.2) * (1 : ℚ) = x.1 * y.1 * z.2; ring
    have hv0 : LeftLeibniz3Witness.mk (0 : ℚ) 1 ≠ 0 := by
      intro h0
      have h2 := congrArg Prod.snd h0
      change (1 : ℚ) = 0 at h2
      norm_num at h2
    calc
      Module.finrank ℚ (derivedIdeal ℚ L).toSubmodule
        ≤ Module.finrank ℚ (Submodule.span ℚ ({LeftLeibniz3Witness.mk (0 : ℚ) 1} : Set L)) :=
          Submodule.finrank_mono hsub
      _ = 1 := finrank_span_singleton hv0
  have hpos : 0 < Module.finrank ℚ (derivedIdeal ℚ L).toSubmodule :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hneDer)
  have hrank : Module.finrank ℚ (derivedIdeal ℚ L).toSubmodule = 1 := by omega
  have hbound := (theorem_3_1 (F := ℚ) (L := L)).2
  exact ⟨hne, inferInstance, inferInstance, hrank, hbound⟩

end NonVacuity

end Papers.arxiv_2404_17740
