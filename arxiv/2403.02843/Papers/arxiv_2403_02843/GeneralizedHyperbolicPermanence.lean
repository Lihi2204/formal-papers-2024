module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes Jr., Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02843.GeneralizedHyperbolicShadowing

/-!
# Permanence, Products, and Witnesses for Generalized Hyperbolic Operators

This module formalizes permanence of generalized hyperbolicity and hyperbolicity under inversion,
unimodular scalar rotations, positive powers, and arbitrary topological products, together with
concrete Banach-space (`ℝ × ℝ`) and non-normable Fréchet-space (`ℕ → ℝ × ℝ`) hyperbolic
witnesses under standard Lean axioms, following Nilson C. Bernardes Jr., Blas M. Caraballo,
Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris (`arXiv:2403.02843v2`).

## Main declarations

- **Automorphism permanence**: `Papers.arxiv_2403_02843.IsGenHyperbolicSplitting.symm`,
  `Papers.arxiv_2403_02843.IsGenHyperbolic.symm`,
  `Papers.arxiv_2403_02843.isGenHyperbolic_symm_iff`,
  `Papers.arxiv_2403_02843.IsHyperbolicSplitting.symm`,
  `Papers.arxiv_2403_02843.IsHyperbolic.symm`,
  `Papers.arxiv_2403_02843.isHyperbolic_symm_iff`,
  `Papers.arxiv_2403_02843.IsGenHyperbolicSplitting.smulUnitCLE`,
  `Papers.arxiv_2403_02843.IsGenHyperbolic.smulUnitCLE`,
  `Papers.arxiv_2403_02843.IsHyperbolicSplitting.smulUnitCLE`,
  `Papers.arxiv_2403_02843.IsHyperbolic.smulUnitCLE`,
  `Papers.arxiv_2403_02843.IsGenHyperbolicSplitting.pow`,
  `Papers.arxiv_2403_02843.IsGenHyperbolic.pow`,
  `Papers.arxiv_2403_02843.IsHyperbolicSplitting.pow`,
  `Papers.arxiv_2403_02843.IsHyperbolic.pow`.
- **Topological product operators**: `Papers.arxiv_2403_02843.isGenHyperbolic_piCLE`,
  `Papers.arxiv_2403_02843.isHyperbolic_piCLE`.
- **Concrete witnesses**:
  `Papers.arxiv_2403_02843.exists_hyperbolic_banach_and_frechet_witnesses`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 2, lines 856–886):
- Permanence under inversion, unimodular rotations, and positive powers (lines 856–867):
  `IsGenHyperbolic.symm`, `IsHyperbolic.symm`, `IsGenHyperbolic.smulUnitCLE`,
  `IsHyperbolic.smulUnitCLE`, `IsGenHyperbolic.pow`, `IsHyperbolic.pow`.
- Arbitrary topological products (Proposition 12, lines 868–885): `isGenHyperbolic_piCLE`,
  `isHyperbolic_piCLE`.
-/

@[expose] public section

open PaperLib
open scoped Topology Uniformity

namespace Papers.arxiv_2403_02843

private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X ≃L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

section PermanenceAndProducts

section AutomorphismPermanence

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Inversion swaps the summands `M` and `N` of a generalized hyperbolic splitting for an
automorphism `T : X ≃L[𝕜] X` when addition on `X` is continuous. -/
theorem IsGenHyperbolicSplitting.symm [ContinuousAdd X] {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (h : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) :
    IsGenHyperbolicSplitting (T.symm : X →L[𝕜] X) N M := by
  obtain ⟨hsum, hM, hNsymm, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp h
  rw [isGenHyperbolicSplitting_cle_iff]
  refine ⟨hsum.symm, hNsymm, fun y hy ↦ by simpa using hM y hy, fun q hq ↦ ?_⟩
  obtain ⟨r, hr, c, hc, t, ht, hb⟩ := hdec q hq
  exact ⟨r, hr, c, hc, t, ht, fun n ↦ ⟨(hb n).2, by simpa using (hb n).1⟩⟩

/-- If `T : X ≃L[𝕜] X` is generalized hyperbolic on a topological module with continuous addition,
then so is `T.symm`. -/
theorem IsGenHyperbolic.symm [ContinuousAdd X] {T : X ≃L[𝕜] X}
    (h : IsGenHyperbolic (T : X →L[𝕜] X)) : IsGenHyperbolic (T.symm : X →L[𝕜] X) := by
  obtain ⟨M, N, hMN⟩ := h
  exact ⟨N, M, hMN.symm⟩

/-- Equivalence of generalized hyperbolicity for `T` and `T.symm` when addition is continuous. -/
theorem isGenHyperbolic_symm_iff [ContinuousAdd X] (T : X ≃L[𝕜] X) :
    IsGenHyperbolic (T.symm : X →L[𝕜] X) ↔ IsGenHyperbolic (T : X →L[𝕜] X) :=
  ⟨fun h ↦ by simpa using h.symm, IsGenHyperbolic.symm⟩

/-- Inversion swaps the summands of a hyperbolic splitting for `T : X ≃L[𝕜] X`. -/
theorem IsHyperbolicSplitting.symm [ContinuousAdd X] {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (h : IsHyperbolicSplitting (T : X →L[𝕜] X) M N) :
    IsHyperbolicSplitting (T.symm : X →L[𝕜] X) N M := by
  obtain ⟨hsum, hM, hN, hdec⟩ := (isHyperbolicSplitting_cle_iff T M N).mp h
  have hY : ∀ i : Fin 2, ∀ w ∈ twoSubmodules M N i, T w ∈ twoSubmodules M N i := fun i ↦ by
    fin_cases i
    · exact hM
    · exact hN
  rw [isHyperbolicSplitting_cle_iff]
  refine ⟨hsum.symm, fun z hz ↦ hsum.symm_mem_of_mem T hY 1 hz,
    fun y hy ↦ hsum.symm_mem_of_mem T hY 0 hy, fun q hq ↦ ?_⟩
  obtain ⟨r, hr, c, hc, t, ht, hb⟩ := hdec q hq
  exact ⟨r, hr, c, hc, t, ht, fun n ↦ ⟨(hb n).2, by simpa using (hb n).1⟩⟩

/-- If `T : X ≃L[𝕜] X` is hyperbolic on a topological module with continuous addition, then so is
`T.symm`. -/
theorem IsHyperbolic.symm [ContinuousAdd X] {T : X ≃L[𝕜] X}
    (h : IsHyperbolic (T : X →L[𝕜] X)) : IsHyperbolic (T.symm : X →L[𝕜] X) := by
  obtain ⟨M, N, hMN⟩ := h
  exact ⟨N, M, hMN.symm⟩

/-- Equivalence of hyperbolicity for `T` and `T.symm` when addition is continuous. -/
theorem isHyperbolic_symm_iff [ContinuousAdd X] (T : X ≃L[𝕜] X) :
    IsHyperbolic (T.symm : X →L[𝕜] X) ↔ IsHyperbolic (T : X →L[𝕜] X) :=
  ⟨fun h ↦ by simpa using h.symm, IsHyperbolic.symm⟩

/-- Unimodular scalar rotations `Dynamics.smulUnitCLE lam hlam T` (`‖lam‖ = 1`) preserve
generalized hyperbolic splittings. -/
theorem IsGenHyperbolicSplitting.smulUnitCLE [ContinuousConstSMul 𝕜 X] {lam : 𝕜}
    (hlam : ‖lam‖ = 1) {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (h : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) :
    IsGenHyperbolicSplitting (Dynamics.smulUnitCLE lam hlam T : X →L[𝕜] X) M N := by
  obtain ⟨hsum, hM, hNsymm, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp h
  rw [isGenHyperbolicSplitting_cle_iff]
  refine ⟨hsum, fun y hy ↦ Submodule.smul_mem M lam (hM y hy),
    fun z hz ↦ by
      rw [Dynamics.smulUnitCLE_symm_apply, map_smul]
      exact Submodule.smul_mem N lam⁻¹ (hNsymm z hz), fun q hq ↦ ?_⟩
  obtain ⟨r, hr, c, hc, t, ht, hb⟩ := hdec q hq
  refine ⟨r, hr, c, hc, t, ht, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
  · rw [Dynamics.smulUnitCLE_pow_apply, map_smul_eq_mul, norm_pow, hlam, one_pow, one_mul]
    exact (hb n).1 y
  · rw [Dynamics.smulUnitCLE_symm_pow_apply, map_smul_eq_mul, norm_pow, norm_inv, hlam, inv_one,
      one_pow, one_mul]
    exact (hb n).2 z

/-- Unimodular scalar rotations preserve generalized hyperbolicity of `T : X ≃L[𝕜] X`. -/
theorem IsGenHyperbolic.smulUnitCLE [ContinuousConstSMul 𝕜 X] {lam : 𝕜} (hlam : ‖lam‖ = 1)
    {T : X ≃L[𝕜] X} (h : IsGenHyperbolic (T : X →L[𝕜] X)) :
    IsGenHyperbolic (Dynamics.smulUnitCLE lam hlam T : X →L[𝕜] X) := by
  obtain ⟨M, N, hMN⟩ := h
  exact ⟨M, N, hMN.smulUnitCLE hlam⟩

/-- Unimodular scalar rotations preserve hyperbolic splittings of `T : X ≃L[𝕜] X`. -/
theorem IsHyperbolicSplitting.smulUnitCLE [ContinuousConstSMul 𝕜 X] {lam : 𝕜} (hlam : ‖lam‖ = 1)
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X} (h : IsHyperbolicSplitting (T : X →L[𝕜] X) M N) :
    IsHyperbolicSplitting (Dynamics.smulUnitCLE lam hlam T : X →L[𝕜] X) M N :=
  ⟨h.1.smulUnitCLE hlam, fun z hz ↦ Submodule.smul_mem N lam (h.2 z hz)⟩

/-- Unimodular scalar rotations preserve hyperbolicity of `T : X ≃L[𝕜] X`. -/
theorem IsHyperbolic.smulUnitCLE [ContinuousConstSMul 𝕜 X] {lam : 𝕜} (hlam : ‖lam‖ = 1)
    {T : X ≃L[𝕜] X} (h : IsHyperbolic (T : X →L[𝕜] X)) :
    IsHyperbolic (Dynamics.smulUnitCLE lam hlam T : X →L[𝕜] X) := by
  obtain ⟨M, N, hMN⟩ := h
  exact ⟨M, N, hMN.smulUnitCLE hlam⟩

private lemma cle_pow_symm_eq (T : X ≃L[𝕜] X) (m : ℕ) : (T ^ m).symm = T.symm ^ m := by
  change (T ^ m)⁻¹ = T⁻¹ ^ m
  exact (inv_pow T m).symm

private lemma mem_of_cle_pow {U : X ≃L[𝕜] X} {Y : Submodule 𝕜 X} (hY : ∀ y ∈ Y, U y ∈ Y)
    (m : ℕ) {y : X} (hy : y ∈ Y) : (U ^ m) y ∈ Y := by
  induction m generalizing y with
  | zero => simpa [cle_one_apply] using hy
  | succ m ih => rw [pow_succ, cle_mul_apply]; exact ih (hY y hy)

/-- Positive powers `T ^ m` (`1 ≤ m`) preserve generalized hyperbolic splittings of `T : X ≃L[𝕜] X`.
-/
theorem IsGenHyperbolicSplitting.pow {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (h : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) {m : ℕ} (hm : 1 ≤ m) :
    IsGenHyperbolicSplitting ((T ^ m : X ≃L[𝕜] X) : X →L[𝕜] X) M N := by
  obtain ⟨hsum, hM, hNsymm, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp h
  rw [isGenHyperbolicSplitting_cle_iff]
  refine ⟨hsum, fun y hy ↦ mem_of_cle_pow hM m hy,
    fun z hz ↦ by rw [cle_pow_symm_eq]; exact mem_of_cle_pow hNsymm m hz, fun q hq ↦ ?_⟩
  obtain ⟨r, hr, c, hc, t, ht, hb⟩ := hdec q hq
  have htm : t ^ m ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos ht.1 m, pow_lt_one₀ ht.1.le ht.2 (by omega)⟩
  refine ⟨r, hr, c, hc, t ^ m, htm, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
  · rw [← pow_mul, ← pow_mul]
    exact (hb (m * n)).1 y
  · rw [cle_pow_symm_eq, ← pow_mul, ← pow_mul]
    exact (hb (m * n)).2 z

/-- Positive powers `T ^ m` (`1 ≤ m`) preserve generalized hyperbolicity of `T : X ≃L[𝕜] X`. -/
theorem IsGenHyperbolic.pow {T : X ≃L[𝕜] X} (h : IsGenHyperbolic (T : X →L[𝕜] X)) {m : ℕ}
    (hm : 1 ≤ m) : IsGenHyperbolic ((T ^ m : X ≃L[𝕜] X) : X →L[𝕜] X) := by
  obtain ⟨M, N, hMN⟩ := h
  exact ⟨M, N, hMN.pow hm⟩

/-- Positive powers `T ^ m` (`1 ≤ m`) preserve hyperbolic splittings of `T : X ≃L[𝕜] X`. -/
theorem IsHyperbolicSplitting.pow {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (h : IsHyperbolicSplitting (T : X →L[𝕜] X) M N) {m : ℕ} (hm : 1 ≤ m) :
    IsHyperbolicSplitting ((T ^ m : X ≃L[𝕜] X) : X →L[𝕜] X) M N :=
  ⟨h.1.pow hm, fun _ hz ↦ mem_of_cle_pow h.2 m hz⟩

/-- Positive powers `T ^ m` (`1 ≤ m`) preserve hyperbolicity of `T : X ≃L[𝕜] X`. -/
theorem IsHyperbolic.pow {T : X ≃L[𝕜] X} (h : IsHyperbolic (T : X →L[𝕜] X)) {m : ℕ}
    (hm : 1 ≤ m) : IsHyperbolic ((T ^ m : X ≃L[𝕜] X) : X →L[𝕜] X) := by
  obtain ⟨M, N, hMN⟩ := h
  exact ⟨M, N, hMN.pow hm⟩

end AutomorphismPermanence

section ProductOperators

variable {𝕜 L : Type*} {X : L → Type*} [RCLike 𝕜]
  [∀ l, AddCommGroup (X l)] [∀ l, Module 𝕜 (X l)] [∀ l, TopologicalSpace (X l)]
  [∀ l, PolynormableSpace 𝕜 (X l)]

private def piSubmoduleProj {Y : ∀ l : L, Submodule 𝕜 (X l)}
    (pY : ∀ l : L, X l →L[𝕜] Y l) : (∀ l, X l) →L[𝕜] Submodule.pi Set.univ Y where
  toFun x := ⟨fun l ↦ (pY l (x l) : X l), fun l _ ↦ (pY l (x l)).2⟩
  map_add' x₁ x₂ := Subtype.ext <| funext fun l ↦ by
    change (pY l (x₁ l + x₂ l) : X l) = (pY l (x₁ l) : X l) + (pY l (x₂ l) : X l)
    rw [map_add]; rfl
  map_smul' c x := Subtype.ext <| funext fun l ↦ by
    change (pY l (c • x l) : X l) = c • (pY l (x l) : X l)
    rw [map_smul]; rfl
  cont := Continuous.subtype_mk
    (continuous_pi fun l ↦ continuous_subtype_val.comp
      ((pY l).continuous.comp (continuous_apply l))) _

private lemma isGenHyperbolicSplitting_pi_of_coord (T : ∀ l : L, X l ≃L[𝕜] X l)
    (M_l N_l : ∀ l : L, Submodule 𝕜 (X l))
    (hsplit : ∀ l : L, IsGenHyperbolicSplitting (T l : X l →L[𝕜] X l) (M_l l) (N_l l)) :
    IsGenHyperbolicSplitting (Dynamics.piCLE T : (∀ l, X l) →L[𝕜] ∀ l, X l)
      (Submodule.pi Set.univ M_l) (Submodule.pi Set.univ N_l) := by
  have _ : ∀ l : L, IsTopologicalAddGroup (X l) := fun l ↦
    PolynormableSpace.isTopologicalAddGroup 𝕜 (X l)
  have hcle : ∀ l : L, _ := fun l ↦
    (isGenHyperbolicSplitting_cle_iff (T l) (M_l l) (N_l l)).mp (hsplit l)
  let hsum_l : ∀ l : L, IsTopDirectSum2 (M_l l) (N_l l) := fun l ↦ (hcle l).1
  let M : Submodule 𝕜 (∀ l, X l) := Submodule.pi Set.univ M_l
  let N : Submodule 𝕜 (∀ l, X l) := Submodule.pi Set.univ N_l
  have hsum : IsTopDirectSum2 M N :=
    IsTopDirectSum2.of_projections
      (piSubmoduleProj fun l ↦ (hsum_l l).projM)
      (piSubmoduleProj fun l ↦ (hsum_l l).projN)
      (fun x ↦ funext fun l ↦ (hsum_l l).coe_projM_add_coe_projN (x l))
      (fun y ↦ Subtype.ext <| funext fun l ↦
        congrArg Subtype.val ((hsum_l l).projM_coe_mem ⟨y.1 l, y.2 l trivial⟩))
      (fun z ↦ Subtype.ext <| funext fun l ↦
        congrArg Subtype.val ((hsum_l l).projN_coe_mem ⟨z.1 l, z.2 l trivial⟩))
      (fun y ↦ Subtype.ext <| funext fun l ↦
        congrArg Subtype.val ((hsum_l l).projN_coe_of_mem_left ⟨y.1 l, y.2 l trivial⟩))
      (fun z ↦ Subtype.ext <| funext fun l ↦
        congrArg Subtype.val ((hsum_l l).projM_coe_of_mem_right ⟨z.1 l, z.2 l trivial⟩))
  let pfam : ∀ l : L, SeminormFamily 𝕜 (X l) {q : Seminorm 𝕜 (X l) // Continuous q} :=
    fun _ q ↦ q.1
  let P := SeminormFamily.sigma fun l : L ↦ (pfam l).comp (LinearMap.proj (R := 𝕜) (φ := X) l)
  have hP : WithSeminorms P :=
    withSeminorms_pi fun l ↦ PolynormableSpace.withSeminorms 𝕜 (X l)
  refine isGenHyperbolicSplitting_of_withSeminorms hP
    ((isGenHyperbolicSplittingWith_cle_iff P (Dynamics.piCLE T) M N).mpr
      ⟨hsum, fun y hy l _ ↦ (hcle l).2.1 (y l) (hy l trivial),
        fun z hz l _ ↦ (hcle l).2.2.1 (z l) (hz l trivial), ?_⟩)
  rintro ⟨l, ⟨q, hq⟩⟩
  obtain ⟨r, hr, c, hc, t, ht, hb⟩ := (hcle l).2.2.2 q hq
  refine ⟨⟨l, ⟨r, hr⟩⟩, c, hc, t, ht, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
  · change q (((Dynamics.piCLE T ^ n) y.1) l) ≤ c * t ^ n * r (y.1 l)
    rw [Dynamics.piCLE_pow_apply]
    exact (hb n).1 ⟨y.1 l, y.2 l trivial⟩
  · change q ((((Dynamics.piCLE T).symm ^ n) z.1) l) ≤ c * t ^ n * r (z.1 l)
    rw [Dynamics.piCLE_symm_pow_apply]
    exact (hb n).2 ⟨z.1 l, z.2 l trivial⟩

/-- Coordinatewise products `Dynamics.piCLE T` of invertible generalized hyperbolic operators on a
family of polynormable (locally convex) spaces are generalized hyperbolic. -/
theorem isGenHyperbolic_piCLE (T : ∀ l : L, X l ≃L[𝕜] X l)
    (h : ∀ l : L, IsGenHyperbolic (T l : X l →L[𝕜] X l)) :
    IsGenHyperbolic (Dynamics.piCLE T : (∀ l, X l) →L[𝕜] ∀ l, X l) := by
  choose M_l N_l hsplit using h
  exact ⟨Submodule.pi Set.univ M_l, Submodule.pi Set.univ N_l,
    isGenHyperbolicSplitting_pi_of_coord T M_l N_l hsplit⟩

/-- Coordinatewise products `Dynamics.piCLE T` of invertible hyperbolic operators on a family of
polynormable (locally convex) spaces are hyperbolic. -/
theorem isHyperbolic_piCLE (T : ∀ l : L, X l ≃L[𝕜] X l)
    (h : ∀ l : L, IsHyperbolic (T l : X l →L[𝕜] X l)) :
    IsHyperbolic (Dynamics.piCLE T : (∀ l, X l) →L[𝕜] ∀ l, X l) := by
  choose M_l N_l hsplit using h
  refine ⟨Submodule.pi Set.univ M_l, Submodule.pi Set.univ N_l,
    isGenHyperbolicSplitting_pi_of_coord T M_l N_l (fun l ↦ (hsplit l).1),
    fun z hz l _ ↦ (hsplit l).2 (z l) (hz l trivial)⟩

end ProductOperators

section Witnesses

/-- `Dynamics.hyperbolicDiagEquiv` (`(x, y) ↦ (2 x, 2⁻¹ y)` on `ℝ × ℝ`) is hyperbolic with
nontrivial splitting `M = {0} × ℝ` and `N = ℝ × {0}`, and satisfies two-sided, positive, finite, and
strict periodic shadowing; its countable product on the non-normable Fréchet space `ℕ → ℝ × ℝ` is
also hyperbolic and satisfies finite and strict periodic shadowing. -/
theorem exists_hyperbolic_banach_and_frechet_witnesses :
    (IsHyperbolic (Dynamics.hyperbolicDiagEquiv : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) ∧
      HasShadowingTVS Dynamics.hyperbolicDiagEquiv ∧
      HasStrictPeriodicShadowingTVS (Dynamics.hyperbolicDiagEquiv : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) ∧
    (IsHyperbolic
        (Dynamics.piCLE (fun _ : ℕ ↦ Dynamics.hyperbolicDiagEquiv) :
          (ℕ → ℝ × ℝ) →L[ℝ] ℕ → ℝ × ℝ) ∧
      HasFiniteShadowingTVS
        (Dynamics.piCLE (fun _ : ℕ ↦ Dynamics.hyperbolicDiagEquiv) :
          (ℕ → ℝ × ℝ) →L[ℝ] ℕ → ℝ × ℝ) ∧
      HasStrictPeriodicShadowingTVS
        (Dynamics.piCLE (fun _ : ℕ ↦ Dynamics.hyperbolicDiagEquiv) :
          (ℕ → ℝ × ℝ) →L[ℝ] ℕ → ℝ × ℝ)) := by
  let M : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
  let N : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  have haxes : IsTopDirectSum2 N M := by
    rw [isTopDirectSum2_def]
    have hfun : twoSubmodules N M = Dynamics.planeAxes := by
      ext i x
      fin_cases i <;> rfl
    rw [hfun]
    exact Dynamics.isTopologicalDirectSum_planeAxes
  have hsum : IsTopDirectSum2 M N := haxes.symm
  have hpow : ∀ (n : ℕ) (x : ℝ × ℝ),
      (Dynamics.hyperbolicDiagEquiv ^ n) x = ((2 : ℝ) ^ n * x.1, (2⁻¹ : ℝ) ^ n * x.2) := by
    intro n x
    induction n generalizing x with
    | zero => ext <;> simp [cle_one_apply]
    | succ n ih =>
      rw [pow_succ, cle_mul_apply, ih, Dynamics.hyperbolicDiagEquiv_apply]
      ext <;> dsimp <;> ring
  have hspow : ∀ (n : ℕ) (x : ℝ × ℝ),
      (Dynamics.hyperbolicDiagEquiv.symm ^ n) x = ((2⁻¹ : ℝ) ^ n * x.1, (2 : ℝ) ^ n * x.2) := by
    intro n x
    induction n generalizing x with
    | zero => ext <;> simp [cle_one_apply]
    | succ n ih =>
      rw [pow_succ, cle_mul_apply, ih, Dynamics.hyperbolicDiagEquiv_symm_apply]
      ext <;> dsimp <;> ring
  have hhyp : IsHyperbolic (Dynamics.hyperbolicDiagEquiv : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) := by
    refine ⟨M, N, (isHyperbolicSplitting_cle_normed_iff Dynamics.hyperbolicDiagEquiv M N).mpr ?_⟩
    refine ⟨hsum, ?_, ?_, 1, zero_lt_one, 2⁻¹, by constructor <;> norm_num, fun n ↦ ⟨?_, ?_⟩⟩
    · intro y hy; change (2 : ℝ) * y.1 = 0; have hy1 : y.1 = 0 := hy; rw [hy1, mul_zero]
    · intro z hz; change (2⁻¹ : ℝ) * z.2 = 0; have hz2 : z.2 = 0 := hz; rw [hz2, mul_zero]
    · intro y
      have hy1 : y.1.1 = 0 := y.2
      rw [hpow, hy1, mul_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
        norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), one_mul]
      have hy_norm : ‖(y : ℝ × ℝ)‖ = ‖y.1.2‖ := by
        rw [Prod.norm_mk, hy1, norm_zero, max_eq_right (norm_nonneg _)]
      rw [hy_norm]
    · intro z
      have hz2 : z.1.2 = 0 := z.2
      rw [hspow, hz2, mul_zero, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
        norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), one_mul]
      have hz_norm : ‖(z : ℝ × ℝ)‖ = ‖z.1.1‖ := by
        rw [Prod.norm_mk, hz2, norm_zero, max_eq_left (norm_nonneg _)]
      rw [hz_norm]
  have hpi : IsHyperbolic
      (Dynamics.piCLE (fun _ : ℕ ↦ Dynamics.hyperbolicDiagEquiv) :
        (ℕ → ℝ × ℝ) →L[ℝ] ℕ → ℝ × ℝ) :=
    isHyperbolic_piCLE (fun _ : ℕ ↦ Dynamics.hyperbolicDiagEquiv) (fun _ ↦ hhyp)
  exact ⟨⟨hhyp, hhyp.isGenHyperbolic.hasShadowingTVS_banach,
      hhyp.isGenHyperbolic.hasStrictPeriodicShadowingTVS⟩,
    ⟨hpi, hpi.isGenHyperbolic.hasFiniteShadowingTVS,
      hpi.isGenHyperbolic.hasStrictPeriodicShadowingTVS⟩⟩

end Witnesses

end PermanenceAndProducts

end Papers.arxiv_2403_02843
