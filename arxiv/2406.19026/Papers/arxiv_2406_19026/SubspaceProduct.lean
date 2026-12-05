module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2406_19026.Defs
public import Papers.arxiv_2406_19026.DualSubspaces

/-!
# Product of Subspaces in Field Extensions

This module formalizes Subsection 2.2 of Paolo Santonastaso's paper *"Completely decomposable
rank-metric codes"* (`arXiv:2406.19026`):

1. **Subspace product algebra and stabilizer intermediate field**: commutativity, monotonicity,
   distributivity over `⊔`, left-multiplication equivariance, and promotion of
   `subspaceStabSubalgebra F U` to an `IntermediateField F E` for finite extensions `E / F`.
2. **Linear `e`-transform and linear Cauchy–Davenport inequality (`teo:bachocserrazemor`)**:
   for prime `[E : F]` and nonzero `F`-subspaces `U₁, U₂ ≤ E` with `dim_F(U₁ U₂) ≤ [E : F] - 1`,
   `dim_F U₁ + dim_F U₂ - 1 ≤ dim_F(U₁ U₂)`.
3. **Hyperplane product characterization (`lem:gencriticalm-1`)**: if
   `dim_F U₂ = [E : F] - dim_F U₁` and `dim_F(U₁ U₂) = [E : F] - 1`, then `U₂ = c U₁^{⊥*}` for
   some `c ≠ 0`.
4. **Critical pairs with a geometric-progression factor (`teo:bachocserrazemorclass` Part 2 /
   Lemma 5 of Bachoc–Serra–Zémor 2017)**: in a prime-degree extension, if `2 ≤ dim_F U₁`,
   `dim_F(U₁ U₂) = dim_F U₁ + dim_F U₂ - 1 ≤ [E : F] - 1`, and
   `U₁ = c₁ ⟨1, lam, ..., lam^{dim_F U₁ - 1}⟩_F`, then
   `U₂ = c₂ ⟨1, lam, ..., lam^{dim_F U₂ - 1}⟩_F` for some `c₂ ≠ 0`.

## Source correspondence

* `mainnew2.tex`:
  * Subsection 2.2, `teo:bachocserrazemor` (L344–348): `finrank_subspaceMul_ge_add_sub_one`.
  * Subsection 2.2, `teo:bachocserrazemorclass` Part 2 (L362–367):
    `exists_eq_leftMulSubspace_geomProgSubspace_of_finrank_sup_leftMul_eq`,
    `exists_eq_leftMulSubspace_geomProgSubspace_of_critical_pair`.
  * Subsection 2.2, `lem:gencriticalm-1` (L372–386):
    `exists_ker_trace_mul_of_finrank_eq_sub_one`,
    `exists_eq_leftMulSubspace_traceDualOne_of_finrank_subspaceMul_eq_sub_one`,
    `exists_eq_leftMulSubspace_traceDualOne_of_finrank_subspaceMul_eq_sub_one_of_isSeparable`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_19026

open Submodule
open scoped IntermediateField

/-! ### 1. Algebra of `subspaceMul` and the Stabilizer Intermediate Field -/

section SubspaceMulAPI

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `subspaceMul` is commutative. -/
theorem subspaceMul_comm (U₁ U₂ : Submodule F E) : subspaceMul U₁ U₂ = subspaceMul U₂ U₁ := by
  apply le_antisymm <;> rw [Submodule.subspaceMul_le] <;> intro a ha b hb
  · rw [mul_comm]; exact mul_mem_subspaceMul hb ha
  · rw [mul_comm]; exact mul_mem_subspaceMul hb ha

/-- Multiplying on the left by `⟨1⟩_F` acts as the identity on subspaces. -/
@[simp]
theorem subspaceMul_span_one_left (U₂ : Submodule F E) :
    subspaceMul (Submodule.span F {(1 : E)}) U₂ = U₂ := by
  have hrange : ({(1 : E)} : Set E) = Set.range (fun _ : Unit ↦ (1 : E)) := by
    ext x
    simp
  rw [hrange, subspaceMul_span_range]
  simp

/-- Left scalar multiplication factors out of the first argument of `subspaceMul`. -/
theorem subspaceMul_leftMulSubspace_left (c : E) (U₁ U₂ : Submodule F E) :
    subspaceMul (leftMulSubspace c U₁) U₂ = leftMulSubspace c (subspaceMul U₁ U₂) := by
  apply le_antisymm
  · rw [Submodule.subspaceMul_le]
    intro x hx a₂ ha₂
    rw [mem_leftMulSubspace_iff] at hx
    obtain ⟨a₁, ha₁, rfl⟩ := hx
    rw [mul_assoc]
    exact mem_leftMulSubspace_iff.mpr ⟨a₁ * a₂, mul_mem_subspaceMul ha₁ ha₂, rfl⟩
  · rw [leftMulSubspace_def, Submodule.map_le_iff_le_comap, Submodule.subspaceMul_le]
    intro a₁ ha₁ a₂ ha₂
    change c * (a₁ * a₂) ∈ subspaceMul (leftMulSubspace c U₁) U₂
    rw [← mul_assoc]
    exact mul_mem_subspaceMul (mem_leftMulSubspace_iff.mpr ⟨a₁, ha₁, rfl⟩) ha₂

/-- Left scalar multiplication factors out of the second argument of `subspaceMul`. -/
theorem subspaceMul_leftMulSubspace_right (c : E) (U₁ U₂ : Submodule F E) :
    subspaceMul U₁ (leftMulSubspace c U₂) = leftMulSubspace c (subspaceMul U₁ U₂) := by
  rw [subspaceMul_comm, subspaceMul_leftMulSubspace_left, subspaceMul_comm]

/-- If `1 ∈ U₂`, then `U₁ ≤ subspaceMul U₁ U₂`. -/
theorem le_subspaceMul_of_one_mem_right {U₁ U₂ : Submodule F E} (h : (1 : E) ∈ U₂) :
    U₁ ≤ subspaceMul U₁ U₂ := by
  intro u hu
  simpa only [mul_one] using mul_mem_subspaceMul hu h

variable (F)

/-- In a finite extension `E / F`, the multiplicative stabilizer `subspaceStabSubalgebra F U` of
an `F`-subspace `U ≤ E` is closed under inverses and hence forms an intermediate field. -/
def subspaceStabIntermediateField [FiniteDimensional F E] (U : Submodule F E) :
    IntermediateField F E where
  toSubalgebra := subspaceStabSubalgebra F U
  inv_mem' c hc := by
    by_cases hc0 : c = 0
    · subst hc0
      simp
    · rw [Subalgebra.mem_carrier, mem_subspaceStabSubalgebra_iff] at hc ⊢
      have hle : leftMulSubspace c U ≤ U := by
        intro x hx
        rw [mem_leftMulSubspace_iff] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        exact hc u hu
      have heq : leftMulSubspace c U = U :=
        Submodule.eq_of_le_of_finrank_eq hle (finrank_leftMulSubspace hc0 U)
      have hinv : leftMulSubspace c⁻¹ U = U := by
        conv_lhs => rw [← heq]
        exact leftMulSubspace_inv_leftMulSubspace hc0 U
      intro u hu
      have hmem : c⁻¹ * u ∈ leftMulSubspace c⁻¹ U := mem_leftMulSubspace_iff.mpr ⟨u, hu, rfl⟩
      rwa [hinv] at hmem

/-- The underlying subalgebra of `subspaceStabIntermediateField F U` is
`subspaceStabSubalgebra F U`. -/
theorem subspaceStabIntermediateField_toSubalgebra [FiniteDimensional F E] (U : Submodule F E) :
    (subspaceStabIntermediateField F U).toSubalgebra = subspaceStabSubalgebra F U := by
  rw [subspaceStabIntermediateField]

/-- Membership characterization for `subspaceStabIntermediateField`. -/
@[simp, grind =]
theorem mem_subspaceStabIntermediateField_iff [FiniteDimensional F E] {U : Submodule F E}
    {c : E} :
    c ∈ subspaceStabIntermediateField F U ↔ ∀ u ∈ U, c * u ∈ U := by
  rw [← IntermediateField.mem_toSubalgebra, subspaceStabIntermediateField_toSubalgebra,
    mem_subspaceStabSubalgebra_iff]

end SubspaceMulAPI

/-! ### 2. Linear `e`-Transform and Linear Cauchy–Davenport (`teo:bachocserrazemor`) -/

section LinearCauchyDavenport

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Left multiplication by nonzero `e` identifies `B ⊓ e⁻¹ A` with `e B ⊓ A`. -/
theorem leftMulSubspace_inf_leftMulSubspace_inv {e : E} (he : e ≠ 0) (A B : Submodule F E) :
    leftMulSubspace e (B ⊓ leftMulSubspace e⁻¹ A) = leftMulSubspace e B ⊓ A := by
  rw [leftMulSubspace_inf he, leftMulSubspace_leftMulSubspace_inv he]

/-- The linear `e`-transform `(A, B) ↦ (A + e B, B ∩ e⁻¹ A)` preserves the sum of dimensions. -/
theorem finrank_eTransform_add [FiniteDimensional F E] {e : E} (he : e ≠ 0)
    (A B : Submodule F E) :
    Module.finrank F ↥(A ⊔ leftMulSubspace e B) +
      Module.finrank F ↥(B ⊓ leftMulSubspace e⁻¹ A) =
      Module.finrank F A + Module.finrank F B := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A (leftMulSubspace e B)
  rw [finrank_leftMulSubspace he, inf_comm, ← leftMulSubspace_inf_leftMulSubspace_inv he,
    finrank_leftMulSubspace he] at hgrass
  exact hgrass

/-- The linear `e`-transform shrinks the subspace product: `(A + e B)(B ∩ e⁻¹ A) ≤ A B`. -/
theorem subspaceMul_eTransform_le {e : E} (he : e ≠ 0) (A B : Submodule F E) :
    subspaceMul (A ⊔ leftMulSubspace e B) (B ⊓ leftMulSubspace e⁻¹ A) ≤ subspaceMul A B := by
  rw [Submodule.subspaceMul_le]
  intro x hx y hy
  rw [Submodule.mem_sup] at hx
  obtain ⟨a, ha, z, hz, rfl⟩ := hx
  rw [mem_leftMulSubspace_iff] at hz
  obtain ⟨b, hb, rfl⟩ := hz
  rw [Submodule.mem_inf] at hy
  obtain ⟨hyB, hyA⟩ := hy
  rw [mem_leftMulSubspace_iff] at hyA
  obtain ⟨a', ha', hy_eq⟩ := hyA
  rw [add_mul]
  refine add_mem (mul_mem_subspaceMul ha hyB) ?_
  have hmul : e * b * y = a' * b := by
    rw [← hy_eq]
    calc
      e * b * (e⁻¹ * a') = (e * e⁻¹) * (a' * b) := by ring
      _ = a' * b := by rw [mul_inv_cancel₀ he, one_mul]
  rw [hmul]
  exact mul_mem_subspaceMul ha' hb

private lemma exists_ne_zero_of_one_le_finrank {U : Submodule F E}
    (hU : 1 ≤ Module.finrank F U) : ∃ x ∈ U, x ≠ 0 := by
  have hne : U ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hU
    omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private lemma finrank_subspaceMul_ge_add_sub_one_aux [FiniteDimensional F E]
    (hm : (Module.finrank F E).Prime) :
    ∀ d : ℕ, ∀ U₁ U₂ : Submodule F E,
      Module.finrank F U₂ = d →
      1 ≤ Module.finrank F U₁ →
      1 ≤ Module.finrank F U₂ →
      Module.finrank F (subspaceMul U₁ U₂) ≤ Module.finrank F E - 1 →
      Module.finrank F U₁ + Module.finrank F U₂ - 1 ≤ Module.finrank F (subspaceMul U₁ U₂) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U₁ U₂ hd hU₁ hU₂ hprod
    obtain ⟨a₀, ha₀U, ha₀⟩ := exists_ne_zero_of_one_le_finrank hU₁
    obtain ⟨b₀, hb₀U, hb₀⟩ := exists_ne_zero_of_one_le_finrank hU₂
    let A : Submodule F E := leftMulSubspace a₀⁻¹ U₁
    let B : Submodule F E := leftMulSubspace b₀⁻¹ U₂
    have h1A : (1 : E) ∈ A := mem_leftMulSubspace_iff.mpr ⟨a₀, ha₀U, inv_mul_cancel₀ ha₀⟩
    have h1B : (1 : E) ∈ B := mem_leftMulSubspace_iff.mpr ⟨b₀, hb₀U, inv_mul_cancel₀ hb₀⟩
    have hA_dim : Module.finrank F A = Module.finrank F U₁ :=
      finrank_leftMulSubspace (inv_ne_zero ha₀) U₁
    have hB_dim : Module.finrank F B = Module.finrank F U₂ :=
      finrank_leftMulSubspace (inv_ne_zero hb₀) U₂
    have hAB_dim : Module.finrank F (subspaceMul A B) = Module.finrank F (subspaceMul U₁ U₂) := by
      dsimp only [A, B]
      rw [subspaceMul_leftMulSubspace_left, subspaceMul_leftMulSubspace_right,
        finrank_leftMulSubspace (inv_ne_zero ha₀), finrank_leftMulSubspace (inv_ne_zero hb₀)]
    rw [← hA_dim, ← hB_dim, ← hAB_dim]
    rw [← hAB_dim] at hprod
    by_cases hstab : B ≤ (subspaceStabIntermediateField F A).toSubmodule
    · let K := subspaceStabIntermediateField F A
      have hdvd : Module.finrank F K ∣ Module.finrank F E :=
        ⟨Module.finrank K E, (Module.finrank_mul_finrank F K E).symm⟩
      rcases hm.eq_one_or_self_of_dvd _ hdvd with hK1 | hKm
      · have hBle : Module.finrank F B ≤ 1 := by
          have h := Submodule.finrank_mono hstab
          change Module.finrank F B ≤ Module.finrank F K at h
          omega
        have hAle : Module.finrank F A ≤ Module.finrank F (subspaceMul A B) :=
          Submodule.finrank_mono (le_subspaceMul_of_one_mem_right h1B)
        omega
      · exfalso
        have hKtop : K.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hKm
        have hAtop : A = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hxK : x ∈ K := by
            change x ∈ K.toSubmodule
            rw [hKtop]
            exact Submodule.mem_top
          have hx1 := ((mem_subspaceStabIntermediateField_iff F).mp hxK) 1 h1A
          simpa using hx1
        have hABtop : subspaceMul A B = ⊤ :=
          top_unique (hAtop ▸ le_subspaceMul_of_one_mem_right h1B)
        rw [hABtop, finrank_top] at hprod
        have hm2 : 2 ≤ Module.finrank F E := hm.two_le
        omega
    · rw [IsConcreteLE.not_le_iff_exists] at hstab
      obtain ⟨b, hbB, hbnot⟩ := hstab
      change b ∉ subspaceStabIntermediateField F A at hbnot
      rw [mem_subspaceStabIntermediateField_iff] at hbnot
      push Not at hbnot
      obtain ⟨e, heA, hbenot⟩ := hbnot
      have he0 : e ≠ 0 := by
        rintro rfl
        exact hbenot (by simp)
      let A' : Submodule F E := A ⊔ leftMulSubspace e B
      let B' : Submodule F E := B ⊓ leftMulSubspace e⁻¹ A
      have h1B' : (1 : E) ∈ B' := by
        refine ⟨h1B, mem_leftMulSubspace_iff.mpr ⟨e, heA, inv_mul_cancel₀ he0⟩⟩
      have hB'_pos : 1 ≤ Module.finrank F B' := by
        by_contra h0
        have hbot : B' = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        rw [hbot, Submodule.mem_bot] at h1B'
        exact one_ne_zero h1B'
      have hA'_pos : 1 ≤ Module.finrank F A' :=
        le_trans (hA_dim.symm ▸ hU₁) (Submodule.finrank_mono le_sup_left)
      have hB'_lt_B : B' < B := by
        refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
        have hbB' : b ∈ B' := heq.symm ▸ hbB
        rw [Submodule.mem_inf] at hbB'
        obtain ⟨_, hbA⟩ := hbB'
        rw [mem_leftMulSubspace_iff] at hbA
        obtain ⟨a, haA, hba⟩ := hbA
        have hbe : b * e = a := by
          rw [← hba]
          calc
            e⁻¹ * a * e = (e⁻¹ * e) * a := by ring
            _ = a := by rw [inv_mul_cancel₀ he0, one_mul]
        exact hbenot (hbe.symm ▸ haA)
      have hB'_lt : Module.finrank F B' < d := by
        rw [← hd, ← hB_dim]
        exact Submodule.finrank_lt_finrank_of_lt hB'_lt_B
      have hprod' : Module.finrank F (subspaceMul A' B') ≤ Module.finrank F (subspaceMul A B) :=
        Submodule.finrank_mono (subspaceMul_eTransform_le he0 A B)
      have hsum : Module.finrank F A' + Module.finrank F B' =
          Module.finrank F A + Module.finrank F B := finrank_eTransform_add he0 A B
      have hih := ih (Module.finrank F B') hB'_lt A' B' rfl hA'_pos hB'_pos (le_trans hprod' hprod)
      omega

/-- **Theorem 2.5 (`teo:bachocserrazemor`) — Linear Cauchy–Davenport inequality**: in a
prime-degree field extension `E / F` (in particular `𝔽_{q^m} / 𝔽_q` with `m` prime), any two
nonzero `F`-subspaces `U₁, U₂ ≤ E` with `dim_F(U₁ U₂) ≤ [E : F] - 1` satisfy
`dim_F U₁ + dim_F U₂ - 1 ≤ dim_F(U₁ U₂)`. -/
theorem finrank_subspaceMul_ge_add_sub_one [FiniteDimensional F E]
    (hm : (Module.finrank F E).Prime) {U₁ U₂ : Submodule F E}
    (hU₁ : 1 ≤ Module.finrank F U₁) (hU₂ : 1 ≤ Module.finrank F U₂)
    (hprod : Module.finrank F (subspaceMul U₁ U₂) ≤ Module.finrank F E - 1) :
    Module.finrank F U₁ + Module.finrank F U₂ - 1 ≤ Module.finrank F (subspaceMul U₁ U₂) :=
  finrank_subspaceMul_ge_add_sub_one_aux hm (Module.finrank F U₂) U₁ U₂ rfl hU₁ hU₂ hprod

end LinearCauchyDavenport

/-! ### 3. Hyperplane Products (`lem:gencriticalm-1`) -/

section HyperplaneProducts

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Every `([E : F] - 1)`-dimensional `F`-subspace `W ≤ E` is the kernel of `x ↦ Tr_{E/F}(b * x)`
for some nonzero `b : E`. -/
theorem exists_ker_trace_mul_of_finrank_eq_sub_one [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {W : Submodule F E}
    (hW : Module.finrank F W = Module.finrank F E - 1) :
    ∃ b : E, b ≠ 0 ∧ W = LinearMap.ker ((Algebra.trace F E).comp (LinearMap.mulLeft F b)) := by
  have hcodim := finrank_traceDualOne_add_finrank htr W
  have hm_pos : 0 < Module.finrank F E := Module.finrank_pos
  have hdual1 : 1 ≤ Module.finrank F (traceDualOne F W) := by omega
  obtain ⟨b, hbW, hb0⟩ := exists_ne_zero_of_one_le_finrank hdual1
  refine ⟨b, hb0, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_comm b x]
    exact ((mem_traceDualOne_iff F).mp hbW) x hx
  · have hker_eq : LinearMap.ker ((Algebra.trace F E).comp (LinearMap.mulLeft F b)) =
        traceDualOne F (Submodule.span F {b}) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, mem_traceDualOne_iff]
      constructor
      · intro hbx a ha
        rw [Submodule.mem_span_singleton] at ha
        obtain ⟨r, rfl⟩ := ha
        rw [smul_mul_assoc, map_smul, hbx, smul_zero]
      · intro hx
        exact hx b (Submodule.subset_span (Set.mem_singleton b))
    have hspan_codim := finrank_traceDualOne_add_finrank htr (Submodule.span F {b})
    rw [finrank_span_singleton hb0] at hspan_codim
    rw [hker_eq]
    omega

/-- **Lemma 2.7 (`lem:gencriticalm-1`)**: if `Algebra.trace F E ≠ 0`,
`dim_F U₂ = [E : F] - dim_F U₁`, and `dim_F(U₁ U₂) = [E : F] - 1`, then `U₂ = c U₁^{⊥*}` for
some `c ≠ 0`. -/
theorem exists_eq_leftMulSubspace_traceDualOne_of_finrank_subspaceMul_eq_sub_one
    [FiniteDimensional F E] (htr : Algebra.trace F E ≠ 0) {U₁ U₂ : Submodule F E}
    (hU₂ : Module.finrank F U₂ = Module.finrank F E - Module.finrank F U₁)
    (hprod : Module.finrank F (subspaceMul U₁ U₂) = Module.finrank F E - 1) :
    ∃ c : E, c ≠ 0 ∧ U₂ = leftMulSubspace c (traceDualOne F U₁) := by
  obtain ⟨b, hb0, hker⟩ := exists_ker_trace_mul_of_finrank_eq_sub_one htr hprod
  have hle : leftMulSubspace b U₂ ≤ traceDualOne F U₁ := by
    intro x hx
    rw [mem_leftMulSubspace_iff] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rw [mem_traceDualOne_iff]
    intro u hu
    have huw : u * w ∈ subspaceMul U₁ U₂ := mul_mem_subspaceMul hu hw
    rw [hker, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply] at huw
    have hmul : u * (b * w) = b * (u * w) := by ring
    rwa [hmul]
  have hdim : Module.finrank F (leftMulSubspace b U₂) = Module.finrank F (traceDualOne F U₁) := by
    rw [finrank_leftMulSubspace hb0]
    have hcodim := finrank_traceDualOne_add_finrank htr U₁
    omega
  have heq : leftMulSubspace b U₂ = traceDualOne F U₁ := Submodule.eq_of_le_of_finrank_eq hle hdim
  refine ⟨b⁻¹, inv_ne_zero hb0, ?_⟩
  rw [← heq, leftMulSubspace_inv_leftMulSubspace hb0]

/-- **Lemma 2.7 (`lem:gencriticalm-1`) — separable / finite-field specialization**: in a finite
separable extension `E / F` (in particular any finite-field extension `𝔽_{q^m} / 𝔽_q`), if
`dim_F U₂ = [E : F] - dim_F U₁` and `dim_F(U₁ U₂) = [E : F] - 1`, then `U₂ = c U₁^{⊥*}` for
some `c ≠ 0`. -/
theorem exists_eq_leftMulSubspace_traceDualOne_of_finrank_subspaceMul_eq_sub_one_of_isSeparable
    [FiniteDimensional F E] [Algebra.IsSeparable F E] {U₁ U₂ : Submodule F E}
    (hU₂ : Module.finrank F U₂ = Module.finrank F E - Module.finrank F U₁)
    (hprod : Module.finrank F (subspaceMul U₁ U₂) = Module.finrank F E - 1) :
    ∃ c : E, c ≠ 0 ∧ U₂ = leftMulSubspace c (traceDualOne F U₁) :=
  exists_eq_leftMulSubspace_traceDualOne_of_finrank_subspaceMul_eq_sub_one
    trace_ne_zero_of_isSeparable hU₂ hprod

end HyperplaneProducts

/-! ### 4. Critical Pairs with a Geometric Progression (`teo:bachocserrazemorclass` Part 2) -/

section CriticalPairGeomProg

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- For `1 ≤ k`, `⟨1, lam, ..., lam^k⟩_F = ⟨1, ..., lam^{k-1}⟩_F ⊔ lam · ⟨1, ..., lam^{k-1}⟩_F`. -/
theorem geomProgSubspace_succ_eq_sup (lam : E) {k : ℕ} (hk : 1 ≤ k) :
    geomProgSubspace F lam (k + 1) =
      geomProgSubspace F lam k ⊔ leftMulSubspace lam (geomProgSubspace F lam k) := by
  apply le_antisymm
  · rw [geomProgSubspace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change geomProgVec lam (k + 1) i ∈
      geomProgSubspace F lam k ⊔ leftMulSubspace lam (geomProgSubspace F lam k)
    rw [geomProgVec_apply]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · rw [hi0]
      exact Submodule.mem_sup_left (pow_mem_geomProgSubspace lam (by omega))
    · have hj : (i : ℕ) - 1 < k := by omega
      have hpow : lam ^ (i : ℕ) = lam * lam ^ ((i : ℕ) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hipos]
      rw [hpow]
      exact Submodule.mem_sup_right
        (mem_leftMulSubspace_iff.mpr ⟨lam ^ ((i : ℕ) - 1), pow_mem_geomProgSubspace lam hj, rfl⟩)
  · refine sup_le (geomProgSubspace_mono lam (Nat.le_succ k)) ?_
    rw [leftMulSubspace_def, Submodule.map_le_iff_le_comap, geomProgSubspace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change lam * geomProgVec lam k i ∈ geomProgSubspace F lam (k + 1)
    rw [geomProgVec_apply, ← pow_succ']
    exact pow_mem_geomProgSubspace lam (by omega)

/-- If `F⟮lam⟯ = ⊤` and `W` is a nonzero proper `F`-subspace of `E`, then
`dim_F (W ⊔ lam W) ≥ dim_F W + 1`. -/
theorem finrank_sup_leftMulSubspace_ge_add_one [FiniteDimensional F E] {lam : E}
    (hlam : F⟮lam⟯ = ⊤) {W : Submodule F E} (hWpos : 1 ≤ Module.finrank F W)
    (hWlt : Module.finrank F W < Module.finrank F E) :
    Module.finrank F W + 1 ≤ Module.finrank F ↥(W ⊔ leftMulSubspace lam W) := by
  have hle : Module.finrank F W ≤ Module.finrank F ↥(W ⊔ leftMulSubspace lam W) :=
    Submodule.finrank_mono le_sup_left
  by_contra hnot
  have heq_dim : Module.finrank F W = Module.finrank F ↥(W ⊔ leftMulSubspace lam W) := by omega
  have heq : W = W ⊔ leftMulSubspace lam W :=
    Submodule.eq_of_le_of_finrank_eq le_sup_left heq_dim
  have hlamW : leftMulSubspace lam W ≤ W := by
    conv_rhs => rw [heq]
    exact le_sup_right
  have hlam_stab : lam ∈ subspaceStabIntermediateField F W := by
    rw [mem_subspaceStabIntermediateField_iff]
    intro w hw
    exact hlamW (mem_leftMulSubspace_iff.mpr ⟨w, hw, rfl⟩)
  have htop_le : (⊤ : IntermediateField F E) ≤ subspaceStabIntermediateField F W := by
    rw [← hlam, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact hlam_stab
  obtain ⟨w₀, hw₀W, hw₀⟩ := exists_ne_zero_of_one_le_finrank hWpos
  have hWtop : W = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y * w₀⁻¹ ∈ subspaceStabIntermediateField F W := htop_le trivial
    have hmem := ((mem_subspaceStabIntermediateField_iff F).mp hy) w₀ hw₀W
    rwa [mul_assoc, inv_mul_cancel₀ hw₀, mul_one] at hmem
  rw [hWtop, finrank_top] at hWlt
  omega

private lemma exists_eq_geomProg_of_finrank_sup_aux [FiniteDimensional F E] {lam : E}
    (hlam : F⟮lam⟯ = ⊤) :
    ∀ s : ℕ, ∀ W : Submodule F E,
      Module.finrank F W = s →
      1 ≤ s →
      s < Module.finrank F E →
      Module.finrank F ↥(W ⊔ leftMulSubspace lam W) = s + 1 →
      ∃ c : E, c ≠ 0 ∧ W = leftMulSubspace c (geomProgSubspace F lam s) := by
  intro s
  induction s with
  | zero =>
    intro _ _ h1
    omega
  | succ s' ih =>
    intro W hWs _ hslt hsup
    rcases Nat.eq_zero_or_pos s' with rfl | hs'pos
    · obtain ⟨c, hcW, hc0⟩ := exists_ne_zero_of_one_le_finrank (by omega : 1 ≤ Module.finrank F W)
      refine ⟨c, hc0, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
      · intro x hx
        rw [mem_leftMulSubspace_iff] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        rw [geomProgSubspace_one, Submodule.mem_span_singleton] at hu
        obtain ⟨r, rfl⟩ := hu
        rw [mul_smul_comm, mul_one]
        exact W.smul_mem r hcW
      · rw [finrank_leftMulSubspace hc0, geomProgSubspace_one,
          finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0), hWs]
    · have hlam0 : lam ≠ 0 := by
        rintro rfl
        have h1 : Module.finrank F (⊤ : IntermediateField F E) = 1 := by
          rw [← hlam, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (0 : E)),
            minpoly.zero]
          simp [Polynomial.natDegree_X]
        rw [IntermediateField.finrank_top'] at h1
        omega
      let V : Submodule F E := W ⊓ leftMulSubspace lam⁻¹ W
      have hlamV : leftMulSubspace lam V = leftMulSubspace lam W ⊓ W :=
        leftMulSubspace_inf_leftMulSubspace_inv hlam0 W W
      have hV_dim : Module.finrank F V = s' := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W (leftMulSubspace lam W)
        rw [finrank_leftMulSubspace hlam0, inf_comm, ← hlamV, finrank_leftMulSubspace hlam0,
          hWs, hsup] at hgrass
        omega
      have hVsup_le : V ⊔ leftMulSubspace lam V ≤ W :=
        sup_le inf_le_left (hlamV ▸ inf_le_right)
      have hVsup_ge : s' + 1 ≤ Module.finrank F ↥(V ⊔ leftMulSubspace lam V) := by
        have hVpos : 1 ≤ Module.finrank F V := by omega
        have hVlt : Module.finrank F V < Module.finrank F E := by omega
        have h := finrank_sup_leftMulSubspace_ge_add_one hlam hVpos hVlt
        omega
      have hVsup_le_dim : Module.finrank F ↥(V ⊔ leftMulSubspace lam V) ≤ s' + 1 := by
        have h := Submodule.finrank_mono hVsup_le
        omega
      have hVsup_dim : Module.finrank F ↥(V ⊔ leftMulSubspace lam V) = s' + 1 := by omega
      have hVsup_eq : V ⊔ leftMulSubspace lam V = W :=
        Submodule.eq_of_le_of_finrank_eq hVsup_le (by omega)
      obtain ⟨c, hc0, hVc⟩ := ih V hV_dim hs'pos (by omega) hVsup_dim
      refine ⟨c, hc0, ?_⟩
      rw [← hVsup_eq, hVc, ← leftMulSubspace_mul, mul_comm lam c, leftMulSubspace_mul,
        ← leftMulSubspace_sup, ← geomProgSubspace_succ_eq_sup lam hs'pos]

/-- **Bachoc–Serra–Zémor Lemma 5 (core step)**: if `F⟮lam⟯ = ⊤` and a nonzero proper `F`-subspace
`W ≤ E` satisfies `dim_F (W ⊔ lam W) = dim_F W + 1`, then
`W = c ⟨1, lam, ..., lam^{dim_F W - 1}⟩_F` for some `c ≠ 0`. -/
theorem exists_eq_leftMulSubspace_geomProgSubspace_of_finrank_sup_leftMul_eq
    [FiniteDimensional F E] {lam : E} (hlam : F⟮lam⟯ = ⊤) {W : Submodule F E}
    (hWpos : 1 ≤ Module.finrank F W) (hWlt : Module.finrank F W < Module.finrank F E)
    (hsup : Module.finrank F ↥(W ⊔ leftMulSubspace lam W) = Module.finrank F W + 1) :
    ∃ c : E, c ≠ 0 ∧ W = leftMulSubspace c (geomProgSubspace F lam (Module.finrank F W)) :=
  exists_eq_geomProg_of_finrank_sup_aux hlam (Module.finrank F W) W rfl hWpos hWlt hsup

/-- **Theorem 2.6 Part 2 (`teo:bachocserrazemorclass`, Lemma 5 of Bachoc–Serra–Zémor 2017)**:
in a prime-degree field extension `E / F`, suppose `2 ≤ dim_F U₁`,
`dim_F(U₁ U₂) ≤ [E : F] - 1`, `U₁ = c₁ ⟨1, lam, ..., lam^{dim_F U₁ - 1}⟩_F`, and
`dim_F(U₁ U₂) = dim_F U₁ + dim_F U₂ - 1`. Then `U₂ = c₂ ⟨1, lam, ..., lam^{dim_F U₂ - 1}⟩_F` for
some `c₂ ≠ 0`. -/
theorem exists_eq_leftMulSubspace_geomProgSubspace_of_critical_pair
    [FiniteDimensional F E] (hm : (Module.finrank F E).Prime)
    {U₁ U₂ : Submodule F E} {c₁ lam : E}
    (hU₁ : 2 ≤ Module.finrank F U₁)
    (hprod_le : Module.finrank F (subspaceMul U₁ U₂) ≤ Module.finrank F E - 1)
    (hU₁_eq : U₁ = leftMulSubspace c₁ (geomProgSubspace F lam (Module.finrank F U₁)))
    (hcrit : Module.finrank F (subspaceMul U₁ U₂) = Module.finrank F U₁ + Module.finrank F U₂ - 1) :
    ∃ c₂ : E, c₂ ≠ 0 ∧ U₂ = leftMulSubspace c₂ (geomProgSubspace F lam (Module.finrank F U₂)) := by
  have hc₁ : c₁ ≠ 0 := by
    rintro rfl
    rw [leftMulSubspace_zero] at hU₁_eq
    rw [hU₁_eq, finrank_bot] at hU₁
    omega
  have hU₂_pos : 1 ≤ Module.finrank F U₂ := by
    by_contra h0
    have hbot : U₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rw [hbot, Submodule.subspaceMul_bot, finrank_bot] at hcrit
    omega
  have hlam_top : F⟮lam⟯ = ⊤ := by
    have hdvd : Module.finrank F F⟮lam⟯ ∣ Module.finrank F E :=
      ⟨Module.finrank F⟮lam⟯ E, (Module.finrank_mul_finrank F F⟮lam⟯ E).symm⟩
    rcases hm.eq_one_or_self_of_dvd _ hdvd with h1 | hm_eq
    · exfalso
      have hle1 : Module.finrank F (geomProgSubspace F lam (Module.finrank F U₁)) ≤ 1 := by
        have h := Submodule.finrank_mono
          (geomProgSubspace_le_adjoin (F := F) lam (Module.finrank F U₁))
        change Module.finrank F (geomProgSubspace F lam (Module.finrank F U₁)) ≤
          Module.finrank F F⟮lam⟯ at h
        omega
      have hU₁_dim : Module.finrank F U₁ =
          Module.finrank F (geomProgSubspace F lam (Module.finrank F U₁)) := by
        conv_lhs => rw [hU₁_eq]
        exact finrank_leftMulSubspace hc₁ _
      omega
    · apply IntermediateField.eq_of_le_of_finrank_le le_top
      rw [IntermediateField.finrank_top', hm_eq]
  set r := Module.finrank F U₁
  set s := Module.finrank F U₂
  let W : ℕ → Submodule F E := fun k ↦ subspaceMul (geomProgSubspace F lam k) U₂
  have hW1 : W 1 = U₂ := by
    simp [W, geomProgSubspace_one]
  have hWr_dim : Module.finrank F (W r) = r + s - 1 := by
    have hmul : subspaceMul U₁ U₂ = leftMulSubspace c₁ (W r) := by
      dsimp only [W]
      conv_lhs => rw [hU₁_eq]
      exact subspaceMul_leftMulSubspace_left c₁ _ U₂
    rw [hmul, finrank_leftMulSubspace hc₁] at hcrit
    exact hcrit
  have hWr_lt : Module.finrank F (W r) < Module.finrank F E := by
    have hmul : subspaceMul U₁ U₂ = leftMulSubspace c₁ (W r) := by
      dsimp only [W]
      conv_lhs => rw [hU₁_eq]
      exact subspaceMul_leftMulSubspace_left c₁ _ U₂
    rw [hmul, finrank_leftMulSubspace hc₁] at hprod_le
    have hm2 : 2 ≤ Module.finrank F E := hm.two_le
    omega
  have hW_step : ∀ k : ℕ, 1 ≤ k → W (k + 1) = W k ⊔ leftMulSubspace lam (W k) := by
    intro k hk
    dsimp only [W]
    rw [geomProgSubspace_succ_eq_sup lam hk, Submodule.sup_subspaceMul,
      subspaceMul_leftMulSubspace_left]
  have hW_grow :
      ∀ k : ℕ, 1 ≤ k → k < r → Module.finrank F (W k) + 1 ≤ Module.finrank F (W (k + 1)) := by
    intro k hk hkr
    have hpos : 1 ≤ Module.finrank F (W k) := by
      have hmono : W 1 ≤ W k := subspaceMul_mono (geomProgSubspace_mono lam hk) le_rfl
      have h := Submodule.finrank_mono hmono
      rw [hW1] at h
      omega
    have hlt : Module.finrank F (W k) < Module.finrank F E := by
      have hmono : W k ≤ W r := subspaceMul_mono (geomProgSubspace_mono lam (le_of_lt hkr)) le_rfl
      have h := Submodule.finrank_mono hmono
      omega
    rw [hW_step k hk]
    exact finrank_sup_leftMulSubspace_ge_add_one hlam_top hpos hlt
  have hW2_ge : s + 1 ≤ Module.finrank F (W 2) := by
    have h := hW_grow 1 le_rfl (by omega)
    rw [hW1] at h
    exact h
  have htele :
      ∀ j : ℕ, 2 + j ≤ r → Module.finrank F (W 2) + j ≤ Module.finrank F (W (2 + j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j' ihj =>
      intro hle
      have h1 := ihj (by omega)
      have h2 := hW_grow (2 + j') (by omega) (by omega)
      have heq : 2 + (j' + 1) = 2 + j' + 1 := by omega
      rw [heq]
      omega
  have hW2_le : Module.finrank F (W 2) + (r - 2) ≤ r + s - 1 := by
    have h := htele (r - 2) (by omega)
    have hadd : 2 + (r - 2) = r := by omega
    rw [hadd, hWr_dim] at h
    exact h
  have hW2_eq : Module.finrank F (W 2) = s + 1 := by omega
  have hU2_sup : Module.finrank F ↥(U₂ ⊔ leftMulSubspace lam U₂) = s + 1 := by
    rw [← hW1, ← hW_step 1 le_rfl]
    exact hW2_eq
  have hU2_lt : s < Module.finrank F E := by omega
  exact exists_eq_leftMulSubspace_geomProgSubspace_of_finrank_sup_leftMul_eq
    hlam_top hU₂_pos hU2_lt hU2_sup

end CriticalPairGeomProg

end Papers.arxiv_2406_19026
