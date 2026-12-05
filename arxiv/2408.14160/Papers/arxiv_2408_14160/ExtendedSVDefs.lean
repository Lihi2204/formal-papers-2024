module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarina Shermatova, "Transposed Poisson
   structures on the extended Schr\"odinger-Virasoro and the original deformative
   Schr\"odinger-Virasoro algebras", arXiv:2408.14160, https://arxiv.org/abs/2408.14160v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14160/README.md.
-/

public import PaperLib.Algebra.Virasoro.HalfDerivations
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2408_14160.ExtendedSVLie
public import Papers.arxiv_2408_14160.Preliminaries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subalgebras, Ideal Structure, Gradings, and Generation of $\hat{\mathfrak{so}}$

Formalizes the structural decompositions, gradings, and finite generation of the extended
Schrödinger-Virasoro Lie algebra `ExtendedSV K` ($\hat{\mathfrak{so}}$) over any commutative
`ℚ`-algebra `K`:

1. **Subalgebras and ideals (`main.tex:528-536`)**:
   * `ExtendedSV.heisenbergSubalgebra K` ($H$), `ExtendedSV.virSubalgebra K` ($\mathbf{Vir}$) with
     canonical isomorphism `ExtendedSV.virSubalgebraEquiv K : virSubalgebra K ≃ₗ⁅K⁆ Virasoro K`,
   * `ExtendedSV.hvSubalgebra K` / `TwistedHV K` ($\mathcal{HV}$) with generators, `ℤ`-grading
     `TwistedHV.hvGrading K`, finite generation `TwistedHV.lieSpan_hv_eq_top`, perfectness, and
     non-abelianity,
   * `ExtendedSV.twoStepIdeal K` ($\mathcal{S}$) as a `LieIdeal K (ExtendedSV K)` with 2-step
     nilpotency (`twoStepIdeal_lowerCentralSeries_two`), `ExtendedSV.hsSubalgebra K`
     ($\mathcal{H_S}$), and direct-sum splittings (`IsCompl`).
2. **Gradings and generation (`main.tex:543-553, 659-663`)**:
   * Scaled `ℤ`-grading `ExtendedSV.esvGrading K` (`2*n` for `L_n, M_n, N_n`, `2*n+1` for
     `Y_{n+1/2}`, `0` for `C_L, C_{LN}, C_N`) with `GradedLieAlgebra (esvGrading K)`,
   * `ZMod 2` parity coarsening `ExtendedSV.esvParityGrading K := parityGrading (esvGrading K)`,
   * 7-generator finite generation `ExtendedSV.lieSpan_esv_eq_top` and perfectness
     `ExtendedSV.derivedSeries_one_esv_eq_top`.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 2, lines 528–553,
  659–663).

## Formalization Notes

None for the subalgebra, ideal, and grading structures in this module.
-/

public section

namespace Papers.arxiv_2408_14160

open scoped DirectSum

namespace ExtendedSV

section Helpers

variable {K : Type*} [CommRing K]

private noncomputable def esvLof {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) (r : K) : ⨁ k : G, ℒ k :=
  DirectSum.lof K G (fun k ↦ ℒ k) g ⟨r • v, (ℒ g).smul_mem r hv⟩

private lemma esvLof_zero {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) :
    esvLof (K := K) ℒ g v hv 0 = 0 := by
  have hz : (⟨(0 : K) • v, (ℒ g).smul_mem 0 hv⟩ : ℒ g) = 0 := Subtype.ext (zero_smul K v)
  rw [esvLof, hz, map_zero]

private lemma esvLof_add {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) (r s : K) :
    esvLof (K := K) ℒ g v hv (r + s) =
      esvLof (K := K) ℒ g v hv r + esvLof (K := K) ℒ g v hv s := by
  dsimp only [esvLof]; rw [← map_add]; congr 1; exact Subtype.ext (add_smul r s v)

private lemma esvLof_mul {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) (r s : K) :
    esvLof (K := K) ℒ g v hv (r * s) = r • esvLof (K := K) ℒ g v hv s := by
  dsimp only [esvLof]; rw [← map_smul]; congr 1; exact Subtype.ext (mul_smul r s v)

private lemma esvLof_one {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) :
    esvLof (K := K) ℒ g v hv 1 = DirectSum.lof K G (fun k ↦ ℒ k) g ⟨v, hv⟩ := by
  dsimp only [esvLof]; congr 1; exact Subtype.ext (one_smul K v)

private lemma finsupp_sum_esvLof_add {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (deg : ℤ → G) (v : ℤ → L) (hv : ∀ n, v n ∈ ℒ (deg n))
    (f₁ f₂ : ℤ →₀ K) :
    (f₁ + f₂).sum (fun n r ↦ esvLof (K := K) ℒ (deg n) (v n) (hv n) r) =
      f₁.sum (fun n r ↦ esvLof (K := K) ℒ (deg n) (v n) (hv n) r) +
        f₂.sum (fun n r ↦ esvLof (K := K) ℒ (deg n) (v n) (hv n) r) :=
  Finsupp.sum_add_index' (fun n ↦ esvLof_zero ℒ (deg n) (v n) (hv n))
    (fun n r s ↦ esvLof_add ℒ (deg n) (v n) (hv n) r s)

private lemma finsupp_sum_esvLof_smul {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (deg : ℤ → G) (v : ℤ → L) (hv : ∀ n, v n ∈ ℒ (deg n))
    (r : K) (f : ℤ →₀ K) :
    (r • f).sum (fun n s ↦ esvLof (K := K) ℒ (deg n) (v n) (hv n) s) =
      r • f.sum (fun n s ↦ esvLof (K := K) ℒ (deg n) (v n) (hv n) s) := by
  rw [Finsupp.smul_sum]
  refine (Finsupp.sum_smul_index' (g := f)
    (fun n ↦ esvLof_zero ℒ (deg n) (v n) (hv n))).trans ?_
  refine Finsupp.sum_congr fun n _ ↦ ?_
  simpa only [smul_eq_mul] using esvLof_mul ℒ (deg n) (v n) (hv n) r (f n)

private lemma esv_coeAddMonoidHom_apply {G L : Type*} [AddCommGroup L] [Module K L]
    [DecidableEq G] (ℒ : G → Submodule K L) (y : ⨁ k : G, ℒ k) :
    DirectSum.coeAddMonoidHom ℒ y = DirectSum.coeLinearMap ℒ y := rfl

private lemma inv_rat_smul_int_smul {M : Type*} [Algebra ℚ K] [AddCommGroup M] [Module K M]
    {a : ℤ} (ha : a ≠ 0) (v : M) : algebraMap ℚ K ((a : ℚ)⁻¹) • ((a : K) • v) = v := by
  rw [smul_smul, ← map_intCast (algebraMap ℚ K) a, ← map_mul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr ha), map_one, one_smul]

private lemma inv_rat_smul_rat_smul {M : Type*} [Algebra ℚ K] [AddCommGroup M] [Module K M]
    {q : ℚ} (hq : q ≠ 0) (v : M) :
    algebraMap ℚ K (q⁻¹) • (algebraMap ℚ K q • v) = v := by
  rw [smul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul]

private lemma support_subset_prop {ι : Type*} {P : ι → Prop} {f : ι →₀ K}
    (hf : ∀ m, ¬P m → f m = 0) : ∀ m ∈ f.support, P m := fun m hm ↦
  by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hf m h)

private lemma eq_smul_single_of_ne_zero {f : ℤ →₀ K} {k : ℤ} (hf : ∀ m, m ≠ k → f m = 0) :
    f = f k • Finsupp.single k (1 : K) := Finsupp.ext fun m ↦ by
  by_cases hm : m = k
  · subst hm; simp
  · simp [hm, hf m hm, Finsupp.single_eq_of_ne]

end Helpers

/-! ### 1. Subalgebras $H$, $\mathbf{Vir}$, $\mathcal{HV}$, $\mathcal{S}$, and $\mathcal{H_S}$ -/

section SubalgebrasAndIdeal

variable (K : Type*) [CommRing K] [Algebra ℚ K]

private noncomputable def heisenbergSubmodule : Submodule K (ExtendedSV K) where
  carrier := {x | x.modeL = 0 ∧ x.modeM = 0 ∧ x.modeY = 0 ∧ x.centralL = 0 ∧ x.centralLN = 0}
  zero_mem' := ⟨by simp, by simp, by simp, by simp, by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
    by simp [hx.2.2.1, hy.2.2.1], by simp [hx.2.2.2.1, hy.2.2.2.1],
    by simp [hx.2.2.2.2, hy.2.2.2.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1],
    by simp [hx.2.2.2.1], by simp [hx.2.2.2.2]⟩

/-- The infinite-dimensional Heisenberg Lie subalgebra
`H = ⨁_{n ∈ ℤ} K N_n ⊕ K C_N` inside `ExtendedSV K` (`main.tex:529`). -/
noncomputable def heisenbergSubalgebra : LieSubalgebra K (ExtendedSV K) :=
  { heisenbergSubmodule K with
    lie_mem' := fun {x y} hx hy ↦ by
      have hx_eq : x = x.modeN.sum (fun n r ↦ r • esvN K n) + x.centralN • esvCN K := by
        conv_lhs => rw [eq_sum_generators x]
        rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]; simp [Finsupp.sum_zero_index]
      have hy_eq : y = y.modeN.sum (fun n r ↦ r • esvN K n) + y.centralN • esvCN K := by
        conv_lhs => rw [eq_sum_generators y]
        rw [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]; simp [Finsupp.sum_zero_index]
      let S := heisenbergSubmodule K
      change ⁅x, y⁆ ∈ S
      rw [hx_eq, hy_eq]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_esvCN_left, lie_esvCN_right, smul_zero,
        add_zero, Finsupp.sum, sum_lie, lie_sum, Finset.sum_const_zero]
      refine S.sum_mem fun n _ ↦ S.smul_mem _ (S.sum_mem fun m _ ↦ S.smul_mem _ ?_)
      change ⁅esvN K m, esvN K n⁆ ∈ S
      rw [lie_esvN_esvN]; split_ifs <;> exact ⟨by simp, by simp, by simp, by simp, by simp⟩ }

variable {K}

/-- Membership characterization for `ExtendedSV.heisenbergSubalgebra K`. -/
@[simp, grind =]
theorem mem_heisenbergSubalgebra_iff {x : ExtendedSV K} :
    x ∈ heisenbergSubalgebra K ↔
      x.modeL = 0 ∧ x.modeM = 0 ∧ x.modeY = 0 ∧ x.centralL = 0 ∧ x.centralLN = 0 := Iff.rfl

theorem esvN_mem_heisenberg (n : ℤ) : esvN K n ∈ heisenbergSubalgebra K := by simp
theorem esvCN_mem_heisenberg : esvCN K ∈ heisenbergSubalgebra K := by simp

variable (K)

private noncomputable def virSubmodule : Submodule K (ExtendedSV K) where
  carrier := {x | x.modeM = 0 ∧ x.modeN = 0 ∧ x.modeY = 0 ∧ x.centralLN = 0 ∧ x.centralN = 0}
  zero_mem' := ⟨by simp, by simp, by simp, by simp, by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
    by simp [hx.2.2.1, hy.2.2.1], by simp [hx.2.2.2.1, hy.2.2.2.1],
    by simp [hx.2.2.2.2, hy.2.2.2.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1],
    by simp [hx.2.2.2.1], by simp [hx.2.2.2.2]⟩

/-- The classical Virasoro Lie subalgebra `\mathbf{Vir} = ⨁_{n ∈ ℤ} K L_n ⊕ K C_L` inside
`ExtendedSV K` (`main.tex:529`). -/
noncomputable def virSubalgebra : LieSubalgebra K (ExtendedSV K) :=
  { virSubmodule K with
    lie_mem' := fun {x y} hx hy ↦ by
      have hx_eq : x = x.modeL.sum (fun n r ↦ r • esvL K n) + x.centralL • esvCL K := by
        conv_lhs => rw [eq_sum_generators x]
        rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]; simp [Finsupp.sum_zero_index]
      have hy_eq : y = y.modeL.sum (fun n r ↦ r • esvL K n) + y.centralL • esvCL K := by
        conv_lhs => rw [eq_sum_generators y]
        rw [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]; simp [Finsupp.sum_zero_index]
      let S := virSubmodule K
      change ⁅x, y⁆ ∈ S
      rw [hx_eq, hy_eq]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_esvCL_left, lie_esvCL_right, smul_zero,
        add_zero, Finsupp.sum, sum_lie, lie_sum, Finset.sum_const_zero]
      refine S.sum_mem fun n _ ↦ S.smul_mem _ (S.sum_mem fun m _ ↦ S.smul_mem _ ?_)
      change ⁅esvL K m, esvL K n⁆ ∈ S
      rw [lie_esvL_esvL]; split_ifs <;> exact ⟨by simp, by simp, by simp, by simp, by simp⟩ }

variable {K}

/-- Membership characterization for `ExtendedSV.virSubalgebra K`. -/
@[simp, grind =]
theorem mem_virSubalgebra_iff {x : ExtendedSV K} :
    x ∈ virSubalgebra K ↔
      x.modeM = 0 ∧ x.modeN = 0 ∧ x.modeY = 0 ∧ x.centralLN = 0 ∧ x.centralN = 0 := Iff.rfl

theorem esvL_mem_vir (n : ℤ) : esvL K n ∈ virSubalgebra K := by simp
theorem esvCL_mem_vir : esvCL K ∈ virSubalgebra K := by simp

variable (K)

private noncomputable def virFromLin : LieAlgebra.Virasoro K →ₗ[K] virSubalgebra K where
  toFun v := ⟨⟨v.mode, 0, 0, 0, v.central, 0, 0⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  map_add' _ _ := Subtype.ext <| ExtendedSV.ext rfl (by simp) (by simp) (by simp) rfl (by simp)
    (by simp)
  map_smul' _ _ := Subtype.ext <| ExtendedSV.ext rfl (by simp) (by simp) (by simp) rfl (by simp)
    (by simp)

private lemma virFromLin_d (m : ℤ) :
    (virFromLin K (LieAlgebra.Virasoro.d K m) : ExtendedSV K) = esvL K m := by
  apply ExtendedSV.ext <;> simp [virFromLin]

private lemma virFromLin_c :
    (virFromLin K (LieAlgebra.Virasoro.c K) : ExtendedSV K) = esvCL K := by
  apply ExtendedSV.ext <;> simp [virFromLin]

private noncomputable def virFromSubHom : LieAlgebra.Virasoro K →ₗ⁅K⁆ virSubalgebra K where
  toLinearMap := virFromLin K
  map_lie' {u v} := by
    let lhs (a : LieAlgebra.Virasoro K) : LieAlgebra.Virasoro K →ₗ[K] virSubalgebra K :=
      (virFromLin K).comp (LieAlgebra.ad K (LieAlgebra.Virasoro K) a)
    let rhs (a : LieAlgebra.Virasoro K) : LieAlgebra.Virasoro K →ₗ[K] virSubalgebra K :=
      (LieAlgebra.ad K (virSubalgebra K) (virFromLin K a)).comp (virFromLin K)
    suffices h : ∀ a : LieAlgebra.Virasoro K, lhs a = rhs a from LinearMap.congr_fun (h u) v
    have hc : ∀ a : LieAlgebra.Virasoro K,
        virFromLin K ⁅a, LieAlgebra.Virasoro.c K⁆ =
          ⁅virFromLin K a, virFromLin K (LieAlgebra.Virasoro.c K)⁆ := fun a ↦ by
      apply Subtype.ext
      rw [LieAlgebra.Virasoro.lie_c_right, map_zero, ZeroMemClass.coe_zero,
        LieSubalgebra.coe_bracket, virFromLin_c, lie_esvCL_right]
    intro a
    refine LieAlgebra.Virasoro.linearMap_ext_d_c (fun n ↦ ?_) (hc a)
    let lhs₂ : LieAlgebra.Virasoro K →ₗ[K] virSubalgebra K :=
      { toFun := fun b ↦ virFromLin K ⁅b, LieAlgebra.Virasoro.d K n⁆
        map_add' := fun _ _ ↦ by rw [add_lie, map_add]
        map_smul' := fun _ _ ↦ by rw [smul_lie, map_smul]; rfl }
    let rhs₂ : LieAlgebra.Virasoro K →ₗ[K] virSubalgebra K :=
      { toFun := fun b ↦ ⁅virFromLin K b, virFromLin K (LieAlgebra.Virasoro.d K n)⁆
        map_add' := fun _ _ ↦ by rw [map_add, add_lie]
        map_smul' := fun _ _ ↦ by rw [map_smul, smul_lie]; rfl }
    suffices h2 : lhs₂ = rhs₂ from LinearMap.congr_fun h2 a
    refine LieAlgebra.Virasoro.linearMap_ext_d_c (fun m ↦ ?_) (by
      apply Subtype.ext
      change (virFromLin K ⁅LieAlgebra.Virasoro.c K, LieAlgebra.Virasoro.d K n⁆).1 =
        ⁅(virFromLin K (LieAlgebra.Virasoro.c K)).1,
          (virFromLin K (LieAlgebra.Virasoro.d K n)).1⁆
      rw [LieAlgebra.Virasoro.lie_c_left, map_zero, ZeroMemClass.coe_zero, virFromLin_c,
        lie_esvCL_left])
    apply Subtype.ext
    change (virFromLin K ⁅LieAlgebra.Virasoro.d K m, LieAlgebra.Virasoro.d K n⁆).1 =
      ⁅(virFromLin K (LieAlgebra.Virasoro.d K m)).1, (virFromLin K (LieAlgebra.Virasoro.d K n)).1⁆
    rw [LieAlgebra.Virasoro.lie_d, ← Int.cast_smul_eq_zsmul K (n - m), map_add,
      AddMemClass.coe_add, map_smul, SetLike.val_smul, virFromLin_d, virFromLin_d, virFromLin_d,
      lie_esvL_esvL]
    split_ifs with h
    · rw [map_smul, SetLike.val_smul, virFromLin_c]; push_cast; rfl
    · rw [map_zero, ZeroMemClass.coe_zero, zero_smul, add_zero, add_zero]; push_cast; rfl

/-- Canonical Lie algebra isomorphism between `ExtendedSV.virSubalgebra K` ($\mathbf{Vir}$) and
`LieAlgebra.Virasoro K`, sending `esvL K n ↦ Virasoro.d K n` and `esvCL K ↦ Virasoro.c K`. -/
noncomputable def virSubalgebraEquiv : virSubalgebra K ≃ₗ⁅K⁆ LieAlgebra.Virasoro K :=
  (LieEquiv.ofBijective (virFromSubHom K) ⟨fun u v huv ↦ by
    have h := congrArg (fun x : virSubalgebra K ↦ (x : ExtendedSV K)) huv
    dsimp only [virFromSubHom, virFromLin, LieHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h
    exact LieAlgebra.Virasoro.ext (congrArg ExtendedSV.modeL h) (congrArg ExtendedSV.centralL h),
    fun ⟨x, hx⟩ ↦ by
    refine ⟨⟨x.modeL, x.centralL⟩, Subtype.ext ?_⟩
    dsimp only [virFromSubHom, virFromLin, LieHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    exact ExtendedSV.ext rfl hx.1.symm hx.2.1.symm hx.2.2.1.symm rfl hx.2.2.2.1.symm
      hx.2.2.2.2.symm⟩).symm

@[simp, grind =] theorem virSubalgebraEquiv_esvL (n : ℤ) :
    virSubalgebraEquiv K ⟨esvL K n, esvL_mem_vir n⟩ = LieAlgebra.Virasoro.d K n := by
  apply (virSubalgebraEquiv K).symm.injective
  change (virSubalgebraEquiv K).symm ((virSubalgebraEquiv K) _) = (virSubalgebraEquiv K).symm _
  rw [LieEquiv.symm_apply_apply]; exact Subtype.ext (virFromLin_d K n).symm

@[simp, grind =] theorem virSubalgebraEquiv_esvCL :
    virSubalgebraEquiv K ⟨esvCL K, esvCL_mem_vir⟩ = LieAlgebra.Virasoro.c K := by
  apply (virSubalgebraEquiv K).symm.injective
  change (virSubalgebraEquiv K).symm ((virSubalgebraEquiv K) _) = (virSubalgebraEquiv K).symm _
  rw [LieEquiv.symm_apply_apply]; exact Subtype.ext (virFromLin_c K).symm

private noncomputable def hvSubmodule : Submodule K (ExtendedSV K) where
  carrier := {x | x.modeM = 0 ∧ x.modeY = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩

/-- The twisted Heisenberg-Virasoro subalgebra
`\mathcal{HV} = H ⊕ \mathbf{Vir} ⊕ K C_{LN}` inside `ExtendedSV K` (`main.tex:529`). -/
noncomputable def hvSubalgebra : LieSubalgebra K (ExtendedSV K) :=
  { hvSubmodule K with
    lie_mem' := fun {x y} hx hy ↦ by
      have hx_eq : x = x.modeL.sum (fun n r ↦ r • esvL K n) +
          x.modeN.sum (fun n r ↦ r • esvN K n) +
          x.centralL • esvCL K + x.centralLN • esvCLN K + x.centralN • esvCN K := by
        conv_lhs => rw [eq_sum_generators x]
        rw [hx.1, hx.2, Finsupp.sum_zero_index, Finsupp.sum_zero_index]; abel
      have hy_eq : y = y.modeL.sum (fun n r ↦ r • esvL K n) +
          y.modeN.sum (fun n r ↦ r • esvN K n) +
          y.centralL • esvCL K + y.centralLN • esvCLN K + y.centralN • esvCN K := by
        conv_lhs => rw [eq_sum_generators y]
        rw [hy.1, hy.2, Finsupp.sum_zero_index, Finsupp.sum_zero_index]; abel
      let S := hvSubmodule K
      have h_left_L : ∀ m : ℤ, ⁅esvL K m, y⁆ ∈ S := fun m ↦ by
        rw [hy_eq]
        simp only [lie_add, lie_smul, lie_esvCL_right, lie_esvCLN_right, lie_esvCN_right,
          smul_zero, add_zero, Finsupp.sum, lie_sum]
        refine S.add_mem
          (S.sum_mem fun n _ ↦ S.smul_mem _ (by
            change ⁅esvL K m, esvL K n⁆ ∈ S
            rw [lie_esvL_esvL]; split_ifs <;> exact ⟨by simp, by simp⟩))
          (S.sum_mem fun n _ ↦ S.smul_mem _ (by
            change ⁅esvL K m, esvN K n⁆ ∈ S
            rw [lie_esvL_esvN]; split_ifs <;> exact ⟨by simp, by simp⟩))
      have h_left_N : ∀ m : ℤ, ⁅esvN K m, y⁆ ∈ S := fun m ↦ by
        rw [hy_eq]
        simp only [lie_add, lie_smul, lie_esvCL_right, lie_esvCLN_right, lie_esvCN_right,
          smul_zero, add_zero, Finsupp.sum, lie_sum]
        refine S.add_mem
          (S.sum_mem fun n _ ↦ S.smul_mem _ (by
            change ⁅esvN K m, esvL K n⁆ ∈ S
            rw [lie_esvN_esvL]; split_ifs <;> exact ⟨by simp, by simp⟩))
          (S.sum_mem fun n _ ↦ S.smul_mem _ (by
            change ⁅esvN K m, esvN K n⁆ ∈ S
            rw [lie_esvN_esvN]; split_ifs <;> exact ⟨by simp, by simp⟩))
      change ⁅x, y⁆ ∈ S; rw [hx_eq]
      simp only [add_lie, smul_lie, lie_esvCL_left, lie_esvCLN_left, lie_esvCN_left, smul_zero,
        add_zero, Finsupp.sum, sum_lie]
      exact S.add_mem (S.sum_mem fun m _ ↦ S.smul_mem _ (h_left_L m))
        (S.sum_mem fun m _ ↦ S.smul_mem _ (h_left_N m)) }

variable {K}

/-- Membership characterization for `ExtendedSV.hvSubalgebra K`. -/
@[simp, grind =]
theorem mem_hvSubalgebra_iff {x : ExtendedSV K} :
    x ∈ hvSubalgebra K ↔ x.modeM = 0 ∧ x.modeY = 0 := Iff.rfl

theorem esvL_mem_hv (n : ℤ) : esvL K n ∈ hvSubalgebra K := ⟨by simp, by simp⟩
theorem esvN_mem_hv (n : ℤ) : esvN K n ∈ hvSubalgebra K := ⟨by simp, by simp⟩
theorem esvCL_mem_hv : esvCL K ∈ hvSubalgebra K := ⟨by simp, by simp⟩
theorem esvCLN_mem_hv : esvCLN K ∈ hvSubalgebra K := ⟨by simp, by simp⟩
theorem esvCN_mem_hv : esvCN K ∈ hvSubalgebra K := ⟨by simp, by simp⟩

theorem heisenbergSubalgebra_le_hv : heisenbergSubalgebra K ≤ hvSubalgebra K :=
  fun _ hx ↦ ⟨hx.2.1, hx.2.2.1⟩

theorem virSubalgebra_le_hv : virSubalgebra K ≤ hvSubalgebra K :=
  fun _ hx ↦ ⟨hx.1, hx.2.2.1⟩

variable (K)

private noncomputable def twoStepSubmodule : Submodule K (ExtendedSV K) where
  carrier := {x | x.modeL = 0 ∧ x.modeN = 0 ∧ x.centralL = 0 ∧ x.centralLN = 0 ∧ x.centralN = 0}
  zero_mem' := ⟨by simp, by simp, by simp, by simp, by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
    by simp [hx.2.2.1, hy.2.2.1], by simp [hx.2.2.2.1, hy.2.2.2.1],
    by simp [hx.2.2.2.2, hy.2.2.2.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1],
    by simp [hx.2.2.2.1], by simp [hx.2.2.2.2]⟩

/-- The two-step nilpotent ideal
`\mathcal{S} = ⨁_{n ∈ ℤ} K M_n ⊕ ⨁_{n ∈ ℤ} K Y_{n+1/2}` of `ExtendedSV K` (`main.tex:530`). -/
noncomputable def twoStepIdeal : LieIdeal K (ExtendedSV K) :=
  { twoStepSubmodule K with
    lie_mem := fun {x y} hy ↦ by
      have hy_eq : y = y.modeM.sum (fun n r ↦ r • esvM K n) +
          y.modeY.sum (fun n r ↦ r • esvY K n) := by
        conv_lhs => rw [eq_sum_generators y]
        rw [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]; simp [Finsupp.sum_zero_index]
      let S := twoStepSubmodule K
      have esvM_S : ∀ k : ℤ, esvM K k ∈ S := fun _ ↦ ⟨by simp, by simp, by simp, by simp, by simp⟩
      have esvY_S : ∀ k : ℤ, esvY K k ∈ S := fun _ ↦ ⟨by simp, by simp, by simp, by simp, by simp⟩
      have h_right_M : ∀ (n : ℤ) (a : ExtendedSV K), ⁅a, esvM K n⁆ ∈ S := fun n a ↦ by
        conv => arg 2; rw [eq_sum_generators a]
        simp only [add_lie, smul_lie, lie_esvCL_left, lie_esvCLN_left, lie_esvCN_left, smul_zero,
          add_zero, Finsupp.sum, sum_lie]
        refine S.add_mem (S.add_mem (S.add_mem
          (S.sum_mem fun m _ ↦ S.smul_mem _ ((lie_esvL_esvM K m n).symm ▸
            S.smul_mem _ (esvM_S _)))
          (S.sum_mem fun m _ ↦ S.smul_mem _ ((lie_esvM_esvM K m n).symm ▸ S.zero_mem)))
          (S.sum_mem fun m _ ↦ S.smul_mem _ ((lie_esvN_esvM K m n).symm ▸
            S.smul_mem _ (esvM_S _))))
          (S.sum_mem fun m _ ↦ S.smul_mem _ ((lie_esvY_esvM K m n).symm ▸ S.zero_mem))
      have h_right_Y : ∀ (n : ℤ) (a : ExtendedSV K), ⁅a, esvY K n⁆ ∈ S := fun n a ↦ by
        conv => arg 2; rw [eq_sum_generators a]
        simp only [add_lie, smul_lie, lie_esvCL_left, lie_esvCLN_left, lie_esvCN_left, smul_zero,
          add_zero, Finsupp.sum, sum_lie]
        refine S.add_mem (S.add_mem (S.add_mem
          (S.sum_mem fun m _ ↦ S.smul_mem _ ((lie_esvL_esvY K m n).symm ▸
            S.smul_mem _ (esvY_S _)))
          (S.sum_mem fun m _ ↦ S.smul_mem _ ((lie_esvM_esvY K m n).symm ▸ S.zero_mem)))
          (S.sum_mem fun m _ ↦ S.smul_mem _ ((lie_esvN_esvY K m n).symm ▸ esvY_S _)))
          (S.sum_mem fun m _ ↦ S.smul_mem _ ((lie_esvY_esvY K m n).symm ▸
            S.smul_mem _ (esvM_S _)))
      rw [hy_eq, lie_add, Finsupp.sum, Finsupp.sum, lie_sum, lie_sum]
      exact S.add_mem
        (S.sum_mem fun n _ ↦ by rw [lie_smul]; exact S.smul_mem _ (h_right_M n x))
        (S.sum_mem fun n _ ↦ by rw [lie_smul]; exact S.smul_mem _ (h_right_Y n x)) }

variable {K}

/-- Membership characterization for `ExtendedSV.twoStepIdeal K`. -/
@[simp, grind =]
theorem mem_twoStepIdeal_iff {x : ExtendedSV K} :
    x ∈ twoStepIdeal K ↔
      x.modeL = 0 ∧ x.modeN = 0 ∧ x.centralL = 0 ∧ x.centralLN = 0 ∧ x.centralN = 0 := Iff.rfl

theorem esvM_mem_twoStepIdeal (n : ℤ) : esvM K n ∈ twoStepIdeal K := by simp
theorem esvY_mem_twoStepIdeal (n : ℤ) : esvY K n ∈ twoStepIdeal K := by simp

private lemma twoStepIdeal_bracket_modeY {x y : ExtendedSV K} (hx : x ∈ twoStepIdeal K)
    (hy : y ∈ twoStepIdeal K) : (⁅x, y⁆).modeY = 0 := by
  have hx_eq : x = x.modeM.sum (fun n r ↦ r • esvM K n) +
      x.modeY.sum (fun n r ↦ r • esvY K n) := by
    conv_lhs => rw [eq_sum_generators x]
    rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]; simp [Finsupp.sum_zero_index]
  have hy_eq : y = y.modeM.sum (fun n r ↦ r • esvM K n) +
      y.modeY.sum (fun n r ↦ r • esvY K n) := by
    conv_lhs => rw [eq_sum_generators y]
    rw [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]; simp [Finsupp.sum_zero_index]
  rw [hx_eq, hy_eq]
  simp only [add_lie, lie_add, Finsupp.sum, sum_lie, lie_sum, smul_lie, lie_smul, lie_esvM_esvM,
    lie_esvM_esvY, lie_esvY_esvM, lie_esvY_esvY, smul_zero, Finset.sum_const_zero, add_zero,
    zero_add]
  let SY : Submodule K (ExtendedSV K) :=
    { carrier := {v | v.modeY = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ show (a + b).modeY = 0 by rw [add_modeY, ha, hb, add_zero]
      smul_mem' := fun r {a} ha ↦ show (r • a).modeY = 0 by rw [smul_modeY, ha, smul_zero] }
  exact SY.sum_mem fun n _ ↦ SY.smul_mem _ (SY.sum_mem fun m _ ↦ SY.smul_mem _ (SY.smul_mem _
    (by change (esvM K (m + n + 1)).modeY = 0; simp)))

private lemma twoStepIdeal_bracket_eq_zero_of_modeY {x y : ExtendedSV K}
    (hx : x ∈ twoStepIdeal K) (hy : y ∈ twoStepIdeal K) (hxY : x.modeY = 0) : ⁅x, y⁆ = 0 := by
  have hx_eq : x = x.modeM.sum (fun n r ↦ r • esvM K n) := by
    conv_lhs => rw [eq_sum_generators x]
    rw [hx.1, hx.2.1, hxY, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]; simp [Finsupp.sum_zero_index]
  have hy_eq : y = y.modeM.sum (fun n r ↦ r • esvM K n) +
      y.modeY.sum (fun n r ↦ r • esvY K n) := by
    conv_lhs => rw [eq_sum_generators y]
    rw [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]; simp [Finsupp.sum_zero_index]
  rw [hx_eq, hy_eq, lie_add, Finsupp.sum, Finsupp.sum, Finsupp.sum, sum_lie, sum_lie]
  simp only [smul_lie, lie_sum, lie_smul, lie_esvM_esvM, lie_esvM_esvY, smul_zero,
    Finset.sum_const_zero, add_zero]

variable (K)

/-- The ideal `ExtendedSV.twoStepIdeal K` ($\mathcal{S}$) is two-step nilpotent: its lower central
series vanishes at step `2` (`main.tex:533`). -/
theorem twoStepIdeal_lowerCentralSeries_two :
    LieModule.lowerCentralSeries K (twoStepIdeal K) (twoStepIdeal K) 2 = ⊥ := by
  let M : LieIdeal K (twoStepIdeal K) :=
    { carrier := {z | (z : ExtendedSV K).modeY = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ show ((a + b : twoStepIdeal K) : ExtendedSV K).modeY = 0 by
        rw [AddMemClass.coe_add, add_modeY, ha, hb, add_zero]
      smul_mem' := fun r {a} ha ↦ show ((r • a : twoStepIdeal K) : ExtendedSV K).modeY = 0 by
        rw [SetLike.val_smul, smul_modeY, ha, smul_zero]
      lie_mem := fun {a b} _ ↦ twoStepIdeal_bracket_modeY a.2 b.2 }
  have h1_le : LieModule.lowerCentralSeries K (twoStepIdeal K) (twoStepIdeal K) 1 ≤ M := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lie_le_iff]
    intro a _ b _
    exact twoStepIdeal_bracket_modeY a.2 b.2
  rw [LieModule.lowerCentralSeries_succ, eq_bot_iff, LieSubmodule.lie_le_iff]
  intro a _ b hb
  rw [LieSubmodule.mem_bot, ← lie_skew a b, neg_eq_zero]
  exact Subtype.ext <| twoStepIdeal_bracket_eq_zero_of_modeY b.2 a.2 (h1_le hb)

/-- `ExtendedSV.twoStepIdeal K` is a nilpotent Lie algebra (`LieRing.IsNilpotent`). -/
instance instIsNilpotentTwoStepIdeal : LieRing.IsNilpotent (twoStepIdeal K) :=
  (LieModule.isNilpotent_iff K _ _).mpr ⟨2, twoStepIdeal_lowerCentralSeries_two K⟩

/-- `ExtendedSV.twoStepIdeal K` is non-abelian whenever `K` is nontrivial (so its nilpotency class
is strictly `2`). -/
theorem twoStepIdeal_nonabelian [Nontrivial K] :
    ∃ x y : twoStepIdeal K, ⁅x, y⁆ ≠ 0 := by
  refine ⟨⟨esvY K 0, esvY_mem_twoStepIdeal 0⟩, ⟨esvY K 1, esvY_mem_twoStepIdeal 1⟩, fun h ↦ ?_⟩
  have h0 : ⁅esvY K 0, esvY K 1⁆ = (0 : ExtendedSV K) := congrArg Subtype.val h
  have hm := congrArg (fun v : ExtendedSV K ↦ v.modeM 2) h0
  rw [lie_esvY_esvY, show (0 : ℤ) + 1 + 1 = 2 by norm_num] at hm
  simp only [Int.cast_zero, Int.cast_one, zero_sub, smul_modeM, esvM_modeM, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, neg_eq_zero, zero_modeM, Finsupp.zero_apply] at hm
  exact one_ne_zero hm

private noncomputable def hsSubmodule : Submodule K (ExtendedSV K) where
  carrier := {x | x.modeL = 0 ∧ x.centralL = 0 ∧ x.centralLN = 0}
  zero_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩

/-- The subalgebra `\mathcal{H_S} = H ⊕ \mathcal{S}` of `ExtendedSV K` (`main.tex:530`). -/
noncomputable def hsSubalgebra : LieSubalgebra K (ExtendedSV K) :=
  { hsSubmodule K with
    lie_mem' := fun {x y} hx hy ↦ by
      have hx_eq : x = x.modeM.sum (fun n r ↦ r • esvM K n) +
          x.modeN.sum (fun n r ↦ r • esvN K n) +
          x.modeY.sum (fun n r ↦ r • esvY K n) + x.centralN • esvCN K := by
        conv_lhs => rw [eq_sum_generators x]
        rw [hx.1, hx.2.1, hx.2.2, Finsupp.sum_zero_index]; simp [add_assoc]
      have hy_eq : y = y.modeM.sum (fun n r ↦ r • esvM K n) +
          y.modeN.sum (fun n r ↦ r • esvN K n) +
          y.modeY.sum (fun n r ↦ r • esvY K n) + y.centralN • esvCN K := by
        conv_lhs => rw [eq_sum_generators y]
        rw [hy.1, hy.2.1, hy.2.2, Finsupp.sum_zero_index]; simp [add_assoc]
      let S := hsSubmodule K
      have esvM_S : ∀ k : ℤ, esvM K k ∈ S := fun _ ↦ ⟨by simp, by simp, by simp⟩
      have esvY_S : ∀ k : ℤ, esvY K k ∈ S := fun _ ↦ ⟨by simp, by simp, by simp⟩
      have esvCN_S : esvCN K ∈ S := ⟨by simp, by simp, by simp⟩
      have h_left_M : ∀ m : ℤ, ⁅esvM K m, y⁆ ∈ S := fun m ↦ by
        rw [hy_eq]
        simp only [lie_add, lie_smul, lie_esvCN_right, smul_zero, add_zero, Finsupp.sum, lie_sum]
        refine S.add_mem (S.add_mem
          (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvM_esvM K m n).symm ▸ S.zero_mem))
          (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvM_esvN K m n).symm ▸
            S.smul_mem _ (esvM_S _))))
          (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvM_esvY K m n).symm ▸ S.zero_mem))
      have h_left_N : ∀ m : ℤ, ⁅esvN K m, y⁆ ∈ S := fun m ↦ by
        rw [hy_eq]
        simp only [lie_add, lie_smul, lie_esvCN_right, smul_zero, add_zero, Finsupp.sum, lie_sum]
        refine S.add_mem (S.add_mem
          (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvN_esvM K m n).symm ▸
            S.smul_mem _ (esvM_S _)))
          (S.sum_mem fun n _ ↦ S.smul_mem _ (by
            rw [lie_esvN_esvN]; split_ifs
            · exact S.smul_mem _ esvCN_S
            · rw [zero_smul]; exact S.zero_mem)))
          (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvN_esvY K m n).symm ▸ esvY_S _))
      have h_left_Y : ∀ m : ℤ, ⁅esvY K m, y⁆ ∈ S := fun m ↦ by
        rw [hy_eq]
        simp only [lie_add, lie_smul, lie_esvCN_right, smul_zero, add_zero, Finsupp.sum, lie_sum]
        refine S.add_mem (S.add_mem
          (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvY_esvM K m n).symm ▸ S.zero_mem))
          (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvY_esvN K m n).symm ▸
            S.neg_mem (esvY_S _))))
          (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvY_esvY K m n).symm ▸
            S.smul_mem _ (esvM_S _)))
      change ⁅x, y⁆ ∈ S; rw [hx_eq]
      simp only [add_lie, smul_lie, lie_esvCN_left, smul_zero, add_zero, Finsupp.sum, sum_lie]
      exact S.add_mem (S.add_mem (S.sum_mem fun m _ ↦ S.smul_mem _ (h_left_M m))
        (S.sum_mem fun m _ ↦ S.smul_mem _ (h_left_N m)))
        (S.sum_mem fun m _ ↦ S.smul_mem _ (h_left_Y m)) }

variable {K}

/-- Membership characterization for `ExtendedSV.hsSubalgebra K`. -/
@[simp, grind =]
theorem mem_hsSubalgebra_iff {x : ExtendedSV K} :
    x ∈ hsSubalgebra K ↔ x.modeL = 0 ∧ x.centralL = 0 ∧ x.centralLN = 0 := Iff.rfl

variable (K)

/-- Direct-sum decomposition `\hat{\mathfrak{so}} = \mathcal{HV} ⊕ \mathcal{S}`
(`main.tex:535-536`). -/
theorem isCompl_hvSubalgebra_twoStepIdeal :
    IsCompl (hvSubalgebra K).toSubmodule (twoStepIdeal K).toSubmodule := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hhv, hs⟩ ↦ (Submodule.mem_bot K).mpr ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · exact ExtendedSV.ext hs.1 hhv.1 hs.2.1 hhv.2 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  · refine Submodule.mem_sup.mpr ⟨⟨x.modeL, 0, x.modeN, 0, x.centralL, x.centralLN, x.centralN⟩,
      ⟨by simp, by simp⟩, ⟨0, x.modeM, 0, x.modeY, 0, 0, 0⟩,
      ⟨by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
    refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- `H` and `\mathbf{Vir}` intersect trivially inside `\mathcal{HV}`. -/
theorem disjoint_heisenberg_virSubalgebra :
    Disjoint (heisenbergSubalgebra K).toSubmodule (virSubalgebra K).toSubmodule := by
  refine disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hH, hV⟩ ↦ (Submodule.mem_bot K).mpr ?_)
  exact ExtendedSV.ext hH.1 hH.2.1 hV.2.1 hH.2.2.1 hH.2.2.2.1 hH.2.2.2.2 hV.2.2.2.2

/-- Direct-sum decomposition `\mathcal{HV} = H ⊕ \mathbf{Vir} ⊕ K C_{LN}` (`main.tex:529`). -/
theorem hvSubalgebra_eq_heisenberg_sup_vir_sup_cLN :
    (hvSubalgebra K).toSubmodule =
      (heisenbergSubalgebra K).toSubmodule ⊔ (virSubalgebra K).toSubmodule ⊔
        Submodule.span K {esvCLN K} := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (sup_le (fun _ h ↦ heisenbergSubalgebra_le_hv h)
    (fun _ h ↦ virSubalgebra_le_hv h)) (Submodule.span_le.mpr (by
      rintro _ rfl; exact esvCLN_mem_hv)))
  refine Submodule.mem_sup.mpr
    ⟨⟨x.modeL, 0, x.modeN, 0, x.centralL, 0, x.centralN⟩, ?_,
      x.centralLN • esvCLN K, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
  · refine Submodule.mem_sup.mpr
      ⟨⟨0, 0, x.modeN, 0, 0, 0, x.centralN⟩, ⟨by simp, by simp, by simp, by simp, by simp⟩,
        ⟨x.modeL, 0, 0, 0, x.centralL, 0, 0⟩, ⟨by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
    refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  · refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [hx.1, hx.2]

/-- Direct-sum decomposition `\mathcal{H_S} = H ⊕ \mathcal{S}` (`main.tex:530`). -/
theorem disjoint_heisenberg_twoStepIdeal :
    Disjoint (heisenbergSubalgebra K).toSubmodule (twoStepIdeal K).toSubmodule := by
  refine disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hH, hS⟩ ↦ (Submodule.mem_bot K).mpr ?_)
  exact ExtendedSV.ext hS.1 hH.2.1 hS.2.1 hH.2.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2

theorem hsSubalgebra_eq_heisenberg_sup_twoStepIdeal :
    (hsSubalgebra K).toSubmodule =
      (heisenbergSubalgebra K).toSubmodule ⊔ (twoStepIdeal K).toSubmodule := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (fun _ h ↦ ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩) (fun _ h ↦ ⟨h.1, h.2.2.1, h.2.2.2.1⟩))
  refine Submodule.mem_sup.mpr
    ⟨⟨0, 0, x.modeN, 0, 0, 0, x.centralN⟩, ⟨by simp, by simp, by simp, by simp, by simp⟩,
      ⟨0, x.modeM, 0, x.modeY, 0, 0, 0⟩, ⟨by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [hx.1, hx.2.1, hx.2.2]

end SubalgebrasAndIdeal

/-! ### 2. Twisted Heisenberg-Virasoro Algebra `TwistedHV K` ($\mathcal{HV}$) -/

end ExtendedSV

/-- The twisted Heisenberg-Virasoro subalgebra `\mathcal{HV} ⊆ \hat{\mathfrak{so}}`
(`main.tex:529`). -/
noncomputable abbrev TwistedHV (K : Type*) [CommRing K] [Algebra ℚ K] := ExtendedSV.hvSubalgebra K

namespace TwistedHV

section Generators

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- Virasoro mode generator `L_n` in `TwistedHV K`. -/
noncomputable def hvL (n : ℤ) : TwistedHV K := ⟨ExtendedSV.esvL K n, ExtendedSV.esvL_mem_hv n⟩

/-- Heisenberg mode generator `N_n` in `TwistedHV K`. -/
noncomputable def hvN (n : ℤ) : TwistedHV K := ⟨ExtendedSV.esvN K n, ExtendedSV.esvN_mem_hv n⟩

/-- Central generator `C_L` in `TwistedHV K`. -/
noncomputable def hvCL : TwistedHV K := ⟨ExtendedSV.esvCL K, ExtendedSV.esvCL_mem_hv⟩

/-- Central generator `C_{LN}` in `TwistedHV K`. -/
noncomputable def hvCLN : TwistedHV K := ⟨ExtendedSV.esvCLN K, ExtendedSV.esvCLN_mem_hv⟩

/-- Central generator `C_N` in `TwistedHV K`. -/
noncomputable def hvCN : TwistedHV K := ⟨ExtendedSV.esvCN K, ExtendedSV.esvCN_mem_hv⟩

@[simp, grind =] theorem hvL_coe (n : ℤ) : (hvL K n : ExtendedSV K) = ExtendedSV.esvL K n := by
  rfl
@[simp, grind =] theorem hvN_coe (n : ℤ) : (hvN K n : ExtendedSV K) = ExtendedSV.esvN K n := by
  rfl
@[simp, grind =] theorem hvCL_coe : (hvCL K : ExtendedSV K) = ExtendedSV.esvCL K := by rfl
@[simp, grind =] theorem hvCLN_coe : (hvCLN K : ExtendedSV K) = ExtendedSV.esvCLN K := by rfl
@[simp, grind =] theorem hvCN_coe : (hvCN K : ExtendedSV K) = ExtendedSV.esvCN K := by rfl

@[simp, grind =] theorem lie_hvCL_left (x : TwistedHV K) : ⁅hvCL K, x⁆ = 0 :=
  Subtype.ext (ExtendedSV.lie_esvCL_left K x.1)
@[simp, grind =] theorem lie_hvCL_right (x : TwistedHV K) : ⁅x, hvCL K⁆ = 0 :=
  Subtype.ext (ExtendedSV.lie_esvCL_right K x.1)
@[simp, grind =] theorem lie_hvCLN_left (x : TwistedHV K) : ⁅hvCLN K, x⁆ = 0 :=
  Subtype.ext (ExtendedSV.lie_esvCLN_left K x.1)
@[simp, grind =] theorem lie_hvCLN_right (x : TwistedHV K) : ⁅x, hvCLN K⁆ = 0 :=
  Subtype.ext (ExtendedSV.lie_esvCLN_right K x.1)
@[simp, grind =] theorem lie_hvCN_left (x : TwistedHV K) : ⁅hvCN K, x⁆ = 0 :=
  Subtype.ext (ExtendedSV.lie_esvCN_left K x.1)
@[simp, grind =] theorem lie_hvCN_right (x : TwistedHV K) : ⁅x, hvCN K⁆ = 0 :=
  Subtype.ext (ExtendedSV.lie_esvCN_right K x.1)

@[simp, grind =] theorem lie_hvL_hvL (m n : ℤ) :
    ⁅hvL K m, hvL K n⁆ = ((n : K) - m) • hvL K (m + n) +
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) • hvCL K :=
  Subtype.ext (ExtendedSV.lie_esvL_esvL K m n)

@[simp, grind =] theorem lie_hvL_hvN (m n : ℤ) :
    ⁅hvL K m, hvN K n⁆ = (n : K) • hvN K (m + n) +
      (if m + n = 0 then ((m ^ 2 - m : ℤ) : K) else 0) • hvCLN K :=
  Subtype.ext (ExtendedSV.lie_esvL_esvN K m n)

@[simp, grind =] theorem lie_hvN_hvL (m n : ℤ) :
    ⁅hvN K m, hvL K n⁆ = (-(m : K)) • hvN K (m + n) +
      (-(if n + m = 0 then ((n ^ 2 - n : ℤ) : K) else 0)) • hvCLN K :=
  Subtype.ext (ExtendedSV.lie_esvN_esvL K m n)

@[simp, grind =] theorem lie_hvN_hvN (m n : ℤ) :
    ⁅hvN K m, hvN K n⁆ = (if m + n = 0 then (n : K) else 0) • hvCN K :=
  Subtype.ext (ExtendedSV.lie_esvN_esvN K m n)

variable {K}

/-- Decomposition of any element `x : TwistedHV K` into generators `hvL`, `hvN`, `hvCL`,
`hvCLN`, `hvCN`. -/
theorem eq_sum_generators (x : TwistedHV K) :
    x = x.1.modeL.sum (fun n r ↦ r • hvL K n) + x.1.modeN.sum (fun n r ↦ r • hvN K n) +
      x.1.centralL • hvCL K + x.1.centralLN • hvCLN K + x.1.centralN • hvCN K := by
  apply Subtype.ext
  let f : TwistedHV K →ₗ[K] ExtendedSV K := (ExtendedSV.hvSubalgebra K).incl.toLinearMap
  change (x : ExtendedSV K) = f (x.1.modeL.sum (fun n r ↦ r • hvL K n) +
    x.1.modeN.sum (fun n r ↦ r • hvN K n) + x.1.centralL • hvCL K +
    x.1.centralLN • hvCLN K + x.1.centralN • hvCN K)
  simp only [Finsupp.sum, map_add, map_sum, map_smul]
  have hcoe : ∀ z : TwistedHV K, f z = (z : ExtendedSV K) := fun _ ↦ rfl
  simp only [hcoe, hvL_coe, hvN_coe, hvCL_coe, hvCLN_coe, hvCN_coe]
  conv_lhs => rw [ExtendedSV.eq_sum_generators x.1]
  rw [x.2.1, x.2.2, Finsupp.sum_zero_index, Finsupp.sum_zero_index, Finsupp.sum, Finsupp.sum]
  abel

/-- Generator extensionality for `K`-linear maps out of `TwistedHV K`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M] {f g : TwistedHV K →ₗ[K] M}
    (hL : ∀ n : ℤ, f (hvL K n) = g (hvL K n)) (hN : ∀ n : ℤ, f (hvN K n) = g (hvN K n))
    (hCL : f (hvCL K) = g (hvCL K)) (hCLN : f (hvCLN K) = g (hvCLN K))
    (hCN : f (hvCN K) = g (hvCN K)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  conv_lhs => rw [eq_sum_generators x]
  conv_rhs => rw [eq_sum_generators x]
  simp only [Finsupp.sum, map_add, map_sum, map_smul, hL, hN, hCL, hCLN, hCN]

/-- `TwistedHV K` is non-abelian whenever `K` is nontrivial. -/
theorem hv_nonabelian [Nontrivial K] : ∃ x y : TwistedHV K, ⁅x, y⁆ ≠ 0 := by
  refine ⟨hvL K 0, hvN K 1, fun h ↦ ?_⟩
  have hm := congrArg (fun v : TwistedHV K ↦ v.1.modeN 1) h
  simp at hm

end Generators

section GradingAndGeneration

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- Canonical `ℤ`-grading on `TwistedHV K`, placing `hvL K n` and `hvN K n` in degree `n` and
central elements `hvCL K`, `hvCLN K`, `hvCN K` in degree `0`. -/
noncomputable def hvGrading (k : ℤ) : Submodule K (TwistedHV K) where
  carrier := {x | (∀ m : ℤ, m ≠ k → x.1.modeL m = 0 ∧ x.1.modeN m = 0) ∧
    (k ≠ 0 → x.1.centralL = 0 ∧ x.1.centralLN = 0 ∧ x.1.centralN = 0)}
  zero_mem' := ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  add_mem' hx hy := ⟨fun m hm ↦ ⟨by simp [(hx.1 m hm).1, (hy.1 m hm).1],
    by simp [(hx.1 m hm).2, (hy.1 m hm).2]⟩,
    fun hk ↦ ⟨by simp [(hx.2 hk).1, (hy.2 hk).1], by simp [(hx.2 hk).2.1, (hy.2 hk).2.1],
      by simp [(hx.2 hk).2.2, (hy.2 hk).2.2]⟩⟩
  smul_mem' _ _ hx := ⟨fun m hm ↦ ⟨by simp [(hx.1 m hm).1], by simp [(hx.1 m hm).2]⟩,
    fun hk ↦ ⟨by simp [(hx.2 hk).1], by simp [(hx.2 hk).2.1], by simp [(hx.2 hk).2.2]⟩⟩

variable {K}

/-- Membership characterization for `TwistedHV.hvGrading K k`. -/
theorem mem_hvGrading_iff {k : ℤ} {x : TwistedHV K} :
    x ∈ hvGrading K k ↔
      (∀ m : ℤ, m ≠ k → x.1.modeL m = 0 ∧ x.1.modeN m = 0) ∧
        (k ≠ 0 → x.1.centralL = 0 ∧ x.1.centralLN = 0 ∧ x.1.centralN = 0) := Iff.rfl

@[simp] theorem hvL_mem_hvGrading (n : ℤ) : hvL K n ∈ hvGrading K n :=
  ⟨fun m hm ↦ ⟨by simp [Finsupp.single_eq_of_ne hm], by simp⟩,
    fun _ ↦ ⟨by simp, by simp, by simp⟩⟩

@[simp] theorem hvN_mem_hvGrading (n : ℤ) : hvN K n ∈ hvGrading K n :=
  ⟨fun m hm ↦ ⟨by simp, by simp [Finsupp.single_eq_of_ne hm]⟩,
    fun _ ↦ ⟨by simp, by simp, by simp⟩⟩

@[simp] theorem hvCL_mem_hvGrading : hvCL K ∈ hvGrading K 0 :=
  ⟨fun _ _ ↦ ⟨by simp, by simp⟩, fun hk ↦ absurd rfl hk⟩

@[simp] theorem hvCLN_mem_hvGrading : hvCLN K ∈ hvGrading K 0 :=
  ⟨fun _ _ ↦ ⟨by simp, by simp⟩, fun hk ↦ absurd rfl hk⟩

@[simp] theorem hvCN_mem_hvGrading : hvCN K ∈ hvGrading K 0 :=
  ⟨fun _ _ ↦ ⟨by simp, by simp⟩, fun hk ↦ absurd rfl hk⟩

variable (K) in
/-- Direct-sum decomposition linear map for `TwistedHV.hvGrading K`. -/
noncomputable def hvDecomp : TwistedHV K →ₗ[K] ⨁ k : ℤ, hvGrading K k where
  toFun x :=
    x.1.modeL.sum (fun n r ↦ ExtendedSV.esvLof (hvGrading K) n (hvL K n) (hvL_mem_hvGrading n) r) +
    x.1.modeN.sum (fun n r ↦ ExtendedSV.esvLof (hvGrading K) n (hvN K n) (hvN_mem_hvGrading n) r) +
    ExtendedSV.esvLof (hvGrading K) 0 (hvCL K) hvCL_mem_hvGrading x.1.centralL +
    ExtendedSV.esvLof (hvGrading K) 0 (hvCLN K) hvCLN_mem_hvGrading x.1.centralLN +
    ExtendedSV.esvLof (hvGrading K) 0 (hvCN K) hvCN_mem_hvGrading x.1.centralN
  map_add' x y := by
    simp only [AddMemClass.coe_add, ExtendedSV.add_modeL, ExtendedSV.add_modeN,
      ExtendedSV.add_centralL, ExtendedSV.add_centralLN, ExtendedSV.add_centralN,
      ExtendedSV.finsupp_sum_esvLof_add, ExtendedSV.esvLof_add]; abel
  map_smul' r x := by
    simp only [RingHom.id_apply, SetLike.val_smul, ExtendedSV.smul_modeL, ExtendedSV.smul_modeN,
      ExtendedSV.smul_centralL, ExtendedSV.smul_centralLN, ExtendedSV.smul_centralN,
      ExtendedSV.finsupp_sum_esvLof_smul, smul_eq_mul, ExtendedSV.esvLof_mul, smul_add]

private lemma hvDecomp_hvL (n : ℤ) : hvDecomp K (hvL K n) =
    DirectSum.lof K ℤ (fun k ↦ hvGrading K k) n ⟨hvL K n, hvL_mem_hvGrading n⟩ := by
  dsimp [hvDecomp]; simp [ExtendedSV.esvLof_zero, ExtendedSV.esvLof_one]

private lemma hvDecomp_hvN (n : ℤ) : hvDecomp K (hvN K n) =
    DirectSum.lof K ℤ (fun k ↦ hvGrading K k) n ⟨hvN K n, hvN_mem_hvGrading n⟩ := by
  dsimp [hvDecomp]; simp [ExtendedSV.esvLof_zero, ExtendedSV.esvLof_one]

private lemma hvDecomp_hvCL : hvDecomp K (hvCL K) =
    DirectSum.lof K ℤ (fun k ↦ hvGrading K k) 0 ⟨hvCL K, hvCL_mem_hvGrading⟩ := by
  dsimp [hvDecomp]; simp [ExtendedSV.esvLof_zero, ExtendedSV.esvLof_one]

private lemma hvDecomp_hvCLN : hvDecomp K (hvCLN K) =
    DirectSum.lof K ℤ (fun k ↦ hvGrading K k) 0 ⟨hvCLN K, hvCLN_mem_hvGrading⟩ := by
  dsimp [hvDecomp]; simp [ExtendedSV.esvLof_zero, ExtendedSV.esvLof_one]

private lemma hvDecomp_hvCN : hvDecomp K (hvCN K) =
    DirectSum.lof K ℤ (fun k ↦ hvGrading K k) 0 ⟨hvCN K, hvCN_mem_hvGrading⟩ := by
  dsimp [hvDecomp]; simp [ExtendedSV.esvLof_zero, ExtendedSV.esvLof_one]

private lemma hvDecomp_left_inv (x : TwistedHV K) :
    DirectSum.coeLinearMap (hvGrading K) (hvDecomp K x) = x := by
  suffices h : (DirectSum.coeLinearMap (hvGrading K)).comp (hvDecomp K) = LinearMap.id from
    DFunLike.congr_fun h x
  refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_ <;>
    simp [hvDecomp_hvL, hvDecomp_hvN, hvDecomp_hvCL, hvDecomp_hvCLN, hvDecomp_hvCN]

private lemma hvDecomp_right_inv (y : ⨁ k : ℤ, hvGrading K k) :
    hvDecomp K (DirectSum.coeLinearMap (hvGrading K) y) = y := by
  suffices h : (hvDecomp K).comp (DirectSum.coeLinearMap (hvGrading K)) = LinearMap.id from
    DFunLike.congr_fun h y
  refine DirectSum.linearMap_ext K fun k ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  obtain ⟨hLN, hC⟩ := mem_hvGrading_iff.mp hv
  by_cases hk : k = 0
  · subst hk
    have hv_eq : v = v.1.modeL 0 • hvL K 0 + v.1.modeN 0 • hvN K 0 +
        v.1.centralL • hvCL K + v.1.centralLN • hvCLN K + v.1.centralN • hvCN K := by
      refine Subtype.ext <| ExtendedSV.ext
        (by simpa using ExtendedSV.eq_smul_single_of_ne_zero fun m hm ↦ (hLN m hm).1)
        (by simp [v.2.1])
        (by simpa using ExtendedSV.eq_smul_single_of_ne_zero fun m hm ↦ (hLN m hm).2)
        (by simp [v.2.2]) (by simp) (by simp) (by simp)
    conv_lhs => rw [hv_eq]
    rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul,
      hvDecomp_hvL, hvDecomp_hvN, hvDecomp_hvCL, hvDecomp_hvCLN, hvDecomp_hvCN,
      ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul,
      ← map_add, ← map_add, ← map_add, ← map_add]
    congr 1; exact Subtype.ext hv_eq.symm
  · obtain ⟨hcL, hcLN, hcN⟩ := hC hk
    have hv_eq : v = v.1.modeL k • hvL K k + v.1.modeN k • hvN K k := by
      refine Subtype.ext <| ExtendedSV.ext
        (by simpa using ExtendedSV.eq_smul_single_of_ne_zero fun m hm ↦ (hLN m hm).1)
        (by simp [v.2.1])
        (by simpa using ExtendedSV.eq_smul_single_of_ne_zero fun m hm ↦ (hLN m hm).2)
        (by simp [v.2.2]) (by simp [hcL]) (by simp [hcLN]) (by simp [hcN])
    conv_lhs => rw [hv_eq]
    rw [map_add, map_smul, map_smul, hvDecomp_hvL, hvDecomp_hvN, ← map_smul, ← map_smul,
      ← map_add]
    congr 1; exact Subtype.ext hv_eq.symm

/-- Canonical `GradedLieAlgebra` instance on `TwistedHV K` for `hvGrading K`. -/
noncomputable instance instGradedLieAlgebraHvGrading : GradedLieAlgebra (hvGrading K) where
  decompose' := hvDecomp K
  left_inv x := by rw [ExtendedSV.esv_coeAddMonoidHom_apply]; exact hvDecomp_left_inv x
  right_inv y := by exact hvDecomp_right_inv y
  bracket_mem {i j x y} hx hy := by
    rw [vadd_eq_add]
    obtain ⟨hxLN, _⟩ := mem_hvGrading_iff.mp hx
    obtain ⟨hyLN, _⟩ := mem_hvGrading_iff.mp hy
    have hxL := ExtendedSV.support_subset_prop fun a ha ↦ (hxLN a ha).1
    have hxN := ExtendedSV.support_subset_prop fun a ha ↦ (hxLN a ha).2
    have hyL := ExtendedSV.support_subset_prop fun a ha ↦ (hyLN a ha).1
    have hyN := ExtendedSV.support_subset_prop fun a ha ↦ (hyLN a ha).2
    let S := hvGrading K (i + j)
    have mem_S : ∀ {k : ℤ} {z : TwistedHV K}, k = i + j → z ∈ hvGrading K k → z ∈ S :=
      fun hk hz ↦ by dsimp only [S]; rwa [← hk]
    change ⁅x, y⁆ ∈ S
    have hL_right : ∀ m : ℤ, m = i → ⁅hvL K m, y⁆ ∈ S := fun m hm ↦ by
      conv => arg 2; rw [eq_sum_generators y]
      simp only [lie_add, lie_smul, lie_hvCL_right, lie_hvCLN_right, lie_hvCN_right, smul_zero,
        add_zero, Finsupp.sum, lie_sum]
      refine S.add_mem
        (S.sum_mem fun n hn ↦ S.smul_mem _ (by
          have hij : m + n = i + j := by rw [hm, hyL n hn]
          rw [lie_hvL_hvL]
          refine S.add_mem (S.smul_mem _ (mem_S hij (hvL_mem_hvGrading _))) ?_
          split_ifs with h0
          · exact S.smul_mem _ (mem_S (by omega) hvCL_mem_hvGrading)
          · rw [zero_smul]; exact S.zero_mem))
        (S.sum_mem fun n hn ↦ S.smul_mem _ (by
          have hij : m + n = i + j := by rw [hm, hyN n hn]
          rw [lie_hvL_hvN]
          refine S.add_mem (S.smul_mem _ (mem_S hij (hvN_mem_hvGrading _))) ?_
          split_ifs with h0
          · exact S.smul_mem _ (mem_S (by omega) hvCLN_mem_hvGrading)
          · rw [zero_smul]; exact S.zero_mem))
    have hN_right : ∀ m : ℤ, m = i → ⁅hvN K m, y⁆ ∈ S := fun m hm ↦ by
      conv => arg 2; rw [eq_sum_generators y]
      simp only [lie_add, lie_smul, lie_hvCL_right, lie_hvCLN_right, lie_hvCN_right, smul_zero,
        add_zero, Finsupp.sum, lie_sum]
      refine S.add_mem
        (S.sum_mem fun n hn ↦ S.smul_mem _ (by
          have hij : m + n = i + j := by rw [hm, hyL n hn]
          rw [lie_hvN_hvL]
          refine S.add_mem (S.smul_mem _ (mem_S hij (hvN_mem_hvGrading _))) ?_
          split_ifs with h0
          · exact S.smul_mem _ (mem_S (by omega) hvCLN_mem_hvGrading)
          · rw [neg_zero, zero_smul]; exact S.zero_mem))
        (S.sum_mem fun n hn ↦ S.smul_mem _ (by
          have hij : m + n = i + j := by rw [hm, hyN n hn]
          rw [lie_hvN_hvN]
          split_ifs with h0
          · exact S.smul_mem _ (mem_S (by omega) hvCN_mem_hvGrading)
          · rw [zero_smul]; exact S.zero_mem))
    conv => arg 2; rw [eq_sum_generators x]
    simp only [add_lie, smul_lie, lie_hvCL_left, lie_hvCLN_left, lie_hvCN_left, smul_zero,
      add_zero, Finsupp.sum, sum_lie]
    exact S.add_mem (S.sum_mem fun m hm ↦ S.smul_mem _ (hL_right m (hxL m hm)))
      (S.sum_mem fun m hm ↦ S.smul_mem _ (hN_right m (hxN m hm)))

variable (K) in
private lemma hvL_signed_mem (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ n : ℕ, hvL K (s * ((n : ℤ) + 1)) ∈
      LieSubalgebra.lieSpan K (TwistedHV K) {hvL K s, hvL K (2 * s)} := by
  set S := LieSubalgebra.lieSpan K (TwistedHV K) {hvL K s, hvL K (2 * s)}
  have h1 : hvL K s ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have h2 : hvL K (2 * s) ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  intro n; induction n with
  | zero => simpa using h1
  | succ n ih =>
    cases n with
    | zero => simpa [mul_comm] using h2
    | succ k =>
      have hnz : s * ((k : ℤ) + 1) ≠ 0 := by rcases hs with rfl | rfl <;> omega
      have hadd : s + s * ((k : ℤ) + 2) ≠ 0 := by rcases hs with rfl | rfl <;> omega
      have hbr : ⁅hvL K s, hvL K (s * ((k : ℤ) + 2))⁆ =
          ((s * ((k : ℤ) + 1) : ℤ) : K) • hvL K (s * ((k : ℤ) + 3)) := by
        rw [lie_hvL_hvL, ite_eq_right_iff.mpr (fun h ↦ absurd h hadd), zero_smul, add_zero,
          show s + s * ((k : ℤ) + 2) = s * ((k : ℤ) + 3) by ring]
        congr 1; push_cast; ring
      have hmem : hvL K (s * ((k : ℤ) + 3)) ∈ S := by
        rw [← ExtendedSV.inv_rat_smul_int_smul (K := K) hnz (hvL K (s * ((k : ℤ) + 3))), ← hbr]
        exact S.smul_mem _ (S.lie_mem h1 (by simpa [add_assoc] using ih))
      simpa [add_assoc] using hmem

/-- `TwistedHV K` is finitely generated by
`{hvL K (-2), hvL K (-1), hvL K 1, hvL K 2, hvN K 1}`. -/
theorem lieSpan_hv_eq_top :
    LieSubalgebra.lieSpan K (TwistedHV K)
      {hvL K (-2), hvL K (-1), hvL K 1, hvL K 2, hvN K 1} = ⊤ := by
  set S := LieSubalgebra.lieSpan K (TwistedHV K)
    {hvL K (-2), hvL K (-1), hvL K 1, hvL K 2, hvN K 1}
  have hLpos : LieSubalgebra.lieSpan K (TwistedHV K) {hvL K 1, hvL K 2} ≤ S :=
    LieSubalgebra.lieSpan_le.mpr (by
      rintro _ (rfl | rfl) <;> exact LieSubalgebra.subset_lieSpan (by simp))
  have hLneg : LieSubalgebra.lieSpan K (TwistedHV K) {hvL K (-1), hvL K (-2)} ≤ S :=
    LieSubalgebra.lieSpan_le.mpr (by
      rintro _ (rfl | rfl) <;> exact LieSubalgebra.subset_lieSpan (by simp))
  have hLm1 : hvL K (-1) ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hL1 : hvL K 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hN1 : hvN K 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hL0 : hvL K 0 ∈ S := by
    have hbr : ⁅hvL K (-1), hvL K 1⁆ = ((2 : ℤ) : K) • hvL K 0 := by
      rw [lie_hvL_hvL, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      simp; congr 1; norm_num
    rw [← ExtendedSV.inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) (hvL K 0), ← hbr]
    exact S.smul_mem _ (S.lie_mem hLm1 hL1)
  have hL_all : ∀ n : ℤ, hvL K n ∈ S := fun n ↦ by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [show n = (-1 : ℤ) * (((-n - 1).toNat : ℤ) + 1) by omega]
      simpa only [mul_neg_one] using hLneg (hvL_signed_mem K (-1) (Or.inr rfl) (-n - 1).toNat)
    · exact hL0
    · rw [show n = (1 : ℤ) * (((n - 1).toNat : ℤ) + 1) by omega]
      exact hLpos (hvL_signed_mem K 1 (Or.inl rfl) (n - 1).toNat)
  have hCL : hvCL K ∈ S := by
    have hbr : ⁅hvL K 2, hvL K (-2)⁆ + (4 : K) • hvL K 0 =
        algebraMap ℚ K (2⁻¹) • hvCL K := by
      rw [lie_hvL_hvL, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        LieAlgebra.Virasoro.centralCoeff_two]
      simp [show ((-2 : K) - 2) = -(4 : K) by ring]
    rw [← ExtendedSV.inv_rat_smul_rat_smul (K := K) (by norm_num : (2⁻¹ : ℚ) ≠ 0) (hvCL K),
      ← hbr]
    exact S.smul_mem _ (S.add_mem (S.lie_mem (hL_all 2) (hL_all (-2))) (S.smul_mem _ hL0))
  have hN_ne0 : ∀ n : ℤ, n ≠ 0 → hvN K n ∈ S := fun n hn ↦ by
    have hbr : ⁅hvL K (n - 1), hvN K 1⁆ = hvN K n := by
      rw [lie_hvL_hvN, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp [sub_add_cancel]
    exact hbr ▸ S.lie_mem (hL_all (n - 1)) hN1
  have hN0 : hvN K 0 ∈ S := by
    have hbr : ⁅hvL K 1, hvN K (-1)⁆ = -hvN K 0 := by
      rw [lie_hvL_hvN, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp
    rw [← neg_neg (hvN K 0), ← hbr]
    exact S.neg_mem (S.lie_mem (hL_all 1) (hN_ne0 (-1) (by omega)))
  have hN_all : ∀ n : ℤ, hvN K n ∈ S := fun n ↦ if hn : n = 0 then hn ▸ hN0 else hN_ne0 n hn
  have hCLN : hvCLN K ∈ S := by
    have hbr : ⁅hvL K 2, hvN K (-2)⁆ + (2 : K) • hvN K 0 = ((2 : ℤ) : K) • hvCLN K := by
      rw [lie_hvL_hvN, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp
    rw [← ExtendedSV.inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) (hvCLN K),
      ← hbr]
    exact S.smul_mem _ (S.add_mem (S.lie_mem (hL_all 2) (hN_all (-2))) (S.smul_mem _ hN0))
  have hCN : hvCN K ∈ S :=
    (show ⁅hvN K (-1), hvN K 1⁆ = hvCN K by
      rw [lie_hvN_hvN, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp) ▸
      S.lie_mem (hN_all (-1)) hN1
  rw [eq_top_iff]; intro x _
  rw [eq_sum_generators x, Finsupp.sum, Finsupp.sum]
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (sum_mem fun n _ ↦ S.smul_mem _ (hL_all n))
    (sum_mem fun n _ ↦ S.smul_mem _ (hN_all n)))
    (S.smul_mem _ hCL)) (S.smul_mem _ hCLN)) (S.smul_mem _ hCN)

/-- `TwistedHV K` is perfect: `derivedSeries K (TwistedHV K) 1 = ⊤`. -/
theorem derivedSeries_one_hv_eq_top :
    LieAlgebra.derivedSeries K (TwistedHV K) 1 = ⊤ := by
  set D := LieAlgebra.derivedSeries K (TwistedHV K) 1
  have hmem : ∀ u v : TwistedHV K, ⁅u, v⁆ ∈ D :=
    fun u v ↦ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
  have hL0 : hvL K 0 ∈ D := by
    have hbr : ⁅hvL K (-1), hvL K 1⁆ = ((2 : ℤ) : K) • hvL K 0 := by
      rw [lie_hvL_hvL, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      simp; congr 1; norm_num
    rw [← ExtendedSV.inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) (hvL K 0), ← hbr]
    exact D.smul_mem _ (hmem _ _)
  have hL_ne : ∀ k : ℤ, k ≠ 0 → hvL K k ∈ D := fun k hk ↦ by
    have hbr : ⁅hvL K 0, hvL K k⁆ = (k : K) • hvL K k := by
      rw [lie_hvL_hvL, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp
    rw [← ExtendedSV.inv_rat_smul_int_smul (K := K) hk (hvL K k), ← hbr]
    exact D.smul_mem _ (hmem _ _)
  have hN1 : hvN K 1 ∈ D := by
    simpa [lie_hvL_hvN] using hmem (hvL K 0) (hvN K 1)
  have hS : LieSubalgebra.lieSpan K (TwistedHV K)
      {hvL K (-2), hvL K (-1), hvL K 1, hvL K 2, hvN K 1} ≤ D.toLieSubalgebra := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact hL_ne (-2) (by omega)
    · exact hL_ne (-1) (by omega)
    · exact hL_ne 1 (by omega)
    · exact hL_ne 2 (by omega)
    · exact hN1
  rw [lieSpan_hv_eq_top] at hS
  exact eq_top_iff.mpr fun x hx ↦ hS (LieSubalgebra.mem_top x)

end GradingAndGeneration

end TwistedHV

/-! ### 3. Gradings and Generation of `ExtendedSV K` -/

namespace ExtendedSV

section GradingAndGeneration

variable (K : Type*) [CommRing K]

/-- Scaled `ℤ`-grading of the $\frac{1}{2}\mathbb{Z}$-grading on `ExtendedSV K`
(`main.tex:543-553`): `L_n, M_n, N_n` sit in even degree `2 * n`, `Y_{n+1/2}` sits in odd degree
`2 * n + 1`, and `C_L, C_{LN}, C_N` sit in degree `0`. -/
noncomputable def esvGrading (k : ℤ) : Submodule K (ExtendedSV K) where
  carrier := {x | (∀ m : ℤ, 2 * m ≠ k → x.modeL m = 0 ∧ x.modeM m = 0 ∧ x.modeN m = 0) ∧
    (∀ m : ℤ, 2 * m + 1 ≠ k → x.modeY m = 0) ∧
    (k ≠ 0 → x.centralL = 0 ∧ x.centralLN = 0 ∧ x.centralN = 0)}
  zero_mem' := ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  add_mem' hx hy := ⟨fun m hm ↦ ⟨by simp [(hx.1 m hm).1, (hy.1 m hm).1],
    by simp [(hx.1 m hm).2.1, (hy.1 m hm).2.1], by simp [(hx.1 m hm).2.2, (hy.1 m hm).2.2]⟩,
    fun m hm ↦ by simp [hx.2.1 m hm, hy.2.1 m hm],
    fun hk ↦ ⟨by simp [(hx.2.2 hk).1, (hy.2.2 hk).1], by simp [(hx.2.2 hk).2.1, (hy.2.2 hk).2.1],
      by simp [(hx.2.2 hk).2.2, (hy.2.2 hk).2.2]⟩⟩
  smul_mem' _ _ hx := ⟨fun m hm ↦ ⟨by simp [(hx.1 m hm).1],
    by simp [(hx.1 m hm).2.1], by simp [(hx.1 m hm).2.2]⟩,
    fun m hm ↦ by simp [hx.2.1 m hm],
    fun hk ↦ ⟨by simp [(hx.2.2 hk).1], by simp [(hx.2.2 hk).2.1], by simp [(hx.2.2 hk).2.2]⟩⟩

variable {K}

/-- Membership characterization for `ExtendedSV.esvGrading K k`. -/
theorem mem_esvGrading_iff {k : ℤ} {x : ExtendedSV K} :
    x ∈ esvGrading K k ↔
      (∀ m : ℤ, 2 * m ≠ k → x.modeL m = 0 ∧ x.modeM m = 0 ∧ x.modeN m = 0) ∧
        (∀ m : ℤ, 2 * m + 1 ≠ k → x.modeY m = 0) ∧
        (k ≠ 0 → x.centralL = 0 ∧ x.centralLN = 0 ∧ x.centralN = 0) := Iff.rfl

@[simp] theorem esvL_mem_esvGrading (n : ℤ) : esvL K n ∈ esvGrading K (2 * n) :=
  ⟨fun m hm ↦ ⟨by rw [esvL_modeL, Finsupp.single_eq_of_ne (by omega)], by simp, by simp⟩,
    fun _ _ ↦ by simp, fun _ ↦ ⟨by simp, by simp, by simp⟩⟩

@[simp] theorem esvM_mem_esvGrading (n : ℤ) : esvM K n ∈ esvGrading K (2 * n) :=
  ⟨fun m hm ↦ ⟨by simp, by rw [esvM_modeM, Finsupp.single_eq_of_ne (by omega)], by simp⟩,
    fun _ _ ↦ by simp, fun _ ↦ ⟨by simp, by simp, by simp⟩⟩

@[simp] theorem esvN_mem_esvGrading (n : ℤ) : esvN K n ∈ esvGrading K (2 * n) :=
  ⟨fun m hm ↦ ⟨by simp, by simp, by rw [esvN_modeN, Finsupp.single_eq_of_ne (by omega)]⟩,
    fun _ _ ↦ by simp, fun _ ↦ ⟨by simp, by simp, by simp⟩⟩

@[simp] theorem esvY_mem_esvGrading (n : ℤ) : esvY K n ∈ esvGrading K (2 * n + 1) :=
  ⟨fun _ _ ↦ ⟨by simp, by simp, by simp⟩,
    fun m hm ↦ by rw [esvY_modeY, Finsupp.single_eq_of_ne (by omega)],
    fun _ ↦ ⟨by simp, by simp, by simp⟩⟩

@[simp] theorem esvCL_mem_esvGrading : esvCL K ∈ esvGrading K 0 :=
  ⟨fun _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ ↦ by simp, fun hk ↦ absurd rfl hk⟩

@[simp] theorem esvCLN_mem_esvGrading : esvCLN K ∈ esvGrading K 0 :=
  ⟨fun _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ ↦ by simp, fun hk ↦ absurd rfl hk⟩

@[simp] theorem esvCN_mem_esvGrading : esvCN K ∈ esvGrading K 0 :=
  ⟨fun _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ ↦ by simp, fun hk ↦ absurd rfl hk⟩

variable (K) in
/-- Direct-sum decomposition linear map for `ExtendedSV.esvGrading K`. -/
noncomputable def esvDecomp : ExtendedSV K →ₗ[K] ⨁ k : ℤ, esvGrading K k where
  toFun x :=
    x.modeL.sum (fun n r ↦ esvLof (esvGrading K) (2 * n) (esvL K n) (esvL_mem_esvGrading n) r) +
    x.modeM.sum (fun n r ↦ esvLof (esvGrading K) (2 * n) (esvM K n) (esvM_mem_esvGrading n) r) +
    x.modeN.sum (fun n r ↦ esvLof (esvGrading K) (2 * n) (esvN K n) (esvN_mem_esvGrading n) r) +
    x.modeY.sum
      (fun n r ↦ esvLof (esvGrading K) (2 * n + 1) (esvY K n) (esvY_mem_esvGrading n) r) +
    esvLof (esvGrading K) 0 (esvCL K) esvCL_mem_esvGrading x.centralL +
    esvLof (esvGrading K) 0 (esvCLN K) esvCLN_mem_esvGrading x.centralLN +
    esvLof (esvGrading K) 0 (esvCN K) esvCN_mem_esvGrading x.centralN
  map_add' x y := by
    simp only [add_modeL, add_modeM, add_modeN, add_modeY, add_centralL, add_centralLN,
      add_centralN, finsupp_sum_esvLof_add, esvLof_add]; abel
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_modeL, smul_modeM, smul_modeN, smul_modeY,
      smul_centralL, smul_centralLN, smul_centralN, finsupp_sum_esvLof_smul, smul_eq_mul,
      esvLof_mul, smul_add]

private lemma esvDecomp_esvL (n : ℤ) : esvDecomp K (esvL K n) =
    DirectSum.lof K ℤ (fun k ↦ esvGrading K k) (2 * n) ⟨esvL K n, esvL_mem_esvGrading n⟩ := by
  dsimp [esvDecomp]; simp [esvLof_zero, esvLof_one]

private lemma esvDecomp_esvM (n : ℤ) : esvDecomp K (esvM K n) =
    DirectSum.lof K ℤ (fun k ↦ esvGrading K k) (2 * n) ⟨esvM K n, esvM_mem_esvGrading n⟩ := by
  dsimp [esvDecomp]; simp [esvLof_zero, esvLof_one]

private lemma esvDecomp_esvN (n : ℤ) : esvDecomp K (esvN K n) =
    DirectSum.lof K ℤ (fun k ↦ esvGrading K k) (2 * n) ⟨esvN K n, esvN_mem_esvGrading n⟩ := by
  dsimp [esvDecomp]; simp [esvLof_zero, esvLof_one]

private lemma esvDecomp_esvY (n : ℤ) : esvDecomp K (esvY K n) = DirectSum.lof K ℤ
    (fun k ↦ esvGrading K k) (2 * n + 1) ⟨esvY K n, esvY_mem_esvGrading n⟩ := by
  dsimp [esvDecomp]; simp [esvLof_zero, esvLof_one]

private lemma esvDecomp_esvCL : esvDecomp K (esvCL K) =
    DirectSum.lof K ℤ (fun k ↦ esvGrading K k) 0 ⟨esvCL K, esvCL_mem_esvGrading⟩ := by
  dsimp [esvDecomp]; simp [esvLof_zero, esvLof_one]

private lemma esvDecomp_esvCLN : esvDecomp K (esvCLN K) =
    DirectSum.lof K ℤ (fun k ↦ esvGrading K k) 0 ⟨esvCLN K, esvCLN_mem_esvGrading⟩ := by
  dsimp [esvDecomp]; simp [esvLof_zero, esvLof_one]

private lemma esvDecomp_esvCN : esvDecomp K (esvCN K) =
    DirectSum.lof K ℤ (fun k ↦ esvGrading K k) 0 ⟨esvCN K, esvCN_mem_esvGrading⟩ := by
  dsimp [esvDecomp]; simp [esvLof_zero, esvLof_one]

private lemma esvDecomp_left_inv (x : ExtendedSV K) :
    DirectSum.coeLinearMap (esvGrading K) (esvDecomp K x) = x := by
  suffices h : (DirectSum.coeLinearMap (esvGrading K)).comp (esvDecomp K) = LinearMap.id from
    DFunLike.congr_fun h x
  refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_ <;>
    simp [esvDecomp_esvL, esvDecomp_esvM, esvDecomp_esvN, esvDecomp_esvY, esvDecomp_esvCL,
      esvDecomp_esvCLN, esvDecomp_esvCN]

private lemma esvDecomp_right_inv (y : ⨁ k : ℤ, esvGrading K k) :
    esvDecomp K (DirectSum.coeLinearMap (esvGrading K) y) = y := by
  suffices h : (esvDecomp K).comp (DirectSum.coeLinearMap (esvGrading K)) = LinearMap.id from
    DFunLike.congr_fun h y
  refine DirectSum.linearMap_ext K fun k ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  obtain ⟨hLMN, hY, hC⟩ := mem_esvGrading_iff.mp hv
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · by_cases hn : n = 0
    · subst hn
      have h20 : (2 * 0 : ℤ) = 0 := by omega
      have hidx : ∀ {a b : ℤ} (h : a = b) (u : ExtendedSV K) (hu : u ∈ esvGrading K a),
          DirectSum.lof K ℤ (fun k ↦ esvGrading K k) a ⟨u, hu⟩ =
            DirectSum.lof K ℤ (fun k ↦ esvGrading K k) b ⟨u, h ▸ hu⟩ := fun h u hu ↦ by
        subst h; rfl
      have hv_eq : v = v.modeL 0 • esvL K 0 + v.modeM 0 • esvM K 0 + v.modeN 0 • esvN K 0 +
          v.centralL • esvCL K + v.centralLN • esvCLN K + v.centralN • esvCN K := by
        refine ExtendedSV.ext
          (by simpa using eq_smul_single_of_ne_zero fun m hm ↦ (hLMN m (by omega)).1)
          (by simpa using eq_smul_single_of_ne_zero fun m hm ↦ (hLMN m (by omega)).2.1)
          (by simpa using eq_smul_single_of_ne_zero fun m hm ↦ (hLMN m (by omega)).2.2)
          (Finsupp.ext fun m ↦ by simp [hY m (by omega)]) (by simp) (by simp) (by simp)
      conv_lhs => rw [hv_eq]
      rw [map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        map_smul, map_smul, esvDecomp_esvL, hidx h20, esvDecomp_esvM, hidx h20,
        esvDecomp_esvN, hidx h20, esvDecomp_esvCL, esvDecomp_esvCLN, esvDecomp_esvCN,
        ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul,
        ← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
      conv_rhs => rw [hidx h20]
      congr 1; exact Subtype.ext hv_eq.symm
    · obtain ⟨hcL, hcLN, hcN⟩ := hC (by omega)
      have hv_eq : v = v.modeL n • esvL K n + v.modeM n • esvM K n + v.modeN n • esvN K n := by
        refine ExtendedSV.ext
          (by simpa using eq_smul_single_of_ne_zero fun m hm ↦ (hLMN m (by omega)).1)
          (by simpa using eq_smul_single_of_ne_zero fun m hm ↦ (hLMN m (by omega)).2.1)
          (by simpa using eq_smul_single_of_ne_zero fun m hm ↦ (hLMN m (by omega)).2.2)
          (Finsupp.ext fun m ↦ by simp [hY m (by omega)]) (by simp [hcL]) (by simp [hcLN])
          (by simp [hcN])
      conv_lhs => rw [hv_eq]
      rw [map_add, map_add, map_smul, map_smul, map_smul, esvDecomp_esvL, esvDecomp_esvM,
        esvDecomp_esvN, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1; exact Subtype.ext hv_eq.symm
  · obtain ⟨hcL, hcLN, hcN⟩ := hC (by omega)
    have hv_eq : v = v.modeY n • esvY K n := by
      refine ExtendedSV.ext (Finsupp.ext fun m ↦ by simp [(hLMN m (by omega)).1])
        (Finsupp.ext fun m ↦ by simp [(hLMN m (by omega)).2.1])
        (Finsupp.ext fun m ↦ by simp [(hLMN m (by omega)).2.2])
        (by simpa using eq_smul_single_of_ne_zero fun m hm ↦ hY m (by omega))
        (by simp [hcL]) (by simp [hcLN]) (by simp [hcN])
    conv_lhs => rw [hv_eq]
    rw [map_smul, esvDecomp_esvY, ← map_smul]; congr 1; exact Subtype.ext hv_eq.symm

variable [Algebra ℚ K] in
/-- Canonical `GradedLieAlgebra` instance on `ExtendedSV K` for `esvGrading K`. -/
noncomputable instance instGradedLieAlgebraEsvGrading : GradedLieAlgebra (esvGrading K) where
  decompose' := esvDecomp K
  left_inv x := by rw [esv_coeAddMonoidHom_apply]; exact esvDecomp_left_inv x
  right_inv y := by exact esvDecomp_right_inv y
  bracket_mem {i j x y} hx hy := by
    rw [vadd_eq_add]
    obtain ⟨hxLMN, hxY, _⟩ := mem_esvGrading_iff.mp hx
    obtain ⟨hyLMN, hyY, _⟩ := mem_esvGrading_iff.mp hy
    have hxL := support_subset_prop fun a ha ↦ (hxLMN a ha).1
    have hxM := support_subset_prop fun a ha ↦ (hxLMN a ha).2.1
    have hxN := support_subset_prop fun a ha ↦ (hxLMN a ha).2.2
    have hxY' := support_subset_prop hxY
    have hyL := support_subset_prop fun a ha ↦ (hyLMN a ha).1
    have hyM := support_subset_prop fun a ha ↦ (hyLMN a ha).2.1
    have hyN := support_subset_prop fun a ha ↦ (hyLMN a ha).2.2
    have hyY' := support_subset_prop hyY
    let S := esvGrading K (i + j)
    have mem_S : ∀ {k : ℤ} {z : ExtendedSV K}, k = i + j → z ∈ esvGrading K k → z ∈ S :=
      fun hk hz ↦ by dsimp only [S]; rwa [← hk]
    change ⁅x, y⁆ ∈ S
    have hL_right : ∀ m : ℤ, 2 * m = i → ⁅esvL K m, y⁆ ∈ S := fun m hm ↦ by
      conv => arg 2; rw [eq_sum_generators y]
      simp only [lie_add, lie_smul, lie_esvCL_right, lie_esvCLN_right, lie_esvCN_right, smul_zero,
        add_zero, Finsupp.sum, lie_sum]
      refine S.add_mem (S.add_mem (S.add_mem
        (S.sum_mem fun n hn ↦ S.smul_mem _ (by
          have hij : 2 * (m + n) = i + j := by have := hyL n hn; omega
          rw [lie_esvL_esvL]
          refine S.add_mem (S.smul_mem _ (mem_S hij (esvL_mem_esvGrading _))) ?_
          split_ifs with h0
          · exact S.smul_mem _ (mem_S (by omega) esvCL_mem_esvGrading)
          · rw [zero_smul]; exact S.zero_mem))
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvL_esvM K m n).symm ▸
          S.smul_mem _ (mem_S (by have := hyM n hn; omega) (esvM_mem_esvGrading _)))))
        (S.sum_mem fun n hn ↦ S.smul_mem _ (by
          have hij : 2 * (m + n) = i + j := by have := hyN n hn; omega
          rw [lie_esvL_esvN]
          refine S.add_mem (S.smul_mem _ (mem_S hij (esvN_mem_esvGrading _))) ?_
          split_ifs with h0
          · exact S.smul_mem _ (mem_S (by omega) esvCLN_mem_esvGrading)
          · rw [zero_smul]; exact S.zero_mem)))
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvL_esvY K m n).symm ▸
          S.smul_mem _ (mem_S (by have := hyY' n hn; omega) (esvY_mem_esvGrading _))))
    have hM_right : ∀ m : ℤ, 2 * m = i → ⁅esvM K m, y⁆ ∈ S := fun m hm ↦ by
      conv => arg 2; rw [eq_sum_generators y]
      simp only [lie_add, lie_smul, lie_esvCL_right, lie_esvCLN_right, lie_esvCN_right, smul_zero,
        add_zero, Finsupp.sum, lie_sum]
      refine S.add_mem (S.add_mem (S.add_mem
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvM_esvL K m n).symm ▸
          S.smul_mem _ (mem_S (by have := hyL n hn; omega) (esvM_mem_esvGrading _))))
        (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvM_esvM K m n).symm ▸ S.zero_mem)))
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvM_esvN K m n).symm ▸
          S.smul_mem _ (mem_S (by have := hyN n hn; omega) (esvM_mem_esvGrading _)))))
        (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvM_esvY K m n).symm ▸ S.zero_mem))
    have hN_right : ∀ m : ℤ, 2 * m = i → ⁅esvN K m, y⁆ ∈ S := fun m hm ↦ by
      conv => arg 2; rw [eq_sum_generators y]
      simp only [lie_add, lie_smul, lie_esvCL_right, lie_esvCLN_right, lie_esvCN_right, smul_zero,
        add_zero, Finsupp.sum, lie_sum]
      refine S.add_mem (S.add_mem (S.add_mem
        (S.sum_mem fun n hn ↦ S.smul_mem _ (by
          have hij : 2 * (m + n) = i + j := by have := hyL n hn; omega
          rw [lie_esvN_esvL]
          refine S.add_mem (S.smul_mem _ (mem_S hij (esvN_mem_esvGrading _))) ?_
          split_ifs with h0
          · exact S.smul_mem _ (mem_S (by omega) esvCLN_mem_esvGrading)
          · rw [neg_zero, zero_smul]; exact S.zero_mem))
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvN_esvM K m n).symm ▸
          S.smul_mem _ (mem_S (by have := hyM n hn; omega) (esvM_mem_esvGrading _)))))
        (S.sum_mem fun n hn ↦ S.smul_mem _ (by
          have hij : 2 * (m + n) = i + j := by have := hyN n hn; omega
          rw [lie_esvN_esvN]
          split_ifs with h0
          · exact S.smul_mem _ (mem_S (by omega) esvCN_mem_esvGrading)
          · rw [zero_smul]; exact S.zero_mem)))
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvN_esvY K m n).symm ▸
          mem_S (by have := hyY' n hn; omega) (esvY_mem_esvGrading _)))
    have hY_right : ∀ m : ℤ, 2 * m + 1 = i → ⁅esvY K m, y⁆ ∈ S := fun m hm ↦ by
      conv => arg 2; rw [eq_sum_generators y]
      simp only [lie_add, lie_smul, lie_esvCL_right, lie_esvCLN_right, lie_esvCN_right, smul_zero,
        add_zero, Finsupp.sum, lie_sum]
      refine S.add_mem (S.add_mem (S.add_mem
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvY_esvL K m n).symm ▸
          S.smul_mem _ (mem_S (by have := hyL n hn; omega) (esvY_mem_esvGrading _))))
        (S.sum_mem fun n _ ↦ S.smul_mem _ ((lie_esvY_esvM K m n).symm ▸ S.zero_mem)))
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvY_esvN K m n).symm ▸
          S.neg_mem (mem_S (by have := hyN n hn; omega) (esvY_mem_esvGrading _)))))
        (S.sum_mem fun n hn ↦ S.smul_mem _ ((lie_esvY_esvY K m n).symm ▸
          S.smul_mem _ (mem_S (by have := hyY' n hn; omega) (esvM_mem_esvGrading _))))
    conv => arg 2; rw [eq_sum_generators x]
    simp only [add_lie, smul_lie, lie_esvCL_left, lie_esvCLN_left, lie_esvCN_left, smul_zero,
      add_zero, Finsupp.sum, sum_lie]
    exact S.add_mem (S.add_mem
      (S.add_mem (S.sum_mem fun m hm ↦ S.smul_mem _ (hL_right m (hxL m hm)))
        (S.sum_mem fun m hm ↦ S.smul_mem _ (hM_right m (hxM m hm))))
      (S.sum_mem fun m hm ↦ S.smul_mem _ (hN_right m (hxN m hm))))
      (S.sum_mem fun m hm ↦ S.smul_mem _ (hY_right m (hxY' m hm)))

variable (K) in
/-- `ZMod 2` parity coarsening of `esvGrading K`: even degree `0` contains `{L_n, M_n, N_n,
C_L, C_{LN}, C_N}` and odd degree `1` contains `{Y_{n+1/2}}` (`main.tex:659-663`). -/
noncomputable abbrev esvParityGrading : ZMod 2 → Submodule K (ExtendedSV K) :=
  parityGrading (esvGrading K)

@[simp] theorem esvL_mem_esvParityGrading (n : ℤ) : esvL K n ∈ esvParityGrading K 0 :=
  mem_parityGrading_zero_of_even _ ⟨n, by omega⟩ (esvL_mem_esvGrading n)
@[simp] theorem esvM_mem_esvParityGrading (n : ℤ) : esvM K n ∈ esvParityGrading K 0 :=
  mem_parityGrading_zero_of_even _ ⟨n, by omega⟩ (esvM_mem_esvGrading n)
@[simp] theorem esvN_mem_esvParityGrading (n : ℤ) : esvN K n ∈ esvParityGrading K 0 :=
  mem_parityGrading_zero_of_even _ ⟨n, by omega⟩ (esvN_mem_esvGrading n)
@[simp] theorem esvY_mem_esvParityGrading (n : ℤ) : esvY K n ∈ esvParityGrading K 1 :=
  mem_parityGrading_one_of_odd _ ⟨n, rfl⟩ (esvY_mem_esvGrading n)
@[simp] theorem esvCL_mem_esvParityGrading : esvCL K ∈ esvParityGrading K 0 :=
  mem_parityGrading_zero_of_even _ ⟨0, rfl⟩ esvCL_mem_esvGrading
@[simp] theorem esvCLN_mem_esvParityGrading : esvCLN K ∈ esvParityGrading K 0 :=
  mem_parityGrading_zero_of_even _ ⟨0, rfl⟩ esvCLN_mem_esvGrading
@[simp] theorem esvCN_mem_esvParityGrading : esvCN K ∈ esvParityGrading K 0 :=
  mem_parityGrading_zero_of_even _ ⟨0, rfl⟩ esvCN_mem_esvGrading

variable [Algebra ℚ K]

variable (K) in
private lemma esvL_signed_mem (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ n : ℕ, esvL K (s * ((n : ℤ) + 1)) ∈
      LieSubalgebra.lieSpan K (ExtendedSV K) {esvL K s, esvL K (2 * s)} := by
  set S := LieSubalgebra.lieSpan K (ExtendedSV K) {esvL K s, esvL K (2 * s)}
  have h1 : esvL K s ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have h2 : esvL K (2 * s) ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  intro n; induction n with
  | zero => simpa using h1
  | succ n ih =>
    cases n with
    | zero => simpa [mul_comm] using h2
    | succ k =>
      have hnz : s * ((k : ℤ) + 1) ≠ 0 := by rcases hs with rfl | rfl <;> omega
      have hadd : s + s * ((k : ℤ) + 2) ≠ 0 := by rcases hs with rfl | rfl <;> omega
      have hbr : ⁅esvL K s, esvL K (s * ((k : ℤ) + 2))⁆ =
          ((s * ((k : ℤ) + 1) : ℤ) : K) • esvL K (s * ((k : ℤ) + 3)) := by
        rw [lie_esvL_esvL, ite_eq_right_iff.mpr (fun h ↦ absurd h hadd), zero_smul, add_zero,
          show s + s * ((k : ℤ) + 2) = s * ((k : ℤ) + 3) by ring]
        congr 1; push_cast; ring
      have hmem : esvL K (s * ((k : ℤ) + 3)) ∈ S := by
        rw [← inv_rat_smul_int_smul (K := K) hnz (esvL K (s * ((k : ℤ) + 3))), ← hbr]
        exact S.smul_mem _ (S.lie_mem h1 (by simpa [add_assoc] using ih))
      simpa [add_assoc] using hmem

/-- `ExtendedSV K` is finitely generated as a `K`-Lie algebra by the 7 generators
`{esvL K (-2), esvL K (-1), esvL K 1, esvL K 2, esvN K 1, esvM K 1, esvY K 0}`. -/
theorem lieSpan_esv_eq_top :
    LieSubalgebra.lieSpan K (ExtendedSV K)
      {esvL K (-2), esvL K (-1), esvL K 1, esvL K 2, esvN K 1, esvM K 1, esvY K 0} = ⊤ := by
  set S := LieSubalgebra.lieSpan K (ExtendedSV K)
    {esvL K (-2), esvL K (-1), esvL K 1, esvL K 2, esvN K 1, esvM K 1, esvY K 0}
  have hLpos : LieSubalgebra.lieSpan K (ExtendedSV K) {esvL K 1, esvL K 2} ≤ S :=
    LieSubalgebra.lieSpan_le.mpr (by
      rintro _ (rfl | rfl) <;> exact LieSubalgebra.subset_lieSpan (by simp))
  have hLneg : LieSubalgebra.lieSpan K (ExtendedSV K) {esvL K (-1), esvL K (-2)} ≤ S :=
    LieSubalgebra.lieSpan_le.mpr (by
      rintro _ (rfl | rfl) <;> exact LieSubalgebra.subset_lieSpan (by simp))
  have hLm1 : esvL K (-1) ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hL1 : esvL K 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hN1 : esvN K 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hM1 : esvM K 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hY0 : esvY K 0 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hL0 : esvL K 0 ∈ S := by
    have hbr : ⁅esvL K (-1), esvL K 1⁆ = ((2 : ℤ) : K) • esvL K 0 := by
      rw [lie_esvL_esvL, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      simp; congr 1; norm_num
    rw [← inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) (esvL K 0), ← hbr]
    exact S.smul_mem _ (S.lie_mem hLm1 hL1)
  have hL_all : ∀ n : ℤ, esvL K n ∈ S := fun n ↦ by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [show n = (-1 : ℤ) * (((-n - 1).toNat : ℤ) + 1) by omega]
      simpa only [mul_neg_one] using hLneg (esvL_signed_mem K (-1) (Or.inr rfl) (-n - 1).toNat)
    · exact hL0
    · rw [show n = (1 : ℤ) * (((n - 1).toNat : ℤ) + 1) by omega]
      exact hLpos (esvL_signed_mem K 1 (Or.inl rfl) (n - 1).toNat)
  have hCL : esvCL K ∈ S := by
    have hbr : ⁅esvL K 2, esvL K (-2)⁆ + (4 : K) • esvL K 0 =
        algebraMap ℚ K (2⁻¹) • esvCL K := by
      rw [lie_esvL_esvL, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        LieAlgebra.Virasoro.centralCoeff_two]
      simp [show ((-2 : K) - 2) = -(4 : K) by ring]
    rw [← inv_rat_smul_rat_smul (K := K) (by norm_num : (2⁻¹ : ℚ) ≠ 0) (esvCL K), ← hbr]
    exact S.smul_mem _ (S.add_mem (S.lie_mem (hL_all 2) (hL_all (-2))) (S.smul_mem _ hL0))
  have hN_ne0 : ∀ n : ℤ, n ≠ 0 → esvN K n ∈ S := fun n hn ↦ by
    have hbr : ⁅esvL K (n - 1), esvN K 1⁆ = esvN K n := by
      rw [lie_esvL_esvN, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp [sub_add_cancel]
    exact hbr ▸ S.lie_mem (hL_all (n - 1)) hN1
  have hN0 : esvN K 0 ∈ S := by
    have hbr : ⁅esvL K 1, esvN K (-1)⁆ = -esvN K 0 := by
      rw [lie_esvL_esvN, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp
    rw [← neg_neg (esvN K 0), ← hbr]
    exact S.neg_mem (S.lie_mem (hL_all 1) (hN_ne0 (-1) (by omega)))
  have hN_all : ∀ n : ℤ, esvN K n ∈ S := fun n ↦ if hn : n = 0 then hn ▸ hN0 else hN_ne0 n hn
  have hCLN : esvCLN K ∈ S := by
    have hbr : ⁅esvL K 2, esvN K (-2)⁆ + (2 : K) • esvN K 0 = ((2 : ℤ) : K) • esvCLN K := by
      rw [lie_esvL_esvN, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp
    rw [← inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) (esvCLN K), ← hbr]
    exact S.smul_mem _ (S.add_mem (S.lie_mem (hL_all 2) (hN_all (-2))) (S.smul_mem _ hN0))
  have hCN : esvCN K ∈ S :=
    (show ⁅esvN K (-1), esvN K 1⁆ = esvCN K by
      rw [lie_esvN_esvN, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp) ▸
      S.lie_mem (hN_all (-1)) hN1
  have hM_all : ∀ n : ℤ, esvM K n ∈ S := fun n ↦
    (show ⁅esvL K (n - 1), esvM K 1⁆ = esvM K n by simp [sub_add_cancel]) ▸
      S.lie_mem (hL_all (n - 1)) hM1
  have hY_all : ∀ n : ℤ, esvY K n ∈ S := fun n ↦ by
    by_cases hn : n = 1
    · subst hn; exact (show ⁅esvN K 1, esvY K 0⁆ = esvY K 1 by simp) ▸ S.lie_mem hN1 hY0
    · have hq : ((0 : ℚ) + (1 - (n : ℤ)) / 2) ≠ 0 := by
        have h1 : (n : ℚ) ≠ 1 := by exact_mod_cast hn
        rw [zero_add]; intro h; apply h1; linarith
      rw [← inv_rat_smul_rat_smul (K := K) hq (esvY K n),
        ← show ⁅esvL K n, esvY K 0⁆ = algebraMap ℚ K ((0 : ℚ) + (1 - n) / 2) • esvY K n by simp]
      exact S.smul_mem _ (S.lie_mem (hL_all n) hY0)
  rw [eq_top_iff]; intro x _
  rw [eq_sum_generators x, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (sum_mem fun n _ ↦ S.smul_mem _ (hL_all n)) (sum_mem fun n _ ↦ S.smul_mem _ (hM_all n)))
    (sum_mem fun n _ ↦ S.smul_mem _ (hN_all n))) (sum_mem fun n _ ↦ S.smul_mem _ (hY_all n)))
    (S.smul_mem _ hCL)) (S.smul_mem _ hCLN)) (S.smul_mem _ hCN)

/-- `ExtendedSV K` is perfect: `derivedSeries K (ExtendedSV K) 1 = ⊤`. -/
theorem derivedSeries_one_esv_eq_top :
    LieAlgebra.derivedSeries K (ExtendedSV K) 1 = ⊤ := by
  set D := LieAlgebra.derivedSeries K (ExtendedSV K) 1
  have hmem : ∀ u v : ExtendedSV K, ⁅u, v⁆ ∈ D :=
    fun u v ↦ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
  have hL0 : esvL K 0 ∈ D := by
    have hbr : ⁅esvL K (-1), esvL K 1⁆ = ((2 : ℤ) : K) • esvL K 0 := by
      rw [lie_esvL_esvL, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      simp; congr 1; norm_num
    rw [← inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) (esvL K 0), ← hbr]
    exact D.smul_mem _ (hmem _ _)
  have hL_ne : ∀ k : ℤ, k ≠ 0 → esvL K k ∈ D := fun k hk ↦ by
    have hbr : ⁅esvL K 0, esvL K k⁆ = (k : K) • esvL K k := by
      rw [lie_esvL_esvL, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp
    rw [← inv_rat_smul_int_smul (K := K) hk (esvL K k), ← hbr]
    exact D.smul_mem _ (hmem _ _)
  have hS : LieSubalgebra.lieSpan K (ExtendedSV K)
      {esvL K (-2), esvL K (-1), esvL K 1, esvL K 2, esvN K 1, esvM K 1, esvY K 0} ≤
      D.toLieSubalgebra := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hL_ne (-2) (by omega)
    · exact hL_ne (-1) (by omega)
    · exact hL_ne 1 (by omega)
    · exact hL_ne 2 (by omega)
    · simpa [lie_esvL_esvN] using hmem (esvL K 0) (esvN K 1)
    · simpa [lie_esvL_esvM] using hmem (esvL K 0) (esvM K 1)
    · simpa [lie_esvN_esvY] using hmem (esvN K 0) (esvY K 0)
  rw [lieSpan_esv_eq_top] at hS
  exact eq_top_iff.mpr fun x _ ↦ hS (LieSubalgebra.mem_top x)

end GradingAndGeneration

end ExtendedSV

end Papers.arxiv_2408_14160
