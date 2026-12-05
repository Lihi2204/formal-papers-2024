module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Higuera, Armando Reyes, "Uniform
   and couniform dimensions of inverse polynomial modules over skew Ore polynomials",
   arXiv:2408.07073v1, https://arxiv.org/abs/2408.07073v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_07073.CouniformDimension

import Mathlib.Tactic.Ring

/-!
# Finite Dual-Number Counterexample over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$

This module constructs the finite counterexample on $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$
(`DualNumF2`) with $\sigma = \mathrm{id}$ and the $\mathbb{F}_2$-linear derivation
$\delta(a + b\varepsilon) = b \cdot 1$ (`dualNumF2Deriv`), showing that $R$ is right perfect,
$R[x^{-1}]_R$ is right Bass, $N = \varepsilon R \subseteq_s R_R$, and $R_R$ is hollow
(${\rm corank}(R_R) = 1$), whereas $N[x^{-1}]_A \nsubseteq_s R[x^{-1}]_A$, $R[x^{-1}]_A$ is not
hollow, and ${\rm corank}(R[x^{-1}]_A) = 2$. These witnesses feed the Section 4 counterexample
theorems in `Papers.«arxiv-2408.07073».DualAndErrata` (see `README.md#formalization-notes` #3).
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite

private theorem isSimpleModule_of_nontrivial_le_aux {R : Type*} [Ring R] {M : Type*}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Nontrivial M]
    (h : ∀ N : Submodule Rᵐᵒᵖ M, N = ⊥ ∨ N = ⊤) :
    IsSimpleModule Rᵐᵒᵖ M where
  exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
  eq_bot_or_eq_top := h

/-- Dual numbers `𝔽₂[ε]/(ε²)` over `ZMod 2` with elements `c0 + c1 ε` (`ε² = 0`). -/
@[ext]
structure DualNumF2 where
  /-- Constant (`1`) coefficient. -/
  c0 : ZMod 2
  /-- Infinitesimal (`ε`) coefficient. -/
  c1 : ZMod 2
  deriving DecidableEq

instance : CommRing DualNumF2 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
  neg x := ⟨-x.c0, -x.c1⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1⟩
  mul x y := ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0⟩
  nsmul n x := ⟨n • x.c0, n • x.c1⟩
  zsmul z x := ⟨z • x.c0, z • x.c1⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change (Int.ofNat n.succ) • a.c0 = ((n : ℤ) • a.c0) + a.c0; simp [Nat.cast_succ, add_smul]
    · change (Int.ofNat n.succ) • a.c1 = ((n : ℤ) • a.c1) + a.c1; simp [Nat.cast_succ, add_smul]
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n • a.c0 = -(((n + 1 : ℕ) : ℤ) • a.c0)
      rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.c1 = -(((n + 1 : ℕ) : ℤ) • a.c1)
      rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  left_distrib a b c := by
    ext
    · change a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring
    · change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring
  right_distrib a b c := by
    ext
    · change (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring
    · change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring
  zero_mul a := by
    ext
    · change (0 : ZMod 2) * a.c0 = 0; ring
    · change (0 : ZMod 2) * a.c1 + (0 : ZMod 2) * a.c0 = 0; ring
  mul_zero a := by
    ext
    · change a.c0 * (0 : ZMod 2) = 0; ring
    · change a.c0 * (0 : ZMod 2) + a.c1 * (0 : ZMod 2) = 0; ring
  mul_assoc a b c := by
    ext
    · change (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring
    · change (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring
  one_mul a := by
    ext
    · change (1 : ZMod 2) * a.c0 = a.c0; ring
    · change (1 : ZMod 2) * a.c1 + (0 : ZMod 2) * a.c0 = a.c1; ring
  mul_one a := by
    ext
    · change a.c0 * (1 : ZMod 2) = a.c0; ring
    · change a.c0 * (0 : ZMod 2) + a.c1 * (1 : ZMod 2) = a.c1; ring
  mul_comm a b := by
    ext
    · change a.c0 * b.c0 = b.c0 * a.c0; ring
    · change a.c0 * b.c1 + a.c1 * b.c0 = b.c0 * a.c1 + b.c1 * a.c0; ring
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ZMod 2) = (n : ZMod 2) + 1; simp
    · change (0 : ZMod 2) = 0 + 0; ring
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    ext
    · change (Int.negSucc n : ZMod 2) = -((n + 1 : ℕ) : ZMod 2); simp [Int.negSucc_eq]
    · change (0 : ZMod 2) = -(0 : ZMod 2); ring

instance : Nontrivial DualNumF2 :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg DualNumF2.c0 h)⟩⟩

private lemma zmod2_two_mul (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by
  revert a; decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma dualNumF2_sq_eq_one_of_c0_ne_zero {x : DualNumF2} (hx : x.c0 ≠ 0) :
    x * x = 1 := by
  have hx1 : x.c0 = 1 := (zmod2_eq_zero_or_one x.c0).resolve_left hx
  ext
  · change x.c0 * x.c0 = 1; rw [hx1]; rfl
  · change x.c0 * x.c1 + x.c1 * x.c0 = 0
    rw [hx1, one_mul, mul_one]
    exact zmod2_two_mul x.c1

private lemma dualNumF2_isUnit_iff (x : DualNumF2) : IsUnit x ↔ x.c0 ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ hc0 ↦ ?_, fun hc0 ↦ ?_⟩
  · have h1 : (u.1 * u.2).c0 = (1 : DualNumF2).c0 := congrArg DualNumF2.c0 u.val_inv
    change (u : DualNumF2).c0 * u.2.c0 = 1 at h1
    rw [hu, hc0, zero_mul] at h1
    exact zero_ne_one h1
  · exact ⟨⟨x, x, dualNumF2_sq_eq_one_of_c0_ne_zero hc0, dualNumF2_sq_eq_one_of_c0_ne_zero hc0⟩,
      rfl⟩

private lemma dualNumF2_mem_jacobson_iff (x : DualNumF2) :
    x ∈ Ring.jacobson DualNumF2 ↔ x.c0 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hc0
    have h1 : (1 : DualNumF2) ∈ Ring.jacobson DualNumF2 := by
      have hmem := (Ring.jacobson DualNumF2).mul_mem_left x hx
      rwa [dualNumF2_sq_eq_one_of_c0_ne_zero hc0] at hmem
    have hu0 := (Ring.mem_jacobson_iff.mp h1) 1
    rw [mul_one, dualNumF2_isUnit_iff] at hu0
    exact hu0 (zmod2_two_mul 1)
  · rw [Ring.mem_jacobson_iff]
    intro y
    rw [dualNumF2_isUnit_iff]
    change x.c0 * y.c0 + 1 ≠ 0
    rw [hx, zero_mul, zero_add]
    exact one_ne_zero

/-- The 4-element commutative Artinian local ring `DualNumF2 = 𝔽₂[ε]/(ε²)` is right perfect. -/
theorem isRightPerfectRing_dualNumF2 : IsRightPerfectRing DualNumF2 := by
  refine ⟨?_, ?_⟩
  · rw [IsSemisimpleRing, isSemisimpleModule_iff]
    refine ⟨fun I ↦ ?_⟩
    by_cases hI : I = ⊥
    · subst hI
      exact ⟨⊤, isCompl_bot_top⟩
    · have hItop : I = ⊤ := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hr_notMem : r ∉ Ring.jacobson DualNumF2 :=
          fun hm_mem ↦ hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm_mem)
        have hrc0 : r.c0 ≠ 0 := mt (dualNumF2_mem_jacobson_iff r).mpr hr_notMem
        have h1 : Ideal.Quotient.mk (Ring.jacobson DualNumF2) (1 : DualNumF2) ∈ I := by
          have hsmul := I.smul_mem r hxI
          change Ideal.Quotient.mk (Ring.jacobson DualNumF2) (r * r) ∈ I at hsmul
          rwa [dualNumF2_sq_eq_one_of_c0_ne_zero hrc0] at hsmul
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hw := I.smul_mem w h1
        change Ideal.Quotient.mk (Ring.jacobson DualNumF2) (w * 1) ∈ I at hw
        rwa [mul_one] at hw
      subst hItop
      exact ⟨⊥, isCompl_top_bot⟩
  · intro a
    refine ⟨1, ?_⟩
    have ha0 : (a 0 : DualNumF2).c0 = 0 := (dualNumF2_mem_jacobson_iff _).mp (a 0).2
    have ha1 : (a 1 : DualNumF2).c0 = 0 := (dualNumF2_mem_jacobson_iff _).mp (a 1).2
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.sub_zero,
      Nat.sub_self, mul_one]
    ext
    · change (a 1 : DualNumF2).c0 * (a 0 : DualNumF2).c0 = 0
      rw [ha1, zero_mul]
    · change (a 1 : DualNumF2).c0 * (a 0 : DualNumF2).c1 +
        (a 1 : DualNumF2).c1 * (a 0 : DualNumF2).c0 = 0
      rw [ha1, ha0, zero_mul, mul_zero, add_zero]

/-- Locally nilpotent `𝔽₂`-linear derivation `δ(a + b ε) = b · 1` on `DualNumF2` (`δ^[2] = 0`). -/
def dualNumF2Deriv :
    TauCeti.SigmaDerivation (RingEquiv.refl DualNumF2).toRingHom.toIntAlgHom where
  toLinearMap :=
    { toFun := fun x ↦ ⟨x.c1, 0⟩
      map_add' := fun x y ↦ by
        ext
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun z x ↦ by
        ext
        · rfl
        · change (0 : ZMod 2) = z • (0 : ZMod 2); simp }
  leibniz' x y := by
    ext
    · change x.c0 * y.c1 + x.c1 * y.c0 = x.c0 * y.c1 + x.c1 * y.c0; rfl
    · change (0 : ZMod 2) = (x.c0 * 0 + x.c1 * y.c1) + (x.c1 * y.c1 + 0 * y.c0)
      simp only [mul_zero, zero_mul, zero_add, add_zero]
      exact (zmod2_two_mul (x.c1 * y.c1)).symm
  map_one' := rfl

private lemma dualNumF2Deriv_apply (x : DualNumF2) : dualNumF2Deriv x = ⟨x.c1, 0⟩ := rfl

/-- `dualNumF2Deriv` is locally nilpotent (`δ^[2] = 0`). -/
theorem isLocallyNilpotent_dualNumF2Deriv : IsLocallyNilpotent dualNumF2Deriv :=
  fun x ↦ ⟨2, by decide, by
    rw [Function.iterate_succ_apply', Function.iterate_one, dualNumF2Deriv_apply,
      dualNumF2Deriv_apply]
    rfl⟩

/-- `dualNumF2Deriv` satisfies `IsSkewOreCompatible` with `σ = id`. -/
theorem isSkewOreCompatible_dualNumF2Deriv :
    IsSkewOreCompatible (RingEquiv.refl DualNumF2) dualNumF2Deriv :=
  isSkewOreCompatible_of_sigma_eq_refl dualNumF2Deriv

/-- `DualNumF2[x⁻¹]_R` is a right Bass `DualNumF2`-module. -/
theorem isBassModule_dualNumF2_inversePolyModule :
    let _ := InversePolyModule.moduleOpR (M := DualNumF2) (RingEquiv.refl DualNumF2)
      dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
    IsBassModule DualNumF2 (InversePolyModule DualNumF2 DualNumF2) := by
  let _ := InversePolyModule.moduleOpR (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
  exact isRightPerfectRing_dualNumF2.isBassModule

/-- The unique maximal right ideal `N = ε DualNumF2 = {0, ε}` of `DualNumF2`. -/
def dualNumF2MaxIdeal : Submodule DualNumF2ᵐᵒᵖ DualNumF2 where
  carrier := { x | x.c0 = 0 }
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x.c0 + y.c0 = 0; rw [hx, hy, add_zero]
  smul_mem' r {x} hx := by
    change (x * unop r).c0 = 0
    change x.c0 * (unop r).c0 = 0
    rw [hx, zero_mul]

private lemma dualNumF2_submodule_le_maxIdeal {L : Submodule DualNumF2ᵐᵒᵖ DualNumF2}
    (hL : L ≠ ⊤) : L ≤ dualNumF2MaxIdeal := by
  intro x hxL
  change x.c0 = 0
  by_contra hc0
  apply hL
  rw [eq_top_iff]
  intro y _
  have h1 : (1 : DualNumF2) ∈ L := by
    have hsmul := L.smul_mem (op x) hxL
    rwa [show op x • x = x * x from rfl, dualNumF2_sq_eq_one_of_c0_ne_zero hc0] at hsmul
  simpa using L.smul_mem (op y) h1

private lemma dualNumF2MaxIdeal_ne_top : dualNumF2MaxIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : DualNumF2) ∈ dualNumF2MaxIdeal := by rw [htop]; trivial
  exact one_ne_zero h1

/-- `dualNumF2MaxIdeal` is superfluous in `DualNumF2`. -/
theorem isSuperfluous_dualNumF2MaxIdeal : TauCeti.IsSuperfluous dualNumF2MaxIdeal :=
  TauCeti.isSuperfluous_iff.mpr fun L hsup ↦ by
    by_contra hL
    have hle : dualNumF2MaxIdeal ⊔ L ≤ dualNumF2MaxIdeal :=
      sup_le le_rfl (dualNumF2_submodule_le_maxIdeal hL)
    exact dualNumF2MaxIdeal_ne_top (top_unique (hsup ▸ hle))

/-- `DualNumF2` is a hollow right module over itself. -/
theorem isHollowModule_dualNumF2 : IsHollowModule DualNumF2 DualNumF2 :=
  ⟨inferInstance, fun L hL ↦ TauCeti.isSuperfluous_iff.mpr fun K hsup ↦ by
    by_contra hK
    have hle : L ⊔ K ≤ dualNumF2MaxIdeal :=
      sup_le (dualNumF2_submodule_le_maxIdeal hL) (dualNumF2_submodule_le_maxIdeal hK)
    exact dualNumF2MaxIdeal_ne_top (top_unique (hsup ▸ hle))⟩

private lemma dualNumF2_invDelta_apply (x : DualNumF2) :
    invDelta (RingEquiv.refl DualNumF2) dualNumF2Deriv x = ⟨x.c1, 0⟩ := by
  rw [invDelta_apply, RingEquiv.symm_refl, RingEquiv.refl_apply, dualNumF2Deriv_apply]
  ext
  · exact zmod2_neg_eq x.c1
  · exact zmod2_neg_eq 0

private lemma dualNumF2_wordSum (k i : ℕ) (r : DualNumF2) :
    wordSum (RingEquiv.refl DualNumF2) dualNumF2Deriv k i r =
      if i = k then r
      else if i + 1 = k then ⟨((k : ℕ) : ZMod 2) * r.c1, 0⟩
      else 0 := by
  induction k generalizing i with
  | zero =>
    cases i <;> simp
  | succ k ih =>
    cases i with
    | zero =>
      rw [wordSum_succ_zero, AddMonoidHom.comp_apply, ih 0, dualNumF2_invDelta_apply]
      rcases k with _ | _ | k
      · simp
      · simp; rfl
      · simp; rfl
    | succ j =>
      have hstep : wordSum (RingEquiv.refl DualNumF2) dualNumF2Deriv (k + 1) (j + 1) r =
          wordSum (RingEquiv.refl DualNumF2) dualNumF2Deriv k j r +
            invDelta (RingEquiv.refl DualNumF2) dualNumF2Deriv
              (wordSum (RingEquiv.refl DualNumF2) dualNumF2Deriv k (j + 1) r) := rfl
      rw [hstep, ih j, ih (j + 1), dualNumF2_invDelta_apply]
      by_cases hjk : j = k
      · subst hjk
        have hne2 : j + 2 ≠ j := by omega
        simp [hne2]; rfl
      · by_cases hjk1 : j + 1 = k
        · subst hjk1
          have hne : j + 1 ≠ j + 1 + 1 := by omega
          simp only [hjk, hne, ↓reduceIte]
          ext
          · change ((j + 1 : ℕ) : ZMod 2) * r.c1 + r.c1 = ((j + 1 + 1 : ℕ) : ZMod 2) * r.c1
            push_cast
            ring
          · exact add_zero 0
        · by_cases hjk2 : j + 1 + 1 = k
          · simp [hjk, hjk1, hjk2]; rfl
          · simp [hjk, hjk1, hjk2]; rfl

private lemma dualNumF2_rsmulR_coeff (f : InversePolyModule DualNumF2 DualNumF2)
    (r : DualNumF2) (i : ℕ) :
    (InversePolyModule.rsmulR (RingEquiv.refl DualNumF2) dualNumF2Deriv f r).coeff i =
      f.coeff i * r + f.coeff (i + 1) * ⟨((i + 1 : ℕ) : ZMod 2) * r.c1, 0⟩ := by
  rw [← InversePolyModule.sum_monomial_eq f]
  induction f.toFinsupp.support using Finset.induction_on with
  | empty =>
    simp [InversePolyModule.rsmulR_zero_left]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, InversePolyModule.add_rsmulR, InversePolyModule.coeff_add,
      InversePolyModule.coeff_add, InversePolyModule.coeff_add, add_mul, add_mul, ih]
    have hmon :
        (InversePolyModule.rsmulR (RingEquiv.refl DualNumF2) dualNumF2Deriv
            (InversePolyModule.monomial k (f.coeff k)) r).coeff i =
          (InversePolyModule.monomial (R := DualNumF2) k (f.coeff k)).coeff i * r +
            (InversePolyModule.monomial (R := DualNumF2) k (f.coeff k)).coeff (i + 1) *
              ⟨((i + 1 : ℕ) : ZMod 2) * r.c1, 0⟩ := by
      rw [InversePolyModule.monomial_rsmulR, InversePolyModule.coeff_sum]
      by_cases hik : i ≤ k
      · rw [Finset.sum_eq_single i
          (fun u _ hu ↦ InversePolyModule.coeff_monomial_of_ne u _ hu)
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)) hnot),
          InversePolyModule.coeff_monomial_self, dualNumF2_wordSum]
        by_cases heq : i = k
        · subst heq
          simp [InversePolyModule.coeff_monomial_of_ne i _ (by omega : i ≠ i + 1)]
        · by_cases heq1 : i + 1 = k
          · subst heq1
            simp [InversePolyModule.coeff_monomial_of_ne (i + 1) _ (by omega : i + 1 ≠ i)]
          · have hne1 : k ≠ i := Ne.symm heq
            have hne2 : k ≠ i + 1 := Ne.symm heq1
            simp [heq, heq1, InversePolyModule.coeff_monomial_of_ne k _ hne1,
              InversePolyModule.coeff_monomial_of_ne k _ hne2]
      · rw [Finset.sum_eq_zero fun u hu ↦
          InversePolyModule.coeff_monomial_of_ne u _
            (by have := Finset.mem_range.mp hu; omega)]
        have hne1 : k ≠ i := by omega
        have hne2 : k ≠ i + 1 := by omega
        simp [InversePolyModule.coeff_monomial_of_ne k _ hne1,
          InversePolyModule.coeff_monomial_of_ne k _ hne2]
    rw [hmon]
    abel

private lemma rsmulXPow_coeff_eq {R₀ M₀ : Type*} [AddCommGroup M₀]
    (f : InversePolyModule R₀ M₀) (j i : ℕ) :
    (InversePolyModule.rsmulXPow f j).coeff i = f.coeff (i + j) := by
  rw [← InversePolyModule.sum_monomial_eq f]
  induction f.toFinsupp.support using Finset.induction_on with
  | empty => simp [InversePolyModule.rsmulXPow_zero_left]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, InversePolyModule.add_rsmulXPow, InversePolyModule.coeff_add,
      InversePolyModule.coeff_add, ih]
    congr 1
    rw [InversePolyModule.monomial_rsmulXPow]
    split_ifs with hjk
    · by_cases hki : k - j = i
      · have hkij : k = i + j := by omega
        rw [hki, InversePolyModule.coeff_monomial_self, hkij,
          InversePolyModule.coeff_monomial_self]
      · have hkij : k ≠ i + j := by omega
        rw [InversePolyModule.coeff_monomial_of_ne _ _ hki,
          InversePolyModule.coeff_monomial_of_ne _ _ hkij]
    · have hkij : k ≠ i + j := by omega
      simp [InversePolyModule.coeff_monomial_of_ne _ _ hkij]

/-- Parity-shifted degree functional `(f.coeff k).c0 + (f.coeff (k + 1)).c1` on `DualNumF2[x⁻¹]`. -/
def dualNumF2Theta (f : InversePolyModule DualNumF2 DualNumF2) (k : ℕ) : ZMod 2 :=
  (f.coeff k).c0 + (f.coeff (k + 1)).c1

private lemma dualNumF2Theta_zero (k : ℕ) : dualNumF2Theta 0 k = 0 := rfl

private lemma dualNumF2Theta_add (f g : InversePolyModule DualNumF2 DualNumF2) (k : ℕ) :
    dualNumF2Theta (f + g) k = dualNumF2Theta f k + dualNumF2Theta g k := by
  change (f.coeff k).c0 + (g.coeff k).c0 + ((f.coeff (k + 1)).c1 + (g.coeff (k + 1)).c1) = _
  unfold dualNumF2Theta
  ring

private lemma dualNumF2Theta_neg (f : InversePolyModule DualNumF2 DualNumF2) (k : ℕ) :
    dualNumF2Theta (-f) k = -dualNumF2Theta f k := by
  change -(f.coeff k).c0 + -(f.coeff (k + 1)).c1 = -((f.coeff k).c0 + (f.coeff (k + 1)).c1)
  ring

private lemma dualNumF2Theta_sub (f g : InversePolyModule DualNumF2 DualNumF2) (k : ℕ) :
    dualNumF2Theta (f - g) k = dualNumF2Theta f k - dualNumF2Theta g k := by
  rw [sub_eq_add_neg, dualNumF2Theta_add, dualNumF2Theta_neg, ← sub_eq_add_neg]

private lemma dualNumF2Theta_rsmulXPow (f : InversePolyModule DualNumF2 DualNumF2) (d k : ℕ) :
    dualNumF2Theta (InversePolyModule.rsmulXPow f d) k = dualNumF2Theta f (k + d) := by
  simp only [dualNumF2Theta, rsmulXPow_coeff_eq]
  have hexp : k + 1 + d = k + d + 1 := by omega
  rw [hexp]

private lemma dualNumF2Theta_rsmulR (f : InversePolyModule DualNumF2 DualNumF2)
    (r : DualNumF2) (k : ℕ) :
    dualNumF2Theta (InversePolyModule.rsmulR (RingEquiv.refl DualNumF2) dualNumF2Deriv f r) k =
      dualNumF2Theta f k * r.c0 +
        dualNumF2Theta f (k + 1) * (((k + 2 : ℕ) : ZMod 2) * r.c1) := by
  simp only [dualNumF2Theta, dualNumF2_rsmulR_coeff]
  change ((f.coeff k).c0 * r.c0 +
      ((f.coeff (k + 1)).c0 * (((k + 1 : ℕ) : ZMod 2) * r.c1))) +
    (((f.coeff (k + 1)).c0 * r.c1 + (f.coeff (k + 1)).c1 * r.c0) +
      (0 + (f.coeff (k + 2)).c1 * (((k + 2 : ℕ) : ZMod 2) * r.c1))) = _
  have hcast : ((k + 2 : ℕ) : ZMod 2) = ((k + 1 : ℕ) : ZMod 2) + 1 := by push_cast; ring
  rw [hcast]
  ring

/-- The proper right `A`-submodule
`Q_A = { f ∈ R[x⁻¹] | ∀ k, (f.coeff k).c0 = (f.coeff (k + 1)).c1 }` of `DualNumF2[x⁻¹]_A`. -/
noncomputable def dualNumF2CompSubmodule :
    let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
      isSkewOreCompatible_dualNumF2Deriv
    let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
      dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
    Submodule (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)ᵐᵒᵖ
      (InversePolyModule DualNumF2 DualNumF2) :=
  let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
    isSkewOreCompatible_dualNumF2Deriv
  let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
  { carrier := { f | ∀ k : ℕ, dualNumF2Theta f k = 0 }
    zero_mem' := fun _ ↦ rfl
    add_mem' := fun {f g} hf hg k ↦ by rw [dualNumF2Theta_add, hf k, hg k, add_zero]
    smul_mem' := fun a {f} hf k ↦ by
      change dualNumF2Theta (InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv
        f (unop a)) k = 0
      rw [← SkewOrePoly.sum_monomial_eq (unop a)]
      induction (unop a).toFinsupp.support using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, InversePolyModule.rsmulA_zero_right]
        exact dualNumF2Theta_zero k
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, InversePolyModule.rsmulA_add, dualNumF2Theta_add, ih, add_zero,
          InversePolyModule.rsmulA_monomial, dualNumF2Theta_rsmulXPow, dualNumF2Theta_rsmulR,
          hf (k + j), hf (k + j + 1), zero_mul, zero_mul, add_zero] }

private lemma dualNumF2CompSubmodule_ne_top : dualNumF2CompSubmodule ≠ ⊤ := by
  let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
    isSkewOreCompatible_dualNumF2Deriv
  let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
  intro htop
  have hmem : (InversePolyModule.monomial 0 (1 : DualNumF2) :
      InversePolyModule DualNumF2 DualNumF2) ∈ dualNumF2CompSubmodule := by
    rw [htop]; trivial
  have h0 : dualNumF2Theta (InversePolyModule.monomial 0 (1 : DualNumF2)) 0 = 0 := hmem 0
  unfold dualNumF2Theta at h0
  rw [InversePolyModule.coeff_monomial_self,
    InversePolyModule.coeff_monomial_of_ne 0 _ (by decide : 0 ≠ 1)] at h0
  exact one_ne_zero h0

private lemma dualNumF2_sup_compSubmodule_eq_top :
    let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
      isSkewOreCompatible_dualNumF2Deriv
    let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
      dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
    InversePolyModule.inversePolySubmodule (M := DualNumF2) (RingEquiv.refl DualNumF2)
      dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
      dualNumF2MaxIdeal ⊔ dualNumF2CompSubmodule = ⊤ := by
  dsimp only
  let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
    isSkewOreCompatible_dualNumF2Deriv
  let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
  rw [eq_top_iff]
  intro f _
  let gen (k : ℕ) (a : ZMod 2) : InversePolyModule DualNumF2 DualNumF2 :=
    InversePolyModule.monomial k ⟨a, 0⟩ + InversePolyModule.monomial (k + 1) ⟨0, a⟩
  have hgen_mem : ∀ (k : ℕ) (a : ZMod 2), gen k a ∈ dualNumF2CompSubmodule := by
    intro k a m
    simp only [gen, dualNumF2Theta, InversePolyModule.coeff_add]
    by_cases hmk : m = k
    · subst hmk
      rw [InversePolyModule.coeff_monomial_self,
        InversePolyModule.coeff_monomial_of_ne (m + 1) _ (by omega : m + 1 ≠ m),
        InversePolyModule.coeff_monomial_of_ne m _ (by omega : m ≠ m + 1),
        InversePolyModule.coeff_monomial_self, add_zero, zero_add]
      exact zmod2_two_mul a
    · have h1 : k ≠ m := Ne.symm hmk
      have h2 : k + 1 ≠ m + 1 := by omega
      rw [InversePolyModule.coeff_monomial_of_ne k _ h1,
        InversePolyModule.coeff_monomial_of_ne (k + 1) _ h2]
      by_cases hmk1 : k + 1 = m
      · subst hmk1
        rw [InversePolyModule.coeff_monomial_self,
          InversePolyModule.coeff_monomial_of_ne k _ (by omega : k ≠ k + 1 + 1)]
        rfl
      · by_cases hkm1 : k = m + 1
        · rw [InversePolyModule.coeff_monomial_of_ne (k + 1) _ hmk1, hkm1,
            InversePolyModule.coeff_monomial_self]
          rfl
        · rw [InversePolyModule.coeff_monomial_of_ne (k + 1) _ hmk1,
            InversePolyModule.coeff_monomial_of_ne k _ hkm1]
          rfl
  let q : InversePolyModule DualNumF2 DualNumF2 :=
    ∑ k ∈ Finset.range (f.topDeg + 1), gen k (f.coeff k).c0
  have hq_mem : q ∈ dualNumF2CompSubmodule :=
    dualNumF2CompSubmodule.sum_mem fun k _ ↦ hgen_mem k (f.coeff k).c0
  have hqc0 : ∀ m : ℕ, (q.coeff m).c0 = (f.coeff m).c0 := by
    intro m
    have hsum_c0 : ∀ s : Finset ℕ,
        ((∑ k ∈ s, gen k (f.coeff k).c0).coeff m).c0 =
          ∑ k ∈ s, ((gen k (f.coeff k).c0).coeff m).c0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, InversePolyModule.coeff_add]
        change DualNumF2.c0 _ + DualNumF2.c0 _ = _
        rw [ih, Finset.sum_insert hk]
    rw [hsum_c0]
    have hterm_c0 : ∀ k : ℕ,
        ((gen k (f.coeff k).c0).coeff m).c0 = if k = m then (f.coeff k).c0 else 0 := by
      intro k
      simp only [gen, InversePolyModule.coeff_add]
      change DualNumF2.c0 ((InversePolyModule.monomial (R := DualNumF2) k
          (⟨(f.coeff k).c0, 0⟩ : DualNumF2)).coeff m) +
        DualNumF2.c0 ((InversePolyModule.monomial (R := DualNumF2) (k + 1)
          (⟨0, (f.coeff k).c0⟩ : DualNumF2)).coeff m) = _
      have hsecond : ((InversePolyModule.monomial (R := DualNumF2) (k + 1)
          (⟨0, (f.coeff k).c0⟩ : DualNumF2)).coeff m).c0 = 0 := by
        by_cases hkm : k + 1 = m
        · subst hkm; rw [InversePolyModule.coeff_monomial_self]
        · rw [InversePolyModule.coeff_monomial_of_ne (k + 1) _ hkm]; rfl
      rw [hsecond, add_zero]
      by_cases hkm : k = m
      · subst hkm; rw [InversePolyModule.coeff_monomial_self]; simp
      · rw [InversePolyModule.coeff_monomial_of_ne k _ hkm]; simp [hkm]; rfl
    simp_rw [hterm_c0]
    by_cases hm : m ≤ f.topDeg
    · rw [Finset.sum_eq_single m (fun k _ hk ↦ by simp [hk])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot)]
      simp
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        have hne : k ≠ m := by have := Finset.mem_range.mp hk; omega
        simp [hne]]
      have hzero : f.coeff m = 0 := InversePolyModule.coeff_eq_zero_of_topDeg_lt (by omega)
      rw [hzero]
      rfl
  have hdiff_mem : f - q ∈ InversePolyModule.inversePolySubmodule (M := DualNumF2)
      (RingEquiv.refl DualNumF2) dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv
      isSkewOreCompatible_dualNumF2Deriv dualNumF2MaxIdeal := by
    intro m
    change ((f - q).coeff m).c0 = 0
    change (f.coeff m).c0 - (q.coeff m).c0 = 0
    rw [hqc0 m, sub_self]
  rw [← sub_add_cancel f q]
  exact Submodule.add_mem_sup hdiff_mem hq_mem

/-- `N[x⁻¹]_A` is NOT superfluous in `DualNumF2[x⁻¹]_A` for `N = dualNumF2MaxIdeal`. -/
theorem not_isSuperfluous_dualNumF2MaxIdeal_lift :
    let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
      isSkewOreCompatible_dualNumF2Deriv
    let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
      dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
    ¬ TauCeti.IsSuperfluous
      (InversePolyModule.inversePolySubmodule (M := DualNumF2) (RingEquiv.refl DualNumF2)
        dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
        dualNumF2MaxIdeal) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
    isSkewOreCompatible_dualNumF2Deriv
  let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
  intro hsup
  exact dualNumF2CompSubmodule_ne_top
    (hsup.eq_top_of_sup_eq_top dualNumF2_sup_compSubmodule_eq_top)

private lemma eq_top_of_unbounded_dualNumF2Theta
    (Q :
      let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
        isSkewOreCompatible_dualNumF2Deriv
      let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
        dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
      Submodule (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)ᵐᵒᵖ
        (InversePolyModule DualNumF2 DualNumF2))
    (hQA : dualNumF2CompSubmodule ≤ Q)
    (hunb : ∀ d : ℕ, ∃ f ∈ Q, ∃ m : ℕ, d ≤ m ∧ dualNumF2Theta f m ≠ 0) :
    Q = ⊤ := by
  let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
    isSkewOreCompatible_dualNumF2Deriv
  let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
  have hvanish : ∀ (f : InversePolyModule DualNumF2 DualNumF2) (j : ℕ),
      f.topDeg < j → dualNumF2Theta f j = 0 := by
    intro f j hj
    simp only [dualNumF2Theta, InversePolyModule.coeff_eq_zero_of_topDeg_lt hj,
      InversePolyModule.coeff_eq_zero_of_topDeg_lt (Nat.lt_succ_of_lt hj)]
    rfl
  have hsum_theta : ∀ (s : Finset ℕ) (g : ℕ → InversePolyModule DualNumF2 DualNumF2) (j : ℕ),
      dualNumF2Theta (∑ i ∈ s, g i) j = ∑ i ∈ s, dualNumF2Theta (g i) j := by
    intro s g j
    induction s using Finset.induction_on with
    | empty => exact dualNumF2Theta_zero j
    | insert a s ha ih => rw [Finset.sum_insert ha, dualNumF2Theta_add, ih, Finset.sum_insert ha]
  have hbasis : ∀ k : ℕ, ∃ g ∈ Q, ∀ j : ℕ, dualNumF2Theta g j = if j = k then 1 else 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨f, hfQ, m₀, hkm₀, hfm₀⟩ := hunb k
      let S := (Finset.range (f.topDeg + 1)).filter (fun j ↦ dualNumF2Theta f j ≠ 0)
      have hm₀_lt : m₀ < f.topDeg + 1 := by
        by_contra hge
        exact hfm₀ (hvanish f m₀ (by omega))
      have hS_ne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₀_lt, hfm₀⟩⟩
      let l := S.max' hS_ne
      have hkl : k ≤ l := le_trans hkm₀ (Finset.le_max' S m₀
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₀_lt, hfm₀⟩))
      have hfl_ne : dualNumF2Theta f l ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hfl_one : dualNumF2Theta f l = 1 := (zmod2_eq_zero_or_one _).resolve_left hfl_ne
      have hfl_gt : ∀ j : ℕ, l < j → dualNumF2Theta f j = 0 := by
        intro j hj
        by_contra hne
        by_cases hj_lt : j < f.topDeg + 1
        · exact absurd (Finset.le_max' S j
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hne⟩)) (not_le_of_gt hj)
        · exact hne (hvanish f j (by omega))
      let h := InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv f
        (SkewOrePoly.monomial (l - k) (1 : DualNumF2))
      have hhQ : h ∈ Q := Q.smul_mem (op (SkewOrePoly.monomial (l - k) (1 : DualNumF2))) hfQ
      have hh_theta : ∀ j : ℕ, dualNumF2Theta h j = dualNumF2Theta f (j + (l - k)) := by
        intro j
        change dualNumF2Theta (InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv f
          (SkewOrePoly.monomial (l - k) 1)) j = _
        rw [InversePolyModule.rsmulA_X_pow, dualNumF2Theta_rsmulXPow]
      let gBelow (i : ℕ) : InversePolyModule DualNumF2 DualNumF2 :=
        if hik : i < k then (ih i hik).choose else 0
      have hgBelow_mem : ∀ i < k, gBelow i ∈ Q := fun i hik ↦ by
        simp only [gBelow, hik, ↓reduceDIte]; exact (ih i hik).choose_spec.1
      have hgBelow_theta : ∀ i < k, ∀ j : ℕ,
          dualNumF2Theta (gBelow i) j = if j = i then 1 else 0 := fun i hik j ↦ by
        simp only [gBelow, hik, ↓reduceDIte]; exact (ih i hik).choose_spec.2 j
      let T := (Finset.range k).filter (fun i ↦ dualNumF2Theta h i = 1)
      refine ⟨h - ∑ i ∈ T, gBelow i,
        Q.sub_mem hhQ (Q.sum_mem fun i hi ↦
          hgBelow_mem i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)), fun j ↦ ?_⟩
      rw [dualNumF2Theta_sub, hsum_theta]
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [Finset.sum_congr rfl fun i hi ↦
          hgBelow_theta i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j]
        rcases zmod2_eq_zero_or_one (dualNumF2Theta h j) with h0 | h1
        · have hj_not : j ∉ T := fun hm ↦ zero_ne_one (h0.symm.trans (Finset.mem_filter.mp hm).2)
          have hsum0 : (∑ x ∈ T, if j = x then (1 : ZMod 2) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne : j ≠ i := fun heq ↦ hj_not (heq ▸ hi)
              simp [hne]
          have hne_jk : j ≠ k := ne_of_lt hjk
          rw [h0, hsum0, sub_zero]
          simp [hne_jk]
        · have hj_mem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, h1⟩
          have hsum1 : (∑ x ∈ T, if j = x then (1 : ZMod 2) else 0) = 1 := by
            rw [Finset.sum_eq_single j
              (fun i _ hij ↦ by have hne : j ≠ i := Ne.symm hij; simp [hne])
              (fun hnot ↦ absurd hj_mem hnot)]
            simp
          have hne_jk : j ≠ k := ne_of_lt hjk
          rw [h1, hsum1, sub_self]
          simp [hne_jk]
      · have hzero_sum : (∑ i ∈ T, dualNumF2Theta (gBelow i) j) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hne : j ≠ i := ne_of_gt hik
            rw [hgBelow_theta i hik j]
            simp [hne]
        rw [hzero_sum, sub_zero, hh_theta, show j + (l - j) = l by omega, hfl_one]
        simp
      · have hzero_sum : (∑ i ∈ T, dualNumF2Theta (gBelow i) j) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hne : j ≠ i := by omega
            rw [hgBelow_theta i hik j]
            simp [hne]
        have hne_jk : j ≠ k := ne_of_gt hkj
        rw [hzero_sum, sub_zero, hh_theta, hfl_gt (j + (l - k)) (by omega)]
        simp [hne_jk]
  rw [eq_top_iff]
  intro f _
  let gFun (i : ℕ) := (hbasis i).choose
  let U := (Finset.range (f.topDeg + 1)).filter (fun i ↦ dualNumF2Theta f i = 1)
  let w := ∑ i ∈ U, gFun i
  have hwQ : w ∈ Q := Q.sum_mem fun i _ ↦ (hbasis i).choose_spec.1
  have hdiff_QA : f - w ∈ dualNumF2CompSubmodule := by
    intro j
    rw [dualNumF2Theta_sub, hsum_theta]
    simp_rw [show ∀ i, dualNumF2Theta (gFun i) j = if j = i then 1 else 0 from
      fun i ↦ (hbasis i).choose_spec.2 j]
    by_cases hj : j < f.topDeg + 1
    · rcases zmod2_eq_zero_or_one (dualNumF2Theta f j) with h0 | h1
      · have hj_not : j ∉ U := fun hm ↦ zero_ne_one (h0.symm.trans (Finset.mem_filter.mp hm).2)
        have hsum0 : (∑ x ∈ U, if j = x then (1 : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : j ≠ i := fun heq ↦ hj_not (heq ▸ hi)
            simp [hne]
        rw [h0, hsum0, sub_self]
      · have hj_mem : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1⟩
        have hsum1 : (∑ x ∈ U, if j = x then (1 : ZMod 2) else 0) = 1 := by
          rw [Finset.sum_eq_single j
            (fun i _ hij ↦ by have hne : j ≠ i := Ne.symm hij; simp [hne])
            (fun hnot ↦ absurd hj_mem hnot)]
          simp
        rw [h1, hsum1, sub_self]
    · have hsum0 : (∑ x ∈ U, if j = x then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : j ≠ i := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
          simp [hne]
      rw [hvanish f j (by omega), hsum0, sub_self]
  rw [← sub_add_cancel f w]
  exact Q.add_mem (hQA hdiff_QA) hwQ

/-- Explicit finite counterexample on `DualNumF2 = 𝔽₂[ε]/(ε²)` with `σ = id` and
`δ(a + b ε) = b · 1`: `DualNumF2` is right perfect and hollow (`corank(R_R) = 1`), yet
`corank(R[x⁻¹]_A) = 2`. -/
theorem dualNumF2_couniformDim_eq_two :
    let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
      isSkewOreCompatible_dualNumF2Deriv
    let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
      dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
    couniformDim DualNumF2 DualNumF2 = 1 ∧
      couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
        (InversePolyModule DualNumF2 DualNumF2) = 2 := by
  dsimp only
  let hδ := isLocallyNilpotent_dualNumF2Deriv
  let hcomp := isSkewOreCompatible_dualNumF2Deriv
  let _ := SkewOrePoly.ringInstance hδ hcomp
  let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv hδ hcomp
  refine ⟨isHollowModule_iff_couniformDim_eq_one.mp isHollowModule_dualNumF2, ?_⟩
  let NA := InversePolyModule.inversePolySubmodule (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv hδ hcomp dualNumF2MaxIdeal
  let QA := dualNumF2CompSubmodule
  let K₀ := QA ⊓ NA
  have hK₀_coeff_succ : ∀ f ∈ K₀, ∀ m : ℕ, f.coeff (m + 1) = 0 := by
    intro f ⟨hfQA, hfNA⟩ m
    have hc0 : (f.coeff (m + 1)).c0 = 0 := hfNA (m + 1)
    have hc0_m : (f.coeff m).c0 = 0 := hfNA m
    have htheta : (f.coeff m).c0 + (f.coeff (m + 1)).c1 = 0 := hfQA m
    rw [hc0_m, zero_add] at htheta
    ext
    · exact hc0
    · exact htheta
  have hK₀_sup : TauCeti.IsSuperfluous K₀ := by
    refine TauCeti.isSuperfluous_iff.mpr fun L hsup ↦ ?_
    have hmem1 : (InversePolyModule.monomial 1 (1 : DualNumF2) :
        InversePolyModule DualNumF2 DualNumF2) ∈ K₀ ⊔ L := by rw [hsup]; trivial
    obtain ⟨k₀, hk₀, l, hl, hkl⟩ := Submodule.mem_sup.mp hmem1
    have hk₀X : InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv k₀
        (SkewOrePoly.monomial 1 (1 : DualNumF2)) = 0 := by
      rw [InversePolyModule.rsmulA_X_pow]
      refine InversePolyModule.ext fun m ↦ ?_
      change (InversePolyModule.rsmulXPow k₀ 1).coeff m = 0
      rw [rsmulXPow_coeff_eq]
      exact hK₀_coeff_succ k₀ hk₀ m
    have h1X : InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv
        (InversePolyModule.monomial 1 (1 : DualNumF2))
        (SkewOrePoly.monomial 1 (1 : DualNumF2)) =
        InversePolyModule.monomial 0 (1 : DualNumF2) := by
      rw [InversePolyModule.rsmulA_X_pow, InversePolyModule.monomial_rsmulXPow]
      simp
    have hmon0_L : (InversePolyModule.monomial 0 (1 : DualNumF2) :
        InversePolyModule DualNumF2 DualNumF2) ∈ L := by
      have hlX := L.smul_mem (op (SkewOrePoly.monomial 1 (1 : DualNumF2))) hl
      have hl_eq : l = InversePolyModule.monomial 1 (1 : DualNumF2) - k₀ :=
        eq_sub_of_add_eq' hkl
      change InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv l
        (SkewOrePoly.monomial 1 1) ∈ L at hlX
      have hsub : InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv
          (InversePolyModule.monomial 1 (1 : DualNumF2) - k₀) (SkewOrePoly.monomial 1 1) =
          InversePolyModule.monomial 0 (1 : DualNumF2) := by
        calc InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv
              (InversePolyModule.monomial 1 (1 : DualNumF2) - k₀) (SkewOrePoly.monomial 1 1)
            = InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv
                (InversePolyModule.monomial 1 (1 : DualNumF2) - k₀ + k₀)
                (SkewOrePoly.monomial 1 1) -
              InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv k₀
                (SkewOrePoly.monomial 1 1) := by
              rw [InversePolyModule.add_rsmulA, add_sub_cancel_right]
          _ = InversePolyModule.monomial 0 (1 : DualNumF2) := by
              rw [sub_add_cancel, h1X, hk₀X, sub_zero]
      rwa [hl_eq, hsub] at hlX
    have hK₀_le_L : K₀ ≤ L := by
      intro f hf
      have hf_eq : f = InversePolyModule.rsmulA (RingEquiv.refl DualNumF2) dualNumF2Deriv
          (InversePolyModule.monomial 0 (1 : DualNumF2)) (SkewOrePoly.C (f.coeff 0)) := by
        rw [InversePolyModule.rsmulA_C, InversePolyModule.monomial_rsmulR, Finset.sum_range_one,
          wordSum_zero_zero, AddMonoidHom.id_apply]
        refine InversePolyModule.ext fun m ↦ ?_
        change f.coeff m = (InversePolyModule.monomial 0 (rsmul 1 (f.coeff 0))).coeff m
        cases m with
        | zero =>
          rw [InversePolyModule.coeff_monomial_self]
          exact (one_mul (f.coeff 0)).symm
        | succ m =>
          rw [hK₀_coeff_succ f hf m,
            InversePolyModule.coeff_monomial_of_ne 0 _ (Nat.zero_ne_add_one m)]
      rw [hf_eq]
      exact L.smul_mem (op (SkewOrePoly.C (f.coeff 0))) hmon0_L
    rwa [sup_of_le_right hK₀_le_L] at hsup
  let Φ : InversePolyModule DualNumF2 DualNumF2 →ₗ[
      (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)ᵐᵒᵖ]
      (InversePolyModule DualNumF2 DualNumF2 ⧸ QA) ×
        (InversePolyModule DualNumF2 DualNumF2 ⧸ NA) :=
    LinearMap.prod QA.mkQ NA.mkQ
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨f₁, rfl⟩ := Submodule.mkQ_surjective QA q₁
    obtain ⟨f₂, rfl⟩ := Submodule.mkQ_surjective NA q₂
    have hmem : f₂ - f₁ ∈ NA ⊔ QA := by
      rw [dualNumF2_sup_compSubmodule_eq_top]; trivial
    obtain ⟨n, hn, q, hq, hnq⟩ := Submodule.mem_sup.mp hmem
    refine ⟨f₁ + q, Prod.ext ?_ ?_⟩
    · change QA.mkQ (f₁ + q) = QA.mkQ f₁
      rw [map_add, Submodule.mkQ_apply QA q, (Submodule.Quotient.mk_eq_zero QA).mpr hq, add_zero]
    · change NA.mkQ (f₁ + q) = NA.mkQ f₂
      have heq : f₁ + q = f₂ - n := by
        calc f₁ + q = f₁ + (n + q) - n := by abel
          _ = f₂ - n := by rw [hnq, add_sub_cancel]
      rw [heq, map_sub, Submodule.mkQ_apply NA n, (Submodule.Quotient.mk_eq_zero NA).mpr hn,
        sub_zero]
  have hkerΦ : LinearMap.ker Φ = K₀ := by
    ext f
    simp [Φ, K₀]
  let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2 ⧸ dualNumF2MaxIdeal)
    (RingEquiv.refl DualNumF2) dualNumF2Deriv hδ hcomp
  have hnt_quot : Nontrivial (DualNumF2 ⧸ dualNumF2MaxIdeal) :=
    Submodule.Quotient.nontrivial_iff.mpr dualNumF2MaxIdeal_ne_top
  have hsimple_quot : IsSimpleModule DualNumF2ᵐᵒᵖ (DualNumF2 ⧸ dualNumF2MaxIdeal) := by
    refine isSimpleModule_of_nontrivial_le_aux fun L ↦ ?_
    by_cases hL : L = ⊥
    · exact Or.inl hL
    · right
      obtain ⟨z, hzL, hz0⟩ := (Submodule.ne_bot_iff L).mp hL
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective dualNumF2MaxIdeal z
      have hxc0 : x.c0 ≠ 0 := fun hc0 ↦
        hz0 ((Submodule.Quotient.mk_eq_zero dualNumF2MaxIdeal).mpr hc0)
      have h1 : Submodule.Quotient.mk (p := dualNumF2MaxIdeal) (1 : DualNumF2) ∈ L := by
        have hsmul := L.smul_mem (op x) hzL
        change Submodule.Quotient.mk (p := dualNumF2MaxIdeal) (x * x) ∈ L at hsmul
        rwa [dualNumF2_sq_eq_one_of_c0_ne_zero hxc0] at hsmul
      rw [eq_top_iff]
      intro y _
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective dualNumF2MaxIdeal y
      have hw := L.smul_mem (op w) h1
      change Submodule.Quotient.mk (p := dualNumF2MaxIdeal) (1 * w) ∈ L at hw
      rwa [one_mul] at hw
  have hc_NA : couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
      (InversePolyModule DualNumF2 DualNumF2 ⧸ NA) = 1 := by
    rw [couniformDim_congr (InversePolyModule.quotientEquiv (M := DualNumF2)
      (RingEquiv.refl DualNumF2) dualNumF2Deriv hδ hcomp dualNumF2MaxIdeal)]
    exact isHollowModule_iff_couniformDim_eq_one.mp
      (isHollowModule_inversePolyModule_of_isSimpleModule (RingEquiv.refl DualNumF2)
        dualNumF2Deriv hδ hcomp)
  have hhollow_QA : IsHollowModule
      (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
      (InversePolyModule DualNumF2 DualNumF2 ⧸ QA) := by
    rw [isHollowModule_iff_sup_ne_top]
    refine ⟨Submodule.Quotient.nontrivial_iff.mpr dualNumF2CompSubmodule_ne_top,
      fun L₁ L₂ hL₁ hL₂ hsup ↦ ?_⟩
    let Q₁ := L₁.comap QA.mkQ
    let Q₂ := L₂.comap QA.mkQ
    have hQ₁_ne : Q₁ ≠ ⊤ := fun htop ↦ hL₁ (by
      rw [← Submodule.map_comap_eq_of_surjective QA.mkQ_surjective L₁]
      change Submodule.map QA.mkQ Q₁ = ⊤
      rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr QA.mkQ_surjective])
    have hQ₂_ne : Q₂ ≠ ⊤ := fun htop ↦ hL₂ (by
      rw [← Submodule.map_comap_eq_of_surjective QA.mkQ_surjective L₂]
      change Submodule.map QA.mkQ Q₂ = ⊤
      rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr QA.mkQ_surjective])
    have hQA_le₁ : QA ≤ Q₁ := fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero QA).mpr hx]
      exact L₁.zero_mem
    have hQA_le₂ : QA ≤ Q₂ := fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero QA).mpr hx]
      exact L₂.zero_mem
    have hb₁ : ∃ d₁ : ℕ, ∀ f ∈ Q₁, ∀ m : ℕ, d₁ ≤ m → dualNumF2Theta f m = 0 := by
      by_contra hall
      push Not at hall
      exact hQ₁_ne (eq_top_of_unbounded_dualNumF2Theta Q₁ hQA_le₁ hall)
    have hb₂ : ∃ d₂ : ℕ, ∀ f ∈ Q₂, ∀ m : ℕ, d₂ ≤ m → dualNumF2Theta f m = 0 := by
      by_contra hall
      push Not at hall
      exact hQ₂_ne (eq_top_of_unbounded_dualNumF2Theta Q₂ hQA_le₂ hall)
    obtain ⟨d₁, hd₁⟩ := hb₁
    obtain ⟨d₂, hd₂⟩ := hb₂
    let d := max d₁ d₂
    let w : InversePolyModule DualNumF2 DualNumF2 := InversePolyModule.monomial d 1
    have hw_mem : QA.mkQ w ∈ L₁ ⊔ L₂ := by rw [hsup]; trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Submodule.mem_sup.mp hw_mem
    obtain ⟨f₁, rfl⟩ := Submodule.mkQ_surjective QA u₁
    obtain ⟨f₂, rfl⟩ := Submodule.mkQ_surjective QA u₂
    have hdiff_QA : w - (f₁ + f₂) ∈ QA := by
      rw [← Submodule.Quotient.mk_eq_zero QA, ← Submodule.mkQ_apply, map_sub, map_add, hu12,
        sub_self]
    have htheta_eq : dualNumF2Theta w d = dualNumF2Theta (f₁ + f₂) d := by
      have h0 := hdiff_QA d
      rw [dualNumF2Theta_sub, sub_eq_zero] at h0
      exact h0
    rw [dualNumF2Theta_add, hd₁ f₁ hu₁ d (le_max_left d₁ d₂),
      hd₂ f₂ hu₂ d (le_max_right d₁ d₂), add_zero] at htheta_eq
    have hw_one : dualNumF2Theta w d = 1 := by
      unfold dualNumF2Theta
      rw [InversePolyModule.coeff_monomial_self (i := d),
        InversePolyModule.coeff_monomial_of_ne d _ (by omega : d ≠ d + 1)]
      rfl
    exact one_ne_zero (hw_one.symm.trans htheta_eq)
  have hc_QA : couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
      (InversePolyModule DualNumF2 DualNumF2 ⧸ QA) = 1 :=
    isHollowModule_iff_couniformDim_eq_one.mp hhollow_QA
  calc couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
        (InversePolyModule DualNumF2 DualNumF2)
      = couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
          (InversePolyModule DualNumF2 DualNumF2 ⧸ LinearMap.ker Φ) := by
        rw [hkerΦ]; exact couniformDim_quotient_eq_of_isSuperfluous hK₀_sup
    _ = couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
          ((InversePolyModule DualNumF2 DualNumF2 ⧸ QA) ×
            (InversePolyModule DualNumF2 DualNumF2 ⧸ NA)) :=
        couniformDim_congr (Φ.quotKerEquivOfSurjective hΦ_surj)
    _ = couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
          (InversePolyModule DualNumF2 DualNumF2 ⧸ QA) +
        couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
          (InversePolyModule DualNumF2 DualNumF2 ⧸ NA) :=
        couniformDim_prod
    _ = 1 + 1 := by rw [hc_QA, hc_NA]
    _ = 2 := rfl

end Papers.arxiv_2408_07073
