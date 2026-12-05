module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Reversibility of rings with respect to the Zhou Radical", arXiv:2405.08942,
   https://arxiv.org/abs/2405.08942v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08942/README.md.
-/

public import Papers.arxiv_2405_08942.Characterizations
public import Papers.arxiv_2405_08942.IdealsProductsCorners

/-!
# Unconditional Non-Degenerate Witnesses

This module supplies unconditional, non-degenerate joint-hypothesis witnesses for all paper-local
predicates in `Papers.arxiv_2405_08942` whose theorem hypotheses do not reduce solely to
canonical typeclasses:

1. `nonvacuity_prop_2_8_upperTriangular_zmod_two`: witnesses Proposition 2.8 on
   the non-commutative ring $T_2(\mathbb{Z}/2\mathbb{Z})$.
2. `nonvacuity_upperTriangular_int_witnesses`: witnesses Proposition 2.6, Theorem 2.7,
   Proposition 2.18, and Corollary 2.19 on the non-commutative, non-reduced ring
   $T_2(\mathbb{Z})$.
-/

public section

namespace Papers.arxiv_2405_08942

open MulOpposite

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 2.8:
the non-commutative ring $T_2(\mathbb{Z}/2\mathbb{Z})$ is $\delta$-reversible and every
idempotent lifts modulo $\delta(T_2(\mathbb{Z}/2\mathbb{Z}))$. -/
theorem nonvacuity_prop_2_8_upperTriangular_zmod_two :
    IsDeltaReversible (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      IdempotentsLiftModZhou (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) := by
  let T := Matrix.upperTriangularSubring (Fin 2) (ZMod 2)
  refine ⟨isDeltaReversible_of_isJReversible isJReversible_upperTriangular2_commRing,
    idempotentsLiftModZhou_iff.mpr fun f _ ↦ ?_⟩
  let e : T := ⟨Matrix.diagonal ![f.1 0 0, f.1 1 1],
    Matrix.diagonalSubring_le_upperTriangularSubring (Matrix.diagonal_mem_diagonalSubring _)⟩
  have h00 : f.1 0 0 * f.1 0 0 = f.1 0 0 := by
    generalize f.1 0 0 = a; fin_cases a <;> first | exact zero_mul _ | exact one_mul _
  have h11 : f.1 1 1 * f.1 1 1 = f.1 1 1 := by
    generalize f.1 1 1 = b; fin_cases b <;> first | exact zero_mul _ | exact one_mul _
  have he : IsIdempotentElem e := by
    apply Subtype.ext
    ext i j
    change (Matrix.diagonal ![f.1 0 0, f.1 1 1] * Matrix.diagonal ![f.1 0 0, f.1 1 1]) i j =
      Matrix.diagonal ![f.1 0 0, f.1 1 1] i j
    rw [Matrix.diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [h00, h11]
  have hef_strict : e - f ∈ Matrix.strictUpperIdeal2 (ZMod 2) := by
    rw [Matrix.mem_strictUpperIdeal2]
    refine ⟨?_, ?_⟩
    · change e.1 0 0 - f.1 0 0 = 0
      simp [e]
    · change e.1 1 1 - f.1 1 1 = 0
      simp [e]
  have hef_jac : e - f ∈ Ring.jacobson T := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro Y
    have hprod : (e - f) * Y ∈ Matrix.strictUpperIdeal2 (ZMod 2) :=
      (Matrix.strictUpperIdeal2 (ZMod 2)).mul_mem_right _ _ hef_strict
    have hsq : ((e - f) * Y) * ((e - f) * Y) = 0 :=
      Matrix.mul_eq_zero_of_mem_strictUpperIdeal2 hprod hprod
    refine ⟨⟨1 + (e - f) * Y, 1 - (e - f) * Y, ?_, ?_⟩, rfl⟩
    · calc (1 + (e - f) * Y) * (1 - (e - f) * Y)
          = 1 - ((e - f) * Y) * ((e - f) * Y) := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero]
    · calc (1 - (e - f) * Y) * (1 + (e - f) * Y)
          = 1 - ((e - f) * Y) * ((e - f) * Y) := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero]
  exact ⟨e, he, jacobson_le_zhouRadical hef_jac⟩

/-- Unconditional non-degenerate joint-hypothesis witness on $T_2(\mathbb{Z})$ (non-commutative,
non-reduced) for Proposition 2.6 ($S_r \subseteq J(R)$), Theorem 2.7 ($R/S_r$ is $J$-reversible),
Proposition 2.18 ($\delta^\#(R) = \delta(R)$), and Corollary 2.19 ($R/\delta(R)$ is reduced). -/
theorem nonvacuity_upperTriangular_int_witnesses :
    let T := Matrix.upperTriangularSubring (Fin 2) ℤ
    rightSocleIdeal T ≤ Ring.jacobson T ∧
      IsJReversible (T ⧸ rightSocleIdeal T) ∧
      zhouRadicalRad T = (zhouRadical T : Set T) ∧
      IsReduced (T ⧸ zhouRadical T) := by
  let T := Matrix.upperTriangularSubring (Fin 2) ℤ
  have hsoc_bot : rightSocleIdeal T = ⊥ := by
    rw [eq_bot_iff]
    intro A hA
    rw [mem_rightSocleIdeal_iff] at hA
    have hsoc : TauCeti.socle Tᵐᵒᵖ T = ⊥ := by
      rw [eq_bot_iff]
      refine TauCeti.socle_le fun m hm ↦ ?_
      exfalso
      have hatom : IsAtom m := isSimpleModule_iff_isAtom.mp hm
      let twoT : T := 2
      let f : T →ₗ[Tᵐᵒᵖ] T := LinearMap.mulLeft _ twoT
      let K : Submodule Tᵐᵒᵖ T := m.map f
      have htwo_coe : (twoT : Matrix (Fin 2) (Fin 2) ℤ) = 2 := rfl
      have htwo_mul : ∀ M : T, (twoT * M).1 = (2 : ℤ) • M.1 := fun M ↦ by
        rw [Subring.coe_mul, htwo_coe, two_mul, two_zsmul]
      have hK_le : K ≤ m := by
        rintro _ ⟨M, hM, rfl⟩
        have heq : f M = op twoT • M := by
          apply Subtype.ext
          change (twoT * M).1 = (M * twoT).1
          rw [Subring.coe_mul, Subring.coe_mul, htwo_coe, two_mul, mul_two]
        exact heq ▸ m.smul_mem (op twoT) hM
      have hne : m ≠ ⊥ := hatom.1
      rw [Submodule.ne_bot_iff] at hne
      obtain ⟨M, hM_mem, hM_ne⟩ := hne
      have hK_ne : K ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        refine ⟨f M, ⟨M, hM_mem, rfl⟩, fun h0 ↦ hM_ne ?_⟩
        apply Subtype.ext
        ext i j
        have hij : (f M).1 i j = 0 := by rw [h0]; rfl
        change (twoT * M).1 i j = 0 at hij
        rw [htwo_mul] at hij
        change 2 * M.1 i j = 0 at hij
        change M.1 i j = 0
        omega
      have hK_eq : K = m := (hatom.le_iff.mp hK_le).resolve_left hK_ne
      have hdiv : ∀ n : ℕ, ∀ B ∈ m, ∃ C ∈ m, ((2 : ℤ) ^ n) • C.1 = B.1 := by
        intro n
        induction n with
        | zero =>
          intro B hB
          exact ⟨B, hB, by simp⟩
        | succ n ih =>
          intro B hB
          have hBK : B ∈ K := hK_eq ▸ hB
          rcases hBK with ⟨B', hB', hB'eq⟩
          obtain ⟨C, hC, hCeq⟩ := ih B' hB'
          refine ⟨C, hC, ?_⟩
          calc ((2 : ℤ) ^ (n + 1)) • C.1
              = (2 : ℤ) • (((2 : ℤ) ^ n) • C.1) := by rw [pow_succ', mul_smul]
            _ = (2 : ℤ) • B'.1 := by rw [hCeq]
            _ = (f B').1 := (htwo_mul B').symm
            _ = B.1 := congrArg Subtype.val hB'eq
      have hex : ∃ i j : Fin 2, M.1 i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hM_ne (Subtype.ext (Matrix.ext hall))
      obtain ⟨i, j, hij⟩ := hex
      let n : ℕ := (M.1 i j).natAbs + 1
      obtain ⟨C, _, hC⟩ := hdiv n M hM_mem
      have hval : (2 : ℤ) ^ n * C.1 i j = M.1 i j := by
        have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) hC
        simpa using this
      have hdvd : (2 : ℕ) ^ n ∣ (M.1 i j).natAbs := by
        have h1 : ((2 : ℤ) ^ n) ∣ M.1 i j := ⟨C.1 i j, hval.symm⟩
        rw [← Int.natCast_dvd]
        simpa [Nat.cast_pow] using h1
      have hpos : 0 < (M.1 i j).natAbs := Int.natAbs_pos.mpr hij
      have hle : 2 ^ n ≤ (M.1 i j).natAbs := Nat.le_of_dvd hpos hdvd
      have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    rw [hsoc] at hA
    simpa using hA
  have hSr_le_J : rightSocleIdeal T ≤ Ring.jacobson T := by
    rw [hsoc_bot]
    exact bot_le
  have hJ_quot : IsJReversible (T ⧸ rightSocleIdeal T) := by
    let qBot : (T ⧸ (⊥ : Ideal T)) ≃+* T :=
      RingEquiv.ofBijective (Ideal.Quotient.lift ⊥ (RingHom.id T) fun _ h ↦ h)
        ⟨fun a b hab ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
          have h0 : a = b := hab
          rw [h0],
         fun t ↦ ⟨Ideal.Quotient.mk ⊥ t, rfl⟩⟩
    let e : T ⧸ rightSocleIdeal T ≃+* T :=
      (Ideal.quotientEquivAlgOfEq ℤ hsoc_bot).toRingEquiv.trans qBot
    exact (isJReversible_equiv_iff e).mpr isJReversible_upperTriangular2_commRing
  have hrad_eq_strict : zhouRadical T = (Matrix.strictUpperIdeal2 ℤ).asIdeal := by
    rw [zhouRadical_eq_jacobson_of_rightSocleIdeal_le hSr_le_J]
    ext A
    refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · have hdiag : ∀ i : Fin 2, A.1 i i ∈ Ring.jacobson ℤ := by
        intro i
        let π : T →+* ℤ :=
          { toFun := fun X ↦ X.1 i i
            map_one' := by simp
            map_mul' := fun X Y ↦
              Matrix.mul_apply_diag_of_isUpperTriangular
                (Matrix.mem_upperTriangularSubring.mp X.2)
                (Matrix.mem_upperTriangularSubring.mp Y.2) i
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        have hπ_surj : Function.Surjective π := fun z ↦
          ⟨⟨Matrix.diagonal (fun _ : Fin 2 ↦ z),
            Matrix.diagonalSubring_le_upperTriangularSubring
              (Matrix.diagonal_mem_diagonalSubring _)⟩,
            by change Matrix.diagonal (fun _ : Fin 2 ↦ z) i i = z; simp⟩
        rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
        intro y
        obtain ⟨Y, hy⟩ := hπ_surj y
        have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hA Y).map π
        have hcalc : π (1 + A * Y) = 1 + A.1 i i * y := by
          change (1 + A * Y).1 i i = 1 + A.1 i i * y
          rw [Subring.coe_add, Subring.coe_one, Subring.coe_mul, Matrix.add_apply,
            Matrix.one_apply_eq,
            Matrix.mul_apply_diag_of_isUpperTriangular
              (Matrix.mem_upperTriangularSubring.mp A.2)
              (Matrix.mem_upperTriangularSubring.mp Y.2) i]
          change 1 + A.1 i i * π Y = 1 + A.1 i i * y
          rw [hy]
        rwa [hcalc] at hu
      have hJ_int : Ring.jacobson ℤ = ⊥ := by
        rw [eq_bot_iff, ← zhouRadical_int]
        exact jacobson_le_zhouRadical
      have h00 : A.1 0 0 = 0 := by simpa [hJ_int] using hdiag 0
      have h11 : A.1 1 1 = 0 := by simpa [hJ_int] using hdiag 1
      change A ∈ Matrix.strictUpperIdeal2 ℤ
      exact Matrix.mem_strictUpperIdeal2.mpr ⟨h00, h11⟩
    · rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
      intro Y
      have hA' : A ∈ Matrix.strictUpperIdeal2 ℤ := hA
      have hAY : A * Y ∈ Matrix.strictUpperIdeal2 ℤ :=
        (Matrix.strictUpperIdeal2 ℤ).mul_mem_right _ _ hA'
      have hsq : (A * Y) * (A * Y) = 0 := Matrix.mul_eq_zero_of_mem_strictUpperIdeal2 hAY hAY
      refine ⟨⟨1 + A * Y, 1 - A * Y, ?_, ?_⟩, rfl⟩
      · calc (1 + A * Y) * (1 - A * Y) = 1 - (A * Y) * (A * Y) := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero]
      · calc (1 - A * Y) * (1 + A * Y) = 1 - (A * Y) * (A * Y) := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero]
  have hred : IsReduced (T ⧸ zhouRadical T) := by
    let π0 : T →+* ℤ × ℤ :=
      { toFun := fun X ↦ (X.1 0 0, X.1 1 1)
        map_one' := by simp
        map_mul' := fun X Y ↦ by
          refine Prod.ext
            (Matrix.mul_apply_diag_of_isUpperTriangular
              (Matrix.mem_upperTriangularSubring.mp X.2)
              (Matrix.mem_upperTriangularSubring.mp Y.2) 0)
            (Matrix.mul_apply_diag_of_isUpperTriangular
              (Matrix.mem_upperTriangularSubring.mp X.2)
              (Matrix.mem_upperTriangularSubring.mp Y.2) 1)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hker : ∀ X ∈ zhouRadical T, π0 X = 0 := fun X hX ↦ by
      rw [hrad_eq_strict] at hX
      have hX' : X ∈ Matrix.strictUpperIdeal2 ℤ := hX
      obtain ⟨h00, h11⟩ := Matrix.mem_strictUpperIdeal2.mp hX'
      exact Prod.ext h00 h11
    let φ : (T ⧸ zhouRadical T) →+* ℤ × ℤ := Ideal.Quotient.lift (zhouRadical T) π0 hker
    have hφ_inj : Function.Injective φ := by
      rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨X, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [RingHom.mem_ker] at hq
      have hX' : X ∈ Matrix.strictUpperIdeal2 ℤ := Matrix.mem_strictUpperIdeal2.mpr
        ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩
      have hX_rad : X ∈ zhouRadical T := hrad_eq_strict ▸ hX'
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact hX_rad
    exact ⟨fun q ⟨n, hn⟩ ↦ by
      have hnil : IsNilpotent (φ q) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
      have h0 : φ q = 0 := isNilpotent_iff_eq_zero.mp hnil
      exact hφ_inj (h0.trans (map_zero φ).symm)⟩
  have hrad_sharp : zhouRadicalRad T = (zhouRadical T : Set T) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) zhouRadical_subset_zhouRadicalRad
    rw [mem_zhouRadicalRad_iff] at hx
    rcases hx with ⟨n, hn⟩
    have hnil : IsNilpotent (Ideal.Quotient.mk (zhouRadical T) x) :=
      ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (isNilpotent_iff_eq_zero.mp hnil)
  exact ⟨hSr_le_J, hJ_quot, hrad_sharp, hred⟩

end Papers.arxiv_2405_08942
