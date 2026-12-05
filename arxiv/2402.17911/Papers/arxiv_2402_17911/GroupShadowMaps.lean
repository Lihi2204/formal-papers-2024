module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.ClassicalShadow
public import Papers.arxiv_2402_17911.GroupShadowMapsBase

/-!
# Unitary 2-Design & Random-Pauli Shadow Maps, Product Noise, and Case-1 Repairs

Formalizes arbitrary unitary 2-design noisy shadow maps (`twoDesignShadowMap_*`), the
unconditional random-Pauli (`Matrix.localCliffordFinset`) noisy shadow map
decomposition, product-noise tensor-product factorization (`main.tex:199`,
`main.tex:471-482`), Case-1 counterexamples and sharp repairs for the swapped Kronecker deltas in
`main.tex:467` and `main.tex:482`, and an unconditional $N = 2$ non-vacuity witness for Hu et al.,
*Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows*
(`arXiv:2402.17911v2`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

private lemma two_pow_ne_zero (N : ℕ) : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private lemma unitary_mul_conj {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) : U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
  ⟨by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU,
    by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU⟩
private lemma conj_mul_assoc {d : Type*} [Fintype d] (A B M : Matrix d d ℂ) :
    (A * B) * M * (A * B)ᴴ = A * (B * M * Bᴴ) * Aᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### 4b. Arbitrary Unitary 2-Design Noisy Shadow Maps -/

private noncomputable def superopKernel {N : ℕ} (M : QMat N →ₗ[ℂ] QMat N) :
    Matrix (Fin 2 → (Fin N → Fin 2)) (Fin 2 → (Fin N → Fin 2)) ℂ :=
  Matrix.of fun α β ↦ M (Matrix.single (β 1) (α 1) 1) (α 0) (β 0)
private lemma trace_superopKernel_mul_piKronecker {N : ℕ} (M : QMat N →ₗ[ℂ] QMat N)
    (Y Z : QMat N) : (superopKernel M * Matrix.piKronecker ![Y, Z]).trace = (Y * M Z).trace := by
  let e : (Fin 2 → (Fin N → Fin 2)) ≃ (Fin N → Fin 2) × (Fin N → Fin 2) :=
    ⟨fun f ↦ (f 0, f 1), fun p ↦ ![p.1, p.2],
      fun f ↦ funext fun r ↦ by fin_cases r <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hZ : M Z = ∑ k, ∑ l, Z k l • M (Matrix.single k l (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, superopKernel, Matrix.of_apply,
    Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← e.symm.sum_comp]; simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one, hZ,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
private lemma trace_mul_channelTwirl_eq_empiricalTensorTwirl {N : ℕ} (S : Finset (QMat N))
    (M : QMat N →ₗ[ℂ] QMat N) (A X : QMat N) : (A * channelTwirl S M X).trace =
      (superopKernel M * Matrix.empiricalTensorTwirl S 2 (Matrix.piKronecker ![A, X])).trace := by
  rw [channelTwirl_apply, Matrix.empiricalTensorTwirl_def, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.trace_sum]
  congr 1; refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hcyc : (A * (Uᴴ * M (U * X * Uᴴ) * U)).trace = ((U * A * Uᴴ) * M (U * X * Uᴴ)).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  rw [hcyc, ← trace_superopKernel_mul_piKronecker]; congr 2
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; funext r; fin_cases r <;> rfl
private lemma channelTwirl_twoDesign_unitary_comm {N : ℕ} {S : Finset (QMat N)}
    (hS : Matrix.IsUnitaryDesign 2 S) (M : QMat N →ₗ[ℂ] QMat N)
    {V : QMat N} (hV : V ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ) (X : QMat N) :
    channelTwirl S M (V * X * Vᴴ) = V * channelTwirl S M X * Vᴴ := by
  rcases unitary_mul_conj hV with ⟨hVV, _⟩
  have htr (A : QMat N) :
      (A * channelTwirl S M (V * X * Vᴴ)).trace = (A * (V * channelTwirl S M X * Vᴴ)).trace := by
    have hS2 := (Matrix.isUnitaryDesign_def 2 S).mp hS
    rw [trace_mul_channelTwirl_eq_empiricalTensorTwirl, hS2.2.2]
    have hpi : Matrix.piKronecker ![A, V * X * Vᴴ] =
        Matrix.piKronecker (fun _ : Fin 2 ↦ V) * Matrix.piKronecker ![Vᴴ * A * V, X] *
          (Matrix.piKronecker (fun _ : Fin 2 ↦ V))ᴴ := by
      rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
      congr 1; funext r; fin_cases r
      · change A = V * (Vᴴ * A * V) * Vᴴ
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V Vᴴ, hVV, Matrix.one_mul,
          Matrix.mul_one]
      · rfl
    rw [hpi, Matrix.haarTensorTwirl_unitary_piKronecker_conj 2 _ hV, ← hS2.2.2,
      ← trace_mul_channelTwirl_eq_empiricalTensorTwirl]
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm Vᴴ]; simp only [Matrix.mul_assoc]
  ext a b
  have hsingle (B : QMat N) : (Matrix.single b a (1 : ℂ) * B).trace = B a b := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)
        (fun i _ hib ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hib.symm]),
      Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun k _ hka ↦ by simp [hka.symm])]; simp
  simpa [hsingle] using htr (Matrix.single b a (1 : ℂ))

/-- Any unitary 2-design `S` induces the exact same noisy shadow map as `Matrix.cliffordFinset`. -/
theorem twoDesignShadowMap_eq_clifford {N : ℕ} (hN : 1 ≤ N) {S : Finset (QMat N)}
    (hS : Matrix.IsUnitaryDesign 2 S) {Λ : QMat N →ₗ[ℂ] QMat N}
    (hTP : ∀ X, (Λ X).trace = X.trace) :
    groupShadowMap S Λ = groupShadowMap (Matrix.cliffordFinset (Fin N)) Λ := by
  have hS2 := (Matrix.isUnitaryDesign_def 2 S).mp hS
  rw [shadowMap_eq_proj_of_clifford_comm hN hS2.1 hS2.2.1 hTP fun V _ X ↦ by
    rw [groupShadowMap_def]
    exact channelTwirl_twoDesign_unitary_comm hS _ (toQMat_mem_unitary V.2) X,
    cliffordShadowMap_eq_proj hN hTP]

/-- Noisy shadow map formula for an arbitrary unitary 2-design `S` (`main.tex:198`). -/
theorem twoDesignShadowMap_apply {N : ℕ} (hN : 1 ≤ N) {S : Finset (QMat N)}
    (hS : Matrix.IsUnitaryDesign 2 S) {Λ : QMat N →ₗ[ℂ] QMat N}
    (hTP : ∀ X, (Λ X).trace = X.trace) (P : QMat N) :
    let f := superopTrace (((compBasisMeasMap N).comp Λ).comp (adjProjN N)) / ((4 : ℂ) ^ N - 1)
    groupShadowMap S Λ P = f • P + (((1 - f) / (2 : ℂ) ^ N) * P.trace) • 1 := by
  rw [twoDesignShadowMap_eq_clifford hN hS hTP]; exact cliffordShadowMap_apply_pauli hN hTP P

/-- Noiseless 2-design `groupShadowMap S LinearMap.id` equals `Matrix.empiricalShadowChannel S`. -/
theorem twoDesignShadowMap_noiseless_eq_empiricalShadowChannel {N : ℕ} {S : Finset (QMat N)}
    (hS : Matrix.IsUnitaryDesign 2 S) (X : QMat N) :
    groupShadowMap S LinearMap.id X = Matrix.empiricalShadowChannel S X := by
  rw [Matrix.empiricalShadowChannel_eq_of_isUnitaryDesign_two hS X,
    show (Fintype.card (Fin N → Fin 2) : ℂ) = (2 : ℂ) ^ N by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]]
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have hS2 := (Matrix.isUnitaryDesign_def 2 S).mp hS
    have hX1 : X = X.trace • (1 : QMat 0) := by
      ext a b; rw [show b = a from funext fun i ↦ Fin.elim0 i, Matrix.trace,
        Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
          (fun x _ hx ↦ absurd (funext fun i ↦ Fin.elim0 i) hx)]; simp
    have hU1 (U : QMat 0) (hUS : U ∈ S) : Uᴴ * compBasisMeasMap 0 (U * X * Uᴴ) * U = X := by
      rcases unitary_mul_conj (hS2.2.1 U hUS) with ⟨_, hUU'⟩
      have hdiag0 (M : QMat 0) : compBasisMeasMap 0 M = M := by
        ext a b; rw [show a = b from funext fun i ↦ Fin.elim0 i]; simp
      rw [hdiag0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul, Matrix.mul_assoc,
        hUU', Matrix.mul_one]
    rw [groupShadowMap_apply]; simp only [LinearMap.id_apply]
    rw [Finset.sum_congr rfl hU1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS2.1.card_pos.ne'), one_smul]
    conv_rhs => rw [← hX1, ← two_smul ℂ X, smul_smul]; norm_num
  · have hstep := twoDesignShadowMap_apply hpos hS (Λ := LinearMap.id) (fun _ ↦ rfl) X
    dsimp only at hstep; rw [cliffordShadowMap_noiseless_f hpos] at hstep
    rw [hstep, smul_add, smul_smul]; congr 1
    have h21 : (2 : ℂ) ^ N + 1 ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0
      rw [Complex.add_re, Complex.one_re, Complex.zero_re,
        show ((2 : ℂ) ^ N).re = (2 : ℝ) ^ N by
          rw [show (2 : ℂ) ^ N = (((2 : ℝ) ^ N : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]]
        at hre
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
    congr 1; field_simp [two_pow_ne_zero N, h21]; ring

/-! ### 5. Random Pauli (`localCliffordFinset`) Shadow Map & Product-Noise Factorization -/

/-- Support indicator set $\{j \in \{0,\dots,N-1\} \mid z_j = \mathrm{true}\}$. -/
def supportOfBool {N : ℕ} (z : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ z j = true
theorem supportOfBool_def {N : ℕ} (z : Fin N → Bool) :
    supportOfBool z = Finset.univ.filter fun j ↦ z j = true := by rfl
private lemma supportOfBool_injective {N : ℕ} : Function.Injective (supportOfBool (N := N)) := by
  intro z₁ z₂ h; funext j; have hj := Finset.ext_iff.mp h j
  simp only [supportOfBool_def, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  cases hz1 : z₁ j <;> cases hz2 : z₂ j <;> simp_all

/-- Local-Clifford irreducible-sector projector $\Pi_z$ (`main.tex:471-480`). -/
noncomputable def localCliffordProjN {N : ℕ} (z : Fin N → Bool) : QMat N →ₗ[ℂ] QMat N where
  toFun X := ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
    (if pauliSupport P = supportOfBool z then (X * pauliStringOp P).trace else 0) •
      pauliStringOp P
  map_add' X Y := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_; split_ifs <;> simp [Matrix.add_mul, add_smul]
  map_smul' c X := by
    rw [RingHom.id_apply, smul_comm]; congr 1; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_; split_ifs <;> simp [smul_smul]
theorem localCliffordProjN_def {N : ℕ} (z : Fin N → Bool) (X : QMat N) :
    localCliffordProjN z X = ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
      (if pauliSupport P = supportOfBool z then (X * pauliStringOp P).trace else 0) •
        pauliStringOp P := by rfl
@[simp]
theorem localCliffordProjN_apply_pauliStringOp {N : ℕ} (z : Fin N → Bool) (P : PauliString N) :
    localCliffordProjN z (pauliStringOp P) =
      if pauliSupport P = supportOfBool z then pauliStringOp P else 0 := by
  rw [localCliffordProjN_def]; simp_rw [trace_pauliStringOp_mul]
  rw [Finset.sum_eq_single_of_mem P (Finset.mem_univ P) (fun Q _ hQP ↦ by simp [hQP.symm])]
  simp only [↓reduceIte]; split_ifs
  · rw [smul_smul, inv_mul_cancel₀ (two_pow_ne_zero N), one_smul]
  · simp

private lemma sum_localCliffordProjN_apply_pauliStringOp {N : ℕ} (f : (Fin N → Bool) → ℂ)
    (P : PauliString N) :
    (∑ z : Fin N → Bool, f z • localCliffordProjN z) (pauliStringOp P) =
      f (fun j ↦ decide (P j ≠ .I)) • pauliStringOp P := by
  let zP : Fin N → Bool := fun j ↦ decide (P j ≠ .I)
  have hzP : pauliSupport P = supportOfBool zP := by
    ext j; simp [zP, mem_pauliSupport, supportOfBool_def]
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem zP (Finset.mem_univ zP)]
  · simp only [LinearMap.smul_apply, localCliffordProjN_apply_pauliStringOp, hzP, ↓reduceIte]; rfl
  · intro z _ hzzP
    have hne' : pauliSupport P ≠ supportOfBool z := fun h ↦
      hzzP (supportOfBool_injective (hzP.symm.trans h)).symm
    simp [LinearMap.smul_apply, localCliffordProjN_apply_pauliStringOp, hne']
private lemma filter_pauliSupport_eq_piFinset {N : ℕ} (z : Fin N → Bool) :
    (Finset.univ.filter fun P : PauliString N ↦ pauliSupport P = supportOfBool z) =
      Fintype.piFinset fun j : Fin N ↦
        if z j = true then ({PauliOp.X, PauliOp.Y,
          PauliOp.Z} : Finset PauliOp) else {PauliOp.I} := by
  ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
    Finset.ext_iff, mem_pauliSupport, supportOfBool_def]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h j; split_ifs with hz
    · have hne : P j ≠ .I := hj.mpr hz; cases hPj : P j <;> simp_all
    · simp [show P j = .I by by_contra hne; exact hz (hj.mp hne)]
  · have hj := h j; split_ifs at hj with hz
    · cases hPj : P j <;> simp_all
    · rw [Finset.mem_singleton.mp hj]; simp [hz]
private lemma card_pauliSupport_eq {N : ℕ} (z : Fin N → Bool) :
    (Finset.univ.filter fun P : PauliString N ↦ pauliSupport P = supportOfBool z).card =
      3 ^ (supportOfBool z).card := by
  rw [filter_pauliSupport_eq_piFinset, Fintype.card_piFinset]
  have hsite (j : Fin N) :
      (if z j = true then ({PauliOp.X, PauliOp.Y, PauliOp.Z} : Finset PauliOp)
        else {PauliOp.I}).card = if j ∈ supportOfBool z then 3 else 1 := by
    simp only [supportOfBool_def, Finset.mem_filter, Finset.mem_univ,
      true_and]; split_ifs <;> decide
  simp_rw [hsite]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Superoperator trace of each local-Clifford sector projector is $3^{|z|}$. -/
theorem superopTrace_localCliffordProjN {N : ℕ} (z : Fin N → Bool) :
    superopTrace (localCliffordProjN z) = (3 : ℂ) ^ (supportOfBool z).card := by
  rw [superopTrace_eq_sum_pauliTransferEntry]
  have hterm (P : PauliString N) :
      pauliTransferEntry (localCliffordProjN z) P P =
        if pauliSupport P = supportOfBool z then 1 else 0 := by
    rw [pauliTransferEntry_def, localCliffordProjN_apply_pauliStringOp]
    split_ifs
    · rw [trace_pauliStringOp_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        inv_mul_cancel₀ (two_pow_ne_zero N)]
    · simp
  simp_rw [hterm, Finset.sum_boole, card_pauliSupport_eq, Nat.cast_pow, Nat.cast_ofNat]

private lemma localCliffordGroup_preserves_support {N : ℕ}
    {U : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ} (hU : U ∈ Matrix.localCliffordGroup (Fin N))
    (P : PauliString N) :
    ∃ (s : ℂ) (Q : PauliString N), s ^ 2 = 1 ∧ pauliSupport Q = pauliSupport P ∧
      toQMat U.1 * pauliStringOp P * (toQMat U.1)ᴴ = s • pauliStringOp Q := by
  let P_act (M : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) : Prop :=
    ∀ a b : Fin N → ZMod 2, ∃ (s : ℂ) (a' b' : Fin N → ZMod 2), s ^ 2 = 1 ∧
      (∀ j, (a' j ≠ 0 ∨ b' j ≠ 0) ↔ (a j ≠ 0 ∨ b j ≠ 0)) ∧
      M * Matrix.pauliHermOp a b * Mᴴ = s • Matrix.pauliHermOp a' b'
  have hmul {M₁ M₂} (h₁ : P_act M₁) (h₂ : P_act M₂) : P_act (M₁ * M₂) := fun a b ↦ by
    obtain ⟨s₂, a₂, b₂, hs₂, hsup₂, hM₂⟩ := h₂ a b
    obtain ⟨s₁, a₁, b₁, hs₁, hsup₁, hM₁⟩ := h₁ a₂ b₂
    refine ⟨s₂ * s₁, a₁, b₁, by rw [mul_pow, hs₂, hs₁, one_mul],
      fun j ↦ (hsup₁ j).trans (hsup₂ j), ?_⟩
    rw [conj_mul_assoc, hM₂, Matrix.mul_smul, Matrix.smul_mul, hM₁, smul_smul]
  have hsymp : P_act U.1 := by
    let H : Subgroup (Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) :=
      { carrier := {V | P_act V.1 ∧ P_act V.1ᴴ}
        one_mem' := ⟨fun a b ↦ ⟨1, a, b, one_pow 2, fun _ ↦ Iff.rfl, by simp⟩,
          fun a b ↦ ⟨1, a, b, one_pow 2, fun _ ↦ Iff.rfl, by simp⟩⟩
        mul_mem' := fun ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ ↦
          ⟨hmul h₁ h₂, by rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]; exact hmul h₂' h₁'⟩
        inv_mem' := fun {V} ⟨h1, h2⟩ ↦ by
          have hc := Matrix.coe_unitaryGroup_inv V
          exact ⟨by simpa [hc] using h2, by simpa [hc] using h1⟩ }
    have hle : Matrix.localCliffordGroup (Fin N) ≤ H := by
      rw [Matrix.localCliffordGroup_def, Subgroup.closure_le]
      rintro V (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have hH : P_act (Matrix.hadamardGate i).1 := fun a b ↦
          ⟨(-1 : ℂ) ^ (a i * b i).val, Function.update a i (b i), Function.update b i (a i),
            by rw [← pow_mul, mul_comm, pow_mul]; norm_num, fun j ↦ by
              by_cases hji : j = i; · subst hji; simp [or_comm]
              · simp [Function.update_of_ne hji], Matrix.hadamardGate_conj_pauliHermOp i a b⟩
        have hHct : (Matrix.hadamardGate i).1ᴴ = (Matrix.hadamardGate i).1 := by
          rw [Matrix.hadamardGate_val, ← Matrix.subsystemLift_conjTranspose,
            Matrix.hadamardMat_conjTranspose]
        exact ⟨hH, by rwa [hHct]⟩
      · have hSsup (a b : Fin N → ZMod 2) (j : Fin N) :
            (a j ≠ 0 ∨ Function.update b i (b i + a i) j ≠ 0) ↔ (a j ≠ 0 ∨ b j ≠ 0) := by
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]
            rcases zmod2_cases (a j) with ha | ha <;> rcases zmod2_cases (b j) with hb | hb <;>
              simp [ha, hb]
          · simp [Function.update_of_ne hji]
        refine ⟨fun a b ↦ ⟨(-1 : ℂ) ^ (a i * b i).val, a, Function.update b i (b i + a i),
            by rw [← pow_mul, mul_comm, pow_mul]; norm_num, hSsup a b,
            Matrix.phaseGate_conj_pauliHermOp i a b⟩, fun a b ↦ ?_⟩
        set b' := Function.update b i (b i + a i)
        have hb' : Function.update b' i (b' i + a i) = b := by
          funext j; by_cases hji : j = i
          · subst hji; simp only [b', Function.update_self]
            rcases zmod2_cases (a j) with ha | ha <;> rcases zmod2_cases (b j) with hb | hb <;>
              simp [ha, hb, zmod2_one_add_one]
          · simp [b', Function.update_of_ne hji]
        have hfwd := Matrix.phaseGate_conj_pauliHermOp i a b'; rw [hb'] at hfwd
        have hs : ((-1 : ℂ) ^ (a i * b' i).val) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rcases unitary_mul_conj (Matrix.phaseGate i).2 with ⟨_, hSS'⟩
        refine ⟨(-1 : ℂ) ^ (a i * b' i).val, a, b', hs, hSsup a b, ?_⟩
        have h' := congrArg (fun M ↦ ((-1 : ℂ) ^ (a i * b' i).val) •
          ((Matrix.phaseGate i).1ᴴ * M * (Matrix.phaseGate i).1)) hfwd
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, hs, one_smul] at h'
        have hL : (Matrix.phaseGate i).1ᴴ * ((Matrix.phaseGate i).1 * Matrix.pauliHermOp a b' *
            (Matrix.phaseGate i).1ᴴ) * (Matrix.phaseGate i).1 = Matrix.pauliHermOp a b' := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS', Matrix.one_mul, Matrix.mul_assoc,
            hSS', Matrix.mul_one]
        rw [hL] at h'; rw [Matrix.conjTranspose_conjTranspose]; exact h'.symm
    exact (hle hU).1
  obtain ⟨s, a', b', hs, hsup, hconj⟩ :=
    hsymp (fun j ↦ (pauliOpToSymp (P j)).1) (fun j ↦ (pauliOpToSymp (P j)).2)
  refine ⟨s, fun j ↦ sympToPauliOp (a' j) (b' j), hs, ?_, ?_⟩
  · ext j; simp only [mem_pauliSupport]
    exact (sympToPauliOp_ne_I_iff (a' j) (b' j)).trans
      ((hsup j).trans (pauliOpToSymp_ne_I_iff (P j)).symm)
  · rw [pauliStringOp_eq_toQMat_pauliHermOp P, pauliStringOp_eq_toQMat_pauliHermOp,
      ← toQMat_mul, ← toQMat_conj, ← toQMat_mul, ← toQMat_smul]
    congr 1; rw [hconj]; congr 2 <;> funext j <;> simp [pauliOpToSymp_sympToPauliOp]
private lemma localCliffordProjN_localClifford_comm {N : ℕ} (z : Fin N → Bool)
    {U : QMat N} (hU : U ∈ (Matrix.localCliffordFinset (Fin N) : Finset (QMat N))) (X : QMat N) :
    localCliffordProjN z (U * X * Uᴴ) = U * localCliffordProjN z X * Uᴴ := by
  have hU' : U ∈ Matrix.subgroupFinset (Matrix.localCliffordGroup (Fin N))
      Matrix.localCliffordGroup_finite := by rwa [← Matrix.localCliffordFinset_def (Fin N)]
  obtain ⟨V, hVG, hVU⟩ := (Matrix.mem_subgroupFinset _ _ U).mp hU'
  rw [show U = toQMat V.1 from hVU.symm]
  conv_lhs => rw [pauli_basis_expansion X]
  conv_rhs => rw [pauli_basis_expansion X]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_; congr 1
  obtain ⟨s, Q, _, hsup, hconj⟩ := localCliffordGroup_preserves_support hVG P
  rw [hconj, map_smul, localCliffordProjN_apply_pauliStringOp,
    localCliffordProjN_apply_pauliStringOp, hsup]; split_ifs <;> simp [hconj]

/-- Unconditional random-Pauli (`Matrix.localCliffordFinset`) noisy shadow map decomposition
(`main.tex:471`). -/
theorem localCliffordShadowMap_eq_proj {N : ℕ} (Λ : QMat N →ₗ[ℂ] QMat N) :
    groupShadowMap (Matrix.localCliffordFinset (Fin N)) Λ =
      ∑ z : Fin N → Bool,
        (superopTrace (((compBasisMeasMap N).comp Λ).comp (localCliffordProjN z)) /
          (3 : ℂ) ^ (supportOfBool z).card) • localCliffordProjN z := by
  let S : Finset (QMat N) := Matrix.localCliffordFinset (Fin N); change groupShadowMap S Λ = _
  have hSdef : S = Matrix.subgroupFinset (Matrix.localCliffordGroup (Fin N))
      Matrix.localCliffordGroup_finite := Matrix.localCliffordFinset_def (Fin N)
  set T := groupShadowMap S Λ
  have hcomm (V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ)
      (hV : V ∈ Matrix.localCliffordGroup (Fin N)) (X : QMat N) :
      T (toQMat V.1 * X * (toQMat V.1)ᴴ) = toQMat V.1 * T X * (toQMat V.1)ᴴ := by
    dsimp [T]; rw [groupShadowMap_def, hSdef]; exact channelTwirl_subgroupFinset_comm _ _ _ hV X
  have hdiag := pauli_diag_of_pauli_comm (T := T) fun R X ↦ by
    rw [← pauliOpUnitary_conj_eq_pauliStringOp R X, ← pauliOpUnitary_conj_eq_pauliStringOp R (T X)]
    exact hcomm _ (Matrix.pauliOpUnitary_mem_localCliffordGroup _ _) X
  have hsupp_eq (P Q : PauliString N) (hsupp : pauliSupport P = pauliSupport Q) :
      pauliTransferEntry T P P = pauliTransferEntry T Q Q := by
    obtain ⟨VP, sP, hVPG, hsP, hVP⟩ := exists_localClifford_to_X P
    obtain ⟨VQ, sQ, hVQG, hsQ, hVQ⟩ := exists_localClifford_to_X Q
    rw [show (fun j ↦ if P j = .I then PauliOp.I else .X) =
        (fun j ↦ if Q j = .I then PauliOp.I else .X) from funext fun j ↦ by
          have hj : P j ≠ .I ↔ Q j ≠ .I := by
            simpa [mem_pauliSupport] using Finset.ext_iff.mp hsupp j
          by_cases hPj : P j = .I
          · simp [hPj, show Q j = .I by by_contra h; exact hj.mpr h hPj]
          · simp [hPj, hj.mp hPj]] at hVP
    exact (pauliTransferEntry_diag_eq_of_conj hdiag (hcomm VP hVPG) hsP hVP).symm.trans
      (pauliTransferEntry_diag_eq_of_conj hdiag (hcomm VQ hVQG) hsQ hVQ)
  have hne : S.Nonempty := by rw [hSdef]; exact Matrix.subgroupFinset_nonempty _ _
  have hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ := fun U hU ↦ by
    rw [hSdef] at hU; exact Matrix.mem_unitaryGroup_of_mem_subgroupFinset hU
  have heig (z : Fin N → Bool) (P : PauliString N) (hP : pauliSupport P = supportOfBool z) :
      pauliTransferEntry T P P =
        superopTrace (((compBasisMeasMap N).comp Λ).comp (localCliffordProjN z)) /
          (3 : ℂ) ^ (supportOfBool z).card := by
    have htr_eq : superopTrace (T.comp (localCliffordProjN z)) =
        superopTrace (((compBasisMeasMap N).comp Λ).comp (localCliffordProjN z)) := by
      dsimp [T]; rw [groupShadowMap_def]
      exact superopTrace_channelTwirl_comp_of_comm hne hU _ _
        (fun U hUS ↦ localCliffordProjN_localClifford_comm z hUS)
    have htr_val : superopTrace (T.comp (localCliffordProjN z)) =
        (3 : ℂ) ^ (supportOfBool z).card * pauliTransferEntry T P P := by
      rw [superopTrace_eq_sum_pauliTransferEntry]
      have hterm (Q : PauliString N) : pauliTransferEntry (T.comp (localCliffordProjN z)) Q Q =
          (if pauliSupport Q = supportOfBool z then (1 : ℂ) else 0) * pauliTransferEntry T P P := by
        rw [pauliTransferEntry_def, LinearMap.comp_apply, localCliffordProjN_apply_pauliStringOp]
        split_ifs with hQ
        · rw [one_mul, ← pauliTransferEntry_def, hsupp_eq Q P (hQ.trans hP.symm)]
        · simp
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_boole, card_pauliSupport_eq, Nat.cast_pow,
        Nat.cast_ofNat]
    rw [← htr_eq, htr_val, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
  refine linearMap_eq_of_pauliStringOp fun P ↦ ?_
  rw [hdiag P, sum_localCliffordProjN_apply_pauliStringOp,
    heig (fun j ↦ decide (P j ≠ .I)) P (by ext j; simp [mem_pauliSupport, supportOfBool_def])]

/-- Noiseless random-Pauli eigenvalue $f_z = 3^{-|z|}$ (`main.tex:482`). -/
theorem localCliffordShadowMap_noiseless_coeff {N : ℕ} (z : Fin N → Bool) :
    superopTrace (((compBasisMeasMap N).comp LinearMap.id).comp (localCliffordProjN z)) /
      (3 : ℂ) ^ (supportOfBool z).card = (3 : ℂ)⁻¹ ^ (supportOfBool z).card := by
  let Pz : PauliString N := fun j ↦ if z j = true then .Z else .I
  have hnum : superopTrace (((compBasisMeasMap N).comp LinearMap.id).comp (localCliffordProjN z)) =
      1 := by
    rw [superopTrace_eq_sum_pauliTransferEntry, Finset.sum_eq_single_of_mem Pz (Finset.mem_univ Pz)]
    · have hsupp : pauliSupport Pz = supportOfBool z := by
        ext j; simp only [mem_pauliSupport, supportOfBool_def, Finset.mem_filter, Finset.mem_univ,
          true_and, Pz]; cases z j <;> simp
      have hZ : ∀ j : Fin N, Pz j = .I ∨ Pz j = .Z := fun j ↦ by dsimp [Pz]; split_ifs <;> simp
      rw [pauliTransferEntry_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        localCliffordProjN_apply_pauliStringOp, ite_eq_left_iff.mpr fun h ↦ absurd hsupp h,
        compBasisMeasMap_apply_pauliStringOp, ite_eq_left_iff.mpr fun h ↦ absurd hZ h,
        trace_pauliStringOp_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        inv_mul_cancel₀ (two_pow_ne_zero N)]
    · intro P _ hPPz
      rw [pauliTransferEntry_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        localCliffordProjN_apply_pauliStringOp]
      split_ifs with hsupp
      · have hnotZ : ¬∀ j : Fin N, P j = .I ∨ P j = .Z := by
          intro hZ; apply hPPz; funext j; have hj := Finset.ext_iff.mp hsupp j
          simp only [mem_pauliSupport, supportOfBool_def, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj
          dsimp [Pz]; split_ifs with hz
          · rcases hZ j with hI | hZj; · exact absurd hI (hj.mpr hz)
            · exact hZj
          · by_contra hne; exact hz (hj.mp hne)
        rw [compBasisMeasMap_apply_pauliStringOp, ite_eq_right_iff.mpr fun h ↦ absurd h hnotZ,
          Matrix.mul_zero, Matrix.trace_zero, mul_zero]
      · simp
  rw [hnum, one_div, inv_pow]

/-- Tensor-product lifting of site-local single-qubit superoperators (`main.tex:199`). -/
noncomputable def piKroneckerChannel {N : ℕ}
    (Λ : Fin N → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) :
    QMat N →ₗ[ℂ] QMat N where
  toFun X := ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
    (X * pauliStringOp P).trace • Matrix.piKronecker fun i ↦ Λ i (pauliMat (P i))
  map_add' X Y := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun P _ ↦ by rw [Matrix.add_mul, Matrix.trace_add, add_smul]
  map_smul' c X := by
    rw [RingHom.id_apply, smul_comm]; congr 1; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul]
theorem piKroneckerChannel_def {N : ℕ}
    (Λ : Fin N → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) (X : QMat N) :
    piKroneckerChannel Λ X = ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
      (X * pauliStringOp P).trace • Matrix.piKronecker fun i ↦ Λ i (pauliMat (P i)) := by rfl
private lemma single_pauli_basis_expansion (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = (2 : ℂ)⁻¹ • ∑ p : PauliOp, (A * pauliMat p).trace • pauliMat p := by
  ext i j; rw [Matrix.smul_apply, Matrix.sum_apply, sum_pauliOp]
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals (simp [Complex.I_sq]; ring)

/-- Tensor-product action of `piKroneckerChannel`:
$(\bigotimes_i \Lambda_i)(\bigotimes_i A_i) = \bigotimes_i \Lambda_i(A_i)$. -/
theorem piKroneckerChannel_apply_piKronecker {N : ℕ}
    (Λ : Fin N → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    piKroneckerChannel Λ (Matrix.piKronecker A) = Matrix.piKronecker fun i ↦ Λ i (A i) := by
  ext x y; rw [piKroneckerChannel_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.piKronecker_apply]
  have hsite (i : Fin N) : Λ i (A i) (x i) (y i) =
      (2 : ℂ)⁻¹ * ∑ p : PauliOp, (A i * pauliMat p).trace * Λ i (pauliMat p) (x i) (y i) := by
    conv_lhs => rw [single_pauli_basis_expansion (A i)]
    simp only [map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [hsite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow]
  congr 1; rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [pauliStringOp_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker, Matrix.smul_apply,
    Matrix.piKronecker_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Single-qubit local-Clifford noisy shadow parameter
$f_i = \frac{1}{6}\mathrm{Tr}(Z\Lambda_i[Z])$. -/
noncomputable def siteShadowParam
    (Λ_i : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (3 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (pauliMat .Z * Λ_i (pauliMat .Z)).trace)
theorem siteShadowParam_def
    (Λ_i : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    siteShadowParam Λ_i = (3 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (pauliMat .Z * Λ_i (pauliMat .Z)).trace) := by
  rfl

private lemma compBasisMeasMap_apply_piKronecker {N : ℕ}
    (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    compBasisMeasMap N (Matrix.piKronecker B) =
      Matrix.piKronecker fun i ↦ Matrix.diagonal (Matrix.diag (B i)) := by
  ext x y; simp only [compBasisMeasMap_apply, Matrix.diagonal_apply, Matrix.diag_apply,
    Matrix.piKronecker_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
private lemma localCliffordShadowMap_piKronecker_coeff {N : ℕ}
    (Λ_site : Fin N → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    (hTP : ∀ i X, (Λ_site i X).trace = X.trace) (z : Fin N → Bool) :
    superopTrace (((compBasisMeasMap N).comp (piKroneckerChannel Λ_site)).comp
        (localCliffordProjN z)) / (3 : ℂ) ^ (supportOfBool z).card =
      ∏ i : Fin N, if z i = true then siteShadowParam (Λ_site i) else 1 := by
  let c : Fin N → PauliOp → ℂ := fun i p ↦
    (2 : ℂ)⁻¹ * (pauliMat p * Matrix.diagonal (Matrix.diag (Λ_site i (pauliMat p)))).trace
  have hcI (i : Fin N) : c i .I = 1 := by
    dsimp [c]; rw [pauliMat_I, Matrix.one_mul, Matrix.trace_diagonal,
      show ∑ a : Fin 2, Matrix.diag (Λ_site i 1) a = (Λ_site i 1).trace from rfl, hTP i 1,
      Matrix.trace_one, Fintype.card_fin]; norm_num
  have hcX (i : Fin N) : c i .X = 0 := by
    dsimp [c]; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hcY (i : Fin N) : c i .Y = 0 := by
    dsimp [c]; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hcZ (i : Fin N) : c i .Z = (2 : ℂ)⁻¹ * (pauliMat .Z * Λ_site i (pauliMat .Z)).trace := by
    dsimp [c]; congr 1; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hnum : superopTrace (((compBasisMeasMap N).comp (piKroneckerChannel Λ_site)).comp
        (localCliffordProjN z)) = ∏ i : Fin N, if z i = true then c i .Z else 1 := by
    rw [superopTrace_eq_sum_pauliTransferEntry]
    have hterm (Q : PauliString N) :
        pauliTransferEntry (((compBasisMeasMap N).comp (piKroneckerChannel Λ_site)).comp
            (localCliffordProjN z)) Q Q =
          if pauliSupport Q = supportOfBool z then ∏ i : Fin N, c i (Q i) else 0 := by
      rw [pauliTransferEntry_def, LinearMap.comp_apply, LinearMap.comp_apply,
        localCliffordProjN_apply_pauliStringOp]
      split_ifs with hsupp
      · rw [pauliStringOp_def, piKroneckerChannel_apply_piKronecker,
          compBasisMeasMap_apply_piKronecker, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
        simp_rw [c, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          inv_pow]
      · simp
    simp_rw [hterm, ← Finset.sum_filter]
    rw [filter_pauliSupport_eq_piFinset, ← Finset.prod_univ_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs with hz
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hcX i, hcY i, zero_add, zero_add]
    · rw [Finset.sum_singleton, hcI i]
  rw [hnum, show (3 : ℂ) ^ (supportOfBool z).card = ∏ i : Fin N, if z i = true then (3 : ℂ) else 1
    by rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, supportOfBool_def],
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs with hz
  · rw [siteShadowParam_def, hcZ i, div_eq_inv_mul]
  · simp

/-- Product-noise tensor-product factorization for random-Pauli noisy shadows (`main.tex:199`). -/
theorem localCliffordShadowMap_piKronecker {N : ℕ}
    (Λ_site : Fin N → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    (hTP : ∀ i X, (Λ_site i X).trace = X.trace) (P : PauliString N) :
    groupShadowMap (Matrix.localCliffordFinset (Fin N)) (piKroneckerChannel Λ_site)
        (pauliStringOp P) =
      Matrix.piKronecker fun i ↦
        siteShadowParam (Λ_site i) • pauliMat (P i) +
          (((1 - siteShadowParam (Λ_site i)) / 2) * (pauliMat (P i)).trace) • 1 := by
  rw [localCliffordShadowMap_eq_proj, sum_localCliffordProjN_apply_pauliStringOp,
    localCliffordShadowMap_piKronecker_coeff Λ_site hTP]
  ext x y; rw [Matrix.smul_apply, smul_eq_mul, pauliStringOp_apply, Matrix.piKronecker_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; by_cases hPi : P i = .I
  · simp only [hPi, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      one_mul, pauliMat_I, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  · simp only [hPi, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, trace_pauliMat,
      mul_zero, zero_smul, add_zero, Matrix.smul_apply, smul_eq_mul]

/-! ### 6. Case-1 Counterexamples & Repairs (`main.tex:467, 482`) and $N = 2$ Non-Vacuity Witness -/

/-- Repaired PTM coefficient formula for global Clifford noisy shadows (`main.tex:467` repair). -/
theorem cliffordShadowMap_pauli_coeff_eq {N : ℕ} (hN : 1 ≤ N) {Λ : QMat N →ₗ[ℂ] QMat N}
    (hTP : ∀ X, (Λ X).trace = X.trace) (P Q : PauliString N) :
    let f := superopTrace (((compBasisMeasMap N).comp Λ).comp (adjProjN N)) / ((4 : ℂ) ^ N - 1)
    pauliTransferEntry (groupShadowMap (Matrix.cliffordFinset (Fin N)) Λ) P Q =
      if P = Q then f + (1 - f) * (if P = fun _ ↦ .I then 1 else 0) else 0 := by
  intro f; rw [pauliTransferEntry_def, cliffordShadowMap_eq_proj hN hTP, LinearMap.add_apply,
    LinearMap.smul_apply, trivProjN_apply_pauliStringOp, adjProjN_apply_pauliStringOp]
  by_cases hQ : Q = fun _ ↦ .I
  · subst hQ; simp only [↓reduceIte, smul_zero, add_zero, trace_pauliStringOp_mul]
    by_cases hP : P = fun _ ↦ .I; · subst hP; simp
    · simp [hP]
  · simp only [hQ, ↓reduceIte, zero_add, Matrix.mul_smul, Matrix.trace_smul,
      trace_pauliStringOp_mul, smul_eq_mul]
    by_cases hPQ : P = Q
    · subst hPQ; simp only [↓reduceIte, hQ, mul_zero, add_zero]
      field_simp [two_pow_ne_zero N]; rfl
    · simp [hPQ]

/-- Case-1 counterexample to the swapped Kronecker delta in `main.tex:467`. -/
theorem eq_b4_clifford_ptm_counterexample :
    let ω : ℂ := 1 / 3; let P_I : PauliString 1 := fun _ ↦ .I; let P_Z : PauliString 1 := fun _ ↦ .Z
    pauliTransferEntry (groupShadowMap (Matrix.cliffordFinset (Fin 1)) LinearMap.id) P_I P_I = 1 ∧
    pauliTransferEntry (groupShadowMap (Matrix.cliffordFinset (Fin 1)) LinearMap.id) P_Z P_Z = ω ∧
    pauliTransferEntry (groupShadowMap (Matrix.cliffordFinset (Fin 1)) LinearMap.id) P_I P_I ≠
      (1 + (ω - 1) * if P_I = fun _ ↦ .I then 1 else 0) ∧
    pauliTransferEntry (groupShadowMap (Matrix.cliffordFinset (Fin 1)) LinearMap.id) P_Z P_Z ≠
      (1 + (ω - 1) * if P_Z = fun _ ↦ .I then 1 else 0) := by
  intro ω P_I P_Z
  have hf : superopTrace (((compBasisMeasMap 1).comp LinearMap.id).comp (adjProjN 1)) /
      ((4 : ℂ) ^ 1 - 1) = ω := by
    rw [cliffordShadowMap_noiseless_f (le_refl 1)]; dsimp [ω]; norm_num
  have hne : P_Z ≠ fun _ ↦ .I := fun h ↦ by have := congr_fun h 0; simp [P_Z] at this
  have hI : pauliTransferEntry (groupShadowMap (Matrix.cliffordFinset (Fin 1)) LinearMap.id)
      P_I P_I = 1 := by
    have h := cliffordShadowMap_pauli_coeff_eq (N := 1) (le_refl 1) (Λ := LinearMap.id)
      (fun _ ↦ rfl) P_I P_I; dsimp only at h; rw [hf] at h; simpa [P_I] using h
  have hZ : pauliTransferEntry (groupShadowMap (Matrix.cliffordFinset (Fin 1)) LinearMap.id)
      P_Z P_Z = ω := by
    have h := cliffordShadowMap_pauli_coeff_eq (N := 1) (le_refl 1) (Λ := LinearMap.id)
      (fun _ ↦ rfl) P_Z P_Z; dsimp only at h; rw [hf] at h; simpa [hne] using h
  exact ⟨hI, hZ, by rw [hI]; simp [P_I, ω], by rw [hZ]; simp [hne, ω]⟩

/-- Repaired PTM coefficient formula for product-noise random-Pauli shadows
(`main.tex:482` repair). -/
theorem localCliffordShadowMap_pauli_coeff_eq {N : ℕ}
    (Λ_site : Fin N → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    (hTP : ∀ i X, (Λ_site i X).trace = X.trace) (P Q : PauliString N) :
    pauliTransferEntry
        (groupShadowMap (Matrix.localCliffordFinset (Fin N)) (piKroneckerChannel Λ_site)) P Q =
      if P = Q then ∏ i : Fin N, (siteShadowParam (Λ_site i) +
        (1 - siteShadowParam (Λ_site i)) * (if P i = .I then 1 else 0)) else 0 := by
  rw [pauliTransferEntry_def, localCliffordShadowMap_eq_proj,
    sum_localCliffordProjN_apply_pauliStringOp, localCliffordShadowMap_piKronecker_coeff Λ_site hTP,
    Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul, smul_eq_mul]
  by_cases hPQ : P = Q
  · subst hPQ; simp only [↓reduceIte]
    rw [mul_comm _ ((2 : ℂ) ^ N), inv_mul_cancel_left₀ (two_pow_ne_zero N)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; by_cases hPi : P i = .I <;> simp [hPi]
  · simp [hPQ]

/-- Case-1 counterexample to the swapped Kronecker delta in `main.tex:482`. -/
theorem eq_b7_pauli_ptm_counterexample :
    let ω₁ : ℂ := 1 / 3; let P_I : PauliString 1 := fun _ ↦ .I; let P_Z : PauliString 1 :=
      fun _ ↦ .Z
    pauliTransferEntry (groupShadowMap (Matrix.localCliffordFinset (Fin 1)) LinearMap.id) P_I P_I =
      1 ∧
    pauliTransferEntry (groupShadowMap (Matrix.localCliffordFinset (Fin 1)) LinearMap.id) P_Z P_Z =
      ω₁ ∧
    pauliTransferEntry (groupShadowMap (Matrix.localCliffordFinset (Fin 1)) LinearMap.id) P_I P_I ≠
      (1 + (ω₁ - 1) * if P_I 0 = .I then 1 else 0) ∧
    pauliTransferEntry (groupShadowMap (Matrix.localCliffordFinset (Fin 1)) LinearMap.id) P_Z P_Z ≠
      (1 + (ω₁ - 1) * if P_Z 0 = .I then 1 else 0) := by
  intro ω₁ P_I P_Z
  have hid : (LinearMap.id : QMat 1 →ₗ[ℂ] QMat 1) =
      piKroneckerChannel (fun _ : Fin 1 ↦ LinearMap.id) := by
    ext X i j; conv_lhs => rw [pauli_basis_expansion X]
    simp [piKroneckerChannel_def, pauliStringOp_def]
  have hsite : siteShadowParam (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) = ω₁ := by
    rw [siteShadowParam_def, LinearMap.id_apply, trace_pauliMat_mul]; dsimp [ω₁]; norm_num
  have hI : pauliTransferEntry
      (groupShadowMap (Matrix.localCliffordFinset (Fin 1)) LinearMap.id) P_I P_I = 1 := by
    rw [hid, localCliffordShadowMap_pauli_coeff_eq (fun _ ↦ LinearMap.id) (fun _ _ ↦ rfl)]
    simp [P_I, hsite]
  have hZ : pauliTransferEntry
      (groupShadowMap (Matrix.localCliffordFinset (Fin 1)) LinearMap.id) P_Z P_Z = ω₁ := by
    rw [hid, localCliffordShadowMap_pauli_coeff_eq (fun _ ↦ LinearMap.id) (fun _ _ ↦ rfl)]
    simp [P_Z, hsite]
  exact ⟨hI, hZ, by rw [hI]; simp [P_I, ω₁], by rw [hZ]; simp [P_Z, ω₁]⟩

/-- Single-qubit depolarizing channel
$\Lambda_1(X) = \frac{1}{2} X + \frac{1}{4}\mathrm{Tr}(X) I$. -/
noncomputable def singleQubitHalfDepol :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := (1 / 2 : ℂ) • X + (X.trace / 4) • 1
  map_add' X Y := by rw [Matrix.trace_add, add_div, smul_add, add_smul]; abel
  map_smul' c X := by
    rw [RingHom.id_apply, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_add, smul_smul,
      smul_smul, smul_smul, mul_comm c (1 / 2 : ℂ)]

/-- Two-qubit product depolarizing channel $\Lambda_2 = \Lambda_1 \otimes \Lambda_1$. -/
noncomputable def twoQubitDepolChannel : QMat 2 →ₗ[ℂ] QMat 2 :=
  piKroneckerChannel fun _ : Fin 2 ↦ singleQubitHalfDepol

private noncomputable def singleDepolProb : PauliOp → ℝ | .I => 5 / 8 | _ => 1 / 8
private lemma singleQubitHalfDepol_trace (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitHalfDepol X).trace = X.trace := by
  change ((1 / 2 : ℂ) • X + (X.trace / 4) • 1).trace = X.trace
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]; ring
private lemma singleQubitHalfDepol_pauli (p : PauliOp) :
    singleQubitHalfDepol (pauliMat p) = (if p = .I then (1 : ℂ) else 1 / 2) • pauliMat p := by
  change (1 / 2 : ℂ) • pauliMat p + ((pauliMat p).trace / 4) • 1 = _
  rw [trace_pauliMat]; split_ifs with hp
  · subst hp; rw [pauliMat_I, ← add_smul]; congr 1; norm_num
  · simp
private lemma twoQubitDepolChannel_pauli (P : PauliString 2) :
    twoQubitDepolChannel (pauliStringOp P) =
      (∏ j : Fin 2, if P j = .I then (1 : ℂ) else 1 / 2) • pauliStringOp P := by
  conv_lhs => rw [twoQubitDepolChannel, pauliStringOp_def, piKroneckerChannel_apply_piKronecker]
  ext x y; rw [Matrix.smul_apply, smul_eq_mul, pauliStringOp_apply, Matrix.piKronecker_apply,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [singleQubitHalfDepol_pauli, Matrix.smul_apply, smul_eq_mul]
private lemma twoQubitDepolChannel_eq_stochastic :
    twoQubitDepolChannel =
      stochasticPauliChannel (fun P : PauliString 2 ↦ ∏ i : Fin 2, singleDepolProb (P i)) := by
  have hp_nonneg : ∀ P : PauliString 2, 0 ≤ ∏ i : Fin 2, singleDepolProb (P i) := fun P ↦
    Finset.prod_nonneg fun i _ ↦ by cases P i <;> norm_num [singleDepolProb]
  refine linearMap_eq_of_pauliStringOp fun Q ↦ ?_
  rw [twoQubitDepolChannel_pauli, stochasticPauliChannel_apply hp_nonneg]
  simp_rw [pauliStringOp_conj_pauliStringOp, smul_smul, ← Finset.sum_smul]; congr 1; symm
  have hterm (A : PauliString 2) :
      ((∏ i : Fin 2, singleDepolProb (A i) : ℝ) : ℂ) * (pauliCommSign A Q : ℂ) =
        ∏ i : Fin 2, (singleDepolProb (A i) : ℂ) *
          (if A i = .I ∨ Q i = .I ∨ A i = Q i then (1 : ℂ) else -1) := by
    rw [Complex.ofReal_prod, pauliCommSign_def, Int.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin 2) (a : PauliOp) ↦
    (singleDepolProb a : ℂ) * (if a = .I ∨ Q i = .I ∨ a = Q i then (1 : ℂ) else -1))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sum_pauliOp]; cases Q i <;> simp [singleDepolProb] <;> norm_num

/-- Unconditional $N = 2$ non-vacuity witness for global Clifford and random-Pauli noisy shadows. -/
theorem twoQubitDepol_nonvacuity_witness :
    let Λ := twoQubitDepolChannel
    let f := superopTrace (((compBasisMeasMap 2).comp Λ).comp (adjProjN 2)) / ((4 : ℂ) ^ 2 - 1)
    QuantumInformation.IsQuantumChannel Λ ∧ f = 1 / 12 ∧ f ≠ 0 ∧ f ≠ 1 ∧
      siteShadowParam singleQubitHalfDepol = 1 / 6 ∧
      (∀ P : QMat 2, groupShadowMap (Matrix.cliffordFinset (Fin 2)) Λ P =
          (1 / 12 : ℂ) • P + ((11 / 48 : ℂ) * P.trace) • 1) ∧
      (∀ P : PauliString 2,
        groupShadowMap (Matrix.localCliffordFinset (Fin 2)) Λ (pauliStringOp P) =
          Matrix.piKronecker fun i ↦
            (1 / 6 : ℂ) • pauliMat (P i) + ((5 / 12 : ℂ) * (pauliMat (P i)).trace) • 1) := by
  intro Λ f
  have hchan : QuantumInformation.IsQuantumChannel Λ := by
    change QuantumInformation.IsQuantumChannel twoQubitDepolChannel
    rw [twoQubitDepolChannel_eq_stochastic]
    refine isQuantumChannel_stochasticPauliChannel (fun P ↦ Finset.prod_nonneg fun i _ ↦ by
      cases P i <;> norm_num [singleDepolProb]) ?_
    rw [← Fintype.prod_sum (fun (_ : Fin 2) (a : PauliOp) ↦ singleDepolProb a)]
    simp [sum_pauliOp, singleDepolProb]; norm_num
  have hsite : siteShadowParam singleQubitHalfDepol = 1 / 6 := by
    rw [siteShadowParam_def, singleQubitHalfDepol_pauli]
    simp only [reduceCtorEq, ↓reduceIte, Matrix.mul_smul, Matrix.trace_smul, trace_pauliMat_mul,
      smul_eq_mul]; norm_num
  have hf : f = 1 / 12 := by
    have hnum : superopTrace (((compBasisMeasMap 2).comp Λ).comp (adjProjN 2)) = 5 / 4 := by
      rw [superopTrace_eq_sum_pauliTransferEntry]
      have hterm (P : PauliString 2) :
          pauliTransferEntry (((compBasisMeasMap 2).comp Λ).comp (adjProjN 2)) P P =
            (if ∀ j : Fin 2, P j = .I ∨ P j = .Z then
              (∏ j : Fin 2, if P j = .I then (1 : ℂ) else 1 / 2) else 0) -
              (if P = fun _ ↦ .I then (1 : ℂ) else 0) := by
        rw [pauliTransferEntry_def, LinearMap.comp_apply, LinearMap.comp_apply,
          adjProjN_apply_pauliStringOp]
        by_cases hP : P = fun _ ↦ .I
        · subst hP; simp
        · simp only [hP, ↓reduceIte, sub_zero, Λ, twoQubitDepolChannel_pauli, map_smul,
            compBasisMeasMap_apply_pauliStringOp]
          split_ifs with hZ
          · rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul, smul_eq_mul]
            simp only [↓reduceIte]; field_simp [two_pow_ne_zero 2]
          · simp
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.sum_filter]
      rw [show (Finset.univ.filter fun P : PauliString 2 ↦ ∀ j : Fin 2, P j = .I ∨ P j = .Z) =
          Fintype.piFinset fun _ : Fin 2 ↦ ({PauliOp.I, PauliOp.Z} : Finset PauliOp) by ext P; simp,
        ← Finset.prod_univ_sum
          (t := fun _ : Fin 2 ↦ ({PauliOp.I, PauliOp.Z} : Finset PauliOp))
          (f := fun _ a ↦ if a = .I then (1 : ℂ) else 1 / 2)]
      simp only [Finset.mem_univ, ↓reduceIte,
        Finset.sum_insert (by decide : PauliOp.I ∉ ({PauliOp.Z} : Finset PauliOp)),
        Finset.sum_singleton, reduceCtorEq, Fin.prod_univ_two]; norm_num
    dsimp [f]; rw [hnum]; norm_num
  refine ⟨hchan, hf, by rw [hf]; norm_num, by rw [hf]; norm_num, hsite, fun P ↦ ?_, fun P ↦ ?_⟩
  · have h := cliffordShadowMap_apply_pauli (N := 2) (by decide) hchan.trace_eq P
    dsimp only at h
    rw [show superopTrace (((compBasisMeasMap 2).comp Λ).comp (adjProjN 2)) / ((4 : ℂ) ^ 2 - 1) =
      1 / 12 from hf] at h; rw [h]; congr 2; norm_num
  · refine (localCliffordShadowMap_piKronecker (fun _ : Fin 2 ↦ singleQubitHalfDepol)
      (fun _ X ↦ singleQubitHalfDepol_trace X) P).trans ?_
    congr 1; funext i; rw [hsite]; congr 2; norm_num

end Papers.arxiv_2402_17911
