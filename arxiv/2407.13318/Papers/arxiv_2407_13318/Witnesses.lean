module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somnath Kumar, Kunal Dey, Vikas Srivastava,
   Sumit Kumar Debnath, Ashok Kumar Das, Shehzad Ashraf Chaudhry, "Isogeny-based Post-Quantum
   Proxy Signature for Internet of Things", arXiv:2407.13318, https://arxiv.org/abs/2407.13318.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13318.Efficiency
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses (`arXiv:2407.13318`)

This module supplies public, unconditional, non-degenerate intended-domain witnesses certifying
that every standing hypothesis of our definitions, correctness theorems, and security
refutations is jointly inhabited on concrete non-trivial objects:

1. **Concrete supersingular base curve witness (`csidhBaseCurve_witness_11`)**: over `𝔽₁₁`
   (`p = 11 = 4 * 3 - 1`, prime with `p ≡ 3 (mod 4)`), `E₀ : y² = x³ + x` is elliptic, has exact
   point count `12 = 11 + 1`, and satisfies `3 ∣ |E₀(𝔽₁₁)|`.
2. **Concrete non-trivial CSIDH group action witness (`concreteCSIDHAction`)**: the cyclic abelian
   group `ZMod 17` acting freely and transitively on itself with non-trivial generator map
   `idealEval : (Fin n → ℤ) →+ ZMod 17`.
3. **Joint non-vacuity for the flagship IoT parameters (`table2Row4_joint_witness`)**:
   simultaneously exhibits a non-degenerate `CSIDHAction`, non-trivial valid keys `(PK_A, SK_A)`
   and `(PK_B, SK_B)`, a valid honest proxy share `z_B`, a valid honest proxy signature `σ`, and
   the concrete `> 93 / 100` 1-query zero-key UF-CMA forgery probability in
   `ROMSignature.eufCmaGame` (and `> 88 / 100` 2-query full impersonation probability) on the
   **same** flagship IoT instance `table2Row4`.
4. **Asymptotic non-vacuity witness (`asymptoticFamily_not_uf_cma`)**: a concrete asymptotic
   parameter family `asymptoticFamily : ℕ → CSIPSParams` satisfying `M₁ * γ₀ = λ`,
   `M₁ * M₂ * γ₁ = λ`, and `0 < L₁` for every `λ ≥ 2`, proving `¬ IsNegligible` on a concrete
   non-degenerate sequence of `CSIDHAction`s.
-/

public section

namespace Papers.arxiv_2407_13318

open scoped NNReal
open Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.ROMSignature

/-! ### 1. Concrete Supersingular Base Curve Witness (`p = 11 = 4 · 3 - 1`) -/

/-- Concrete intended-domain witness for the CSIDH base curve `E₀ : y² = x³ + x` over `𝔽₁₁`
(`11 = 4 * 3 - 1`, prime with `11 ≡ 3 (mod 4)`): `E₀` is elliptic, `|E₀(𝔽₁₁)| = 12`, and
`3 ∣ |E₀(𝔽₁₁)|`. -/
theorem csidhBaseCurve_witness_11 :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    (csidhBaseCurve 11).IsElliptic ∧
      Nat.card (csidhBaseCurve 11).toAffine.Point = 12 ∧
      3 ∣ Nat.card (csidhBaseCurve 11).toAffine.Point := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hell : (csidhBaseCurve 11).IsElliptic := csidhBaseCurve_isElliptic (by norm_num)
  have hcard : Nat.card (csidhBaseCurve 11).toAffine.Point = 12 := by
    simpa using csidhBaseCurve_card_point (p := 11) (by norm_num)
  exact ⟨hell, hcard, by rw [hcard]; decide⟩

/-! ### 2. Concrete Non-Degenerate CSIDH Group Action Witness -/

/-- Non-trivial ideal-generator homomorphism `(Fin n → ℤ) →+ ZMod m` sending
`a ↦ ∑ i, (a i : ZMod m)`. -/
def concreteIdealEval (m n : ℕ) : (Fin n → ℤ) →+ ZMod m where
  toFun a := ∑ i : Fin n, (a i : ZMod m)
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib]

/-- Concrete free transitive commutative group action of `ZMod m` on itself with base curve `0`
and non-trivial exponent homomorphism `concreteIdealEval m n`. -/
def concreteCSIDHAction (m n : ℕ) : CSIDHAction (ZMod m) (ZMod m) n where
  action := inferInstance
  free _ _ _ h := add_right_cancel h
  transitive e₁ e₂ := ⟨e₂ - e₁, sub_add_cancel e₂ e₁⟩
  baseCurve := 0
  idealEval := concreteIdealEval m n

/-- `concreteCSIDHAction 17 74` is genuinely non-degenerate: `Nontrivial (ZMod 17)`, and acting by
the constant vector `1 ∈ [-5, 5]^74` moves `baseCurve` to `74 ≠ 0 (mod 17)`. -/
theorem concreteCSIDHAction_nontrivial :
    Nontrivial (ZMod 17) ∧
      (concreteCSIDHAction 17 74).act (fun _ ↦ 1) (concreteCSIDHAction 17 74).baseCurve ≠
        (concreteCSIDHAction 17 74).baseCurve := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  rw [CSIDHAction.act_eq_vact, CSIDHAction.vact_eq]
  change (∑ _i : Fin 74, ((1 : ℤ) : ZMod 17)) + (0 : ZMod 17) ≠ 0
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.cast_one, nsmul_eq_mul, mul_one,
    add_zero]
  decide

/-! ### 3. Joint Non-Vacuity Witness on the Flagship IoT Parameter Set (`table2Row4`) -/

/-- Non-trivial valid secret key for `table2Row4` (constant vector `1 ∈ [-5, 5]^74`). -/
def iotWitnessSK : SecretKey table2Row4 :=
  fun _ _ ↦ 1

/-- Evaluation of `iotWitnessSK`: every key vector is the constant `1` vector. -/
theorem iotWitnessSK_apply (i : Fin table2Row4.L₀) : iotWitnessSK i = fun _ ↦ 1 := by
  rfl

/-- `iotWitnessSK` satisfies `IsValidSecretKey table2Row4`. -/
theorem iotWitnessSK_valid : IsValidSecretKey table2Row4 iotWitnessSK := by
  rw [isValidSecretKey_iff]
  intro i
  rw [mem_intBox, iotWitnessSK_apply, table2Row4_base_params.2]
  intro j
  norm_num

/-- Positivity of `L₀ = 65535` in `table2Row4`. -/
theorem table2Row4_L0_pos : 0 < table2Row4.L₀ := by
  rw [table2Row4_params.1]
  norm_num

/-- `1 < L₀ + 1` in `table2Row4`. -/
theorem table2Row4_one_lt_L0_succ : 1 < table2Row4.L₀ + 1 := by
  rw [table2Row4_params.1]
  norm_num

/-- `1 < L₁ + 1` in `table2Row4`. -/
theorem table2Row4_one_lt_L1_succ : 1 < table2Row4.L₁ + 1 := by
  rw [table2Row4_params.2.1]
  norm_num

/-- **Joint standing-hypothesis non-vacuity and flagship IoT disproof witness**:
on the concrete non-degenerate instance `A := concreteCSIDHAction 17 74` with the paper's flagship
IoT parameters `table2Row4 = (16, 8, 8, 2, 65535, 255)`:
1. `SK_A = SK_B = iotWitnessSK` is valid (`IsValidSecretKey`) and yields a non-trivial public key
   (`PK_A 0 ≠ E₀`);
2. An honest proxy share `zB` generated with `x = 0` verifies (`proxyShareVer = true`) and lies in
   `[-I₁, I₁]^74`;
3. An honest proxy signature `σ` generated with `ξ = 0` verifies (`proxySigVer = true`) and lies in
   `[-I₁, I₁]^74`;
4. On the **exact same instance**, the 0-signing-query, 1-hash-query `zeroKeyForger` wins
   `ROMSignature.eufCmaGame` with probability strictly greater than `93 / 100`, and the 2-query
   full impersonation adversary wins `fullImpersonationGame` with probability strictly greater than
   `88 / 100`. -/
theorem table2Row4_joint_witness :
    let A := concreteCSIDHAction 17 table2Row4.n
    let pk := derivePublicKey (P := table2Row4) A iotWitnessSK
    let H₁Share : Unit → H1Digest table2Row4 := fun _ _ ↦ ⟨1, table2Row4_one_lt_L0_succ⟩
    let H₁Sig : ProxyShare table2Row4 → H1Digest table2Row4 :=
      fun _ _ ↦ ⟨1, table2Row4_one_lt_L0_succ⟩
    let H₂Share : Unit → (Fin table2Row4.M₁ × Fin table2Row4.M₂ → ZMod 17) →
        Challenge table2Row4 := fun _ _ _ ↦ ⟨1, table2Row4_one_lt_L1_succ⟩
    let H₂Sig : ProxyShare table2Row4 → Unit →
        (Fin table2Row4.M₁ × Fin table2Row4.M₂ → ZMod 17) → Challenge table2Row4 :=
        fun _ _ _ _ ↦ ⟨1, table2Row4_one_lt_L1_succ⟩
    IsValidSecretKey table2Row4 iotWitnessSK ∧
      pk ⟨0, table2Row4_L0_pos⟩ ≠ A.baseCurve ∧
      (∃ zB : ProxyShare table2Row4,
        proxyShareGenStep A H₁Share H₂Share iotWitnessSK () (fun _ ↦ 0) = some zB ∧
        proxyShareVer A H₁Share H₂Share pk () zB = true ∧
        zB.InBox ∧
        (∃ σ : ProxySignature table2Row4,
          proxySignStep A H₁Sig H₂Sig iotWitnessSK zB () (fun _ ↦ 0) = some σ ∧
          proxySigVer A H₁Share H₂Share H₁Sig H₂Sig pk pk () zB () σ = true ∧
          σ.InBox) ∧
        (93 : ℝ≥0) / 100 <
          Game.succProbability
            (eufCmaGame (csipsROMScheme (Attr := Unit) A H₁Sig zB)
              (zeroKeyForger (Attr := Unit) A zB ())) ∧
        (88 : ℝ≥0) / 100 <
          Game.succProbability
            (fullImpersonationGame A H₁Share H₁Sig pk pk () ())) := by
  dsimp only
  let A := concreteCSIDHAction 17 table2Row4.n
  let pk := derivePublicKey (P := table2Row4) A iotWitnessSK
  let H₁Share : Unit → H1Digest table2Row4 := fun _ _ ↦ ⟨1, table2Row4_one_lt_L0_succ⟩
  let H₁Sig : ProxyShare table2Row4 → H1Digest table2Row4 :=
    fun _ _ ↦ ⟨1, table2Row4_one_lt_L0_succ⟩
  let H₂Share : Unit → (Fin table2Row4.M₁ × Fin table2Row4.M₂ → ZMod 17) →
      Challenge table2Row4 := fun _ _ _ ↦ ⟨1, table2Row4_one_lt_L1_succ⟩
  let H₂Sig : ProxyShare table2Row4 → Unit →
      (Fin table2Row4.M₁ × Fin table2Row4.M₂ → ZMod 17) → Challenge table2Row4 :=
      fun _ _ _ _ ↦ ⟨1, table2Row4_one_lt_L1_succ⟩
  have hpk_ne : pk ⟨0, table2Row4_L0_pos⟩ ≠ A.baseCurve := by
    dsimp only [pk, A]
    rw [derivePublicKey_apply, iotWitnessSK_apply]
    rw [CSIDHAction.act_eq_vact, CSIDHAction.vact_eq]
    change (∑ _i : Fin table2Row4.n, ((1 : ℤ) : ZMod 17)) + (0 : ZMod 17) ≠ 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, table2Row4_base_params.1,
      Int.cast_one, nsmul_eq_mul, mul_one, add_zero]
    decide
  have hI_le : table2Row4.I₀ ≤ table2Row4.I₁ := by
    rw [table2Row4_base_params.2, table2Row4_params.2.2.1]
    norm_num
  have hbox_any : ∀ i : Fin (table2Row4.L₀ + 1),
      ((0 : Fin table2Row4.n → ℤ) + secretAt table2Row4 iotWitnessSK i) ∈
        intBox (Fin table2Row4.n) table2Row4.I₁ := by
    intro i
    rw [zero_add, mem_intBox]
    intro j
    have hmem : |(secretAt table2Row4 iotWitnessSK i) j| ≤ (table2Row4.I₀ : ℤ) :=
      (mem_intBox.mp (secretAt_mem_intBox iotWitnessSK_valid i)) j
    exact hmem.trans (Int.ofNat_le.mpr hI_le)
  have hne : (⟨1, table2Row4_one_lt_L1_succ⟩ : Fin (table2Row4.L₁ + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  let zB : ProxyShare table2Row4 :=
    ⟨fun _ ↦ ⟨1, table2Row4_one_lt_L1_succ⟩,
      fun p ↦ (0 : Fin table2Row4.n → ℤ) + secretAt table2Row4 iotWitnessSK (H₁Share () p.1)⟩
  have hz_eq :
      proxyShareGenStep A H₁Share H₂Share iotWitnessSK () (fun _ ↦ 0) = some zB := by
    have hbox1' : ∀ p,
        (if H₂Share () (fun q ↦ A.act (0 : Fin table2Row4.n → ℤ)
            (curveAt A (derivePublicKey A iotWitnessSK) (H₁Share () q.1))) p = 0
          then (0 : Fin table2Row4.n → ℤ)
          else (0 : Fin table2Row4.n → ℤ) +
            secretAt table2Row4 iotWitnessSK (H₁Share () p.1)) ∈
          intBox (Fin table2Row4.n) table2Row4.I₁ := by
      intro p
      dsimp only [H₂Share]
      simp only [hne, ↓reduceIte]
      exact hbox_any (H₁Share () p.1)
    rw [proxyShareGenStep_eq_some A H₁Share H₂Share iotWitnessSK () (fun _ ↦ 0) hbox1']
    congr 1
  have ⟨hzver, hzbox⟩ := proxyShareVer_of_proxyShareGenStep_eq_some A H₁Share H₂Share
    iotWitnessSK () (fun _ ↦ 0) hz_eq
  let σ : ProxySignature table2Row4 :=
    ⟨fun _ ↦ ⟨1, table2Row4_one_lt_L1_succ⟩,
      fun p ↦ (0 : Fin table2Row4.n → ℤ) + secretAt table2Row4 iotWitnessSK (H₁Sig zB p.1)⟩
  have hσ_eq :
      proxySignStep A H₁Sig H₂Sig iotWitnessSK zB () (fun _ ↦ 0) = some σ := by
    have hbox2' : ∀ p,
        (if H₂Sig zB () (fun q ↦ A.act (0 : Fin table2Row4.n → ℤ)
            (curveAt A (derivePublicKey A iotWitnessSK) (H₁Sig zB q.1))) p = 0
          then (0 : Fin table2Row4.n → ℤ)
          else (0 : Fin table2Row4.n → ℤ) +
            secretAt table2Row4 iotWitnessSK (H₁Sig zB p.1)) ∈
          intBox (Fin table2Row4.n) table2Row4.I₁ := by
      intro p
      dsimp only [H₂Sig]
      simp only [hne, ↓reduceIte]
      exact hbox_any (H₁Sig zB p.1)
    rw [proxySignStep_eq_some A H₁Sig H₂Sig iotWitnessSK zB () (fun _ ↦ 0) hbox2']
    congr 1
  have ⟨hσver, hσbox⟩ := proxySigVer_of_proxySignStep_eq_some A H₁Share H₂Share H₁Sig H₂Sig
    pk iotWitnessSK () zB () (fun _ ↦ 0) hzver hσ_eq
  refine ⟨iotWitnessSK_valid, hpk_ne, zB, hz_eq, hzver, hzbox, ⟨σ, hσ_eq, hσver, hσbox⟩, ?_, ?_⟩
  · exact table2Row4_forgery_prob_gt.trans_le
      (csips_rom_uf_cma_one_query_forgery_prob (Attr := Unit) A H₁Sig zB ())
  · exact table2Row4_full_impersonation_prob_gt.trans_le
      (csips_full_impersonation_two_query_prob A H₁Share H₁Sig pk pk () ())

/-! ### 4. Concrete Asymptotic Non-Vacuity Witness -/

/-- Concrete asymptotic parameter family satisfying the paper's security-parameter equations
`M₁ * γ₀ = λ`, `M₁ * M₂ * γ₁ = λ`, `L₀ = 2 ^ γ₀ - 1`, `L₁ = 2 ^ γ₁ - 1`, `I₁ = α₀ * I₀` for every
`λ ≥ 2` (with `γ₀ = γ₁ = λ`, `M₁ = M₂ = 1`, `n = 74`, `I₀ = 5`). -/
def asymptoticFamily (lam : ℕ) : CSIPSParams where
  n := 74
  I₀ := 5
  α₀ := 74 * 1 * (2 ^ lam - 1)
  γ₀ := lam
  γ₁ := lam
  M₁ := 1
  M₂ := 1

/-- Concrete asymptotic witness of `csips_not_uf_cma_of_security_relation`: on the non-degenerate
family `asymptoticFamily` with `concreteCSIDHAction 17 74`, all paper parameter relations hold for
every `λ ≥ 2` and the 0-signing-query, 1-hash-query `zeroKeyForger` achieves non-negligible UF-CMA
advantage (`¬ IsNegligible`). -/
theorem asymptoticFamily_not_uf_cma :
    (∀ lam ≥ 2,
      (asymptoticFamily lam).n = 74 ∧
      (asymptoticFamily lam).M₁ * (asymptoticFamily lam).γ₀ = lam ∧
      (asymptoticFamily lam).M₁ * (asymptoticFamily lam).M₂ * (asymptoticFamily lam).γ₁ = lam ∧
      0 < (asymptoticFamily lam).L₁) ∧
    ¬ IsNegligible (fun lam ↦
      Game.succProbability
        (eufCmaGame
          (csipsROMScheme (Attr := Unit) (P := asymptoticFamily lam)
            (concreteCSIDHAction 17 (asymptoticFamily lam).n)
            (fun _ _ ↦ 0) ⟨fun _ ↦ 0, fun _ ↦ 0⟩)
          (zeroKeyForger (Attr := Unit) (P := asymptoticFamily lam)
            (concreteCSIDHAction 17 (asymptoticFamily lam).n)
            ⟨fun _ ↦ 0, fun _ ↦ 0⟩ ()))) := by
  refine ⟨fun lam hlam ↦ ?_, ?_⟩
  · refine ⟨by simp [asymptoticFamily], by simp [asymptoticFamily], by simp [asymptoticFamily],
      (asymptoticFamily lam).L₁_pos (by dsimp [asymptoticFamily]; omega)⟩
  · refine csips_not_uf_cma_of_security_relation
      (G := fun _ ↦ ZMod 17) (E := fun _ ↦ ZMod 17) (Attr := fun _ ↦ Unit) (M := fun _ ↦ Unit)
      asymptoticFamily (fun lam ↦ concreteCSIDHAction 17 (asymptoticFamily lam).n)
      (fun _ _ _ ↦ 0) (fun _ ↦ ⟨fun _ ↦ 0, fun _ ↦ 0⟩) (fun _ ↦ ()) ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ by simp [asymptoticFamily]
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      refine ⟨hk, ?_⟩
      change k ≤ k * 2 ^ (k - 1)
      exact Nat.le_mul_of_pos_right k Nat.one_le_two_pow

end Papers.arxiv_2407_13318
