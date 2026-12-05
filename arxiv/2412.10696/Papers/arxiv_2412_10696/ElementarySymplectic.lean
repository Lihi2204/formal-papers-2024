module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruddarraju Amrutha, Pratyusha
   Chattopadhyay, "Equality of elementary symplectic group and symplectic group",
   arXiv:2412.10696, https://arxiv.org/abs/2412.10696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10696.Defs

/-!
# Elementary Symplectic Group Identities and Identification

Formalization of Section 3 (Lemmas 3.1–3.4) of Amrutha–Chattopadhyay (`arXiv:2412.10696`):

1. Conjugation invariance of `Sp_φ(R)`, `ESp_φ(R)`, and `ESp_φ(R, I)` under head-tail stabilization
   `1 ⊥ ε` for every `ε : GL (Fin (2n - 1)) R` (Lemmas 3.1 and 3.2 in `main.tex` state the
   specializations to `ε ∈ E_{2n-1}(R)` and `ε ∈ E_{2n-1}(R, I)`, which follow immediately).
2. Vaserstein cocycle multiplication formulas for `C_φ` and `R_φ`, specialization to `ψ_n`, and
   identification `ESp_{ψ_n}(R) = ESp_{2n}(R)` and `ESp_{ψ_n}(R, I) = ESp_{2n}(R, I)` when
   `n ≥ 2` and `R = 2R` (Lemmas 3.3 and 3.4).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_10696

open Matrix Matrix.GeneralLinearGroup
open scoped commutatorElement

/-! ## 0. Private block-matrix, index, and subgroup helpers -/

section Helpers

private theorem sum_fin_two_mul {n : ℕ} {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n)
    (f : Fin (2 * n) → M) : ∑ k : Fin (2 * n), f k =
      f ⟨0, by omega⟩ + ∑ k : Fin (2 * n - 1), f ⟨k.val + 1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (by omega) : Fin (2 * n - 1 + 1) ≃ Fin (2 * n)) f,
    Fin.sum_univ_succ]
  congr 1

private theorem fin_two_mul_cases {n : ℕ} (hn : 1 ≤ n) (P : Fin (2 * n) → Prop)
    (h0 : P ⟨0, by omega⟩) (hsucc : ∀ i : Fin (2 * n - 1), P ⟨i.val + 1, by omega⟩)
    (i : Fin (2 * n)) : P i := by
  by_cases hi : i.val = 0
  · convert h0 using 1; exact Fin.ext hi
  · convert hsucc ⟨i.val - 1, by omega⟩ using 1; exact Fin.ext (by dsimp; omega)

private def block2x2 {n : ℕ} {R : Type*} (hn : 1 ≤ n) (a : R) (r c : Fin (2 * n - 1) → R)
    (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (Matrix.of (Fin.cases (Fin.cases a r) fun i ↦ Fin.cases (c i) (M i))).reindex
    (finCongr (by omega)) (finCongr (by omega))

private theorem block2x2_transpose {n : ℕ} {R : Type*} (hn : 1 ≤ n) (a : R)
    (r c : Fin (2 * n - 1) → R) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    (block2x2 hn a r c M)ᵀ = block2x2 hn a c r Mᵀ := by
  ext p q
  induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2]

private theorem block2x2_mul {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) (a₁ : R)
    (r₁ c₁ : Fin (2 * n - 1) → R) (M₁ : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) (a₂ : R)
    (r₂ c₂ : Fin (2 * n - 1) → R) (M₂ : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    block2x2 hn a₁ r₁ c₁ M₁ * block2x2 hn a₂ r₂ c₂ M₂ =
      block2x2 hn (a₁ * a₂ + r₁ ⬝ᵥ c₂) (fun j ↦ a₁ * r₂ j + vecMul r₁ M₂ j)
        (fun i ↦ c₁ i * a₂ + (M₁ *ᵥ c₂) i) (vecMulVec c₁ r₂ + M₁ * M₂) := by
  ext p q
  rw [Matrix.mul_apply, sum_fin_two_mul hn]
  induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2, mulVec, vecMul, dotProduct, Matrix.mul_apply, vecMulVec_apply]

private theorem onePerp_eq_block2x2 {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    onePerp hn M = block2x2 hn 1 0 0 M := by
  ext p q
  induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2]

private theorem vasersteinCMatrix_eq_block2x2 {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (v : Fin (2 * n - 1) → R) :
    vasersteinCMatrix hn φ v = block2x2 hn 1 0 v (vasersteinAlphaMatrix hn φ v) := by
  ext p q
  induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2]

private theorem vasersteinRMatrix_eq_block2x2 {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (v : Fin (2 * n - 1) → R) :
    vasersteinRMatrix hn φ v = block2x2 hn 1 v 0 (vasersteinBetaMatrix hn φ v) := by
  ext p q
  induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2]

private theorem eq_block2x2 {n : ℕ} {R : Type*} (hn : 1 ≤ n)
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    M = block2x2 hn (M ⟨0, by omega⟩ ⟨0, by omega⟩)
      (fun j ↦ M ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) (phiCol hn M) (phiSub hn M) := by
  ext p q
  induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2]

private theorem phiCol_block2x2 {n : ℕ} {R : Type*} (hn : 1 ≤ n) (a : R)
    (r c : Fin (2 * n - 1) → R) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    phiCol hn (block2x2 hn a r c M) = c := by
  funext i; simp [block2x2]

private theorem phiSub_block2x2 {n : ℕ} {R : Type*} (hn : 1 ≤ n) (a : R)
    (r c : Fin (2 * n - 1) → R) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    phiSub hn (block2x2 hn a r c M) = M := by
  ext i j; simp [block2x2]

private theorem comap_conj_eq_map_conj_inv {G : Type*} [Group G] (H : Subgroup G) (h : G) :
    H.comap (MulAut.conj h).toMonoidHom = H.map (MulAut.conj h⁻¹).toMonoidHom := by
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inv_inv]
  refine ⟨fun hg ↦ ⟨h * g * h⁻¹, hg, ?_⟩, fun ⟨y, hy, hy_eq⟩ ↦ ?_⟩
  · simp [mul_assoc]
  · subst hy_eq; simpa [mul_assoc] using hy

private theorem vecMul_invPhiCol_phiSub {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) :
    vecMul (invPhiCol hn φ) (phiSub hn φ) = 0 := by
  have hφInv := isAlternating_inv hφ hdet
  funext j
  have h0j := congrArg (· ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) (Matrix.nonsing_inv_mul φ hdet)
  have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨j.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  rw [Matrix.mul_apply, sum_fin_two_mul hn, Matrix.one_apply_ne hne, hφInv.diag_eq_zero,
    zero_mul, zero_add] at h0j
  rw [vecMul, dotProduct]
  simp only [invPhiCol_apply, phiSub_apply]
  exact h0j

private theorem invPhiSub_mulVec_phiCol {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) :
    invPhiSub hn φ *ᵥ phiCol hn φ = 0 := by
  funext i
  have hi0 := congrArg (· ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) (Matrix.nonsing_inv_mul φ hdet)
  have hne : (⟨i.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  rw [Matrix.mul_apply, sum_fin_two_mul hn, Matrix.one_apply_ne hne, hφ.diag_eq_zero,
    mul_zero, zero_add] at hi0
  rw [mulVec, dotProduct]
  simp only [invPhiSub_apply, phiCol_apply]
  exact hi0

private theorem vecMulVec_mulVec_comm {m k : Type*} [Fintype k] {R : Type*} [CommRing R]
    (a : m → R) (b c : k → R) : vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem vecMul_vecMulVec_comm {m k : Type*} [Fintype m] {R : Type*} [CommRing R]
    (a b : m → R) (c : k → R) : vecMul a (vecMulVec b c) = (a ⬝ᵥ b) • c := by
  ext j
  simp [vecMul, vecMulVec_apply, dotProduct, Finset.sum_mul, mul_assoc]

private theorem symplecticPairFlip_zero {n : ℕ} (hn : 1 ≤ n) :
    symplecticPairFlip (⟨0, by omega⟩ : Fin (2 * n)) = ⟨1, by omega⟩ := by
  rw [symplecticPairFlip_def]; simp

private theorem symplecticPairFlip_one {n : ℕ} (hn : 1 ≤ n) :
    symplecticPairFlip (⟨1, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ := by
  rw [symplecticPairFlip_def]; simp

private theorem symplecticPairFlip_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n)) :
    symplecticPairFlip i = ⟨0, by omega⟩ ↔ i = ⟨1, by omega⟩ := by
  rw [symplecticPairFlip_eq_iff, symplecticPairFlip_zero hn]

private theorem symplecticPairFlip_succ_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    symplecticPairFlip (⟨k.val + 1, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ ↔
      k = ⟨0, by omega⟩ := by
  rw [symplecticPairFlip_eq_zero_iff hn]; simp [Fin.ext_iff]

private theorem symplecticElemUnit_congr {m : ℕ} {R : Type*} [CommRing R]
    {i₁ i₂ j₁ j₂ : Fin (2 * m)} (hi : i₁ = i₂) (hj : j₁ = j₂) (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (a : R) : symplecticElemUnit h₁ a = symplecticElemUnit h₂ a := by
  subst hi; subst hj; rfl

end Helpers

/-! ## 1. Conjugation invariance under `1 ⊥ ε` (Lemmas 3.1 and 3.2) -/

section ConjugationInvariance

/-- Dual congruence relation `φ* = (1 ⊥ ε⁻¹)ᵀ * φ * (1 ⊥ ε⁻¹)` derived from
`φ = (1 ⊥ ε)ᵀ * φ* * (1 ⊥ ε)`. -/
theorem congr_onePerp_inv {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    φStar = (onePerp hn ((ε⁻¹ : GL (Fin (2 * n - 1)) R) :
        Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φ * onePerp hn ((ε⁻¹ : GL (Fin (2 * n - 1)) R) :
        Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) := by
  let P : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
  let Pinv : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    onePerp hn ((ε⁻¹ : GL (Fin (2 * n - 1)) R) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
  have hPPinv : P * Pinv = 1 := by
    rw [← onePerp_mul, Units.mul_inv, onePerp_one]
  have hPtPinvt : Pinvᵀ * Pᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPPinv, Matrix.transpose_one]
  calc
    φStar = 1 * φStar * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (Pinvᵀ * Pᵀ) * φStar * (P * Pinv) := by rw [hPtPinvt, hPPinv]
    _ = Pinvᵀ * (Pᵀ * φStar * P) * Pinv := by simp only [Matrix.mul_assoc]
    _ = Pinvᵀ * φ * Pinv := by rw [← hcongr]

/-- Inverse congruence identity `φ⁻¹ = (1 ⊥ ε⁻¹) * (φ*)⁻¹ * (1 ⊥ ε⁻¹)ᵀ` under
`φ = (1 ⊥ ε)ᵀ * φ* * (1 ⊥ ε)`. -/
theorem inv_eq_of_congr_onePerp {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    φ⁻¹ = onePerp hn ((ε⁻¹ : GL (Fin (2 * n - 1)) R) :
        Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) * φStar⁻¹ *
      (onePerp hn ((ε⁻¹ : GL (Fin (2 * n - 1)) R) :
        Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ := by
  let P : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
  let Pinv : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    onePerp hn ((ε⁻¹ : GL (Fin (2 * n - 1)) R) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
  have hPPinv : P * Pinv = 1 := by rw [← onePerp_mul, Units.mul_inv, onePerp_one]
  have hPtPinvt : Pᵀ * Pinvᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← onePerp_mul, Units.inv_mul, onePerp_one, Matrix.transpose_one]
  refine Matrix.inv_eq_right_inv ?_
  rw [hcongr]
  change Pᵀ * φStar * P * (Pinv * φStar⁻¹ * Pinvᵀ) = 1
  calc
    Pᵀ * φStar * P * (Pinv * φStar⁻¹ * Pinvᵀ)
        = Pᵀ * φStar * (P * Pinv) * φStar⁻¹ * Pinvᵀ := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * (φStar * φStar⁻¹) * Pinvᵀ := by
          rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Pᵀ * Pinvᵀ := by rw [Matrix.mul_nonsing_inv φStar hdetStar, Matrix.mul_one]
    _ = 1 := hPtPinvt

/-- Conjugation formula for the lower-left column block: `c_φ = vecMul c_{φ*} ε`. -/
theorem phiCol_congr_onePerp {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    phiCol hn φ =
      vecMul (phiCol hn φStar) (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) := by
  let M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R := ε
  have hφ : φ = block2x2 hn (φStar ⟨0, by omega⟩ ⟨0, by omega⟩)
      (vecMul (fun j ↦ φStar ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) M)
      (Mᵀ *ᵥ phiCol hn φStar) (Mᵀ * phiSub hn φStar * M) := by
    rw [hcongr]
    conv_lhs => arg 1; arg 1; rw [onePerp_eq_block2x2 hn M, block2x2_transpose]
    conv_lhs => arg 1; arg 2; rw [eq_block2x2 hn φStar]
    conv_lhs => arg 2; rw [onePerp_eq_block2x2 hn M]
    rw [block2x2_mul, block2x2_mul]
    simp [Matrix.zero_vecMul, Matrix.mulVec_zero, Matrix.vecMulVec_zero]
  rw [hφ, phiCol_block2x2, Matrix.mulVec_transpose]

/-- Conjugation formula for the trailing principal submatrix: `ν_φ = εᵀ * ν_{φ*} * ε`. -/
theorem phiSub_congr_onePerp {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    phiSub hn φ = (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)ᵀ *
      phiSub hn φStar * (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) := by
  let M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R := ε
  have hφ : φ = block2x2 hn (φStar ⟨0, by omega⟩ ⟨0, by omega⟩)
      (vecMul (fun j ↦ φStar ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) M)
      (Mᵀ *ᵥ phiCol hn φStar) (Mᵀ * phiSub hn φStar * M) := by
    rw [hcongr]
    conv_lhs => arg 1; arg 1; rw [onePerp_eq_block2x2 hn M, block2x2_transpose]
    conv_lhs => arg 1; arg 2; rw [eq_block2x2 hn φStar]
    conv_lhs => arg 2; rw [onePerp_eq_block2x2 hn M]
    rw [block2x2_mul, block2x2_mul]
    simp [Matrix.zero_vecMul, Matrix.mulVec_zero, Matrix.vecMulVec_zero]
  rw [hφ, phiSub_block2x2]

/-- Conjugation formula for the inverse top-right vector: `d_φ = ε⁻¹ *ᵥ d_{φ*}`. -/
theorem invPhiCol_congr_onePerp {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    invPhiCol hn φ = ((ε⁻¹ : GL (Fin (2 * n - 1)) R) :
      Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) *ᵥ invPhiCol hn φStar := by
  let Minv : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
    ((ε⁻¹ : GL (Fin (2 * n - 1)) R) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
  have hinv : φ⁻¹ = block2x2 hn (φStar⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩)
      (Minv *ᵥ invPhiCol hn φStar)
      (Minv *ᵥ fun i ↦ φStar⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      (Minv * invPhiSub hn φStar * Minvᵀ) := by
    rw [inv_eq_of_congr_onePerp hn hdetStar ε hcongr]
    conv_lhs => arg 1; arg 1; rw [onePerp_eq_block2x2 hn Minv]
    conv_lhs => arg 1; arg 2; rw [eq_block2x2 hn φStar⁻¹]
    conv_lhs => arg 2; rw [onePerp_eq_block2x2 hn Minv, block2x2_transpose]
    rw [block2x2_mul, block2x2_mul]
    simp [invPhiCol_def, invPhiSub_def, phiCol_def, phiSub_def, Matrix.zero_vecMul,
      Matrix.mulVec_zero, Matrix.vecMulVec_zero, Matrix.vecMul_transpose]
  funext j
  rw [invPhiCol_apply, hinv]
  simp [block2x2, Minv]

/-- Conjugation formula for the inverse trailing submatrix: `μ_φ = ε⁻¹ * μ_{φ*} * (ε⁻¹)ᵀ`. -/
theorem invPhiSub_congr_onePerp {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    invPhiSub hn φ = ((ε⁻¹ : GL (Fin (2 * n - 1)) R) :
        Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) * invPhiSub hn φStar *
      ((ε⁻¹ : GL (Fin (2 * n - 1)) R) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)ᵀ := by
  let Minv : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
    ((ε⁻¹ : GL (Fin (2 * n - 1)) R) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
  have hinv : φ⁻¹ = block2x2 hn (φStar⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩)
      (Minv *ᵥ invPhiCol hn φStar)
      (Minv *ᵥ fun i ↦ φStar⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      (Minv * invPhiSub hn φStar * Minvᵀ) := by
    rw [inv_eq_of_congr_onePerp hn hdetStar ε hcongr]
    conv_lhs => arg 1; arg 1; rw [onePerp_eq_block2x2 hn Minv]
    conv_lhs => arg 1; arg 2; rw [eq_block2x2 hn φStar⁻¹]
    conv_lhs => arg 2; rw [onePerp_eq_block2x2 hn Minv, block2x2_transpose]
    rw [block2x2_mul, block2x2_mul]
    simp [invPhiCol_def, invPhiSub_def, phiCol_def, phiSub_def, Matrix.zero_vecMul,
      Matrix.mulVec_zero, Matrix.vecMulVec_zero, Matrix.vecMul_transpose]
  ext i j
  rw [invPhiSub_apply, hinv]
  simp [block2x2, Minv]

/-- Conjugation of `C_φ(v)` by `1 ⊥ ε` equals `C_{φ*}(ε *ᵥ v)` for all `ε : GL (Fin (2n - 1)) R`. -/
theorem conj_onePerpGL_vasersteinC {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))
    (v : Fin (2 * n - 1) → R) :
    onePerpGL hn ε * vasersteinC hn hφ hdet v * (onePerpGL hn ε)⁻¹ =
      vasersteinC hn hφStar hdetStar
        ((ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) *ᵥ v) := by
  let M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R := ε
  let Minv : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R := (ε⁻¹ : GL (Fin (2 * n - 1)) R)
  have hMM : M * Minv = 1 := ε.mul_inv
  have hα : M * vasersteinAlphaMatrix hn φ v * Minv =
      vasersteinAlphaMatrix hn φStar (M *ᵥ v) := by
    rw [vasersteinAlphaMatrix_def, vasersteinAlphaMatrix_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hMM, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      invPhiCol_congr_onePerp hn hdetStar ε hcongr, phiSub_congr_onePerp hn ε hcongr]
    have hd : M *ᵥ (Minv *ᵥ invPhiCol hn φStar) = invPhiCol hn φStar := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    have hv : vecMul (vecMul v (Mᵀ * phiSub hn φStar * M)) Minv =
        vecMul (M *ᵥ v) (phiSub hn φStar) := by
      calc
        vecMul (vecMul v (Mᵀ * phiSub hn φStar * M)) Minv
            = vecMul v ((Mᵀ * phiSub hn φStar * M) * Minv) := Matrix.vecMul_vecMul _ _ _
        _ = vecMul v (Mᵀ * phiSub hn φStar) := by rw [Matrix.mul_assoc, hMM, Matrix.mul_one]
        _ = vecMul (vecMul v Mᵀ) (phiSub hn φStar) := (Matrix.vecMul_vecMul _ _ _).symm
        _ = vecMul (M *ᵥ v) (phiSub hn φStar) := by rw [Matrix.vecMul_transpose]
    rw [hd, hv]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← map_inv, coe_onePerpGL, coe_onePerpGL, coe_vasersteinC,
    coe_vasersteinC, onePerp_eq_block2x2 hn M, onePerp_eq_block2x2 hn Minv,
    vasersteinCMatrix_eq_block2x2, vasersteinCMatrix_eq_block2x2, block2x2_mul, block2x2_mul]
  congr 1
  · simp
  · ext j; simp [vecMul]
  · ext i; simp [M]
  · simp [hα, M]

/-- Conjugation of `R_φ(v)` by `1 ⊥ ε` equals `R_{φ*}(vecMul v ε⁻¹)` for all
`ε : GL (Fin (2n - 1)) R`. -/
theorem conj_onePerpGL_vasersteinR {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))
    (v : Fin (2 * n - 1) → R) :
    onePerpGL hn ε * vasersteinR hn hφ hdet v * (onePerpGL hn ε)⁻¹ =
      vasersteinR hn hφStar hdetStar (vecMul v ((ε⁻¹ : GL (Fin (2 * n - 1)) R) :
        Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) := by
  let M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R := ε
  let Minv : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R := (ε⁻¹ : GL (Fin (2 * n - 1)) R)
  have hMM : M * Minv = 1 := ε.mul_inv
  have hβ : M * vasersteinBetaMatrix hn φ v * Minv =
      vasersteinBetaMatrix hn φStar (vecMul v Minv) := by
    rw [vasersteinBetaMatrix_def, vasersteinBetaMatrix_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hMM, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      invPhiSub_congr_onePerp hn hdetStar ε hcongr, phiCol_congr_onePerp hn ε hcongr]
    have hμv : M *ᵥ ((Minv * invPhiSub hn φStar * Minvᵀ) *ᵥ v) =
        invPhiSub hn φStar *ᵥ vecMul v Minv := by
      rw [Matrix.mul_assoc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMM, Matrix.one_mul,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    have hc : vecMul (vecMul (phiCol hn φStar) M) Minv = phiCol hn φStar := by
      rw [Matrix.vecMul_vecMul, hMM, Matrix.vecMul_one]
    rw [hμv, hc]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← map_inv, coe_onePerpGL, coe_onePerpGL, coe_vasersteinR,
    coe_vasersteinR, onePerp_eq_block2x2 hn M, onePerp_eq_block2x2 hn Minv,
    vasersteinRMatrix_eq_block2x2, vasersteinRMatrix_eq_block2x2, block2x2_mul, block2x2_mul]
  congr 1
  · simp
  · ext j; simp [Minv]
  · ext i; simp
  · simpa [Minv] using hβ

/-- Inverse conjugation of `C_{φ*}(v)` by `(1 ⊥ ε)⁻¹` equals `C_φ(ε⁻¹ *ᵥ v)`. -/
theorem inv_conj_onePerpGL_vasersteinC {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))
    (v : Fin (2 * n - 1) → R) :
    (onePerpGL hn ε)⁻¹ * vasersteinC hn hφStar hdetStar v * onePerpGL hn ε =
      vasersteinC hn hφ hdet
        (((ε⁻¹ : GL (Fin (2 * n - 1)) R) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) *ᵥ v) := by
  have h := conj_onePerpGL_vasersteinC hn hφStar hdetStar hφ hdet ε⁻¹
    (congr_onePerp_inv hn ε hcongr) v
  simpa only [map_inv, inv_inv] using h

/-- Inverse conjugation of `R_{φ*}(v)` by `(1 ⊥ ε)⁻¹` equals `R_φ(vecMul v ε)`. -/
theorem inv_conj_onePerpGL_vasersteinR {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))
    (v : Fin (2 * n - 1) → R) :
    (onePerpGL hn ε)⁻¹ * vasersteinR hn hφStar hdetStar v * onePerpGL hn ε =
      vasersteinR hn hφ hdet
        (vecMul v (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) := by
  have h := conj_onePerpGL_vasersteinR hn hφStar hdetStar hφ hdet ε⁻¹
    (congr_onePerp_inv hn ε hcongr) v
  simpa only [map_inv, inv_inv] using h

/-- **Lemma 3.1, first equality:** pullback form
`Sp_φ(R) = (Sp_{φ*}(R)).comap (conj (1 ⊥ ε))` for every `ε : GL (Fin (2n - 1)) R`. In particular,
this holds for all `ε ∈ E_{2n-1}(R)` as stated in `main.tex`. -/
theorem lemma_phi_phi_star_SpPhi {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    SpPhi n R φ = (SpPhi n R φStar).comap (MulAut.conj (onePerpGL hn ε)).toMonoidHom := by
  rw [SpPhi_def, SpPhi_def]
  exact formPreservingSubgroup_eq_comap_conj (by simpa [coe_onePerpGL] using hcongr)

/-- **Lemma 3.1, first equality (map form):**
`Sp_φ(R) = (1 ⊥ ε)⁻¹ Sp_{φ*}(R) (1 ⊥ ε)` for every `ε : GL (Fin (2n - 1)) R`. -/
theorem lemma_phi_phi_star_SpPhi_map {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    SpPhi n R φ = (SpPhi n R φStar).map (MulAut.conj (onePerpGL hn ε)⁻¹).toMonoidHom := by
  rw [lemma_phi_phi_star_SpPhi hn ε hcongr, comap_conj_eq_map_conj_inv]

private theorem ESpPhi_le_comap_conj {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    ESpPhi hn hφ hdet ≤
      (ESpPhi hn hφStar hdetStar).comap (MulAut.conj (onePerpGL hn ε)).toMonoidHom := by
  rw [ESpPhi_le_iff]
  intro v
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨?_, ?_⟩
  · rw [conj_onePerpGL_vasersteinC hn hφ hdet hφStar hdetStar ε hcongr v]
    exact vasersteinC_mem_ESpPhi hn hφStar hdetStar _
  · rw [conj_onePerpGL_vasersteinR hn hφ hdet hφStar hdetStar ε hcongr v]
    exact vasersteinR_mem_ESpPhi hn hφStar hdetStar _

/-- **Lemma 3.1, second equality:** pullback form
`ESp_φ(R) = (ESp_{φ*}(R)).comap (conj (1 ⊥ ε))` for every `ε : GL (Fin (2n - 1)) R`. In
particular, this holds for all `ε ∈ E_{2n-1}(R)` as stated in `main.tex`. -/
theorem lemma_phi_phi_star_ESpPhi {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    ESpPhi hn hφ hdet =
      (ESpPhi hn hφStar hdetStar).comap (MulAut.conj (onePerpGL hn ε)).toMonoidHom := by
  refine le_antisymm (ESpPhi_le_comap_conj hn hφ hdet hφStar hdetStar ε hcongr) ?_
  intro g hg
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hg
  have hback := ESpPhi_le_comap_conj hn hφStar hdetStar hφ hdet ε⁻¹
    (congr_onePerp_inv hn ε hcongr) hg
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_inv] at hback
  simpa [mul_assoc] using hback

/-- **Lemma 3.1, second equality (map form):**
`ESp_φ(R) = (1 ⊥ ε)⁻¹ ESp_{φ*}(R) (1 ⊥ ε)` for every `ε : GL (Fin (2n - 1)) R`. -/
theorem lemma_phi_phi_star_ESpPhi_map {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    ESpPhi hn hφ hdet =
      (ESpPhi hn hφStar hdetStar).map (MulAut.conj (onePerpGL hn ε)⁻¹).toMonoidHom := by
  rw [lemma_phi_phi_star_ESpPhi hn hφ hdet hφStar hdetStar ε hcongr, comap_conj_eq_map_conj_inv]

private theorem ESpPhiIdeal_le_comap_conj {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))
    (I : Ideal R) :
    ESpPhiIdeal hn hφ hdet I ≤
      (ESpPhiIdeal hn hφStar hdetStar I).comap (MulAut.conj (onePerpGL hn ε)).toMonoidHom := by
  rw [ESpPhiIdeal_le_iff]
  intro v hv
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨?_, ?_⟩
  · rw [conj_onePerpGL_vasersteinC hn hφ hdet hφStar hdetStar ε hcongr v]
    refine vasersteinC_mem_ESpPhiIdeal hn hφStar hdetStar fun i ↦ ?_
    rw [Matrix.mulVec, dotProduct]
    exact I.sum_mem fun j _ ↦ I.mul_mem_left _ (hv j)
  · rw [conj_onePerpGL_vasersteinR hn hφ hdet hφStar hdetStar ε hcongr v]
    refine vasersteinR_mem_ESpPhiIdeal hn hφStar hdetStar fun j ↦ ?_
    rw [Matrix.vecMul, dotProduct]
    exact I.sum_mem fun i _ ↦ I.mul_mem_right _ (hv i)

/-- **Lemma 3.2:** pullback form
`ESp_φ(R, I) = (ESp_{φ*}(R, I)).comap (conj (1 ⊥ ε))` for every `ε : GL (Fin (2n - 1)) R` and
ideal `I`. In particular, this holds for all `ε ∈ E_{2n-1}(R, I)` as stated in `main.tex`. -/
theorem lemma_rel_phi_phi_star_ESpPhiRel {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)) :
    ∀ I : Ideal R, ESpPhiRel hn hφ hdet I =
      (ESpPhiRel hn hφStar hdetStar I).comap (MulAut.conj (onePerpGL hn ε)).toMonoidHom := by
  intro I
  let f : GL (Fin (2 * n)) R →* GL (Fin (2 * n)) R := (MulAut.conj (onePerpGL hn ε)).toMonoidHom
  have hI : (ESpPhiIdeal hn hφ hdet I).map f = ESpPhiIdeal hn hφStar hdetStar I := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr
      (ESpPhiIdeal_le_comap_conj hn hφ hdet hφStar hdetStar ε hcongr I)) ?_
    intro y hy
    refine ⟨(onePerpGL hn ε)⁻¹ * y * onePerpGL hn ε, ?_, ?_⟩
    · have hback := ESpPhiIdeal_le_comap_conj hn hφStar hdetStar hφ hdet ε⁻¹
        (congr_onePerp_inv hn ε hcongr) I hy
      simpa [Subgroup.mem_comap, MulAut.conj_apply] using hback
    · simp [f, MulAut.conj_apply, mul_assoc]
  have hG : (ESpPhi hn hφ hdet).map f = ESpPhi hn hφStar hdetStar := by
    have hE := lemma_phi_phi_star_ESpPhi hn hφ hdet hφStar hdetStar ε hcongr
    rw [hE, comap_conj_eq_map_conj_inv]
    ext y
    simp [f, Subgroup.mem_map, MulAut.conj_apply, mul_assoc]
  have hmap : (ESpPhiRel hn hφ hdet I).map f = ESpPhiRel hn hφStar hdetStar I := by
    rw [ESpPhiRel_def, ESpPhiRel_def, Subgroup.map_normalClosureIn, hI, hG]
  ext x
  rw [Subgroup.mem_comap, ← hmap]
  exact ⟨fun hx ↦ Subgroup.mem_map_of_mem f hx,
    fun ⟨y, hy, hyx⟩ ↦ by
      have hxy : x = y := by simpa [f, MulAut.conj_apply] using hyx.symm
      rwa [hxy]⟩

/-- **Lemma 3.2, map form:**
`ESp_φ(R, I) = (1 ⊥ ε)⁻¹ ESp_{φ*}(R, I) (1 ⊥ ε)` for every `ε : GL (Fin (2n - 1)) R`. -/
theorem lemma_rel_phi_phi_star_ESpPhiRel_map {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ φStar : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hdet : IsUnit φ.det) (hφStar : φStar.IsAlternating) (hdetStar : IsUnit φStar.det)
    (ε : GL (Fin (2 * n - 1)) R)
    (hcongr : φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
      φStar * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))
    (I : Ideal R) :
    ESpPhiRel hn hφ hdet I =
      (ESpPhiRel hn hφStar hdetStar I).map (MulAut.conj (onePerpGL hn ε)⁻¹).toMonoidHom := by
  rw [lemma_rel_phi_phi_star_ESpPhiRel hn hφ hdet hφStar hdetStar ε hcongr I,
    comap_conj_eq_map_conj_inv]

end ConjugationInvariance

/-! ## 2. Vaserstein cocycle formulas and `ESp_{ψ_n} = ESp_{2n}` (Lemmas 3.3 and 3.4) -/

section VasersteinCocycleAndPsi

/-- Vaserstein lower-block cocycle multiplication law:
`C_φ(u) * C_φ(w) = C_φ(u + w + ((uᵀ ν_φ) ⬝ᵥ w) • d_φ)`. -/
theorem vasersteinC_mul {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating) (hdet : IsUnit φ.det)
    (u w : Fin (2 * n - 1) → R) :
    vasersteinC hn hφ hdet u * vasersteinC hn hφ hdet w =
      vasersteinC hn hφ hdet (u + w + (vecMul u (phiSub hn φ) ⬝ᵥ w) • invPhiCol hn φ) := by
  apply Units.ext
  rw [Units.val_mul, coe_vasersteinC, coe_vasersteinC, coe_vasersteinC,
    vasersteinCMatrix_eq_block2x2, vasersteinCMatrix_eq_block2x2, vasersteinCMatrix_eq_block2x2,
    block2x2_mul]
  have hcol : (fun i ↦ u i * 1 + (vasersteinAlphaMatrix hn φ u *ᵥ w) i) =
      u + w + (vecMul u (phiSub hn φ) ⬝ᵥ w) • invPhiCol hn φ := by
    rw [vasersteinAlphaMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_comm]
    ext i; simp [add_assoc]
  have hmat : vasersteinAlphaMatrix hn φ u * vasersteinAlphaMatrix hn φ w =
      vasersteinAlphaMatrix hn φ (u + w + (vecMul u (phiSub hn φ) ⬝ᵥ w) • invPhiCol hn φ) := by
    simp only [vasersteinAlphaMatrix_def, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.vecMulVec_mul_vecMulVec,
      vecMul_phiSub_dotProduct_invPhiCol hn hφ hdet u, zero_smul, Matrix.vecMulVec_zero, add_zero,
      Matrix.add_vecMul, Matrix.smul_vecMul, vecMul_invPhiCol_phiSub hn hφ hdet, smul_zero,
      Matrix.vecMulVec_add]
    abel
  congr 1
  · simp
  · ext j; simp
  · simp [hmat]

/-- Vaserstein upper-block cocycle multiplication law:
`R_φ(u) * R_φ(w) = R_φ(u + w + (u ⬝ᵥ (μ_φ *ᵥ w)) • c_φ)`. -/
theorem vasersteinR_mul {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating) (hdet : IsUnit φ.det)
    (u w : Fin (2 * n - 1) → R) :
    vasersteinR hn hφ hdet u * vasersteinR hn hφ hdet w =
      vasersteinR hn hφ hdet (u + w + (u ⬝ᵥ (invPhiSub hn φ *ᵥ w)) • phiCol hn φ) := by
  apply Units.ext
  rw [Units.val_mul, coe_vasersteinR, coe_vasersteinR, coe_vasersteinR,
    vasersteinRMatrix_eq_block2x2, vasersteinRMatrix_eq_block2x2, vasersteinRMatrix_eq_block2x2,
    block2x2_mul]
  have hrow : (fun j ↦ 1 * w j + vecMul u (vasersteinBetaMatrix hn φ w) j) =
      u + w + (u ⬝ᵥ (invPhiSub hn φ *ᵥ w)) • phiCol hn φ := by
    rw [vasersteinBetaMatrix_def, Matrix.vecMul_add, Matrix.vecMul_one, vecMul_vecMulVec_comm]
    ext j; simp [add_left_comm, add_assoc]
  have hmat : vasersteinBetaMatrix hn φ u * vasersteinBetaMatrix hn φ w =
      vasersteinBetaMatrix hn φ (u + w + (u ⬝ᵥ (invPhiSub hn φ *ᵥ w)) • phiCol hn φ) := by
    simp only [vasersteinBetaMatrix_def, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.vecMulVec_mul_vecMulVec,
      phiCol_dotProduct_invPhiSub_mulVec hn hφ hdet w, zero_smul, Matrix.vecMulVec_zero, add_zero,
      Matrix.mulVec_add, Matrix.mulVec_smul, invPhiSub_mulVec_phiCol hn hφ hdet, smul_zero,
      Matrix.add_vecMulVec]
    abel
  congr 1
  · simp
  · ext i; simp
  · simp [hmat]

/-- The standard symplectic matrix `psiMatrix n R` is alternating. -/
theorem isAlternating_psiMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (psiMatrix n R).IsAlternating := by
  rw [psiMatrix_def]
  exact isAlternating_symplecticBlockDiag n R

/-- The standard symplectic matrix `psiMatrix n R` has unit determinant `1`. -/
theorem isUnit_det_psiMatrix (n : ℕ) (R : Type*) [CommRing R] : IsUnit (psiMatrix n R).det := by
  rw [psiMatrix_def, det_symplecticBlockDiag]
  exact isUnit_one

/-- The inverse of `psiMatrix n R` is `-psiMatrix n R`. -/
theorem inv_psiMatrix (n : ℕ) (R : Type*) [CommRing R] : (psiMatrix n R)⁻¹ = -psiMatrix n R := by
  refine Matrix.inv_eq_right_inv ?_
  rw [psiMatrix_def, Matrix.mul_neg, symplecticBlockDiag_mul_self, neg_neg]

/-- The lower-left column block of `psiMatrix n R` is `-Pi.single ⟨0, _⟩ 1`. -/
theorem phiCol_psiMatrix {n : ℕ} (hn : 1 ≤ n) (R : Type*) [CommRing R] :
    phiCol hn (psiMatrix n R) = -Pi.single (⟨0, by omega⟩ : Fin (2 * n - 1)) 1 := by
  funext i
  rw [phiCol_apply, psiMatrix_apply, symplecticBlockDiag_apply_eq_ite]
  have hflip := symplecticPairFlip_succ_eq_zero_iff hn i
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi; simp [hflip.mpr rfl]
  · simp [eq_comm, hflip, hi]

/-- The inverse top-right row block of `psiMatrix n R` is `-Pi.single ⟨0, _⟩ 1`. -/
theorem invPhiCol_psiMatrix {n : ℕ} (hn : 1 ≤ n) (R : Type*) [CommRing R] :
    invPhiCol hn (psiMatrix n R) = -Pi.single (⟨0, by omega⟩ : Fin (2 * n - 1)) 1 := by
  funext i
  rw [invPhiCol_apply, inv_psiMatrix, Matrix.neg_apply, psiMatrix_apply,
    symplecticBlockDiag_apply_eq_ite]
  have hflip : (⟨i.val + 1, by omega⟩ : Fin (2 * n)) =
      symplecticPairFlip ⟨0, by omega⟩ ↔ i = ⟨0, by omega⟩ := by
    rw [symplecticPairFlip_zero hn]
    simp [Fin.ext_iff]
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi; simp [hflip.mpr rfl]
  · simp [hflip, hi]

/-- Left-multiplying `phiSub hn (psiMatrix n R)` by `s • Pi.single ⟨0, _⟩ 1` vanishes. -/
theorem vecMul_single_zero_phiSub_psiMatrix {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (s : R) :
    vecMul (s • Pi.single (⟨0, by omega⟩ : Fin (2 * n - 1)) 1) (phiSub hn (psiMatrix n R)) = 0 := by
  funext j
  rw [vecMul, dotProduct, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * n - 1))]
  · simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      phiSub_apply, psiMatrix_apply, symplecticBlockDiag_apply_eq_ite]
    have hne : (⟨j.val + 1, by omega⟩ : Fin (2 * n)) ≠ symplecticPairFlip ⟨1, by omega⟩ := by
      rw [symplecticPairFlip_one hn]; simp [Fin.ext_iff]
    simp [hne]
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplying `invPhiSub hn (psiMatrix n R)` on the right by `s • Pi.single ⟨0, _⟩ 1` vanishes. -/
theorem invPhiSub_psiMatrix_mulVec_single_zero {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (s : R) :
    invPhiSub hn (psiMatrix n R) *ᵥ (s • Pi.single (⟨0, by omega⟩ : Fin (2 * n - 1)) 1) = 0 := by
  funext i
  rw [mulVec, dotProduct, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * n - 1))]
  · simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      invPhiSub_apply, inv_psiMatrix, Matrix.neg_apply, psiMatrix_apply,
      symplecticBlockDiag_apply_eq_ite]
    have hne : (⟨1, by omega⟩ : Fin (2 * n)) ≠ symplecticPairFlip ⟨i.val + 1, by omega⟩ := by
      intro h
      rw [← symplecticPairFlip_eq_iff, symplecticPairFlip_one hn] at h
      exact absurd (congrArg Fin.val h) (by dsimp; omega)
    simp [hne]
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On basis vectors `a • Pi.single k 1`, `vasersteinC` with respect to `psiMatrix n R` equals the
elementary symplectic transvection `se_{(k + 1), 0}(a)`. -/
theorem vasersteinC_psiMatrix_smul_single {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (hdet : IsUnit (psiMatrix n R).det) (k : Fin (2 * n - 1)) (a : R) :
    vasersteinC hn (isAlternating_psiMatrix n R) hdet (a • Pi.single k 1) =
      seUnit (show (⟨k.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ by
        simp [Fin.ext_iff]) a := by
  apply Units.ext
  ext r s
  rw [coe_vasersteinC, coe_seUnit, symplecticElemMatrix_apply]
  induction r using fin_two_mul_cases hn with
  | h0 =>
    induction s using fin_two_mul_cases hn with
    | h0 =>
      rw [vasersteinCMatrix_zero_zero, symplecticPairFlip_zero hn]
      simp [Fin.ext_iff]
    | hsucc m =>
      rw [vasersteinCMatrix_zero_succ, symplecticPairFlip_zero hn]
      simp [Fin.ext_iff]
  | hsucc l =>
    induction s using fin_two_mul_cases hn with
    | h0 =>
      rw [vasersteinCMatrix_succ_zero, symplecticPairFlip_zero hn]
      have hflip_k : (⟨0, by omega⟩ : Fin (2 * n)) =
          symplecticPairFlip ⟨k.val + 1, by omega⟩ ↔ k = ⟨0, by omega⟩ := by
        rw [eq_comm, symplecticPairFlip_succ_eq_zero_iff hn k]
      simp [Pi.single_apply, hflip_k, Fin.ext_iff]
      by_cases hk : (k : ℕ) = 0 <;> simp [hk]
    | hsucc m =>
      rw [vasersteinCMatrix_succ_succ, vasersteinAlphaMatrix_apply, invPhiCol_psiMatrix]
      have hvecMul : vecMul (a • Pi.single k 1) (phiSub hn (psiMatrix n R)) m =
          a * psiMatrix n R ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ := by
        rw [vecMul, dotProduct, Finset.sum_eq_single k]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hvecMul, psiMatrix_apply, symplecticBlockDiag_apply_eq_ite, symplecticPairFlip_zero hn]
      have hdiag : ((⟨l.val + 1, by omega⟩ : Fin (2 * n)) = ⟨m.val + 1, by omega⟩) ↔ l = m := by
        simp [Fin.ext_iff]
      have hne_s : (⟨m.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      have hl0 : (⟨l.val + 1, by omega⟩ : Fin (2 * n)) = ⟨1, by omega⟩ ↔ l = ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      have hine : (⟨k.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ ↔
          k ≠ ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      simp only [hdiag, hne_s, and_false, ↓reduceIte, add_zero, hl0, hine, Pi.neg_apply,
        Pi.single_apply]
      by_cases hm : (⟨m.val + 1, by omega⟩ : Fin (2 * n)) =
          symplecticPairFlip ⟨k.val + 1, by omega⟩
      · have hk0 : k ≠ ⟨0, by omega⟩ := by
          intro hk
          have hm' : (⟨m.val + 1, by omega⟩ : Fin (2 * n)) =
              symplecticPairFlip ⟨1, by omega⟩ := by
            simpa [hk] using hm
          rw [symplecticPairFlip_one hn] at hm'
          exact absurd (congrArg Fin.val hm') (by dsimp; omega)
        by_cases hl : l = ⟨0, by omega⟩
        · simp [hm, hk0, hl, symplecticSign_def]; ring
        · simp [hm, hk0, hl]
      · simp [hm]

/-- On basis vectors `a • Pi.single k 1`, `vasersteinR` with respect to `psiMatrix n R` equals the
elementary symplectic transvection `se_{0, (k + 1)}(a)`. -/
theorem vasersteinR_psiMatrix_smul_single {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (hdet : IsUnit (psiMatrix n R).det) (k : Fin (2 * n - 1)) (a : R) :
    vasersteinR hn (isAlternating_psiMatrix n R) hdet (a • Pi.single k 1) =
      seUnit (show (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨k.val + 1, by omega⟩ by
        simp [Fin.ext_iff]) a := by
  apply Units.ext
  ext r s
  rw [coe_vasersteinR, coe_seUnit, symplecticElemMatrix_apply]
  induction r using fin_two_mul_cases hn with
  | h0 =>
    induction s using fin_two_mul_cases hn with
    | h0 =>
      rw [vasersteinRMatrix_zero_zero, symplecticPairFlip_zero hn]
      simp [Fin.ext_iff]
    | hsucc m =>
      rw [vasersteinRMatrix_zero_succ, symplecticPairFlip_zero hn]
      by_cases hflip : (⟨0, by omega⟩ : Fin (2 * n)) =
          symplecticPairFlip ⟨k.val + 1, by omega⟩
      · simp [Pi.single_apply, ← hflip, Fin.ext_iff]
      · simp [Pi.single_apply, hflip, Fin.ext_iff]
  | hsucc l =>
    induction s using fin_two_mul_cases hn with
    | h0 =>
      rw [vasersteinRMatrix_succ_zero, symplecticPairFlip_zero hn]
      simp [Fin.ext_iff]
    | hsucc m =>
      rw [vasersteinRMatrix_succ_succ, vasersteinBetaMatrix_apply, phiCol_psiMatrix]
      have hmulVec : (invPhiSub hn (psiMatrix n R) *ᵥ (a • Pi.single k 1)) l =
          psiMatrix n R ⟨k.val + 1, by omega⟩ ⟨l.val + 1, by omega⟩ * a := by
        rw [mulVec, dotProduct, Finset.sum_eq_single k]
        · simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
            invPhiSub_apply, inv_psiMatrix, Matrix.neg_apply]
          rw [(isAlternating_psiMatrix n R).apply_symm ⟨k.val + 1, by omega⟩
            ⟨l.val + 1, by omega⟩, neg_neg]
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmulVec, psiMatrix_apply, symplecticBlockDiag_apply_eq_ite, symplecticPairFlip_zero hn]
      have hdiag : ((⟨l.val + 1, by omega⟩ : Fin (2 * n)) = ⟨m.val + 1, by omega⟩) ↔ l = m := by
        simp [Fin.ext_iff]
      have hne_r : (⟨l.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      have hm0 : (⟨m.val + 1, by omega⟩ : Fin (2 * n)) = ⟨1, by omega⟩ ↔ m = ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      have h0ne : (⟨0, by omega⟩ : Fin (2 * n)) ≠
          symplecticPairFlip ⟨k.val + 1, by omega⟩ ↔ k ≠ ⟨0, by omega⟩ := by
        rw [ne_comm (a := (⟨0, by omega⟩ : Fin (2 * n)))]
        exact not_congr (symplecticPairFlip_succ_eq_zero_iff hn k)
      simp only [hdiag, hne_r, false_and, ↓reduceIte, add_zero, hm0, h0ne, Pi.neg_apply,
        Pi.single_apply, mul_ite, mul_neg, mul_one, mul_zero]
      by_cases hl : (⟨l.val + 1, by omega⟩ : Fin (2 * n)) =
          symplecticPairFlip ⟨k.val + 1, by omega⟩
      · have hk0 : k ≠ ⟨0, by omega⟩ := by
          intro hk
          have hl' : (⟨l.val + 1, by omega⟩ : Fin (2 * n)) =
              symplecticPairFlip ⟨1, by omega⟩ := by
            simpa [hk] using hl
          rw [symplecticPairFlip_one hn] at hl'
          exact absurd (congrArg Fin.val hl') (by dsimp; omega)
        by_cases hm' : m = ⟨0, by omega⟩
        · simp [hl, hk0, hm', symplecticSign_def]; ring
        · simp [hl, hk0, hm']
      · simp [hl]

private theorem vasersteinC_psiMatrix_add {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (hdet : IsUnit (psiMatrix n R).det) (u w : Fin (2 * n - 1) → R) :
    vasersteinC hn (isAlternating_psiMatrix n R) hdet (u + w) =
      vasersteinC hn (isAlternating_psiMatrix n R) hdet u *
        vasersteinC hn (isAlternating_psiMatrix n R) hdet w *
        vasersteinC hn (isAlternating_psiMatrix n R) hdet
          ((vecMul u (phiSub hn (psiMatrix n R)) ⬝ᵥ w) •
            Pi.single (⟨0, by omega⟩ : Fin (2 * n - 1)) 1) := by
  let hψ := isAlternating_psiMatrix n R
  let z : Fin (2 * n - 1) := ⟨0, by omega⟩
  let s : R := vecMul u (phiSub hn (psiMatrix n R)) ⬝ᵥ w
  rw [vasersteinC_mul hn hψ hdet u w, vasersteinC_mul hn hψ hdet _ (s • Pi.single z 1)]
  have hzero : vecMul (u + w + s • invPhiCol hn (psiMatrix n R)) (phiSub hn (psiMatrix n R)) ⬝ᵥ
      (s • Pi.single z 1) = 0 := by
    rw [← dotProduct_mulVec]
    have hmul : phiSub hn (psiMatrix n R) *ᵥ (s • Pi.single z 1) = 0 := by
      rw [← neg_neg (phiSub hn (psiMatrix n R)),
        ← (isAlternating_phiSub hn hψ).transpose_eq_neg, neg_mulVec,
        mulVec_transpose, vecMul_single_zero_phiSub_psiMatrix hn s, neg_zero]
    rw [hmul, dotProduct_zero]
  rw [hzero, zero_smul, add_zero, invPhiCol_psiMatrix]
  congr 1
  ext i
  simp [s, z]

private theorem vasersteinR_psiMatrix_add {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (hdet : IsUnit (psiMatrix n R).det) (u w : Fin (2 * n - 1) → R) :
    vasersteinR hn (isAlternating_psiMatrix n R) hdet (u + w) =
      vasersteinR hn (isAlternating_psiMatrix n R) hdet u *
        vasersteinR hn (isAlternating_psiMatrix n R) hdet w *
        vasersteinR hn (isAlternating_psiMatrix n R) hdet
          ((u ⬝ᵥ (invPhiSub hn (psiMatrix n R) *ᵥ w)) •
            Pi.single (⟨0, by omega⟩ : Fin (2 * n - 1)) 1) := by
  let hψ := isAlternating_psiMatrix n R
  let z : Fin (2 * n - 1) := ⟨0, by omega⟩
  let s : R := u ⬝ᵥ (invPhiSub hn (psiMatrix n R) *ᵥ w)
  rw [vasersteinR_mul hn hψ hdet u w, vasersteinR_mul hn hψ hdet _ (s • Pi.single z 1)]
  rw [invPhiSub_psiMatrix_mulVec_single_zero hn s, dotProduct_zero, zero_smul, add_zero,
    phiCol_psiMatrix]
  congr 1
  ext i
  simp [s, z]

/-- For every ideal `I` and vector `v` with entries in `I`, `C_{ψ_n}(v) ∈ ESp_{2n}(I)`. -/
theorem vasersteinC_psiMatrix_mem_ESpStdIdeal {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (hdet : IsUnit (psiMatrix n R).det) {I : Ideal R} {v : Fin (2 * n - 1) → R}
    (hv : ∀ i, v i ∈ I) :
    vasersteinC hn (isAlternating_psiMatrix n R) hdet v ∈ ESpStdIdeal n I := by
  let z : Fin (2 * n - 1) := ⟨0, by omega⟩
  have hsingle : ∀ (k : Fin (2 * n - 1)) {a : R}, a ∈ I →
      vasersteinC hn (isAlternating_psiMatrix n R) hdet (a • Pi.single k 1) ∈
        ESpStdIdeal n I := by
    intro k a ha
    rw [vasersteinC_psiMatrix_smul_single hn hdet k a, seUnit_def, mem_ESpStdIdeal_iff]
    exact symplecticElemUnit_mem_symplecticElemIdealSubgroup _ ha
  have hsum : ∀ s : Finset (Fin (2 * n - 1)),
      vasersteinC hn (isAlternating_psiMatrix n R) hdet (∑ k ∈ s, v k • Pi.single k 1) ∈
        ESpStdIdeal n I := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      simpa using hsingle z I.zero_mem
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, vasersteinC_psiMatrix_add hn hdet]
      refine mul_mem (mul_mem (hsingle k (hv k)) ih) (hsingle z ?_)
      rw [Matrix.smul_vecMul, smul_dotProduct]
      exact I.mul_mem_right _ (hv k)
  have hv_sum : (∑ k : Fin (2 * n - 1), v k • Pi.single k 1) = v := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  simpa only [hv_sum] using hsum Finset.univ

/-- For every ideal `I` and vector `v` with entries in `I`, `R_{ψ_n}(v) ∈ ESp_{2n}(I)`. -/
theorem vasersteinR_psiMatrix_mem_ESpStdIdeal {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (hdet : IsUnit (psiMatrix n R).det) {I : Ideal R} {v : Fin (2 * n - 1) → R}
    (hv : ∀ i, v i ∈ I) :
    vasersteinR hn (isAlternating_psiMatrix n R) hdet v ∈ ESpStdIdeal n I := by
  let z : Fin (2 * n - 1) := ⟨0, by omega⟩
  have hsingle : ∀ (k : Fin (2 * n - 1)) {a : R}, a ∈ I →
      vasersteinR hn (isAlternating_psiMatrix n R) hdet (a • Pi.single k 1) ∈
        ESpStdIdeal n I := by
    intro k a ha
    rw [vasersteinR_psiMatrix_smul_single hn hdet k a, seUnit_def, mem_ESpStdIdeal_iff]
    exact symplecticElemUnit_mem_symplecticElemIdealSubgroup _ ha
  have hsum : ∀ s : Finset (Fin (2 * n - 1)),
      vasersteinR hn (isAlternating_psiMatrix n R) hdet (∑ k ∈ s, v k • Pi.single k 1) ∈
        ESpStdIdeal n I := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      simpa using hsingle z I.zero_mem
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, vasersteinR_psiMatrix_add hn hdet]
      refine mul_mem (mul_mem (hsingle k (hv k)) ih) (hsingle z ?_)
      rw [smul_dotProduct]
      exact I.mul_mem_right _ (hv k)
  have hv_sum : (∑ k : Fin (2 * n - 1), v k • Pi.single k 1) = v := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  simpa only [hv_sum] using hsum Finset.univ

/-- Unconditional inclusion `ESp_{ψ_n}(I) ≤ ESp_{2n}(I)` for every `n ≥ 1` and ideal `I`. -/
theorem ESpPhiIdeal_psiMatrix_le_ESpStdIdeal {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (hdet : IsUnit (psiMatrix n R).det) (I : Ideal R) :
    ESpPhiIdeal hn (isAlternating_psiMatrix n R) hdet I ≤ ESpStdIdeal n I :=
  (ESpPhiIdeal_le_iff hn (isAlternating_psiMatrix n R) hdet).mpr fun _ hv ↦
    ⟨vasersteinC_psiMatrix_mem_ESpStdIdeal hn hdet hv,
      vasersteinR_psiMatrix_mem_ESpStdIdeal hn hdet hv⟩

/-- Unconditional inclusion `ESp_{ψ_n}(R) ≤ ESp_{2n}(R)` for every `n ≥ 1`. -/
theorem ESpPhi_psiMatrix_le_ESpStd {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (hdet : IsUnit (psiMatrix n R).det) :
    ESpPhi hn (isAlternating_psiMatrix n R) hdet ≤ ESpStd n R := by
  rw [ESpPhi_le_iff]
  intro v
  have htop := ESpPhiIdeal_psiMatrix_le_ESpStdIdeal hn hdet (⊤ : Ideal R)
  rw [ESpStdIdeal_def, symplecticElemIdealSubgroup_top, ← ESpStd_def] at htop
  exact ⟨htop (vasersteinC_mem_ESpPhiIdeal hn _ _ fun _ ↦ Submodule.mem_top),
    htop (vasersteinR_mem_ESpPhiIdeal hn _ _ fun _ ↦ Submodule.mem_top)⟩

/-- **Lemma 3.3:** for `n ≥ 2` and a commutative ring `R` with `R = 2R`,
`ESp_{ψ_n}(R) = ESp_{2n}(R)`. -/
theorem lemma_psi_2n {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (h2 : TwoMulSurjective R) (hdet : IsUnit (psiMatrix n R).det) :
    ESpPhi (by omega : 1 ≤ n) (isAlternating_psiMatrix n R) hdet = ESpStd n R := by
  have hn1 : 1 ≤ n := by omega
  let hψ := isAlternating_psiMatrix n R
  refine le_antisymm (ESpPhi_psiMatrix_le_ESpStd hn1 hdet) ?_
  rw [ESpStd_def, symplecticElemSubgroup_le_iff]
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  have hcol : ∀ (i : Fin (2 * n)) (hi : i ≠ i0) (a : R),
      symplecticElemUnit hi a ∈ ESpPhi hn1 hψ hdet := by
    intro i hi a
    have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
    let k : Fin (2 * n - 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hik : (⟨k.val + 1, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp [k]; omega)
    have hmem := vasersteinC_mem_ESpPhi hn1 hψ hdet (a • Pi.single k 1)
    rw [vasersteinC_psiMatrix_smul_single hn1 hdet k a, seUnit_def] at hmem
    rwa [symplecticElemUnit_congr hik.symm rfl hi _]
  have hrow : ∀ (j : Fin (2 * n)) (hj : i0 ≠ j) (a : R),
      symplecticElemUnit hj a ∈ ESpPhi hn1 hψ hdet := by
    intro j hj a
    have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0.symm)
    let k : Fin (2 * n - 1) := ⟨(j : ℕ) - 1, by omega⟩
    have hjk : (⟨k.val + 1, by omega⟩ : Fin (2 * n)) = j := Fin.ext (by dsimp [k]; omega)
    have hmem := vasersteinR_mem_ESpPhi hn1 hψ hdet (a • Pi.single k 1)
    rw [vasersteinR_psiMatrix_smul_single hn1 hdet k a, seUnit_def] at hmem
    rwa [symplecticElemUnit_congr rfl hjk.symm hj _]
  have hflip0 : symplecticPairFlip i0 = i1 := symplecticPairFlip_zero hn1
  have hflip1 : symplecticPairFlip i1 = i0 := symplecticPairFlip_one hn1
  intro i j hij a
  by_cases hj0 : j = i0
  · subst hj0; exact hcol i hij a
  · by_cases hi0 : i = i0
    · subst hi0; exact hrow j hij a
    · by_cases hj1 : j = i1
      · rw [symplecticElemUnit_symm_flip hij a]
        have hflip_j : symplecticPairFlip j = i0 := hj1 ▸ hflip1
        have hne : i0 ≠ symplecticPairFlip i := hflip_j ▸ symplecticPairFlip_injective.ne hij.symm
        rw [symplecticElemUnit_congr hflip_j rfl _ hne]
        exact hrow (symplecticPairFlip i) hne (-symplecticSign R i j * a)
      · by_cases hi1 : i = i1
        · rw [symplecticElemUnit_symm_flip hij a]
          have hflip_i : symplecticPairFlip i = i0 := hi1 ▸ hflip1
          have hne : symplecticPairFlip j ≠ i0 := hflip_i ▸ symplecticPairFlip_injective.ne hij.symm
          rw [symplecticElemUnit_congr rfl hflip_i _ hne]
          exact hcol (symplecticPairFlip j) hne (-symplecticSign R i j * a)
        · have hi0' : i ≠ i0 := hi0
          have hj0' : i0 ≠ j := fun h ↦ hj0 h.symm
          have h0σi : i0 ≠ symplecticPairFlip i := fun h ↦
            hi1 (((symplecticPairFlip_eq_iff i0 i).mpr h).symm.trans hflip0)
          have h0σj : i0 ≠ symplecticPairFlip j := fun h ↦
            hj1 (((symplecticPairFlip_eq_iff i0 j).mpr h).symm.trans hflip0)
          by_cases hflip : i = symplecticPairFlip j
          · rw [twoMulSurjective_def] at h2
            obtain ⟨b, hb⟩ := h2 a
            have hcomm := commutator_symplecticElemUnit_short_long hi0' h0σi b 1
            have hmem : ⁅symplecticElemUnit hi0' b,
                symplecticElemUnit h0σi (1 : R)⁆ ∈ ESpPhi hn1 hψ hdet := by
              rw [commutatorElement_def]
              exact mul_mem (mul_mem (mul_mem (hcol i hi0' b)
                (hrow (symplecticPairFlip i) h0σi 1)) (inv_mem (hcol i hi0' b)))
                (inv_mem (hrow (symplecticPairFlip i) h0σi 1))
            rw [hcomm, mul_one, hb] at hmem
            have hj_eq : j = symplecticPairFlip i :=
              ((symplecticPairFlip_eq_iff i j).mpr hflip).symm
            rwa [symplecticElemUnit_congr rfl hj_eq hij (symplecticPairFlip_ne i).symm]
          · have hcomm :=
              commutator_symplecticElemUnit_short_short hij hflip hi0' hj0' h0σi h0σj a 1
            have hmem : ⁅symplecticElemUnit hi0' a,
                symplecticElemUnit hj0' (1 : R)⁆ ∈ ESpPhi hn1 hψ hdet := by
              rw [commutatorElement_def]
              exact mul_mem (mul_mem (mul_mem (hcol i hi0' a) (hrow j hj0' 1))
                (inv_mem (hcol i hi0' a))) (inv_mem (hrow j hj0' 1))
            simpa [hcomm] using hmem

/-- **Lemma 3.4:** for `n ≥ 2`, a commutative ring `R` with `R = 2R`, and
any ideal `I` of `R`, `ESp_{ψ_n}(R, I) = ESp_{2n}(R, I)`. -/
theorem lemma_rel_psi_2n {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (h2 : TwoMulSurjective R) (hdet : IsUnit (psiMatrix n R).det) (I : Ideal R) :
    ESpPhiRel (by omega : 1 ≤ n) (isAlternating_psiMatrix n R) hdet I = ESpStdRel n R I := by
  have hn1 : 1 ≤ n := by omega
  let hψ := isAlternating_psiMatrix n R
  let z : Fin (2 * n - 1) := ⟨0, by omega⟩
  refine le_antisymm ?_ ?_
  · rw [ESpPhiRel_def, ESpStdRel_def, relSymplecticElemSubgroup_def, ← ESpStdIdeal_def,
      ← ESpStd_def]
    exact Subgroup.normalClosureIn_mono (ESpPhiIdeal_psiMatrix_le_ESpStdIdeal hn1 hdet I)
      (ESpPhi_psiMatrix_le_ESpStd hn1 hdet)
  · rw [remark_2_1_relSymplecticElemSubgroup_single hn1 R I, ESpPhiRel_def]
    refine Subgroup.normalClosureIn_mono ?_ (lemma_psi_2n hn h2 hdet).ge
    rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    have hsm := vasersteinC_psiMatrix_smul_single hn1 hdet z x
    rw [seUnit_def] at hsm
    rw [seUnit_def, ← hsm]
    refine vasersteinC_mem_ESpPhiIdeal hn1 hψ hdet fun i ↦ ?_
    by_cases hi : i = z <;> simp [hi, hx]

end VasersteinCocycleAndPsi

end Papers.arxiv_2412_10696
