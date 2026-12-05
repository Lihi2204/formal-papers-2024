module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir and Michael Margaliot, "Multiplicative and additive compounds via Kronecker products and
Kronecker sums", arXiv:2401.02100, https://arxiv.org/abs/2401.02100. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_02100.AdditiveCompound
public import Papers.arxiv_2401_02100.LexIndex
public import Papers.arxiv_2401_02100.TransformMatrices

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multiplicative and Additive Compounds via Kronecker Products and Sums

This module formalizes Sections 3.3 and 3.4 (`main.tex`,
lines 964–1295) of Ofir and Margaliot under standard Lean axioms, expressing multiplicative
compounds via Kronecker powers and additive compounds via Kronecker sums.

## Main declarations

* `Papers.arxiv_2401_02100.colsCompoundVec`: the $k$-multiplicative compound
  $\begin{bmatrix} x^1 & \dots & x^k \end{bmatrix}^{(k)} \in R^{\binom{n}{k}}$ of $k$ vectors.
* `Papers.arxiv_2401_02100.matM_mulVec_colsCompoundVec`,
  `Papers.arxiv_2401_02100.colsCompoundVec_eq_matL_mulVec`: Theorem 1 (`\label{thm:MNK+and_LNK}`,
  `\eqref{eq:lnk_general}`, `\eqref{eq:mnk_general}`), and Example 5 (`\eqref{eq:kron_to_mul_comp}`)
  in `colsCompoundVec_two_eq` and `matM_mulVec_colsCompoundVec_two`.
* `Papers.arxiv_2401_02100.kroneckerPowerLex_mul_matM`: Theorem 2 (`\label{thm:akk}`,
  `\eqref{eq:aok}`), $A^{\otimes k} M_{m,k} = M_{n,k} A^{(k)}$.
* `Papers.arxiv_2401_02100.compoundLex_eq_matL_mul_kroneckerPowerLex_mul_matM`,
  `Papers.arxiv_2401_02100.compoundLex_two_eq`,
  `Papers.arxiv_2401_02100.compoundLex_mul_via_kronecker`: Theorem 3 (`\label{thm:multi_compi}`,
  `\eqref{eq:mul_kron}`), its $k = 2$ specialization, and the Remark 3 re-derivation of
  Cauchy–Binet.
* `Papers.arxiv_2401_02100.kroneckerSumPower_mul_matM`: Theorem 4 (`\label{thm:addit}`,
  `\eqref{eq:asimuk}`), $A^{\oplus k} M_{n,k} = M_{n,k} A^{[k]}$.
* `Papers.arxiv_2401_02100.additiveCompoundLex_eq_matL_mul_kroneckerSumPower_mul_matM`,
  `Papers.arxiv_2401_02100.kronInsertIdentity`,
  `Papers.arxiv_2401_02100.additiveCompoundLex_eq_matL_mul_sum_kronInsertIdentity_mul_matM`:
  Theorem 5 (`\label{thm:kron_addi_compound}`, `\eqref{eq:add_kron}`) and Remark 4
  (`\eqref{eq:akdiff}`).
* `Papers.arxiv_2401_02100.additiveCompoundLex_two_eq`,
  `Papers.arxiv_2401_02100.additiveCompoundLex_self_via_kronecker`: Example 6 (`k = 2` and
  `k = n` trace formula via Kronecker sums).
* `Papers.arxiv_2401_02100.vecLex_lyap_eq_kroneckerSumPower_mulVec`,
  `Papers.arxiv_2401_02100.hasDerivAt_vecLex_of_lyap`,
  `Papers.arxiv_2401_02100.hasDerivAt_vechSkew_of_lyap`: Remark 5 (`\eqref{eq:lyap_ode}`,
  `\eqref{eq:wemuli}`) for skew-symmetric solutions of Lyapunov-like matrix differential equations.

## Source correspondence

Corresponds to `main.tex` lines 964–1295:
* Section 3.3 (L964–1168): Theorem 1, Example 5, Theorem 2, Theorem 3, `k = 2` example, Remark 3.
* Section 3.4 (L1173–1294): Theorem 4, Theorem 5, Remark 4, Example 6, Remark 5.
-/

public section

namespace Papers.arxiv_2401_02100

open scoped Matrix Kronecker

/-! ### 1. Column compounds and Kronecker products (Section 3.3, Theorem 1 & Example 5) -/

section ColumnCompound

private lemma orderEmb_self_eq_id {k : ℕ} (β : Fin k ↪o Fin k) :
    β = OrderEmbedding.id (Fin k) := by
  have hsub : Subsingleton (Fin k ↪o Fin k) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_congr (indQZero k k),
      Fintype.card_fin, Nat.choose_self]
  exact Subsingleton.elim β (OrderEmbedding.id (Fin k))

/-- The $k$-multiplicative compound $\begin{bmatrix} x^1 & \dots & x^k \end{bmatrix}^{(k)}
\in R^{\binom{n}{k}}$ of $k$ vectors $x^1, \dots, x^k \in R^n$. -/
@[expose] noncomputable def colsCompoundVec {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    (x : Fin k → (Fin n → R)) : Fin (n.choose k) → R :=
  fun r ↦ compoundLex k (Matrix.of fun i j ↦ x j i) r
    ⟨0, Nat.choose_self k ▸ Nat.zero_lt_one⟩

/-- Definitional expansion of `Papers.arxiv_2401_02100.colsCompoundVec`. -/
theorem colsCompoundVec_def {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    (x : Fin k → (Fin n → R)) :
    colsCompoundVec k x = fun r ↦ compoundLex k (Matrix.of fun i j ↦ x j i) r
      ⟨0, Nat.choose_self k ▸ Nat.zero_lt_one⟩ :=
  rfl

/-- Entrywise determinant formula for `colsCompoundVec k x`. -/
@[simp, grind =]
theorem colsCompoundVec_apply {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    (x : Fin k → (Fin n → R)) (r : Fin (n.choose k)) :
    colsCompoundVec k x r =
      ((Matrix.of fun i j ↦ x j i).submatrix ((indQZero n k).symm r) id).det := by
  rw [colsCompoundVec_def]
  dsimp only
  rw [compoundLex_apply, orderEmb_self_eq_id ((indQZero k k).symm _)]
  rfl

private lemma alternating_kronVec_eq_zero_of_not_injective {R : Type*} [CommRing R]
    {n k : ℕ} (x : Fin k → (Fin n → R)) {u : Fin k → Fin n} (hu : ¬ Function.Injective u) :
    ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) * ∏ ℓ : Fin k, x (σ ℓ) (u ℓ) = 0 := by
  classical
  have hex : ∃ a b : Fin k, a ≠ b ∧ u a = u b := by
    by_contra hnot
    push Not at hnot
    exact hu fun a b hab ↦ by_contra fun hne ↦ hnot a b hne hab
  obtain ⟨a, b, hab, huab⟩ := hex
  let sw : Equiv.Perm (Fin k) := Equiv.swap a b
  have hsw_ne : sw ≠ 1 := fun h ↦ hab (by simpa [sw] using (Equiv.congr_fun h a).symm)
  have hsw_sign : sw.sign = -1 := Equiv.Perm.sign_swap hab
  refine Finset.sum_involution (fun σ _ ↦ σ * sw) ?_ ?_ ?_ ?_
  · intro σ _
    have hprod : ∏ ℓ : Fin k, x ((σ * sw) ℓ) (u ℓ) = ∏ ℓ : Fin k, x (σ ℓ) (u ℓ) := by
      rw [← Equiv.prod_comp sw (fun ℓ ↦ x (σ ℓ) (u ℓ))]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      congr 1
      by_cases hℓa : ℓ = a
      · subst hℓa; simp [sw, Equiv.swap_apply_left, huab]
      · by_cases hℓb : ℓ = b
        · subst hℓb; simp [sw, Equiv.swap_apply_right, huab]
        · simp [sw, Equiv.swap_apply_of_ne_of_ne hℓa hℓb]
    have hsign : (((σ * sw).sign : ℤ) : R) = -((σ.sign : ℤ) : R) := by
      rw [Equiv.Perm.sign_mul, hsw_sign, Units.val_mul, Units.val_neg, Units.val_one,
        mul_neg_one, Int.cast_neg]
    rw [hprod, hsign]
    ring
  · intro σ _ _ hmul
    exact hsw_ne (mul_left_cancel (a := σ) (by simpa using hmul))
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma exists_orderEmb_perm_of_injective {n k : ℕ} {u : Fin k → Fin n}
    (hu : Function.Injective u) :
    ∃ (α : Fin k ↪o Fin n) (τ : Equiv.Perm (Fin k)),
      u = (α : Fin k → Fin n) ∘ τ ∧
        ∀ (β : Fin k ↪o Fin n) (ρ : Equiv.Perm (Fin k)),
          u = (β : Fin k → Fin n) ∘ ρ → β = α ∧ ρ = τ := by
  let s : Set.powersetCard (Fin n) k :=
    ⟨Finset.univ.image u, by
      rw [Set.powersetCard.mem_iff, Finset.card_image_of_injective _ hu]
      simp⟩
  let α : Fin k ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
  have himg_α : Finset.univ.image (α : Fin k → Fin n) = Finset.univ.image u := by
    have hsub := Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s
    ext x
    have hx := congrArg (fun t : Set.powersetCard (Fin n) k ↦ x ∈ t.1) hsub
    simpa [s, α, Set.powersetCard.ofFinEmbEquiv] using hx
  have hmem_α : ∀ i : Fin k, ∃ j : Fin k, α j = u i := by
    intro i
    have hi : u i ∈ Finset.univ.image (α : Fin k → Fin n) := by
      rw [himg_α]
      exact Finset.mem_image_of_mem u (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj⟩
  choose f hf using hmem_α
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    exact hu ((hf i₁).symm.trans ((congrArg α h).trans (hf i₂)))
  let τ : Equiv.Perm (Fin k) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hu_eq : u = (α : Fin k → Fin n) ∘ τ := funext fun i ↦ (hf i).symm
  refine ⟨α, τ, hu_eq, fun β ρ hβρ ↦ ?_⟩
  have himg_β : Finset.univ.image (β : Fin k → Fin n) = Finset.univ.image u := by
    rw [hβρ, Finset.image_comp, Finset.image_univ_of_surjective ρ.surjective]
  have hβα : β = α := Set.powersetCard.ofFinEmbEquiv.injective <| by
    ext x
    change x ∈ Set.powersetCard.ofFinEmbEquiv β ↔ x ∈ Set.powersetCard.ofFinEmbEquiv α
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
      Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    simpa [Finset.mem_image] using Finset.ext_iff.mp (himg_β.trans himg_α.symm) x
  subst hβα
  refine ⟨rfl, Equiv.ext fun i ↦ α.injective ?_⟩
  exact (congr_fun (hu_eq.symm.trans hβρ) i).symm

/-- **Theorem 1 (`\label{thm:MNK+and_LNK}`, `\eqref{eq:mnk_general}`).** Left-multiplying
$\begin{bmatrix} x^1 & \dots & x^k \end{bmatrix}^{(k)}$ by $M_{n,k}$ yields the alternating sum of
$k$-fold Kronecker products of the columns $x^1, \dots, x^k$. -/
theorem matM_mulVec_colsCompoundVec {R : Type*} [CommRing R] (n k : ℕ)
    (x : Fin k → (Fin n → R)) :
    matM n k R *ᵥ colsCompoundVec k x =
      ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) • kronVec k (fun j ↦ x (σ j)) := by
  classical
  ext q
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective q
  rw [Matrix.mulVec_apply, dotProduct, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, kronVec_apply]
  by_cases hu : Function.Injective u
  · obtain ⟨α, τ, hu_eq, huniq⟩ := exists_orderEmb_perm_of_injective hu
    rw [← (indQZero n k).sum_comp, Finset.sum_eq_single α]
    · simp only [Matrix.row_apply, matM_apply, (indQZero n k).symm_apply_apply]
      rw [Finset.sum_eq_single τ]
      · have hcond : indRZero n k u = indRZero n k ((α : Fin k → Fin n) ∘ τ) :=
          congrArg (indRZero n k) hu_eq
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), colsCompoundVec_apply,
          (indQZero n k).symm_apply_apply, Matrix.det_apply, Finset.mul_sum]
        rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))]
        rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hperm : (Equiv.inv (Equiv.Perm (Fin k))) ((Equiv.mulRight τ⁻¹) σ) = (σ * τ⁻¹)⁻¹ := rfl
        rw [hperm, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
        simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
        have hsign :
            ((τ.sign : ℤ) : R) * (((σ * τ⁻¹).sign : ℤ) : R) = ((σ.sign : ℤ) : R) := by
          rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, ← mul_assoc,
            mul_comm ((τ.sign : ℤ) : R) ((σ.sign : ℤ) : R), mul_assoc, ← Int.cast_mul,
            ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, mul_one]
        have hprod :
            ∏ j : Fin k, x j (α ((σ * τ⁻¹)⁻¹ j)) = ∏ ℓ : Fin k, x (σ ℓ) (u ℓ) := by
          rw [← Equiv.prod_comp (σ * τ⁻¹) (fun j ↦ x j (α ((σ * τ⁻¹)⁻¹ j))),
            ← Equiv.prod_comp τ]
          refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
          have h1 : (σ * τ⁻¹) (τ ℓ) = σ ℓ := by
            simp [Equiv.Perm.coe_mul, Equiv.Perm.coe_inv]
          have hinv : ((σ * τ⁻¹)⁻¹) (σ ℓ) = τ ℓ := by
            rw [mul_inv_rev, inv_inv, Equiv.Perm.coe_mul, Function.comp_apply,
              Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
          rw [h1, hinv]
          have hατ : α (τ ℓ) = u ℓ := (congr_fun hu_eq ℓ).symm
          rw [hατ]
        rw [← mul_assoc, hsign, hprod]
      · intro ρ _ hρ
        refine ite_eq_right_iff.mpr fun hcond ↦ False.elim ?_
        exact hρ (huniq α ρ ((indRZero n k).injective hcond)).2
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ τ))
    · intro β _ hβ
      have h0 : matM n k R (indRZero n k u) (indQZero n k β) = 0 := by
        refine matM_apply_eq_zero n k R ?_
        rintro ⟨ρ, hρ⟩
        rw [(indRZero n k).symm_apply_apply, (indQZero n k).symm_apply_apply] at hρ
        exact hβ (huniq β ρ hρ).1
      rw [Matrix.row_apply, h0, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ α))
  · rw [alternating_kronVec_eq_zero_of_not_injective x hu]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Matrix.row_apply, matM_apply_of_not_injective n k R hu c, zero_mul]

/-- **Theorem 1 (`\label{thm:MNK+and_LNK}`, `\eqref{eq:lnk_general}`).** The $k$-multiplicative
compound $\begin{bmatrix} x^1 & \dots & x^k \end{bmatrix}^{(k)}$ is recovered from the alternating
sum of $k$-fold Kronecker products via left multiplication by $L_{n,k}$. -/
theorem colsCompoundVec_eq_matL_mulVec {R : Type*} [CommRing R] (n k : ℕ)
    (x : Fin k → (Fin n → R)) :
    colsCompoundVec k x =
      matL n k R *ᵥ
        ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) • kronVec k (fun j ↦ x (σ j)) := by
  rw [← matM_mulVec_colsCompoundVec n k x, Matrix.mulVec_mulVec, matL_mul_matM,
    Matrix.one_mulVec]

private lemma univ_perm_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

private lemma sign_swap_two : (Equiv.swap (0 : Fin 2) 1).sign = -1 := by
  decide

/-- **Example 5 (`\eqref{eq:kron_to_mul_comp}` part 2).** For $k = 2$,
$M_{n,2} \begin{bmatrix} x^1 & x^2 \end{bmatrix}^{(2)} = x^1 \otimes x^2 - x^2 \otimes x^1$. -/
theorem matM_mulVec_colsCompoundVec_two {R : Type*} [CommRing R] (n : ℕ) (x₁ x₂ : Fin n → R) :
    matM n 2 R *ᵥ colsCompoundVec 2 ![x₁, x₂] =
      kronVec 2 ![x₁, x₂] - kronVec 2 ![x₂, x₁] := by
  rw [matM_mulVec_colsCompoundVec, univ_perm_two,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    Equiv.Perm.sign_one, sign_swap_two]
  have h1 : (fun j : Fin 2 ↦ ![x₁, x₂] ((1 : Equiv.Perm (Fin 2)) j)) = ![x₁, x₂] := rfl
  have h2 : (fun j : Fin 2 ↦ ![x₁, x₂] (Equiv.swap 0 1 j)) = ![x₂, x₁] := by
    ext j
    fin_cases j <;> rfl
  rw [h1, h2]
  simp [sub_eq_add_neg]

/-- **Example 5 (`\eqref{eq:kron_to_mul_comp}` part 1).** For $k = 2$,
$\begin{bmatrix} x^1 & x^2 \end{bmatrix}^{(2)} = L_{n,2}(x^1 \otimes x^2 - x^2 \otimes x^1)$. -/
theorem colsCompoundVec_two_eq {R : Type*} [CommRing R] (n : ℕ) (x₁ x₂ : Fin n → R) :
    colsCompoundVec 2 ![x₁, x₂] =
      matL n 2 R *ᵥ (kronVec 2 ![x₁, x₂] - kronVec 2 ![x₂, x₁]) := by
  rw [← matM_mulVec_colsCompoundVec_two, Matrix.mulVec_mulVec, matL_mul_matM,
    Matrix.one_mulVec]

end ColumnCompound

/-! ### 2. Kronecker powers and multiplicative compounds (Theorems 2 & 3, Remark 3) -/

section KroneckerPowerCompound

private lemma kroneckerPowerLex_mulVec_kronVec {R : Type*} [CommRing R] (k : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (x : Fin k → (Fin m → R)) :
    kroneckerPowerLex k A *ᵥ kronVec k x = kronVec k (fun j ↦ A *ᵥ x j) := by
  ext q
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective q
  rw [Matrix.mulVec_apply, dotProduct, ← (indRZero m k).sum_comp, kronVec_apply]
  simp only [Matrix.row_apply, kroneckerPowerLex_apply, kronVec_apply, ← Finset.prod_mul_distrib,
    Matrix.mulVec_apply, dotProduct]
  exact (Fintype.prod_sum fun ℓ (w : Fin m) ↦ A (u ℓ) w * x ℓ w).symm

private lemma kroneckerPowerLex_mul {R : Type*} [CommRing R] (k : ℕ) {l m p : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) :
    kroneckerPowerLex k (A * B) = kroneckerPowerLex k A * kroneckerPowerLex k B := by
  ext r c
  obtain ⟨u, rfl⟩ := (indRZero l k).surjective r
  obtain ⟨w, rfl⟩ := (indRZero p k).surjective c
  rw [Matrix.mul_apply, ← (indRZero m k).sum_comp]
  simp only [kroneckerPowerLex_apply, ← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact Fintype.prod_sum fun ℓ (v : Fin m) ↦ A (u ℓ) v * B v (w ℓ)

private lemma colsCompoundVec_basisE {R : Type*} [CommRing R] (m k : ℕ) (c : Fin (m.choose k)) :
    colsCompoundVec k (fun j : Fin k ↦ (basisE m ((indQZero m k).symm c j) : Fin m → R)) =
      basisW m k c := by
  ext r
  simp only [colsCompoundVec_def, basisW_apply, ← basisColsMat_def, compoundLex_basisColsMat,
    Equiv.apply_symm_apply]

/-- **Theorem 2 (`\label{thm:akk}`, `\eqref{eq:aok}`).** Intertwining relation between the
$k$-th Kronecker power $A^{\otimes k}$ and the $k$-multiplicative compound $A^{(k)}$:
$A^{\otimes k} M_{m,k} = M_{n,k} A^{(k)}$. -/
theorem kroneckerPowerLex_mul_matM {R : Type*} [CommRing R] (k : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) R) :
    kroneckerPowerLex k A * matM m k R = matM n k R * compoundLex k A := by
  ext r c
  have hcol : ∀ P Q : Matrix (Fin (n ^ k)) (Fin (m.choose k)) R,
      P *ᵥ basisW m k c = Q *ᵥ basisW m k c → P r c = Q r c := by
    intro P Q h
    have hr := congr_fun h r
    simpa [basisW_def, Matrix.mulVec_single] using hr
  refine hcol _ _ ?_
  let x : Fin k → (Fin m → R) :=
    fun j ↦ (basisE m ((indQZero m k).symm c j) : Fin m → R)
  have hy : colsCompoundVec k x = basisW m k c := colsCompoundVec_basisE m k c
  rw [← hy, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matM_mulVec_colsCompoundVec,
    Matrix.mulVec_sum]
  have hsum :
      ∑ σ : Equiv.Perm (Fin k),
          kroneckerPowerLex k A *ᵥ
            (((σ.sign : ℤ) : R) • kronVec k (fun j ↦ x (σ j))) =
        ∑ σ : Equiv.Perm (Fin k),
          ((σ.sign : ℤ) : R) • kronVec k (fun j ↦ A *ᵥ x (σ j)) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.mulVec_smul, kroneckerPowerLex_mulVec_kronVec]
  rw [hsum, ← matM_mulVec_colsCompoundVec n k (fun j ↦ A *ᵥ x j)]
  congr 1
  ext p
  have hmat :
      (Matrix.of fun i j ↦ (A *ᵥ x j) i) = A * Matrix.of fun i j ↦ x j i := by
    ext i j
    simp [Matrix.mulVec_apply, Matrix.mul_apply, dotProduct]
  rw [colsCompoundVec_def]
  dsimp only
  rw [hmat, compoundLex_mul, Matrix.mulVec_apply, dotProduct, colsCompoundVec_def]
  rfl

/-- **Theorem 3 (`\label{thm:multi_compi}`, `\eqref{eq:mul_kron}`).** Explicit formula for the
$k$-multiplicative compound of $A \in R^{n \times m}$ in terms of its $k$-th Kronecker power:
$A^{(k)} = L_{n,k} A^{\otimes k} M_{m,k}$. -/
theorem compoundLex_eq_matL_mul_kroneckerPowerLex_mul_matM {R : Type*} [CommRing R] (k : ℕ)
    {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    compoundLex k A = matL n k R * kroneckerPowerLex k A * matM m k R := by
  rw [Matrix.mul_assoc, kroneckerPowerLex_mul_matM, ← Matrix.mul_assoc, matL_mul_matM,
    Matrix.one_mul]

/-- **Section 3.3 ($k = 2$ example, L1140–1143).** $A^{(2)} = L_{n,2} (A \otimes A) M_{m,2}$. -/
theorem compoundLex_two_eq {R : Type*} [CommRing R] {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    compoundLex 2 A = matL n 2 R * kroneckerPowerLex 2 A * matM m 2 R :=
  compoundLex_eq_matL_mul_kroneckerPowerLex_mul_matM 2 A

/-- **Remark 3 (L1147–1168).** Re-derivation of the Cauchy–Binet identity
$A^{(k)} B^{(k)} = (AB)^{(k)}$ from Theorems 2 and 3 and the mixed-product property
$A^{\otimes k} B^{\otimes k} = (AB)^{\otimes k}$. -/
theorem compoundLex_mul_via_kronecker {R : Type*} [CommRing R] (k : ℕ) {l m p : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) :
    compoundLex k A * compoundLex k B = compoundLex k (A * B) := by
  calc
    compoundLex k A * compoundLex k B
      = (matL l k R * kroneckerPowerLex k A * matM m k R) *
          (matL m k R * kroneckerPowerLex k B * matM p k R) := by
        rw [compoundLex_eq_matL_mul_kroneckerPowerLex_mul_matM k A,
          compoundLex_eq_matL_mul_kroneckerPowerLex_mul_matM k B]
    _ = matL l k R * kroneckerPowerLex k A *
          (matM m k R * (matL m k R * kroneckerPowerLex k B * matM p k R)) := by
        simp only [Matrix.mul_assoc]
    _ = matL l k R * kroneckerPowerLex k A * (matM m k R * compoundLex k B) := by
        rw [← compoundLex_eq_matL_mul_kroneckerPowerLex_mul_matM k B]
    _ = matL l k R * kroneckerPowerLex k A * (kroneckerPowerLex k B * matM p k R) := by
        rw [← kroneckerPowerLex_mul_matM k B]
    _ = matL l k R * (kroneckerPowerLex k A * kroneckerPowerLex k B) * matM p k R := by
        simp only [Matrix.mul_assoc]
    _ = matL l k R * kroneckerPowerLex k (A * B) * matM p k R := by
        rw [← kroneckerPowerLex_mul k A B]
    _ = compoundLex k (A * B) := by
        rw [← compoundLex_eq_matL_mul_kroneckerPowerLex_mul_matM k (A * B)]

end KroneckerPowerCompound

/-! ### 3. Kronecker sums and additive compounds (Theorems 4 & 5, Remark 4, Example 6) -/

section KroneckerSumCompound

private lemma kroneckerSumPower_mulVec_kronVec {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (x : Fin k → (Fin n → R)) :
    kroneckerSumPower k A *ᵥ kronVec k x =
      ∑ j : Fin k, kronVec k (fun ℓ ↦ if ℓ = j then A *ᵥ x j else x ℓ) := by
  classical
  ext q
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective q
  rw [Matrix.mulVec_apply, dotProduct, ← (indRZero n k).sum_comp, Finset.sum_apply]
  simp only [Matrix.row_apply, kroneckerSumPower_apply, kronVec_apply, Finset.sum_mul, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Matrix.mulVec_apply, dotProduct, Finset.sum_mul]
  symm
  refine Finset.sum_bij (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.univ.filter (fun v : Fin k → Fin n ↦ ∀ ℓ : Fin k, ℓ ≠ j → u ℓ = v ℓ))
    (fun w _ ↦ Function.update u j w) ?_ ?_ ?_ ?_
  · intro w _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ℓ hℓ ↦ ?_⟩
    rw [Function.update_of_ne hℓ]
  · intro w₁ _ w₂ _ h
    simpa using congr_fun h j
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    refine ⟨v j, Finset.mem_univ _, funext fun ℓ ↦ ?_⟩
    by_cases hℓ : ℓ = j
    · subst hℓ; simp
    · simp [hℓ, hv' ℓ hℓ]
  · intro w _
    rw [Function.update_self, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
    rw [Function.update_of_ne hℓj, ite_eq_right_iff.mpr (fun h ↦ absurd h hℓj)]

/-- **Theorem 4 (`\label{thm:addit}`, `\eqref{eq:asimuk}`).** Intertwining relation between the
$k$-th Kronecker sum $A^{\oplus k}$ and the $k$-additive compound $A^{[k]}$:
$A^{\oplus k} M_{n,k} = M_{n,k} A^{[k]}$. -/
theorem kroneckerSumPower_mul_matM {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower k A * matM n k R = matM n k R * additiveCompoundLex k A := by
  ext r c
  have hcol : ∀ P Q : Matrix (Fin (n ^ k)) (Fin (n.choose k)) R,
      P *ᵥ basisW n k c = Q *ᵥ basisW n k c → P r c = Q r c := by
    intro P Q h
    have hr := congr_fun h r
    simpa [basisW_def, Matrix.mulVec_single] using hr
  refine hcol _ _ ?_
  let x : Fin k → (Fin n → R) :=
    fun j ↦ (basisE n ((indQZero n k).symm c j) : Fin n → R)
  let x' : Fin k → Fin k → (Fin n → R) :=
    fun j m ↦ if m = j then A *ᵥ x j else x m
  have hy : colsCompoundVec k x = basisW n k c := colsCompoundVec_basisE n k c
  rw [← hy, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matM_mulVec_colsCompoundVec,
    Matrix.mulVec_sum]
  have hsum :
      ∑ σ : Equiv.Perm (Fin k),
          kroneckerSumPower k A *ᵥ
            (((σ.sign : ℤ) : R) • kronVec k (fun m ↦ x (σ m))) =
        ∑ j : Fin k,
          ∑ σ : Equiv.Perm (Fin k),
            ((σ.sign : ℤ) : R) • kronVec k (fun m ↦ x' j (σ m)) := by
    have hstep :
        ∑ σ : Equiv.Perm (Fin k),
            kroneckerSumPower k A *ᵥ
              (((σ.sign : ℤ) : R) • kronVec k (fun m ↦ x (σ m))) =
          ∑ σ : Equiv.Perm (Fin k),
            ∑ j : Fin k,
              ((σ.sign : ℤ) : R) • kronVec k (fun m ↦ x' j (σ m)) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Matrix.mulVec_smul, kroneckerSumPower_mulVec_kronVec, Finset.smul_sum,
        ← Equiv.sum_comp σ.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine congrArg (kronVec k) (funext fun m ↦ ?_)
      dsimp only [x']
      by_cases hm : m = σ.symm j
      · have hσm : σ m = j := by rw [hm, Equiv.apply_symm_apply]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hσm h), Equiv.apply_symm_apply]
      · have hσm : σ m ≠ j := fun h ↦ hm (by rw [← h, Equiv.symm_apply_apply])
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hσm)]
    rw [hstep, Finset.sum_comm]
  rw [hsum]
  have hM :
      (∑ j : Fin k,
          ∑ σ : Equiv.Perm (Fin k),
            ((σ.sign : ℤ) : R) • kronVec k (fun m ↦ x' j (σ m))) =
        matM n k R *ᵥ ∑ j : Fin k, colsCompoundVec k (x' j) := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matM_mulVec_colsCompoundVec]
  rw [hM]
  congr 1
  ext p
  have hadd := congr_fun (congr_fun (additiveCompoundLex_mul_cols k A x) p)
    ⟨0, Nat.choose_self k ▸ Nat.zero_lt_one⟩
  rw [Matrix.mul_apply, Matrix.sum_apply] at hadd
  rw [Matrix.mulVec_apply, dotProduct, Finset.sum_apply]
  simp only [Matrix.row_apply, colsCompoundVec_def, x'] at hadd ⊢
  rw [hadd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ext i l
  by_cases hlj : l = j <;> simp [hlj]

/-- **Theorem 5 (`\label{thm:kron_addi_compound}`, `\eqref{eq:add_kron}`).** Explicit formula for
the $k$-additive compound of $A \in R^{n \times n}$ in terms of its $k$-th Kronecker sum:
$A^{[k]} = L_{n,k} A^{\oplus k} M_{n,k}$. -/
theorem additiveCompoundLex_eq_matL_mul_kroneckerSumPower_mul_matM {R : Type*} [CommRing R]
    (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k A = matL n k R * kroneckerSumPower k A * matM n k R := by
  rw [Matrix.mul_assoc, kroneckerSumPower_mul_matM, ← Matrix.mul_assoc, matL_mul_matM,
    Matrix.one_mul]

/-- Dimension identity $n^\ell \cdot n \cdot n^{k - 1 - \ell} = n^k$ for `ℓ : Fin k`. -/
theorem kronInsertIdentity_dim_eq (n k : ℕ) (ℓ : Fin k) :
    n ^ (ℓ : ℕ) * n * n ^ (k - 1 - ℓ) = n ^ k := by
  rw [← pow_succ, ← pow_add]
  congr 1
  have hℓ := ℓ.isLt
  omega

/-- The `ℓ`-th Kronecker summand $I_{n^\ell} \otimes A \otimes I_{n^{k-1-\ell}}$ appearing in
`\eqref{eq:def_k_kron_sum}` and Remark 4 (`\eqref{eq:akdiff}`). -/
@[expose] noncomputable def kronInsertIdentity {R : Type*} [CommRing R] (n k : ℕ) (ℓ : Fin k)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R :=
  Matrix.reindex (finCongr (kronInsertIdentity_dim_eq n k ℓ))
    (finCongr (kronInsertIdentity_dim_eq n k ℓ))
    (kroneckerLex
      (kroneckerLex (1 : Matrix (Fin (n ^ (ℓ : ℕ))) (Fin (n ^ (ℓ : ℕ))) R) A)
      (1 : Matrix (Fin (n ^ (k - 1 - ℓ))) (Fin (n ^ (k - 1 - ℓ))) R))

/-- Definitional expansion of `Papers.arxiv_2401_02100.kronInsertIdentity`. -/
theorem kronInsertIdentity_def {R : Type*} [CommRing R] (n k : ℕ) (ℓ : Fin k)
    (A : Matrix (Fin n) (Fin n) R) :
    kronInsertIdentity n k ℓ A =
      Matrix.reindex (finCongr (kronInsertIdentity_dim_eq n k ℓ))
        (finCongr (kronInsertIdentity_dim_eq n k ℓ))
        (kroneckerLex
          (kroneckerLex (1 : Matrix (Fin (n ^ (ℓ : ℕ))) (Fin (n ^ (ℓ : ℕ))) R) A)
          (1 : Matrix (Fin (n ^ (k - 1 - ℓ))) (Fin (n ^ (k - 1 - ℓ))) R)) :=
  rfl

private def tuplePrefix {n k : ℕ} (u : Fin k → Fin n) (ℓ : Fin k) : Fin (ℓ : ℕ) → Fin n :=
  fun j ↦ u ⟨j, Nat.lt_trans j.isLt ℓ.isLt⟩

private def tupleSuffix {n k : ℕ} (u : Fin k → Fin n) (ℓ : Fin k) :
    Fin (k - 1 - ℓ) → Fin n :=
  fun j ↦ u ⟨(ℓ : ℕ) + 1 + j, by have hj := j.isLt; have hℓ := ℓ.isLt; omega⟩

private lemma indRFun_split {n k : ℕ} (u : Fin k → Fin n) (ℓ : Fin k) :
    indRFun n k u =
      (indRFun n (ℓ : ℕ) (tuplePrefix u ℓ) * n + (u ℓ : ℕ)) * n ^ (k - 1 - ℓ) +
        indRFun n (k - 1 - ℓ) (tupleSuffix u ℓ) := by
  have hℓ := ℓ.isLt
  have hk : k = (ℓ : ℕ) + 1 + (k - 1 - ℓ) := by omega
  have h1 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < ℓ),
          (u i : ℕ) * n ^ (k - 1 - i) =
        indRFun n (ℓ : ℕ) (tuplePrefix u ℓ) * n * n ^ (k - 1 - ℓ) := by
    rw [indRFun_def, Finset.sum_mul, Finset.sum_mul]
    symm
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin (ℓ : ℕ))))
      (t := Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < ℓ))
      (fun j _ ↦ (⟨j, Nat.lt_trans j.isLt hℓ⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      have hilt : (i : ℕ) < ℓ := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      dsimp only [tuplePrefix]
      rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_add]
      congr 2
      have hj := j.isLt
      omega
  have h2 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (ℓ : ℕ) < i),
          (u i : ℕ) * n ^ (k - 1 - i) =
        indRFun n (k - 1 - ℓ) (tupleSuffix u ℓ) := by
    rw [indRFun_def]
    symm
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin (k - 1 - ℓ))))
      (t := Finset.univ.filter (fun i : Fin k ↦ (ℓ : ℕ) < i))
      (fun j _ ↦ (⟨(ℓ : ℕ) + 1 + j, by have hj := j.isLt; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro j _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro j₁ _ j₂ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro i hi
      have higt : (ℓ : ℕ) < i := (Finset.mem_filter.mp hi).2
      have hilt := i.isLt
      refine ⟨⟨(i : ℕ) - (ℓ : ℕ) - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      omega
    · intro j _
      dsimp only [tupleSuffix]
      congr 2
      have hj := j.isLt
      omega
  have hpart :
      (Finset.univ : Finset (Fin k)) =
        insert ℓ
          (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < ℓ) ∪
            Finset.univ.filter (fun i : Fin k ↦ (ℓ : ℕ) < i)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy (i : ℕ) (ℓ : ℕ) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl (Fin.ext heq)
    · exact Or.inr (Or.inr hgt)
  have hnotmem :
      ℓ ∉ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < ℓ) ∪
        Finset.univ.filter (fun i : Fin k ↦ (ℓ : ℕ) < i) := by
    simp
  have hdisj :
      Disjoint (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < ℓ))
        (Finset.univ.filter (fun i : Fin k ↦ (ℓ : ℕ) < i)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hlt1 := (Finset.mem_filter.mp hi1).2
    have hlt2 := (Finset.mem_filter.mp hi2).2
    omega
  rw [indRFun_def, hpart, Finset.sum_insert hnotmem, Finset.sum_union hdisj, h1, h2]
  ring

private lemma finCongr_symm_indRZero_eq {n k : ℕ} (u : Fin k → Fin n) (ℓ : Fin k) :
    (finCongr (kronInsertIdentity_dim_eq n k ℓ)).symm (indRZero n k u) =
      finProdFinEquiv
        (finProdFinEquiv (indRZero n (ℓ : ℕ) (tuplePrefix u ℓ), u ℓ),
          indRZero n (k - 1 - ℓ) (tupleSuffix u ℓ)) := by
  ext
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, indRZero_val]
  rw [indRFun_split u ℓ]
  simp [finProdFinEquiv, add_comm, mul_comm]

/-- Entrywise formula for `kronInsertIdentity n k ℓ A`. -/
@[simp, grind =]
theorem kronInsertIdentity_apply {R : Type*} [CommRing R] (n k : ℕ) (ℓ : Fin k)
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin k → Fin n) :
    kronInsertIdentity n k ℓ A (indRZero n k u) (indRZero n k v) =
      if ∀ j : Fin k, j ≠ ℓ → u j = v j then A (u ℓ) (v ℓ) else 0 := by
  rw [kronInsertIdentity_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finCongr_symm_indRZero_eq, finCongr_symm_indRZero_eq, kroneckerLex_apply, kroneckerLex_apply,
    Matrix.one_apply, Matrix.one_apply]
  have hiff :
      (indRZero n (ℓ : ℕ) (tuplePrefix u ℓ) = indRZero n (ℓ : ℕ) (tuplePrefix v ℓ) ∧
        indRZero n (k - 1 - ℓ) (tupleSuffix u ℓ) = indRZero n (k - 1 - ℓ) (tupleSuffix v ℓ)) ↔
      ∀ j : Fin k, j ≠ ℓ → u j = v j := by
    rw [(indRZero n (ℓ : ℕ)).injective.eq_iff, (indRZero n (k - 1 - ℓ)).injective.eq_iff]
    constructor
    · rintro ⟨hpre, hsuf⟩ j hj
      have hjne : (j : ℕ) ≠ (ℓ : ℕ) := fun h ↦ hj (Fin.ext h)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · exact congr_fun hpre ⟨j, hlt⟩
      · have hℓ := ℓ.isLt
        have hjlt := j.isLt
        have hs := congr_fun hsuf ⟨(j : ℕ) - (ℓ : ℕ) - 1, by omega⟩
        dsimp only [tupleSuffix] at hs
        have hmk : (⟨(ℓ : ℕ) + 1 + ((j : ℕ) - (ℓ : ℕ) - 1), by omega⟩ : Fin k) = j :=
          Fin.ext (by dsimp only; omega)
        rw [hmk] at hs
        exact hs
    · intro hall
      refine ⟨funext fun j ↦ hall _ (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega),
        funext fun j ↦ hall _ (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  by_cases hall : ∀ j : Fin k, j ≠ ℓ → u j = v j
  · obtain ⟨h1, h2⟩ := hiff.mpr hall
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), one_mul, mul_one]
  · have hnot : ¬ (indRZero n (ℓ : ℕ) (tuplePrefix u ℓ) = indRZero n (ℓ : ℕ) (tuplePrefix v ℓ) ∧
        indRZero n (k - 1 - ℓ) (tupleSuffix u ℓ) = indRZero n (k - 1 - ℓ) (tupleSuffix v ℓ)) :=
      fun h ↦ hall (hiff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
    by_cases h1 : indRZero n (ℓ : ℕ) (tuplePrefix u ℓ) = indRZero n (ℓ : ℕ) (tuplePrefix v ℓ)
    · have h2 : indRZero n (k - 1 - ℓ) (tupleSuffix u ℓ) ≠
          indRZero n (k - 1 - ℓ) (tupleSuffix v ℓ) := fun h ↦ hnot ⟨h1, h⟩
      simp [h1, h2]
    · simp [h1]

/-- Decomposition of $A^{\oplus k}$ into the sum of $I_{n^\ell} \otimes A \otimes I_{n^{k-1-\ell}}$
(`Remark 4`, `\eqref{eq:akdiff}`). -/
theorem kroneckerSumPower_eq_sum_kronInsertIdentity {R : Type*} [CommRing R] (n k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower k A = ∑ ℓ : Fin k, kronInsertIdentity n k ℓ A := by
  ext r c
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective r
  obtain ⟨v, rfl⟩ := (indRZero n k).surjective c
  rw [Matrix.sum_apply, kroneckerSumPower_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [kronInsertIdentity_apply]

/-- **Remark 4 (`\eqref{eq:akdiff}`).** Expansion of $A^{[k]}$ via
$A \otimes I_{n^{k-1}} + I_n \otimes A \otimes I_{n^{k-2}} + \dots + I_{n^{k-1}} \otimes A$. -/
theorem additiveCompoundLex_eq_matL_mul_sum_kronInsertIdentity_mul_matM {R : Type*} [CommRing R]
    (n k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k A =
      matL n k R * (∑ ℓ : Fin k, kronInsertIdentity n k ℓ A) * matM n k R := by
  rw [← kroneckerSumPower_eq_sum_kronInsertIdentity,
    additiveCompoundLex_eq_matL_mul_kroneckerSumPower_mul_matM]

private lemma indRZero_two_eq_finProd {n : ℕ} (u : Fin 2 → Fin n) :
    (finCongr (sq n).symm).symm (indRZero n 2 u) = finProdFinEquiv (u 0, u 1) := by
  ext
  simp [finCongr_symm, finCongr_apply, finProdFinEquiv, indRFun_def, Fin.sum_univ_two,
    add_comm, mul_comm]

/-- For $k = 2$, the $2$-nd Kronecker sum `kroneckerSumPower 2 A` agrees with `kroneckerSumLex A A`
up to the canonical dimension identification `n * n = n ^ 2`. -/
theorem kroneckerSumPower_two_eq_reindex {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower 2 A =
      Matrix.reindex (finCongr (sq n).symm) (finCongr (sq n).symm) (kroneckerSumLex A A) := by
  ext r c
  obtain ⟨u, rfl⟩ := (indRZero n 2).surjective r
  obtain ⟨v, rfl⟩ := (indRZero n 2).surjective c
  rw [kroneckerSumPower_apply, Fin.sum_univ_two, Matrix.reindex_apply, Matrix.submatrix_apply,
    indRZero_two_eq_finProd, indRZero_two_eq_finProd, kroneckerSumLex_def, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [Matrix.kroneckerSum_apply]
  have h0 : (∀ j : Fin 2, j ≠ 0 → u j = v j) ↔ u 1 = v 1 := by
    constructor
    · intro h; exact h 1 (by decide)
    · intro h j hj; fin_cases j
      · exact False.elim (hj rfl)
      · exact h
  have h1 : (∀ j : Fin 2, j ≠ 1 → u j = v j) ↔ u 0 = v 0 := by
    constructor
    · intro h; exact h 0 (by decide)
    · intro h j hj; fin_cases j
      · exact h
      · exact False.elim (hj rfl)
  by_cases hu0 : u 0 = v 0 <;> by_cases hu1 : u 1 = v 1 <;>
    simp [h0, h1, hu0, hu1, add_comm]

/-- **Example 6 (`\eqref{eq:add_kron_2}`, $k = 2$).** $A^{[2]} = L_{n,2} A^{\oplus 2} M_{n,2}$. -/
theorem additiveCompoundLex_two_eq {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex 2 A = matL n 2 R * kroneckerSumPower 2 A * matM n 2 R :=
  additiveCompoundLex_eq_matL_mul_kroneckerSumPower_mul_matM 2 A

/-- **Example 6 (`\eqref{eq:add_kron_2}`, Kronecker sum form).**
$A^{[2]} = L_{n,2} (A \oplus A) M_{n,2}$. -/
theorem additiveCompoundLex_two_eq_kroneckerSumLex {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex 2 A =
      matL n 2 R *
        Matrix.reindex (finCongr (sq n).symm) (finCongr (sq n).symm) (kroneckerSumLex A A) *
        matM n 2 R := by
  rw [additiveCompoundLex_two_eq, kroneckerSumPower_two_eq_reindex]

private lemma perm_eq_one_of_eq_of_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) (ℓ : Fin n)
    (h : ∀ j : Fin n, j ≠ ℓ → j = σ j) : σ = 1 := by
  refine Equiv.ext fun j ↦ ?_
  by_cases hj : j = ℓ
  · subst hj
    by_contra hne
    have h1 := h (σ j) hne
    exact hne (σ.injective h1.symm)
  · exact (h j hj).symm

/-- **Example 6 ($k = n$, L1250–1270).** Re-derivation of $A^{[n]} = \mathrm{tr}(A) I_1$ from
Theorem 5 ($A^{[n]} = L_{n,n} A^{\oplus n} M_{n,n}$) and Example 3. -/
theorem additiveCompoundLex_self_via_kronecker {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex n A = A.trace • 1 := by
  rw [additiveCompoundLex_eq_matL_mul_kroneckerSumPower_mul_matM n A, matL_self_basisV,
    matM_self_basisV]
  ext r c
  have hr : r = ⟨0, Nat.choose_self n ▸ Nat.zero_lt_one⟩ := by
    ext; have h1 := r.isLt; have h2 := Nat.choose_self n; omega
  have hc : c = ⟨0, Nat.choose_self n ▸ Nat.zero_lt_one⟩ := by
    ext; have h1 := c.isLt; have h2 := Nat.choose_self n; omega
  subst hr hc
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply,
    Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm :
      ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        ∑ j : Fin (n ^ n),
          ∑ i : Fin (n ^ n),
            Matrix.replicateRow (Fin (n.choose n)) (basisV n n (indRZero n n id))
                ⟨0, Nat.choose_self n ▸ Nat.zero_lt_one⟩ i *
              kroneckerSumPower n A i j *
              (((σ.sign : ℤ) : R) *
                Matrix.replicateCol (Fin (n.choose n)) (basisV n n (indRZero n n σ))
                  j ⟨0, Nat.choose_self n ▸ Nat.zero_lt_one⟩) =
        if σ = 1 then A.trace else 0 := by
    intro σ _
    rw [Finset.sum_eq_single (indRZero n n σ)]
    · rw [Finset.sum_eq_single (indRZero n n id)]
      · simp only [Matrix.replicateRow_apply, basisV_apply, Matrix.replicateCol_apply,
          kroneckerSumPower_apply]
        by_cases hσ : σ = 1
        · subst hσ
          simp [Matrix.trace]
        · have hzero :
              ∑ ℓ : Fin n,
                (if ∀ j : Fin n, j ≠ ℓ → j = σ j then A ℓ (σ ℓ) else 0) =
              0 := by
            refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
            refine ite_eq_right_iff.mpr fun hall ↦ False.elim ?_
            exact hσ (perm_eq_one_of_eq_of_ne σ ℓ hall)
          simp only [ite_true, one_mul, mul_one, id_eq]
          rw [hzero, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ)]
      · intro i _ hi
        simp [Matrix.replicateRow_apply, basisV_apply, hi]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · intro j _ hj
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Matrix.replicateCol_apply, basisV_apply, hj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

end KroneckerSumCompound

/-! ### 4. Lyapunov-like matrix differential equations and skew-symmetry (Remark 5) -/

section LyapunovRemark

/-- Roth's vectorization identity (`\eqref{eq:btvec}`):
$\mathrm{vec}(A X B) = (B^T \otimes A) \mathrm{vec}(X)$. -/
theorem vecLex_mul_mul {R : Type*} [CommRing R] {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin p) R)
    (B : Matrix (Fin p) (Fin q) R) :
    vecLex (A * X * B) = kroneckerLex Bᵀ A *ᵥ vecLex X := by
  ext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [vecLex_apply, Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := p) (n := n))
      (fun idx' : Fin (p * n) ↦ kroneckerLex Bᵀ A (finProdFinEquiv (j, i)) idx' * vecLex X idx')]
  have hprod :
      (∑ rc : Fin p × Fin n,
          kroneckerLex Bᵀ A (finProdFinEquiv (j, i)) (finProdFinEquiv rc) *
            vecLex X (finProdFinEquiv rc)) =
        ∑ r : Fin p, ∑ c : Fin n,
          kroneckerLex Bᵀ A (finProdFinEquiv (j, i)) (finProdFinEquiv (r, c)) *
            vecLex X (finProdFinEquiv (r, c)) :=
    Fintype.sum_prod_type _
  rw [hprod]
  simp only [kroneckerLex_apply, Matrix.transpose_apply, vecLex_apply, Matrix.mul_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- **Remark 5 (`\eqref{eq:wemuli}`, algebraic form).** Vectorizing $A X + X A^T$ yields
$(A \oplus A) \mathrm{vec}(X)$. -/
theorem vecLex_lyap_eq_kroneckerSumPower_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (A X : Matrix (Fin n) (Fin n) R) :
    vecLex (A * X + X * Aᵀ) ∘ Fin.cast (sq n) =
      kroneckerSumPower 2 A *ᵥ (vecLex X ∘ Fin.cast (sq n)) := by
  ext q
  obtain ⟨u, rfl⟩ := (indRZero n 2).surjective q
  have hcast : ∀ (M : Matrix (Fin n) (Fin n) R) (w : Fin 2 → Fin n),
      (vecLex M ∘ Fin.cast (sq n)) (indRZero n 2 w) = M (w 1) (w 0) := by
    intro M w
    have hidx : Fin.cast (sq n) (indRZero n 2 w) = finProdFinEquiv (w 0, w 1) := by
      ext
      simp [finProdFinEquiv, indRFun_def, Fin.sum_univ_two, add_comm, mul_comm]
    rw [Function.comp_apply, hidx, vecLex_apply]
  rw [hcast, Matrix.add_apply, Matrix.mulVec_apply, dotProduct, ← (indRZero n 2).sum_comp]
  simp only [Matrix.row_apply, kroneckerSumPower_apply, Fin.sum_univ_two]
  simp_rw [hcast, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  have h0 :
      ∑ v : Fin 2 → Fin n,
          (if ∀ j : Fin 2, j ≠ 0 → u j = v j then A (u 0) (v 0) * X (v 1) (v 0) else 0) =
        (X * Aᵀ) (u 1) (u 0) := by
    rw [← Finset.sum_filter, Matrix.mul_apply]
    symm
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.filter (fun v : Fin 2 → Fin n ↦ ∀ j : Fin 2, j ≠ 0 → u j = v j))
      (fun w _ ↦ ![w, u 1]) ?_ ?_ ?_ ?_
    · intro w _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
      fin_cases j
      · exact False.elim (hj rfl)
      · rfl
    · intro w₁ _ w₂ _ h
      simpa using congr_fun h 0
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2 1 (by decide)
      refine ⟨v 0, Finset.mem_univ _, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [hv']
    · intro w _
      simp [Matrix.transpose_apply, mul_comm]
  have h1 :
      ∑ v : Fin 2 → Fin n,
          (if ∀ j : Fin 2, j ≠ 1 → u j = v j then A (u 1) (v 1) * X (v 1) (v 0) else 0) =
        (A * X) (u 1) (u 0) := by
    rw [← Finset.sum_filter, Matrix.mul_apply]
    symm
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.filter (fun v : Fin 2 → Fin n ↦ ∀ j : Fin 2, j ≠ 1 → u j = v j))
      (fun w _ ↦ ![u 0, w]) ?_ ?_ ?_ ?_
    · intro w _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exact False.elim (hj rfl)
    · intro w₁ _ w₂ _ h
      simpa using congr_fun h 1
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2 0 (by decide)
      refine ⟨v 1, Finset.mem_univ _, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [hv']
    · intro w _
      simp
  rw [h0, h1, add_comm]

private lemma hasDerivAt_mulVec_const {R : Type*} [NontriviallyNormedField R]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) R) {v : R → Fin q → R} {v' : Fin q → R} {t : R}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M *ᵥ v s) (M *ᵥ v') t := by
  refine hasDerivAt_pi.mpr fun r ↦ ?_
  have hentry : (fun s ↦ (M *ᵥ v s) r) = fun s ↦ ∑ c : Fin q, M r c * v s c := by
    funext s; simp [Matrix.mulVec_apply, dotProduct]
  rw [hentry]
  have hterm : ∀ c ∈ (Finset.univ : Finset (Fin q)),
      HasDerivAt (fun s ↦ M r c * v s c) (M r c * v' c) t := fun c _ ↦
    (hasDerivAt_pi.mp hv c).const_mul (M r c)
  simpa [Matrix.mulVec_apply, dotProduct] using HasDerivAt.fun_sum hterm

/-- **Remark 5 (`\eqref{eq:wemuli}`, ODE form).** If `X : ℝ → Matrix (Fin n) (Fin n) ℝ` solves
$\dot{X}(t) = A X(t) + X(t) A^T$ entrywise at `t`, then
$\frac{d}{dt}\mathrm{vec}(X(t)) = (A \oplus A)\mathrm{vec}(X(t))$. -/
theorem hasDerivAt_vecLex_of_lyap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivAt (fun s ↦ X s i j) ((A * X t + X t * Aᵀ) i j) t) :
    HasDerivAt (fun s ↦ vecLex (X s) ∘ Fin.cast (sq n))
      (kroneckerSumPower 2 A *ᵥ (vecLex (X t) ∘ Fin.cast (sq n))) t := by
  rw [← vecLex_lyap_eq_kroneckerSumPower_mulVec A (X t)]
  refine hasDerivAt_pi.mpr fun q ↦ ?_
  let p := finProdFinEquiv.symm (Fin.cast (sq n) q)
  simpa [Function.comp_apply, vecLex_def, Matrix.vec, p] using hX p.2 p.1

/-- **Remark 5 (`\eqref{eq:lyap_ode}`–`\eqref{eq:wemuli}`, L1275–1294).** If
`X : ℝ → Matrix (Fin n) (Fin n) ℝ` is skew-symmetric for all `s` and satisfies
$\dot{X}(t) = A X(t) + X(t) A^T$ entrywise at `t`, then its half-vectorization satisfies
$\frac{d}{dt}\mathrm{vech}(X(t)) = A^{[2]} \mathrm{vech}(X(t))$. -/
theorem hasDerivAt_vechSkew_of_lyap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ} (hskew : ∀ s, X s + (X s)ᵀ = 0) {t : ℝ}
    (hX : ∀ i j, HasDerivAt (fun s ↦ X s i j) ((A * X t + X t * Aᵀ) i j) t) :
    HasDerivAt (fun s ↦ vechSkew (X s)) (additiveCompoundLex 2 A *ᵥ vechSkew (X t)) t := by
  have hfun : (fun s ↦ vechSkew (X s)) =
      fun s ↦ matL n 2 ℝ *ᵥ (vecLex (X s) ∘ Fin.cast (sq n)) :=
    funext fun s ↦ vechSkew_eq_matL_mulVec_vecLex (X s)
  rw [hfun]
  refine (hasDerivAt_mulVec_const (matL n 2 ℝ) (hasDerivAt_vecLex_of_lyap hX)).congr_deriv ?_
  rw [vecLex_eq_matM_mulVec_vechSkew_real (hskew t), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    additiveCompoundLex_two_eq A]

/-- Bundled `HasDerivAt` version of `hasDerivAt_vechSkew_of_lyap` for
`HasDerivAt X (A * X t + X t * Aᵀ) t`. -/
theorem hasDerivAt_vechSkew_of_lyap' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ} (hskew : ∀ s, X s + (X s)ᵀ = 0) {t : ℝ}
    (hX : HasDerivAt X (A * X t + X t * Aᵀ) t) :
    HasDerivAt (fun s ↦ vechSkew (X s)) (additiveCompoundLex 2 A *ᵥ vechSkew (X t)) t :=
  hasDerivAt_vechSkew_of_lyap hskew fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hX i) j

end LyapunovRemark

end Papers.arxiv_2401_02100
