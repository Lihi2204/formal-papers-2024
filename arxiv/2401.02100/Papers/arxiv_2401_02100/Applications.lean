module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir and Michael Margaliot, "Multiplicative and additive compounds via Kronecker products and
Kronecker sums", arXiv:2401.02100, https://arxiv.org/abs/2401.02100. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2401_02100.AdditiveCompound
public import Papers.arxiv_2401_02100.LexIndex
public import Papers.arxiv_2401_02100.TransformMatrices

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Applications of Kronecker Product and Kronecker Sum Compound Formulas

This module formalizes Section 4 (`main.tex`, lines 1298–1600) of
Ofir and Margaliot, deriving explicit entrywise formulas for the $k$-additive compound, the
second multiplicative compound of a sum $A + B$, the vector-insertion matrices $H_{n,k,i}(v)$,
and the factorized decomposition of $(AB)^{[k]}$ and $(AB)^{[2]}$.

## Main declarations

* `Papers.arxiv_2401_02100.additiveCompoundLex_apply_diag_eq`,
  `additiveCompoundLex_apply_single_diff_eq`, `additiveCompoundLex_apply_eq_zero_of_two_diff`,
  `additiveCompoundLex_apply_cases`: explicit entrywise formula for $A^{[k]}$ (`\eqref{eq:zcases}`).
* `Papers.arxiv_2401_02100.compoundLex_two_add`, `compoundLex_two_one_add_smul`,
  `example_seven_one_add_smul`: second multiplicative compound of $A + B$ (`\eqref{eq:aplusb_2}`)
  and its specialization to $I_n + \varepsilon A$.
* `Papers.arxiv_2401_02100.hMat`, `hMat_mul_matM`: vector-insertion matrices $H_{n,k,i}(v)$
  (`\eqref{eq:defHnki}`) and sign-equivariance with $M_{n,k}$ (`\eqref{eq:H_MULT_M}`).
* `Papers.arxiv_2401_02100.additiveCompoundLex_vecMulVec`, `lem_vw_k_add_counterexample`:
  rank-one additive compound formula and counterexample to the transposed LHS in the source.
* `Papers.arxiv_2401_02100.additiveCompoundLex_mul_decomp`,
  `additiveCompoundLex_two_mul_decomp`: factorized decompositions of $(AB)^{[k]}$
  (`\eqref{eq:decomp}`) and $(AB)^{[2]}$.

## Source correspondence

Corresponds to `main.tex` lines 1298–1600:
* Section 4.1 (L1304–1368): entrywise characterization `\eqref{eq:zcases}` of $A^{[k]}$.
* Section 4.2 (L1373–1435): sum identity `\eqref{eq:aplusb_2}` for $(A + B)^{(2)}$ and the
  $I_n + \varepsilon A$ example.
* Section 4.3 (L1438–1596): matrices $H_{n,k,i}(v)$ (`\eqref{eq:defHnki}`), sign identity
  `\eqref{eq:H_MULT_M}`, rank-one formula, general product decomposition `\eqref{eq:decomp}`, and
  its $k = 2$ specialization.

## Formalization Notes

* In `\label{lem:vw_k_add}` (line 1514 of `main.tex`), the left-hand side is printed as
  $(v w^T)^{[k]}$ whereas the right-hand side and the proof (lines 1523–1531) evaluate
  $(w v^T)^{[k]}$. `additiveCompoundLex_vecMulVec` proves the exact identity for
  `Matrix.vecMulVec w v`, and `lem_vw_k_add_counterexample` gives an explicit $n = 3, k = 2$
  witness where $(v w^T)^{[2]} \neq (w v^T)^{[2]}$.
-/

public section

namespace Papers.arxiv_2401_02100

open scoped Matrix Kronecker

/-! ### 1. Private Kronecker-compound projection identities -/

section KroneckerProjection

variable {R : Type*} [CommRing R]

private lemma matL_mul_mul_matM_apply (n k : ℕ)
    (X : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R)
    (r c : Fin (n.choose k)) :
    (matL n k R * X * matM n k R) r c =
      ∑ σ : Equiv.Perm (Fin k),
        ((σ.sign : ℤ) : R) *
          X (indRZero n k ((indQZero n k).symm r))
            (indRZero n k (((indQZero n k).symm c) ∘ σ)) := by
  let α := (indQZero n k).symm r
  let β := (indQZero n k).symm c
  have hLX : ∀ q : Fin (n ^ k), (matL n k R * X) r q = X (indRZero n k α) q := by
    intro q
    rw [Matrix.mul_apply, Finset.sum_eq_single (indRZero n k α)]
    · simp [matL_apply, α]
    · intro q' _ hq'
      simp [matL_apply, α, hq']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [Matrix.mul_apply]
  simp_rw [hLX]
  rw [← (indRZero n k).sum_comp]
  simp_rw [matM_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_eq_single (β ∘ σ)]
  · simp [α, β, mul_comm]
  · intro u _ hu
    exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hu ((indRZero n k).injective heq))
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma matL_mul_kroneckerPowerLex_mul_matM (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    matL n k R * kroneckerPowerLex k A * matM n k R = compoundLex k A := by
  refine Matrix.ext fun r c ↦ ?_
  rw [matL_mul_mul_matM_apply, compoundLex_apply, Matrix.det_apply]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
    (fun σ : Equiv.Perm (Fin k) ↦
      ((σ.sign : ℤ) : R) *
        kroneckerPowerLex k A (indRZero n k ((indQZero n k).symm r))
          (indRZero n k (((indQZero n k).symm c) ∘ σ)))).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, kroneckerPowerLex_apply, Function.comp_apply,
    Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply]
  congr 1
  refine (Equiv.prod_comp σ fun x ↦
    A (((indQZero n k).symm r) x) (((indQZero n k).symm c) (σ⁻¹ x))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

private lemma matL_mul_kroneckerSumPower_mul_matM (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    matL n k R * kroneckerSumPower k A * matM n k R = additiveCompoundLex k A := by
  classical
  refine Matrix.ext fun r c ↦ ?_
  let α := (indQZero n k).symm r
  let β := (indQZero n k).symm c
  rw [matL_mul_mul_matM_apply, additiveCompoundLex_apply_eq_sum_updateCol]
  change (∑ σ : Equiv.Perm (Fin k),
      ((σ.sign : ℤ) : R) *
        kroneckerSumPower k A (indRZero n k α) (indRZero n k ((β : Fin k → Fin n) ∘ σ))) = _
  simp_rw [kroneckerSumPower_apply, Function.comp_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hswap : (∑ x : Fin k, ∑ σ : Equiv.Perm (Fin k),
      if ∀ j : Fin k, j ≠ x → α j = β (σ j) then
        ((σ.sign : ℤ) : R) * A (α x) (β (σ x))
      else 0) =
      ∑ σ : Equiv.Perm (Fin k), ∑ x : Fin k,
        if ∀ j : Fin k, j ≠ x → α j = β (σ⁻¹ j) then
          ((σ.sign : ℤ) : R) * A (α x) (β (σ⁻¹ x))
        else 0 := by
    calc
      (∑ x : Fin k, ∑ σ : Equiv.Perm (Fin k),
          if ∀ j : Fin k, j ≠ x → α j = β (σ j) then
            ((σ.sign : ℤ) : R) * A (α x) (β (σ x))
          else 0)
        = ∑ x : Fin k, ∑ σ : Equiv.Perm (Fin k),
            if ∀ j : Fin k, j ≠ x → α j = β (σ⁻¹ j) then
              ((σ.sign : ℤ) : R) * A (α x) (β (σ⁻¹ x))
            else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
            (fun σ : Equiv.Perm (Fin k) ↦
              if ∀ j : Fin k, j ≠ x → α j = β (σ j) then
                ((σ.sign : ℤ) : R) * A (α x) (β (σ x))
              else 0)).symm.trans ?_
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ x : Fin k,
            if ∀ j : Fin k, j ≠ x → α j = β (σ⁻¹ j) then
              ((σ.sign : ℤ) : R) * A (α x) (β (σ⁻¹ x))
            else 0 := Finset.sum_comm
  rw [hswap]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr (M := R) rfl fun σ _ ↦ ?_
  have hmul_lhs : (∑ x : Fin k,
      if ∀ j : Fin k, j ≠ x → α j = β (σ⁻¹ j) then
        ((σ.sign : ℤ) : R) * A (α x) (β (σ⁻¹ x))
      else 0) =
      ((σ.sign : ℤ) : R) * ∑ x : Fin k,
        if ∀ j : Fin k, j ≠ x → α j = β (σ⁻¹ j) then A (α x) (β (σ⁻¹ x)) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_ite, mul_zero]
  rw [hmul_lhs, ← Finset.mul_sum]
  congr 1
  refine (Equiv.sum_comp σ
    (fun ℓ : Fin k ↦
      (if ∀ j : Fin k, j ≠ ℓ → α j = β (σ⁻¹ j) then
        A (α ℓ) (β (σ⁻¹ ℓ))
      else 0 : R))).symm.trans ?_
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hiff : (∀ j : Fin k, j ≠ σ ℓ → α j = β (σ⁻¹ j)) ↔
      (∀ i : Fin k, i ≠ ℓ → α (σ i) = β i) := by
    constructor
    · intro h i hi
      have h1 := h (σ i) (fun heq ↦ hi (σ.injective heq))
      simpa using h1
    · intro h j hj
      have hi : σ⁻¹ j ≠ ℓ := fun heq ↦ hj (by rw [← heq]; simp [Equiv.Perm.inv_def])
      have h1 := h (σ⁻¹ j) hi
      simpa using h1
  by_cases hcond : ∀ i : Fin k, i ≠ ℓ → α (σ i) = β i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hcond) h)]
    have hss : σ⁻¹ (σ ℓ) = ℓ := by simp [Equiv.Perm.inv_def]
    rw [hss]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), Matrix.updateCol_self]
    have hrest : ∏ i ∈ Finset.univ.erase ℓ,
        (((1 : Matrix (Fin n) (Fin n) R).submatrix α β).updateCol ℓ
          (fun i ↦ A (α i) (β ℓ))) (σ i) i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi_ne : i ≠ ℓ := (Finset.mem_erase.mp hi).1
      rw [Matrix.updateCol_ne hi_ne, Matrix.submatrix_apply, Matrix.one_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (hcond i hi_ne) h)]
    rw [hrest, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hcond)]
    push Not at hcond
    obtain ⟨i₀, hi₀_ne, hi₀⟩ := hcond
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Matrix.updateCol_ne hi₀_ne, Matrix.submatrix_apply, Matrix.one_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀)]

private lemma additiveCompoundLex_apply_eq_sum_perm (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose k)) :
    additiveCompoundLex k A r c =
      ∑ ℓ : Fin k, ∑ σ : Equiv.Perm (Fin k),
        if ∀ j : Fin k, j ≠ ℓ → (indQZero n k).symm r j = (indQZero n k).symm c (σ j) then
          ((σ.sign : ℤ) : R) * A ((indQZero n k).symm r ℓ) ((indQZero n k).symm c (σ ℓ))
        else 0 := by
  rw [← matL_mul_kroneckerSumPower_mul_matM, matL_mul_mul_matM_apply]
  simp_rw [kroneckerSumPower_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rfl

private lemma sum_kroneckerSum_perm_eq_zero_of_not_injective (k n : ℕ)
    {u : Fin k → Fin n} (hu : ¬ Function.Injective u)
    (β : Fin k ↪o Fin n) (A : Matrix (Fin n) (Fin n) R) :
    ∑ ℓ : Fin k, ∑ σ : Equiv.Perm (Fin k),
      (if ∀ j : Fin k, j ≠ ℓ → u j = β (σ j) then
        ((σ.sign : ℤ) : R) * A (u ℓ) (β (σ ℓ))
      else 0) = 0 := by
  classical
  have hex : ∃ a b : Fin k, a ≠ b ∧ u a = u b := by
    by_contra h
    push Not at h
    exact hu fun a b hab ↦ by_contra fun hne ↦ h a b hne hab
  obtain ⟨a, b, hab, huab⟩ := hex
  let τ : Equiv.Perm (Fin k) := Equiv.swap a b
  have huτ : ∀ i : Fin k, u (τ i) = u i := by
    intro i
    dsimp only [τ]
    by_cases hia : i = a
    · subst hia; simp [huab]
    · by_cases hib : i = b
      · subst hib; simp [huab]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
  have hτ_sign : (τ.sign : ℤ) = -1 := by
    simp [τ, Equiv.Perm.sign_swap hab]
  rw [← Fintype.sum_prod_type']
  let g : Fin k × Equiv.Perm (Fin k) → R := fun p ↦
    if ∀ j : Fin k, j ≠ p.1 → u j = β (p.2 j) then
      ((p.2.sign : ℤ) : R) * A (u p.1) (β (p.2 p.1))
    else 0
  change ∑ p : Fin k × Equiv.Perm (Fin k), g p = 0
  refine Finset.sum_involution (fun p _ ↦ (τ p.1, p.2 * τ)) ?_ ?_ ?_ ?_
  · intro p _
    dsimp only [g]
    have hiff : (∀ j : Fin k, j ≠ τ p.1 → u j = β ((p.2 * τ) j)) ↔
        (∀ i : Fin k, i ≠ p.1 → u i = β (p.2 i)) := by
      constructor
      · intro h i hi
        have h1 := h (τ i) (fun heq ↦ hi (τ.injective heq))
        simpa [huτ, τ] using h1
      · intro h j hj
        have hi : τ j ≠ p.1 := fun heq ↦ hj (by rw [← heq, Equiv.swap_apply_self])
        have h1 := h (τ j) hi
        simpa [huτ, τ] using h1
    by_cases hp : ∀ i : Fin k, i ≠ p.1 → u i = β (p.2 i)
    · have hp' : ∀ j : Fin k, j ≠ τ p.1 → u j = β ((p.2 * τ) j) := hiff.mpr hp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      simp only [Equiv.Perm.mul_apply, huτ, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul,
        hτ_sign, Int.cast_neg, Int.cast_one]
      have hττ : τ (τ p.1) = p.1 := Equiv.swap_apply_self a b p.1
      rw [hττ]
      ring
    · have hp' : ¬ (∀ j : Fin k, j ≠ τ p.1 → u j = β ((p.2 * τ) j)) := fun h ↦ hp (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp), add_zero]
  · intro p _ _ hfix
    have h2 : p.2 * τ = p.2 := congrArg Prod.snd hfix
    have hτ1 : τ = 1 := mul_left_cancel (a := p.2) (by simpa using h2)
    exact hab (by simpa [τ] using (Equiv.congr_fun hτ1 a).symm)
  · intro p _
    exact Finset.mem_univ _
  · intro p _
    ext
    · simp [τ]
    · simp [τ, mul_assoc]

private lemma exists_orderEmb_perm_of_injective {k n : ℕ} {u : Fin k → Fin n}
    (hu : Function.Injective u) :
    ∃ (α : Fin k ↪o Fin n) (τ : Equiv.Perm (Fin k)), u = (α : Fin k → Fin n) ∘ τ := by
  classical
  have hcard : (Finset.univ.image u).card = k := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_fin]
  let s : Set.powersetCard (Fin n) k := ⟨Finset.univ.image u, Set.powersetCard.mem_iff.mpr hcard⟩
  let α : Fin k ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
  have himg : Finset.univ.image (α : Fin k → Fin n) = Finset.univ.image u := by
    have hs : Set.powersetCard.ofFinEmbEquiv α = s :=
      Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s
    ext x
    have hx : x ∈ Set.powersetCard.ofFinEmbEquiv α ↔ x ∈ s := by rw [hs]
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range] at hx
    simpa [s, Finset.mem_image] using hx
  have hex_bij : ∀ i : Fin k, ∃! j : Fin k, α j = u i := by
    intro i
    have hmem : u i ∈ Finset.univ.image (α : Fin k → Fin n) := by
      rw [himg]
      exact Finset.mem_image_of_mem u (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, hj, fun j' hj' ↦ α.injective (hj'.trans hj.symm)⟩
  let f : Fin k → Fin k := fun i ↦ Classical.choose (hex_bij i)
  have hf_spec : ∀ i : Fin k, α (f i) = u i := fun i ↦ (Classical.choose_spec (hex_bij i)).1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    exact hu ((hf_spec i₁).symm.trans (congrArg α h |>.trans (hf_spec i₂)))
  let τ : Equiv.Perm (Fin k) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨α, τ, funext fun i ↦ (hf_spec i).symm⟩

private lemma kroneckerSumPower_mul_matM (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower k A * matM n k R = matM n k R * additiveCompoundLex k A := by
  refine Matrix.ext fun q c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective q
  let β := (indQZero n k).symm c
  have hlhs : (kroneckerSumPower k A * matM n k R) (indRZero n k u) c =
      ∑ ℓ : Fin k, ∑ σ : Equiv.Perm (Fin k),
        if ∀ j : Fin k, j ≠ ℓ → u j = β (σ j) then
          ((σ.sign : ℤ) : R) * A (u ℓ) (β (σ ℓ))
        else 0 := by
    rw [Matrix.mul_apply, ← (indRZero n k).sum_comp]
    simp_rw [kroneckerSumPower_apply, matM_apply, Finset.sum_mul, Finset.mul_sum, ite_mul,
      zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [(indRZero n k).injective.eq_iff, β]
    rw [Finset.sum_eq_single ((indQZero n k).symm c ∘ σ)]
    · simp only [↓reduceIte, Function.comp_apply, mul_comm]
    · intro v _ hv
      simp [hv]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hlhs]
  by_cases hu : Function.Injective u
  · obtain ⟨α, τ, rfl⟩ := exists_orderEmb_perm_of_injective hu
    have hrhs : (matM n k R * additiveCompoundLex k A) (indRZero n k ((α : Fin k → Fin n) ∘ τ)) c =
        ((τ.sign : ℤ) : R) * additiveCompoundLex k A (indQZero n k α) c := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (indQZero n k α)]
      · rw [matM_apply_comp_perm]
      · intro c' _ hc'
        have hzero : matM n k R (indRZero n k ((α : Fin k → Fin n) ∘ τ)) c' = 0 := by
          rw [matM_apply]
          refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
          have hfun : (α : Fin k → Fin n) ∘ τ = ((indQZero n k).symm c' : Fin k → Fin n) ∘ σ :=
            (indRZero n k).injective heq
          have himg : Finset.univ.image (α : Fin k → Fin n) =
              Finset.univ.image ((indQZero n k).symm c' : Fin k → Fin n) := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              refine ⟨σ (τ⁻¹ i), ?_⟩
              have h1 := congr_fun hfun (τ⁻¹ i)
              simpa using h1.symm
            · rintro ⟨i, rfl⟩
              refine ⟨τ (σ⁻¹ i), ?_⟩
              have h1 := congr_fun hfun (σ⁻¹ i)
              simpa using h1
          have hα_eq : α = (indQZero n k).symm c' := by
            apply Set.powersetCard.ofFinEmbEquiv.injective
            ext x
            change x ∈ Set.powersetCard.ofFinEmbEquiv α ↔
              x ∈ Set.powersetCard.ofFinEmbEquiv ((indQZero n k).symm c')
            rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
              Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
            simpa [Finset.mem_image] using Finset.ext_iff.mp himg x
          exact hc' ((indQZero n k).symm_apply_eq.mp hα_eq.symm)
        rw [hzero, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hrhs, additiveCompoundLex_apply_eq_sum_perm, (indQZero n k).symm_apply_apply,
      Finset.mul_sum]
    rw [← τ.symm.sum_comp]
    let rMul : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
      { toFun := (· * τ)
        invFun := (· * τ⁻¹)
        left_inv := fun x ↦ mul_inv_cancel_right x τ
        right_inv := fun x ↦ inv_mul_cancel_right x τ }
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp rMul (fun σ : Equiv.Perm (Fin k) ↦
      if ∀ j : Fin k, j ≠ τ.symm ℓ → ((α : Fin k → Fin n) ∘ τ) j = β (σ j) then
        ((σ.sign : ℤ) : R) * A (((α : Fin k → Fin n) ∘ τ) (τ.symm ℓ)) (β (σ (τ.symm ℓ)))
      else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (if ∀ j : Fin k, j ≠ τ.symm ℓ → ((α : Fin k → Fin n) ∘ τ) j = β ((σ * τ) j) then
      (((σ * τ).sign : ℤ) : R) *
        A (((α : Fin k → Fin n) ∘ τ) (τ.symm ℓ)) (β ((σ * τ) (τ.symm ℓ)))
    else 0) = _
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have hcond : (∀ j : Fin k, j ≠ τ.symm ℓ → α (τ j) = β (σ (τ j))) ↔
        (∀ i : Fin k, i ≠ ℓ → α i = β (σ i)) := by
      constructor
      · intro h i hi
        have hj : τ.symm i ≠ τ.symm ℓ := fun heq ↦ hi (τ.symm.injective heq)
        simpa using h (τ.symm i) hj
      · intro h j hj
        have hi : τ j ≠ ℓ := fun heq ↦ hj (by rw [← heq, Equiv.symm_apply_apply])
        exact h (τ j) hi
    by_cases h : ∀ i : Fin k, i ≠ ℓ → α i = β (σ i)
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (hcond.mpr h) h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      ring
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd (hcond.mp h') h),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), mul_zero]
  · rw [sum_kroneckerSum_perm_eq_zero_of_not_injective k n hu]
    symm
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    rw [matM_apply_of_not_injective n k R hu c', zero_mul]

end KroneckerProjection

/-! ### 2. Entrywise characterization of $A^{[k]}$ (Section 4.1, Lemma 3) -/

section AdditiveCompoundEntries

variable {R : Type*} [CommRing R]

/-- **Section 4.1, Lemma 3 (`\eqref{eq:zcases}`, diagonal case).** When `r = c` with
`α := (indQZero n k).symm r`, the diagonal entry `(A^{[k]})_{r,r}` equals
`∑ p : Fin k, A (α p) (α p)`. -/
theorem additiveCompoundLex_apply_diag_eq {k n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (r : Fin (n.choose k)) :
    let α := (indQZero n k).symm r
    additiveCompoundLex k A r r = ∑ p : Fin k, A (α p) (α p) := by
  intro α
  rw [additiveCompoundLex_apply_eq_sum_perm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp [α]
  · intro σ _ hσ
    refine ite_eq_right_iff.mpr fun hcond ↦ False.elim (hσ (Equiv.ext fun i ↦ ?_))
    by_cases hiℓ : i = ℓ
    · subst hiℓ
      have hsub : Finset.univ.erase i ⊆ Finset.image σ (Finset.univ.erase i) := by
        intro x hx
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        have heq : α x = α (σ x) := hcond x hxi
        have hσx : σ x = x := α.injective heq.symm
        exact Finset.mem_image.mpr ⟨x, hx, hσx⟩
      have hcard : (Finset.image σ (Finset.univ.erase i)).card ≤ (Finset.univ.erase i).card :=
        Finset.card_image_le
      have himg := Finset.eq_of_subset_of_card_le hsub hcard
      by_contra hne
      have hmem : σ i ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [himg] at hmem
      obtain ⟨y, hy, hyσ⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_erase.mp hy).1 (σ.injective hyσ)
    · exact α.injective (hcond i hiℓ).symm
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ 1))

private lemma orderIso_subtype_ne_apply {k : ℕ} (ℓ m : Fin (k + 1))
    (e : {i : Fin (k + 1) // i ≠ ℓ} ≃o {j : Fin (k + 1) // j ≠ m}) (j : Fin k) :
    (e ⟨ℓ.succAbove j, ℓ.succAbove_ne j⟩).1 = m.succAbove j := by
  let f₁ : Fin k ↪o {i : Fin (k + 1) // i ≠ ℓ} :=
    ⟨⟨fun a ↦ ⟨ℓ.succAbove a, ℓ.succAbove_ne a⟩,
      fun a b h ↦ ℓ.succAbove_right_injective (congrArg Subtype.val h)⟩,
      fun {a b} ↦ ℓ.succAbove_le_succAbove_iff⟩
  let f₂ : Fin k ↪o {j : Fin (k + 1) // j ≠ m} :=
    ⟨⟨fun a ↦ ⟨m.succAbove a, m.succAbove_ne a⟩,
      fun a b h ↦ m.succAbove_right_injective (congrArg Subtype.val h)⟩,
      fun {a b} ↦ m.succAbove_le_succAbove_iff⟩
  have hbij₁ : Function.Bijective f₁ := by
    refine (Fintype.bijective_iff_injective_and_card f₁).mpr ⟨f₁.injective, ?_⟩
    simp [Fintype.card_subtype_compl]
  have hbij₂ : Function.Bijective f₂ := by
    refine (Fintype.bijective_iff_injective_and_card f₂).mpr ⟨f₂.injective, ?_⟩
    simp [Fintype.card_subtype_compl]
  let iso₁ : Fin k ≃o {i : Fin (k + 1) // i ≠ ℓ} := RelIso.ofSurjective f₁ hbij₁.2
  let iso₂ : Fin k ≃o {j : Fin (k + 1) // j ≠ m} := RelIso.ofSurjective f₂ hbij₂.2
  let g : Fin k ≃o Fin k := iso₁.trans (e.trans iso₂.symm)
  have hsub : Subsingleton (Fin k ↪o Fin k) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_congr (indQZero k k),
      Fintype.card_fin, Nat.choose_self]
  have hg : g.toOrderEmbedding = OrderEmbedding.id (Fin k) := Subsingleton.elim _ _
  have hgj : g j = j := congr_fun (congr_arg DFunLike.coe hg) j
  have h1 : iso₂ (g j) = e (iso₁ j) := by
    simp [g]
  rw [hgj] at h1
  exact congrArg Subtype.val h1.symm

/-- **Section 4.1, Lemma 3 (`\eqref{eq:zcases}`, single-mismatch case).** If
`α := (indQZero n k).symm r` and `β := (indQZero n k).symm c` agree at `k - 1` positions via an
order isomorphism `e : {i : Fin k // i ≠ ℓ} ≃o {j : Fin k // j ≠ m}` and differ at `α ℓ ≠ β m`,
then `(A^{[k]})_{r,c} = (-1)^{ℓ + m} A_{α ℓ, β m}`. -/
theorem additiveCompoundLex_apply_single_diff_eq {k n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (r c : Fin (n.choose k)) (ℓ m : Fin k)
    (e : {i : Fin k // i ≠ ℓ} ≃o {j : Fin k // j ≠ m})
    (hne : (indQZero n k).symm r ℓ ≠ (indQZero n k).symm c m)
    (hagree : ∀ x : {i : Fin k // i ≠ ℓ},
      (indQZero n k).symm r x.1 = (indQZero n k).symm c (e x).1) :
    let α := (indQZero n k).symm r
    let β := (indQZero n k).symm c
    additiveCompoundLex k A r c = ((-1 : R) ^ ((ℓ : ℕ) + (m : ℕ))) * A (α ℓ) (β m) := by
  intro α β
  rcases k with _ | k'
  · exact Fin.elim0 ℓ
  · let σ₀ : Equiv.Perm (Fin (k' + 1)) := m.cycleRange.symm * ℓ.cycleRange
    have hσ₀_self : σ₀ ℓ = m := by
      simp [σ₀, Fin.cycleRange_self, Fin.cycleRange_symm_zero]
    have hσ₀_succAbove : ∀ j : Fin k', σ₀ (ℓ.succAbove j) = m.succAbove j := by
      intro j
      simp [σ₀, Fin.cycleRange_succAbove, Fin.cycleRange_symm_succ]
    have hσ₀_ne : ∀ (i : Fin (k' + 1)) (hi : i ≠ ℓ), σ₀ i = (e ⟨i, hi⟩).1 := by
      intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hσ₀_succAbove, orderIso_subtype_ne_apply]
    have hσ₀_sign : ((σ₀.sign : ℤ) : R) = (-1 : R) ^ ((ℓ : ℕ) + (m : ℕ)) := by
      simp only [σ₀, Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
      push_cast
      rw [← pow_add, add_comm]
    rw [additiveCompoundLex_apply_eq_sum_perm, Finset.sum_eq_single ℓ]
    · rw [Finset.sum_eq_single σ₀]
      · have hcond : ∀ j : Fin (k' + 1), j ≠ ℓ → α j = β (σ₀ j) := by
          intro j hj
          rw [hσ₀_ne j hj]
          exact hagree ⟨j, hj⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hσ₀_self, hσ₀_sign]
      · intro σ _ hσ
        refine ite_eq_right_iff.mpr fun hcond ↦ False.elim (hσ (Equiv.ext fun i ↦ ?_))
        have hne_all : ∀ x : Fin (k' + 1), x ≠ ℓ → σ x = σ₀ x := by
          intro x hx
          have heq : β (σ x) = β (σ₀ x) := (hcond x hx).symm.trans (by
            rw [hσ₀_ne x hx]; exact hagree ⟨x, hx⟩)
          exact β.injective heq
        by_cases hiℓ : i = ℓ
        · subst hiℓ
          obtain ⟨y, hy⟩ := σ.surjective (σ₀ i)
          have hyi : y = i := by
            by_contra hy_ne
            have h1 := hne_all y hy_ne
            rw [hy] at h1
            exact hy_ne (σ₀.injective h1.symm)
          rw [hyi] at hy
          exact hy
        · exact hne_all i hiℓ
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ σ₀))
    · intro ℓ' _ hℓ'
      refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun hcond ↦ False.elim ?_
      have h1 : α ℓ = β (σ ℓ) := hcond ℓ hℓ'.symm
      have hσℓ_ne : σ ℓ ≠ m := fun hm ↦ hne (h1.trans (congrArg β hm))
      let y : {j : Fin (k' + 1) // j ≠ m} := ⟨σ ℓ, hσℓ_ne⟩
      have h2 : α (e.symm y).1 = β (σ ℓ) := by
        simpa [y] using hagree (e.symm y)
      have hℓ_eq : ℓ = (e.symm y).1 := α.injective (h1.trans h2.symm)
      exact (e.symm y).2 hℓ_eq.symm
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ ℓ))

/-- **Section 4.1, Lemma 3 (`\eqref{eq:zcases}`, zero case).** If the image sets of
`α := (indQZero n k).symm r` and `β := (indQZero n k).symm c` differ in at least two elements,
then `(A^{[k]})_{r,c} = 0`. -/
theorem additiveCompoundLex_apply_eq_zero_of_two_diff {k n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (r c : Fin (n.choose k))
    (hdiff : 2 ≤ (Finset.univ.image ((indQZero n k).symm r : Fin k → Fin n) \
      Finset.univ.image ((indQZero n k).symm c : Fin k → Fin n)).card) :
    additiveCompoundLex k A r c = 0 := by
  classical
  let α := (indQZero n k).symm r
  let β := (indQZero n k).symm c
  rw [additiveCompoundLex_apply_eq_sum_perm]
  refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
  refine ite_eq_right_iff.mpr fun hcond ↦ False.elim ?_
  have hsub : Finset.univ.image (α : Fin k → Fin n) \
      Finset.univ.image (β : Fin k → Fin n) ⊆ {α ℓ} := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_image] at hx
    obtain ⟨⟨j, _, rfl⟩, hxβ⟩ := hx
    rw [Finset.mem_singleton]
    by_cases hjℓ : j = ℓ
    · rw [hjℓ]
    · exfalso
      rw [hcond j hjℓ] at hxβ
      exact hxβ (Finset.mem_image.mpr ⟨σ j, Finset.mem_univ _, rfl⟩)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hle
  dsimp only [α, β] at hle
  omega

/-- **Section 4.1, Lemma 3 (`\eqref{eq:zcases}`).** Complete three-branch characterization of
every entry `(A^{[k]})_{r,c}` in terms of `α := (indQZero n k).symm r` and
`β := (indQZero n k).symm c`. -/
theorem additiveCompoundLex_apply_cases {k n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (r c : Fin (n.choose k)) :
    let α := (indQZero n k).symm r
    let β := (indQZero n k).symm c
    (r = c ∧ additiveCompoundLex k A r c = ∑ p : Fin k, A (α p) (α p)) ∨
    (∃ (ℓ m : Fin k) (e : {i : Fin k // i ≠ ℓ} ≃o {j : Fin k // j ≠ m}),
      α ℓ ≠ β m ∧ (∀ x, α x.1 = β (e x).1) ∧
        additiveCompoundLex k A r c =
          ((-1 : R) ^ ((ℓ : ℕ) + (m : ℕ))) * A (α ℓ) (β m)) ∨
    (2 ≤ (Finset.univ.image (α : Fin k → Fin n) \
          Finset.univ.image (β : Fin k → Fin n)).card ∧
      additiveCompoundLex k A r c = 0) := by
  classical
  intro α β
  let Sα := Finset.univ.image (α : Fin k → Fin n)
  let Sβ := Finset.univ.image (β : Fin k → Fin n)
  have hcardα : Sα.card = k := by
    rw [Finset.card_image_of_injective _ α.injective, Finset.card_fin]
  have hcardβ : Sβ.card = k := by
    rw [Finset.card_image_of_injective _ β.injective, Finset.card_fin]
  rcases Nat.lt_trichotomy (Sα \ Sβ).card 1 with h0 | h1 | h2
  · have hzero : (Sα \ Sβ).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hzero
    have himg : Sα = Sβ := Finset.eq_of_subset_of_card_le hzero (by omega)
    have hαβ : α = β := by
      apply Set.powersetCard.ofFinEmbEquiv.injective
      ext x
      change x ∈ Set.powersetCard.ofFinEmbEquiv α ↔ x ∈ Set.powersetCard.ofFinEmbEquiv β
      rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
        Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
      simpa [Sα, Sβ, Finset.mem_image] using Finset.ext_iff.mp himg x
    have hrc : r = c := (indQZero n k).symm.injective hαβ
    subst hrc
    exact Or.inl ⟨rfl, additiveCompoundLex_apply_diag_eq A r⟩
  · right; left
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hx_mem : x ∈ Sα \ Sβ := by rw [hx]; exact Finset.mem_singleton_self x
    rw [Finset.mem_sdiff, Finset.mem_image] at hx_mem
    obtain ⟨⟨ℓ, _, rfl⟩, hxβ⟩ := hx_mem
    have hcard_symm : (Sβ \ Sα).card = 1 := by
      have h1' := Finset.card_sdiff_add_card_inter Sα Sβ
      have h2' := Finset.card_sdiff_add_card_inter Sβ Sα
      rw [Finset.inter_comm] at h2'
      omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard_symm
    have hy_mem : y ∈ Sβ \ Sα := by rw [hy]; exact Finset.mem_singleton_self y
    rw [Finset.mem_sdiff, Finset.mem_image] at hy_mem
    obtain ⟨⟨m, _, rfl⟩, hyα⟩ := hy_mem
    have hne : α ℓ ≠ β m := fun heq ↦ hxβ (heq ▸ Finset.mem_image_of_mem β (Finset.mem_univ m))
    have herase_eq : Sα.erase (α ℓ) = Sβ.erase (β m) := by
      ext z
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hzℓ, hzα⟩
        have hz_not_sdiff : z ∉ Sα \ Sβ := by rw [hx, Finset.mem_singleton]; exact hzℓ
        have hzβ : z ∈ Sβ := by
          by_contra hzβ
          exact hz_not_sdiff (Finset.mem_sdiff.mpr ⟨hzα, hzβ⟩)
        exact ⟨fun hzm ↦ hyα (hzm ▸ hzα), hzβ⟩
      · rintro ⟨hzm, hzβ⟩
        have hz_not_sdiff : z ∉ Sβ \ Sα := by rw [hy, Finset.mem_singleton]; exact hzm
        have hzα : z ∈ Sα := by
          by_contra hzα
          exact hz_not_sdiff (Finset.mem_sdiff.mpr ⟨hzβ, hzα⟩)
        exact ⟨fun hzℓ ↦ hxβ (hzℓ ▸ hzβ), hzα⟩
    have hex_match : ∀ i : Fin k, i ≠ ℓ → ∃! j : Fin k, j ≠ m ∧ α i = β j := by
      intro i hi
      have hmem : α i ∈ Sβ.erase (β m) := by
        rw [← herase_eq]
        exact Finset.mem_erase.mpr ⟨fun h ↦ hi (α.injective h),
          Finset.mem_image_of_mem α (Finset.mem_univ i)⟩
      rw [Finset.mem_erase, Finset.mem_image] at hmem
      obtain ⟨hβ_ne, j, _, hj⟩ := hmem
      exact ⟨j, ⟨fun hjm ↦ hβ_ne (hj.symm.trans (congrArg β hjm)), hj.symm⟩,
        fun j' ⟨_, hj'⟩ ↦ β.injective (hj'.symm.trans hj.symm)⟩
    let toFun : {i : Fin k // i ≠ ℓ} → {j : Fin k // j ≠ m} := fun x ↦
      ⟨Classical.choose (hex_match x.1 x.2), (Classical.choose_spec (hex_match x.1 x.2)).1.1⟩
    have htoFun_spec : ∀ x : {i : Fin k // i ≠ ℓ}, α x.1 = β (toFun x).1 :=
      fun x ↦ (Classical.choose_spec (hex_match x.1 x.2)).1.2
    have htoFun_inj : Function.Injective toFun := by
      intro x₁ x₂ h
      apply Subtype.ext
      exact α.injective ((htoFun_spec x₁).trans (congrArg (fun z ↦ β z.1) h |>.trans
        (htoFun_spec x₂).symm))
    have htoFun_bij : Function.Bijective toFun := by
      refine (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨htoFun_inj, ?_⟩
      simp [Fintype.card_subtype_compl]
    let e_rel : {i : Fin k // i ≠ ℓ} ≃o {j : Fin k // j ≠ m} :=
      RelIso.ofSurjective
        ⟨⟨toFun, htoFun_inj⟩, fun {x₁ x₂} ↦ by
          change (toFun x₁).1 ≤ (toFun x₂).1 ↔ x₁.1 ≤ x₂.1
          rw [← β.le_iff_le, ← htoFun_spec x₁, ← htoFun_spec x₂, α.le_iff_le]⟩
        htoFun_bij.2
    refine ⟨ℓ, m, e_rel, hne, fun x ↦ htoFun_spec x,
      additiveCompoundLex_apply_single_diff_eq A r c ℓ m e_rel hne (fun x ↦ htoFun_spec x)⟩
  · right; right
    exact ⟨h2, additiveCompoundLex_apply_eq_zero_of_two_diff A r c h2⟩

end AdditiveCompoundEntries

/-! ### 3. Second multiplicative compound of a sum (Section 4.2, Theorem 6 & Example 7) -/

section CompoundTwoAdd

variable {R : Type*} [CommRing R]

private lemma kroneckerPowerLex_two_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    kroneckerPowerLex 2 (A + B) =
      kroneckerPowerLex 2 A + kroneckerPowerLex 2 B +
        kroneckerSumPower 2 A * kroneckerSumPower 2 B - kroneckerSumPower 2 (A * B) := by
  refine Matrix.ext fun q₁ q₂ ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n 2).surjective q₁
  obtain ⟨v, rfl⟩ := (indRZero n 2).surjective q₂
  simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerPowerLex_apply, Fin.prod_univ_two,
    kroneckerSumPower_apply, Fin.sum_univ_two, Fin.isValue]
  have hmul : (kroneckerSumPower 2 A * kroneckerSumPower 2 B) (indRZero n 2 u) (indRZero n 2 v) =
      (if u 1 = v 1 then (A * B) (u 0) (v 0) else 0) +
        (if u 0 = v 0 then (A * B) (u 1) (v 1) else 0) +
        A (u 0) (v 0) * B (u 1) (v 1) + B (u 0) (v 0) * A (u 1) (v 1) := by
    rw [Matrix.mul_apply, ← (indRZero n 2).sum_comp]
    simp_rw [kroneckerSumPower_apply, Fin.sum_univ_two]
    have hsplit : ∀ w : Fin 2 → Fin n,
        ((if ∀ j : Fin 2, j ≠ 0 → u j = w j then A (u 0) (w 0) else 0) +
          if ∀ j : Fin 2, j ≠ 1 → u j = w j then A (u 1) (w 1) else 0) *
        ((if ∀ j : Fin 2, j ≠ 0 → w j = v j then B (w 0) (v 0) else 0) +
          if ∀ j : Fin 2, j ≠ 1 → w j = v j then B (w 1) (v 1) else 0) =
        (if u 1 = w 1 ∧ w 1 = v 1 then A (u 0) (w 0) * B (w 0) (v 0) else 0) +
        (if u 0 = w 0 ∧ w 0 = v 0 then A (u 1) (w 1) * B (w 1) (v 1) else 0) +
        (if w = ![v 0, u 1] then A (u 0) (v 0) * B (u 1) (v 1) else 0) +
        (if w = ![u 0, v 1] then B (u 0) (v 0) * A (u 1) (v 1) else 0) := by
      intro w
      have h0 : (∀ j : Fin 2, j ≠ 0 → u j = w j) ↔ u 1 = w 1 := by
        constructor
        · intro h; exact h 1 (by decide)
        · intro h j hj; fin_cases j <;> simp_all
      have h1 : (∀ j : Fin 2, j ≠ 1 → u j = w j) ↔ u 0 = w 0 := by
        constructor
        · intro h; exact h 0 (by decide)
        · intro h j hj; fin_cases j <;> simp_all
      have h0' : (∀ j : Fin 2, j ≠ 0 → w j = v j) ↔ w 1 = v 1 := by
        constructor
        · intro h; exact h 1 (by decide)
        · intro h j hj; fin_cases j <;> simp_all
      have h1' : (∀ j : Fin 2, j ≠ 1 → w j = v j) ↔ w 0 = v 0 := by
        constructor
        · intro h; exact h 0 (by decide)
        · intro h j hj; fin_cases j <;> simp_all
      have hw_vu : w = ![v 0, u 1] ↔ u 1 = w 1 ∧ w 0 = v 0 := by
        constructor
        · rintro rfl
          exact ⟨rfl, rfl⟩
        · rintro ⟨h1w, h0w⟩
          ext i
          fin_cases i <;> simp [h0w, h1w.symm]
      have hw_uv : w = ![u 0, v 1] ↔ u 0 = w 0 ∧ w 1 = v 1 := by
        constructor
        · rintro rfl
          exact ⟨rfl, rfl⟩
        · rintro ⟨h0w, h1w⟩
          ext i
          fin_cases i <;> simp [h0w, h1w.symm]
      simp only [h0, h1, h0', h1']
      rw [add_mul, mul_add, mul_add]
      have ht1 : (if u 1 = w 1 then A (u 0) (w 0) else 0) *
          (if w 1 = v 1 then B (w 0) (v 0) else 0) =
          if u 1 = w 1 ∧ w 1 = v 1 then A (u 0) (w 0) * B (w 0) (v 0) else 0 := by
        split_ifs <;> simp_all
      have ht2 : (if u 0 = w 0 then A (u 1) (w 1) else 0) *
          (if w 0 = v 0 then B (w 1) (v 1) else 0) =
          if u 0 = w 0 ∧ w 0 = v 0 then A (u 1) (w 1) * B (w 1) (v 1) else 0 := by
        split_ifs <;> simp_all
      have ht3 : (if u 1 = w 1 then A (u 0) (w 0) else 0) *
          (if w 0 = v 0 then B (w 1) (v 1) else 0) =
          if w = ![v 0, u 1] then A (u 0) (v 0) * B (u 1) (v 1) else 0 := by
        by_cases h1w : u 1 = w 1
        · by_cases h0w : w 0 = v 0
          · have hw : w = ![v 0, u 1] := hw_vu.mpr ⟨h1w, h0w⟩
            subst hw
            simp
          · have hw : w ≠ ![v 0, u 1] := fun h ↦ h0w (hw_vu.mp h).2
            simp [h0w, hw]
        · have hw : w ≠ ![v 0, u 1] := fun h ↦ h1w (hw_vu.mp h).1
          simp [h1w, hw]
      have ht4 : (if u 0 = w 0 then A (u 1) (w 1) else 0) *
          (if w 1 = v 1 then B (w 0) (v 0) else 0) =
          if w = ![u 0, v 1] then B (u 0) (v 0) * A (u 1) (v 1) else 0 := by
        by_cases h0w : u 0 = w 0
        · by_cases h1w : w 1 = v 1
          · have hw : w = ![u 0, v 1] := hw_uv.mpr ⟨h0w, h1w⟩
            subst hw
            simp [mul_comm]
          · have hw : w ≠ ![u 0, v 1] := fun h ↦ h1w (hw_uv.mp h).2
            simp [h1w, hw]
        · have hw : w ≠ ![u 0, v 1] := fun h ↦ h0w (hw_uv.mp h).1
          simp [h0w, hw]
      rw [ht1, ht2, ht3, ht4]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ w : Fin 2 → Fin n,
        if u 1 = w 1 ∧ w 1 = v 1 then A (u 0) (w 0) * B (w 0) (v 0) else 0) =
        if u 1 = v 1 then (A * B) (u 0) (v 0) else 0 := by
      let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
        { toFun := fun p ↦ ![p.1, p.2]
          invFun := fun w ↦ (w 0, w 1)
          left_inv := fun p ↦ by ext <;> rfl
          right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      by_cases huv1 : u 1 = v 1
      · rw [huv1]
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single (v 1)]
        · simp
        · intro y _ hy
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hy h.1.symm)
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv1)]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        have hnot : ¬ (u 1 = y ∧ y = v 1) := fun ⟨h1, h2⟩ ↦ huv1 (h1.trans h2)
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
    have hs2 : (∑ w : Fin 2 → Fin n,
        if u 0 = w 0 ∧ w 0 = v 0 then A (u 1) (w 1) * B (w 1) (v 1) else 0) =
        if u 0 = v 0 then (A * B) (u 1) (v 1) else 0 := by
      let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
        { toFun := fun p ↦ ![p.1, p.2]
          invFun := fun w ↦ (w 0, w 1)
          left_inv := fun p ↦ by ext <;> rfl
          right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      by_cases huv0 : u 0 = v 0
      · rw [huv0]
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single (v 0)]
        · simp
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h.1.symm)
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv0)]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        have hnot : ¬ (u 0 = x ∧ x = v 0) := fun ⟨h1, h2⟩ ↦ huv0 (h1.trans h2)
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
    have hs3 : (∑ w : Fin 2 → Fin n,
        if w = ![v 0, u 1] then A (u 0) (v 0) * B (u 1) (v 1) else 0) =
        A (u 0) (v 0) * B (u 1) (v 1) := by
      rw [Finset.sum_eq_single (![v 0, u 1])]
      · simp
      · intro w _ hw; simp [hw]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hs4 : (∑ w : Fin 2 → Fin n,
        if w = ![u 0, v 1] then B (u 0) (v 0) * A (u 1) (v 1) else 0) =
        B (u 0) (v 0) * A (u 1) (v 1) := by
      rw [Finset.sum_eq_single (![u 0, v 1])]
      · simp
      · intro w _ hw; simp [hw]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hs1, hs2, hs3, hs4]
  have h0 : (∀ j : Fin 2, j ≠ 0 → u j = v j) ↔ u 1 = v 1 := by
    constructor
    · intro h; exact h 1 (by decide)
    · intro h j hj; fin_cases j <;> simp_all
  have h1 : (∀ j : Fin 2, j ≠ 1 → u j = v j) ↔ u 0 = v 0 := by
    constructor
    · intro h; exact h 0 (by decide)
    · intro h j hj; fin_cases j <;> simp_all
  rw [hmul]
  simp only [h0, h1]
  ring

/-- **Section 4.2, Theorem 6 (`\label{thm:det_sum}`, `\eqref{eq:aplusb_2}`).** For any
`A, B : Matrix (Fin n) (Fin n) R`,
`(A + B)^{(2)} = A^{(2)} + B^{(2)} + A^{[2]} B^{[2]} - (A B)^{[2]}`. -/
theorem compoundLex_two_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    compoundLex 2 (A + B) =
      compoundLex 2 A + compoundLex 2 B +
        additiveCompoundLex 2 A * additiveCompoundLex 2 B - additiveCompoundLex 2 (A * B) := by
  have hproj : matL n 2 R * kroneckerPowerLex 2 (A + B) * matM n 2 R =
      matL n 2 R *
        (kroneckerPowerLex 2 A + kroneckerPowerLex 2 B +
          kroneckerSumPower 2 A * kroneckerSumPower 2 B - kroneckerSumPower 2 (A * B)) *
        matM n 2 R := by
    rw [kroneckerPowerLex_two_add]
  rw [matL_mul_kroneckerPowerLex_mul_matM] at hproj
  have hdist : matL n 2 R *
      (kroneckerPowerLex 2 A + kroneckerPowerLex 2 B +
        kroneckerSumPower 2 A * kroneckerSumPower 2 B - kroneckerSumPower 2 (A * B)) *
      matM n 2 R =
      matL n 2 R * kroneckerPowerLex 2 A * matM n 2 R +
        matL n 2 R * kroneckerPowerLex 2 B * matM n 2 R +
        matL n 2 R * (kroneckerSumPower 2 A * kroneckerSumPower 2 B) * matM n 2 R -
        matL n 2 R * kroneckerSumPower 2 (A * B) * matM n 2 R := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  have hmid : matL n 2 R * (kroneckerSumPower 2 A * kroneckerSumPower 2 B) * matM n 2 R =
      additiveCompoundLex 2 A * additiveCompoundLex 2 B := by
    calc
      matL n 2 R * (kroneckerSumPower 2 A * kroneckerSumPower 2 B) * matM n 2 R
        = matL n 2 R * kroneckerSumPower 2 A * (kroneckerSumPower 2 B * matM n 2 R) := by
          simp only [Matrix.mul_assoc]
      _ = matL n 2 R * kroneckerSumPower 2 A * (matM n 2 R * additiveCompoundLex 2 B) := by
          rw [kroneckerSumPower_mul_matM]
      _ = (matL n 2 R * kroneckerSumPower 2 A * matM n 2 R) * additiveCompoundLex 2 B := by
          simp only [Matrix.mul_assoc]
      _ = additiveCompoundLex 2 A * additiveCompoundLex 2 B := by
          rw [matL_mul_kroneckerSumPower_mul_matM]
  rw [hproj, hdist, matL_mul_kroneckerPowerLex_mul_matM, matL_mul_kroneckerPowerLex_mul_matM,
    hmid, matL_mul_kroneckerSumPower_mul_matM]

private lemma additiveCompoundLex_one (k n : ℕ) :
    additiveCompoundLex k (1 : Matrix (Fin n) (Fin n) R) = (k : R) • 1 := by
  have hdiag : (1 : Matrix (Fin n) (Fin n) R) = Matrix.diagonal (fun _ : Fin n ↦ (1 : R)) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hdiag, additiveCompoundLex_diagonal]
  ext r c
  by_cases hrc : r = c
  · subst hrc
    simp
  · simp [hrc]

/-- Algebraic expansion of `(I_n + ε A)^{(2)}` derived from `compoundLex_two_add`
(Section 4.2, Example 7). -/
theorem compoundLex_two_one_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ε : R) :
    compoundLex 2 (1 + ε • A) =
      1 + (ε ^ 2) • compoundLex 2 A + ε • additiveCompoundLex 2 A := by
  rw [compoundLex_two_add, compoundLex_one, compoundLex_smul, additiveCompoundLex_one,
    additiveCompoundLex_smul, Matrix.one_mul, additiveCompoundLex_smul]
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, Nat.cast_ofNat, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    ring
  · intro u _ hu
    simp [Ne.symm hu]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ r))

/-- **Section 4.2, Example 7.** For `A : Matrix (Fin n) (Fin n) ℝ`,
`(I_n + ε A)^{(2)} = I_r + ε^2 A^{(2)} + ε A^{[2]}` and its derivative with respect to `ε` at
`ε = 0` equals `A^{[2]}`. -/
theorem example_seven_one_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ ε : ℝ, compoundLex 2 (1 + ε • A) =
      1 + (ε ^ 2) • compoundLex 2 A + ε • additiveCompoundLex 2 A) ∧
      HasDerivAt (fun ε : ℝ ↦ compoundLex 2 (1 + ε • A)) (additiveCompoundLex 2 A) 0 := by
  have hfun : (fun ε : ℝ ↦ compoundLex 2 (1 + ε • A)) =
      fun ε : ℝ ↦ 1 + (ε ^ 2) • compoundLex 2 A + ε • additiveCompoundLex 2 A :=
    funext (compoundLex_two_one_add_smul A)
  have hderiv : HasDerivAt (fun ε : ℝ ↦ compoundLex 2 (1 + ε • A))
      (additiveCompoundLex 2 A) 0 := by
    rw [hfun]
    refine hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun c ↦ ?_
    have hc : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin (n.choose 2)) (Fin (n.choose 2)) ℝ) r c)
        0 0 := hasDerivAt_const 0 _
    have hq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * compoundLex 2 A r c) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (compoundLex 2 A r c)
    have hl : HasDerivAt (fun ε : ℝ ↦ ε * additiveCompoundLex 2 A r c)
        (additiveCompoundLex 2 A r c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (additiveCompoundLex 2 A r c)
    have hsum := (hc.fun_add hq).fun_add hl
    refine hsum.congr_deriv ?_
    simp
  exact ⟨compoundLex_two_one_add_smul A, hderiv⟩

end CompoundTwoAdd

/-! ### 4. Vector-insertion matrices $H_{n,k,i}(v)$ and product decompositions (Section 4.3) -/

section ProductDecomposition

/-- **Section 4.3, `\eqref{eq:defHnki}`.** The vector-insertion matrix
$H_{n,k+1,i+1}(v) \in R^{n^k \times n^{k+1}}$ placing `vᵀ` in tensor factor `i : Fin (k + 1)`
and `I_n` in the remaining `k` factors. -/
noncomputable def hMat (n k : ℕ) (i : Fin (k + 1)) {R : Type*} [Zero R] (v : Fin n → R) :
    Matrix (Fin (n ^ k)) (Fin (n ^ (k + 1))) R :=
  Matrix.of fun r q ↦
    let u := (indRZero n k).symm r
    let w := (indRZero n (k + 1)).symm q
    if ∀ j : Fin k, u j = w (i.succAbove j) then v (w i) else 0

/-- Definitional expansion of `Papers.arxiv_2401_02100.hMat`. -/
theorem hMat_def (n k : ℕ) (i : Fin (k + 1)) {R : Type*} [Zero R] (v : Fin n → R) :
    hMat n k i v =
      Matrix.of fun r q ↦
        let u := (indRZero n k).symm r
        let w := (indRZero n (k + 1)).symm q
        if ∀ j : Fin k, u j = w (i.succAbove j) then v (w i) else 0 := by
  rw [hMat]

/-- Entrywise evaluation of `hMat n k i v` in lexicographical `indRZero` coordinates. -/
@[simp, grind =]
theorem hMat_apply (n k : ℕ) (i : Fin (k + 1)) {R : Type*} [Zero R] (v : Fin n → R)
    (u : Fin k → Fin n) (w : Fin (k + 1) → Fin n) :
    hMat n k i v (indRZero n k u) (indRZero n (k + 1) w) =
      if ∀ j : Fin k, u j = w (i.succAbove j) then v (w i) else 0 := by
  simp [hMat_def]

/-- Ring-homomorphism functoriality for `hMat`. -/
@[simp]
theorem map_hMat {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    (n k : ℕ) (i : Fin (k + 1)) (v : Fin n → R) :
    (hMat n k i v).map f = hMat n k i (f ∘ v) := by
  ext r q
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective r
  obtain ⟨w, rfl⟩ := (indRZero n (k + 1)).surjective q
  simp only [Matrix.map_apply, hMat_apply, Function.comp_apply]
  split_ifs <;> simp

/-- **Section 4.3, Lemma 4 (`\label{lemma:H_nk}`, `\eqref{eq:H_MULT_M}`).** Right-multiplying
`hMat n k i v` by `matM n (k + 1) R` reduces to factor `0` up to the sign `(-1) ^ (i : ℕ)`. -/
theorem hMat_mul_matM {R : Type*} [CommRing R] (n k : ℕ) (i : Fin (k + 1)) (v : Fin n → R) :
    hMat n k i v * matM n (k + 1) R =
      ((-1 : R) ^ (i : ℕ)) • (hMat n k 0 v * matM n (k + 1) R) := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective r
  let β := (indQZero n (k + 1)).symm c
  have hformula : ∀ s : Fin (k + 1),
      (hMat n k s v * matM n (k + 1) R) (indRZero n k u) c =
        ∑ σ : Equiv.Perm (Fin (k + 1)),
          if ∀ j : Fin k, u j = β (σ (s.succAbove j)) then
            ((σ.sign : ℤ) : R) * v (β (σ s))
          else 0 := by
    intro s
    rw [Matrix.mul_apply, ← (indRZero n (k + 1)).sum_comp]
    simp_rw [hMat_apply, matM_apply, Finset.mul_sum, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [(indRZero n (k + 1)).injective.eq_iff, β]
    rw [Finset.sum_eq_single ((indQZero n (k + 1)).symm c ∘ σ)]
    · simp only [↓reduceIte, Function.comp_apply, mul_comm]
    · intro w _ hw
      simp only [hw, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [Matrix.smul_apply, smul_eq_mul, hformula i, hformula 0, Finset.mul_sum]
  let rCyc : Equiv.Perm (Fin (k + 1)) ≃ Equiv.Perm (Fin (k + 1)) :=
    { toFun := (· * i.cycleRange)
      invFun := (· * i.cycleRange⁻¹)
      left_inv := fun x ↦ mul_inv_cancel_right x i.cycleRange
      right_inv := fun x ↦ inv_mul_cancel_right x i.cycleRange }
  refine (Equiv.sum_comp rCyc (fun σ : Equiv.Perm (Fin (k + 1)) ↦
    if ∀ j : Fin k, u j = β (σ (i.succAbove j)) then
      ((σ.sign : ℤ) : R) * v (β (σ i))
    else 0)).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change (if ∀ j : Fin k, u j = β ((σ * i.cycleRange) (i.succAbove j)) then
    (((σ * i.cycleRange).sign : ℤ) : R) * v (β ((σ * i.cycleRange) i))
  else 0) = _
  simp only [Equiv.Perm.mul_apply, Fin.cycleRange_self, Fin.cycleRange_succAbove,
    Fin.succAbove_zero, Equiv.Perm.sign_mul, Fin.sign_cycleRange, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  split_ifs with h1
  · simp only [h1, forall_true_iff, ↓reduceIte]
    ring
  · simp only [h1, ↓reduceIte, mul_zero]

private lemma sum_hMat_transpose_mul_hMat {R : Type*} [CommRing R] (n k : ℕ)
    (w v : Fin n → R) :
    (∑ ℓ : Fin (k + 1), (hMat n k ℓ w)ᵀ * hMat n k ℓ v) =
      kroneckerSumPower (k + 1) (Matrix.vecMulVec w v) := by
  refine Matrix.ext fun q₁ q₂ ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n (k + 1)).surjective q₁
  obtain ⟨z, rfl⟩ := (indRZero n (k + 1)).surjective q₂
  rw [Matrix.sum_apply, kroneckerSumPower_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.mul_apply, ← (indRZero n k).sum_comp]
  simp_rw [Matrix.transpose_apply, hMat_apply]
  let y₀ : Fin k → Fin n := fun j ↦ u (ℓ.succAbove j)
  rw [Finset.sum_eq_single y₀]
  · have hy₀ : ∀ j : Fin k, y₀ j = u (ℓ.succAbove j) := fun _ ↦ rfl
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy₀ h)]
    have hiff : (∀ j : Fin k, y₀ j = z (ℓ.succAbove j)) ↔
        (∀ m : Fin (k + 1), m ≠ ℓ → u m = z m) := by
      constructor
      · intro h m hm
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
        exact h j
      · intro h j
        exact h (ℓ.succAbove j) (ℓ.succAbove_ne j)
    by_cases hcond : ∀ m : Fin (k + 1), m ≠ ℓ → u m = z m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hcond) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Matrix.vecMulVec_apply]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hcond),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), mul_zero]
  · intro y _ hy
    have hnot : ¬ (∀ j : Fin k, y j = u (ℓ.succAbove j)) :=
      fun h ↦ hy (funext h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ y₀))

/-- **Section 4.3, Lemma 5 (`\label{lem:vw_k_add}`, repaired LHS `(w v^T)^{[k+1]}`).** For any
`v, w : Fin n → R`, the `(k + 1)`-additive compound of `Matrix.vecMulVec w v` decomposes as
`matL n (k + 1) R * (∑ ℓ, (-1)^ℓ • ((hMat n k ℓ w)ᵀ * hMat n k 0 v)) * matM n (k + 1) R`. -/
theorem additiveCompoundLex_vecMulVec {R : Type*} [CommRing R] {n : ℕ}
    (v w : Fin n → R) (k : ℕ) :
    additiveCompoundLex (k + 1) (Matrix.vecMulVec w v) =
      matL n (k + 1) R *
        (∑ ℓ : Fin (k + 1), ((-1 : R) ^ (ℓ : ℕ)) • ((hMat n k ℓ w)ᵀ * hMat n k 0 v)) *
        matM n (k + 1) R := by
  calc
    additiveCompoundLex (k + 1) (Matrix.vecMulVec w v)
      = matL n (k + 1) R * kroneckerSumPower (k + 1) (Matrix.vecMulVec w v) *
          matM n (k + 1) R :=
        (matL_mul_kroneckerSumPower_mul_matM (k + 1) (Matrix.vecMulVec w v)).symm
    _ = matL n (k + 1) R *
          ((∑ ℓ : Fin (k + 1), (hMat n k ℓ w)ᵀ * hMat n k ℓ v) * matM n (k + 1) R) := by
        rw [← sum_hMat_transpose_mul_hMat, Matrix.mul_assoc]
    _ = matL n (k + 1) R *
          (∑ ℓ : Fin (k + 1), (hMat n k ℓ w)ᵀ * (hMat n k ℓ v * matM n (k + 1) R)) := by
        rw [Matrix.sum_mul]
        simp_rw [Matrix.mul_assoc]
    _ = matL n (k + 1) R *
          (∑ ℓ : Fin (k + 1),
            ((-1 : R) ^ (ℓ : ℕ)) • ((hMat n k ℓ w)ᵀ * hMat n k 0 v) * matM n (k + 1) R) := by
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [hMat_mul_matM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = matL n (k + 1) R *
          (∑ ℓ : Fin (k + 1), ((-1 : R) ^ (ℓ : ℕ)) • ((hMat n k ℓ w)ᵀ * hMat n k 0 v)) *
          matM n (k + 1) R := by
        rw [← Matrix.sum_mul, Matrix.mul_assoc]

/-- **Counterexample to the stated LHS of Lemma 5 (`\label{lem:vw_k_add}`, L1514).** For `n = 3`,
order `2` (`k = 1`), `v = ![1, 0, 0]`, and `w = ![0, 1, 0]`, `(v w^T)^{[2]} ≠ (w v^T)^{[2]}`. -/
theorem lem_vw_k_add_counterexample :
    let v : Fin 3 → ℝ := ![1, 0, 0]
    let w : Fin 3 → ℝ := ![0, 1, 0]
    additiveCompoundLex 2 (Matrix.vecMulVec v w) ≠
      additiveCompoundLex 2 (Matrix.vecMulVec w v) := by
  intro v w heq
  let α : Fin 2 ↪o Fin 3 :=
    ⟨⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
      fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
  let β : Fin 2 ↪o Fin 3 :=
    ⟨⟨![1, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
      fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
  let r : Fin (Nat.choose 3 2) := indQZero 3 2 α
  let c : Fin (Nat.choose 3 2) := indQZero 3 2 β
  let e : {i : Fin 2 // i ≠ 0} ≃o {j : Fin 2 // j ≠ 0} := RelIso.refl _
  have hr : (indQZero 3 2).symm r = α := (indQZero 3 2).symm_apply_apply α
  have hc : (indQZero 3 2).symm c = β := (indQZero 3 2).symm_apply_apply β
  have hne : (indQZero 3 2).symm r 0 ≠ (indQZero 3 2).symm c 0 := by
    rw [hr, hc]; decide
  have hagree : ∀ x : {i : Fin 2 // i ≠ 0},
      (indQZero 3 2).symm r x.1 = (indQZero 3 2).symm c (e x).1 := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact False.elim (hi rfl)
    · rw [hr, hc]; rfl
  have h1 := additiveCompoundLex_apply_single_diff_eq (Matrix.vecMulVec v w) r c 0 0 e hne hagree
  have h2 := additiveCompoundLex_apply_single_diff_eq (Matrix.vecMulVec w v) r c 0 0 e hne hagree
  have hentry := congr_fun (congr_fun heq r) c
  rw [h1, h2] at hentry
  have hα0 : (indQZero 3 2).symm r 0 = 0 := by rw [hr]; rfl
  have hβ0 : (indQZero 3 2).symm c 0 = 1 := by rw [hc]; rfl
  rw [hα0, hβ0] at hentry
  simp only [v, w, Fin.val_zero, add_zero, pow_zero, one_mul, Matrix.vecMulVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hentry
  norm_num at hentry

private lemma additiveCompoundLex_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (k n : ℕ) (f : ι → Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k (∑ i ∈ s, f i) = ∑ i ∈ s, additiveCompoundLex k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, additiveCompoundLex_add, ih, Finset.sum_insert hx]

/-- **Section 4.3, Theorem 7 (`\label{thm:decomp}`, `\eqref{eq:decomp}`).** For
`A : Matrix (Fin n) (Fin m) R` and `B : Matrix (Fin m) (Fin n) R`, `(A B)^{[k+1]}` decomposes
into rank-one column-row factors `hMat n k ℓ (fun r ↦ A r i)` and `hMat n k 0 (fun c ↦ B i c)`. -/
theorem additiveCompoundLex_mul_decomp {R : Type*} [CommRing R] {n m : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    additiveCompoundLex (k + 1) (A * B) =
      matL n (k + 1) R *
        (∑ i : Fin m, ∑ ℓ : Fin (k + 1),
          ((-1 : R) ^ (ℓ : ℕ)) •
            ((hMat n k ℓ (fun r ↦ A r i))ᵀ * hMat n k 0 (fun c ↦ B i c))) *
        matM n (k + 1) R := by
  have hAB : A * B = ∑ i : Fin m, Matrix.vecMulVec (fun r ↦ A r i) (fun c ↦ B i c) := by
    ext r c
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [hAB, additiveCompoundLex_sum]
  simp_rw [additiveCompoundLex_vecMulVec]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]

private lemma matL_two_mul_hMat_sub {R : Type*} [CommRing R] (n : ℕ) (w : Fin n → R) :
    matL n 2 R * ((hMat n 1 0 w)ᵀ - (hMat n 1 1 w)ᵀ) =
      (matM n 2 R)ᵀ * (hMat n 1 0 w)ᵀ := by
  refine Matrix.ext fun r q ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n 1).surjective q
  let α := (indQZero n 2).symm r
  have hlhs : (matL n 2 R * ((hMat n 1 0 w)ᵀ - (hMat n 1 1 w)ᵀ)) r (indRZero n 1 u) =
      (if u 0 = α 1 then w (α 0) else 0) - (if u 0 = α 0 then w (α 1) else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (indRZero n 2 α)]
    · have hs0 : (0 : Fin 2).succAbove 0 = 1 := rfl
      have hs1 : (1 : Fin 2).succAbove 0 = 0 := rfl
      simp only [matL_apply, ↓reduceIte, one_mul, Matrix.sub_apply, Matrix.transpose_apply,
        hMat_apply, Fin.forall_fin_one, Fin.isValue, hs0, hs1, α]
    · intro z _ hz
      simp [matL_apply, α, hz]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hrhs : ((matM n 2 R)ᵀ * (hMat n 1 0 w)ᵀ) r (indRZero n 1 u) =
      (if u 0 = α 1 then w (α 0) else 0) - (if u 0 = α 0 then w (α 1) else 0) := by
    rw [Matrix.mul_apply, ← (indRZero n 2).sum_comp]
    simp_rw [Matrix.transpose_apply, matM_apply, hMat_apply, Fin.forall_fin_one]
    have hperm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hsign2 : (Equiv.swap (0 : Fin 2) 1).sign = -1 := by decide
    simp_rw [hperm2, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
      Equiv.Perm.sign_one, hsign2, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    simp only [add_mul, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_add_distrib]
    have hs0 : (0 : Fin 2).succAbove 0 = 1 := rfl
    simp only [(indRZero n 2).injective.eq_iff, hs0, Units.val_one, Int.cast_one, neg_mul,
      one_mul]
    have hs1 : (∑ x : Fin 2 → Fin n,
        if x = (α : Fin 2 → Fin n) ∘ (1 : Equiv.Perm (Fin 2)) then
          if u 0 = x 1 then w (x 0) else 0
        else 0) = if u 0 = α 1 then w (α 0) else 0 := by
      rw [Finset.sum_eq_single ((α : Fin 2 → Fin n) ∘ (1 : Equiv.Perm (Fin 2)))]
      · simp only [Equiv.Perm.coe_one, Function.comp_id, ↓reduceIte]
        rfl
      · intro x _ hx
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx)
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hs2 : (∑ x : Fin 2 → Fin n,
        if x = (α : Fin 2 → Fin n) ∘ Equiv.swap 0 1 then
          -(if u 0 = x 1 then w (x 0) else 0)
        else 0) = -(if u 0 = α 0 then w (α 1) else 0) := by
      rw [Finset.sum_eq_single ((α : Fin 2 → Fin n) ∘ Equiv.swap 0 1)]
      · simp [α]
      · intro x _ hx
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx)
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hs1, hs2, sub_eq_add_neg]
  rw [hlhs, hrhs]

/-- **Section 4.3, Corollary 1.** Specialization of Theorem 7 to `k + 1 = 2`:
`(A B)^{[2]} = M_{n,2}^T (∑ i, (H_{n,2,1}(w^i))^T H_{n,2,1}(v^i)) M_{n,2}`. -/
theorem additiveCompoundLex_two_mul_decomp {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    additiveCompoundLex 2 (A * B) =
      (matM n 2 R)ᵀ *
        (∑ i : Fin m,
          (hMat n 1 0 (fun r ↦ A r i))ᵀ * hMat n 1 0 (fun c ↦ B i c)) *
        matM n 2 R := by
  have h : additiveCompoundLex 2 (A * B) =
      (matL n 2 R *
        (∑ i : Fin m, ∑ ℓ : Fin 2,
          ((-1 : R) ^ (ℓ : ℕ)) •
            ((hMat n 1 ℓ (fun r ↦ A r i))ᵀ * hMat n 1 0 (fun c ↦ B i c)))) *
      matM n 2 R :=
    additiveCompoundLex_mul_decomp 1 A B
  rw [h, Matrix.mul_sum, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← sub_eq_add_neg, ← Matrix.sub_mul, ← Matrix.mul_assoc]
  rw [matL_two_mul_hMat_sub]

end ProductDecomposition

end Papers.arxiv_2401_02100
