module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2404_04172.Defs

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Cluster Vanishing Lemma, Extensivity, Coupling Chains, and Lambert-$W$ Threshold

This module proves the core structural and analytic lemmas underlying the power-law clustering
theorem for high-temperature quantum Gibbs states in Kim–Kuwahara–Saito (*Thermal Area Law in
Long-Range Interacting Systems*, `arXiv:2404.04172v3`, PRL 134, 020402 (2025)), using standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».swapOnComplement`, `cluster_lemma_of_subset`, `cluster_lemma_of_cut`,
  `cluster_lemma`, `cluster_lemma_of_perm`: doubled-space subsystem-swap involution and the cluster
  vanishing lemma (`Cluster_lemma`, Eq. `decomp_sets`).
- `Papers.«arxiv-2404.04172».boundaryInteraction`, `norm_inclusion_le`,
  `norm_boundaryInteraction_le`, `localHamiltonian_sub_sdiff`,
  `norm_localHamiltonian_sub_sdiff_le`: extensivity of $\widehat{H_L} = H - H_{L^c}$ and norm
  bound $\|\widehat{H_L}\| \le g|L|$.
- `Papers.«arxiv-2404.04172».sum_pairCoupling_le`, `sum_pairCoupling_mul_le`,
  `pairCouplingMatrix`, `chain_pairCoupling_le`, `pow_pairCouplingMatrix_eq_sum_chains`,
  `chain_pairCoupling_maxStep_le`: coupling convolution (`productlemma`), iterated matrix-power
  bound, and $2^\alpha$-free max-step chain bound.
- `Papers.«arxiv-2404.04172».inv_one_add_le_lambertW_inv`, `inv_four_u_le_lambertW`,
  `lambertW_inv_e_flipped_counterexample`, `betaCrit_ge`: Lambert-$W$ inverse-temperature threshold
  bounds for `1/(4u) < 1/(1+ue) < W_0(1/(ue))`.

## Source correspondence

`Thermal_area_main.tex` (`v3`, SM Section `sec3`):
- Eq. `extensive_cond`: `boundaryInteraction`, `norm_boundaryInteraction_le`,
  `localHamiltonian_sub_sdiff`, `norm_localHamiltonian_sub_sdiff_le`.
- Theorem `main_thm_1` (where `v3` uses `W(1/(2e^2)) > 1/(8e)`): `inv_one_add_le_lambertW_inv`,
  `inv_four_u_le_lambertW`, `lambertW_inv_e_flipped_counterexample`, `betaCrit_ge`.
- Lemma `Cluster_lemma` and Eq. `decomp_sets`: `swapOnComplement`, `cluster_lemma_of_cut`,
  `cluster_lemma`, `cluster_lemma_of_perm`.
- Lemma `productlemma` and Eq. `twice`: `sum_pairCoupling_mul_le`, `chain_pairCoupling_le`,
  `chain_pairCoupling_maxStep_le`.
-/

public section

noncomputable section

open Matrix TauCeti.QuantumSpin
open scoped Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_04172

/-! ### Section 1: Subsystem-Swap Involution and Lemma 1 (`Cluster_lemma`) -/

section ClusterLemma

/-- Subsystem-swap involution on `(Λ → S) × (Λ → S)` that exchanges the two tensor copies on sites
outside `U₁` while fixing sites inside `U₁`. -/
def swapOnComplement {L S : Type*} [DecidableEq L] {Λ : Finset L} (U₁ : Finset L) :
    (Λ → S) × (Λ → S) ≃ (Λ → S) × (Λ → S) where
  toFun p := (fun i : Λ ↦ if (i : L) ∈ U₁ then p.1 i else p.2 i,
              fun i : Λ ↦ if (i : L) ∈ U₁ then p.2 i else p.1 i)
  invFun p := (fun i : Λ ↦ if (i : L) ∈ U₁ then p.1 i else p.2 i,
               fun i : Λ ↦ if (i : L) ∈ U₁ then p.2 i else p.1 i)
  left_inv p := by ext i <;> by_cases hi : (i : L) ∈ U₁ <;> simp [hi]
  right_inv p := by ext i <;> by_cases hi : (i : L) ∈ U₁ <;> simp [hi]

/-- Definitional expansion of `swapOnComplement`. -/
theorem swapOnComplement_def {L S : Type*} [DecidableEq L] {Λ : Finset L} (U₁ : Finset L)
    (p : (Λ → S) × (Λ → S)) :
    swapOnComplement U₁ p =
      (fun i : Λ ↦ if (i : L) ∈ U₁ then p.1 i else p.2 i,
       fun i : Λ ↦ if (i : L) ∈ U₁ then p.2 i else p.1 i) := by rfl

@[simp]
theorem swapOnComplement_apply_fst {L S : Type*} [DecidableEq L] {Λ : Finset L}
    (U₁ : Finset L) (p : (Λ → S) × (Λ → S)) (i : Λ) :
    (swapOnComplement U₁ p).1 i = if (i : L) ∈ U₁ then p.1 i else p.2 i := by rfl

@[simp]
theorem swapOnComplement_apply_snd {L S : Type*} [DecidableEq L] {Λ : Finset L}
    (U₁ : Finset L) (p : (Λ → S) × (Λ → S)) (i : Λ) :
    (swapOnComplement U₁ p).2 i = if (i : L) ∈ U₁ then p.2 i else p.1 i := by rfl

@[simp]
theorem swapOnComplement_symm {L S : Type*} [DecidableEq L] {Λ : Finset L} (U₁ : Finset L) :
    (swapOnComplement (S := S) (Λ := Λ) U₁).symm = swapOnComplement U₁ := by rfl

@[simp]
theorem swapOnComplement_apply_apply {L S : Type*} [DecidableEq L] {Λ : Finset L}
    (U₁ : Finset L) (p : (Λ → S) × (Λ → S)) :
    swapOnComplement U₁ (swapOnComplement U₁ p) = p := (swapOnComplement U₁).left_inv p

@[simp]
theorem swapOnComplement_mul_self {L S : Type*} [DecidableEq L] {Λ : Finset L} (U₁ : Finset L) :
    (swapOnComplement (S := S) (Λ := Λ) U₁ : Equiv.Perm ((Λ → S) × (Λ → S))) *
      swapOnComplement U₁ = 1 := by ext p : 1; exact swapOnComplement_apply_apply U₁ p

/-- The permutation matrix of `swapOnComplement U₁` is an involution (`P * P = 1`). -/
theorem permMatrix_swapOnComplement_mul_self {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ : Finset L} (U₁ : Finset L) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement (S := S) (Λ := Λ) U₁) *
      Equiv.Perm.permMatrix ℂ (swapOnComplement (S := S) (Λ := Λ) U₁) = 1 := by
  rw [← Matrix.permMatrix_mul, swapOnComplement_mul_self, Matrix.permMatrix_one]

/-- Conjugation by the permutation matrix of `swapOnComplement U₁` reindexes matrix entries along
`swapOnComplement U₁`. -/
theorem permMatrix_swapOnComplement_conj {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ : Finset L} (U₁ : Finset L)
    (M : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * M *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) =
      M.submatrix (swapOnComplement U₁) (swapOnComplement U₁) := by
  ext p q
  have h0 (r s) : Equiv.Perm.permMatrix ℂ (swapOnComplement (S := S) (Λ := Λ) U₁) r s =
      if swapOnComplement U₁ r = s then (1 : ℂ) else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have h2 (r) : Equiv.Perm.permMatrix ℂ (swapOnComplement (S := S) (Λ := Λ) U₁) r q =
      if r = swapOnComplement U₁ q then (1 : ℂ) else 0 := by
    simp only [h0, ← (swapOnComplement U₁).eq_symm_apply, swapOnComplement_symm]
  simp only [Matrix.mul_apply, h0 p, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', submatrix_apply]

private lemma liftLeft_inclusion_apply {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ A : Finset L} (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) ℂ) (p q : (Λ → S) × (Λ → S)) :
    liftLeft (inclusion hA O) p q =
      if (∀ i : Λ, (i : L) ∉ A → p.1 i = q.1 i) ∧ p.2 = q.2 then
        O (Finset.restrict₂ (π := fun _ ↦ S) hA p.1) (Finset.restrict₂ (π := fun _ ↦ S) hA q.1)
      else 0 := by
  rw [liftLeft_def, Matrix.kroneckerMap_apply, inclusion_apply, Matrix.one_apply]
  by_cases h1 : ∀ i : Λ, (i : L) ∉ A → p.1 i = q.1 i <;> by_cases h2 : p.2 = q.2 <;> simp [*]

private lemma liftRight_inclusion_apply {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ A : Finset L} (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) ℂ) (p q : (Λ → S) × (Λ → S)) :
    liftRight (inclusion hA O) p q =
      if p.1 = q.1 ∧ (∀ i : Λ, (i : L) ∉ A → p.2 i = q.2 i) then
        O (Finset.restrict₂ (π := fun _ ↦ S) hA p.2) (Finset.restrict₂ (π := fun _ ↦ S) hA q.2)
      else 0 := by
  rw [liftRight_def, Matrix.kroneckerMap_apply, inclusion_apply, Matrix.one_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : ∀ i : Λ, (i : L) ∉ A → p.2 i = q.2 i <;> simp [*]

private lemma swapOnComplement_agree_iff_of_subset {L S : Type*} [DecidableEq L]
    {Λ A U₁ : Finset L} (hAU : A ⊆ U₁) (p q : (Λ → S) × (Λ → S)) :
    ((∀ i : Λ, (i : L) ∉ A → (swapOnComplement U₁ p).1 i = (swapOnComplement U₁ q).1 i) ∧
      (swapOnComplement U₁ p).2 = (swapOnComplement U₁ q).2) ↔
    ((∀ i : Λ, (i : L) ∉ A → p.1 i = q.1 i) ∧ p.2 = q.2) := by
  have imp (x y : (Λ → S) × (Λ → S)) :
      ((∀ i : Λ, (i : L) ∉ A → x.1 i = y.1 i) ∧ x.2 = y.2) →
      ((∀ i : Λ, (i : L) ∉ A → (swapOnComplement U₁ x).1 i = (swapOnComplement U₁ y).1 i) ∧
        (swapOnComplement U₁ x).2 = (swapOnComplement U₁ y).2) := by
    rintro ⟨h1, h2⟩; simp only [funext_iff, swapOnComplement_apply_fst, swapOnComplement_apply_snd]
    refine ⟨fun i hiA ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hiU : (i : L) ∈ U₁ <;>
      first | simpa [hiU] using h1 i hiA | simpa [hiU] using congrFun h2 i |
        simpa [hiU] using h1 i fun hiA ↦ hiU (hAU hiA)
  exact ⟨fun h ↦ by simpa only [swapOnComplement_apply_apply] using imp _ _ h, imp p q⟩

private lemma swapOnComplement_agree_iff_of_disjoint {L S : Type*} [DecidableEq L]
    {Λ A U₁ : Finset L} (hAU : Disjoint A U₁) (p q : (Λ → S) × (Λ → S)) :
    ((∀ i : Λ, (i : L) ∉ A → (swapOnComplement U₁ p).1 i = (swapOnComplement U₁ q).1 i) ∧
      (swapOnComplement U₁ p).2 = (swapOnComplement U₁ q).2) ↔
    (p.1 = q.1 ∧ (∀ i : Λ, (i : L) ∉ A → p.2 i = q.2 i)) := by
  simp only [funext_iff, swapOnComplement_apply_fst, swapOnComplement_apply_snd]
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨fun i ↦ ?_, fun i hiA ↦ ?_⟩ <;> by_cases hiU : (i : L) ∈ U₁ <;>
      first | simpa [hiU] using h1 i (Finset.disjoint_right.mp hAU hiU) |
        simpa [hiU] using h2 i | simpa [hiU] using h1 i hiA
  · refine ⟨fun i hiA ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hiU : (i : L) ∈ U₁ <;>
      first | simpa [hiU] using h1 i | simpa [hiU] using h2 i hiA |
        simpa [hiU] using h2 i (Finset.disjoint_right.mp hAU hiU)

/-- When `A ⊆ U₁`, conjugating `liftLeft (inclusion hA O)` by the swap permutation matrix fixes
`liftLeft (inclusion hA O)`. -/
theorem permMatrix_swapOnComplement_conj_liftLeft_of_subset {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A U₁ : Finset L} (hA : A ⊆ Λ) (hAU : A ⊆ U₁)
    (O : Matrix (A → S) (A → S) ℂ) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * liftLeft (inclusion hA O) *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = liftLeft (inclusion hA O) := by
  rw [permMatrix_swapOnComplement_conj]; ext p q
  have hres (x : (Λ → S) × (Λ → S)) : Finset.restrict₂ (π := fun _ ↦ S) hA
      (swapOnComplement U₁ x).1 = Finset.restrict₂ (π := fun _ ↦ S) hA x.1 := by
    ext i; simp [hAU i.2]
  rw [submatrix_apply, liftLeft_inclusion_apply, liftLeft_inclusion_apply, hres p, hres q]
  exact if_congr (swapOnComplement_agree_iff_of_subset hAU p q) rfl rfl

/-- When `A ⊆ U₁`, conjugating `liftRight (inclusion hA O)` by the swap permutation matrix fixes
`liftRight (inclusion hA O)`. -/
theorem permMatrix_swapOnComplement_conj_liftRight_of_subset {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A U₁ : Finset L} (hA : A ⊆ Λ) (hAU : A ⊆ U₁)
    (O : Matrix (A → S) (A → S) ℂ) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * liftRight (inclusion hA O) *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = liftRight (inclusion hA O) := by
  rw [permMatrix_swapOnComplement_conj]; ext p q
  have hres (x : (Λ → S) × (Λ → S)) : Finset.restrict₂ (π := fun _ ↦ S) hA
      (swapOnComplement U₁ x).2 = Finset.restrict₂ (π := fun _ ↦ S) hA x.2 := by
    ext i; simp [hAU i.2]
  rw [submatrix_apply, liftRight_inclusion_apply, liftRight_inclusion_apply, hres p, hres q]
  have hiff := swapOnComplement_agree_iff_of_subset (Λ := Λ) hAU (p.2, p.1) (q.2, q.1)
  have hswap (x : (Λ → S) × (Λ → S)) : swapOnComplement U₁ (x.2, x.1) =
      ((swapOnComplement U₁ x).2, (swapOnComplement U₁ x).1) := by ext <;> rfl
  rw [hswap, hswap] at hiff; dsimp only at hiff
  rw [and_comm (a := ∀ i : Λ, (i : L) ∉ A → (swapOnComplement U₁ p).2 i = _),
    and_comm (a := ∀ i : Λ, (i : L) ∉ A → p.2 i = q.2 i)] at hiff
  exact if_congr hiff rfl rfl

/-- When `A ⊆ U₁`, conjugating `liftPlus (inclusion hA O)` by the swap permutation matrix fixes
`liftPlus (inclusion hA O)`. -/
theorem permMatrix_swapOnComplement_conj_liftPlus_of_subset {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A U₁ : Finset L} (hA : A ⊆ Λ) (hAU : A ⊆ U₁)
    (O : Matrix (A → S) (A → S) ℂ) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * liftPlus (inclusion hA O) *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = liftPlus (inclusion hA O) := by
  rw [liftPlus_def, mul_add, add_mul, permMatrix_swapOnComplement_conj_liftLeft_of_subset hA hAU,
    permMatrix_swapOnComplement_conj_liftRight_of_subset hA hAU]

/-- When `Disjoint A U₁`, conjugating `liftLeft (inclusion hA O)` by the swap permutation matrix
produces `liftRight (inclusion hA O)`. -/
theorem permMatrix_swapOnComplement_conj_liftLeft_of_disjoint {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A U₁ : Finset L} (hA : A ⊆ Λ) (hAU : Disjoint A U₁)
    (O : Matrix (A → S) (A → S) ℂ) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * liftLeft (inclusion hA O) *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = liftRight (inclusion hA O) := by
  rw [permMatrix_swapOnComplement_conj]; ext p q
  have hres (x : (Λ → S) × (Λ → S)) : Finset.restrict₂ (π := fun _ ↦ S) hA
      (swapOnComplement U₁ x).1 = Finset.restrict₂ (π := fun _ ↦ S) hA x.2 := by
    ext i; simp [Finset.disjoint_left.mp hAU i.2]
  rw [submatrix_apply, liftLeft_inclusion_apply, liftRight_inclusion_apply, hres p, hres q]
  exact if_congr (swapOnComplement_agree_iff_of_disjoint hAU p q) rfl rfl

/-- When `Disjoint A U₁`, conjugating `liftRight (inclusion hA O)` by the swap permutation matrix
produces `liftLeft (inclusion hA O)`. -/
theorem permMatrix_swapOnComplement_conj_liftRight_of_disjoint {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A U₁ : Finset L} (hA : A ⊆ Λ) (hAU : Disjoint A U₁)
    (O : Matrix (A → S) (A → S) ℂ) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * liftRight (inclusion hA O) *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = liftLeft (inclusion hA O) := by
  let P := Equiv.Perm.permMatrix ℂ (swapOnComplement (S := S) (Λ := Λ) U₁)
  have hPP : P * P = 1 := permMatrix_swapOnComplement_mul_self U₁
  rw [← permMatrix_swapOnComplement_conj_liftLeft_of_disjoint hA hAU O]
  calc P * (P * liftLeft (inclusion hA O) * P) * P
      = (P * P) * liftLeft (inclusion hA O) * (P * P) := by simp only [Matrix.mul_assoc]
    _ = liftLeft (inclusion hA O) := by rw [hPP, one_mul, mul_one]

/-- When `Disjoint A U₁`, conjugating `liftPlus (inclusion hA O)` by the swap permutation matrix
fixes `liftPlus (inclusion hA O)`. -/
theorem permMatrix_swapOnComplement_conj_liftPlus_of_disjoint {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A U₁ : Finset L} (hA : A ⊆ Λ) (hAU : Disjoint A U₁)
    (O : Matrix (A → S) (A → S) ℂ) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * liftPlus (inclusion hA O) *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = liftPlus (inclusion hA O) := by
  rw [liftPlus_def, mul_add, add_mul, permMatrix_swapOnComplement_conj_liftLeft_of_disjoint hA hAU,
    permMatrix_swapOnComplement_conj_liftRight_of_disjoint hA hAU, add_comm]

/-- When `Disjoint A U₁`, conjugating `liftMinus (inclusion hA O)` by the swap permutation matrix
negates `liftMinus (inclusion hA O)`. -/
theorem permMatrix_swapOnComplement_conj_liftMinus_of_disjoint {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A U₁ : Finset L} (hA : A ⊆ Λ) (hAU : Disjoint A U₁)
    (O : Matrix (A → S) (A → S) ℂ) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * liftMinus (inclusion hA O) *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = -liftMinus (inclusion hA O) := by
  rw [liftMinus_def, mul_sub, sub_mul, permMatrix_swapOnComplement_conj_liftLeft_of_disjoint hA hAU,
    permMatrix_swapOnComplement_conj_liftRight_of_disjoint hA hAU, neg_sub]

private lemma mul_conj_involution {α : Type*} [Fintype α] [DecidableEq α]
    (P A B : Matrix α α ℂ) (hPP : P * P = 1) : P * (A * B) * P = (P * A * P) * (P * B * P) := by
  calc P * (A * B) * P = P * A * ((P * P) * B * P) := by simp only [hPP, one_mul, Matrix.mul_assoc]
    _ = (P * A * P) * (P * B * P) := by simp only [Matrix.mul_assoc]

private lemma permMatrix_swapOnComplement_conj_list_prod {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ : Finset L} (U₁ : Finset L)
    (l : List (Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ))
    (hl : ∀ M ∈ l, Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * M *
      Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = M) :
    Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) * l.prod *
        Equiv.Perm.permMatrix ℂ (swapOnComplement U₁) = l.prod := by
  have hPP := permMatrix_swapOnComplement_mul_self (S := S) (Λ := Λ) U₁
  induction l with
  | nil => simp [hPP]
  | cons a t ih => rw [List.prod_cons, mul_conj_involution _ a t.prod hPP, hl a (by simp),
      ih fun M hM ↦ hl M (by simp [hM])]

/-- **Lemma 1 (`Cluster_lemma`, fixed-cut form)**: given a separating subset `U₁` containing `X`,
disjoint from `Y`, and either containing or disjoint from each `Z r`, the doubled-space trace
vanishes. -/
theorem cluster_lemma_of_subset {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ X Y U₁ : Finset L} {m : ℕ} {Z : Fin m → Finset L}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hZ : ∀ r, Z r ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ)
    (O_Z : ∀ r, Matrix (Z r → S) (Z r → S) ℂ)
    (hXU : X ⊆ U₁) (hYU : Disjoint Y U₁) (hZU : ∀ r, Z r ⊆ U₁ ∨ Disjoint (Z r) U₁) :
    ((List.ofFn fun r ↦ liftPlus (inclusion (hZ r) (O_Z r))).prod *
      liftLeft (inclusion hX O_X) * liftMinus (inclusion hY O_Y)).trace = 0 := by
  let P := Equiv.Perm.permMatrix ℂ (swapOnComplement (S := S) (Λ := Λ) U₁)
  let W := (List.ofFn fun r ↦ liftPlus (inclusion (hZ r) (O_Z r))).prod
  let M := W * liftLeft (inclusion hX O_X) * liftMinus (inclusion hY O_Y)
  have hPP : P * P = 1 := permMatrix_swapOnComplement_mul_self U₁
  have hW : P * W * P = W := permMatrix_swapOnComplement_conj_list_prod U₁ _ fun A hA ↦ by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hA; rcases hZU r with hsub | hdisj
    · exact permMatrix_swapOnComplement_conj_liftPlus_of_subset (hZ r) hsub (O_Z r)
    · exact permMatrix_swapOnComplement_conj_liftPlus_of_disjoint (hZ r) hdisj (O_Z r)
  have hM : P * M * P = -M := by
    change P * (W * liftLeft (inclusion hX O_X) * liftMinus (inclusion hY O_Y)) * P = _
    rw [mul_conj_involution P (W * liftLeft (inclusion hX O_X)) (liftMinus (inclusion hY O_Y)) hPP,
      mul_conj_involution P W (liftLeft (inclusion hX O_X)) hPP, hW,
      permMatrix_swapOnComplement_conj_liftLeft_of_subset hX hXU O_X,
      permMatrix_swapOnComplement_conj_liftMinus_of_disjoint hY hYU O_Y, Matrix.mul_neg]
  have htr : M.trace = -M.trace := calc M.trace = (P * P * M).trace := by rw [hPP, one_mul]
    _ = (P * M * P).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = -M.trace := by rw [hM, Matrix.trace_neg]
  exact (mul_eq_zero.mp (by rw [two_mul]; nth_rw 2 [htr]; exact add_neg_cancel _ :
    (2 : ℂ) * M.trace = 0)).resolve_left (by norm_num)

/-- **Lemma 1 (`Cluster_lemma`, subset-cut form)**: if there exists a subset `U₁` separating `X`
and `Y` and cutting none of the `Z r`, the doubled-space trace vanishes. -/
theorem cluster_lemma_of_cut {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ X Y : Finset L} {m : ℕ} {Z : Fin m → Finset L}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hZ : ∀ r, Z r ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ)
    (O_Z : ∀ r, Matrix (Z r → S) (Z r → S) ℂ)
    (hcut : ∃ U₁ : Finset L, X ⊆ U₁ ∧ Disjoint Y U₁ ∧ ∀ r, Z r ⊆ U₁ ∨ Disjoint (Z r) U₁) :
    ((List.ofFn fun r ↦ liftPlus (inclusion (hZ r) (O_Z r))).prod *
      liftLeft (inclusion hX O_X) * liftMinus (inclusion hY O_Y)).trace = 0 :=
  let ⟨_, hXU, hYU, hZU⟩ := hcut; cluster_lemma_of_subset hX hY hZ O_X O_Y O_Z hXU hYU hZU

/-- Equivalence between the subset-cut condition and the Eq. `decomp_sets` index partition. -/
theorem cluster_cut_iff_partition {L : Type*} [DecidableEq L] (X Y : Finset L) {m : ℕ}
    (Z : Fin m → Finset L) :
    (∃ U₁ : Finset L, X ⊆ U₁ ∧ Disjoint Y U₁ ∧ ∀ r, Z r ⊆ U₁ ∨ Disjoint (Z r) U₁) ↔
      ∃ I₁ I₂ : Finset (Fin m), Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = Finset.univ ∧
        Disjoint (X ∪ I₁.biUnion Z) (Y ∪ I₂.biUnion Z) := by
  constructor
  · rintro ⟨U₁, hXU, hYU, hZU⟩
    refine ⟨Finset.univ.filter (fun r ↦ Z r ⊆ U₁), Finset.univ \ Finset.univ.filter
      (fun r ↦ Z r ⊆ U₁), disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
      (Finset.filter_subset _ _), ?_⟩
    rw [Finset.disjoint_left]; intro x hx hy
    have hxU : x ∈ U₁ := (Finset.mem_union.mp hx).elim (fun hxX ↦ hXU hxX) fun hxZ ↦
      let ⟨_, hr, hxr⟩ := Finset.mem_biUnion.mp hxZ; (Finset.mem_filter.mp hr).2 hxr
    rcases Finset.mem_union.mp hy with hyY | hyZ
    · exact Finset.disjoint_left.mp hYU hyY hxU
    · obtain ⟨r, hr, hyr⟩ := Finset.mem_biUnion.mp hyZ
      exact Finset.disjoint_left.mp ((hZU r).resolve_left fun hs ↦ (Finset.mem_sdiff.mp hr).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hs⟩)) hyr hxU
  · rintro ⟨I₁, I₂, _, hI, hdisj⟩
    refine ⟨X ∪ I₁.biUnion Z, Finset.subset_union_left,
      hdisj.symm.mono_left Finset.subset_union_left, fun r ↦ ?_⟩
    rcases Finset.mem_union.mp (hI.symm ▸ Finset.mem_univ r) with hr₁ | hr₂
    · exact Or.inl ((Finset.subset_biUnion_of_mem Z hr₁).trans Finset.subset_union_right)
    · exact Or.inr (hdisj.symm.mono_left
        ((Finset.subset_biUnion_of_mem Z hr₂).trans Finset.subset_union_right))

/-- **Lemma 1 (`Cluster_lemma`, Eq. `decomp_sets` partition form)**: if `{1, ..., m}` partitions
into `I₁ ⊔ I₂` such that `X ∪ ⋃_{r ∈ I₁} Z_r` and `Y ∪ ⋃_{r ∈ I₂} Z_r` are disjoint, then the
doubled-space trace vanishes. -/
theorem cluster_lemma {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ X Y : Finset L} {m : ℕ} {Z : Fin m → Finset L}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hZ : ∀ r, Z r ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ)
    (O_Z : ∀ r, Matrix (Z r → S) (Z r → S) ℂ)
    (hdecomp : ∃ I₁ I₂ : Finset (Fin m), Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = Finset.univ ∧
      Disjoint (X ∪ I₁.biUnion Z) (Y ∪ I₂.biUnion Z)) :
    ((List.ofFn fun r ↦ liftPlus (inclusion (hZ r) (O_Z r))).prod *
      liftLeft (inclusion hX O_X) * liftMinus (inclusion hY O_Y)).trace = 0 :=
  cluster_lemma_of_cut hX hY hZ O_X O_Y O_Z ((cluster_cut_iff_partition X Y Z).mpr hdecomp)

/-- **Lemma 1 (`Cluster_lemma`, permutation form matching Eq. `decomp_sets`)**: if some ordering
`σ : Perm (Fin m)` and split `s ≤ m` make `X ∪ ⋃_{k < s} Z_{σ(k)}` disjoint from
`Y ∪ ⋃_{k ≥ s} Z_{σ(k)}`, then the doubled-space trace vanishes. -/
theorem cluster_lemma_of_perm {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ X Y : Finset L} {m : ℕ} {Z : Fin m → Finset L}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hZ : ∀ r, Z r ⊆ Λ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ)
    (O_Z : ∀ r, Matrix (Z r → S) (Z r → S) ℂ)
    (hperm : ∃ (s : ℕ) (_ : s ≤ m) (σ : Equiv.Perm (Fin m)),
      Disjoint
        (X ∪ (Finset.univ.filter fun k : Fin m ↦ k.val < s).biUnion fun k ↦ Z (σ k))
        (Y ∪ (Finset.univ.filter fun k : Fin m ↦ s ≤ k.val).biUnion fun k ↦ Z (σ k))) :
    ((List.ofFn fun r ↦ liftPlus (inclusion (hZ r) (O_Z r))).prod *
      liftLeft (inclusion hX O_X) * liftMinus (inclusion hY O_Y)).trace = 0 := by
  obtain ⟨s, _, σ, hdisj⟩ := hperm
  have hU (t : Finset (Fin m)) : (t.image σ).biUnion Z = t.biUnion (fun k ↦ Z (σ k)) := by
    ext x; simp
  refine cluster_lemma hX hY hZ O_X O_Y O_Z
    ⟨(Finset.univ.filter fun k : Fin m ↦ k.val < s).image σ,
     (Finset.univ.filter fun k : Fin m ↦ s ≤ k.val).image σ, ?_, ?_, by rwa [hU, hU]⟩
  · rw [Finset.disjoint_left]; intro r hr₁ hr₂
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hr₂
    obtain rfl : k₁ = k₂ := σ.injective heq.symm
    have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2; omega
  · ext r; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact (Nat.lt_or_ge (σ.symm r).val s).elim (fun h ↦ Or.inl ⟨_, h, σ.apply_symm_apply r⟩)
      (fun h ↦ Or.inr ⟨_, h, σ.apply_symm_apply r⟩)

end ClusterLemma

/-! ### Section 2: Extensivity of Long-Range Interactions (Eq. `extensive_cond`) -/

section Extensivity

/-- Boundary interaction Hamiltonian
$\widehat{H_L} = \sum_{Z \subseteq \Lambda : Z \cap L \neq \emptyset} h_Z$
for a region `L` inside `Λ`. -/
def boundaryInteraction {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ L : Finset (Site D)) :
    Matrix (Λ → S) (Λ → S) ℂ :=
  ∑ Z ∈ Λ.powerset.attach.filter (fun Z : Λ.powerset ↦ ¬Disjoint (Z : Finset (Site D)) L),
    inclusion (Finset.mem_powerset.mp Z.2) (Φ Z)

/-- Definitional expansion of `boundaryInteraction`. -/
theorem boundaryInteraction_def {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ L : Finset (Site D)) :
    boundaryInteraction Φ Λ L =
      ∑ Z ∈ Λ.powerset.attach.filter (fun Z : Λ.powerset ↦ ¬Disjoint (Z : Finset (Site D)) L),
        inclusion (Finset.mem_powerset.mp Z.2) (Φ Z) := by rfl

/-- Inclusion of local algebras does not increase the $\ell^2$ operator norm. -/
theorem norm_inclusion_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ₁ Λ₂ : Finset L} (h : Λ₁ ⊆ Λ₂) (x : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) :
    ‖inclusion h x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (inclusion h : _ →⋆ₐ[ℂ] _) x

/-- General boundary-interaction operator norm bound in terms of `Λ ∩ L`:
`‖boundaryInteraction Φ Λ L‖ ≤ g * ((Λ ∩ L).card : ℝ)`. -/
theorem norm_boundaryInteraction_le_inter {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ L : Finset (Site D)}
    {g α : ℝ} (hDecay : HasPowerLawDecay Φ Λ g α) :
    ‖boundaryInteraction Φ Λ L‖ ≤ g * ((Λ ∩ L).card : ℝ) := by
  rw [boundaryInteraction_def]
  calc ‖∑ Z ∈ Λ.powerset.attach.filter
        (fun Z : Λ.powerset ↦ ¬Disjoint (Z : Finset (Site D)) L),
        inclusion (Finset.mem_powerset.mp Z.2) (Φ Z)‖
      ≤ ∑ Z ∈ Λ.powerset.attach.filter
          (fun Z : Λ.powerset ↦ ¬Disjoint (Z : Finset (Site D)) L), ‖Φ Z‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ ↦ norm_inclusion_le _ _)
    _ = ∑ Z ∈ Λ.powerset with ¬Disjoint Z L, ‖Φ Z‖ := by
        rw [Finset.sum_filter, Finset.sum_filter]
        exact Finset.sum_attach Λ.powerset fun Z ↦ if ¬Disjoint Z L then ‖Φ Z‖ else 0
    _ ≤ ∑ Z ∈ Λ.powerset with ¬Disjoint Z L, ∑ i ∈ Λ ∩ L, (if i ∈ Z then ‖Φ Z‖ else 0) := by
        refine Finset.sum_le_sum fun Z hZ ↦ ?_
        obtain ⟨i, hiZ, hiL⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hZ).2
        simpa [hiZ] using Finset.single_le_sum (f := fun j ↦ if j ∈ Z then ‖Φ Z‖ else 0)
          (fun j _ ↦ by split_ifs <;> positivity)
          (Finset.mem_inter.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1 hiZ, hiL⟩)
    _ = ∑ i ∈ Λ ∩ L, ∑ Z ∈ Λ.powerset with ¬Disjoint Z L, (if i ∈ Z then ‖Φ Z‖ else 0) :=
        Finset.sum_comm
    _ ≤ ∑ i ∈ Λ ∩ L, ∑ Z ∈ Λ.powerset with i ∈ Z, ‖Φ Z‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_filter, Finset.sum_filter]
        exact Finset.sum_le_sum fun Z _ ↦ by
          by_cases h1 : ¬Disjoint Z L <;> by_cases h2 : i ∈ Z <;> simp [h1, h2, norm_nonneg]
    _ ≤ ∑ _i ∈ Λ ∩ L, g :=
        Finset.sum_le_sum fun i hi ↦ hDecay.sum_norm_mem_le (Finset.mem_inter.mp hi).1
    _ = g * ((Λ ∩ L).card : ℝ) := by simp [mul_comm]

/-- **Eq. (`extensive_cond`)**: for any `L ⊆ Λ`, `‖boundaryInteraction Φ Λ L‖ ≤ g * (L.card : ℝ)`.
-/
theorem norm_boundaryInteraction_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ L : Finset (Site D)}
    {g α : ℝ} (hL : L ⊆ Λ) (hDecay : HasPowerLawDecay Φ Λ g α) :
    ‖boundaryInteraction Φ Λ L‖ ≤ g * (L.card : ℝ) := by
  simpa [Finset.inter_eq_right.mpr hL] using norm_boundaryInteraction_le_inter (L := L) hDecay

/-- Boundary-interaction norm bound for arbitrary `L` when `0 ≤ g`. -/
theorem norm_boundaryInteraction_le_of_nonneg {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ L : Finset (Site D)}
    {g α : ℝ} (hg : 0 ≤ g) (hDecay : HasPowerLawDecay Φ Λ g α) :
    ‖boundaryInteraction Φ Λ L‖ ≤ g * (L.card : ℝ) :=
  (norm_boundaryInteraction_le_inter (L := L) hDecay).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) hg)

/-- Decomposition `H - H_{L^c} = \widehat{H_L}` of the local Hamiltonian minus its complement
restriction into `boundaryInteraction`. -/
theorem localHamiltonian_sub_sdiff {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ L : Finset (Site D)) :
    Φ.localHamiltonian Λ - inclusion Finset.sdiff_subset (Φ.localHamiltonian (Λ \ L)) =
      boundaryInteraction Φ Λ L := by
  rw [Φ.localHamiltonian_eq_inclusion_add Finset.sdiff_subset, add_sub_cancel_left,
    boundaryInteraction_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext Z; simp only [Finset.mem_filter, Finset.mem_attach, true_and]
  have hZΛ : (Z : Finset (Site D)) ⊆ Λ := Finset.mem_powerset.mp Z.2
  rw [not_iff_not, Finset.subset_sdiff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hZΛ, h⟩⟩

/-- **Eq. (`extensive_cond`)**: for `L ⊆ Λ`, `‖H - H_{L^c}‖ ≤ g |L|`. -/
theorem norm_localHamiltonian_sub_sdiff_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ L : Finset (Site D)}
    {g α : ℝ} (hL : L ⊆ Λ) (hDecay : HasPowerLawDecay Φ Λ g α) :
    ‖Φ.localHamiltonian Λ - inclusion Finset.sdiff_subset (Φ.localHamiltonian (Λ \ L))‖ ≤
      g * (L.card : ℝ) := by
  rw [localHamiltonian_sub_sdiff]; exact norm_boundaryInteraction_le hL hDecay

end Extensivity

/-! ### Section 3: Lemma 2 (`productlemma`) and Coupling Chain Bounds -/

section ProductLemma

private lemma add_rpow_le_two_rpow_sub_one_mul {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα : 1 ≤ α) : (x + y) ^ α ≤ 2 ^ (α - 1) * (x ^ α + y ^ α) := by
  have hconv : ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ^ α ≤
      (1 / 2 : ℝ) * x ^ α + (1 / 2 : ℝ) * y ^ α := by
    simpa [smul_eq_mul] using (convexOn_rpow hα).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
      (by norm_num) (by norm_num) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ 2 ^ α)
  have hlhs : (2 : ℝ) ^ α * ((1 / 2 * x + 1 / 2 * y) ^ α) = (x + y) ^ α := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]; ring_nf
  have hrhs : (2 : ℝ) ^ α * (1 / 2 * x ^ α + 1 / 2 * y ^ α) =
      2 ^ (α - 1) * (x ^ α + y ^ α) := by rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  linarith

private lemma sum_inv_one_add_dist_rpow_mul_le {D : ℕ} {Λ : Finset (Site D)} {α : ℝ}
    (hα : 1 ≤ α) {i k : Site D} (hi : i ∈ Λ) (hk : k ∈ Λ) :
    ∑ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α) * (1 + (manhattanDist j k : ℝ)) ^ (-α) ≤
      (2 ^ α * maxSiteDecaySum Λ α) / (1 + (manhattanDist i k : ℝ)) ^ α := by
  rw [le_div_iff₀ (by positivity : 0 < (1 + (manhattanDist i k : ℝ)) ^ α), Finset.sum_mul]
  have hterm : ∀ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α) *
      (1 + (manhattanDist j k : ℝ)) ^ (-α) * (1 + (manhattanDist i k : ℝ)) ^ α ≤
      2 ^ (α - 1) * ((1 + (manhattanDist i j : ℝ)) ^ (-α) +
        (1 + (manhattanDist k j : ℝ)) ^ (-α)) := by
    intro j _
    set x : ℝ := 1 + (manhattanDist i j : ℝ); set y : ℝ := 1 + (manhattanDist j k : ℝ)
    have hx_pos : 0 < x := by positivity
    have hy_pos : 0 < y := by positivity
    have htri : 1 + (manhattanDist i k : ℝ) ≤ x + y := by
      have ht : (manhattanDist i k : ℝ) ≤ (manhattanDist i j : ℝ) + (manhattanDist j k : ℝ) := by
        exact_mod_cast manhattanDist_triangle i j k
      dsimp [x, y]; linarith
    have hid : (x ^ α * y ^ α)⁻¹ * (x ^ α + y ^ α) = x ^ (-α) + y ^ (-α) := by
      rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hy_pos.le]
      field_simp [(Real.rpow_pos_of_pos hx_pos α).ne', (Real.rpow_pos_of_pos hy_pos α).ne']; ring
    calc x ^ (-α) * y ^ (-α) * (1 + (manhattanDist i k : ℝ)) ^ α
        ≤ (x ^ α * y ^ α)⁻¹ * (2 ^ (α - 1) * (x ^ α + y ^ α)) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hy_pos.le, mul_inv]
          exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) htri
            (zero_le_one.trans hα)).trans (add_rpow_le_two_rpow_sub_one_mul
              hx_pos.le hy_pos.le hα)) (by positivity)
      _ = 2 ^ (α - 1) * ((1 + (manhattanDist i j : ℝ)) ^ (-α) +
            (1 + (manhattanDist k j : ℝ)) ^ (-α)) := by
          rw [mul_left_comm, hid]; simp [x, y, manhattanDist_comm j k]
  calc ∑ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α) * (1 + (manhattanDist j k : ℝ)) ^ (-α) *
        (1 + (manhattanDist i k : ℝ)) ^ α
      ≤ ∑ j ∈ Λ, 2 ^ (α - 1) * ((1 + (manhattanDist i j : ℝ)) ^ (-α) +
          (1 + (manhattanDist k j : ℝ)) ^ (-α)) := Finset.sum_le_sum hterm
    _ = 2 ^ (α - 1) * (siteInteractionSum Λ α i + siteInteractionSum Λ α k) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, siteInteractionSum_def,
          siteInteractionSum_def]
    _ ≤ 2 ^ (α - 1) * (maxSiteDecaySum Λ α + maxSiteDecaySum Λ α) := by
        gcongr <;> exact siteInteractionSum_le_maxSiteDecaySum α ‹_›
    _ = 2 ^ α * maxSiteDecaySum Λ α := by rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring

/-- Single-step site coupling sum bound: `∑ j ∈ Λ, pairCoupling Φ Λ i j ≤ g * maxSiteDecaySum Λ α`.
-/
theorem sum_pairCoupling_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)}
    {g α : ℝ} (hg : 0 ≤ g) (hDecay : HasPowerLawDecay Φ Λ g α) {i : Site D} (hi : i ∈ Λ) :
    ∑ j ∈ Λ, pairCoupling Φ Λ i j ≤ g * maxSiteDecaySum Λ α := by
  rw [hasPowerLawDecay_def] at hDecay
  calc ∑ j ∈ Λ, pairCoupling Φ Λ i j
      ≤ ∑ j ∈ Λ, g / (1 + (manhattanDist i j : ℝ)) ^ α :=
        Finset.sum_le_sum fun j hj ↦ hDecay i hi j hj
    _ = g * siteInteractionSum Λ α i := by
        rw [siteInteractionSum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, Real.rpow_neg (by positivity)]
    _ ≤ g * maxSiteDecaySum Λ α :=
        mul_le_mul_of_nonneg_left (siteInteractionSum_le_maxSiteDecaySum α hi) hg

/-- **Lemma 2 (`productlemma`, Eq. `twice`)**: two-step convolution bound for `pairCoupling` under
power-law decay with `1 ≤ α`. -/
theorem sum_pairCoupling_mul_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)}
    {g α : ℝ} (hα : 1 ≤ α) (hg : 0 ≤ g) (hDecay : HasPowerLawDecay Φ Λ g α)
    {i k : Site D} (hi : i ∈ Λ) (hk : k ∈ Λ) :
    ∑ j ∈ Λ, pairCoupling Φ Λ i j * pairCoupling Φ Λ j k ≤
      g ^ 2 * (2 ^ α * maxSiteDecaySum Λ α) / (1 + (manhattanDist i k : ℝ)) ^ α := by
  rw [hasPowerLawDecay_def] at hDecay
  calc ∑ j ∈ Λ, pairCoupling Φ Λ i j * pairCoupling Φ Λ j k
      ≤ ∑ j ∈ Λ, g ^ 2 * ((1 + (manhattanDist i j : ℝ)) ^ (-α) *
          (1 + (manhattanDist j k : ℝ)) ^ (-α)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have h1 := (hDecay i hi j hj).trans_eq
          (by rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)])
        have h2 := (hDecay j hj k hk).trans_eq
          (by rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)])
        linarith [mul_le_mul h1 h2 (pairCoupling_nonneg Φ Λ j k) (by positivity)]
    _ = g ^ 2 * ∑ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α) *
          (1 + (manhattanDist j k : ℝ)) ^ (-α) := (Finset.mul_sum _ _ _).symm
    _ ≤ g ^ 2 * ((2 ^ α * maxSiteDecaySum Λ α) / (1 + (manhattanDist i k : ℝ)) ^ α) :=
        mul_le_mul_of_nonneg_left (sum_inv_one_add_dist_rpow_mul_le hα hi hk) (sq_nonneg g)
    _ = g ^ 2 * (2 ^ α * maxSiteDecaySum Λ α) / (1 + (manhattanDist i k : ℝ)) ^ α := by ring

/-- The site-pair coupling matrix `J` on `Λ` with entries `J_{i,j} = pairCoupling Φ Λ i j`. -/
def pairCouplingMatrix {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D)) : Matrix Λ Λ ℝ :=
  Matrix.of fun i j ↦ pairCoupling Φ Λ i.1 j.1

/-- Definitional expansion of `pairCouplingMatrix`. -/
theorem pairCouplingMatrix_def {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D)) :
    pairCouplingMatrix Φ Λ = Matrix.of fun i j ↦ pairCoupling Φ Λ i.1 j.1 := by rfl

@[simp, grind =]
theorem pairCouplingMatrix_apply {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D)) (i j : Λ) :
    pairCouplingMatrix Φ Λ i j = pairCoupling Φ Λ i.1 j.1 := by rfl

private lemma pow_pairCouplingMatrix_nonneg {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D)) :
    ∀ ℓ : ℕ, ∀ i j : Λ, 0 ≤ (pairCouplingMatrix Φ Λ ^ ℓ) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | ℓ + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_pairCouplingMatrix_nonneg Φ Λ ℓ i k) (pairCoupling_nonneg Φ Λ k.1 j.1)

/-- **Lemma 2 (`productlemma`, iterated bound)**: for `ℓ ≥ 1` and `1 ≤ α`,
`[J^ℓ]_{i,k} ≤ g^ℓ * (2^α * maxSiteDecaySum Λ α)^(ℓ - 1) / (1 + d_{i,k})^α`. -/
theorem chain_pairCoupling_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)}
    {g α : ℝ} (hα : 1 ≤ α) (hg : 0 ≤ g) (hDecay : HasPowerLawDecay Φ Λ g α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {i k : Site D} (hi : i ∈ Λ) (hk : k ∈ Λ) :
    (pairCouplingMatrix Φ Λ ^ ℓ) ⟨i, hi⟩ ⟨k, hk⟩ ≤
      g ^ ℓ * (2 ^ α * maxSiteDecaySum Λ α) ^ (ℓ - 1) / (1 + (manhattanDist i k : ℝ)) ^ α := by
  have hDecay' := hDecay; rw [hasPowerLawDecay_def] at hDecay'
  induction ℓ generalizing k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [pow_one] using hDecay' i hi k hk
    · have hu_nn : 0 ≤ 2 ^ α * maxSiteDecaySum Λ α := by
        have h1 := one_le_maxSiteDecaySum α ⟨i, hi⟩; positivity
      rw [pow_succ, Matrix.mul_apply]
      calc ∑ j : Λ, (pairCouplingMatrix Φ Λ ^ m) ⟨i, hi⟩ j * pairCouplingMatrix Φ Λ j ⟨k, hk⟩
          ≤ ∑ j : Λ, (g ^ m * (2 ^ α * maxSiteDecaySum Λ α) ^ (m - 1) *
                (1 + (manhattanDist i j.1 : ℝ)) ^ (-α)) *
              (g * (1 + (manhattanDist j.1 k : ℝ)) ^ (-α)) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul
              ((ih hm j.2).trans_eq (by rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]))
              ((hDecay' j.1 j.2 k hk).trans_eq
                (by rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]))
              (pairCoupling_nonneg Φ Λ j.1 k) (by positivity)
        _ = (g ^ (m + 1) * (2 ^ α * maxSiteDecaySum Λ α) ^ (m - 1)) *
              ∑ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α) *
                (1 + (manhattanDist j k : ℝ)) ^ (-α) := by
            rw [← Finset.sum_coe_sort Λ (fun j ↦ (1 + (manhattanDist i j : ℝ)) ^ (-α) *
              (1 + (manhattanDist j k : ℝ)) ^ (-α)), Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (g ^ (m + 1) * (2 ^ α * maxSiteDecaySum Λ α) ^ (m - 1)) *
              ((2 ^ α * maxSiteDecaySum Λ α) / (1 + (manhattanDist i k : ℝ)) ^ α) :=
            mul_le_mul_of_nonneg_left (sum_inv_one_add_dist_rpow_mul_le hα hi hk) (by positivity)
        _ = g ^ (m + 1) * (2 ^ α * maxSiteDecaySum Λ α) ^ m /
              (1 + (manhattanDist i k : ℝ)) ^ α := by
            rw [mul_div_assoc', mul_assoc, ← pow_succ, show (m - 1) + 1 = m by omega]

private def chainFinset {D : ℕ} (Λ : Finset (Site D)) (s : ℕ) (i₀ i_s : Site D) :
    Finset (Fin (s + 1) → Site D) :=
  (Fintype.piFinset fun _ : Fin (s + 1) ↦ Λ).filter (fun f ↦ f 0 = i₀ ∧ f (Fin.last s) = i_s)

private lemma prod_list_ofFn_matrix_eq_sum_chains {D : ℕ} (Λ : Finset (Site D)) :
    ∀ (s : ℕ) (w : Fin s → Site D → Site D → ℝ) {i₀ i_s : Site D}
      (hi₀ : i₀ ∈ Λ) (hi_s : i_s ∈ Λ),
      (List.ofFn fun r : Fin s ↦ Matrix.of fun i j : Λ ↦ w r i.1 j.1).prod ⟨i₀, hi₀⟩ ⟨i_s, hi_s⟩ =
        ∑ f ∈ chainFinset Λ s i₀ i_s, ∏ r : Fin s, w r (f r.castSucc) (f r.succ)
  | 0, w, i₀, i_s, hi₀, hi_s => by
    by_cases heq : i₀ = i_s
    · subst heq
      have hset : chainFinset Λ 0 i₀ i₀ = {fun _ ↦ i₀} := by
        ext f; simp only [chainFinset, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, hf0, _⟩ ↦ funext fun r ↦ Fin.eq_zero r ▸ hf0,
          fun h ↦ ⟨fun _ ↦ h ▸ hi₀, congrFun h 0, congrFun h 0⟩⟩
      simp [hset]
    · have hemp : chainFinset Λ 0 i₀ i_s = ∅ := by
        dsimp [chainFinset]
        exact Finset.filter_eq_empty_iff.mpr fun f _ ⟨h0, hs⟩ ↦ heq (h0.symm.trans hs)
      simp [hemp, Matrix.one_apply_ne (fun h ↦ heq (congrArg Subtype.val h) :
        (⟨i₀, hi₀⟩ : Λ) ≠ ⟨i_s, hi_s⟩)]
  | s + 1, w, i₀, i_s, hi₀, hi_s => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Matrix.mul_apply]
    let mid : (Fin (s + 2) → Site D) → ↥Λ :=
      fun f ↦ if h : f (Fin.last s).castSucc ∈ Λ then ⟨_, h⟩ else ⟨i₀, hi₀⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := chainFinset Λ (s + 1) i₀ i_s)
      (t := (Finset.univ : Finset ↥Λ)) (g := mid) (fun _ _ ↦ Finset.mem_univ _)
      (fun f ↦ ∏ r : Fin (s + 1), w r (f r.castSucc) (f r.succ))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [prod_list_ofFn_matrix_eq_sum_chains Λ s (fun r ↦ w r.castSucc) hi₀ c.2, Matrix.of_apply,
      Finset.sum_mul]
    refine Finset.sum_bij' (fun g _ ↦ Fin.snoc g i_s) (fun f _ ↦ Fin.init f)
      (fun g hg ↦ ?_) (fun f hf ↦ ?_) (fun g _ ↦ by simp) (fun f hf ↦ ?_) (fun g hg ↦ ?_)
    · obtain ⟨hgΛ, hg0, hgc⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        Fin.lastCases (by simpa using hi_s) (fun i ↦ by simpa using Fintype.mem_piFinset.mp hgΛ i)
          j, by simp [Fin.snoc, hg0], by simp⟩, ?_⟩
      simp [mid, show (Fin.snoc g i_s : Fin (s + 2) → Site D) (Fin.last s).castSucc = c.1 by
        simpa [Fin.snoc_castSucc] using hgc, c.2]
    · obtain ⟨hf, hfc⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfΛ, hf0, _⟩ := Finset.mem_filter.mp hf
      have hfmem := Fintype.mem_piFinset.mp hfΛ
      have hmid : f (Fin.last s).castSucc = c.1 := congrArg Subtype.val
        (by simpa [mid, hfmem (Fin.last s).castSucc] using hfc :
          (⟨f (Fin.last s).castSucc, hfmem _⟩ : ↥Λ) = c)
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hfmem i.castSucc, hf0, hmid⟩
    · obtain ⟨_, _, hfs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hf).1
      simpa [hfs] using Fin.snoc_init_self f
    · rw [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
        (Finset.mem_filter.mp hg).2.2]
      exact congrArg (· * _) (Finset.prod_congr rfl fun r _ ↦ by
        rw [Fin.snoc_castSucc, show r.castSucc.succ = r.succ.castSucc from Fin.ext rfl,
          Fin.snoc_castSucc])

private lemma prod_list_ofFn_update {M : Type*} [Monoid M] :
    ∀ {s : ℕ} (r₀ : Fin s) (J U : M),
      (List.ofFn fun r : Fin s ↦ if r = r₀ then U else J).prod =
        J ^ r₀.val * U * J ^ (s - 1 - r₀.val)
  | 0, r₀, _, _ => r₀.elim0
  | s + 1, r₀, J, U => by
    refine Fin.cases ?_ ?_ r₀
    · rw [List.ofFn_succ, List.prod_cons, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        show (List.ofFn fun r : Fin s ↦ if r.succ = 0 then U else J) = List.replicate s J by
          rw [← List.ofFn_const s J]; exact congrArg List.ofFn (funext fun r ↦
            ite_eq_right_iff.mpr fun h ↦ (Fin.succ_ne_zero r h).elim),
        List.prod_replicate]
      simp [pow_zero]
    · intro k
      rw [List.ofFn_succ, List.prod_cons,
        ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero k h.symm).elim),
        show (List.ofFn fun r : Fin s ↦ if r.succ = k.succ then U else J) =
          List.ofFn fun r : Fin s ↦ if r = k then U else J from
          congrArg List.ofFn (funext fun r ↦ by simp [Fin.succ_inj]),
        prod_list_ofFn_update k J U, Fin.val_succ]
      simp only [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ']
      exact congrArg (fun e ↦ J ^ (k.val + 1) * U * J ^ e) (by omega)

/-- Matrix power entry `(pairCouplingMatrix Φ Λ ^ s) ⟨i₀, hi₀⟩ ⟨i_s, hi_s⟩` equals the sum of
step-product weights over all length-`s` chains in `Λ` from `i₀` to `i_s`. -/
theorem pow_pairCouplingMatrix_eq_sum_chains {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (s : ℕ) {i₀ i_s : Site D} (hi₀ : i₀ ∈ Λ) (hi_s : i_s ∈ Λ) :
    (pairCouplingMatrix Φ Λ ^ s) ⟨i₀, hi₀⟩ ⟨i_s, hi_s⟩ =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin (s + 1) ↦ Λ).filter
          (fun f ↦ f 0 = i₀ ∧ f (Fin.last s) = i_s),
        ∏ r : Fin s, pairCoupling Φ Λ (f r.castSucc) (f r.succ) := by
  have h := prod_list_ofFn_matrix_eq_sum_chains Λ s (fun _ ↦ pairCoupling Φ Λ) hi₀ hi_s
  change _ = ∑ f ∈ chainFinset Λ s i₀ i_s, _
  rw [← h, show (List.ofFn fun _ : Fin s ↦ Matrix.of fun i j : Λ ↦ pairCoupling Φ Λ i.1 j.1) =
    List.replicate s (pairCouplingMatrix Φ Λ) from List.ofFn_const s (pairCouplingMatrix Φ Λ),
    List.prod_replicate]

private lemma chain_step_split_sum {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    {s : ℕ} (r₀ : Fin s) {i₀ i_s : Site D} (hi₀ : i₀ ∈ Λ) (hi_s : i_s ∈ Λ) :
    ∑ f ∈ chainFinset Λ s i₀ i_s,
      (∏ r ∈ Finset.univ.erase r₀, pairCoupling Φ Λ (f r.castSucc) (f r.succ)) =
      (∑ p₁ : Λ, (pairCouplingMatrix Φ Λ ^ r₀.val) ⟨i₀, hi₀⟩ p₁) *
        (∑ p₂ : Λ, (pairCouplingMatrix Φ Λ ^ (s - 1 - r₀.val)) p₂ ⟨i_s, hi_s⟩) := by
  let w : Fin s → Site D → Site D → ℝ := fun r x y ↦ if r = r₀ then 1 else pairCoupling Φ Λ x y
  let U : Matrix Λ Λ ℝ := Matrix.of fun _ _ ↦ 1
  have hwprod (f : Fin (s + 1) → Site D) :
      ∏ r ∈ Finset.univ.erase r₀, pairCoupling Φ Λ (f r.castSucc) (f r.succ) =
        ∏ r : Fin s, w r (f r.castSucc) (f r.succ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    simp only [w, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun r hr ↦
      (ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hr).1 h).elim).symm
  simp_rw [hwprod]
  rw [← prod_list_ofFn_matrix_eq_sum_chains Λ s w hi₀ hi_s]
  have hmat : (List.ofFn fun r : Fin s ↦ Matrix.of fun i j : Λ ↦ w r i.1 j.1) =
      List.ofFn fun r : Fin s ↦ if r = r₀ then U else pairCouplingMatrix Φ Λ :=
    congrArg List.ofFn (funext fun r ↦ by ext i j; by_cases hr : r = r₀ <;> simp [w, U, hr])
  rw [hmat, prod_list_ofFn_update r₀ (pairCouplingMatrix Φ Λ) U]
  simp only [Matrix.mul_apply, U, Matrix.of_apply, mul_one]; rw [← Finset.mul_sum]

private lemma sum_row_pow_pairCouplingMatrix_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)}
    {g α : ℝ} (hg : 0 ≤ g) (hDecay : HasPowerLawDecay Φ Λ g α) :
    ∀ (m : ℕ) (a : Λ), ∑ b : Λ, (pairCouplingMatrix Φ Λ ^ m) a b ≤ (g * maxSiteDecaySum Λ α) ^ m
  | 0, a => by simp [Matrix.one_apply]
  | m + 1, a => by
    have ih := sum_row_pow_pairCouplingMatrix_le hg hDecay m
    calc ∑ b : Λ, (pairCouplingMatrix Φ Λ ^ (m + 1)) a b
        = ∑ c : Λ, (pairCouplingMatrix Φ Λ ^ m) a c * ∑ b : Λ, pairCouplingMatrix Φ Λ c b := by
          simp_rw [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ c : Λ, (pairCouplingMatrix Φ Λ ^ m) a c) * (g * maxSiteDecaySum Λ α) := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left ?_ (pow_pairCouplingMatrix_nonneg Φ Λ m a c)
          simpa [← Finset.sum_coe_sort Λ] using sum_pairCoupling_le hg hDecay c.2
      _ ≤ (g * maxSiteDecaySum Λ α) ^ (m + 1) := by
          have hu := (one_le_maxSiteDecaySum α ⟨a.1, a.2⟩).trans' zero_le_one
          exact (mul_le_mul_of_nonneg_right (ih a) (mul_nonneg hg hu)).trans_eq (pow_succ _ _).symm

private lemma sum_col_pow_pairCouplingMatrix_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)}
    {g α : ℝ} (hg : 0 ≤ g) (hDecay : HasPowerLawDecay Φ Λ g α) (m : ℕ) (b : Λ) :
    ∑ a : Λ, (pairCouplingMatrix Φ Λ ^ m) a b ≤ (g * maxSiteDecaySum Λ α) ^ m := by
  have hT : (pairCouplingMatrix Φ Λ ^ m)ᵀ = pairCouplingMatrix Φ Λ ^ m := by
    rw [Matrix.transpose_pow]
    exact congrArg (· ^ m) (by ext i j; exact pairCoupling_comm Φ Λ j.1 i.1)
  have hsymm (a : Λ) : (pairCouplingMatrix Φ Λ ^ m) a b = (pairCouplingMatrix Φ Λ ^ m) b a := by
    conv_lhs => rw [← hT, Matrix.transpose_apply]
  simp_rw [hsymm]; exact sum_row_pow_pairCouplingMatrix_le hg hDecay m b

private lemma manhattanDist_chain_le {D : ℕ} :
    ∀ (s : ℕ) (f : Fin (s + 1) → Site D),
      manhattanDist (f 0) (f (Fin.last s)) ≤
        ∑ r : Fin s, manhattanDist (f r.castSucc) (f r.succ)
  | 0, f => by simp
  | s + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have htri := manhattanDist_triangle (f 0) (f (Fin.last s).castSucc) (f (Fin.last s).succ)
    have hinit : manhattanDist (f 0) (f (Fin.last s).castSucc) ≤
        ∑ r : Fin s, manhattanDist (f r.castSucc.castSucc) (f r.castSucc.succ) :=
      (manhattanDist_chain_le s (fun i ↦ f i.castSucc)).trans_eq
        (Finset.sum_congr rfl fun r _ ↦ congrArg (manhattanDist _) (congrArg f (Fin.ext rfl)))
    rw [← congrArg f (Fin.succ_last s)]; omega

private lemma exists_maxStep_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ X Y : Finset (Site D)}
    {g α : ℝ} (hα : 0 ≤ α) (hg : 0 ≤ g) (hDecay : HasPowerLawDecay Φ Λ g α)
    {s : ℕ} (hs : 1 ≤ s) {i₀ i_s : Site D} (hi₀X : i₀ ∈ X) (hi_sY : i_s ∈ Y)
    {f : Fin (s + 1) → Site D} (hf : f ∈ chainFinset Λ s i₀ i_s) :
    ∃ r₀ : Fin s, pairCoupling Φ Λ (f r₀.castSucc) (f r₀.succ) ≤
      g * (s : ℝ) ^ α / (1 + (setDist X Y : ℝ)) ^ α := by
  rw [hasPowerLawDecay_def] at hDecay
  obtain ⟨hfΛ, hf0, hfs⟩ := Finset.mem_filter.mp hf
  have hmem := Fintype.mem_piFinset.mp hfΛ
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hdist_sum : 1 + (setDist X Y : ℝ) ≤
      ∑ r : Fin s, (1 + (manhattanDist (f r.castSucc) (f r.succ) : ℝ)) := by
    have hch := manhattanDist_chain_le s f; rw [hf0, hfs] at hch
    have hreal : (setDist X Y : ℝ) ≤
        ∑ r : Fin s, (manhattanDist (f r.castSucc) (f r.succ) : ℝ) := by
      exact_mod_cast (setDist_le hi₀X hi_sY).trans hch
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs]
  have hexists : ∃ r₀ : Fin s,
      1 + (setDist X Y : ℝ) ≤ (s : ℝ) * (1 + (manhattanDist (f r₀.castSucc) (f r₀.succ) : ℝ)) := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun r _ ↦ hno r)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hlt; nlinarith
  obtain ⟨r₀, hr₀⟩ := hexists
  have hrpow := Real.rpow_le_rpow (by positivity) ((div_le_iff₀' hs_pos).mpr hr₀) hα
  rw [Real.div_rpow (by positivity) hs_pos.le] at hrpow
  refine ⟨r₀, (hDecay (f r₀.castSucc) (hmem _) (f r₀.succ) (hmem _)).trans ?_⟩
  exact (div_le_div_of_nonneg_left hg (div_pos (by positivity) (by positivity)) hrpow).trans_eq
    (by rw [div_div_eq_mul_div])

/-- **$2^\alpha$-free triangle-inequality max-step chain bound**: for `s ≥ 1`, `0 ≤ α`, `0 ≤ g`,
`i₀ ∈ X`, `i_s ∈ Y`, summing the length-`s` chain product over intermediate sites in `Λ` is
bounded by `s * s^α * g^s * (maxSiteDecaySum Λ α)^(s - 1) / (1 + setDist X Y)^α`. -/
theorem chain_pairCoupling_maxStep_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ X Y : Finset (Site D)}
    {g α : ℝ} (hα : 0 ≤ α) (hg : 0 ≤ g) (hDecay : HasPowerLawDecay Φ Λ g α)
    {s : ℕ} (hs : 1 ≤ s) {i₀ i_s : Site D} (hi₀X : i₀ ∈ X) (hi_sY : i_s ∈ Y) :
    ∑ f ∈ (Fintype.piFinset fun _ : Fin (s + 1) ↦ Λ).filter
        (fun f ↦ f 0 = i₀ ∧ f (Fin.last s) = i_s),
      ∏ r : Fin s, pairCoupling Φ Λ (f r.castSucc) (f r.succ) ≤
      s * (s : ℝ) ^ α * g ^ s * (maxSiteDecaySum Λ α) ^ (s - 1) /
        (1 + (setDist X Y : ℝ)) ^ α := by
  change ∑ f ∈ chainFinset Λ s i₀ i_s, _ ≤ _
  by_cases hmem : i₀ ∈ Λ ∧ i_s ∈ Λ
  · obtain ⟨hi₀Λ, hi_sΛ⟩ := hmem
    set B : ℝ := g * (s : ℝ) ^ α / (1 + (setDist X Y : ℝ)) ^ α
    have hB_nn : 0 ≤ B := by positivity
    have hterm : ∀ f ∈ chainFinset Λ s i₀ i_s,
        ∏ r : Fin s, pairCoupling Φ Λ (f r.castSucc) (f r.succ) ≤ ∑ r₀ : Fin s,
          (∏ r ∈ Finset.univ.erase r₀, pairCoupling Φ Λ (f r.castSucc) (f r.succ)) * B := by
      intro f hf
      obtain ⟨r₀, hr₀B⟩ := exists_maxStep_le hα hg hDecay hs hi₀X hi_sY hf
      change _ ≤ B at hr₀B
      have hsplit : ∏ r : Fin s, pairCoupling Φ Λ (f r.castSucc) (f r.succ) =
          (∏ r ∈ Finset.univ.erase r₀, pairCoupling Φ Λ (f r.castSucc) (f r.succ)) *
            pairCoupling Φ Λ (f r₀.castSucc) (f r₀.succ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), mul_comm]
      exact (hsplit.le.trans (mul_le_mul_of_nonneg_left hr₀B (Finset.prod_nonneg fun _ _ ↦
        pairCoupling_nonneg _ _ _ _))).trans (Finset.single_le_sum (f := fun r₁ : Fin s ↦
          (∏ r ∈ Finset.univ.erase r₁, pairCoupling Φ Λ (f r.castSucc) (f r.succ)) * B)
          (fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pairCoupling_nonneg _ _ _ _) hB_nn)
          (Finset.mem_univ r₀))
    calc ∑ f ∈ chainFinset Λ s i₀ i_s, ∏ r : Fin s, pairCoupling Φ Λ (f r.castSucc) (f r.succ)
        ≤ ∑ r₀ : Fin s, (∑ f ∈ chainFinset Λ s i₀ i_s,
            ∏ r ∈ Finset.univ.erase r₀, pairCoupling Φ Λ (f r.castSucc) (f r.succ)) * B := by
          refine (Finset.sum_le_sum hterm).trans_eq ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r₀ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ r₀ : Fin s, (g * maxSiteDecaySum Λ α) ^ (s - 1) * B := by
          refine Finset.sum_le_sum fun r₀ _ ↦ mul_le_mul_of_nonneg_right ?_ hB_nn
          rw [chain_step_split_sum Φ Λ r₀ hi₀Λ hi_sΛ]
          have hrow := sum_row_pow_pairCouplingMatrix_le hg hDecay r₀.val ⟨i₀, hi₀Λ⟩
          have hcol := sum_col_pow_pairCouplingMatrix_le hg hDecay (s - 1 - r₀.val) ⟨i_s, hi_sΛ⟩
          have hu := (one_le_maxSiteDecaySum α ⟨i₀, hi₀Λ⟩).trans' zero_le_one
          have hexp : r₀.val + (s - 1 - r₀.val) = s - 1 := by have := r₀.isLt; omega
          exact (mul_le_mul hrow hcol (Finset.sum_nonneg fun _ _ ↦
            pow_pairCouplingMatrix_nonneg _ _ _ _ _) (by positivity)).trans_eq
            (by rw [← pow_add, hexp])
      _ = s * (s : ℝ) ^ α * g ^ s * (maxSiteDecaySum Λ α) ^ (s - 1) /
            (1 + (setDist X Y : ℝ)) ^ α := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B,
            mul_pow]
          rw [show (s : ℝ) * (g ^ (s - 1) * maxSiteDecaySum Λ α ^ (s - 1) *
              (g * (s : ℝ) ^ α / (1 + (setDist X Y : ℝ)) ^ α)) =
            s * (s : ℝ) ^ α * (g ^ (s - 1) * g) * maxSiteDecaySum Λ α ^ (s - 1) /
              (1 + (setDist X Y : ℝ)) ^ α by ring, ← pow_succ, show (s - 1) + 1 = s by omega]
  · have hemp : chainFinset Λ s i₀ i_s = ∅ := Finset.filter_eq_empty_iff.mpr fun f hf ⟨hf0, hfs⟩ ↦
      hmem ⟨hf0 ▸ Fintype.mem_piFinset.mp hf 0, hfs ▸ Fintype.mem_piFinset.mp hf (Fin.last s)⟩
    have hu_nn : 0 ≤ maxSiteDecaySum Λ α := Λ.eq_empty_or_nonempty.elim
      (fun h ↦ by simp [h, maxSiteDecaySum_def])
      (fun h ↦ (one_le_maxSiteDecaySum α h).trans' zero_le_one)
    rw [hemp, Finset.sum_empty]; positivity

end ProductLemma

/-! ### Section 4: Lambert-$W$ Threshold Inequality and Erratum Counterexample -/

section LambertWThreshold

/-- Strict Lambert-$W$ lower bound: `1 / (1 + x) < Real.lambertW (1 / x)` for all `0 < x`. -/
theorem inv_one_add_lt_lambertW_inv {x : ℝ} (hx : 0 < x) :
    1 / (1 + x) < Real.lambertW (1 / x) := by
  have hx0 : -Real.exp (-1) ≤ 1 / x := (neg_nonpos.mpr (Real.exp_pos _).le).trans (by positivity)
  set t : ℝ := 1 / (1 + x)
  have ht_pos : 0 < t := by positivity
  have hexp : Real.exp t < (1 - t)⁻¹ := by
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [← inv_inv (Real.exp t), ← Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) (sub_pos.mpr ht1)).mpr
      (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht_pos.ne')])
  have hmul : t * Real.exp t < Real.lambertW (1 / x) * Real.exp (Real.lambertW (1 / x)) := by
    rw [Real.lambertW_mul_exp hx0]
    exact (mul_lt_mul_of_pos_left hexp ht_pos).trans_eq
      (by dsimp [t]; field_simp [show 1 + x ≠ 0 by linarith, hx.ne']; ring)
  by_contra hle; push Not at hle
  linarith [mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le ht_pos.le]

/-- Lambert-$W$ lower bound: `1 / (1 + x) ≤ Real.lambertW (1 / x)` for all `0 < x`. -/
theorem inv_one_add_le_lambertW_inv {x : ℝ} (hx : 0 < x) :
    1 / (1 + x) ≤ Real.lambertW (1 / x) := (inv_one_add_lt_lambertW_inv hx).le

/-- Strict Lambert-$W$ threshold chain: for all `1 ≤ u` (and in particular every `u > 1`),
`1 / (4 * u) < 1 / (1 + u * Real.exp 1) < W₀(1 / (u * Real.exp 1))`. -/
theorem inv_four_u_lt_lambertW {u : ℝ} (hu : 1 ≤ u) :
    1 / (4 * u) < 1 / (1 + u * Real.exp 1) ∧
      1 / (1 + u * Real.exp 1) < Real.lambertW (1 / (u * Real.exp 1)) := by
  have he := Real.exp_one_lt_d9
  exact ⟨one_div_lt_one_div_of_lt (by positivity) (by nlinarith),
    inv_one_add_lt_lambertW_inv (mul_pos (by linarith) (Real.exp_pos 1))⟩

/-- Lambert-$W$ threshold chain: for all `1 ≤ u`,
`1 / (4 * u) ≤ 1 / (1 + u * Real.exp 1) ∧ 1 / (1 + u * Real.exp 1) ≤ W₀(1 / (u * Real.exp 1))`.
-/
theorem inv_four_u_le_lambertW {u : ℝ} (hu : 1 ≤ u) :
    1 / (4 * u) ≤ 1 / (1 + u * Real.exp 1) ∧
      1 / (1 + u * Real.exp 1) ≤ Real.lambertW (1 / (u * Real.exp 1)) :=
  ⟨(inv_four_u_lt_lambertW hu).1.le, (inv_four_u_lt_lambertW hu).2.le⟩

/-- Strict Lambert-$W$ witness at `u = 1`: `1/(4·1) < 1/(1+e) < W₀(1/e)`. -/
theorem lambertW_inv_e_flipped_counterexample :
    1 / (4 * 1) < 1 / (1 + 1 * Real.exp 1) ∧
      1 / (1 + 1 * Real.exp 1) < Real.lambertW (1 / (1 * Real.exp 1)) := by
  simpa using inv_four_u_lt_lambertW le_rfl

/-- Threshold inverse-temperature lower bound: for a nonempty region `Λ` with `0 < g`
and `0 < k`, `1 / (8 * maxSiteDecaySum Λ α * g * k) ≤ β_c`. -/
theorem betaCrit_ge {D : ℕ} {Λ : Finset (Site D)} (hΛ : Λ.Nonempty) {g k α : ℝ}
    (hg : 0 < g) (hk : 0 < k) :
    1 / (8 * maxSiteDecaySum Λ α * g * k) ≤
      Real.lambertW (1 / (maxSiteDecaySum Λ α * Real.exp 1)) / (2 * g * k) := by
  have h1 := one_le_maxSiteDecaySum α hΛ
  have hdiv := div_le_div_of_nonneg_right ((inv_four_u_le_lambertW h1).1.trans
    (inv_four_u_le_lambertW h1).2) (by positivity : (0 : ℝ) ≤ 2 * g * k)
  rwa [show (1 / (4 * maxSiteDecaySum Λ α)) / (2 * g * k) =
    1 / (8 * maxSiteDecaySum Λ α * g * k) by
      field_simp [show maxSiteDecaySum Λ α ≠ 0 by linarith, hg.ne', hk.ne']; ring] at hdiv

end LambertWThreshold

end Papers.arxiv_2404_04172
