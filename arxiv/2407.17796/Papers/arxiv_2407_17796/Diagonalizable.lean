module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17796.Eigenbasis
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable

/-!
# Pairwise Orthogonality, Diagonalizability, and Eigenspace Multiplicities of $A_n$

Completes Theorem 1.3 (part (iii): pairwise orthogonality with respect to Kemp's weighted
inner product $\langle \cdot, \cdot \rangle_\pi$) and proves Theorem 1.1 of Srinivasan
(`arXiv:2407.17796v1`):

- Pairwise orthogonality `kempInner_eigenVec_eq_zero`: $\langle v_\alpha, v_\beta \rangle_\pi = 0$
  for $\alpha \neq \beta \in \mathcal{E}_q(n)$ when $\varphi > 0$.
- Diagonalizability `isDiagonalizable_weightedAdjMatrix`: for $\varphi > 0$, $A_n$ is
  diagonalizable over $\mathbb{C}$.
- Eigenspace multiplicities `finrank_eigenspaceA_eq_qBinom`: for $\varphi > 0$ and
  $0 \le k \le n$, $\dim_{\mathbb{C}} E_n(k) = \binom{n}{k}_q$.

## Main declarations

- `kempInner_eigenVec_eq_zero`: pairwise orthogonality of $\{v_\alpha \mid \alpha \in
  \mathcal{E}_q(n)\}$ under $\langle \cdot, \cdot \rangle_\pi$.
- `isDiagonalizable_weightedAdjMatrix`: diagonalizability of $A_n$ over $\mathbb{C}$ for
  $\varphi > 0$.
- `finrank_eigenspaceA_eq_qBinom`: eigenspace dimension formula $\dim_{\mathbb{C}} E_n(k) =
  \binom{n}{k}_q$.

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`), Sections 1 and 3:
- Theorem 1.3 (`\label{mt}`, part (iii), lines 270–281, 1071–1139):
  `kempInner_eigenVec_eq_zero`.
- Theorem 1.1 (`\label{ev}`, lines 213–218): `isDiagonalizable_weightedAdjMatrix`,
  `finrank_eigenspaceA_eq_qBinom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Papers.arxiv_2407_17796

section Orthogonality

private lemma eigenIndex_zero_eq_nil {F : Type*} [Field F] (α : EigenIndex F 0) : α = .nil := by
  cases α
  rfl

private lemma embedVecOp_mem_embedVecSubmodule {F : Type*} [Field F] (m : ℕ)
    (v : Submodule F (Fin m → F) → ℂ) :
    embedVecOp F m v ∈ embedVecSubmodule F m :=
  (range_embedVecOp F m).1 ▸ (⟨v, rfl⟩ : embedVecOp F m v ∈ (embedVecOp F m).range)

private lemma thetaOp_mem_isotypicOne {F : Type*} [Field F] (m : ℕ)
    (v : Submodule F (Fin m → F) → ℂ) :
    thetaOp F m v ∈ isotypicSubmodule F m 1 :=
  (range_thetaOp F m).1 ▸ (⟨v, rfl⟩ : thetaOp F m v ∈ (thetaOp F m).range)

variable (F : Type*) [Field F] [Fintype F]

private lemma kempInner_sub_left (n : ℕ) (φ : ℝ) (u₁ u₂ v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ (u₁ - u₂) v = kempInner F n φ u₁ v - kempInner F n φ u₂ v := by
  rw [kempInner_def, kempInner_def, kempInner_def]
  simp only [Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

private lemma kempInner_sub_right (n : ℕ) (φ : ℝ) (u v₁ v₂ : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ u (v₁ - v₂) = kempInner F n φ u v₁ - kempInner F n φ u v₂ := by
  rw [kempInner_def, kempInner_def, kempInner_def]
  simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma kempInner_sum_left {ι : Type*} (s : Finset ι) (n : ℕ) (φ : ℝ)
    (u : ι → Submodule F (Fin n → F) → ℂ) (v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ (∑ i ∈ s, u i) v = ∑ i ∈ s, kempInner F n φ (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [kempInner_def]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, kempInner_add_left, ih, Finset.sum_insert ha]

private lemma kempInner_sum_right {ι : Type*} (s : Finset ι) (n : ℕ) (φ : ℝ)
    (u : Submodule F (Fin n → F) → ℂ) (v : ι → Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ u (∑ i ∈ s, v i) = ∑ i ∈ s, kempInner F n φ u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [kempInner_def]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, kempInner_add_right, ih, Finset.sum_insert ha]

private lemma kempInner_embed_partial_eq_zero (n : ℕ) (φ : ℝ)
    {u v : Submodule F (Fin (n + 1) → F) → ℂ}
    (hu : u ∈ embedVecSubmodule F n) (hv : v ∈ partialVecSubmodule F n) :
    kempInner F (n + 1) φ u v = 0 := by
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  by_cases hX : X ≤ hyperplaneSubmodule F n
  · simp [hv X hX]
  · simp [hu X hX]

private lemma kempInner_unipotentVecOp (n : ℕ) (φ : ℝ) (g : UnipotentGroup F n)
    (u v : Submodule F (Fin (n + 1) → F) → ℂ) :
    kempInner F (n + 1) φ (unipotentVecOp F n g u) (unipotentVecOp F n g v) =
      kempInner F (n + 1) φ u v := by
  rw [kempInner_def, kempInner_def]
  refine Fintype.sum_equiv
    ⟨fun X : Submodule F (Fin (n + 1) → F) ↦ g⁻¹ • X,
     fun X : Submodule F (Fin (n + 1) → F) ↦ g • X,
     fun X ↦ smul_inv_smul g X, fun X ↦ inv_smul_smul g X⟩ _ _ fun X ↦ ?_
  rw [unipotentVecOp_apply, unipotentVecOp_apply]
  dsimp only [Equiv.coe_fn_mk]
  congr 2
  rw [kempWeight_def, kempWeight_def, finrank_unipotent_smul F g⁻¹ X]

private lemma star_mul_addChar_self {A : Type*} [AddGroup A] [Finite A]
    (χ : AddChar A ℂ) (a : A) : star (χ a) * χ a = 1 := by
  have _ := Fintype.ofFinite A
  have hpow : χ a ^ Fintype.card A = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnorm : ‖χ a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
    (by rw [← norm_pow, hpow, norm_one])
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

private lemma star_addChar_apply {A : Type*} [AddCommGroup A] [Finite A]
    (χ : AddChar A ℂ) (a : A) : star (χ a) = χ (-a) := by
  rw [AddChar.map_neg_eq_inv]
  exact (inv_eq_of_mul_eq_one_right (by simpa [mul_comm] using star_mul_addChar_self χ a)).symm

private lemma kempInner_real_smul_left (n : ℕ) (φ : ℝ) (r : ℝ)
    (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ (r • u) v = (r : ℂ) * kempInner F n φ u v := by
  have h : (r • u : Submodule F (Fin n → F) → ℂ) = (r : ℂ) • u := by
    ext X; simp [Complex.real_smul]
  rw [h, kempInner_smul_left, Complex.star_def, Complex.conj_ofReal]

private lemma kempInner_real_smul_right (n : ℕ) (φ : ℝ) (r : ℝ)
    (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ u (r • v) = (r : ℂ) * kempInner F n φ u v := by
  have h : (r • v : Submodule F (Fin n → F) → ℂ) = (r : ℂ) • v := by
    ext X; simp [Complex.real_smul]
  rw [h, kempInner_smul_right]

private lemma kempInner_isotypic_eq_zero_of_ne (n : ℕ) (φ : ℝ)
    {χ₁ χ₂ : AddChar (Fin n → F) ℂ} (hne : χ₁ ≠ χ₂)
    {u v : Submodule F (Fin (n + 1) → F) → ℂ}
    (hu : u ∈ isotypicSubmodule F n χ₁) (hv : v ∈ isotypicSubmodule F n χ₂) :
    kempInner F (n + 1) φ u v = 0 := by
  have hsum : (∑ g : UnipotentGroup F n,
      kempInner F (n + 1) φ (unipotentVecOp F n g u) (unipotentVecOp F n g v)) =
      (Fintype.card (UnipotentGroup F n) : ℂ) * kempInner F (n + 1) φ u v := by
    simp_rw [kempInner_unipotentVecOp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum0 : (∑ g : UnipotentGroup F n,
      kempInner F (n + 1) φ (unipotentVecOp F n g u) (unipotentVecOp F n g v)) = 0 := by
    have hterm : ∀ g : UnipotentGroup F n,
        kempInner F (n + 1) φ (unipotentVecOp F n g u) (unipotentVecOp F n g v) =
          (χ₂ - χ₁) ((unipotentIso F n).symm g).toAdd * kempInner F (n + 1) φ u v := fun g ↦ by
      rw [hu.2 g, hv.2 g, kempInner_smul_left, kempInner_smul_right, ← mul_assoc,
        mul_comm (star (χ₁ _)), star_addChar_apply, ← AddChar.sub_apply]
    simp_rw [hterm, ← Finset.sum_mul]
    have hchar0 : ∑ g : UnipotentGroup F n,
        (χ₂ - χ₁) ((unipotentIso F n).symm g).toAdd = 0 := by
      refine (Fintype.sum_equiv
        ((unipotentIso F n).symm.toEquiv.trans Multiplicative.toAdd) _ _ fun _ ↦ rfl).trans ?_
      exact AddChar.sum_eq_zero_of_ne_one (sub_ne_zero.mpr hne.symm)
    rw [hchar0, zero_mul]
  have hcard_ne : (Fintype.card (UnipotentGroup F n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp (hsum.symm.trans hsum0)).resolve_left hcard_ne

private lemma kempInner_embedVecOp {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F (n + 1) φ (embedVecOp F n u) (embedVecOp F n v) =
      (((1 + φ * (Fintype.card F : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * kempInner F n φ u v := by
  have hP : kempNorm F n φ ≠ 0 := (kempNorm_pos F hφ).ne'
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have h1q : 1 + φ * (Fintype.card F : ℝ) ^ n ≠ 0 := by positivity
  rw [vec_eq_sum_stdVec F u, vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, kempInner_sum_left, kempInner_sum_right,
    kempInner_smul_left, kempInner_smul_right, embedVecOp_stdVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
  by_cases hZW : Z = W
  · subst hZW
    rw [kempInner_stdVec_self, kempInner_stdVec_self]
    have hreal : kempWeight F (n + 1) φ (embedSubspace n Z) =
        (1 + φ * (Fintype.card F : ℝ) ^ n)⁻¹ * kempWeight F n φ Z := by
      rw [kempWeight_def, kempWeight_def, finrank_embedSubspace, kempNorm_succ]
      field_simp
    have hcomplex : (kempWeight F (n + 1) φ (embedSubspace n Z) : ℂ) =
        (((1 + φ * (Fintype.card F : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (kempWeight F n φ Z : ℂ) := by
      exact_mod_cast hreal
    rw [hcomplex]
    ring
  · have hne : embedSubspace n W ≠ embedSubspace n Z :=
      fun h ↦ hZW (embedSubspace_injective F n h).symm
    rw [kempInner_stdVec_of_ne F (n + 1) φ hne, kempInner_stdVec_of_ne F n φ (Ne.symm hZW),
      mul_zero, mul_zero, mul_zero]

private lemma kempInner_thetaOp {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F (n + 1) φ (thetaOp F n u) (thetaOp F n v) =
      ((φ * (Fintype.card F : ℝ) ^ n / (1 + φ * (Fintype.card F : ℝ) ^ n) : ℝ) : ℂ) *
        kempInner F n φ u v := by
  classical
  have hP : kempNorm F n φ ≠ 0 := (kempNorm_pos F hφ).ne'
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have h1q : 1 + φ * (Fintype.card F : ℝ) ^ n ≠ 0 := by positivity
  rw [vec_eq_sum_stdVec F u, vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, kempInner_sum_left, kempInner_sum_right,
    kempInner_smul_left, kempInner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
  simp only [thetaOp_stdVec, kempInner_sum_left, kempInner_sum_right, Finset.mul_sum]
  by_cases hZW : Z = W
  · subst hZW
    rw [kempInner_stdVec_self]
    let fib := geomFilter F (n + 1)
      (fun Y ↦ ¬ (Y ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n Y = Z)
    have hterm : ∀ Y ∈ fib, (kempWeight F (n + 1) φ Y : ℂ) =
        ((φ ^ (Module.finrank F Z + 1) *
          (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
            kempNorm F (n + 1) φ : ℝ) : ℂ) := fun Y hY ↦ by
      have hY' := (mem_geomFilter F).mp hY
      have h1 := (finrank_intersectHyperplane F ⟨Y, hY'.1⟩).1
      have h2 := finrank_partial_pos hY'.1
      change Module.finrank F (intersectHyperplane F n Y) = Module.finrank F Y - 1 at h1
      change 1 ≤ Module.finrank F Y at h2
      rw [hY'.2] at h1
      rw [kempWeight_def, show Module.finrank F Y = Module.finrank F Z + 1 by omega]
    have hcard : (fib.card : ℝ) = (Fintype.card F : ℝ) ^ (n - Module.finrank F Z) := by
      have hbij : fib ≃ {Z' : PartialSubspace F n // intersectHyperplane F n Z'.1 = Z} :=
        ⟨fun ⟨Y, hY⟩ ↦ ⟨⟨Y, ((mem_geomFilter F).mp hY).1⟩, ((mem_geomFilter F).mp hY).2⟩,
         fun ⟨Y', hY'⟩ ↦ ⟨Y'.1, (mem_geomFilter F).mpr ⟨Y'.2, hY'⟩⟩,
         fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
      rw [← Fintype.card_coe, Fintype.card_congr hbij, ← Nat.card_eq_fintype_card,
        card_partialEquivClass F Z, Nat.cast_pow]
    have hsum_eq :
        (∑ Y₂ ∈ fib, ∑ Y₁ ∈ fib,
          v Z * (star (u Z) * kempInner F (n + 1) φ (stdVec F Y₁) (stdVec F Y₂))) =
        (fib.card : ℂ) *
          (v Z * (star (u Z) *
            ((φ ^ (Module.finrank F Z + 1) *
              (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
                kempNorm F (n + 1) φ : ℝ) : ℂ))) := by
      have hinner_single : ∀ Y₂ ∈ fib,
          (∑ Y₁ ∈ fib, v Z * (star (u Z) * kempInner F (n + 1) φ (stdVec F Y₁) (stdVec F Y₂))) =
          v Z * (star (u Z) *
            ((φ ^ (Module.finrank F Z + 1) *
              (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
                kempNorm F (n + 1) φ : ℝ) : ℂ)) := fun Y₂ hY₂ ↦ by
        rw [Finset.sum_eq_single Y₂]
        · rw [kempInner_stdVec_self, hterm Y₂ hY₂]
        · intro Y₁ _ hne
          rw [kempInner_stdVec_of_ne F (n + 1) φ hne, mul_zero, mul_zero]
        · intro hm; exact absurd hY₂ hm
      rw [Finset.sum_congr rfl hinner_single, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hk : Module.finrank F Z ≤ n := by simpa using Submodule.finrank_le Z
    have hpow : (Fintype.card F : ℝ) ^ (n - Module.finrank F Z) *
        (Fintype.card F : ℝ) ^ Module.finrank F Z = (Fintype.card F : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hreal : (fib.card : ℝ) * (φ ^ (Module.finrank F Z + 1) *
        (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
          kempNorm F (n + 1) φ) =
        (φ * (Fintype.card F : ℝ) ^ n / (1 + φ * (Fintype.card F : ℝ) ^ n)) *
          kempWeight F n φ Z := by
      rw [hcard, kempWeight_def]
      have hchoose : (Module.finrank F Z + 1).choose 2 =
          (Module.finrank F Z).choose 2 + Module.finrank F Z := by
        simp [Nat.choose_succ_succ, Nat.choose_one_right]
        ring
      rw [hchoose, pow_succ, pow_add, kempNorm_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      calc (Fintype.card F : ℝ) ^ (n - Module.finrank F Z) *
            (φ ^ Module.finrank F Z * φ *
              ((Fintype.card F : ℝ) ^ (Module.finrank F Z).choose 2 *
                (Fintype.card F : ℝ) ^ Module.finrank F Z) *
              ((kempNorm F n φ)⁻¹ * (1 + φ * (Fintype.card F : ℝ) ^ n)⁻¹))
          = φ * ((Fintype.card F : ℝ) ^ (n - Module.finrank F Z) *
              (Fintype.card F : ℝ) ^ Module.finrank F Z) *
              (1 + φ * (Fintype.card F : ℝ) ^ n)⁻¹ *
              (φ ^ Module.finrank F Z *
                (Fintype.card F : ℝ) ^ (Module.finrank F Z).choose 2 *
                (kempNorm F n φ)⁻¹) := by ring
        _ = (φ * (Fintype.card F : ℝ) ^ n / (1 + φ * (Fintype.card F : ℝ) ^ n)) *
              (φ ^ Module.finrank F Z *
                (Fintype.card F : ℝ) ^ (Module.finrank F Z).choose 2 /
                kempNorm F n φ) := by
              rw [hpow, ← div_eq_mul_inv, ← div_eq_mul_inv]
    have hcomplex : ((fib.card : ℂ) * ((φ ^ (Module.finrank F Z + 1) *
        (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
          kempNorm F (n + 1) φ : ℝ) : ℂ)) =
        ((φ * (Fintype.card F : ℝ) ^ n / (1 + φ * (Fintype.card F : ℝ) ^ n) : ℝ) : ℂ) *
          (kempWeight F n φ Z : ℂ) := by
      exact_mod_cast hreal
    rw [mul_left_comm (fib.card : ℂ), mul_left_comm (fib.card : ℂ), hcomplex]
    ring
  · rw [kempInner_stdVec_of_ne F n φ (Ne.symm hZW), mul_zero, mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun Y₁ hY₁ ↦ Finset.sum_eq_zero fun Y₂ hY₂ ↦ ?_
    have hY₁' := (mem_geomFilter F).mp hY₁
    have hY₂' := (mem_geomFilter F).mp hY₂
    rw [kempInner_stdVec_of_ne F (n + 1) φ (fun h ↦ hZW (by rw [← hY₁'.2, ← hY₂'.2, h])),
      mul_zero, mul_zero]

private lemma kempInner_charSubspaceMap_schubertVecEquiv {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    (χ : NontrivialChar F (n + 1))
    (hk : Module.finrank F (uniqueHyperplaneOfChar F χ) = n)
    (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F (n + 2) φ
        (charSubspaceMap F χ (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk u))
        (charSubspaceMap F χ (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk v)) =
      ((φ * (Fintype.card F : ℝ) ^ (n + 1) /
        ((1 + φ * (Fintype.card F : ℝ) ^ n) *
          (1 + φ * (Fintype.card F : ℝ) ^ (n + 1))) : ℝ) : ℂ) *
        kempInner F n φ u v := by
  classical
  let Xχ := uniqueHyperplaneOfChar F χ
  have hP : kempNorm F n φ ≠ 0 := (kempNorm_pos F hφ).ne'
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have h1q1 : 1 + φ * (Fintype.card F : ℝ) ^ n ≠ 0 := by positivity
  have h1q2 : 1 + φ * (Fintype.card F : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [vec_eq_sum_stdVec F u, vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, kempInner_sum_left, kempInner_sum_right,
    kempInner_smul_left, kempInner_smul_right, schubertVecEquiv_stdVec,
    charSubspaceMap_stdVecSub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
  let Yz := (schubertSubmoduleMap Xχ hk Z).map Xχ.subtype
  let Yw := (schubertSubmoduleMap Xχ hk W).map Xχ.subtype
  have hYz_dim : Module.finrank F Yz = Module.finrank F Z := by
    have h1 : Module.finrank F ((schubertSubmoduleMap Xχ hk Z).map Xχ.subtype) =
        Module.finrank F (schubertSubmoduleMap Xχ hk Z) :=
      ((schubertSubmoduleMap Xχ hk Z).equivMapOfInjective
        Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq.symm
    have h2 : Module.finrank F (schubertSubmoduleMap Xχ hk Z) = Module.finrank F Z := by
      rw [schubertSubmoduleMap_apply]
      exact (Z.equivMapOfInjective (schubertEquiv Xχ hk).toLinearMap
        (schubertEquiv Xχ hk).injective).finrank_eq.symm
    exact h1.trans h2
  have hYz_le : Yz ≤ Xχ := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hstab_triv : ∀ s ∈ partialStab F (n + 1) (liftHatPartial F (n + 1) Yz),
      χ.1 ((unipotentIso F (n + 1)).symm s).toAdd = 1 := by
    intro s hs
    have hsX : s ∈ partialStab F (n + 1) (liftHatPartial F (n + 1) Xχ) :=
      partialStab_mono F ((embedSubspace_le_iff_liftHat_le F Yz Xχ).mp hYz_le) hs
    have hmemX : ((unipotentIso F (n + 1)).symm s).toAdd ∈ Xχ :=
      (mem_partialStab_liftHat_iff F Xχ _).mp (by simpa using hsX)
    exact (charProjOp_liftHat_ne_zero_iff F (n + 1) χ.1 Xχ).mp
      (uniqueHyperplaneOfChar_spec F χ).2.1 _ hmemX
  by_cases hZW : Z = W
  · subst hZW
    rw [kempInner_stdVec_self]
    let pZ := charProjOp F (n + 1) χ.1 (stdVec F (liftHat F (n + 1) Yz))
    have hpZ_val : ∀ X : Submodule F (Fin (n + 2) → F),
        pZ X =
          if ¬ (X ≤ hyperplaneSubmodule F (n + 1)) ∧ intersectHyperplane F (n + 1) X = Yz then
            ∑ g ∈ Finset.univ.filter (fun g : UnipotentGroup F (n + 1) ↦
              g • liftHat F (n + 1) Yz = X),
              star (χ.1 ((unipotentIso F (n + 1)).symm g).toAdd)
          else 0 := by
      intro X
      dsimp [pZ]
      rw [← liftHatPartial_coe, charProjOp_stdVec_partial, Finset.sum_apply]
      have hterm : ∀ g : UnipotentGroup F (n + 1),
          (star (χ.1 ((unipotentIso F (n + 1)).symm g).toAdd) •
            stdVec F (g • liftHatPartial F (n + 1) Yz).1) X =
          if g • liftHat F (n + 1) Yz = X then
            star (χ.1 ((unipotentIso F (n + 1)).symm g).toAdd)
          else 0 := fun g ↦ by
        rw [Pi.smul_apply, smul_eq_mul, unipotent_smul_partial_coe]
        by_cases hgX : g • liftHat F (n + 1) Yz = X
        · simp [hgX]
        · simp [hgX, Ne.symm hgX]
      simp_rw [hterm, ← Finset.sum_filter]
      split_ifs with hX
      · rfl
      · refine Finset.sum_eq_zero fun g hg ↦ ?_
        have hgX : g • liftHat F (n + 1) Yz = X := (Finset.mem_filter.mp hg).2
        exfalso
        apply hX
        refine ⟨?_, ?_⟩
        · rw [← hgX]
          exact (g • liftHatPartial F (n + 1) Yz).2
        · rw [← hgX, intersectHyperplane_smul, intersectHyperplane_liftHat]
    let orb := geomFilter F (n + 2)
      (fun X ↦ ¬ (X ≤ hyperplaneSubmodule F (n + 1)) ∧ intersectHyperplane F (n + 1) X = Yz)
    have hpZ_norm_sq : ∀ X ∈ orb,
        star (pZ X) * pZ X =
          ((Nat.card (partialStab F (n + 1) (liftHatPartial F (n + 1) Yz)) : ℂ)) ^ 2 := by
      intro X hX
      have hX' := (mem_geomFilter F).mp hX
      rw [hpZ_val X]
      simp only [hX', not_false_eq_true, and_self, ↓reduceIte]
      have horb : (⟨X, hX'.1⟩ : PartialSubspace F (n + 1)) ∈
          MulAction.orbit (UnipotentGroup F (n + 1)) (liftHatPartial F (n + 1) Yz) := by
        rw [orbit_partialSubspace_eq_equivClass, mem_partialEquivClass_iff,
          liftHatPartial_coe, intersectHyperplane_liftHat]
        exact hX'.2
      obtain ⟨g₀, hg₀⟩ := horb
      have hg₀' : g₀ • liftHat F (n + 1) Yz = X := congr_arg Subtype.val hg₀
      have hfib_val : ∀ g ∈ Finset.univ.filter (fun g : UnipotentGroup F (n + 1) ↦
          g • liftHat F (n + 1) Yz = X),
          star (χ.1 ((unipotentIso F (n + 1)).symm g).toAdd) =
            star (χ.1 ((unipotentIso F (n + 1)).symm g₀).toAdd) := by
        intro g hg
        have hg' : g • liftHat F (n + 1) Yz = X := (Finset.mem_filter.mp hg).2
        have hstab_mem : g₀⁻¹ * g ∈ partialStab F (n + 1) (liftHatPartial F (n + 1) Yz) :=
          Subtype.ext (by
            change (g₀⁻¹ * g) • liftHat F (n + 1) Yz = liftHat F (n + 1) Yz
            rw [mul_smul, hg', ← hg₀', inv_smul_smul])
        have hmul : g = g₀ * (g₀⁻¹ * g) := (mul_inv_cancel_left g₀ g).symm
        rw [hmul, iso_symm_toAdd_mul, AddChar.map_add_eq_mul, hstab_triv _ hstab_mem, mul_one]
      have hfib_card : (Finset.univ.filter (fun g : UnipotentGroup F (n + 1) ↦
          g • liftHat F (n + 1) Yz = X)).card =
          Nat.card (partialStab F (n + 1) (liftHatPartial F (n + 1) Yz)) := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        refine Fintype.card_congr
          ⟨fun ⟨g, hg⟩ ↦ ⟨g₀⁻¹ * g, Subtype.ext <| by
            have hg' : g • liftHat F (n + 1) Yz = X := (Finset.mem_filter.mp hg).2
            change (g₀⁻¹ * g) • liftHat F (n + 1) Yz = liftHat F (n + 1) Yz
            rw [mul_smul, hg', ← hg₀', inv_smul_smul]⟩,
           fun ⟨s, hs⟩ ↦ ⟨g₀ * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hs' : s • liftHat F (n + 1) Yz = liftHat F (n + 1) Yz := congr_arg Subtype.val hs
            rw [mul_smul, hs', hg₀']⟩⟩,
           fun ⟨g, _⟩ ↦ Subtype.ext (mul_inv_cancel_left g₀ g),
           fun ⟨s, _⟩ ↦ Subtype.ext (inv_mul_cancel_left g₀ s)⟩
      rw [Finset.sum_congr rfl hfib_val, Finset.sum_const, hfib_card, nsmul_eq_mul,
        star_mul', star_star]
      calc star (Nat.card (partialStab F (n + 1) (liftHatPartial F (n + 1) Yz)) : ℂ) *
              χ.1 ((unipotentIso F (n + 1)).symm g₀).toAdd *
              ((Nat.card (partialStab F (n + 1) (liftHatPartial F (n + 1) Yz)) : ℂ) *
                star (χ.1 ((unipotentIso F (n + 1)).symm g₀).toAdd))
          = ((Nat.card (partialStab F (n + 1) (liftHatPartial F (n + 1) Yz)) : ℂ)) ^ 2 *
              (star (χ.1 ((unipotentIso F (n + 1)).symm g₀).toAdd) *
                χ.1 ((unipotentIso F (n + 1)).symm g₀).toAdd) := by
              simp only [star_natCast]; ring
        _ = ((Nat.card (partialStab F (n + 1) (liftHatPartial F (n + 1) Yz)) : ℂ)) ^ 2 := by
              rw [star_mul_addChar_self, mul_one]
    have hinner_pZ : kempInner F (n + 2) φ pZ pZ =
        ∑ X ∈ orb,
          ((Nat.card (partialStab F (n + 1) (liftHatPartial F (n + 1) Yz)) : ℂ)) ^ 2 *
            (kempWeight F (n + 2) φ X : ℂ) := by
      rw [kempInner_def, ← Finset.sum_subset (Finset.subset_univ orb)]
      · refine Finset.sum_congr rfl fun X hX ↦ ?_
        rw [hpZ_norm_sq X hX]
      · intro X _ hXnot
        rw [mem_geomFilter] at hXnot
        simp [hpZ_val X, hXnot]
    have hstab_card : Nat.card (partialStab F (n + 1) (liftHatPartial F (n + 1) Yz)) =
        (Fintype.card F) ^ Module.finrank F Z := by
      have hstab_eq : partialStab F (n + 1) (liftHatPartial F (n + 1) Yz) ≃ Yz :=
        ⟨fun g ↦ ⟨((unipotentIso F (n + 1)).symm g.1).toAdd, by
          have hg := g.2
          rw [← (unipotentIso F (n + 1)).apply_symm_apply g.1] at hg
          exact (mem_partialStab_liftHat_iff F Yz _).mp hg⟩,
         fun a ↦ ⟨unipotentIso F (n + 1) (Multiplicative.ofAdd a.1),
           (mem_partialStab_liftHat_iff F Yz a.1).mpr a.2⟩,
         fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
      rw [Nat.card_congr hstab_eq, Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := F) (V := Yz), hYz_dim]
    have horb_card : orb.card = (Fintype.card F) ^ (n + 1 - Module.finrank F Z) := by
      have hbij : orb ≃
          {Z' : PartialSubspace F (n + 1) // intersectHyperplane F (n + 1) Z'.1 = Yz} :=
        ⟨fun ⟨X, hX⟩ ↦ ⟨⟨X, ((mem_geomFilter F).mp hX).1⟩, ((mem_geomFilter F).mp hX).2⟩,
         fun ⟨X', hX'⟩ ↦ ⟨X'.1, (mem_geomFilter F).mpr ⟨X'.2, hX'⟩⟩,
         fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
      rw [← Fintype.card_coe, Fintype.card_congr hbij, ← Nat.card_eq_fintype_card,
        card_partialEquivClass F Yz, hYz_dim]
    have horb_term : ∀ X ∈ orb, (kempWeight F (n + 2) φ X : ℂ) =
        ((φ ^ (Module.finrank F Z + 1) *
          (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
            kempNorm F (n + 2) φ : ℝ) : ℂ) := fun X hX ↦ by
      have hX' := (mem_geomFilter F).mp hX
      have h1 := (finrank_intersectHyperplane F ⟨X, hX'.1⟩).1
      have h2 := finrank_partial_pos hX'.1
      change Module.finrank F (intersectHyperplane F (n + 1) X) = Module.finrank F X - 1 at h1
      change 1 ≤ Module.finrank F X at h2
      rw [hX'.2, hYz_dim] at h1
      rw [kempWeight_def, show Module.finrank F X = Module.finrank F Z + 1 by omega]
    have hinner_val : kempInner F (n + 2) φ pZ pZ =
        (((Fintype.card F : ℝ) ^ (Module.finrank F Z)) ^ 2 *
          (Fintype.card F : ℝ) ^ (n + 1 - Module.finrank F Z) *
          (φ ^ (Module.finrank F Z + 1) *
            (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
              kempNorm F (n + 2) φ) : ℝ) := by
      rw [hinner_pZ, Finset.sum_congr rfl fun X hX ↦ by rw [horb_term X hX],
        Finset.sum_const, horb_card, hstab_card, nsmul_eq_mul]
      push_cast
      ring
    have hkZ : Module.finrank F Z ≤ n := by simpa using Submodule.finrank_le Z
    have hpowZ : (Fintype.card F : ℝ) ^ (n + 1 - Module.finrank F Z) *
        (Fintype.card F : ℝ) ^ Module.finrank F Z = (Fintype.card F : ℝ) ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hreal :
        (((Fintype.card F : ℝ) ^ Module.finrank F Z) ^ 2 *
          (Fintype.card F : ℝ) ^ (n + 1 - Module.finrank F Z) *
          (φ ^ (Module.finrank F Z + 1) *
            (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
              kempNorm F (n + 2) φ)) *
        (((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z) ^ 2 =
        (φ * (Fintype.card F : ℝ) ^ (n + 1) /
          ((1 + φ * (Fintype.card F : ℝ) ^ n) *
            (1 + φ * (Fintype.card F : ℝ) ^ (n + 1)))) *
          kempWeight F n φ Z := by
      rw [kempWeight_def]
      have hchoose : (Module.finrank F Z + 1).choose 2 =
          (Module.finrank F Z).choose 2 + Module.finrank F Z := by
        simp [Nat.choose_succ_succ, Nat.choose_one_right]
        ring
      rw [hchoose, pow_succ φ, pow_add (Fintype.card F : ℝ), kempNorm_succ, kempNorm_succ]
      have hinv_cancel : ((Fintype.card F : ℝ) ^ Module.finrank F Z) ^ 2 *
          (((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z) ^ 2 = 1 := by
        rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, one_pow]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
      calc (((Fintype.card F : ℝ) ^ Module.finrank F Z) ^ 2 *
              (Fintype.card F : ℝ) ^ (n + 1 - Module.finrank F Z) *
              (φ ^ Module.finrank F Z * φ *
                ((Fintype.card F : ℝ) ^ (Module.finrank F Z).choose 2 *
                  (Fintype.card F : ℝ) ^ Module.finrank F Z) *
                ((kempNorm F n φ)⁻¹ * (1 + φ * (Fintype.card F : ℝ) ^ n)⁻¹ *
                  (1 + φ * (Fintype.card F : ℝ) ^ (n + 1))⁻¹))) *
            (((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z) ^ 2
          = (((Fintype.card F : ℝ) ^ Module.finrank F Z) ^ 2 *
              (((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z) ^ 2) *
              (φ * ((Fintype.card F : ℝ) ^ (n + 1 - Module.finrank F Z) *
                (Fintype.card F : ℝ) ^ Module.finrank F Z) *
                ((1 + φ * (Fintype.card F : ℝ) ^ n)⁻¹ *
                  (1 + φ * (Fintype.card F : ℝ) ^ (n + 1))⁻¹)) *
              (φ ^ Module.finrank F Z *
                (Fintype.card F : ℝ) ^ (Module.finrank F Z).choose 2 *
                (kempNorm F n φ)⁻¹) := by ring
        _ = (φ * (Fintype.card F : ℝ) ^ (n + 1) *
              ((1 + φ * (Fintype.card F : ℝ) ^ n)⁻¹ *
                (1 + φ * (Fintype.card F : ℝ) ^ (n + 1))⁻¹)) *
              (φ ^ Module.finrank F Z *
                (Fintype.card F : ℝ) ^ (Module.finrank F Z).choose 2 *
                (kempNorm F n φ)⁻¹) := by rw [hinv_cancel, one_mul, hpowZ]
    have hcomplex :
        ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z : ℝ) : ℂ) *
          (star ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z : ℝ) : ℂ) *
            kempInner F (n + 2) φ pZ pZ) =
        ((φ * (Fintype.card F : ℝ) ^ (n + 1) /
          ((1 + φ * (Fintype.card F : ℝ) ^ n) *
            (1 + φ * (Fintype.card F : ℝ) ^ (n + 1))) : ℝ) : ℂ) *
          (kempWeight F n φ Z : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal, hinner_val]
      have hmul :
          ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z) *
            ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z) *
              (((Fintype.card F : ℝ) ^ Module.finrank F Z) ^ 2 *
                (Fintype.card F : ℝ) ^ (n + 1 - Module.finrank F Z) *
                (φ ^ (Module.finrank F Z + 1) *
                  (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
                    kempNorm F (n + 2) φ)))) =
          (φ * (Fintype.card F : ℝ) ^ (n + 1) /
            ((1 + φ * (Fintype.card F : ℝ) ^ n) *
              (1 + φ * (Fintype.card F : ℝ) ^ (n + 1)))) *
            kempWeight F n φ Z := by
        calc _ = (((Fintype.card F : ℝ) ^ Module.finrank F Z) ^ 2 *
              (Fintype.card F : ℝ) ^ (n + 1 - Module.finrank F Z) *
              (φ ^ (Module.finrank F Z + 1) *
                (Fintype.card F : ℝ) ^ (Module.finrank F Z + 1).choose 2 /
                  kempNorm F (n + 2) φ)) *
            (((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Z) ^ 2 := by ring
          _ = _ := hreal
      exact_mod_cast hmul
    have hdim_sub : Module.finrank F ((schubertSubmoduleMap Xχ hk Z)) = Module.finrank F Z := by
      rw [schubertSubmoduleMap_apply]
      exact (Z.equivMapOfInjective (schubertEquiv Xχ hk).toLinearMap
        (schubertEquiv Xχ hk).injective).finrank_eq.symm
    have hpZ_eq : (charProjOp F (n + 1) χ.1 (stdVec F (liftHat F (n + 1) Yz))) = pZ := rfl
    rw [hdim_sub, hpZ_eq, ← mul_left_comm (star (u Z)), hcomplex]
    ring
  · rw [kempInner_stdVec_of_ne F n φ (Ne.symm hZW), mul_zero, mul_zero, mul_zero]
    have hY_ne : Yw ≠ Yz := fun h ↦ hZW <|
      ((schubertSubmoduleMap Xχ hk).injective
        (Submodule.map_injective_of_injective (Submodule.subtype_injective Xχ) h)).symm
    simp only [← liftHatPartial_coe, charProjOp_stdVec_partial, kempInner_sum_left,
      kempInner_sum_right, kempInner_smul_left, kempInner_smul_right, Finset.mul_sum]
    refine Finset.sum_eq_zero fun g₁ _ ↦ Finset.sum_eq_zero fun g₂ _ ↦ ?_
    have hne_sub : (g₂ • liftHatPartial F (n + 1) Yw).1 ≠
        (g₁ • liftHatPartial F (n + 1) Yz).1 := by
      intro h
      apply hY_ne
      have hi1 := intersectHyperplane_smul F g₂ (liftHat F (n + 1) Yw)
      have hi2 := intersectHyperplane_smul F g₁ (liftHat F (n + 1) Yz)
      rw [intersectHyperplane_liftHat] at hi1 hi2
      rw [← hi1, ← hi2]
      exact congr_arg (intersectHyperplane F (n + 1)) h
    rw [kempInner_stdVec_of_ne F (n + 2) φ hne_sub]
    simp

/-- Part (iii) of Theorem 1.3: for $\varphi > 0$, the eigenbasis $\{v_\alpha \mid \alpha \in
\mathcal{E}_q(n)\}$ is pairwise orthogonal under Kemp's weighted inner product
$\langle \cdot, \cdot \rangle_\pi$. -/
theorem kempInner_eigenVec_eq_zero {φ : ℝ} (hφ : 0 < φ) {n : ℕ}
    {α β : EigenIndex F n} (hne : α ≠ β) :
    kempInner F n φ (eigenVec F φ α) (eigenVec F φ β) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h_zero_one : ∀ {m : ℕ} (hm : m < n) (α' β' : EigenIndex F m),
        kempInner F (m + 1) φ (eigenVec F φ (.zero α')) (eigenVec F φ (.one β')) = 0 := by
      intro m hm α' β'
      have h12 : kempInner F (m + 1) φ (embedVecOp F m (eigenVec F φ α'))
          (thetaOp F m (eigenVec F φ β')) = 0 :=
        kempInner_embed_partial_eq_zero F m φ
          (embedVecOp_mem_embedVecSubmodule m _) (thetaOp_mem_isotypicOne m _).1
      have h21 : kempInner F (m + 1) φ (thetaOp F m (eigenVec F φ α'))
          (embedVecOp F m (eigenVec F φ β')) = 0 := by
        rw [← kempInner_conj_symm,
          kempInner_embed_partial_eq_zero F m φ
            (embedVecOp_mem_embedVecSubmodule m _) (thetaOp_mem_isotypicOne m _).1,
          star_zero]
      by_cases hαβ : α' = β'
      · subst hαβ
        rw [eigenVec_zero, eigenVec_one, kempInner_add_left,
          kempInner_sub_right, kempInner_sub_right]
        simp only [kempInner_smul_left, kempInner_smul_right]
        rw [kempInner_embedVecOp F hφ (eigenVec F φ α') (eigenVec F φ α'),
          kempInner_thetaOp F hφ (eigenVec F φ α') (eigenVec F φ α'),
          h12, h21, mul_zero, mul_zero, sub_zero, zero_sub]
        have hk : nonzeroCount α' ≤ m := nonzeroCount_le α'
        have hpow : (Fintype.card F : ℝ) ^ nonzeroCount α' *
            (Fintype.card F : ℝ) ^ (m - nonzeroCount α') = (Fintype.card F : ℝ) ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hk]
        have hreal : (Fintype.card F : ℝ) ^ nonzeroCount α' *
            ((φ * (Fintype.card F : ℝ) ^ (m - nonzeroCount α')) *
              (1 + φ * (Fintype.card F : ℝ) ^ m)⁻¹) -
            (φ * (Fintype.card F : ℝ) ^ m / (1 + φ * (Fintype.card F : ℝ) ^ m)) = 0 := by
          calc (Fintype.card F : ℝ) ^ nonzeroCount α' *
                ((φ * (Fintype.card F : ℝ) ^ (m - nonzeroCount α')) *
                  (1 + φ * (Fintype.card F : ℝ) ^ m)⁻¹) -
                (φ * (Fintype.card F : ℝ) ^ m / (1 + φ * (Fintype.card F : ℝ) ^ m))
              = φ * ((Fintype.card F : ℝ) ^ nonzeroCount α' *
                  (Fintype.card F : ℝ) ^ (m - nonzeroCount α')) *
                  (1 + φ * (Fintype.card F : ℝ) ^ m)⁻¹ -
                φ * (Fintype.card F : ℝ) ^ m * (1 + φ * (Fintype.card F : ℝ) ^ m)⁻¹ := by
                  rw [div_eq_mul_inv]; ring
            _ = 0 := by rw [hpow, sub_self]
        have hcomplex :
            ((((Fintype.card F : ℝ) ^ nonzeroCount α' : ℝ) : ℂ) *
              (((φ * (Fintype.card F : ℝ) ^ (m - nonzeroCount α') : ℝ) : ℂ) *
                ((((1 + φ * (Fintype.card F : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
                  kempInner F m φ (eigenVec F φ α') (eigenVec F φ α'))) -
              ((φ * (Fintype.card F : ℝ) ^ m / (1 + φ * (Fintype.card F : ℝ) ^ m) : ℝ) : ℂ) *
                kempInner F m φ (eigenVec F φ α') (eigenVec F φ α')) = 0 := by
          have hcast :
              ((((Fintype.card F : ℝ) ^ nonzeroCount α' : ℝ) : ℂ) *
                (((φ * (Fintype.card F : ℝ) ^ (m - nonzeroCount α') : ℝ) : ℂ) *
                  (((1 + φ * (Fintype.card F : ℝ) ^ m)⁻¹ : ℝ) : ℂ)) -
                ((φ * (Fintype.card F : ℝ) ^ m / (1 + φ * (Fintype.card F : ℝ) ^ m) : ℝ) : ℂ)) =
              0 := by exact_mod_cast hreal
          calc _ = ((((Fintype.card F : ℝ) ^ nonzeroCount α' : ℝ) : ℂ) *
                  (((φ * (Fintype.card F : ℝ) ^ (m - nonzeroCount α') : ℝ) : ℂ) *
                    (((1 + φ * (Fintype.card F : ℝ) ^ m)⁻¹ : ℝ) : ℂ)) -
                  ((φ * (Fintype.card F : ℝ) ^ m /
                    (1 + φ * (Fintype.card F : ℝ) ^ m) : ℝ) : ℂ)) *
                  kempInner F m φ (eigenVec F φ α') (eigenVec F φ α') := by ring
            _ = 0 := by rw [hcast, zero_mul]
        simp only [Complex.star_def, Complex.conj_ofReal]
        linear_combination hcomplex
      · rw [eigenVec_zero, eigenVec_one, kempInner_add_left,
          kempInner_sub_right, kempInner_sub_right]
        simp only [kempInner_smul_left, kempInner_smul_right]
        rw [kempInner_embedVecOp F hφ (eigenVec F φ α') (eigenVec F φ β'),
          kempInner_thetaOp F hφ (eigenVec F φ α') (eigenVec F φ β'),
          ih m hm hαβ, h12, h21]
        simp
    have h_zero_char : ∀ {r : ℕ} (α' : EigenIndex F (r + 1)) (β' : EigenIndex F r)
        (χ : NontrivialChar F (r + 1)),
        kempInner F (r + 2) φ (eigenVec F φ (.zero α')) (eigenVec F φ (.char β' χ)) = 0 := by
      intro r α' β' χ
      have hmem_zero : eigenVec F φ (.zero α') ∈
          embedVecSubmodule F (r + 1) ⊔ isotypicSubmodule F (r + 1) 1 := by
        rw [eigenVec_zero]
        exact Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (embedVecOp_mem_embedVecSubmodule (r + 1) _))
          (thetaOp_mem_isotypicOne (r + 1) _)
      obtain ⟨u1, hu1, u2, hu2, heq⟩ := Submodule.mem_sup.mp hmem_zero
      have hβ_mem : eigenVec F φ (.char β' χ) ∈ isotypicSubmodule F (r + 1) χ.1 := by
        rw [eigenVec_char]
        exact (range_charSubspaceMap F χ).1 ▸ (⟨_, rfl⟩ : _ ∈ (charSubspaceMap F χ).range)
      rw [← heq, kempInner_add_left,
        kempInner_embed_partial_eq_zero F (r + 1) φ hu1 hβ_mem.1,
        kempInner_isotypic_eq_zero_of_ne F (r + 1) φ (Ne.symm χ.2) hu2 hβ_mem, add_zero]
    have h_one_char : ∀ {r : ℕ} (α' : EigenIndex F (r + 1)) (β' : EigenIndex F r)
        (χ : NontrivialChar F (r + 1)),
        kempInner F (r + 2) φ (eigenVec F φ (.one α')) (eigenVec F φ (.char β' χ)) = 0 := by
      intro r α' β' χ
      have hmem_one : eigenVec F φ (.one α') ∈
          embedVecSubmodule F (r + 1) ⊔ isotypicSubmodule F (r + 1) 1 := by
        rw [eigenVec_one]
        exact Submodule.sub_mem_sup
          (Submodule.smul_mem _ _ (embedVecOp_mem_embedVecSubmodule (r + 1) _))
          (thetaOp_mem_isotypicOne (r + 1) _)
      obtain ⟨u1, hu1, u2, hu2, heq⟩ := Submodule.mem_sup.mp hmem_one
      have hβ_mem : eigenVec F φ (.char β' χ) ∈ isotypicSubmodule F (r + 1) χ.1 := by
        rw [eigenVec_char]
        exact (range_charSubspaceMap F χ).1 ▸ (⟨_, rfl⟩ : _ ∈ (charSubspaceMap F χ).range)
      rw [← heq, kempInner_add_left,
        kempInner_embed_partial_eq_zero F (r + 1) φ hu1 hβ_mem.1,
        kempInner_isotypic_eq_zero_of_ne F (r + 1) φ (Ne.symm χ.2) hu2 hβ_mem, add_zero]
    cases α with
    | nil =>
      exact absurd (eigenIndex_zero_eq_nil β).symm hne
    | @zero m α' =>
      have hm : m < m + 1 := Nat.lt_succ_self m
      cases β with
      | zero β' =>
        have hne' : α' ≠ β' := fun h ↦ hne (congr_arg EigenIndex.zero h)
        rw [eigenVec_zero, eigenVec_zero, kempInner_add_left,
          kempInner_add_right, kempInner_add_right]
        simp only [kempInner_smul_left, kempInner_smul_right]
        have h12 : kempInner F (m + 1) φ (embedVecOp F m (eigenVec F φ α'))
            (thetaOp F m (eigenVec F φ β')) = 0 :=
          kempInner_embed_partial_eq_zero F m φ
            (embedVecOp_mem_embedVecSubmodule m _) (thetaOp_mem_isotypicOne m _).1
        have h21 : kempInner F (m + 1) φ (thetaOp F m (eigenVec F φ α'))
            (embedVecOp F m (eigenVec F φ β')) = 0 := by
          rw [← kempInner_conj_symm,
            kempInner_embed_partial_eq_zero F m φ
              (embedVecOp_mem_embedVecSubmodule m _) (thetaOp_mem_isotypicOne m _).1,
            star_zero]
        rw [kempInner_embedVecOp F hφ (eigenVec F φ α') (eigenVec F φ β'),
          kempInner_thetaOp F hφ (eigenVec F φ α') (eigenVec F φ β'),
          ih m hm hne', h12, h21]
        simp
      | one β' => exact h_zero_one hm α' β'
      | char β' χ => exact h_zero_char α' β' χ
    | @one m α' =>
      have hm : m < m + 1 := Nat.lt_succ_self m
      cases β with
      | zero β' =>
        rw [← kempInner_conj_symm, h_zero_one hm β' α', star_zero]
      | one β' =>
        have hne' : α' ≠ β' := fun h ↦ hne (congr_arg EigenIndex.one h)
        rw [eigenVec_one, eigenVec_one, kempInner_sub_left,
          kempInner_sub_right, kempInner_sub_right]
        simp only [kempInner_smul_left, kempInner_smul_right]
        have h12 : kempInner F (m + 1) φ (embedVecOp F m (eigenVec F φ α'))
            (thetaOp F m (eigenVec F φ β')) = 0 :=
          kempInner_embed_partial_eq_zero F m φ
            (embedVecOp_mem_embedVecSubmodule m _) (thetaOp_mem_isotypicOne m _).1
        have h21 : kempInner F (m + 1) φ (thetaOp F m (eigenVec F φ α'))
            (embedVecOp F m (eigenVec F φ β')) = 0 := by
          rw [← kempInner_conj_symm,
            kempInner_embed_partial_eq_zero F m φ
              (embedVecOp_mem_embedVecSubmodule m _) (thetaOp_mem_isotypicOne m _).1,
            star_zero]
        rw [kempInner_embedVecOp F hφ (eigenVec F φ α') (eigenVec F φ β'),
          kempInner_thetaOp F hφ (eigenVec F φ α') (eigenVec F φ β'),
          ih m hm hne', h12, h21]
        simp
      | char β' χ => exact h_one_char α' β' χ
    | @char m α' χ₁ =>
      cases β with
      | zero β' =>
        rw [← kempInner_conj_symm, h_zero_char β' α' χ₁, star_zero]
      | one β' =>
        rw [← kempInner_conj_symm, h_one_char β' α' χ₁, star_zero]
      | char β' χ₂ =>
        by_cases hχ : χ₁ = χ₂
        · subst hχ
          have hne' : α' ≠ β' := fun h ↦ hne (by subst h; rfl)
          rw [eigenVec_char, eigenVec_char]
          rw [kempInner_charSubspaceMap_schubertVecEquiv F hφ, ih m (by omega) hne', mul_zero]
        · have hα_mem : eigenVec F φ (.char α' χ₁) ∈ isotypicSubmodule F (m + 1) χ₁.1 := by
            rw [eigenVec_char]
            exact (range_charSubspaceMap F χ₁).1 ▸ (⟨_, rfl⟩ : _ ∈ (charSubspaceMap F χ₁).range)
          have hβ_mem : eigenVec F φ (.char β' χ₂) ∈ isotypicSubmodule F (m + 1) χ₂.1 := by
            rw [eigenVec_char]
            exact (range_charSubspaceMap F χ₂).1 ▸ (⟨_, rfl⟩ : _ ∈ (charSubspaceMap F χ₂).range)
          exact kempInner_isotypic_eq_zero_of_ne F (m + 1) φ (Subtype.coe_ne_coe.mpr hχ)
            hα_mem hβ_mem

end Orthogonality

section DiagonalizabilityAndMultiplicities

variable (F : Type*) [Field F] [Fintype F]

/-- First half of Theorem 1.1: for $\varphi > 0$, the weighted adjacency matrix $A_n$ is
diagonalizable over $\mathbb{C}$. -/
theorem isDiagonalizable_weightedAdjMatrix (n : ℕ) {φ : ℝ} (hφ : 0 < φ) :
    Matrix.IsDiagonalizable (weightedAdjMatrix F n φ) := by
  classical
  let b := basis_eigenVec F hφ n
  have hlin : Module.End.IsDiagonalizable (adjOp F n φ) :=
    b.isDiagonalizable_of_apply_eq_smul fun α ↦ by
      dsimp only [b]
      rw [basis_eigenVec_apply]
      exact adjOp_eigenVec F φ α
  have heq : (weightedAdjMatrix F n φ).toLin' = adjOp F n φ := by
    rw [adjOp_def]
    rfl
  rw [Matrix.isDiagonalizable_iff_isDiagonalizable_toLin', heq]
  exact hlin

/-- Second half of Theorem 1.1: for $\varphi > 0$ and $0 \le k \le n$, the eigenspace $E_n(k)$
of $A_n$ for the eigenvalue $\frac{\varphi q^{n-k} - q^k}{q - 1}$ has dimension
$\dim_{\mathbb{C}} E_n(k) = \binom{n}{k}_q$. -/
theorem finrank_eigenspaceA_eq_qBinom (n : ℕ) {φ : ℝ} (hφ : 0 < φ) {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (eigenspaceA F n φ (k : ℤ)) =
      QAnalogue.qBinom (Fintype.card F) n k := by
  classical
  rw [eigenspaceA_natCast F n φ hk]
  let b := basis_eigenVec F hφ n
  let vLevel : EigenIndexLevel F n k →
      Module.End.eigenspace (adjOp F n φ) (eigenval F n φ k : ℂ) := fun α ↦
    ⟨eigenVec F φ α.1, Module.End.mem_eigenspace_iff.mpr (by
      rw [adjOp_eigenVec, α.2])⟩
  have hv_li : LinearIndependent ℂ vLevel :=
    LinearIndependent.of_comp (Module.End.eigenspace (adjOp F n φ) (eigenval F n φ k : ℂ)).subtype
      ((linearIndependent_eigenVec F hφ n).comp Subtype.val Subtype.val_injective)
  have hv_sp : ⊤ ≤ Submodule.span ℂ (Set.range vLevel) := by
    intro w _
    have hw_rep := b.sum_repr w.1
    have hcoeff0 : ∀ α : EigenIndex F n, nonzeroCount α ≠ k → b.repr w.1 α = 0 := by
      intro α hne
      have heig : adjOp F n φ w.1 = (eigenval F n φ k : ℂ) • w.1 :=
        Module.End.mem_eigenspace_iff.mp w.2
      have hrepr_sum : ∀ s : Finset (EigenIndex F n),
          b.repr (∑ β ∈ s, b.repr w.1 β • adjOp F n φ (b β)) α =
            ∑ β ∈ s, b.repr w.1 β * b.repr (adjOp F n φ (b β)) α := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert β s hβ ihs =>
          rw [Finset.sum_insert hβ, map_add, map_smul, Finsupp.add_apply,
            Finsupp.smul_apply, smul_eq_mul, ihs, Finset.sum_insert hβ]
      have hlhs : b.repr (adjOp F n φ w.1) α =
          (eigenval F n φ (nonzeroCount α) : ℂ) * b.repr w.1 α := by
        conv_lhs => rw [← hw_rep]
        rw [map_sum]
        simp_rw [map_smul]
        rw [hrepr_sum, Finset.sum_eq_single α]
        · have hbα : adjOp F n φ (b α) = (eigenval F n φ (nonzeroCount α) : ℂ) • b α := by
            dsimp only [b]
            rw [basis_eigenVec_apply]
            exact adjOp_eigenVec F φ α
          rw [hbα, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same,
            smul_eq_mul, mul_one, mul_comm]
        · intro β _ hβα
          have hbβ : adjOp F n φ (b β) = (eigenval F n φ (nonzeroCount β) : ℂ) • b β := by
            dsimp only [b]
            rw [basis_eigenVec_apply]
            exact adjOp_eigenVec F φ β
          rw [hbβ, map_smul, Finsupp.smul_apply, b.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hβα), smul_eq_mul, mul_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ α) hm
      have hrhs : b.repr (adjOp F n φ w.1) α = (eigenval F n φ k : ℂ) * b.repr w.1 α := by
        rw [heig, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hlhs] at hrhs
      have hdiff : ((eigenval F n φ (nonzeroCount α) : ℂ) - (eigenval F n φ k : ℂ)) *
          b.repr w.1 α = 0 := by
        linear_combination hrhs
      refine (mul_eq_zero.mp hdiff).resolve_left fun h0 ↦ hne ?_
      have hreal : eigenval F n φ (nonzeroCount α) = eigenval F n φ k := by
        exact_mod_cast sub_eq_zero.mp h0
      exact eigenval_injective F hφ (nonzeroCount_le α) hk hreal
    have hw_in : w.1 ∈ (Submodule.span ℂ (Set.range vLevel)).map
        (Module.End.eigenspace (adjOp F n φ) (eigenval F n φ k : ℂ)).subtype := by
      rw [← hw_rep, ← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun α : EigenIndex F n ↦ nonzeroCount α = k))]
      · refine Submodule.sum_mem _ fun α hα ↦ ?_
        have hαk : nonzeroCount α = k := (Finset.mem_filter.mp hα).2
        refine Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨vLevel ⟨α, hαk⟩, ?_, ?_⟩)
        · exact Submodule.subset_span ⟨⟨α, hαk⟩, rfl⟩
        · dsimp only [vLevel, b]
          rw [basis_eigenVec_apply]
          rfl
      · intro α _ hαnot
        have hne : nonzeroCount α ≠ k := by simpa using hαnot
        simp [hcoeff0 α hne]
    obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw_in
    exact Subtype.ext huw ▸ hu
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hv_li hv_sp), card_eigenIndexLevel_eq_qBinom]

end DiagonalizabilityAndMultiplicities

end Papers.arxiv_2407_17796
