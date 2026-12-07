module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Papers.arxiv_2405_16319.Sufficiency.OnePoint
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Sufficiency of Shimorin Certificates for Complete Pick Pairs

This module formalizes Theorem 4.5 (generalsuff) in Section 4.2 of McCullough and Tsikalas,
*"The complete Pick property for pairs of kernels and Shimorin's factorization"*
(`arXiv:2405.16319`), under standard Lean axioms:

1. **Schur-complement Pick positivity and linear-dependence propagation under a Shimorin
   certificate**: `pickMatrix_schur_posSemidef_of_isShimorinCertificate` proves that a Shimorin
   certificate transfers positive semidefiniteness from `pickMatrix k ℓ z W` to the one-point
   Schur-complement Pick matrix `pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W`, and
   `eq_mul_of_hasShimorinCertificate_of_linearComb` establishes the non-circular dependence
   identity `k_{v_j} = (k x (v_j) / k x x) • k_x` whenever `ℓ_x = ∑ i, c i • ℓ_{v_i}` with
   `c j ≠ 0`.
2. **Sufficiency in the linearly independent `ℓ`-column case**:
   `isCompletePickPair_of_hasShimorinCertificate_of_linearIndependent` iterates the Parrott
   one-point extension (`exists_pickMatrix_snoc_posSemidef_iff`) across arbitrary finite supersets
   and passes to a global contractive matrix multiplier via Tychonoff compactness of entrywise
   closed balls.
3. **General sufficiency of Shimorin certificates**:
   `isCompletePickPair_of_hasShimorinCertificate` extracts a maximal linearly independent subset
   `Y ⊆ X` extending a maximal linearly independent subcollection of the interpolation nodes via
   Zorn's lemma (`exists_linearIndepOn_extension`), solves the restricted problem on `Y`, and
   extends the multiplier uniquely to `X` while preserving all initial interpolation values.

## Main declarations

* `Papers.arxiv_2405_16319.pickMatrix_schur_posSemidef_of_isShimorinCertificate`.
* `Papers.arxiv_2405_16319.isCompletePickPair_of_hasShimorinCertificate`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Theorem 4.5 (generalsuff), Eq. (4.5) (initial), Eq. (4.6) (final) (Section 4.2):
  `pickMatrix_schur_posSemidef_of_isShimorinCertificate`,
  `isCompletePickPair_of_hasShimorinCertificate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Schur-Complement Pick Positivity and Certificate Dependence Helpers -/

section CertificateHelpers

variable {X : Type*}

private lemma psd_re_diag_nonneg {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    0 ≤ (k x x).re := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1

private lemma psd_im_diag_zero {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    (k x x).im = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2

private lemma psd_re_diag_pos {k : X → X → ℂ} (hk : Matrix.PosSemidef k) {x : X}
    (hx : k x x ≠ 0) : 0 < (k x x).re :=
  lt_of_le_of_ne (psd_re_diag_nonneg hk x) fun h0 ↦
    hx (Complex.ext h0.symm (psd_im_diag_zero hk x))

private lemma psd_conj_apply {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (z w : X) :
    conj (k z w) = k w z := by
  simpa [RCLike.star_def] using hk.isHermitian.apply w z

private lemma isHermitian_matrixMultiplierDefect {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ) {N : ℕ}
    (Φ : X → Matrix (Fin N) (Fin N) ℂ) : (matrixMultiplierDefect k ℓ Φ).IsHermitian := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [Matrix.conjTranspose_apply, matrixMultiplierDefect_apply, RCLike.star_def,
    map_sub, map_mul, psd_conj_apply hℓ, psd_conj_apply hk]
  have h1 : conj ((1 : Matrix (Fin N) (Fin N) ℂ) s r) = (1 : Matrix (Fin N) (Fin N) ℂ) r s := by
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [Matrix.one_apply_ne hrs, Matrix.one_apply_ne (Ne.symm hrs)]
  have h2 : conj ((Φ b * (Φ a)ᴴ) s r) = (Φ a * (Φ b)ᴴ) r s := by
    simpa [RCLike.star_def, Matrix.conjTranspose_apply] using
      congrFun₂ (Matrix.conjTranspose_mul (Φ b) (Φ a)ᴴ) r s
  rw [h1, h2]

private lemma pickMatrix_dotProduct_mulVec {k ℓ : X → X → ℂ} {m N : ℕ}
    (z : Fin m → X) (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (c : Fin m × Fin N → ℂ) :
    star c ⬝ᵥ pickMatrix k ℓ z W *ᵥ c =
      (∑ p : Fin m × Fin N, ∑ q : Fin m × Fin N,
          conj (c p) * (ℓ (z p.1) (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2) * c q) -
        ∑ p : Fin m × Fin N, ∑ q : Fin m × Fin N,
          conj (c p) * (k (z p.1) (z q.1) * (W p.1 * (W q.1)ᴴ) p.2 q.2) * c q := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pickMatrix_apply]; ring

/-- If `p` is a Shimorin certificate for `(k, ℓ)` and `pickMatrix k ℓ z W` is positive semidefinite,
then for every `z_new : X` the one-point Schur-complement Pick matrix
`pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W` is positive semidefinite. -/
theorem pickMatrix_schur_posSemidef_of_isShimorinCertificate {k ℓ : X → X → ℂ}
    {p : X → X → X → ℂ} (hp : IsShimorinCertificate k ℓ p) (z_new : X)
    {n N : ℕ} {z : Fin n → X} {W : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hP : (pickMatrix k ℓ z W).PosSemidef) :
    (pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W).PosSemidef := by
  rcases (isShimorinCertificate_iff.mp hp) z_new with ⟨hp_psd, hℓ_psd, hk_psd⟩
  let D_ℓ : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
    Matrix.of fun a b ↦
      (schurKernel ℓ z_new (z a.1) (z b.1) - p z_new (z a.1) (z b.1) * ℓ (z a.1) (z b.1)) *
        (1 : Matrix (Fin N) (Fin N) ℂ) a.2 b.2
  let U : Matrix (Fin N) (Fin n × Fin N) ℂ := Matrix.of fun r a ↦ star (W a.1 a.2 r)
  let D_k : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
    Matrix.of fun a b ↦
      (p z_new (z a.1) (z b.1) * k (z a.1) (z b.1) - schurKernel k z_new (z a.1) (z b.1)) *
        (Uᴴ * U) a b
  let D_p : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
    Matrix.of fun a b ↦ pickMatrix k ℓ z W a b * p z_new (z a.1) (z b.1)
  have hDℓ : D_ℓ.PosSemidef :=
    posSemidef_mul' (hℓ_psd.submatrix (fun a : Fin n × Fin N ↦ z a.1))
      (Matrix.PosSemidef.one.submatrix Prod.snd)
  have hDk : D_k.PosSemidef :=
    posSemidef_mul' (hk_psd.submatrix (fun a : Fin n × Fin N ↦ z a.1))
      (Matrix.posSemidef_conjTranspose_mul_self U)
  have hDp : D_p.PosSemidef :=
    posSemidef_mul' hP (hp_psd.submatrix (fun a : Fin n × Fin N ↦ z a.1))
  have hdecomp : pickMatrix (schurKernel k z_new) (schurKernel ℓ z_new) z W =
      D_ℓ + D_k + D_p := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hUU : (Uᴴ * U) (i, a) (j, b) = (W i * (W j)ᴴ) a b := by
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [pickMatrix_apply, Matrix.add_apply, Matrix.of_apply, D_ℓ, D_k, D_p, hUU]
    ring
  exact hdecomp ▸ (hDℓ.add hDk).add hDp

private lemma eq_mul_of_hasShimorinCertificate_of_linearComb {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ) (hk_diag : ∀ x, k x x ≠ 0)
    (hsh : HasShimorinCertificate k ℓ) {p : ℕ} {v : Fin p → X}
    (hv_li : LinearIndependent ℂ (fun i (w : X) ↦ ℓ w (v i))) {x : X} {c : Fin p → ℂ}
    (hx_eq : ∀ w : X, ℓ w x = ∑ i : Fin p, c i * ℓ w (v i)) {j : Fin p} (hcj : c j ≠ 0) :
    ∀ w : X, k w (v j) = (k x (v j) / k x x) * k w x := by
  obtain ⟨P, hP_cert⟩ := hasShimorinCertificate_iff.mp hsh
  obtain ⟨δ, hδ_pos, hPick1⟩ := exists_pos_pickMatrix_single_posSemidef hk hℓ hv_li j
  let W : Fin p → Matrix (Fin 1) (Fin 1) ℂ :=
    fun i ↦ Matrix.of fun _ _ ↦ if i = j then (δ : ℂ) else 0
  have hSchur_pick := pickMatrix_schur_posSemidef_of_isShimorinCertificate hP_cert x hPick1
  let u : Fin p × Fin 1 → ℂ := fun q ↦ c q.1
  have hquad_nonneg :
      0 ≤ (star u ⬝ᵥ pickMatrix (schurKernel k x) (schurKernel ℓ x) v W *ᵥ u).re :=
    hSchur_pick.re_dotProduct_nonneg u
  have hℓ_vanish : ∑ a : Fin p, ∑ b : Fin p,
      conj (c a) * schurKernel ℓ x (v a) (v b) * c b = 0 := by
    have hsum_b (a : Fin p) : ∑ b : Fin p, ℓ (v a) (v b) * c b = ℓ (v a) x := by
      simpa only [mul_comm] using (hx_eq (v a)).symm
    have hsum_a : ∑ a : Fin p, conj (c a) * ℓ (v a) x = ℓ x x := by
      have h1 := congrArg (starRingEnd ℂ) (hx_eq x)
      simp only [map_sum, map_mul, psd_conj_apply hℓ] at h1; exact h1.symm
    have hpart1 : ∑ a : Fin p, ∑ b : Fin p, conj (c a) * ℓ (v a) (v b) * c b = ℓ x x := by
      calc ∑ a : Fin p, ∑ b : Fin p, conj (c a) * ℓ (v a) (v b) * c b
          = ∑ a : Fin p, conj (c a) * ∑ b : Fin p, ℓ (v a) (v b) * c b :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ℓ x x := by simp_rw [hsum_b]; exact hsum_a
    have hpart2 : ∑ a : Fin p, ∑ b : Fin p,
          conj (c a) * (ℓ (v a) x * ℓ x (v b) / ℓ x x) * c b = ℓ x x := by
      calc ∑ a : Fin p, ∑ b : Fin p, conj (c a) * (ℓ (v a) x * ℓ x (v b) / ℓ x x) * c b
          = (∑ a : Fin p, conj (c a) * ℓ (v a) x) * (∑ b : Fin p, ℓ x (v b) * c b) / ℓ x x := by
            rw [Finset.sum_mul, Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum, Finset.sum_div]
              exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ℓ x x * ℓ x x / ℓ x x := by
            rw [hsum_a, show ∑ b, ℓ x (v b) * c b = ℓ x x by
              simpa only [mul_comm] using (hx_eq x).symm]
        _ = ℓ x x := by
            by_cases h0 : ℓ x x = 0
            · simp [h0]
            · exact mul_div_cancel_right₀ _ h0
    simp only [schurKernel_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, hpart1, hpart2,
      sub_self]
  have hquad_eval : star u ⬝ᵥ pickMatrix (schurKernel k x) (schurKernel ℓ x) v W *ᵥ u =
      -(((δ ^ 2 * ‖c j‖ ^ 2 : ℝ) : ℂ) * schurKernel k x (v j) (v j)) := by
    rw [pickMatrix_dotProduct_mulVec]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one, u,
      hℓ_vanish, zero_sub, neg_inj]
    rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
          simp [W, Matrix.mul_apply, ha]) (fun h ↦ absurd (Finset.mem_univ j) h),
      Finset.sum_eq_single j (fun b _ hb ↦ by simp [W, Matrix.mul_apply, hb])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp only [W, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.conjTranspose_apply, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
    have hcj_sq : conj (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc conj (c j) * (schurKernel k x (v j) (v j) * ((δ : ℂ) * (δ : ℂ))) * c j
        = ((δ : ℂ) * (δ : ℂ)) * (conj (c j) * c j) * schurKernel k x (v j) (v j) := by ring
      _ = (((δ ^ 2 * ‖c j‖ ^ 2 : ℝ) : ℂ) * schurKernel k x (v j) (v j)) := by
          rw [hcj_sq]; push_cast; ring
  have hsk_psd := posSemidef_schurKernel hk (hk_diag x)
  have hdiag_nonneg : 0 ≤ (schurKernel k x (v j) (v j)).re := psd_re_diag_nonneg hsk_psd (v j)
  have hcoeff_pos : 0 < δ ^ 2 * ‖c j‖ ^ 2 :=
    mul_pos (sq_pos_of_pos hδ_pos) (sq_pos_of_pos (norm_pos_iff.mpr hcj))
  rw [hquad_eval, Complex.neg_re, Complex.re_ofReal_mul] at hquad_nonneg
  have hdiag_zero : schurKernel k x (v j) (v j) = 0 :=
    Complex.ext (show (schurKernel k x (v j) (v j)).re = 0 by nlinarith)
      (psd_im_diag_zero hsk_psd (v j))
  intro w
  have hcol0 := (posSemidef_eq_zero_of_diag_eq_zero hsk_psd hdiag_zero w).2
  rw [schurKernel_apply, sub_eq_zero] at hcol0
  rw [hcol0]; ring

end CertificateHelpers

/-! ### 2. Sufficiency of Shimorin Certificates -/

section ShimorinSufficiency

variable {X : Type*}

private lemma exists_fin_extension_of_linearIndependent {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ) (hk_diag : ∀ x, k x x ≠ 0)
    (hsh : HasShimorinCertificate k ℓ)
    (hli_all : ∀ {m : ℕ} (y : Fin m → X), Function.Injective y →
      LinearIndependent ℂ (fun i (x : X) ↦ ℓ x (y i)))
    {N : ℕ} (F₀ : Finset X) (W₀ : F₀ → Matrix (Fin N) (Fin N) ℂ)
    (hP₀ : (pickMatrix k ℓ (fun i : Fin (Fintype.card F₀) ↦ ((Fintype.equivFin F₀).symm i).1)
      (fun i ↦ W₀ ((Fintype.equivFin F₀).symm i))).PosSemidef)
    (F : Finset X) (hsub : F₀ ⊆ F) :
    ∃ W : F → Matrix (Fin N) (Fin N) ℂ,
      (∀ x : F₀, W ⟨x.1, hsub x.2⟩ = W₀ x) ∧
      (pickMatrix k ℓ (fun i : Fin (Fintype.card F) ↦ ((Fintype.equivFin F).symm i).1)
        (fun i ↦ W ((Fintype.equivFin F).symm i))).PosSemidef := by
  classical
  obtain ⟨p, hp⟩ := hasShimorinCertificate_iff.mp hsh
  have hind : ∀ S : Finset X, Disjoint F₀ S →
      ∃ W : ↥(F₀ ∪ S) → Matrix (Fin N) (Fin N) ℂ,
        (∀ x : F₀, W ⟨x.1, Finset.mem_union_left S x.2⟩ = W₀ x) ∧
        (pickMatrix k ℓ (fun i : Fin (Fintype.card (F₀ ∪ S : Finset X)) ↦
            ((Fintype.equivFin (F₀ ∪ S : Finset X)).symm i).1)
          (fun i ↦ W ((Fintype.equivFin (F₀ ∪ S : Finset X)).symm i))).PosSemidef := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun x ↦ W₀ ⟨x.1, by simpa using x.2⟩, fun _ ↦ rfl, ?_⟩
      let σ : Fin (Fintype.card (F₀ ∪ ∅ : Finset X)) → Fin (Fintype.card F₀) :=
        fun i ↦ Fintype.equivFin F₀ ⟨((Fintype.equivFin _).symm i).1, by simpa using
          ((Fintype.equivFin (F₀ ∪ ∅ : Finset X)).symm i).2⟩
      have heq : pickMatrix k ℓ (fun i ↦ ((Fintype.equivFin (F₀ ∪ ∅ : Finset X)).symm i).1)
            (fun i ↦ W₀ ⟨((Fintype.equivFin (F₀ ∪ ∅ : Finset X)).symm i).1, by
              simpa using ((Fintype.equivFin (F₀ ∪ ∅ : Finset X)).symm i).2⟩) =
          (pickMatrix k ℓ (fun i ↦ ((Fintype.equivFin F₀).symm i).1)
            (fun i ↦ W₀ ((Fintype.equivFin F₀).symm i))).submatrix
              (Prod.map σ id) (Prod.map σ id) := by
        ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply, σ]
      exact heq ▸ hP₀.submatrix _
    | @insert z_new S hzS ih =>
      intro hdisj
      have hzF₀ : z_new ∉ F₀ := fun h ↦
        Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self z_new S)
      have hzU : z_new ∉ F₀ ∪ S := by simp [hzF₀, hzS]
      obtain ⟨WU, hWU_ext, hWU_psd⟩ :=
        ih (Disjoint.mono_right (Finset.subset_insert z_new S) hdisj)
      let U : Finset X := F₀ ∪ S
      let m := Fintype.card U
      let eU : Fin m ≃ U := (Fintype.equivFin U).symm
      let zU : Fin m → X := fun i ↦ (eU i).1
      let zU' : Fin (m + 1) → X := Fin.snoc zU z_new
      let WU' : Fin m → Matrix (Fin N) (Fin N) ℂ := fun i ↦ WU (eU i)
      have hsnoc_inj : Function.Injective zU' := by
        intro i j
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
          intro hij
        · rfl
        · simp only [zU', zU, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hzU (hij ▸ (eU j₀).2)).elim
        · simp only [zU', zU, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hzU (hij.symm ▸ (eU i₀).2)).elim
        · simp only [zU', zU, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (eU.injective (Subtype.ext hij))
      have hli_snoc : LinearIndependent ℂ
          (Fin.snoc (fun i (x : X) ↦ ℓ x (zU i)) (fun x : X ↦ ℓ x z_new)) := by
        have heq : Fin.snoc (fun i (x : X) ↦ ℓ x (zU i)) (fun x : X ↦ ℓ x z_new) =
            fun i (x : X) ↦ ℓ x (zU' i) := by
          ext i x; refine Fin.lastCases ?_ ?_ i <;> simp [zU']
        exact heq ▸ hli_all zU' hsnoc_inj
      obtain ⟨W_new, hP_snoc⟩ :=
        (exists_pickMatrix_snoc_posSemidef_iff hk hℓ hk_diag hWU_psd hli_snoc).mpr
          (pickMatrix_schur_posSemidef_of_isShimorinCertificate hp z_new hWU_psd)
      let W' : ↥(F₀ ∪ insert z_new S) → Matrix (Fin N) (Fin N) ℂ := fun x ↦
        if hx : x.1 ∈ U then WU ⟨x.1, hx⟩ else W_new
      refine ⟨W', fun x ↦ ?_, ?_⟩
      · have hxU : x.1 ∈ U := Finset.mem_union_left S x.2
        simp only [W', hxU, ↓reduceDIte]; exact hWU_ext x
      · let U' : Finset X := F₀ ∪ insert z_new S
        let eU' := (Fintype.equivFin U').symm
        let σ : Fin (Fintype.card U') → Fin (m + 1) := fun i ↦
          if hx : (eU' i).1 ∈ U then (eU.symm ⟨(eU' i).1, hx⟩).castSucc else Fin.last m
        have hσ_z (i : Fin (Fintype.card U')) : zU' (σ i) = (eU' i).1 := by
          dsimp only [σ, zU']; split_ifs with hx
          · simp [zU]
          · have hmem : (eU' i).1 ∈ F₀ ∪ insert z_new S := (eU' i).2
            rw [Finset.union_insert] at hmem
            rcases Finset.mem_insert.mp hmem with hEq | hU
            · simp [hEq]
            · exact (hx hU).elim
        have hσ_W (i : Fin (Fintype.card U')) :
            Fin.snoc (α := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) WU' W_new (σ i) = W' (eU' i) := by
          dsimp only [σ, W']; split_ifs with hx <;> simp [WU']
        have heq : pickMatrix k ℓ (fun i ↦ (eU' i).1) (fun i ↦ W' (eU' i)) =
            (pickMatrix k ℓ zU' (Fin.snoc WU' W_new)).submatrix
              (Prod.map σ id) (Prod.map σ id) := by
          ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply, hσ_z, hσ_W]
        exact heq ▸ hP_snoc.submatrix _
  obtain ⟨W_u, hW_u_ext, hW_u_psd⟩ := hind (F \ F₀) Finset.disjoint_sdiff
  have hUF : F₀ ∪ (F \ F₀) = F := Finset.union_sdiff_of_subset hsub
  refine ⟨fun x ↦ W_u ⟨x.1, hUF.symm ▸ x.2⟩, fun x ↦ hW_u_ext x, ?_⟩
  let σ : Fin (Fintype.card F) → Fin (Fintype.card (F₀ ∪ (F \ F₀) : Finset X)) :=
    fun i ↦ Fintype.equivFin _ ⟨((Fintype.equivFin F).symm i).1,
      hUF.symm ▸ ((Fintype.equivFin F).symm i).2⟩
  have heq : pickMatrix k ℓ (fun i ↦ ((Fintype.equivFin F).symm i).1)
        (fun i ↦
          W_u ⟨((Fintype.equivFin F).symm i).1, hUF.symm ▸ ((Fintype.equivFin F).symm i).2⟩) =
      (pickMatrix k ℓ (fun i ↦ ((Fintype.equivFin (F₀ ∪ (F \ F₀) : Finset X)).symm i).1)
        (fun i ↦ W_u ((Fintype.equivFin (F₀ ∪ (F \ F₀) : Finset X)).symm i))).submatrix
          (Prod.map σ id) (Prod.map σ id) := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply, σ]
  exact heq ▸ hW_u_psd.submatrix _

private lemma isCompletePickPair_of_hasShimorinCertificate_of_linearIndependent {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ) (hk_diag : ∀ x, k x x ≠ 0)
    (hsh : HasShimorinCertificate k ℓ)
    (hli_all : ∀ {m : ℕ} (y : Fin m → X), Function.Injective y →
      LinearIndependent ℂ (fun i (x : X) ↦ ℓ x (y i))) :
    IsCompletePickPair k ℓ := by
  classical
  refine isCompletePickPair_iff.mpr ⟨hk, hℓ, fun n N z W hPick ↦ ?_⟩
  have hW_eq (i j : Fin n) (hij : z i = z j) : W i = W j := by
    refine sub_eq_zero.mp ?_; ext a b
    let M2 := (pickMatrix k ℓ z W).submatrix ![(i, a), (j, a)] ![(i, a), (j, a)]
    have hquad : 0 ≤ (star (![(1 : ℂ), -1]) ⬝ᵥ M2 *ᵥ ![(1 : ℂ), -1]).re :=
      (hPick.submatrix ![(i, a), (j, a)]).re_dotProduct_nonneg ![(1 : ℂ), -1]
    have hval : star (![(1 : ℂ), -1]) ⬝ᵥ M2 *ᵥ ![(1 : ℂ), -1] =
        -(k (z i) (z i) * (((W i - W j) * (W i - W j)ᴴ) a a)) := by
      simp only [M2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.star_apply, star_one, star_neg, Matrix.submatrix_apply,
        pickMatrix_apply, Matrix.one_apply_eq, mul_one, hij, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.conjTranspose_sub, Matrix.sub_apply]
      ring
    rw [hval, Complex.neg_re, Complex.mul_re, psd_im_diag_zero hk (z i)] at hquad
    have hre : (((W i - W j) * (W i - W j)ᴴ) a a).re = ∑ r : Fin N, ‖(W i - W j) a r‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have him : (((W i - W j) * (W i - W j)ᴴ) a a).im = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.im_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [Complex.mul_conj, Complex.ofReal_im]
    rw [hre, him, mul_zero, sub_zero] at hquad
    have hpos := psd_re_diag_pos hk (hk_diag (z i))
    have hsum : ∑ r : Fin N, ‖(W i - W j) a r‖ ^ 2 ≤ 0 := by
      nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
        (f := fun r ↦ ‖(W i - W j) a r‖ ^ 2) (fun r _ ↦ sq_nonneg _)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖(W i - W j) a r‖) (Finset.mem_univ b)).trans
        hsum) (sq_nonneg _)))
  let F₀ : Finset X := Finset.univ.image z
  have hex_idx (x : F₀) : ∃ i : Fin n, z i = x.1 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2; exact ⟨i, hi⟩
  choose idx hidx using hex_idx
  let W₀ : F₀ → Matrix (Fin N) (Fin N) ℂ := fun x ↦ W (idx x)
  have hP₀ : (pickMatrix k ℓ (fun i : Fin (Fintype.card F₀) ↦ ((Fintype.equivFin F₀).symm i).1)
      (fun i ↦ W₀ ((Fintype.equivFin F₀).symm i))).PosSemidef := by
    have heq : pickMatrix k ℓ (fun i : Fin (Fintype.card F₀) ↦ ((Fintype.equivFin F₀).symm i).1)
          (fun i ↦ W₀ ((Fintype.equivFin F₀).symm i)) =
        (pickMatrix k ℓ z W).submatrix
          (fun p : Fin (Fintype.card F₀) × Fin N ↦ (idx ((Fintype.equivFin F₀).symm p.1), p.2))
          (fun p : Fin (Fintype.card F₀) × Fin N ↦
            (idx ((Fintype.equivFin F₀).symm p.1), p.2)) := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply, W₀, hidx]
    exact heq ▸ hPick.submatrix _
  let bound (x : X) : ℝ := √((ℓ x x).re / (k x x).re)
  have hfin (F : Finset X) :
      ∃ ΦF : X → Matrix (Fin N) (Fin N) ℂ,
        (∀ x : F₀, ΦF x.1 = W₀ x) ∧
        (F₀ ⊆ F → (matrixMultiplierDefect (fun a b : F ↦ k a.1 b.1) (fun a b : F ↦ ℓ a.1 b.1)
          (fun a : F ↦ ΦF a.1)).PosSemidef) ∧
        ∀ (x : X) (a b : Fin N), ‖ΦF x a b‖ ≤ bound x := by
    let F' : Finset X := F₀ ∪ F
    obtain ⟨WF', hWF'_ext, hWF'_psd⟩ := exists_fin_extension_of_linearIndependent hk hℓ hk_diag
      hsh hli_all F₀ W₀ hP₀ F' Finset.subset_union_left
    let ΦF : X → Matrix (Fin N) (Fin N) ℂ := fun x ↦ if hx : x ∈ F' then WF' ⟨x, hx⟩ else 0
    have hΦF_psd : (matrixMultiplierDefect (fun a b : F' ↦ k a.1 b.1) (fun a b : F' ↦ ℓ a.1 b.1)
        (fun a : F' ↦ ΦF a.1)).PosSemidef := by
      let eF' := Fintype.equivFin F'
      have heq : matrixMultiplierDefect (fun a b : F' ↦ k a.1 b.1) (fun a b : F' ↦ ℓ a.1 b.1)
            (fun a : F' ↦ ΦF a.1) =
          (pickMatrix k ℓ (fun i ↦ (eF'.symm i).1) (fun i ↦ WF' (eF'.symm i))).submatrix
            (Prod.map eF' id) (Prod.map eF' id) := by
        ext ⟨x, a⟩ ⟨y, b⟩; simp [matrixMultiplierDefect_apply, pickMatrix_apply, ΦF, eF']
      exact heq ▸ hWF'_psd.submatrix _
    refine ⟨ΦF, fun x ↦ by simp [ΦF, F', hWF'_ext x], fun _ ↦ ?_, fun x a b ↦ ?_⟩
    · have heq : matrixMultiplierDefect (fun a b : F ↦ k a.1 b.1) (fun a b : F ↦ ℓ a.1 b.1)
            (fun a : F ↦ ΦF a.1) =
          (matrixMultiplierDefect (fun a b : F' ↦ k a.1 b.1) (fun a b : F' ↦ ℓ a.1 b.1)
            (fun a : F' ↦ ΦF a.1)).submatrix
            (Prod.map (fun u : F ↦ ⟨u.1, Finset.mem_union_right F₀ u.2⟩) id)
            (Prod.map (fun u : F ↦ ⟨u.1, Finset.mem_union_right F₀ u.2⟩) id) := by
        ext ⟨u, a⟩ ⟨v, b⟩; simp [matrixMultiplierDefect_apply]
      exact heq ▸ hΦF_psd.submatrix _
    · by_cases hx : x ∈ F'
      · have hdiag := psd_re_diag_nonneg hΦF_psd (⟨x, hx⟩, a)
        simp only [matrixMultiplierDefect_apply, Matrix.one_apply_eq, mul_one, Complex.sub_re]
          at hdiag
        have hre_WW : ((ΦF x * (ΦF x)ᴴ) a a).re = ∑ r : Fin N, ‖ΦF x a r‖ ^ 2 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have him_WW : ((ΦF x * (ΦF x)ᴴ) a a).im = 0 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.im_sum]
          exact Finset.sum_eq_zero fun r _ ↦ by rw [Complex.mul_conj, Complex.ofReal_im]
        rw [Complex.mul_re, psd_im_diag_zero hk x, him_WW, mul_zero, sub_zero, hre_WW] at hdiag
        have hkx_pos := psd_re_diag_pos hk (hk_diag x)
        have hsq : ‖ΦF x a b‖ ^ 2 ≤ (ℓ x x).re / (k x x).re := by
          rw [le_div_iff₀ hkx_pos]
          have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin N)))
            (fun r _ ↦ sq_nonneg ‖ΦF x a r‖) (Finset.mem_univ b)
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          (by rw [Real.sq_sqrt (div_nonneg (psd_re_diag_nonneg hℓ x) hkx_pos.le)]; exact hsq)
      · simp only [ΦF, hx, ↓reduceDIte, Matrix.zero_apply, norm_zero]; exact Real.sqrt_nonneg _
  choose ΦF hΦF_ext hΦF_psd hΦF_bd using hfin
  let flat (F : Finset X) : X × Fin N × Fin N → ℂ := fun p ↦ ΦF F p.1 p.2.1 p.2.2
  let Kset : Set (X × Fin N × Fin N → ℂ) :=
    Set.univ.pi fun p ↦ Metric.closedBall (0 : ℂ) (bound p.1)
  have hmap_le : Filter.map flat Filter.atTop ≤ Filter.principal Kset := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun F p _ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right, flat] using hΦF_bd F p.1 p.2.1 p.2.2
  obtain ⟨g0, -, hg0_clust⟩ :=
    (isCompact_univ_pi fun p : X × Fin N × Fin N ↦
      isCompact_closedBall 0 (bound p.1)).exists_clusterPt hmap_le
  let l : Filter (Finset X) := Filter.atTop ⊓ Filter.comap flat (nhds g0)
  have : l.NeBot := Filter.neBot_inf_comap_iff_map.mpr (by rw [inf_comm]; exact hg0_clust)
  have hflat : Filter.Tendsto flat l (nhds g0) := Filter.tendsto_comap.mono_left inf_le_right
  have hlim (x : X) (a b : Fin N) :
      Filter.Tendsto (fun F ↦ ΦF F x a b) l (nhds (g0 (x, a, b))) :=
    (continuous_apply (x, a, b)).continuousAt.tendsto.comp hflat
  let Φ : X → Matrix (Fin N) (Fin N) ℂ := fun x ↦ Matrix.of fun a b ↦ g0 (x, a, b)
  have hlim_defect (p q : X × Fin N) :
      Filter.Tendsto (fun F ↦ matrixMultiplierDefect k ℓ (ΦF F) p q) l
        (nhds (matrixMultiplierDefect k ℓ Φ p q)) := by
    rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩
    simp only [matrixMultiplierDefect_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def]
    refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
    have hsum (S : Finset (Fin N)) :
        Filter.Tendsto (fun F ↦ ∑ r ∈ S, ΦF F x a r * conj (ΦF F y b r)) l
          (nhds (∑ r ∈ S, Φ x a r * conj (Φ y b r))) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert r S hr ih =>
        simp only [Finset.sum_insert hr]
        exact ((hlim x a r).mul
          (Complex.continuous_conj.continuousAt.tendsto.comp (hlim y b r))).add ih
    exact hsum Finset.univ
  refine ⟨Φ, ?_, fun i ↦ ?_⟩
  · refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
      ⟨fun p q ↦ by simpa [RCLike.star_def] using
        (isHermitian_matrixMultiplierDefect hk hℓ Φ).apply q p, fun {ι} _ v c ↦ ?_⟩
    have hsum_tendsto :
        Filter.Tendsto (fun F ↦ ∑ r : ι, ∑ s : ι,
            star (c r) * matrixMultiplierDefect k ℓ (ΦF F) (v r) (v s) * c s) l
          (nhds (∑ r : ι, ∑ s : ι,
            star (c r) * matrixMultiplierDefect k ℓ Φ (v r) (v s) * c s)) := by
      have ht2 (S : Finset (ι × ι)) :
          Filter.Tendsto (fun F ↦ ∑ p ∈ S,
              star (c p.1) * matrixMultiplierDefect k ℓ (ΦF F) (v p.1) (v p.2) * c p.2) l
            (nhds (∑ p ∈ S,
              star (c p.1) * matrixMultiplierDefect k ℓ Φ (v p.1) (v p.2) * c p.2)) := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p S hp ih =>
          simp only [Finset.sum_insert hp]
          exact ((tendsto_const_nhds.mul (hlim_defect (v p.1) (v p.2))).mul
            tendsto_const_nhds).add ih
      simpa only [Fintype.sum_prod_type] using ht2 Finset.univ
    have hev_nonneg : ∀ᶠ F in l, 0 ≤ ∑ r : ι, ∑ s : ι,
        star (c r) * matrixMultiplierDefect k ℓ (ΦF F) (v r) (v s) * c s :=
      Filter.mem_inf_of_left <|
        (Filter.eventually_ge_atTop (F₀ ∪ Finset.univ.image (fun r : ι ↦ (v r).1))).mono
          fun F hF ↦ by
            have hv (r : ι) : (v r).1 ∈ F :=
              hF (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
            have hd (r s : ι) :
                matrixMultiplierDefect (fun a b : F ↦ k a.1 b.1) (fun a b : F ↦ ℓ a.1 b.1)
                  (fun a : F ↦ ΦF F a.1) (⟨(v r).1, hv r⟩, (v r).2) (⟨(v s).1, hv s⟩, (v s).2) =
                matrixMultiplierDefect k ℓ (ΦF F) (v r) (v s) := by
              conv_rhs => rw [← Prod.mk.eta (p := v r), ← Prod.mk.eta (p := v s)]
              simp only [matrixMultiplierDefect_apply]
            simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, hd, Pi.star_apply,
              Finset.mul_sum, mul_assoc] using
              ((hΦF_psd F (Finset.subset_union_left.trans hF)).submatrix
                (fun r : ι ↦ (⟨(v r).1, hv r⟩, (v r).2))).dotProduct_mulVec_nonneg c
    exact RCLike.nonneg_iff.mpr
      ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsum_tendsto)
          (hev_nonneg.mono fun _ h ↦ (RCLike.nonneg_iff.mp h).1),
       tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hsum_tendsto)
          (tendsto_const_nhds.congr' (hev_nonneg.mono fun _ h ↦ (RCLike.nonneg_iff.mp h).2.symm))⟩
  · ext a b
    have hzi : z i ∈ F₀ := Finset.mem_image_of_mem z (Finset.mem_univ i)
    have hlim_eq : g0 (z i, a, b) = W₀ ⟨z i, hzi⟩ a b :=
      tendsto_nhds_unique (hlim (z i) a b)
        (tendsto_const_nhds.congr fun F ↦ (congrFun₂ (hΦF_ext F ⟨z i, hzi⟩) a b).symm)
    simpa [Φ, W₀, hW_eq (idx ⟨z i, hzi⟩) i (hidx ⟨z i, hzi⟩)] using hlim_eq

private lemma quad_kolmogorovFeature_eq {k : X → X → ℂ} (hk : Matrix.PosSemidef k)
    {ι' : Type*} [Fintype ι'] {N : ℕ} (x : ι' → X) (idx : ι' → Fin N) (d : ι' → ℂ)
    (Ψ : ι' → Matrix (Fin N) (Fin N) ℂ) :
    (∑ a : ι', ∑ b : ι', star (d a) *
        (k (x a) (x b) * (Ψ a * (Ψ b)ᴴ) (idx a) (idx b)) * d b) =
      ∑ β : Fin N, ⟪∑ a : ι', (d a * (Ψ a)ᴴ β (idx a)) • hk.kolmogorovFeature (x a),
        ∑ b : ι', (d b * (Ψ b)ᴴ β (idx b)) • hk.kolmogorovFeature (x b)⟫_ℂ := by
  calc (∑ a : ι', ∑ b : ι', star (d a) *
          (k (x a) (x b) * (Ψ a * (Ψ b)ᴴ) (idx a) (idx b)) * d b)
      = ∑ a : ι', ∑ b : ι', ∑ β : Fin N,
          ⟪(d a * (Ψ a)ᴴ β (idx a)) • hk.kolmogorovFeature (x a),
           (d b * (Ψ b)ᴴ β (idx b)) • hk.kolmogorovFeature (x b)⟫_ℂ := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [inner_smul_left, inner_smul_right, Matrix.PosSemidef.inner_kolmogorovFeature,
          Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, map_mul,
          starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun β _ ↦ by ring
    _ = ∑ β : Fin N, ∑ a : ι', ∑ b : ι',
          ⟪(d a * (Ψ a)ᴴ β (idx a)) • hk.kolmogorovFeature (x a),
           (d b * (Ψ b)ᴴ β (idx b)) • hk.kolmogorovFeature (x b)⟫_ℂ :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ β : Fin N, ⟪∑ a : ι', (d a * (Ψ a)ᴴ β (idx a)) • hk.kolmogorovFeature (x a),
        ∑ b : ι', (d b * (Ψ b)ᴴ β (idx b)) • hk.kolmogorovFeature (x b)⟫_ℂ := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [sum_inner]
        exact Finset.sum_congr rfl fun a _ ↦ (inner_sum _ _ _).symm

/-- **Sufficiency of Shimorin certificates**: if `(k, ℓ)` is a pair of positive-semidefinite scalar
kernels on `X` with `∀ x, k x x ≠ 0` that admits a Shimorin certificate, then `(k, ℓ)` is a
complete Pick pair. -/
theorem isCompletePickPair_of_hasShimorinCertificate {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hℓ : Matrix.PosSemidef ℓ) (hk_diag : ∀ x, k x x ≠ 0)
    (hsh : HasShimorinCertificate k ℓ) : IsCompletePickPair k ℓ := by
  classical
  refine isCompletePickPair_iff.mpr ⟨hk, hℓ, fun n N z W hPick ↦ ?_⟩
  let col : X → (X → ℂ) := fun y x ↦ ℓ x y
  obtain ⟨S₀, hS₀_sub, -, hS₀_span, hS₀_li⟩ :=
    exists_linearIndepOn_extension (K := ℂ) (v := col) (s := (∅ : Set X)) (t := Set.range z)
      (linearIndepOn_empty ℂ col) (Set.empty_subset _)
  obtain ⟨Y, -, hS₀_Y, hY_span, hY_li⟩ :=
    exists_linearIndepOn_extension (K := ℂ) (v := col) (s := S₀) (t := Set.univ)
      hS₀_li (Set.subset_univ _)
  let kY : Y → Y → ℂ := fun a b ↦ k a.1 b.1
  let ℓY : Y → Y → ℂ := fun a b ↦ ℓ a.1 b.1
  have hshY : HasShimorinCertificate kY ℓY := by
    obtain ⟨p, hp⟩ := hasShimorinCertificate_iff.mp hsh
    refine hasShimorinCertificate_iff.mpr ⟨fun z w v ↦ p z.1 w.1 v.1,
      isShimorinCertificate_iff.mpr fun a ↦ ?_⟩
    rcases (isShimorinCertificate_iff.mp hp) a.1 with ⟨h1, h2, h3⟩
    refine ⟨h1.submatrix Subtype.val, ?_, ?_⟩
    · have heq : (fun w v : Y ↦ schurKernel ℓY a w v - p a.1 w.1 v.1 * ℓY w v) =
          (Matrix.submatrix (fun w v : X ↦ schurKernel ℓ a.1 w v - p a.1 w v * ℓ w v)
            Subtype.val Subtype.val) := by ext w v; simp [schurKernel_apply, Matrix.submatrix, ℓY]
      exact heq ▸ h2.submatrix Subtype.val
    · have heq : (fun w v : Y ↦ p a.1 w.1 v.1 * kY w v - schurKernel kY a w v) =
          (Matrix.submatrix (fun w v : X ↦ p a.1 w v * k w v - schurKernel k a.1 w v)
            Subtype.val Subtype.val) := by ext w v; simp [schurKernel_apply, Matrix.submatrix, kY]
      exact heq ▸ h3.submatrix Subtype.val
  have hli_Y : ∀ {m : ℕ} (y : Fin m → Y), Function.Injective y →
      LinearIndependent ℂ (fun i (w : Y) ↦ ℓY w (y i)) := by
    intro m y hy_inj
    have hpd := gram_posDef_of_linearIndependent hℓ (hY_li.comp y hy_inj)
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hquad0 : star c ⬝ᵥ (Matrix.of fun i j : Fin m ↦ ℓ (y i).1 (y j).1) *ᵥ c = 0 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : ∑ j : Fin m, ℓ (y i).1 (y j).1 * c j = 0 := by
        simpa [Finset.sum_apply, mul_comm, ℓY] using congrFun hc (y i)
      rw [hi, mul_zero]
    by_contra hne
    exact lt_irrefl 0 (hquad0 ▸ hpd.dotProduct_mulVec_pos (fun h0 ↦ hne fun i ↦ congrFun h0 i))
  have hcpY := isCompletePickPair_of_hasShimorinCertificate_of_linearIndependent
    (hk.submatrix Subtype.val) (hℓ.submatrix Subtype.val) (fun a ↦ hk_diag a.1) hshY hli_Y
  have hS₀_fin : S₀.Finite := (Set.finite_range z).subset hS₀_sub
  let S₀_fs : Finset X := hS₀_fin.toFinset
  let m := Fintype.card S₀_fs
  let eS : Fin m ≃ S₀_fs := (Fintype.equivFin S₀_fs).symm
  have hS₀_mem (j : Fin m) : (eS j).1 ∈ S₀ := hS₀_fin.mem_toFinset.mp (eS j).2
  choose idxS hidxS using fun j : Fin m ↦ hS₀_sub (hS₀_mem j)
  let zY : Fin m → Y := fun j ↦ ⟨(eS j).1, hS₀_Y (hS₀_mem j)⟩
  let WY : Fin m → Matrix (Fin N) (Fin N) ℂ := fun j ↦ W (idxS j)
  have hPickY : (pickMatrix kY ℓY zY WY).PosSemidef := by
    have heq : pickMatrix kY ℓY zY WY =
        (pickMatrix k ℓ z W).submatrix (fun p : Fin m × Fin N ↦ (idxS p.1, p.2))
          (fun p : Fin m × Fin N ↦ (idxS p.1, p.2)) := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply, kY, ℓY, zY, WY, hidxS]
    exact heq ▸ hPick.submatrix _
  obtain ⟨ΦY, hΦY_psd, hΦY_int⟩ := (isCompletePickPair_iff.mp hcpY).2.2 m N zY WY hPickY
  have hex_rep (x : X) : ∃ (S : Finset Y) (c : Y → ℂ),
      (∀ w : X, ℓ w x = ∑ y ∈ S, c y * ℓ w y.1) ∧ (∀ y ∈ S, c y ≠ 0) := by
    have hx_mem : col x ∈ Submodule.span ℂ (col '' Y) := hY_span ⟨x, Set.mem_univ x, rfl⟩
    rw [Finsupp.mem_span_image_iff_linearCombination] at hx_mem
    obtain ⟨f, hf_supp, hf_eq⟩ := hx_mem
    let S : Finset Y := f.support.attach.map
      ⟨fun u : {x // x ∈ f.support} ↦ (⟨u.1, hf_supp u.2⟩ : Y),
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Y → X) h)⟩
    refine ⟨S, fun y ↦ f y.1, fun w ↦ ?_, fun y hy ↦ ?_⟩
    · have hw := congrFun hf_eq w
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hw
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hw
      rw [← hw]; simp only [S, Finset.sum_map]
      exact (Finset.sum_attach f.support fun u ↦ f u * ℓ w u).symm
    · simp only [S, Finset.mem_map, Finset.mem_attach, true_and] at hy
      obtain ⟨⟨u, hu⟩, hyu⟩ := hy
      have hEq : u = y.1 := congrArg (Subtype.val : Y → X) hyu
      dsimp only; rw [← hEq]; exact Finsupp.mem_support_iff.mp hu
  choose repS repC hrep_eq hrep_ne using hex_rep
  have hrep_k (x : X) (y : Y) (hy : y ∈ repS x) (w : X) :
      k w y.1 = (k x y.1 / k x x) * k w x := by
    let p := Fintype.card (repS x)
    let eR : Fin p ≃ repS x := (Fintype.equivFin (repS x)).symm
    let v : Fin p → X := fun i ↦ (eR i).1.1
    have hv_li : LinearIndependent ℂ (fun i (w : X) ↦ ℓ w (v i)) :=
      hY_li.comp (fun i ↦ (eR i).1) fun _ _ hij ↦ eR.injective (Subtype.ext hij)
    have hx_sum (w : X) : ℓ w x = ∑ i : Fin p, repC x (eR i).1 * ℓ w (v i) := by
      rw [hrep_eq x w, Equiv.sum_comp eR (fun u : repS x ↦ repC x u.1 * ℓ w u.1.1),
        Finset.sum_coe_sort (repS x) (fun u ↦ repC x u * ℓ w u.1)]
    let j0 : Fin p := eR.symm ⟨y, hy⟩
    have hcj0 : repC x (eR j0).1 ≠ 0 := by
      rw [show eR j0 = ⟨y, hy⟩ from eR.apply_symm_apply _]; exact hrep_ne x y hy
    simpa [v, j0] using eq_mul_of_hasShimorinCertificate_of_linearComb hk hℓ hk_diag hsh hv_li
      hx_sum hcj0 w
  let Φ : X → Matrix (Fin N) (Fin N) ℂ := fun x ↦
    (∑ y ∈ repS x, (repC x y * (k x y.1 / k x x)) • (ΦY y)ᴴ)ᴴ
  have hΦ_conj (x : X) : (Φ x)ᴴ = ∑ y ∈ repS x, (repC x y * (k x y.1 / k x x)) • (ΦY y)ᴴ := by
    simp [Φ]
  have hΦ_psd : (matrixMultiplierDefect k ℓ Φ).PosSemidef := by
    refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun p q ↦ by
        simpa [RCLike.star_def] using (isHermitian_matrixMultiplierDefect hk hℓ Φ).apply q p,
      fun {ι} _ pts coeff ↦ ?_⟩
    let SY : Finset Y := Finset.univ.biUnion fun i : ι ↦ repS (pts i).1
    let cY : SY × Fin N → ℂ := fun q ↦
      ∑ i : ι, if q.1.1 ∈ repS (pts i).1 ∧ (pts i).2 = q.2 then
        coeff i * repC (pts i).1 q.1.1 else 0
    have hfeat_ℓ (i : ι) : hℓ.kolmogorovFeature (pts i).1 =
        ∑ y ∈ repS (pts i).1, repC (pts i).1 y • hℓ.kolmogorovFeature y.1 := by
      refine sub_eq_zero.mp ?_
      have hin (w : X) : ⟪hℓ.kolmogorovFeature w,
          hℓ.kolmogorovFeature (pts i).1 -
            ∑ y ∈ repS (pts i).1, repC (pts i).1 y • hℓ.kolmogorovFeature y.1⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_sum]
        simp only [inner_smul_right, Matrix.PosSemidef.inner_kolmogorovFeature]
        exact sub_eq_zero.mpr (hrep_eq (pts i).1 w)
      have hnorm : ‖hℓ.kolmogorovFeature (pts i).1 -
          ∑ y ∈ repS (pts i).1, repC (pts i).1 y • hℓ.kolmogorovFeature y.1‖ ^ 2 = 0 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, sum_inner]
        simp only [inner_smul_left, hin, mul_zero, Finset.sum_const_zero, sub_self, map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hfeat_k (i : ι) (y : Y) (hy : y ∈ repS (pts i).1) :
        hk.kolmogorovFeature y.1 =
          (k (pts i).1 y.1 / k (pts i).1 (pts i).1) • hk.kolmogorovFeature (pts i).1 := by
      refine sub_eq_zero.mp ?_
      have hin (w : X) : ⟪hk.kolmogorovFeature w, hk.kolmogorovFeature y.1 -
          (k (pts i).1 y.1 / k (pts i).1 (pts i).1) • hk.kolmogorovFeature (pts i).1⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right, Matrix.PosSemidef.inner_kolmogorovFeature,
          Matrix.PosSemidef.inner_kolmogorovFeature, hrep_k (pts i).1 y hy w, sub_self]
      have hnorm : ‖hk.kolmogorovFeature y.1 -
          (k (pts i).1 y.1 / k (pts i).1 (pts i).1) • hk.kolmogorovFeature (pts i).1‖ ^ 2 = 0 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_smul_left, hin, hin,
          mul_zero, sub_self, map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hℓ_sum :
        (∑ i : ι, ∑ j : ι, star (coeff i) *
            (ℓ (pts i).1 (pts j).1 * (1 : Matrix (Fin N) (Fin N) ℂ) (pts i).2 (pts j).2) *
            coeff j) =
          ∑ p : SY × Fin N, ∑ q : SY × Fin N, star (cY p) *
            (ℓY p.1.1 q.1.1 * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2) * cY q := by
      have hvec (a : Fin N) :
          (∑ i : ι, if (pts i).2 = a then coeff i • hℓ.kolmogorovFeature (pts i).1 else 0) =
            ∑ y : SY, cY (y, a) • hℓ.kolmogorovFeature y.1.1 := by
        calc (∑ i : ι, if (pts i).2 = a then coeff i • hℓ.kolmogorovFeature (pts i).1 else 0)
            = ∑ i : ι, ∑ y : SY,
                (if y.1 ∈ repS (pts i).1 ∧ (pts i).2 = a then
                  coeff i * repC (pts i).1 y.1 else 0) • hℓ.kolmogorovFeature y.1.1 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases ha : (pts i).2 = a
              · simp only [ha, ↓reduceIte, and_true, hfeat_ℓ i, Finset.smul_sum, smul_smul]
                rw [Finset.sum_coe_sort SY (f := fun y ↦
                  (if y ∈ repS (pts i).1 then coeff i * repC (pts i).1 y else 0) •
                    hℓ.kolmogorovFeature y.1),
                  ← Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
                    (fun _ _ hy ↦ by simp [hy])]
                exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
              · simp [ha]
          _ = ∑ y : SY, cY (y, a) • hℓ.kolmogorovFeature y.1.1 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ ↦ by simp only [cY, Finset.sum_smul]
      have hLHS :
          (∑ i : ι, ∑ j : ι, star (coeff i) *
              (ℓ (pts i).1 (pts j).1 * (1 : Matrix (Fin N) (Fin N) ℂ) (pts i).2 (pts j).2) *
              coeff j) =
            ∑ a : Fin N, ⟪∑ i : ι, if (pts i).2 = a then
                coeff i • hℓ.kolmogorovFeature (pts i).1 else 0,
              ∑ j : ι, if (pts j).2 = a then
                coeff j • hℓ.kolmogorovFeature (pts j).1 else 0⟫_ℂ := by
        calc (∑ i : ι, ∑ j : ι, star (coeff i) *
                (ℓ (pts i).1 (pts j).1 * (1 : Matrix (Fin N) (Fin N) ℂ) (pts i).2 (pts j).2) *
                coeff j)
            = ∑ i : ι, ∑ j : ι, ∑ a : Fin N,
                ⟪if (pts i).2 = a then coeff i • hℓ.kolmogorovFeature (pts i).1 else 0,
                 if (pts j).2 = a then coeff j • hℓ.kolmogorovFeature (pts j).1 else 0⟫_ℂ := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single (pts i).2 (fun a _ ha ↦ by simp [Ne.symm ha])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              by_cases hij : (pts i).2 = (pts j).2
              · rw [show (1 : Matrix (Fin N) (Fin N) ℂ) (pts i).2 (pts j).2 = 1 by
                  rw [hij, Matrix.one_apply_eq], mul_one]
                simp only [hij, ↓reduceIte, inner_smul_left, inner_smul_right,
                  Matrix.PosSemidef.inner_kolmogorovFeature, RCLike.star_def]
                ring
              · simp [Ne.symm hij, Matrix.one_apply_ne hij]
          _ = ∑ a : Fin N, ∑ i : ι, ∑ j : ι,
                ⟪if (pts i).2 = a then coeff i • hℓ.kolmogorovFeature (pts i).1 else 0,
                 if (pts j).2 = a then coeff j • hℓ.kolmogorovFeature (pts j).1 else 0⟫_ℂ :=
              (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
          _ = ∑ a : Fin N, ⟪∑ i : ι, if (pts i).2 = a then
                coeff i • hℓ.kolmogorovFeature (pts i).1 else 0,
              ∑ j : ι, if (pts j).2 = a then
                coeff j • hℓ.kolmogorovFeature (pts j).1 else 0⟫_ℂ := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [sum_inner]
              exact Finset.sum_congr rfl fun i _ ↦ (inner_sum _ _ _).symm
      have hRHS :
          (∑ p : SY × Fin N, ∑ q : SY × Fin N, star (cY p) *
              (ℓY p.1.1 q.1.1 * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2) * cY q) =
            ∑ a : Fin N, ⟪∑ y : SY, cY (y, a) • hℓ.kolmogorovFeature y.1.1,
              ∑ y' : SY, cY (y', a) • hℓ.kolmogorovFeature y'.1.1⟫_ℂ := by
        simp only [Fintype.sum_prod_type]
        calc ∑ p : SY, ∑ a : Fin N, ∑ q : SY, ∑ b : Fin N,
                star (cY (p, a)) * (ℓY p.1 q.1 * (1 : Matrix (Fin N) (Fin N) ℂ) a b) * cY (q, b)
            = ∑ p : SY, ∑ a : Fin N, ∑ q : SY,
                ⟪cY (p, a) • hℓ.kolmogorovFeature p.1.1,
                 cY (q, a) • hℓ.kolmogorovFeature q.1.1⟫_ℂ := by
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun a _ ↦
                Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Matrix.one_apply_ne (Ne.symm hb)])
                (fun h ↦ absurd (Finset.mem_univ a) h)]
              simp only [Matrix.one_apply_eq, mul_one, inner_smul_left, inner_smul_right,
                Matrix.PosSemidef.inner_kolmogorovFeature, ℓY, RCLike.star_def]; ring
          _ = ∑ a : Fin N, ∑ p : SY, ∑ q : SY,
                ⟪cY (p, a) • hℓ.kolmogorovFeature p.1.1,
                 cY (q, a) • hℓ.kolmogorovFeature q.1.1⟫_ℂ := Finset.sum_comm
          _ = ∑ a : Fin N, ⟪∑ y : SY, cY (y, a) • hℓ.kolmogorovFeature y.1.1,
              ∑ y' : SY, cY (y', a) • hℓ.kolmogorovFeature y'.1.1⟫_ℂ := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [sum_inner]
              exact Finset.sum_congr rfl fun p _ ↦ (inner_sum _ _ _).symm
      rw [hLHS, hRHS]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hvec a]
    have hk_sum :
        (∑ i : ι, ∑ j : ι, star (coeff i) *
            (k (pts i).1 (pts j).1 * (Φ (pts i).1 * (Φ (pts j).1)ᴴ) (pts i).2 (pts j).2) *
            coeff j) =
          ∑ p : SY × Fin N, ∑ q : SY × Fin N, star (cY p) *
            (kY p.1.1 q.1.1 * (ΦY p.1.1 * (ΦY q.1.1)ᴴ) p.2 q.2) * cY q := by
      have hvec (β : Fin N) :
          (∑ i : ι, (coeff i * (Φ (pts i).1)ᴴ β (pts i).2) • hk.kolmogorovFeature (pts i).1) =
            ∑ p : SY × Fin N, (cY p * (ΦY p.1.1)ᴴ β p.2) • hk.kolmogorovFeature p.1.1.1 := by
        calc (∑ i : ι, (coeff i * (Φ (pts i).1)ᴴ β (pts i).2) • hk.kolmogorovFeature (pts i).1)
            = ∑ i : ι, ∑ y ∈ repS (pts i).1,
                (coeff i * repC (pts i).1 y * (ΦY y)ᴴ β (pts i).2) •
                  hk.kolmogorovFeature y.1 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hΦ_conj (pts i).1]
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
                Finset.sum_smul]
              exact Finset.sum_congr rfl fun y hy ↦ by
                rw [hfeat_k i y hy, smul_smul]; congr 1; ring
          _ = ∑ i : ι, ∑ p : SY × Fin N,
                ((if p.1.1 ∈ repS (pts i).1 ∧ (pts i).2 = p.2 then
                    coeff i * repC (pts i).1 p.1.1 else 0) * (ΦY p.1.1)ᴴ β p.2) •
                  hk.kolmogorovFeature p.1.1.1 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Fintype.sum_prod_type]
              have hinner (y : SY) :
                  (∑ a : Fin N,
                    ((if y.1 ∈ repS (pts i).1 ∧ (pts i).2 = a then
                        coeff i * repC (pts i).1 y.1 else 0) * (ΦY y.1)ᴴ β a) •
                      hk.kolmogorovFeature y.1.1) =
                    (if y.1 ∈ repS (pts i).1 then
                        (coeff i * repC (pts i).1 y.1 * (ΦY y.1)ᴴ β (pts i).2) •
                          hk.kolmogorovFeature y.1.1 else 0) := by
                rw [Finset.sum_eq_single (pts i).2 (fun a _ ha ↦ by simp [Ne.symm ha])
                  (fun h ↦ absurd (Finset.mem_univ _) h)]
                by_cases hy : y.1 ∈ repS (pts i).1 <;> simp [hy]
              simp_rw [hinner]
              rw [Finset.sum_coe_sort SY (f := fun y ↦
                if y ∈ repS (pts i).1 then
                  (coeff i * repC (pts i).1 y * (ΦY y)ᴴ β (pts i).2) • hk.kolmogorovFeature y.1
                else 0),
                ← Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
                  (fun _ _ hy ↦ by simp [hy])]
              exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
          _ = ∑ p : SY × Fin N, (cY p * (ΦY p.1.1)ᴴ β p.2) • hk.kolmogorovFeature p.1.1.1 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ ↦ by
                simp only [cY, Finset.sum_mul, Finset.sum_smul]
      rw [quad_kolmogorovFeature_eq hk (fun i ↦ (pts i).1) (fun i ↦ (pts i).2) coeff
          (fun i ↦ Φ (pts i).1),
        show kY = fun a b : Y ↦ k a.1 b.1 from rfl,
        quad_kolmogorovFeature_eq hk (fun p : SY × Fin N ↦ p.1.1.1) Prod.snd cY
          (fun p ↦ ΦY p.1.1)]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [hvec β]
    have htotal :
        (∑ i : ι, ∑ j : ι, star (coeff i) * matrixMultiplierDefect k ℓ Φ (pts i) (pts j) *
            coeff j) =
          ∑ p : SY × Fin N, ∑ q : SY × Fin N,
            star (cY p) * matrixMultiplierDefect kY ℓY ΦY (p.1.1, p.2) (q.1.1, q.2) * cY q := by
      have hdef (u v : X × Fin N) : matrixMultiplierDefect k ℓ Φ u v =
          ℓ u.1 v.1 * (1 : Matrix (Fin N) (Fin N) ℂ) u.2 v.2 -
            k u.1 v.1 * (Φ u.1 * (Φ v.1)ᴴ) u.2 v.2 :=
        matrixMultiplierDefect_apply k ℓ Φ u.1 v.1 u.2 v.2
      simp only [hdef, matrixMultiplierDefect_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hℓ_sum, hk_sum]
    rw [htotal]
    let eSY := Fintype.equivFin (SY × Fin N)
    have hrew := (TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hΦY_psd).2
      (fun r : Fin (Fintype.card (SY × Fin N)) ↦ ((eSY.symm r).1.1, (eSY.symm r).2))
      (fun r ↦ cY (eSY.symm r))
    have hsum_eq : (∑ p : SY × Fin N, ∑ q : SY × Fin N,
          star (cY p) * matrixMultiplierDefect kY ℓY ΦY (p.1.1, p.2) (q.1.1, q.2) * cY q) =
        ∑ r : Fin (Fintype.card (SY × Fin N)), ∑ s : Fin (Fintype.card (SY × Fin N)),
          star (cY (eSY.symm r)) *
            matrixMultiplierDefect kY ℓY ΦY ((eSY.symm r).1.1, (eSY.symm r).2)
              ((eSY.symm s).1.1, (eSY.symm s).2) * cY (eSY.symm s) := by
      rw [← Equiv.sum_comp eSY.symm]; exact Finset.sum_congr rfl fun r _ ↦
        (Equiv.sum_comp eSY.symm _).symm
    exact hsum_eq ▸ hrew
  refine ⟨Φ, hΦ_psd, fun i ↦ ?_⟩
  have hzi_span : col (z i) ∈ Submodule.span ℂ (col '' S₀) := hS₀_span ⟨z i, ⟨i, rfl⟩, rfl⟩
  rw [Finsupp.mem_span_image_iff_linearCombination] at hzi_span
  obtain ⟨f, hf_supp, hf_eq⟩ := hzi_span
  have hrep_eq_f (y : Y) : (if y ∈ repS (z i) then repC (z i) y else 0) = f y.1 := by
    let g₁ : Y →₀ ℂ := Finsupp.onFinset (repS (z i))
      (fun y ↦ if y ∈ repS (z i) then repC (z i) y else 0)
      fun y hy ↦ by by_contra hnot; exact hy (by simp [hnot])
    let g₂ : Y →₀ ℂ := Finsupp.onFinset (f.support.attach.map
        ⟨fun u : {x // x ∈ f.support} ↦ (⟨u.1, hS₀_Y (hf_supp u.2)⟩ : Y),
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Y → X) h)⟩)
      (fun y ↦ f y.1) fun y hy ↦ by
        simp only [Finset.mem_map, Finset.mem_attach, true_and]
        exact ⟨⟨y.1, Finsupp.mem_support_iff.mpr hy⟩, Subtype.ext rfl⟩
    have hlin : Finsupp.linearCombination ℂ (fun y : Y ↦ col y.1) g₁ =
        Finsupp.linearCombination ℂ (fun y : Y ↦ col y.1) g₂ := by
      ext w
      have h1 : (Finsupp.linearCombination ℂ (fun y : Y ↦ col y.1) g₁) w = ℓ w (z i) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset g₁
          Finsupp.support_onFinset_subset (fun y (a : ℂ) ↦ a • col y.1) (fun _ _ ↦ zero_smul _ _)]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, g₁, Finsupp.onFinset_apply]
        rw [hrep_eq (z i) w]; exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
      have h2 : (Finsupp.linearCombination ℂ (fun y : Y ↦ col y.1) g₂) w = ℓ w (z i) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset g₂
          Finsupp.support_onFinset_subset (fun y (a : ℂ) ↦ a • col y.1) (fun _ _ ↦ zero_smul _ _)]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, g₂, Finsupp.onFinset_apply,
          Finset.sum_map]
        have hw := congrFun hf_eq w
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hw
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hw
        rw [← hw]; exact Finset.sum_attach f.support fun u ↦ f u * ℓ w u
      rw [h1, h2]
    simpa [g₁, g₂] using congrArg (fun g : Y →₀ ℂ ↦ g y) (hY_li hlin)
  have hΦ_zi : (Φ (z i))ᴴ =
      ∑ j : Fin m, (f (eS j).1 * (k (z i) (eS j).1 / k (z i) (z i))) • (W (idxS j))ᴴ := by
    rw [hΦ_conj (z i)]
    have hsub_S₀ : repS (z i) ⊆ Finset.univ.image zY := fun y hy ↦ by
      have hfy : f y.1 ≠ 0 := by rw [← hrep_eq_f y]; simp [hy, hrep_ne (z i) y hy]
      refine Finset.mem_image.mpr ⟨eS.symm ⟨y.1, hS₀_fin.mem_toFinset.mpr
        (hf_supp (Finsupp.mem_support_iff.mpr hfy))⟩, Finset.mem_univ _,
        Subtype.ext (by simp [zY])⟩
    have hzY_inj : Function.Injective zY := fun j₁ j₂ h ↦
      eS.injective (Subtype.ext (congrArg (Subtype.val : Y → X) h))
    have hsum1 :
        (∑ y ∈ repS (z i), (repC (z i) y * (k (z i) y.1 / k (z i) (z i))) • (ΦY y)ᴴ) =
          ∑ y ∈ repS (z i), (f y.1 * (k (z i) y.1 / k (z i) (z i))) • (ΦY y)ᴴ :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [show repC (z i) y = f y.1 by simpa [hy] using hrep_eq_f y]
    rw [hsum1, Finset.sum_subset hsub_S₀ (fun y _ hy ↦ by
      simp [show f y.1 = 0 by simpa [hy] using (hrep_eq_f y).symm]),
      Finset.sum_image (fun _ _ _ _ h ↦ hzY_inj h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [zY, hΦY_int j, WY]
  have hW_zi : (W i)ᴴ =
      ∑ j : Fin m, (f (eS j).1 * (k (z i) (eS j).1 / k (z i) (z i))) • (W (idxS j))ᴴ := by
    let c_vec : Fin n → ℂ := fun r ↦
      (if r = i then 1 else 0) - ∑ j : Fin m, if idxS j = r then f (eS j).1 else 0
    have hc_ℓ (w : X) : ∑ r : Fin n, c_vec r * ℓ w (z r) = 0 := by
      simp only [c_vec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hidxS]
      have hw := congrFun hf_eq w
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset f
          (fun u hu ↦ hS₀_fin.mem_toFinset.mpr (hf_supp hu)) _ (by simp)] at hw
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hw
      rw [Equiv.sum_comp eS (fun u : S₀_fs ↦ f u.1 * ℓ w u.1),
        Finset.sum_coe_sort S₀_fs (fun u ↦ f u * ℓ w u), hw, sub_self]
    ext β a
    let v : Fin n × Fin N → ℂ := fun p ↦ if p.2 = a then c_vec p.1 else 0
    have hnn : 0 ≤ (star v ⬝ᵥ pickMatrix k ℓ z W *ᵥ v).re := hPick.re_dotProduct_nonneg v
    have hℓ0 : (∑ p : Fin n × Fin N, ∑ q : Fin n × Fin N,
        conj (v p) * (ℓ (z p.1) (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2) * v q) = 0 := by
      simp only [Fintype.sum_prod_type, v]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finset.sum_eq_single a (fun _ _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp only [↓reduceIte]
      have hinner : (∑ s : Fin n, ∑ b : Fin N,
          conj (c_vec r) * (ℓ (z r) (z s) * (1 : Matrix (Fin N) (Fin N) ℂ) a b) *
            (if b = a then c_vec s else 0)) =
          conj (c_vec r) * ∑ s : Fin n, c_vec s * ℓ (z r) (z s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single a (fun _ _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
        simp; ring
      rw [hinner, hc_ℓ (z r), mul_zero]
    have hk_eq : (∑ p : Fin n × Fin N, ∑ q : Fin n × Fin N,
          conj (v p) * (k (z p.1) (z q.1) * (W p.1 * (W q.1)ᴴ) p.2 q.2) * v q).re =
        ∑ γ : Fin N, ‖∑ r : Fin n, (c_vec r * (W r)ᴴ γ a) • hk.kolmogorovFeature (z r)‖ ^ 2 := by
      have hcoll : (∑ p : Fin n × Fin N, ∑ q : Fin n × Fin N,
            conj (v p) * (k (z p.1) (z q.1) * (W p.1 * (W q.1)ᴴ) p.2 q.2) * v q) =
          ∑ r : Fin n, ∑ s : Fin n,
            star (c_vec r) * (k (z r) (z s) * (W r * (W s)ᴴ) a a) * c_vec s := by
        simp only [Fintype.sum_prod_type, v]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single a (fun _ _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
        simp only [↓reduceIte, RCLike.star_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single a (fun _ _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
        simp
      rw [hcoll, quad_kolmogorovFeature_eq hk z (fun _ ↦ a) c_vec W, Complex.re_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    rw [pickMatrix_dotProduct_mulVec, hℓ0, zero_sub, Complex.neg_re, hk_eq] at hnn
    have hle_sum : ‖∑ r : Fin n, (c_vec r * (W r)ᴴ β a) • hk.kolmogorovFeature (z r)‖ ^ 2 ≤
        ∑ γ : Fin N, ‖∑ r : Fin n, (c_vec r * (W r)ᴴ γ a) • hk.kolmogorovFeature (z r)‖ ^ 2 :=
      Finset.single_le_sum (f := fun γ ↦
        ‖∑ r : Fin n, (c_vec r * (W r)ᴴ γ a) • hk.kolmogorovFeature (z r)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β)
    have hvec0 : (∑ r : Fin n, (c_vec r * (W r)ᴴ β a) • hk.kolmogorovFeature (z r)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hin := congrArg (fun u ↦ ⟪hk.kolmogorovFeature (z i), u⟫_ℂ) hvec0
    rw [inner_zero_right, inner_sum] at hin
    simp only [inner_smul_right, Matrix.PosSemidef.inner_kolmogorovFeature, c_vec, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_mul] at hin
    rw [Finset.sum_comm] at hin
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hidxS, sub_eq_zero] at hin
    have hdiv : (W i)ᴴ β a = (∑ j : Fin m, f (eS j).1 * (W (idxS j))ᴴ β a * k (z i) (eS j).1) /
        k (z i) (z i) := by
      rw [← hin, mul_div_cancel_right₀ _ (hk_diag (z i))]
    rw [hdiv, Finset.sum_div]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact Matrix.conjTranspose_injective (hΦ_zi.trans hW_zi.symm)

end ShimorinSufficiency

end Papers.arxiv_2405_16319
