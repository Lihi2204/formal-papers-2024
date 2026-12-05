module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   Abhishek Pathapati, "On generators of $k$-PSD closures of the positive semidefinite cone",
   arXiv:2405.01208, https://arxiv.org/abs/2405.01208. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01208.CorankOneStructure

import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Main Extreme-Ray Characterizations and Blekherman Generators

This module formalizes Theorem 1(1)–(3), Corollary 12, and Corollary 2 of Bhardwaj, Narayanan,
and Pathapati (`arXiv:2405.01208`), characterizing extreme rays of the $k$-PSD closure cones
$\mathcal{S}_+^{n,k}$, $\mathcal{S}_+^{n,2}$, and $\mathcal{S}_+^{n,n-1}$ and proving that the
symmetric matrices $G(n,k) = \frac{k}{k-1} I_n - \frac{1}{k-1} \mathbf{1}_n \mathbf{1}_n^\top$
span extreme rays of $\mathcal{S}_+^{n,k}$ for all $n \ge 3$ and $2 \le k \le n - 1$.

## Main declarations

* `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_of_forall_rank_one`: Theorem 1(1)
  (`\labelii[prop:extrays1]`).
* `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_two_iff`: Theorem 1(2)
  (`\labelii[prop:extrays2]`), complete extreme-ray characterization for $\mathcal{S}_+^{n,2}$.
* `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_two_iff_rank_one_of_diag_ne_zero`:
  Theorem 1(2) in its literal rank-`1` form under nonzero diagonal entries.
* `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_pred_iff`: Theorem 1(3)
  (`\labelii[prop:extrays3]`), complete extreme-ray characterization for $\mathcal{S}_+^{n,n-1}$.
* `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_pred_iff_of_diag_ne_zero`:
  Theorem 1(3) in its literal submatrix-rank form under nonzero diagonal entries.
* `blekhermanMatrix_pred_spansExtremeRay`: Corollary 12, $G(n, n - 1)$ spans an extreme ray of
  $\mathcal{S}_+^{n,n-1}$.
* `blekhermanMatrix_spansExtremeRay`: Corollary 2, $G(n, k)$ spans an extreme ray of
  $\mathcal{S}_+^{n,k}$.

## Source correspondence

* `main.tex` (`arXiv:2405.01208`):
  - Theorem 1(1) (`\labelii[prop:extrays1]`, lines 201, 370–379) ->
    `spansExtremeRay_kPsdClosure_of_forall_rank_one`
  - Theorem 1(2) (`\labelii[prop:extrays2]`, lines 202, 380–387) ->
    `spansExtremeRay_kPsdClosure_two_iff`,
    `spansExtremeRay_kPsdClosure_two_iff_rank_one_of_diag_ne_zero`
  - Theorem 1(3) (`\labelii[prop:extrays3]`, lines 203–208, 388–877) ->
    `spansExtremeRay_kPsdClosure_pred_iff`,
    `spansExtremeRay_kPsdClosure_pred_iff_of_diag_ne_zero`
  - Corollary 12 (`\label{cor:12}`, lines 879–935) -> `blekhermanMatrix_pred_spansExtremeRay`
  - Corollary 2 (`\label{cor:Gnkextrays}`, lines 211–214, 937–952) ->
    `blekhermanMatrix_spansExtremeRay`

## Formalization Notes

See `README.md#formalization-notes` (items 2 and 3) regarding rank-`0` principal submatrices
of rank-`1` matrices with zero rows/columns in Theorem 1(2) and Theorem 1(3)(a).
-/

@[expose] public section

namespace Papers.arxiv_2405_01208

open Matrix Finset

private lemma eq_zero_of_rank_eq_zero {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (h : A.rank = 0) : A = 0 := by
  classical
  ext i j
  by_contra hij
  have hcol_ne : A.col j ≠ 0 := fun h0 ↦ hij (congrFun h0 i)
  have hmem : A.col j ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, by ext k; simp⟩
  have hle : Submodule.span ℝ ({A.col j} : Set (m → ℝ)) ≤ LinearMap.range A.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_singleton hcol_ne] at hdim
  change 1 ≤ A.rank at hdim
  omega

private lemma rank_submatrix_equiv' {m m' n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le A e₁ e₂) ?_
  have hback : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by ext i j; simp
  conv_lhs => rw [← hback]
  exact Matrix.rank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

/-! ### 1. Theorem 1(1): Sufficient Condition via Rank-1 Principal Submatrices -/

/-- **Theorem 1(1) (`\labelii[prop:extrays1]`)**: for `2 ≤ k ≤ n`, if `X ∈ kPsdClosure n k` has
all `k × k` principal submatrices of rank `1`, then `X` spans an extreme ray of
`kPsdClosure n k`. -/
theorem spansExtremeRay_kPsdClosure_of_forall_rank_one {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ kPsdClosure n k)
    (hrank : ∀ s : Finset (Fin n), s.card = k → (principalSubmatrix X.toMatrix s).rank = 1) :
    SpansExtremeRay (kPsdClosure n k) X := by
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := k)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hkn)
  have hs₀_ne : principalSubmatrix X.toMatrix s₀ ≠ 0 := by
    intro h0
    have hr := hrank s₀ hs₀
    rw [h0, Matrix.rank_zero] at hr
    omega
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b : s₀, principalSubmatrix X.toMatrix s₀ a b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs₀_ne (Matrix.ext hall)
  have hdiag_a₀ : X.toMatrix a₀.1 a₀.1 ≠ 0 := fun h0 ↦
    hab₀ (apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure hk hkn hX h0 b₀.1)
  let i₀ : Fin n := a₀.1
  set c₀ : ℝ := X.toMatrix i₀ i₀
  have hc₀_pos : 0 < c₀ :=
    lt_of_le_of_ne (diag_nonneg_of_mem_kPsdClosure (by omega) hkn hX i₀) (Ne.symm hdiag_a₀)
  have hX0 : X ≠ 0 := fun h0 ↦ hc₀_pos.ne' (by simp [c₀, h0])
  refine spansExtremeRay_iff_left.mpr ⟨hX, hX0, fun Y hY Z hZ hsum ↦ ?_⟩
  let r : ℝ := Y.toMatrix i₀ i₀ / c₀
  have hr_nonneg : 0 ≤ r :=
    div_nonneg (diag_nonneg_of_mem_kPsdClosure (by omega) hkn hY i₀) hc₀_pos.le
  have hsub_smul : ∀ s : Finset (Fin n), s.card = k →
      ∃ rs : ℝ, 0 ≤ rs ∧
        rs • principalSubmatrix X.toMatrix s = principalSubmatrix Y.toMatrix s := by
    intro s hs
    let e : Fin k ≃ s :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
    have hsum_e :
        (principalSubmatrix Y.toMatrix s).submatrix e e +
          (principalSubmatrix Z.toMatrix s).submatrix e e =
        (principalSubmatrix X.toMatrix s).submatrix e e := by
      ext a b
      let f := congrArg Matrix.SymmFrobenius.toMatrix hsum
      have hab := congrFun (congrFun f (e a).1) (e b).1
      simpa [] using hab
    have hrk_e : ((principalSubmatrix X.toMatrix s).submatrix e e).rank = 1 := by
      rw [rank_submatrix_equiv', hrank s hs]
    obtain ⟨rs, hrs_nn, hrs⟩ :=
      posSemidef_rank_one_add_eq_smul
        ((hX s hs).submatrix e) ((hY s hs).submatrix e) ((hZ s hs).submatrix e) hsum_e hrk_e
    refine ⟨rs, hrs_nn, ?_⟩
    ext a b
    have hab := congrFun (congrFun hrs (e.symm a)) (e.symm b)
    simpa using hab
  have hdiag_eq : ∀ i : Fin n, Y.toMatrix i i = r * X.toMatrix i i := by
    intro i
    rcases eq_or_ne i i₀ with rfl | hii₀
    · simp only [r, c₀]
      exact (div_mul_cancel₀ _ hc₀_pos.ne').symm
    · have hpair_le : ({i₀, i} : Finset (Fin n)).card ≤ k := by
        rw [Finset.card_pair hii₀.symm]
        exact hk
      obtain ⟨s, hsub_s, hs⟩ := Finset.exists_superset_card_eq hpair_le
        (by rw [Fintype.card_fin]; exact hkn)
      obtain ⟨rs, _, hrs⟩ := hsub_smul s hs
      have hi₀_s : i₀ ∈ s := hsub_s (Finset.mem_insert_self i₀ {i})
      have hi_s : i ∈ s := hsub_s (Finset.mem_insert_of_mem (Finset.mem_singleton_self i))
      have h0_eq : rs * X.toMatrix i₀ i₀ = Y.toMatrix i₀ i₀ :=
        congrFun (congrFun hrs ⟨i₀, hi₀_s⟩) ⟨i₀, hi₀_s⟩
      have hrs_eq : rs = r := by
        simp only [r, c₀]
        exact (eq_div_iff hc₀_pos.ne').mpr h0_eq
      have hi_eq : rs * X.toMatrix i i = Y.toMatrix i i :=
        congrFun (congrFun hrs ⟨i, hi_s⟩) ⟨i, hi_s⟩
      rw [← hi_eq, hrs_eq]
  refine ⟨r, hr_nonneg, ?_⟩
  ext i j
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · exact (hdiag_eq i).symm
  · have hpair_le : ({i, j} : Finset (Fin n)).card ≤ k := by
      rw [Finset.card_pair hij]
      exact hk
    obtain ⟨s, hsub_s, hs⟩ := Finset.exists_superset_card_eq hpair_le
      (by rw [Fintype.card_fin]; exact hkn)
    obtain ⟨rs, _, hrs⟩ := hsub_smul s hs
    have hi_s : i ∈ s := hsub_s (Finset.mem_insert_self i {j})
    have hj_s : j ∈ s := hsub_s (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    by_cases hii : X.toMatrix i i = 0
    · have hXij : X.toMatrix i j = 0 :=
        apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure hk hkn hX hii j
      have hYii : Y.toMatrix i i = 0 := by rw [hdiag_eq i, hii, mul_zero]
      have hYij : Y.toMatrix i j = 0 :=
        apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure hk hkn hY hYii j
      rw [hXij, hYij, mul_zero]
    · have hi_eq : rs * X.toMatrix i i = Y.toMatrix i i :=
        congrFun (congrFun hrs ⟨i, hi_s⟩) ⟨i, hi_s⟩
      have hrs_eq : rs = r := mul_right_cancel₀ hii (hi_eq.trans (hdiag_eq i))
      have hij_eq : rs * X.toMatrix i j = Y.toMatrix i j :=
        congrFun (congrFun hrs ⟨i, hi_s⟩) ⟨j, hj_s⟩
      rw [← hij_eq, hrs_eq]

/-! ### 2. Theorem 1(2): Complete Extreme-Ray Characterization for $\mathcal{S}_+^{n,2}$ -/

private lemma symmUnitPair_isSymm {n : ℕ} (i j : Fin n) :
    (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply]
  have hc1 : (i = b ∧ j = a) ↔ (j = a ∧ i = b) := and_comm
  have hc2 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
  simp only [hc1, hc2, add_comm]

private noncomputable def symmUnitPair {n : ℕ} (i j : Fin n) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))
    (symmUnitPair_isSymm i j)

private lemma symmUnitPair_toMatrix_apply {n : ℕ} (i j a b : Fin n) :
    (symmUnitPair i j).toMatrix a b =
      (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0) := by
  simp [symmUnitPair, Matrix.single_apply, eq_comm]

private lemma symmUnitPair_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    symmUnitPair i j ≠ 0 := by
  intro h0
  have hval := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h0) i) j
  simp [symmUnitPair_toMatrix_apply, hij] at hval

/-- **Theorem 1(2) (`\labelii[prop:extrays2]`, sharp characterization)**: for `2 ≤ n`,
`X : Matrix.SymmFrobenius (Fin n)` spans an extreme ray of `kPsdClosure n 2` if and only if
`X ∈ kPsdClosure n 2`, `X ≠ 0`, and every `2 × 2` principal submatrix of `X` has rank `≤ 1`. -/
theorem spansExtremeRay_kPsdClosure_two_iff {n : ℕ} (hn : 2 ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} :
    SpansExtremeRay (kPsdClosure n 2) X ↔
      X ∈ kPsdClosure n 2 ∧ X ≠ 0 ∧
        ∀ s : Finset (Fin n), s.card = 2 → (principalSubmatrix X.toMatrix s).rank ≤ 1 := by
  refine ⟨fun hex ↦ ?_, fun ⟨hX, hX0, hrank⟩ ↦ ?_⟩
  · obtain ⟨hX, _, hdecomp⟩ := spansExtremeRay_iff.mp hex
    refine ⟨hX, hex.1, fun s hs ↦ ?_⟩
    by_contra hnot_le
    have hgt1 : 1 < (principalSubmatrix X.toMatrix s).rank := Nat.lt_of_not_le hnot_le
    let e : Fin 2 ≃ s :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
    have he_rank : 1 < ((principalSubmatrix X.toMatrix s).submatrix e e).rank := by
      rw [rank_submatrix_equiv']
      exact hgt1
    have hdet_ne : ((principalSubmatrix X.toMatrix s).submatrix e e).det ≠ 0 := by
      intro hdet0
      have hpos : ((principalSubmatrix X.toMatrix s).submatrix e e).PosSemidef :=
        (hX s hs).submatrix e
      have hsub_le : ((principalSubmatrix X.toMatrix s).submatrix e e).rank ≤ 1 := by
        by_contra hgt
        have hfull : ((principalSubmatrix X.toMatrix s).submatrix e e).rank = 2 := by
          have hle := ((principalSubmatrix X.toMatrix s).submatrix e e).rank_le_card_width
          simp only [Fintype.card_fin] at hle
          omega
        have hinj : Function.Injective ((principalSubmatrix X.toMatrix s).submatrix e e).mulVec :=
          (Matrix.rank_eq_card_iff_mulVec_injective _).mp (by rwa [Fintype.card_fin])
        have hpd : ((principalSubmatrix X.toMatrix s).submatrix e e).PosDef := by
          refine Matrix.PosDef.of_dotProduct_mulVec_pos hpos.isHermitian fun v hv ↦ ?_
          have hmul : ((principalSubmatrix X.toMatrix s).submatrix e e) *ᵥ v ≠ 0 := fun h0 ↦
            hv (hinj (h0.trans (Matrix.mulVec_zero _).symm))
          have hne0 : star v ⬝ᵥ
              (((principalSubmatrix X.toMatrix s).submatrix e e) *ᵥ v) ≠ 0 := fun h0 ↦
            hmul (hpos.dotProduct_mulVec_zero_iff.mp h0)
          exact lt_of_le_of_ne (hpos.dotProduct_mulVec_nonneg v) (Ne.symm hne0)
        exact hpd.det_pos.ne' hdet0
      omega
    have hdet_pos : 0 < ((principalSubmatrix X.toMatrix s).submatrix e e).det :=
      lt_of_le_of_ne ((hX s hs).submatrix e).det_nonneg (Ne.symm hdet_ne)
    rw [Matrix.det_fin_two] at hdet_pos
    let i : Fin n := (e 0).1
    let j : Fin n := (e 1).1
    have hij : i ≠ j := fun h ↦ by
      have : (0 : Fin 2) = 1 := e.injective (Subtype.ext h)
      omega
    have hs_eq : s = {i, j} := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hs, Finset.card_pair hij])
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      have hfin : e.symm ⟨x, hx⟩ = 0 ∨ e.symm ⟨x, hx⟩ = 1 := by
        generalize e.symm ⟨x, hx⟩ = z
        fin_cases z <;> simp
      rcases hfin with h0 | h1
      · left
        exact congrArg (fun a : s ↦ a.1) (e.symm_apply_eq.mp h0)
      · right
        exact congrArg (fun a : s ↦ a.1) (e.symm_apply_eq.mp h1)
    have hminor_pos : 0 < X.toMatrix i i * X.toMatrix j j - (X.toMatrix i j) ^ 2 := by
      simp only [Matrix.submatrix_apply] at hdet_pos
      rw [X.toMatrix_apply_comm (e 1).1 (e 0).1] at hdet_pos
      change 0 < X.toMatrix i i * X.toMatrix j j - X.toMatrix i j * X.toMatrix i j at hdet_pos
      linarith [sq (X.toMatrix i j)]
    let δ : ℝ := X.toMatrix i i * X.toMatrix j j - (X.toMatrix i j) ^ 2
    let ε : ℝ := min 1 (δ / (2 * |X.toMatrix i j| + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hminor_pos (by positivity))
    let E := symmUnitPair i j
    have hpert : ∀ σ : ℝ, |σ| ≤ ε → X + σ • E ∈ kPsdClosure n 2 := by
      intro σ hσ t ht
      by_cases hts : t = s
      · subst hts
        let et : Fin 2 ≃ t :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact ht)).symm
        rw [← Matrix.posSemidef_submatrix_equiv et]
        refine posSemidef_of_proper_principalSubmatrix_posSemidef_of_det_nonneg
          ((principalSubmatrix_isSymm (X + σ • E).isSymm_toMatrix t).submatrix et)
          (fun u hu ↦ ?_) ?_
        · rcases Nat.eq_zero_or_pos u.card with hu0 | hu1
          · have hu_eq : u = ∅ := Finset.card_eq_zero.mp hu0
            subst hu_eq
            refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
              ⟨by ext a; exact False.elim (Finset.notMem_empty a.1 a.2), fun x ↦ by simp⟩
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : u.card = 1)
            subst ha
            refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
              ⟨((principalSubmatrix_isSymm (X + σ • E).isSymm_toMatrix t).submatrix et).submatrix _,
               fun x ↦ ?_⟩
            rw [star_trivial]
            simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique,
              Matrix.submatrix_apply, map_add, map_smul, Matrix.add_apply,
              Matrix.smul_apply, smul_eq_mul, E, symmUnitPair_toMatrix_apply]
            have hne_ij : ¬ ((et (default : ({a} : Finset (Fin 2))).1).1 = i ∧
                (et (default : ({a} : Finset (Fin 2))).1).1 = j) :=
              fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
            have hne_ji : ¬ ((et (default : ({a} : Finset (Fin 2))).1).1 = j ∧
                (et (default : ({a} : Finset (Fin 2))).1).1 = i) :=
              fun ⟨h1, h2⟩ ↦ hij (h2.symm.trans h1)
            simp only [hne_ij, hne_ji, ↓reduceIte, add_zero, mul_zero]
            have hd_nn : 0 ≤ X.toMatrix (et (default : ({a} : Finset (Fin 2))).1).1
                (et (default : ({a} : Finset (Fin 2))).1).1 :=
              diag_nonneg_of_mem_kPsdClosure (by omega) hn hX _
            nlinarith [sq_nonneg (x default)]
        · rw [Matrix.det_submatrix_equiv_self]
          let vi : ({i, j} : Finset (Fin n)) := ⟨i, Finset.mem_insert_self i {j}⟩
          let vj : ({i, j} : Finset (Fin n)) :=
            ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
          let e2 : Fin 2 ≃ ({i, j} : Finset (Fin n)) :=
            { toFun := ![vi, vj]
              invFun := fun x ↦ if x.1 = i then 0 else 1
              left_inv := fun a ↦ by
                match a with
                | 0 => simp [vi]
                | 1 => simp [vj, hij.symm]
              right_inv := fun x ↦ by
                rcases Finset.mem_insert.mp x.2 with h1 | h2
                · ext; simp [vi, h1]
                · rw [Finset.mem_singleton] at h2
                  ext; simp [vj, h2, hij.symm] }
          have hdet_eq : (principalSubmatrix (X + σ • E).toMatrix t).det =
              ((principalSubmatrix (X + σ • E).toMatrix {i, j}).submatrix e2 e2).det := by
            let hequiv : t ≃ ({i, j} : Finset (Fin n)) :=
              { toFun := fun x ↦ ⟨x.1, hs_eq ▸ x.2⟩
                invFun := fun x ↦ ⟨x.1, hs_eq.symm ▸ x.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [← Matrix.det_submatrix_equiv_self (e2.trans hequiv.symm)]
            congr 1
          rw [hdet_eq, Matrix.det_fin_two]
          have h00 : ((principalSubmatrix (X + σ • E).toMatrix {i, j}).submatrix e2 e2) 0 0 =
              X.toMatrix i i := by
            simp [e2, vi, E, symmUnitPair_toMatrix_apply, hij]
          have h11 : ((principalSubmatrix (X + σ • E).toMatrix {i, j}).submatrix e2 e2) 1 1 =
              X.toMatrix j j := by
            simp [e2, vj, E, symmUnitPair_toMatrix_apply, hij.symm]
          have h01 : ((principalSubmatrix (X + σ • E).toMatrix {i, j}).submatrix e2 e2) 0 1 =
              X.toMatrix i j + σ := by
            simp [e2, vi, vj, E, symmUnitPair_toMatrix_apply, hij]
          have h10 : ((principalSubmatrix (X + σ • E).toMatrix {i, j}).submatrix e2 e2) 1 0 =
              X.toMatrix i j + σ := by
            simp [e2, vi, vj, E, symmUnitPair_toMatrix_apply, hij.symm,
              X.toMatrix_apply_comm j i]
          rw [h00, h11, h01, h10]
          have hσ1 : |σ| ≤ 1 := le_trans hσ (min_le_left _ _)
          have hσ2 : |σ| ≤ δ / (2 * |X.toMatrix i j| + 1) := le_trans hσ (min_le_right _ _)
          have hden : 0 < 2 * |X.toMatrix i j| + 1 := by positivity
          have hprod : |σ| * (2 * |X.toMatrix i j| + 1) ≤ δ := (le_div_iff₀ hden).mp hσ2
          have habs_quad : |σ * (2 * X.toMatrix i j + σ)| ≤ |σ| * (2 * |X.toMatrix i j| + 1) := by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg σ)
            calc |2 * X.toMatrix i j + σ|
              _ ≤ |2 * X.toMatrix i j| + |σ| := abs_add_le _ _
              _ = 2 * |X.toMatrix i j| + |σ| := by rw [abs_mul, abs_of_pos two_pos]
              _ ≤ 2 * |X.toMatrix i j| + 1 := by linarith
          have hle_δ : σ * (2 * X.toMatrix i j + σ) ≤ δ :=
            (le_abs_self _).trans (habs_quad.trans hprod)
          have hδ_def : X.toMatrix i i * X.toMatrix j j - (X.toMatrix i j) ^ 2 = δ := rfl
          linarith
      · have hsame :
            principalSubmatrix (X + σ • E).toMatrix t = principalSubmatrix X.toMatrix t := by
          ext ⟨a, ha⟩ ⟨b, hb⟩
          simp only [Matrix.submatrix_apply, map_add, map_smul,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E, symmUnitPair_toMatrix_apply]
          have hnot : ¬ (a = i ∧ b = j) ∧ ¬ (a = j ∧ b = i) := by
            refine ⟨fun ⟨hai, hbj⟩ ↦ hts ?_, fun ⟨haj, hbi⟩ ↦ hts ?_⟩
            · have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ t := by
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hy2
                · exact hai ▸ ha
                · rw [Finset.mem_singleton] at hy2
                  exact hy2 ▸ (hbj ▸ hb)
              have heq_t : ({i, j} : Finset (Fin n)) = t :=
                Finset.eq_of_subset_of_card_le hpair_sub (by rw [ht, Finset.card_pair hij])
              rw [hs_eq, heq_t]
            · have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ t := by
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hy2
                · exact hbi ▸ hb
                · rw [Finset.mem_singleton] at hy2
                  exact hy2 ▸ (haj ▸ ha)
              have heq_t : ({i, j} : Finset (Fin n)) = t :=
                Finset.eq_of_subset_of_card_le hpair_sub (by rw [ht, Finset.card_pair hij])
              rw [hs_eq, heq_t]
          simp [hnot.1, hnot.2]
        rw [hsame]
        exact hX t ht
    have hminus : X + (-ε) • E ∈ kPsdClosure n 2 :=
      hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    have hplus : X + ε • E ∈ kPsdClosure n 2 :=
      hpert ε (by rw [abs_of_pos hε_pos])
    have hhalf1 : (1 / 2 : ℝ) • (X + (-ε) • E) ∈ kPsdClosure n 2 :=
      (kPsdClosure n 2).toPointedCone.smul_mem (by norm_num) hminus
    have hhalf2 : (1 / 2 : ℝ) • (X + ε • E) ∈ kPsdClosure n 2 :=
      (kPsdClosure n 2).toPointedCone.smul_mem (by norm_num) hplus
    have hsum_X : (1 / 2 : ℝ) • (X + (-ε) • E) + (1 / 2 : ℝ) • (X + ε • E) = X := by
      ext a b
      simp
      ring
    obtain ⟨⟨r, _, hr_eq⟩, _⟩ := hdecomp _ hhalf1 _ hhalf2 hsum_X
    have hE0 : (r - 1 / 2) • X = (-((1 / 2 : ℝ) * ε)) • E := by
      ext a b
      have h1 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hr_eq) a) b
      simp only [map_smul, map_add, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h1 ⊢
      linarith
    have hc0 : -((1 / 2 : ℝ) * ε) ≠ 0 := by nlinarith
    have hEX : ((-((1 / 2 : ℝ) * ε))⁻¹ * (r - 1 / 2)) • X = E := by
      rw [mul_smul, hE0, inv_smul_smul₀ hc0]
    set c : ℝ := (-((1 / 2 : ℝ) * ε))⁻¹ * (r - 1 / 2)
    have hc_ne : c ≠ 0 := fun hc0' ↦
      symmUnitPair_ne_zero hij (by rw [← (show c • X = symmUnitPair i j from hEX), hc0', zero_smul])
    have hX_ii : X.toMatrix i i = 0 := by
      have h1 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hEX) i) i
      simp [map_smul, Matrix.smul_apply, smul_eq_mul, E, symmUnitPair_toMatrix_apply, hij] at h1
      exact h1.resolve_left hc_ne
    rw [hX_ii, zero_mul, zero_sub] at hminor_pos
    nlinarith [sq_nonneg (X.toMatrix i j)]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, X.toMatrix i₀ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hX0
      ext a b
      exact apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure (le_refl 2) hn hX (hall a) b
    set c₀ : ℝ := X.toMatrix i₀ i₀
    have hc₀_pos : 0 < c₀ :=
      lt_of_le_of_ne (diag_nonneg_of_mem_kPsdClosure (by omega) hn hX i₀) (Ne.symm hi₀)
    refine spansExtremeRay_iff_left.mpr ⟨hX, hX0, fun Y hY Z hZ hsum ↦ ?_⟩
    let r : ℝ := Y.toMatrix i₀ i₀ / c₀
    have hr_nonneg : 0 ≤ r :=
      div_nonneg (diag_nonneg_of_mem_kPsdClosure (by omega) hn hY i₀) hc₀_pos.le
    have hpair_smul : ∀ {a b : Fin n}, a ≠ b → X.toMatrix a a ≠ 0 →
        ∃ rs : ℝ, 0 ≤ rs ∧
          rs • principalSubmatrix X.toMatrix ({a, b} : Finset (Fin n)) =
            principalSubmatrix Y.toMatrix ({a, b} : Finset (Fin n)) := by
      intro a b hab haa
      have hs : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
      have hrank1 : (principalSubmatrix X.toMatrix ({a, b} : Finset (Fin n))).rank = 1 := by
        refine le_antisymm (hrank {a, b} hs) ?_
        by_contra hlt
        have hr0 : (principalSubmatrix X.toMatrix ({a, b} : Finset (Fin n))).rank = 0 := by omega
        have hm0 : principalSubmatrix X.toMatrix ({a, b} : Finset (Fin n)) = 0 :=
          eq_zero_of_rank_eq_zero hr0
        have ha0 := congrFun (congrFun hm0 ⟨a, Finset.mem_insert_self a {b}⟩)
          ⟨a, Finset.mem_insert_self a {b}⟩
        exact haa ha0
      let e : Fin 2 ≃ ({a, b} : Finset (Fin n)) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
      have hsum_e : (principalSubmatrix Y.toMatrix ({a, b} : Finset (Fin n))).submatrix e e +
          (principalSubmatrix Z.toMatrix ({a, b} : Finset (Fin n))).submatrix e e =
          (principalSubmatrix X.toMatrix ({a, b} : Finset (Fin n))).submatrix e e := by
        ext p q
        let f := congrArg Matrix.SymmFrobenius.toMatrix hsum
        have hpq := congrFun (congrFun f (e p).1) (e q).1
        simpa [] using hpq
      have hrk_e :
          ((principalSubmatrix X.toMatrix ({a, b} : Finset (Fin n))).submatrix e e).rank = 1 := by
        rw [rank_submatrix_equiv', hrank1]
      obtain ⟨rs, hrs_nn, hrs⟩ := posSemidef_rank_one_add_eq_smul
        ((hX {a, b} hs).submatrix e) ((hY {a, b} hs).submatrix e) ((hZ {a, b} hs).submatrix e)
        hsum_e hrk_e
      refine ⟨rs, hrs_nn, ?_⟩
      ext p q
      have hpq := congrFun (congrFun hrs (e.symm p)) (e.symm q)
      simpa using hpq
    have hdiag_eq : ∀ i : Fin n, Y.toMatrix i i = r * X.toMatrix i i := by
      intro i
      rcases eq_or_ne i i₀ with rfl | hii₀
      · simp only [r, c₀]
        exact (div_mul_cancel₀ _ hc₀_pos.ne').symm
      · obtain ⟨rs, _, hrs⟩ := hpair_smul hii₀.symm hi₀
        have hi₀_mem : i₀ ∈ ({i₀, i} : Finset (Fin n)) := Finset.mem_insert_self i₀ {i}
        have hi_mem : i ∈ ({i₀, i} : Finset (Fin n)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self i)
        have h0_eq : rs * X.toMatrix i₀ i₀ = Y.toMatrix i₀ i₀ :=
          congrFun (congrFun hrs ⟨i₀, hi₀_mem⟩) ⟨i₀, hi₀_mem⟩
        have hrs_eq : rs = r := by
          simp only [r, c₀]
          exact (eq_div_iff hc₀_pos.ne').mpr h0_eq
        have hi_eq : rs * X.toMatrix i i = Y.toMatrix i i :=
          congrFun (congrFun hrs ⟨i, hi_mem⟩) ⟨i, hi_mem⟩
        rw [← hi_eq, hrs_eq]
    refine ⟨r, hr_nonneg, ?_⟩
    ext i j
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · exact (hdiag_eq i).symm
    · by_cases hii : X.toMatrix i i = 0
      · have hXij : X.toMatrix i j = 0 :=
          apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure (le_refl 2) hn hX hii j
        have hYii : Y.toMatrix i i = 0 := by rw [hdiag_eq i, hii, mul_zero]
        have hYij : Y.toMatrix i j = 0 :=
          apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure (le_refl 2) hn hY hYii j
        rw [hXij, hYij, mul_zero]
      · obtain ⟨rs, _, hrs⟩ := hpair_smul hij hii
        have hi_mem : i ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_self i {j}
        have hj_mem : j ∈ ({i, j} : Finset (Fin n)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        have hi_eq : rs * X.toMatrix i i = Y.toMatrix i i :=
          congrFun (congrFun hrs ⟨i, hi_mem⟩) ⟨i, hi_mem⟩
        have hrs_eq : rs = r := mul_right_cancel₀ hii (hi_eq.trans (hdiag_eq i))
        have hij_eq : rs * X.toMatrix i j = Y.toMatrix i j :=
          congrFun (congrFun hrs ⟨i, hi_mem⟩) ⟨j, hj_mem⟩
        rw [← hij_eq, hrs_eq]

/-- **Theorem 1(2) (`\labelii[prop:extrays2]`, literal rank-`1` form under nonzero diagonals)**:
for `2 ≤ n`, if every diagonal entry of `X` is nonzero, then `X` spans an extreme ray of
`kPsdClosure n 2` if and only if `X ∈ kPsdClosure n 2` and every `2 × 2` principal submatrix of `X`
has rank `1`. -/
theorem spansExtremeRay_kPsdClosure_two_iff_rank_one_of_diag_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} (hdiag : ∀ i : Fin n, X.toMatrix i i ≠ 0) :
    SpansExtremeRay (kPsdClosure n 2) X ↔
      X ∈ kPsdClosure n 2 ∧
        ∀ s : Finset (Fin n), s.card = 2 → (principalSubmatrix X.toMatrix s).rank = 1 := by
  rw [spansExtremeRay_kPsdClosure_two_iff hn]
  refine ⟨fun ⟨hX, _, hle1⟩ ↦ ⟨hX, fun s hs ↦ ?_⟩, fun ⟨hX, h1⟩ ↦ ⟨hX, ?_, fun s hs ↦ (h1 s hs).le⟩⟩
  · refine le_antisymm (hle1 s hs) ?_
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    by_contra hlt
    have hr0 : (principalSubmatrix X.toMatrix s).rank = 0 := by omega
    have hm0 : principalSubmatrix X.toMatrix s = 0 := eq_zero_of_rank_eq_zero hr0
    exact hdiag a (congrFun (congrFun hm0 ⟨a, ha⟩) ⟨a, ha⟩)
  · intro h0
    have : 0 < n := by omega
    exact hdiag ⟨0, this⟩ (by rw [h0]; rfl)

/-! ### 3. Theorem 1(3): Complete Extreme-Ray Characterization for $\mathcal{S}_+^{n,n-1}$ -/

/-- **Theorem 1(3) (`\labelii[prop:extrays3]`, sharp characterization)**: for `3 ≤ n`,
`X : Matrix.SymmFrobenius (Fin n)` spans an extreme ray of `kPsdClosure n (n - 1)` if and only if
`X ∈ kPsdClosure n (n - 1)` and either `X.toMatrix.rank = 1` or every `(n - 1) × (n - 1)`
principal submatrix of `X` has rank `n - 2` with `X.toMatrix.det < 0`. -/
theorem spansExtremeRay_kPsdClosure_pred_iff {n : ℕ} (hn : 3 ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} :
    SpansExtremeRay (kPsdClosure n (n - 1)) X ↔
      X ∈ kPsdClosure n (n - 1) ∧
        (X.toMatrix.rank = 1 ∨
          ((∀ i : Fin n,
              (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank = n - 2) ∧
            X.toMatrix.det < 0)) := by
  refine ⟨fun hex ↦ ?_, fun ⟨hX, hcases⟩ ↦ ?_⟩
  · obtain ⟨hX, hX0, _⟩ := spansExtremeRay_iff.mp hex
    refine ⟨hX, ?_⟩
    have hX_ne : X.toMatrix ≠ 0 := fun h0 ↦
      hX0 (Matrix.SymmFrobenius.ext fun i j ↦ congrFun (congrFun h0 i) j)
    have hrank_pos : 1 ≤ X.toMatrix.rank := by
      by_contra hlt
      have hr0 : X.toMatrix.rank = 0 := by omega
      exact hX_ne (eq_zero_of_rank_eq_zero hr0)
    rcases eq_or_lt_of_le hrank_pos with hr1 | hr_gt1
    · exact Or.inl hr1.symm
    · right
      have hsub_rank : ∀ i : Fin n,
          (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank = n - 2 := by
        intro i
        have hnot_lt : ¬ (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank < n - 2 :=
          fun hlt ↦ not_spansExtremeRay_of_exists_principalSubmatrix_rank_lt hX hr_gt1 ⟨i, hlt⟩ hex
        have hle_pred : (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank ≤ n - 1 := by
          have hle := (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank_le_card_width
          rwa [Fintype.card_coe, card_compl_singleton] at hle
        have hnot_eq : (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank ≠ n - 1 := by
          intro heq
          refine not_spansExtremeRay_of_exists_principalSubmatrix_fullRank hn hX
            (fun j ↦ ?_) ⟨i, heq⟩ hex
          have hnot_lt_j :
              ¬ (principalSubmatrix X.toMatrix ({j}ᶜ : Finset (Fin n))).rank < n - 2 := fun hlt ↦
            not_spansExtremeRay_of_exists_principalSubmatrix_rank_lt hX hr_gt1 ⟨j, hlt⟩ hex
          omega
        omega
      refine ⟨hsub_rank, ?_⟩
      by_contra hdet_nonneg
      push Not at hdet_nonneg
      have hX_psd : X.toMatrix.PosSemidef := by
        refine posSemidef_of_proper_principalSubmatrix_posSemidef_of_det_nonneg X.isSymm_toMatrix
          (fun s hs ↦ ?_) hdet_nonneg
        exact mem_kPsdClosure_of_le (Nat.le_pred_of_lt hs) (Nat.pred_le _) hX s rfl
      exact not_spansExtremeRay_of_posSemidef_of_one_lt_rank hX_psd hr_gt1 hex
  · rcases hcases with hr1 | ⟨hrank, hdet⟩
    · have hX0 : X ≠ 0 := by
        intro h0
        subst h0
        have hd : (0 : Matrix.SymmFrobenius (Fin n)).toMatrix = 0 := rfl
        rw [hd, Matrix.rank_zero] at hr1
        omega
      refine spansExtremeRay_iff_left.mpr ⟨hX, hX0, fun A hA B hB hsum ↦ ?_⟩
      have hX2 : X ∈ kPsdClosure n 2 := mem_kPsdClosure_of_le (by omega) (by omega) hX
      have hA2 : A ∈ kPsdClosure n 2 := mem_kPsdClosure_of_le (by omega) (by omega) hA
      have hB2 : B ∈ kPsdClosure n 2 := mem_kPsdClosure_of_le (by omega) (by omega) hB
      have h2_le1 : ∀ s : Finset (Fin n), s.card = 2 →
          (principalSubmatrix X.toMatrix s).rank ≤ 1 := by
        intro s _
        rw [← hr1]
        exact principalSubmatrix_rank_le X.toMatrix s
      have hex2 : SpansExtremeRay (kPsdClosure n 2) X :=
        (spansExtremeRay_kPsdClosure_two_iff (by omega)).mpr ⟨hX2, hX0, h2_le1⟩
      exact (spansExtremeRay_iff_left.mp hex2).2.2 A hA2 B hB2 hsum
    · exact spansExtremeRay_kPsdClosure_pred_of_corank_one_det_neg hn hX hrank hdet

/-- **Theorem 1(3) (`\labelii[prop:extrays3]`, literal submatrix-rank form under nonzero
diagonals)**: for `3 ≤ n`, if every diagonal entry of `X` is nonzero, then `X` spans an extreme
ray of `kPsdClosure n (n - 1)` if and only if `X ∈ kPsdClosure n (n - 1)` and either every
`(n - 1) × (n - 1)` principal submatrix has rank `1`, or every `(n - 1) × (n - 1)` principal
submatrix has rank `n - 2` with `X.toMatrix.det < 0`. -/
theorem spansExtremeRay_kPsdClosure_pred_iff_of_diag_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} (hdiag : ∀ i : Fin n, X.toMatrix i i ≠ 0) :
    SpansExtremeRay (kPsdClosure n (n - 1)) X ↔
      X ∈ kPsdClosure n (n - 1) ∧
        ((∀ i : Fin n, (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank = 1) ∨
          ((∀ i : Fin n,
              (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank = n - 2) ∧
            X.toMatrix.det < 0)) := by
  refine ⟨fun hex ↦ ?_, fun ⟨hX, hcases⟩ ↦ ?_⟩
  · obtain ⟨hX, hr1 | hcor⟩ := (spansExtremeRay_kPsdClosure_pred_iff hn).mp hex
    · refine ⟨hX, Or.inl fun i ↦ ?_⟩
      refine le_antisymm ((principalSubmatrix_rank_le X.toMatrix ({i}ᶜ : Finset (Fin n))).trans
        (by rw [hr1])) ?_
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∈ ({i}ᶜ : Finset (Fin n)) :=
        Finset.card_pos.mp (by rw [card_compl_singleton]; omega)
      by_contra hlt
      have hr0 : (principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n))).rank = 0 := by omega
      have hm0 : principalSubmatrix X.toMatrix ({i}ᶜ : Finset (Fin n)) = 0 :=
        eq_zero_of_rank_eq_zero hr0
      exact hdiag j (congrFun (congrFun hm0 ⟨j, hj⟩) ⟨j, hj⟩)
    · exact ⟨hX, Or.inr hcor⟩
  · rcases hcases with h1 | ⟨hrank, hdet⟩
    · refine spansExtremeRay_kPsdClosure_of_forall_rank_one (by omega) (by omega) hX fun s hs ↦ ?_
      obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ s := by
        by_contra hall
        push Not at hall
        have huniv : s = Finset.univ := Finset.eq_univ_of_forall hall
        have hcard := congrArg Finset.card huniv
        rw [hs, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      have hsub : s ⊆ ({i}ᶜ : Finset (Fin n)) := fun x hx ↦
        Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr fun hxi ↦ hi (hxi ▸ hx))
      have heq : s = ({i}ᶜ : Finset (Fin n)) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hs, card_compl_singleton])
      subst heq
      exact h1 i
    · exact spansExtremeRay_kPsdClosure_pred_of_corank_one_det_neg hn hX hrank hdet

/-! ### 4. Spectral Structure of $G(m, m)$ and Corollary 12 -/

private lemma blekhermanMatrix_diag_quadForm {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    x ⬝ᵥ ((blekhermanMatrix m m).toMatrix *ᵥ x) =
      (1 / (2 * ((m : ℝ) - 1))) * ∑ a : Fin m, ∑ b : Fin m, (x a - x b) ^ 2 := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hsum_sq : ∑ a : Fin m, ∑ b : Fin m, (x a - x b) ^ 2 =
      2 * (m : ℝ) * (∑ a : Fin m, (x a) ^ 2) - 2 * (∑ a : Fin m, ∑ b : Fin m, x a * x b) := by
    have h1 : ∀ a b : Fin m, (x a - x b) ^ 2 = (x a) ^ 2 + (x b) ^ 2 - 2 * (x a * x b) :=
      fun a b ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum_sq]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hrow : ∀ a : Fin m,
      ∑ b : Fin m, x a * ((blekhermanMatrix m m).toMatrix a b * x b) =
        ((m : ℝ) / ((m : ℝ) - 1)) * (x a) ^ 2 -
          (1 / ((m : ℝ) - 1)) * ∑ b : Fin m, x a * x b := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hdiag : x a * ((blekhermanMatrix m m).toMatrix a a * x a) = (x a) ^ 2 := by
      rw [blekhermanMatrix_toMatrix_apply_diag (by omega)]
      ring
    have hoff : ∑ b ∈ Finset.univ.erase a,
        x a * ((blekhermanMatrix m m).toMatrix a b * x b) =
        (-1 / ((m : ℝ) - 1)) * ∑ b ∈ Finset.univ.erase a, x a * x b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      rw [blekhermanMatrix_toMatrix_apply_offDiag hba]
      ring
    have herase : ∑ b ∈ Finset.univ.erase a, x a * x b =
        (∑ b : Fin m, x a * x b) - (x a) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ x a * x b) (Finset.mem_univ a)]
      ring
    rw [hdiag, hoff, herase]
    field_simp [hm1]
    ring
  simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp [hm1]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma blekhermanMatrix_diag_posSemidef {m : ℕ} (hm : 2 ≤ m) :
    (blekhermanMatrix m m).toMatrix.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_blekhermanRawMatrix m m), fun x ↦ ?_⟩
  rw [star_trivial, blekhermanMatrix_diag_quadForm hm]
  have hden : (0 : ℝ) < 2 * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  exact mul_nonneg (div_nonneg zero_le_one hden.le)
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)

private lemma blekhermanMatrix_diag_rank {m : ℕ} (hm : 2 ≤ m) :
    (blekhermanMatrix m m).toMatrix.rank = m - 1 := by
  let G := (blekhermanMatrix m m).toMatrix
  let oneVec : Fin m → ℝ := fun _ ↦ 1
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hone_ne : oneVec ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp [oneVec] at this
  have hker_eq : LinearMap.ker G.mulVecLin = Submodule.span ℝ ({oneVec} : Set (Fin m → ℝ)) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hquad0 : x ⬝ᵥ (G *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
      rw [blekhermanMatrix_diag_quadForm hm] at hquad0
      have hden : (0 : ℝ) < 2 * ((m : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have hpos_c : 0 < 1 / (2 * ((m : ℝ) - 1)) := div_pos zero_lt_one hden
      have hsum0 : ∑ a : Fin m, ∑ b : Fin m, (x a - x b) ^ 2 = 0 :=
        (mul_eq_zero.mp hquad0).resolve_left hpos_c.ne'
      have hconst : ∀ a : Fin m, x a = x ⟨0, by omega⟩ := by
        intro a
        have ha0 : ∑ b : Fin m, (x a - x b) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 a (Finset.mem_univ a)
        have hab0 : (x a - x ⟨0, by omega⟩) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp ha0
            ⟨0, by omega⟩ (Finset.mem_univ _)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)
      rw [Submodule.mem_span_singleton]
      refine ⟨x ⟨0, by omega⟩, funext fun a ↦ ?_⟩
      simp [oneVec, hconst a]
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, oneVec, mul_one, G]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        blekhermanMatrix_toMatrix_apply_diag (by omega)]
      have hoff : ∑ b ∈ Finset.univ.erase a, (blekhermanMatrix m m).toMatrix a b =
          ((m : ℝ) - 1) * (-1 / ((m : ℝ) - 1)) := by
        have hsum : ∑ b ∈ Finset.univ.erase a, (blekhermanMatrix m m).toMatrix a b =
            ∑ _b ∈ Finset.univ.erase a, (-1 / ((m : ℝ) - 1)) :=
          Finset.sum_congr rfl fun b hb ↦
            blekhermanMatrix_toMatrix_apply_offDiag (Finset.ne_of_mem_erase hb).symm
        rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hoff]
      field_simp [hm1]
      ring
  have h := G.mulVecLin.finrank_range_add_finrank_ker
  rw [hker_eq, finrank_span_singleton hone_ne, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  change G.rank + 1 = m at h
  change G.rank = m - 1
  omega

private lemma blekhermanMatrix_pred_det {n : ℕ} (hn : 3 ≤ n) :
    (blekhermanMatrix n (n - 1)).toMatrix.det < 0 := by
  set m : ℕ := n - 1
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
    linarith
  let c : ℝ := (m : ℝ) / ((m : ℝ) - 1)
  have hc_pos : 0 < c := div_pos hm_pos hm1_pos
  let u : Fin n → ℝ := fun _ ↦ 1 / Real.sqrt (m : ℝ)
  have hmat : (blekhermanMatrix n m).toMatrix =
      c • ((1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.vecMulVec u u) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul, u]
    have hsq : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) = 1 / (m : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hm_pos.le]
    by_cases hij : i = j
    · subst hij
      rw [blekhermanMatrix_toMatrix_apply_diag (by omega), Matrix.one_apply_eq, hsq]
      simp only [c]
      field_simp [hm_pos.ne', hm1_pos.ne']
    · rw [blekhermanMatrix_toMatrix_apply_offDiag hij, Matrix.one_apply_ne hij, hsq]
      simp only [c]
      field_simp [hm_pos.ne', hm1_pos.ne']
      ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin, TauCeti.det_one_sub_vecMulVec u]
  have hdot : u ⬝ᵥ u = (n : ℝ) / (m : ℝ) := by
    simp only [dotProduct, u]
    have hsq : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) = 1 / (m : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hm_pos.le]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rw [hdot]
  have hneg : 1 - (n : ℝ) / (m : ℝ) < 0 := by
    have hnm : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    rw [sub_lt_zero, one_lt_div hm_pos]
    exact hnm
  exact mul_neg_of_pos_of_neg (pow_pos hc_pos n) hneg

/-- **Corollary 12**: for `3 ≤ n`, the Blekherman generator
`blekhermanMatrix n (n - 1)` spans an extreme ray of `kPsdClosure n (n - 1)`. -/
theorem blekhermanMatrix_pred_spansExtremeRay {n : ℕ} (hn : 3 ≤ n) :
    SpansExtremeRay (kPsdClosure n (n - 1)) (blekhermanMatrix n (n - 1)) := by
  have hsub_eq : ∀ i : Fin n,
      ∃ e : Fin (n - 1) ≃ ({i}ᶜ : Finset (Fin n)),
        (principalSubmatrix (blekhermanMatrix n (n - 1)).toMatrix
          ({i}ᶜ : Finset (Fin n))).submatrix e e =
          (blekhermanMatrix (n - 1) (n - 1)).toMatrix := by
    intro i
    let e : Fin (n - 1) ≃ ({i}ᶜ : Finset (Fin n)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact card_compl_singleton i)).symm
    refine ⟨e, ?_⟩
    exact blekhermanMatrix_submatrix (Subtype.val_injective.comp e.injective)
  have hmem : blekhermanMatrix n (n - 1) ∈ kPsdClosure n (n - 1) := by
    intro s hs
    let e : Fin (n - 1) ≃ s :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
    rw [← Matrix.posSemidef_submatrix_equiv e]
    have hsub : (principalSubmatrix (blekhermanMatrix n (n - 1)).toMatrix s).submatrix e e =
        (blekhermanMatrix (n - 1) (n - 1)).toMatrix :=
      blekhermanMatrix_submatrix (Subtype.val_injective.comp e.injective)
    rw [hsub]
    exact blekhermanMatrix_diag_posSemidef (by omega)
  have hrank : ∀ i : Fin n,
      (principalSubmatrix (blekhermanMatrix n (n - 1)).toMatrix
        ({i}ᶜ : Finset (Fin n))).rank = n - 2 := by
    intro i
    obtain ⟨e, he⟩ := hsub_eq i
    have hr := congrArg Matrix.rank he
    rw [blekhermanMatrix_diag_rank (by omega), rank_submatrix_equiv'] at hr
    omega
  exact spansExtremeRay_kPsdClosure_pred_of_corank_one_det_neg hn hmem hrank
    (blekhermanMatrix_pred_det hn)

/-! ### 5. Corollary 2: Extreme Rays $G(n, k)$ of $\mathcal{S}_+^{n,k}$ -/

/-- **Corollary 2**: for `3 ≤ n` and `2 ≤ k ≤ n - 1`,
`blekhermanMatrix n k` ($G(n,k) = \frac{k}{k-1} I_n - \frac{1}{k-1} \mathbf{1}\mathbf{1}^\top$)
spans an extreme ray of `kPsdClosure n k`. -/
theorem blekhermanMatrix_spansExtremeRay {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    SpansExtremeRay (kPsdClosure n k) (blekhermanMatrix n k) := by
  have hmem : blekhermanMatrix n k ∈ kPsdClosure n k := by
    intro s hs
    let e : Fin k ≃ s :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
    rw [← Matrix.posSemidef_submatrix_equiv e]
    have hsub : (principalSubmatrix (blekhermanMatrix n k).toMatrix s).submatrix e e =
        (blekhermanMatrix k k).toMatrix :=
      blekhermanMatrix_submatrix (Subtype.val_injective.comp e.injective)
    rw [hsub]
    exact blekhermanMatrix_diag_posSemidef hk
  let i₀ : Fin n := ⟨0, by omega⟩
  have hG0 : blekhermanMatrix n k ≠ 0 := by
    intro h0
    have hd := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h0) i₀) i₀
    rw [blekhermanMatrix_toMatrix_apply_diag (by omega)] at hd
    simp at hd
  refine spansExtremeRay_iff_left.mpr ⟨hmem, hG0, fun A hA B hB hsum ↦ ?_⟩
  let r : ℝ := A.toMatrix i₀ i₀
  have hr_nonneg : 0 ≤ r := diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hA i₀
  have hsub_smul : ∀ s : Finset (Fin n), s.card = k + 1 →
      ∃ rs : ℝ, 0 ≤ rs ∧
        rs • principalSubmatrix (blekhermanMatrix n k).toMatrix s =
          principalSubmatrix A.toMatrix s := by
    intro s hs
    let e : Fin (k + 1) ≃ s :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
    let f : Fin (k + 1) → Fin n := Subtype.val ∘ e
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    let As : Matrix.SymmFrobenius (Fin (k + 1)) :=
      Matrix.SymmFrobenius.ofIsSymm (A.toMatrix.submatrix f f) (A.isSymm_toMatrix.submatrix f)
    let Bs : Matrix.SymmFrobenius (Fin (k + 1)) :=
      Matrix.SymmFrobenius.ofIsSymm (B.toMatrix.submatrix f f) (B.isSymm_toMatrix.submatrix f)
    have hAs_mem : As ∈ kPsdClosure (k + 1) k := submatrix_mem_kPsdClosure hA hf
    have hBs_mem : Bs ∈ kPsdClosure (k + 1) k := submatrix_mem_kPsdClosure hB hf
    have hsum_s : As + Bs = blekhermanMatrix (k + 1) k := by
      ext a b
      have hab := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hsum) (f a)) (f b)
      simp only [map_add, Matrix.add_apply, As, Bs, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        Matrix.submatrix_apply] at hab ⊢
      rw [hab]
      exact congrFun (congrFun (blekhermanMatrix_submatrix hf) a) b
    have hex_s : SpansExtremeRay (kPsdClosure (k + 1) ((k + 1) - 1))
        (blekhermanMatrix (k + 1) ((k + 1) - 1)) :=
      blekhermanMatrix_pred_spansExtremeRay (by omega)
    have hk_eq : (k + 1) - 1 = k := by omega
    rw [hk_eq] at hex_s
    obtain ⟨rs, hrs_nn, hrs⟩ :=
      (spansExtremeRay_iff_left.mp hex_s).2.2 As hAs_mem Bs hBs_mem hsum_s
    refine ⟨rs, hrs_nn, ?_⟩
    ext a b
    have hab := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hrs) (e.symm a))
      (e.symm b)
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, As,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.submatrix_apply, f, Function.comp_apply,
      Equiv.apply_symm_apply] at hab
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply]
    have hG_eq :=
      congrFun (congrFun (blekhermanMatrix_submatrix (k := k) hf) (e.symm a)) (e.symm b)
    simp only [Matrix.submatrix_apply, f, Function.comp_apply, Equiv.apply_symm_apply] at hG_eq
    rw [hG_eq]
    exact hab
  have hdiag_eq : ∀ i : Fin n, A.toMatrix i i = r := by
    intro i
    rcases eq_or_ne i i₀ with rfl | hii₀
    · rfl
    · have hpair_le : ({i₀, i} : Finset (Fin n)).card ≤ k + 1 := by
        rw [Finset.card_pair hii₀.symm]
        omega
      obtain ⟨s, hsub_s, hs⟩ := Finset.exists_superset_card_eq hpair_le
        (by rw [Fintype.card_fin]; exact hkn)
      obtain ⟨rs, _, hrs⟩ := hsub_smul s hs
      have hi₀_s : i₀ ∈ s := hsub_s (Finset.mem_insert_self i₀ {i})
      have hi_s : i ∈ s := hsub_s (Finset.mem_insert_of_mem (Finset.mem_singleton_self i))
      have h0_eq : rs * (blekhermanMatrix n k).toMatrix i₀ i₀ = A.toMatrix i₀ i₀ :=
        congrFun (congrFun hrs ⟨i₀, hi₀_s⟩) ⟨i₀, hi₀_s⟩
      rw [blekhermanMatrix_toMatrix_apply_diag (by omega), mul_one] at h0_eq
      have hi_eq : rs * (blekhermanMatrix n k).toMatrix i i = A.toMatrix i i :=
        congrFun (congrFun hrs ⟨i, hi_s⟩) ⟨i, hi_s⟩
      rw [blekhermanMatrix_toMatrix_apply_diag (by omega), mul_one, h0_eq] at hi_eq
      exact hi_eq.symm
  refine ⟨r, hr_nonneg, ?_⟩
  ext i j
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · rw [blekhermanMatrix_toMatrix_apply_diag (by omega), mul_one, hdiag_eq i]
  · have hpair_le : ({i, j} : Finset (Fin n)).card ≤ k + 1 := by
      rw [Finset.card_pair hij]
      omega
    obtain ⟨s, hsub_s, hs⟩ := Finset.exists_superset_card_eq hpair_le
      (by rw [Fintype.card_fin]; exact hkn)
    obtain ⟨rs, _, hrs⟩ := hsub_smul s hs
    have hi_s : i ∈ s := hsub_s (Finset.mem_insert_self i {j})
    have hj_s : j ∈ s := hsub_s (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have hi_eq : rs * (blekhermanMatrix n k).toMatrix i i = A.toMatrix i i :=
      congrFun (congrFun hrs ⟨i, hi_s⟩) ⟨i, hi_s⟩
    rw [blekhermanMatrix_toMatrix_apply_diag (by omega), mul_one, hdiag_eq i] at hi_eq
    have hij_eq : rs * (blekhermanMatrix n k).toMatrix i j = A.toMatrix i j :=
      congrFun (congrFun hrs ⟨i, hi_s⟩) ⟨j, hj_s⟩
    rw [← hij_eq, hi_eq]

end Papers.arxiv_2405_01208
