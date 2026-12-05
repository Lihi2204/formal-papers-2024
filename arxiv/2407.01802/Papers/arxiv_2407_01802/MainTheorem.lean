module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "An XOR Lemma for
   Deterministic Communication Complexity", arXiv:2407.01802, https://arxiv.org/abs/2407.01802.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01802.Subadditivity

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof of the Main XOR Lemma (Section 4, Equation (1) and Theorem 3)

This module proves Section 4 of Siddharth Iyer and Anup Rao, *"An XOR Lemma for Deterministic
Communication Complexity"* (`arXiv:2407.01802`), under standard Lean axioms:

* Block-matrix Gaussian elimination and sign-rank subadditivity (`rank_row_add_rank_col_le`,
  `main.tex`, lines 122–139).
* Monotonicity of `C(f^{⊕ n})` under row and column restrictions (`rectCoverNumber_xorPower_sub_le`,
  `main.tex`, lines 152–157).
* Recursive protocol-tree construction and Pascal-triangle leaf-count upper bound (Equation
  `(1)`, `main.tex`, lines 98–100 and 166–172).
* **Theorem 3** (`\label{main}`, `main.tex`, lines 57–59):
  `D(f^{⊕ n}) ≥ log₂ C(f^{⊕ n}) ≥ n · (c · D(f) / log₂ rk(f) - log₂ rk(f))`
  with an explicit universal positive constant `c = 1 / 181` as well as the existential `∃ c > 0`
  form, together with a concrete intended-domain non-vacuity witness on equality over `BitString 3`
  (`rk(EQ₃) = 8 ≥ 5`).
-/

public section

namespace Papers.arxiv_2407_01802

open Cslib Cslib.Communication PaperLib PaperLib.Communication Finset

section BlockRank

private lemma rank_submatrix_row_le {X X' Y : Type*} [Finite X] [Fintype Y] (M : Matrix X Y ℝ)
    (g : X' → X) : (M.submatrix g id).rank ≤ M.rank := by
  let := Fintype.ofFinite X
  let π : (X → ℝ) →ₗ[ℝ] (X' → ℝ) := LinearMap.funLeft ℝ ℝ g
  have hrange : LinearMap.range (M.submatrix g id).mulVecLin =
      (LinearMap.range M.mulVecLin).map π := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨M.mulVecLin u, ⟨u, rfl⟩, ?_⟩
      ext x'
      simp [π, Matrix.mulVec, dotProduct]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, ?_⟩
      ext x'
      simp [π, Matrix.mulVec, dotProduct]
  have : Module.Finite ℝ (LinearMap.range M.mulVecLin) := Module.Finite.range M.mulVecLin
  rw [Matrix.rank, Matrix.rank, hrange]
  exact Submodule.finrank_map_le π (LinearMap.range M.mulVecLin)

private lemma rank_submatrix_le {X X' Y Y' : Type*} [Finite X] [Fintype Y] [Finite X']
    [Fintype Y'] (M : Matrix X Y ℝ) (g : X' → X) (h : Y' → Y) :
    (M.submatrix g h).rank ≤ M.rank := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  have hcol : (M.submatrix g h).rank ≤ (M.submatrix g id).rank := by
    rw [← Matrix.rank_transpose (M.submatrix g h), ← Matrix.rank_transpose (M.submatrix g id)]
    have htr : (M.submatrix g h).transpose = ((M.submatrix g id).transpose).submatrix h id := rfl
    rw [htr]
    exact rank_submatrix_row_le _ h
  exact hcol.trans (rank_submatrix_row_le M g)

private lemma gaussian_elimination_block_rank {X Y : Type*} [Finite X] [Fintype Y]
    (M₀ : Matrix X Y ℝ) (S : Finset X) (T : Finset Y)
    (hzero : ∀ x ∈ S, ∀ y ∈ T, M₀ x y = 0) :
    (M₀.submatrix (Subtype.val : S → X) id).rank +
      (M₀.submatrix id (Subtype.val : T → Y)).rank ≤ M₀.rank := by
  classical
  let := Fintype.ofFinite X
  let W : Submodule ℝ (X → ℝ) := LinearMap.range M₀.mulVecLin
  have : Module.Finite ℝ W := Module.Finite.range M₀.mulVecLin
  let πS : (X → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  let φ : W →ₗ[ℝ] (S → ℝ) := πS.domRestrict W
  have hrn : Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ (LinearMap.ker φ) =
      M₀.rank := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range (M₀.submatrix (Subtype.val : S → X) id).mulVecLin =
      LinearMap.range φ := by
    ext v
    simp only [LinearMap.mem_range, Subtype.exists]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨M₀.mulVecLin u, ⟨u, rfl⟩, ?_⟩
      ext x
      simp [φ, πS, Matrix.mulVec, dotProduct]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, ?_⟩
      ext x
      simp [φ, πS, Matrix.mulVec, dotProduct]
  have hrow_eq : (M₀.submatrix (Subtype.val : S → X) id).rank =
      Module.finrank ℝ (LinearMap.range φ) := by
    rw [Matrix.rank, hrange]
  let extT : (T → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun w y ↦ if hy : y ∈ T then w ⟨y, hy⟩ else 0
      map_add' := fun w₁ w₂ ↦ by
        ext y
        by_cases hy : y ∈ T <;> simp [hy]
      map_smul' := fun r w ↦ by
        ext y
        by_cases hy : y ∈ T <;> simp [hy] }
  have hmul_ext : ∀ w : T → ℝ,
      M₀.mulVecLin (extT w) = (M₀.submatrix id (Subtype.val : T → Y)).mulVecLin w := by
    intro w
    ext x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      extT, LinearMap.coe_mk, AddHom.coe_mk, mul_dite, mul_zero]
    have hsub : ∑ y ∈ T, (if hy : y ∈ T then M₀ x y * w ⟨y, hy⟩ else 0) =
        ∑ y : Y, (if hy : y ∈ T then M₀ x y * w ⟨y, hy⟩ else 0) :=
      Finset.sum_subset (Finset.subset_univ T) fun y _ hy ↦ by simp [hy]
    rw [← hsub, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [y.2]
  have hcol_le_ker : LinearMap.range (M₀.submatrix id (Subtype.val : T → Y)).mulVecLin ≤
      (LinearMap.ker φ).map W.subtype := by
    rintro v ⟨w, rfl⟩
    have hw_mem : (M₀.submatrix id (Subtype.val : T → Y)).mulVecLin w ∈ W :=
      ⟨extT w, hmul_ext w⟩
    refine Submodule.mem_map.mpr ⟨⟨_, hw_mem⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker]
    ext x
    simp only [φ, πS, LinearMap.domRestrict_apply, LinearMap.funLeft_apply, Pi.zero_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Finset.sum_eq_zero fun y _ ↦ by simp [hzero x.1 x.2 y.1 y.2]
  have hcol_rank : (M₀.submatrix id (Subtype.val : T → Y)).rank ≤
      Module.finrank ℝ (LinearMap.ker φ) := by
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hcol_le_ker).trans
      (Submodule.finrank_map_le W.subtype (LinearMap.ker φ))
  omega

/-- **Block-matrix sign-rank inequality** (`main.tex`, lines 122–139): if `S ×ˢ T` is a
monochromatic rectangle of `f : X → Y → Bool`, then the sign ranks of the row restriction
`S × Y` (`[R  A]`) and the column restriction `X × T` (`[R ; B]`) satisfy
`rk([R  A]) + rk([R ; B]) ≤ rk(f) + 3`. -/
theorem rank_row_add_rank_col_le {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool)
    (S : Finset X) (T : Finset Y)
    (hmono : IsMonochromaticRectangle f (S : Set X) (T : Set Y)) :
    signRank (fun (x : S) (y : Y) ↦ f x.1 y) + signRank (fun (x : X) (y : T) ↦ f x y.1) ≤
      signRank f + 3 := by
  classical
  let := Fintype.ofFinite X
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hS
      obtain ⟨y₀, hy₀⟩ := hT
      set c : ℝ := signMatrix ℝ f x₀ y₀
      have hc : ∀ x ∈ S, ∀ y ∈ T, signMatrix ℝ f x y = c := by
        intro x hx y hy
        simp [c, signMatrix_apply, hmono x hx y hy x₀ hx₀ y₀ hy₀]
      let Rmat : Matrix X Y ℝ :=
        Matrix.vecMulVec (fun x ↦ if x ∈ S then c else 0) (fun y ↦ if y ∈ T then 1 else 0)
      have hR_rank : Rmat.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
      let M₀ : Matrix X Y ℝ := signMatrix ℝ f - Rmat
      have hM₀_rank : M₀.rank ≤ signRank f + 1 :=
        (Matrix.rank_sub_le (signMatrix ℝ f) Rmat).trans (Nat.add_le_add_left hR_rank _)
      have hM₀_zero : ∀ x ∈ S, ∀ y ∈ T, M₀ x y = 0 := by
        intro x hx y hy
        simp only [M₀, Rmat, Matrix.sub_apply, Matrix.vecMulVec_apply, hx, hy, ↓reduceIte,
          mul_one, hc x hx y hy, sub_self]
      have hgauss := gaussian_elimination_block_rank M₀ S T hM₀_zero
      let Rrow : Matrix S Y ℝ :=
        Matrix.vecMulVec (fun _ : S ↦ c) (fun y ↦ if y ∈ T then 1 else 0)
      have hrow_eq : signMatrix ℝ (fun (x : S) (y : Y) ↦ f x.1 y) =
          M₀.submatrix Subtype.val id + Rrow := by
        ext x y
        by_cases hy : y ∈ T <;> simp [M₀, Rmat, Rrow, Matrix.vecMulVec_apply, x.2, hy]
      have hrow_rank : signRank (fun (x : S) (y : Y) ↦ f x.1 y) ≤
          (M₀.submatrix (Subtype.val : S → X) id).rank + 1 := by
        change (signMatrix ℝ fun (x : S) (y : Y) ↦ f x.1 y).rank ≤ _
        rw [hrow_eq]
        exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _)
      let Rcol : Matrix X T ℝ :=
        Matrix.vecMulVec (fun x ↦ if x ∈ S then c else 0) (fun _ : T ↦ 1)
      have hcol_eq : signMatrix ℝ (fun (x : X) (y : T) ↦ f x y.1) =
          M₀.submatrix id Subtype.val + Rcol := by
        ext x y
        by_cases hx : x ∈ S <;> simp [M₀, Rmat, Rcol, Matrix.vecMulVec_apply, hx, y.2]
      have hcol_rank : signRank (fun (x : X) (y : T) ↦ f x y.1) ≤
          (M₀.submatrix id (Subtype.val : T → Y)).rank + 1 := by
        change (signMatrix ℝ fun (x : X) (y : T) ↦ f x y.1).rank ≤ _
        rw [hcol_eq]
        exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      have hcol0 : signRank (fun (x : X) (y : (∅ : Finset Y)) ↦ f x y.1) = 0 := by
        have hle := Matrix.rank_le_card_width (signMatrix ℝ fun (x : X) (y : (∅ : Finset Y)) ↦
          f x y.1)
        simpa using hle
      have hrow_le : signRank (fun (x : S) (y : Y) ↦ f x.1 y) ≤ signRank f :=
        rank_submatrix_le (signMatrix ℝ f) Subtype.val id
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hrow0 : signRank (fun (x : (∅ : Finset X)) (y : Y) ↦ f x.1 y) = 0 := by
      have hle := Matrix.rank_le_card_height (signMatrix ℝ fun (x : (∅ : Finset X)) (y : Y) ↦
        f x.1 y)
      simpa using hle
    have hcol_le : signRank (fun (x : X) (y : T) ↦ f x y.1) ≤ signRank f :=
      rank_submatrix_le (signMatrix ℝ f) id Subtype.val
    omega

end BlockRank

section LeafBoundAndMainTheorem

/-- Pulling back `f` along input maps `a : X' → X` and `b : Y' → Y` does not increase
`C(f^{⊕ n})` (`main.tex`, lines 152–157). -/
theorem rectCoverNumber_xorPower_comap_le {X Y X' Y' : Type*} [Finite X] [Finite Y] [Finite X']
    [Finite Y'] (f : X → Y → Bool) (a : X' → X) (b : Y' → Y) (n : ℕ) :
    rectCoverNumber (xorPower (fun x' y' ↦ f (a x') (b y')) n) ≤
      rectCoverNumber (xorPower f n) := by
  have hle : monochromaticCoverNumber (xorPower (fun x' y' ↦ f (a x') (b y')) n) ≤
      monochromaticCoverNumber (xorPower f n) :=
    monochromaticCoverNumber_comap_le (xorPower f n)
      (fun (x : Fin n → X') i ↦ a (x i)) (fun (y : Fin n → Y') i ↦ b (y i))
  rw [← coe_rectCoverNumber, ← coe_rectCoverNumber] at hle
  exact_mod_cast hle

private lemma protocol_of_card_mul_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (hcard : Fintype.card X * Fintype.card Y ≤ 1) :
    ∃ p : Protocol X Y Bool, p.run = g ∧ p.leafCount ≤ 32 := by
  by_cases hX : Nonempty X
  · by_cases hY : Nonempty Y
    · have hX_pos : 0 < Fintype.card X := Fintype.card_pos
      have hY_pos : 0 < Fintype.card Y := Fintype.card_pos
      obtain ⟨x₀⟩ := hX
      obtain ⟨y₀⟩ := hY
      have hX1 : Fintype.card X ≤ 1 := by nlinarith
      have hY1 : Fintype.card Y ≤ 1 := by nlinarith
      have hsubX : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hX1
      have hsubY : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.mp hY1
      refine ⟨.output (g x₀ y₀), ?_, by simp⟩
      funext x y
      simp [Subsingleton.elim x x₀, Subsingleton.elim y y₀]
    · rw [not_nonempty_iff] at hY
      exact ⟨.output false, by funext _ y; exact isEmptyElim y, by simp⟩
  · rw [not_nonempty_iff] at hX
    exact ⟨.output false, by funext x _; exact isEmptyElim x, by simp⟩

private lemma protocol_of_signRank_lt_five {X Y : Type*} [Finite X] [Fintype Y]
    (g : X → Y → Bool) (hrank : signRank g < 5) :
    ∃ p : Protocol X Y Bool, p.run = g ∧ p.leafCount ≤ 32 := by
  classical
  let := Fintype.ofFinite X
  let s : Finset (Y → Bool) := Finset.univ.image g
  have hs_card : #s ≤ 16 := by
    have hpow : #s ≤ 2 ^ signRank g := card_rows_le_two_pow_rank_signMatrix ℝ g
    have hr4 : signRank g ≤ 4 := by omega
    exact hpow.trans ((Nat.pow_le_pow_right (by norm_num) hr4).trans (by norm_num))
  have hclog : Nat.clog 2 #s ≤ 4 := Nat.clog_le_of_le_pow (by simpa using hs_card)
  have hec : Protocol.ecomplexityFun g ≤ (5 : ℕ) := by
    have h1 := Protocol.ecomplexityFun_le_clog_card_finset_succ s g
      (fun x ↦ Finset.mem_image_of_mem g (Finset.mem_univ x)) (fun r y ↦ r y)
    exact h1.trans (by exact_mod_cast Nat.add_le_add_right hclog 1)
  obtain ⟨p, hrun, hdepth⟩ := Protocol.ecomplexityFun_le_iff.mp hec
  refine ⟨p, hrun, ?_⟩
  exact p.leafCount_le_two_pow_depth.trans
    ((Nat.pow_le_pow_right (by norm_num) hdepth).trans (by norm_num))

private lemma pascal_protocol_induction {n C₀ : ℕ} (hn : 1 ≤ n) (hC₀ : 1 ≤ C₀) :
    ∀ s a b : ℕ, a + b = s →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y → Bool),
        rectCoverNumber (xorPower g n) ≤ C₀ →
        (signRank g : ℝ) < 5 * (5 / 4 : ℝ) ^ a →
        (Fintype.card X * Fintype.card Y : ℝ) *
            (1 - 1 / (4 * (C₀ : ℝ) ^ (1 / (n : ℝ)))) ^ b < 2 →
        ∃ p : Protocol X Y Bool, p.run = g ∧ p.leafCount ≤ 32 * (a + b).choose a := by
  set γ : ℝ := (C₀ : ℝ) ^ (1 / (n : ℝ))
  have hγ_ge_one : 1 ≤ γ := by
    dsimp [γ]
    exact Real.one_le_rpow (by exact_mod_cast hC₀) (by positivity)
  have hfac_pos : 0 < 1 - 1 / (4 * γ) := by
    have h4 : (4 : ℝ) ≤ 4 * γ := by linarith
    have hdiv : 1 / (4 * γ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  intro s
  induction s with
  | zero =>
    intro a b hab X Y _ _ g _ hrank _
    have ha0 : a = 0 := by omega
    subst ha0
    have hr5 : signRank g < 5 := by
      have : (signRank g : ℝ) < 5 := by simpa using hrank
      exact_mod_cast this
    obtain ⟨p, hrun, hleaf⟩ := protocol_of_signRank_lt_five g hr5
    exact ⟨p, hrun, by simpa using hleaf⟩
  | succ s ih =>
    intro a b hab X Y _ _ g hcov hrank hsize
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · have hr5 : signRank g < 5 := by
        have : (signRank g : ℝ) < 5 := by simpa using hrank
        exact_mod_cast this
      obtain ⟨p, hrun, hleaf⟩ := protocol_of_signRank_lt_five g hr5
      exact ⟨p, hrun, by simpa using hleaf⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · have hcard1 : Fintype.card X * Fintype.card Y ≤ 1 := by
        have hlt2 : (Fintype.card X * Fintype.card Y : ℝ) < 2 := by simpa using hsize
        have hlt2_nat : Fintype.card X * Fintype.card Y < 2 := by exact_mod_cast hlt2
        omega
      obtain ⟨p, hrun, hleaf⟩ := protocol_of_card_mul_le_one g hcard1
      exact ⟨p, hrun, by simpa using hleaf⟩
    by_cases hcard_small : Fintype.card X * Fintype.card Y ≤ 1
    · obtain ⟨p, hrun, hleaf⟩ := protocol_of_card_mul_le_one g hcard_small
      have hch_pos : 1 ≤ (a + b).choose a := Nat.choose_pos (by omega)
      exact ⟨p, hrun, hleaf.trans (Nat.le_mul_of_pos_right 32 hch_pos)⟩
    by_cases hrank_small : signRank g < 5
    · obtain ⟨p, hrun, hleaf⟩ := protocol_of_signRank_lt_five g hrank_small
      have hch_pos : 1 ≤ (a + b).choose a := Nat.choose_pos (by omega)
      exact ⟨p, hrun, hleaf.trans (Nat.le_mul_of_pos_right 32 hch_pos)⟩
    push Not at hcard_small hrank_small
    classical
    have hX_pos : 0 < Fintype.card X := Nat.pos_of_mul_pos_right (zero_lt_one.trans hcard_small)
    have hY_pos : 0 < Fintype.card Y := Nat.pos_of_mul_pos_left (zero_lt_one.trans hcard_small)
    have : Nonempty X := Fintype.card_pos_iff.mp hX_pos
    have : Nonempty Y := Fintype.card_pos_iff.mp hY_pos
    obtain ⟨S, T, hmono, hST_ge⟩ := exists_monochromaticRectangle_of_xorPower_cover g hn
    have hγ_sub : (rectCoverNumber (xorPower g n) : ℝ) ^ (1 / (n : ℝ)) ≤ γ := by
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcov) (by positivity)
    have hCg_pos : (0 : ℝ) < (rectCoverNumber (xorPower g n) : ℝ) ^ (1 / (n : ℝ)) := by
      have h1 : 1 ≤ rectCoverNumber (xorPower g n) := monochromaticCoverNumber_toNat_pos _
      exact Real.rpow_pos_of_pos (by exact_mod_cast h1) _
    have hST_γ : (Fintype.card X * Fintype.card Y : ℝ) / (4 * γ) ≤ (#S * #T : ℕ) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_).trans hST_ge
      linarith
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_pos.ne'
    have hrank_sum := rank_row_add_rank_col_le g S T hmono
    rcases le_or_gt (5 * signRank (fun (x : S) (y : Y) ↦ g x.1 y)) (4 * signRank g) with
      hrow_drop | hrow_high
    · -- Case 1: Alice sends 1 bit testing `x ∈ S`
      let g₁ : S → Y → Bool := fun x y ↦ g x.1 y
      let Scomp : Finset X := Finset.univ \ S
      let g₀ : Scomp → Y → Bool := fun x y ↦ g x.1 y
      have hg₁_rank : (signRank g₁ : ℝ) < 5 * (5 / 4 : ℝ) ^ a' := by
        have hcast : 5 * (signRank g₁ : ℝ) ≤ 4 * (signRank g : ℝ) := by exact_mod_cast hrow_drop
        rw [pow_succ] at hrank
        linarith
      have hg₁_size : (Fintype.card S * Fintype.card Y : ℝ) *
          (1 - 1 / (4 * γ)) ^ (b' + 1) < 2 := by
        have hle : Fintype.card S * Fintype.card Y ≤ Fintype.card X * Fintype.card Y := by
          rw [Fintype.card_coe]
          exact Nat.mul_le_mul_right _ (S.card_le_univ.trans_eq Finset.card_univ)
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
          (pow_nonneg hfac_pos.le _)).trans_lt hsize
      have hg₀_rank : (signRank g₀ : ℝ) < 5 * (5 / 4 : ℝ) ^ (a' + 1) := by
        have hle : signRank g₀ ≤ signRank g := rank_submatrix_le (signMatrix ℝ g) Subtype.val id
        exact (Nat.cast_le.mpr hle).trans_lt hrank
      have hg₀_size : (Fintype.card Scomp * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) ^ b' < 2 := by
        have hcard_split : #Scomp + #S = Fintype.card X := by
          simpa [Scomp] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        have hSY_ge :
            (Fintype.card X * Fintype.card Y : ℝ) / (4 * γ) ≤ (#S * Fintype.card Y : ℕ) := by
          refine hST_γ.trans ?_
          exact_mod_cast Nat.mul_le_mul_left #S (T.card_le_univ.trans_eq Finset.card_univ)
        have hScompY_le : (Fintype.card Scomp * Fintype.card Y : ℝ) ≤
            (Fintype.card X * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) := by
          rw [Fintype.card_coe]
          have hsplit_real : (#Scomp : ℝ) * Fintype.card Y + (#S : ℝ) * Fintype.card Y =
              Fintype.card X * Fintype.card Y := by
            have hcast : (#Scomp : ℝ) + #S = Fintype.card X := by exact_mod_cast hcard_split
            linear_combination hcast * (Fintype.card Y : ℝ)
          have hSY_real : (Fintype.card X * Fintype.card Y : ℝ) / (4 * γ) ≤
              (#S : ℝ) * Fintype.card Y := by exact_mod_cast hSY_ge
          have hmul_sub : (Fintype.card X * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) =
              (Fintype.card X * Fintype.card Y : ℝ) -
                (Fintype.card X * Fintype.card Y : ℝ) / (4 * γ) := by ring
          linarith
        calc (Fintype.card Scomp * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) ^ b'
            ≤ (Fintype.card X * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) *
                (1 - 1 / (4 * γ)) ^ b' :=
              mul_le_mul_of_nonneg_right hScompY_le (pow_nonneg hfac_pos.le b')
          _ = (Fintype.card X * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) ^ (b' + 1) := by
              rw [pow_succ']; ring
          _ < 2 := hsize
      obtain ⟨p₁, hp₁_run, hp₁_leaf⟩ := ih a' (b' + 1) (by omega) g₁
        ((rectCoverNumber_xorPower_comap_le g Subtype.val id n).trans hcov) hg₁_rank hg₁_size
      obtain ⟨p₀, hp₀_run, hp₀_leaf⟩ := ih (a' + 1) b' (by omega) g₀
        ((rectCoverNumber_xorPower_comap_le g Subtype.val id n).trans hcov) hg₀_rank hg₀_size
      have hS_ne : S.Nonempty := by
        have hpos : (0 : ℝ) < (#S * #T : ℕ) :=
          (div_pos (by positivity) (by positivity)).trans_le hST_γ
        have hpos_nat : 0 < #S * #T := by exact_mod_cast hpos
        exact Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos_nat)
      obtain ⟨xS₀, hxS₀⟩ := hS_ne
      let toS (x : X) : S := if hx : x ∈ S then ⟨x, hx⟩ else ⟨xS₀, hxS₀⟩
      let q₀ : Protocol X Y Bool :=
        if hScomp : Scomp.Nonempty then
          p₀.comap
            (fun x ↦ if hx : x ∈ Scomp then ⟨x, hx⟩ else ⟨hScomp.choose, hScomp.choose_spec⟩) id
        else
          .output false
      let q₁ : Protocol X Y Bool := p₁.comap toS id
      refine ⟨.alice (fun x ↦ decide (x ∈ S)) q₀ q₁, ?_, ?_⟩
      · funext x y
        by_cases hx : x ∈ S
        · simp [hx, q₁, toS, hp₁_run, g₁]
        · have hxc : x ∈ Scomp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          have hScomp_ne : Scomp.Nonempty := ⟨x, hxc⟩
          simp [hx, hxc, hScomp_ne, q₀, hp₀_run, g₀]
      · have hq₀_leaf : q₀.leafCount ≤ p₀.leafCount := by
          dsimp only [q₀]
          split_ifs
          · simp
          · exact p₀.leafCount_pos
        have hq₁_leaf : q₁.leafCount = p₁.leafCount := by simp [q₁]
        simp only [Protocol.leafCount_alice, hq₁_leaf, Nat.succ_eq_add_one]
        have hchoose : (a' + 1 + (b' + 1)).choose (a' + 1) =
            (a' + (b' + 1)).choose a' + (a' + 1 + b').choose (a' + 1) := by
          have heq1 : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
          have heq2 : a' + (b' + 1) = a' + b' + 1 := by omega
          have heq3 : a' + 1 + b' = a' + b' + 1 := by omega
          rw [heq1, heq2, heq3, Nat.choose_succ_succ]
        omega
    · -- Case 2: Bob sends 1 bit testing `y ∈ T`
      have hcol_drop : 5 * signRank (fun (x : X) (y : T) ↦ g x y.1) ≤ 4 * signRank g := by omega
      let g₁ : X → T → Bool := fun x y ↦ g x y.1
      let Tcomp : Finset Y := Finset.univ \ T
      let g₀ : X → Tcomp → Bool := fun x y ↦ g x y.1
      have hg₁_rank : (signRank g₁ : ℝ) < 5 * (5 / 4 : ℝ) ^ a' := by
        have hcast : 5 * (signRank g₁ : ℝ) ≤ 4 * (signRank g : ℝ) := by exact_mod_cast hcol_drop
        rw [pow_succ] at hrank
        linarith
      have hg₁_size : (Fintype.card X * Fintype.card T : ℝ) *
          (1 - 1 / (4 * γ)) ^ (b' + 1) < 2 := by
        have hle : Fintype.card X * Fintype.card T ≤ Fintype.card X * Fintype.card Y := by
          rw [Fintype.card_coe]
          exact Nat.mul_le_mul_left _ (T.card_le_univ.trans_eq Finset.card_univ)
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
          (pow_nonneg hfac_pos.le _)).trans_lt hsize
      have hg₀_rank : (signRank g₀ : ℝ) < 5 * (5 / 4 : ℝ) ^ (a' + 1) := by
        have hle : signRank g₀ ≤ signRank g := rank_submatrix_le (signMatrix ℝ g) id Subtype.val
        exact (Nat.cast_le.mpr hle).trans_lt hrank
      have hg₀_size : (Fintype.card X * Fintype.card Tcomp : ℝ) * (1 - 1 / (4 * γ)) ^ b' < 2 := by
        have hcard_split : #Tcomp + #T = Fintype.card Y := by
          simpa [Tcomp] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
        have hXT_ge : (Fintype.card X * Fintype.card Y : ℝ) / (4 * γ) ≤
          (Fintype.card X * #T : ℕ) := by
          refine hST_γ.trans ?_
          exact_mod_cast Nat.mul_le_mul_right #T (S.card_le_univ.trans_eq Finset.card_univ)
        have hXTcomp_le : (Fintype.card X * Fintype.card Tcomp : ℝ) ≤
            (Fintype.card X * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) := by
          rw [Fintype.card_coe]
          have hsplit_real : (Fintype.card X : ℝ) * #Tcomp + (Fintype.card X : ℝ) * #T =
              Fintype.card X * Fintype.card Y := by
            have hcast : (#Tcomp : ℝ) + #T = Fintype.card Y := by exact_mod_cast hcard_split
            linear_combination (Fintype.card X : ℝ) * hcast
          have hXT_real : (Fintype.card X * Fintype.card Y : ℝ) / (4 * γ) ≤
              (Fintype.card X : ℝ) * #T := by exact_mod_cast hXT_ge
          have hmul_sub : (Fintype.card X * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) =
              (Fintype.card X * Fintype.card Y : ℝ) -
                (Fintype.card X * Fintype.card Y : ℝ) / (4 * γ) := by ring
          linarith
        calc (Fintype.card X * Fintype.card Tcomp : ℝ) * (1 - 1 / (4 * γ)) ^ b'
            ≤ (Fintype.card X * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) *
                (1 - 1 / (4 * γ)) ^ b' :=
              mul_le_mul_of_nonneg_right hXTcomp_le (pow_nonneg hfac_pos.le b')
          _ = (Fintype.card X * Fintype.card Y : ℝ) * (1 - 1 / (4 * γ)) ^ (b' + 1) := by
              rw [pow_succ']; ring
          _ < 2 := hsize
      obtain ⟨p₁, hp₁_run, hp₁_leaf⟩ := ih a' (b' + 1) (by omega) g₁
        ((rectCoverNumber_xorPower_comap_le g id Subtype.val n).trans hcov) hg₁_rank hg₁_size
      obtain ⟨p₀, hp₀_run, hp₀_leaf⟩ := ih (a' + 1) b' (by omega) g₀
        ((rectCoverNumber_xorPower_comap_le g id Subtype.val n).trans hcov) hg₀_rank hg₀_size
      have hT_ne : T.Nonempty := by
        have hpos : (0 : ℝ) < (#S * #T : ℕ) :=
          (div_pos (by positivity) (by positivity)).trans_le hST_γ
        have hpos_nat : 0 < #S * #T := by exact_mod_cast hpos
        exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos_nat)
      obtain ⟨yT₀, hyT₀⟩ := hT_ne
      let toT (y : Y) : T := if hy : y ∈ T then ⟨y, hy⟩ else ⟨yT₀, hyT₀⟩
      let q₀ : Protocol X Y Bool :=
        if hTcomp : Tcomp.Nonempty then
          p₀.comap id
            (fun y ↦ if hy : y ∈ Tcomp then ⟨y, hy⟩ else ⟨hTcomp.choose, hTcomp.choose_spec⟩)
        else
          .output false
      let q₁ : Protocol X Y Bool := p₁.comap id toT
      refine ⟨.bob (fun y ↦ decide (y ∈ T)) q₀ q₁, ?_, ?_⟩
      · funext x y
        by_cases hy : y ∈ T
        · simp [hy, q₁, toT, hp₁_run, g₁]
        · have hyc : y ∈ Tcomp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
          have hTcomp_ne : Tcomp.Nonempty := ⟨y, hyc⟩
          simp [hy, hyc, hTcomp_ne, q₀, hp₀_run, g₀]
      · have hq₀_leaf : q₀.leafCount ≤ p₀.leafCount := by
          dsimp only [q₀]
          split_ifs
          · simp
          · exact p₀.leafCount_pos
        have hq₁_leaf : q₁.leafCount = p₁.leafCount := by simp [q₁]
        simp only [Protocol.leafCount_bob, hq₁_leaf, Nat.succ_eq_add_one]
        have hchoose : (a' + 1 + (b' + 1)).choose (a' + 1) =
            (a' + (b' + 1)).choose a' + (a' + 1 + b').choose (a' + 1) := by
          have heq1 : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
          have heq2 : a' + (b' + 1) = a' + b' + 1 := by omega
          have heq3 : a' + 1 + b' = a' + b' + 1 := by omega
          rw [heq1, heq2, heq3, Nat.choose_succ_succ]
        omega

private lemma choose_le_pow_self : ∀ k m : ℕ, m.choose k ≤ m ^ k
  | 0, _ => by simp
  | k + 1, 0 => by simp
  | k + 1, m + 1 => by
    have hmul : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
      linarith [Nat.add_one_mul_choose_eq m k]
    have hih : m.choose k ≤ (m + 1) ^ k :=
      (choose_le_pow_self k m).trans (Nat.pow_le_pow_left (Nat.le_succ m) k)
    have hle : (k + 1) * (m + 1).choose (k + 1) ≤ (k + 1) * (m + 1) ^ (k + 1) := by
      calc (k + 1) * (m + 1).choose (k + 1)
          = (m + 1) * m.choose k := hmul
        _ ≤ (m + 1) * (m + 1) ^ k := Nat.mul_le_mul_left (m + 1) hih
        _ = 1 * (m + 1) ^ (k + 1) := by rw [pow_succ', one_mul]
        _ ≤ (k + 1) * (m + 1) ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left hle (by omega)

private lemma exists_dedup_factorization {X Y : Type*} [Finite X] [Fintype Y]
    (f : X → Y → Bool) :
    ∃ (nr nc : ℕ) (projX : X → Fin nr) (projY : Y → Fin nc)
      (repX : Fin nr → X) (repY : Fin nc → Y),
      (∀ x y, f x y = f (repX (projX x)) (repY (projY y))) ∧
      signRank (fun r c ↦ f (repX r) (repY c)) ≤ signRank f ∧
      nr * nc ≤ 2 ^ (2 * signRank f) := by
  classical
  let := Fintype.ofFinite X
  let Rows : Finset (Y → Bool) := Finset.univ.image f
  let repX₀ (r : Rows) : X := (Finset.mem_image.mp r.2).choose
  have hrepX₀ : ∀ r : Rows, f (repX₀ r) = r.1 := fun r ↦ (Finset.mem_image.mp r.2).choose_spec.2
  let projX₀ (x : X) : Rows := ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  let eR : Rows ≃ Fin #Rows := Rows.equivFin
  let repX (i : Fin #Rows) : X := repX₀ (eR.symm i)
  let projX (x : X) : Fin #Rows := eR (projX₀ x)
  let f₁ : Fin #Rows → Y → Bool := fun i y ↦ f (repX i) y
  let Cols : Finset (Fin #Rows → Bool) := Finset.univ.image fun y i ↦ f₁ i y
  let repY₀ (c : Cols) : Y := (Finset.mem_image.mp c.2).choose
  have hrepY₀ : ∀ c : Cols, (fun i ↦ f₁ i (repY₀ c)) = c.1 :=
    fun c ↦ (Finset.mem_image.mp c.2).choose_spec.2
  let projY₀ (y : Y) : Cols := ⟨fun i ↦ f₁ i y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  let eC : Cols ≃ Fin #Cols := Cols.equivFin
  let repY (j : Fin #Cols) : Y := repY₀ (eC.symm j)
  let projY (y : Y) : Fin #Cols := eC (projY₀ y)
  refine ⟨#Rows, #Cols, projX, projY, repX, repY, ?_, ?_, ?_⟩
  · intro x y
    have h1 : f₁ (projX x) (repY (projY y)) = f₁ (projX x) y := by
      simpa [repY, projY] using congrFun (hrepY₀ (projY₀ y)) (projX x)
    have h2 : f₁ (projX x) y = f x y := by
      simpa [f₁, repX, projX] using congrFun (hrepX₀ (projX₀ x)) y
    exact (h1.trans h2).symm
  · exact rank_submatrix_le (signMatrix ℝ f) repX repY
  · have hf₁_rank : signRank f₁ ≤ signRank f := rank_submatrix_le (signMatrix ℝ f) repX id
    have hR : #Rows ≤ 2 ^ signRank f := card_rows_le_two_pow_rank_signMatrix ℝ f
    have hC : #Cols ≤ 2 ^ signRank f :=
      (card_cols_le_two_pow_rank_signMatrix ℝ f₁).trans
        (Nat.pow_le_pow_right (by norm_num) hf₁_rank)
    calc #Rows * #Cols
        ≤ 2 ^ signRank f * 2 ^ signRank f := Nat.mul_le_mul hR hC
      _ = 2 ^ (2 * signRank f) := by rw [← pow_add, two_mul]

/-- **Leaf-Count Upper Bound (Equation (1))** (`main.tex`, lines 98–100): for any
`f : X → Y → Bool` with `2 ≤ rk(f)` and any `n ≥ 1`, `f` admits a deterministic protocol tree whose
leaf count is at most
`2 ^ (45 * (log₂(C(f^{⊕ n})^{1 / n}) + log₂ rk(f)) * log₂ rk(f))`. -/
theorem eq1_exists_protocol_leafCount_bound {X Y : Type*} [Finite X] [Fintype Y]
    (f : X → Y → Bool) {n : ℕ} (hn : 1 ≤ n) (hrank : 2 ≤ signRank f) :
    ∃ p : Protocol X Y Bool,
      p.run = f ∧
        (p.leafCount : ℝ) ≤
          (2 : ℝ) ^
            (45 *
              (Real.logb 2 ((rectCoverNumber (xorPower f n) : ℝ) ^ (1 / (n : ℝ))) +
                Real.logb 2 (signRank f : ℝ)) *
              Real.logb 2 (signRank f : ℝ)) := by
  let := Fintype.ofFinite X
  have hX_pos : 0 < Fintype.card X := by
    by_contra h0
    have hle : signRank f ≤ Fintype.card X := Matrix.rank_le_card_height (signMatrix ℝ f)
    omega
  have hY_pos : 0 < Fintype.card Y := by
    by_contra h0
    have hle : signRank f ≤ Fintype.card Y := Matrix.rank_le_card_width (signMatrix ℝ f)
    omega
  have : Nonempty X := Fintype.card_pos_iff.mp hX_pos
  have : Nonempty Y := Fintype.card_pos_iff.mp hY_pos
  -- Step 1: Deduplicate identical rows and columns (`main.tex`, line 36 & line 166)
  obtain ⟨nr, nc, projX, projY, repX, repY, hf_factor, hfDedup_rank, hDedup_card⟩ :=
    exists_dedup_factorization f
  let fDedup : Fin nr → Fin nc → Bool := fun r c ↦ f (repX r) (repY c)
  set r := signRank f
  -- Step 2: Set integer recursion budgets `a` and `b`
  set C₀ := rectCoverNumber (xorPower f n)
  have hC₀_pos : 1 ≤ C₀ := monochromaticCoverNumber_toNat_pos (xorPower f n)
  set γ : ℝ := (C₀ : ℝ) ^ (1 / (n : ℝ))
  have hγ_ge_one : 1 ≤ γ := Real.one_le_rpow (by exact_mod_cast hC₀_pos) (by positivity)
  set Lr : ℕ := ⌈Real.logb 2 (r : ℝ)⌉₊
  set t : ℕ := ⌈4 * γ⌉₊
  let a : ℕ := 4 * Lr
  let b : ℕ := 2 * r * t
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlog_r_ge_one : 1 ≤ Real.logb 2 (r : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hr_pos]
    norm_num
    exact hrank
  have ha_rank : (signRank fDedup : ℝ) < 5 * (5 / 4 : ℝ) ^ a := by
    have hpow_ge_r : (r : ℝ) ≤ (5 / 4 : ℝ) ^ a := by
      calc (r : ℝ) = (2 : ℝ) ^ Real.logb 2 (r : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hr_pos).symm
        _ ≤ (2 : ℝ) ^ (Lr : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ Lr := Real.rpow_natCast 2 Lr
        _ ≤ ((5 / 4 : ℝ) ^ 4) ^ Lr :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) Lr
        _ = (5 / 4 : ℝ) ^ a := (pow_mul (5 / 4 : ℝ) 4 Lr).symm
    have hle_r : (signRank fDedup : ℝ) ≤ r := by exact_mod_cast hfDedup_rank
    linarith
  have ht_ge_4 : 4 ≤ t := by
    have h4 : (4 : ℝ) ≤ t := (by linarith : (4 : ℝ) ≤ 4 * γ).trans (Nat.le_ceil _)
    exact_mod_cast h4
  have hshrink_t : (1 - 1 / (4 * γ)) ^ t ≤ (1 / 2 : ℝ) := by
    have ht_real : 4 * γ ≤ t := Nat.le_ceil _
    have ht_pos : (0 : ℝ) < t := by positivity
    have hfac_nonneg : 0 ≤ 1 - 1 / (4 * γ) := by
      have : 1 / (4 * γ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hle_t : 1 - 1 / (4 * γ) ≤ ((t - 1 : ℕ) : ℝ) / (t : ℝ) := by
      have ht1 : 1 ≤ t := by omega
      rw [Nat.cast_sub ht1, Nat.cast_one, sub_div, div_self ht_pos.ne']
      have hdiv : 1 / (t : ℝ) ≤ 1 / (4 * γ) :=
        one_div_le_one_div_of_le (by positivity) ht_real
      linarith
    have hbern : (2 : ℝ) ≤ ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) ^ (t - 1) := by
      have ht1_pos : 0 < t - 1 := by omega
      have ht1_real : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast ht1_pos
      have heq_add : (t : ℝ) / ((t - 1 : ℕ) : ℝ) = 1 + 1 / ((t - 1 : ℕ) : ℝ) := by
        have ht1 : 1 ≤ t := by omega
        have hcast : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub ht1, Nat.cast_one]
          ring
        rw [hcast, add_div, div_self ht1_real.ne']
      rw [heq_add]
      have hb := one_add_mul_le_pow (a :=
        1 / ((t - 1 : ℕ) : ℝ)) (by linarith [one_div_nonneg.mpr ht1_real.le]) (t - 1)
      have hmul : ((t - 1 : ℕ) : ℝ) * (1 / ((t - 1 : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel ht1_real.ne'
      linarith
    have hpow_t1 : (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ (t - 1) ≤ 1 / 2 := by
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
        have : 0 < t - 1 := by omega
        exact_mod_cast this
      have hinv : (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ (t - 1) =
          (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) ^ (t - 1))⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv, one_div]
      exact inv_anti₀ (by norm_num) hbern
    have hpow_le_t1 : (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ t ≤
        (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ (t - 1) := by
      have hle1 : ((t - 1 : ℕ) : ℝ) / (t : ℝ) ≤ 1 := by
        rw [div_le_one ht_pos, Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hnonneg : 0 ≤ ((t - 1 : ℕ) : ℝ) / (t : ℝ) := by positivity
      exact pow_le_pow_of_le_one hnonneg hle1 (by omega)
    exact (pow_le_pow_left₀ hfac_nonneg hle_t t).trans (hpow_le_t1.trans hpow_t1)
  have hb_size : (Fintype.card (Fin nr) * Fintype.card (Fin nc) : ℝ) *
      (1 - 1 / (4 * γ)) ^ b < 2 := by
    have hfac_nonneg : 0 ≤ 1 - 1 / (4 * γ) := by
      have : 1 / (4 * γ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hpow_b : (1 - 1 / (4 * γ)) ^ b ≤ (1 / 2 : ℝ) ^ (2 * r) := by
      calc (1 - 1 / (4 * γ)) ^ b
          = ((1 - 1 / (4 * γ)) ^ t) ^ (2 * r) := by
            dsimp [b]; rw [mul_comm (2 * r) t, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ (2 * r) := pow_le_pow_left₀ (pow_nonneg hfac_nonneg t) hshrink_t (2 * r)
    have hcard_real : (Fintype.card (Fin nr) * Fintype.card (Fin nc) : ℝ) ≤
        (2 : ℝ) ^ (2 * r) := by
      simp only [Fintype.card_fin]
      exact_mod_cast hDedup_card
    calc (Fintype.card (Fin nr) * Fintype.card (Fin nc) : ℝ) * (1 - 1 / (4 * γ)) ^ b
        ≤ (2 : ℝ) ^ (2 * r) * (1 / 2 : ℝ) ^ (2 * r) :=
          mul_le_mul hcard_real hpow_b (pow_nonneg hfac_nonneg b) (by positivity)
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (2 * r) := (mul_pow 2 (1 / 2) (2 * r)).symm
      _ = 1 := by norm_num
      _ < 2 := by norm_num
  -- Step 3: Run Pascal induction on `fDedup` and pull back to `X × Y`
  have hfDedup_cov : rectCoverNumber (xorPower fDedup n) ≤ C₀ :=
    rectCoverNumber_xorPower_comap_le f repX repY n
  obtain ⟨pDedup, hpDedup_run, hpDedup_leaf⟩ :=
    pascal_protocol_induction hn hC₀_pos (a + b) a b rfl fDedup hfDedup_cov ha_rank hb_size
  refine ⟨pDedup.comap projX projY, ?_, ?_⟩
  · funext x y
    simpa [hpDedup_run, fDedup] using (hf_factor x y).symm
  · simp only [Protocol.leafCount_comap]
    -- Step 4: Bound `32 * (a + b).choose a` by `2 ^ (45 * (log₂ γ + log₂ r) * log₂ r)`
    have hlog_γ_nonneg : 0 ≤ Real.logb 2 γ :=
      Real.logb_nonneg (by norm_num) hγ_ge_one
    have hLr_le_r : Lr ≤ r := by
      refine Nat.ceil_le.mpr ?_
      rw [Real.logb_le_iff_le_rpow (by norm_num) hr_pos, Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
    have hLr_le_two_log : (Lr : ℝ) ≤ 2 * Real.logb 2 (r : ℝ) := by
      have hlt : (Lr : ℝ) < Real.logb 2 (r : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have ht_le_five_γ : (t : ℝ) ≤ 5 * γ := by
      have hlt : (t : ℝ) < 4 * γ + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hab_le : (a + b : ℝ) ≤ 16 * (r : ℝ) * γ := by
      have ha_le : (a : ℝ) ≤ 4 * (r : ℝ) * γ := by
        have h1 : (a : ℝ) ≤ 4 * (r : ℝ) := by
          dsimp [a]; push_cast; exact_mod_cast Nat.mul_le_mul_left 4 hLr_le_r
        nlinarith
      have hb_le : (b : ℝ) ≤ 10 * (r : ℝ) * γ := by
        dsimp [b]; push_cast; nlinarith
      linarith
    have hbase_le : (a + b : ℝ) ≤ (2 : ℝ) ^ (5 * (Real.logb 2 γ + Real.logb 2 (r : ℝ))) := by
      calc (a + b : ℝ)
          ≤ 16 * (r : ℝ) * γ := hab_le
        _ = (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ Real.logb 2 (r : ℝ) * (2 : ℝ) ^ Real.logb 2 γ := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hr_pos,
              Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
            norm_num
        _ = (2 : ℝ) ^ (4 + Real.logb 2 (r : ℝ) + Real.logb 2 γ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (2 : ℝ) ^ (5 * (Real.logb 2 γ + Real.logb 2 (r : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hpow_ab : ((a + b : ℝ) ^ a) ≤
        (2 : ℝ) ^ (40 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ)) := by
      calc ((a + b : ℝ) ^ a)
          ≤ ((2 : ℝ) ^ (5 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)))) ^ a :=
            pow_le_pow_left₀ (by positivity) hbase_le a
        _ = (2 : ℝ) ^ ((5 * (Real.logb 2 γ + Real.logb 2 (r : ℝ))) * (a : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (2 : ℝ) ^ (40 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have ha_log : (a : ℝ) ≤ 8 * Real.logb 2 (r : ℝ) := by
              dsimp [a]; push_cast; linarith
            nlinarith
    have h32_le : (32 : ℝ) ≤
        (2 : ℝ) ^ (5 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ)) := by
      have hexp : (5 : ℝ) ≤ 5 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ) := by
        nlinarith
      calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (5 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hleaf_nat : pDedup.leafCount ≤ 32 * (a + b) ^ a :=
      hpDedup_leaf.trans (Nat.mul_le_mul_left 32 (choose_le_pow_self a (a + b)))
    calc (pDedup.leafCount : ℝ)
        ≤ 32 * (a + b : ℝ) ^ a := by exact_mod_cast hleaf_nat
      _ ≤ (2 : ℝ) ^ (5 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ)) *
            (2 : ℝ) ^ (40 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ)) :=
          mul_le_mul h32_le hpow_ab (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (45 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring

/-- **Theorem 3 (Explicit Universal Constant Form)** (`main.tex`, lines 57–59):
for every Boolean function `f : X → Y → Bool` on finite domains with `2 ≤ rk(f)` and every `n : ℕ`,
`D(f^{⊕ n}) ≥ log₂ C(f^{⊕ n}) ≥ n · ((1 / 181) · D(f) / log₂ rk(f) - log₂ rk(f))`. -/
theorem thm3_xor_lemma_explicit {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool)
    (n : ℕ) (hrank : 2 ≤ signRank f) :
    (n : ℝ) * (((1 / 181 : ℝ) * (detCommComplexity f : ℝ)) / Real.logb 2 (signRank f : ℝ) -
        Real.logb 2 (signRank f : ℝ)) ≤
      Real.logb 2 (rectCoverNumber (xorPower f n) : ℝ) ∧
      Real.logb 2 (rectCoverNumber (xorPower f n) : ℝ) ≤
        (detCommComplexity (xorPower f n) : ℝ) := by
  let := Fintype.ofFinite X
  refine ⟨?_, logb_rectCoverNumber_le_detCommComplexity (xorPower f n)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hX_pos : 0 < Fintype.card X := by
      by_contra h0
      have hle : signRank f ≤ Fintype.card X := Matrix.rank_le_card_height (signMatrix ℝ f)
      omega
    have hY_pos : 0 < Fintype.card Y := by
      by_contra h0
      have hle : signRank f ≤ Fintype.card Y := Matrix.rank_le_card_width (signMatrix ℝ f)
      omega
    have : Nonempty X := Fintype.card_pos_iff.mp hX_pos
    have : Nonempty Y := Fintype.card_pos_iff.mp hY_pos
    have h1 : 1 ≤ rectCoverNumber (xorPower f 0) :=
      monochromaticCoverNumber_toNat_pos (xorPower f 0)
    simp only [Nat.cast_zero, zero_mul]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h1)
  · obtain ⟨p, hp_run, hp_leaf⟩ := eq1_exists_protocol_leafCount_bound f hn_pos hrank
    set C₀ := rectCoverNumber (xorPower f n)
    have hX_pos : 0 < Fintype.card X := by
      by_contra h0
      have hle : signRank f ≤ Fintype.card X := Matrix.rank_le_card_height (signMatrix ℝ f)
      omega
    have hY_pos : 0 < Fintype.card Y := by
      by_contra h0
      have hle : signRank f ≤ Fintype.card Y := Matrix.rank_le_card_width (signMatrix ℝ f)
      omega
    have : Nonempty X := Fintype.card_pos_iff.mp hX_pos
    have : Nonempty Y := Fintype.card_pos_iff.mp hY_pos
    have hC₀_pos : 1 ≤ C₀ := monochromaticCoverNumber_toNat_pos (xorPower f n)
    set γ : ℝ := (C₀ : ℝ) ^ (1 / (n : ℝ))
    set r := signRank f
    have hr_pos : (0 : ℝ) < r := by positivity
    have hlog_r_ge_one : 1 ≤ Real.logb 2 (r : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hr_pos]
      norm_num
      exact hrank
    have hγ_ge_one : 1 ≤ γ := Real.one_le_rpow (by exact_mod_cast hC₀_pos) (by positivity)
    have hlog_γ_nonneg : 0 ≤ Real.logb 2 γ := Real.logb_nonneg (by norm_num) hγ_ge_one
    set E : ℝ := 45 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ)
    have hE_ge : 45 ≤ E := by
      dsimp [E]
      nlinarith
    have hleaf_32 : (p.leafCount : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * E) := by
      refine hp_leaf.trans ?_
      have h2_le : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      calc (2 : ℝ) ^ E
          ≤ ((3 / 2 : ℝ) ^ (2 : ℝ)) ^ E :=
            Real.rpow_le_rpow (by norm_num) h2_le (by linarith)
        _ = (3 / 2 : ℝ) ^ (2 * E) := (Real.rpow_mul (by norm_num) 2 E).symm
    have hlog32_le : 2 * Real.logb (3 / 2) (p.leafCount : ℝ) ≤ 4 * E := by
      have hleaf_pos : (0 : ℝ) < p.leafCount := by exact_mod_cast p.leafCount_pos
      have h1 : Real.logb (3 / 2) (p.leafCount : ℝ) ≤ 2 * E :=
        (Real.logb_le_iff_le_rpow (by norm_num) hleaf_pos).mpr hleaf_32
      linarith
    have hbal := PaperLib.Communication.ecomplexityFun_le_ceil_two_mul_logb_leafCount p
    rw [hp_run, ← coe_detCommComplexity f] at hbal
    have hD_le_ceil : detCommComplexity f ≤ ⌈2 * Real.logb (3 / 2) (p.leafCount : ℝ)⌉₊ := by
      exact_mod_cast hbal
    have hceil_lt : (⌈2 * Real.logb (3 / 2) (p.leafCount : ℝ)⌉₊ : ℝ) < 4 * E + 1 := by
      have hnonneg : 0 ≤ 2 * Real.logb (3 / 2) (p.leafCount : ℝ) := by
        have h1 : (1 : ℝ) ≤ p.leafCount := by exact_mod_cast p.leafCount_pos
        exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h1)
      exact (Nat.ceil_lt_add_one hnonneg).trans_le (by linarith)
    have hD_le : (detCommComplexity f : ℝ) ≤
        181 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ) := by
      have hcast : (detCommComplexity f : ℝ) ≤ ⌈2 * Real.logb (3 / 2) (p.leafCount : ℝ)⌉₊ := by
        exact_mod_cast hD_le_ceil
      have h4E1 : 4 * E + 1 ≤
        181 * (Real.logb 2 γ + Real.logb 2 (r : ℝ)) * Real.logb 2 (r : ℝ) := by
        dsimp [E]
        nlinarith
      linarith
    have hdiv : ((1 / 181 : ℝ) * (detCommComplexity f : ℝ)) / Real.logb 2 (r : ℝ) -
        Real.logb 2 (r : ℝ) ≤ Real.logb 2 γ := by
      have hlogr_pos : 0 < Real.logb 2 (r : ℝ) := by linarith
      rw [sub_le_iff_le_add, div_le_iff₀ hlogr_pos]
      linarith
    have hlog_γ_eq : (n : ℝ) * Real.logb 2 γ = Real.logb 2 (C₀ : ℝ) := by
      dsimp [γ]
      have hC₀_real_pos : (0 : ℝ) < C₀ := by exact_mod_cast hC₀_pos
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hpow : γ ^ (n : ℝ) = C₀ := by
        dsimp [γ]
        rw [← Real.rpow_mul hC₀_real_pos.le, one_div_mul_cancel hn_ne, Real.rpow_one]
      have hγ_pos : 0 < γ := by positivity
      calc (n : ℝ) * Real.logb 2 γ
          = Real.logb 2 (γ ^ (n : ℝ)) := (Real.logb_rpow_eq_mul_logb_of_pos hγ_pos).symm
        _ = Real.logb 2 (C₀ : ℝ) := by rw [hpow]
    calc (n : ℝ) * (((1 / 181 : ℝ) * (detCommComplexity f : ℝ)) / Real.logb 2 (r : ℝ) -
            Real.logb 2 (r : ℝ))
        ≤ (n : ℝ) * Real.logb 2 γ := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = Real.logb 2 (C₀ : ℝ) := hlog_γ_eq

/-- **Theorem 3 (Main XOR Lemma)** (`main.tex`, lines 57–59): there exists an
absolute constant `c > 0` such that for all finite input types `X`, `Y`, every `f : X → Y → Bool`
with `2 ≤ rk(f)`, and every `n : ℕ`,
`D(f^{⊕ n}) ≥ log₂ C(f^{⊕ n}) ≥ n · (c · D(f) / log₂ rk(f) - log₂ rk(f))`. -/
theorem thm3_xor_lemma :
    ∃ c : ℝ, 0 < c ∧
      ∀ {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
        2 ≤ signRank f →
        (n : ℝ) * ((c * (detCommComplexity f : ℝ)) / Real.logb 2 (signRank f : ℝ) -
            Real.logb 2 (signRank f : ℝ)) ≤
          Real.logb 2 (rectCoverNumber (xorPower f n) : ℝ) ∧
          Real.logb 2 (rectCoverNumber (xorPower f n) : ℝ) ≤
            (detCommComplexity (xorPower f n) : ℝ) :=
  ⟨1 / 181, by norm_num, fun f n hrank ↦ thm3_xor_lemma_explicit f n hrank⟩

/-- **Non-vacuity witness on 3-bit Equality**: the equality function on `BitString 3` has sign
rank at least `7 ≥ 5` (inhabiting both `2 ≤ signRank` and the recursive `5 ≤ signRank` regime) and
satisfies Theorem 3 unconditionally for all `n : ℕ`. -/
theorem nonvacuity_equality_bitstring3 :
    let eq3 : (Fin 3 → Bool) → (Fin 3 → Bool) → Bool := fun x y ↦ decide (x = y)
    7 ≤ signRank eq3 ∧
      ∀ n : ℕ,
        (n : ℝ) *
            (((1 / 181 : ℝ) * (detCommComplexity eq3 : ℝ)) / Real.logb 2 (signRank eq3 : ℝ) -
              Real.logb 2 (signRank eq3 : ℝ)) ≤
          Real.logb 2 (rectCoverNumber (xorPower eq3 n) : ℝ) := by
  intro eq3
  have hcomm : communicationMatrix ℝ eq3 = (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℝ) := by
    ext x y
    simp [eq3, communicationMatrix_apply, Matrix.one_apply]
  have hrank7 : 7 ≤ signRank eq3 := by
    change 7 ≤ (signMatrix ℝ eq3).rank
    have hle := rank_communicationMatrix_le_rank_signMatrix (R := ℝ) eq3
    have hr1 : (communicationMatrix ℝ eq3).rank = 8 := by
      rw [hcomm, Matrix.rank_one]
      simp
    omega
  exact ⟨hrank7, fun n ↦ (thm3_xor_lemma_explicit eq3 n (by omega)).1⟩

end LeafBoundAndMainTheorem

end Papers.arxiv_2407_01802
