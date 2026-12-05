module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Ureña, "Activation functions
   enabling the addition of neurons and layers without altering outcomes", arXiv:2410.12625,
   https://arxiv.org/abs/2410.12625, DOI: https://doi.org/10.1016/j.cam.2025.116730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12625.Basic

/-!
# Inserting Neural Network Layers by Summing the Identity

This module formalizes Section 2.2 of
*Activation functions enabling the addition of neurons and layers without altering outcomes*
(`arXiv:2410.12625`):
1. Pre-insertion (Option 1): inserting a new hidden layer of width `B * n₀` before a layer of
   dimensions `n₀ → n₁` (`insertPreDomain`, `insertPreWeight0`, `insertPreBias0`,
   `insertPreWeight1`, `layerOp_eq_comp_insertPre`), together with scaling parameter selection
   `chooseBetaPre` and open-neighborhood guarantees (`exists_isOpen_subset_insertPreDomain`,
   `exists_isOpen_range_subset_insertPreDomain`).
2. Post-insertion (Option 2): inserting a new hidden layer of width `B * n₁` after the affine
   pre-activation of a layer (`insertPostDomain`, `insertPostWeight0`, `insertPostBias0`,
   `insertPostWeight1`, `layerOp_eq_comp_insertPost`), together with scaling parameter selection
   `chooseBetaPost` and open-neighborhood guarantees (`exists_isOpen_subset_insertPostDomain`,
   `exists_isOpen_range_subset_insertPostDomain`).

## Main declarations

- **Pre-insertion (Option 1)**: `Papers.arxiv_2410_12625.add_mul_lt_mul_of_fin`,
  `Papers.arxiv_2410_12625.insertPreDomain`, `Papers.arxiv_2410_12625.insertPreWeight0`,
  `Papers.arxiv_2410_12625.insertPreBias0`, `Papers.arxiv_2410_12625.insertPreWeight1`,
  `Papers.arxiv_2410_12625.layerOp_eq_comp_insertPre`,
  `Papers.arxiv_2410_12625.exists_isOpen_subset_insertPreDomain`,
  `Papers.arxiv_2410_12625.chooseBetaPre`,
  `Papers.arxiv_2410_12625.exists_isOpen_range_subset_insertPreDomain`.
- **Post-insertion (Option 2)**: `Papers.arxiv_2410_12625.add_mul_lt_mul_post_of_fin`,
  `Papers.arxiv_2410_12625.insertPostDomain`, `Papers.arxiv_2410_12625.insertPostWeight0`,
  `Papers.arxiv_2410_12625.insertPostBias0`, `Papers.arxiv_2410_12625.insertPostWeight1`,
  `Papers.arxiv_2410_12625.layerOp_eq_comp_insertPost`,
  `Papers.arxiv_2410_12625.exists_isOpen_subset_insertPostDomain`,
  `Papers.arxiv_2410_12625.chooseBetaPost`,
  `Papers.arxiv_2410_12625.exists_isOpen_range_subset_insertPostDomain`.

## Source correspondence

From `refinable_NN.tex` (`arXiv:2410.12625`):
- Section 2.2 (`\label{sec_insert_layer}`, and
  Appendix A `\label{alg_insert_layer_pre}`):
  `insertPreDomain`, `insertPreWeight0`, `insertPreBias0`, `insertPreWeight1`,
  `layerOp_eq_comp_insertPre`, `exists_isOpen_subset_insertPreDomain`, `chooseBetaPre`,
  `exists_isOpen_range_subset_insertPreDomain`, `insertPostDomain`, `insertPostWeight0`,
  `insertPostBias0`, `insertPostWeight1`, `layerOp_eq_comp_insertPost`,
  `exists_isOpen_subset_insertPostDomain`, `chooseBetaPost`,
  `exists_isOpen_range_subset_insertPostDomain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12625

open Matrix TauCeti.Neuromanifold

/-! ### Inserting Layers by Summing the Identity: Option 1 (Pre-Insertion) -/

section InsertPre

/-- Index bound `l + i * B < B * n₀` for `i : Fin n₀` and `l : Fin B`. -/
theorem add_mul_lt_mul_of_fin {n₀ B : ℕ} (i : Fin n₀) (l : Fin B) :
    (l : ℕ) + (i : ℕ) * B < B * n₀ := by
  have hi : (i : ℕ) + 1 ≤ n₀ := i.isLt
  have hl : (l : ℕ) < B := l.isLt
  calc
    (l : ℕ) + (i : ℕ) * B < B + (i : ℕ) * B := by omega
    _ = ((i : ℕ) + 1) * B := by ring
    _ ≤ n₀ * B := Nat.mul_le_mul_right B hi
    _ = B * n₀ := Nat.mul_comm _ _

private lemma add_mul_div_eq_of_fin {n₀ B : ℕ} (i : Fin n₀) (l : Fin B) :
    ((l : ℕ) + (i : ℕ) * B) / B = (i : ℕ) := by
  rw [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt l.isLt), Nat.div_eq_of_lt l.isLt, zero_add]

private lemma add_mul_mod_eq_of_fin {n₀ B : ℕ} (i : Fin n₀) (l : Fin B) :
    ((l : ℕ) + (i : ℕ) * B) % B = (l : ℕ) := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.isLt]

/-- Scaled input domain `{x ∈ ℝ^{n₀} | ∀ i, β * x i ∈ I}` on which pre-inserted layer pairs
reproduce the original single-layer operator. -/
def insertPreDomain (n₀ : ℕ) (β : ℝ) (I : Set ℝ) : Set (Fin n₀ → ℝ) :=
  {x : Fin n₀ → ℝ | ∀ i : Fin n₀, β * x i ∈ I}

theorem insertPreDomain_def (n₀ : ℕ) (β : ℝ) (I : Set ℝ) :
    insertPreDomain n₀ β I = {x : Fin n₀ → ℝ | ∀ i : Fin n₀, β * x i ∈ I} := rfl

@[simp, grind =]
theorem mem_insertPreDomain_iff {n₀ : ℕ} {β : ℝ} {I : Set ℝ} {x : Fin n₀ → ℝ} :
    x ∈ insertPreDomain n₀ β I ↔ ∀ i : Fin n₀, β * x i ∈ I := Iff.rfl

/-- Pre-insertion first-layer weight matrix in `ℝ^{(B * n₀) × n₀}` with rows
`W₀_{l + i B, :} = β (e^i)^T` for `i : Fin n₀` and `l : Fin B`. -/
def insertPreWeight0 (n₀ B : ℕ) (β : ℝ) : Matrix (Fin (B * n₀)) (Fin n₀) ℝ :=
  Matrix.of fun k ↦ β • Pi.single ⟨(k : ℕ) / B, Nat.div_lt_of_lt_mul k.isLt⟩ (1 : ℝ)

/-- Pre-insertion first-layer bias vector in `ℝ^{B * n₀}` with entries `b₀_{l + i B} = μ - l` for
`i : Fin n₀` and `l : Fin B`. -/
def insertPreBias0 (n₀ B : ℕ) (μ : ℝ) : Fin (B * n₀) → ℝ :=
  fun k ↦ μ - (((k : ℕ) % B : ℕ) : ℝ)

/-- Pre-insertion second-layer weight matrix in `ℝ^{n₁ × (B * n₀)}` with columns
`W₁_{:, l + i B} = β⁻¹ W_{:, i}` for `i : Fin n₀` and `l : Fin B`. -/
noncomputable def insertPreWeight1 {n₀ n₁ : ℕ} (B : ℕ) (β : ℝ)
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) : Matrix (Fin n₁) (Fin (B * n₀)) ℝ :=
  Matrix.of fun r k ↦ β⁻¹ * W r ⟨(k : ℕ) / B, Nat.div_lt_of_lt_mul k.isLt⟩

@[simp, grind =]
theorem insertPreWeight0_apply {n₀ B : ℕ} (β : ℝ) (i : Fin n₀) (l : Fin B)
    (hk : (l : ℕ) + (i : ℕ) * B < B * n₀ := add_mul_lt_mul_of_fin i l) (j : Fin n₀) :
    insertPreWeight0 n₀ B β ⟨(l : ℕ) + (i : ℕ) * B, hk⟩ j = if j = i then β else 0 := by
  simp only [insertPreWeight0, of_apply, Pi.smul_apply, smul_eq_mul]
  have hdiv : (⟨((l : ℕ) + (i : ℕ) * B) / B, Nat.div_lt_of_lt_mul hk⟩ : Fin n₀) = i := by
    ext; exact add_mul_div_eq_of_fin i l
  rw [hdiv, Pi.single_apply]
  split_ifs <;> ring

/-- Row formula `W₀_{l + i B, :} = β • Pi.single i 1` for `insertPreWeight0`. -/
theorem insertPreWeight0_row {n₀ B : ℕ} (β : ℝ) (i : Fin n₀) (l : Fin B)
    (hk : (l : ℕ) + (i : ℕ) * B < B * n₀ := add_mul_lt_mul_of_fin i l) :
    insertPreWeight0 n₀ B β ⟨(l : ℕ) + (i : ℕ) * B, hk⟩ = β • Pi.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

@[simp, grind =]
theorem insertPreBias0_apply {n₀ B : ℕ} (μ : ℝ) (i : Fin n₀) (l : Fin B)
    (hk : (l : ℕ) + (i : ℕ) * B < B * n₀ := add_mul_lt_mul_of_fin i l) :
    insertPreBias0 n₀ B μ ⟨(l : ℕ) + (i : ℕ) * B, hk⟩ = μ - (l : ℕ) := by
  simp only [insertPreBias0, add_mul_mod_eq_of_fin i l]

@[simp, grind =]
theorem insertPreWeight1_apply {n₀ n₁ B : ℕ} (β : ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (r : Fin n₁) (i : Fin n₀) (l : Fin B)
    (hk : (l : ℕ) + (i : ℕ) * B < B * n₀ := add_mul_lt_mul_of_fin i l) :
    insertPreWeight1 B β W r ⟨(l : ℕ) + (i : ℕ) * B, hk⟩ = β⁻¹ * W r i := by
  simp only [insertPreWeight1, of_apply]; congr 2; ext; exact add_mul_div_eq_of_fin i l

/-- Column formula `W₁_{:, l + i B} = β⁻¹ • W_{:, i}` for `insertPreWeight1`. -/
theorem insertPreWeight1_col {n₀ n₁ B : ℕ} (β : ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (i : Fin n₀) (l : Fin B)
    (hk : (l : ℕ) + (i : ℕ) * B < B * n₀ := add_mul_lt_mul_of_fin i l) :
    (fun r ↦ insertPreWeight1 B β W r ⟨(l : ℕ) + (i : ℕ) * B, hk⟩) = β⁻¹ • fun r ↦ W r i := by
  funext r; simp

private def insertPreEquiv (n₀ B : ℕ) : Fin n₀ × Fin B ≃ Fin (B * n₀) where
  toFun p := ⟨(p.2 : ℕ) + (p.1 : ℕ) * B, add_mul_lt_mul_of_fin p.1 p.2⟩
  invFun k := (⟨(k : ℕ) / B, Nat.div_lt_of_lt_mul k.isLt⟩,
    ⟨(k : ℕ) % B, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by have hk := k.isLt; simp [h] at hk)⟩)
  left_inv p := by ext; exacts [add_mul_div_eq_of_fin p.1 p.2, add_mul_mod_eq_of_fin p.1 p.2]
  right_inv k := by
    ext; dsimp
    have := Nat.div_add_mod (k : ℕ) B
    have hcomm : B * ((k : ℕ) / B) = ((k : ℕ) / B) * B := Nat.mul_comm _ _
    omega

/-- Pre-inserting a new hidden layer of width `B * n₀` with activation `σ₀` summing the identity
(`SumsIdentityWith σ₀ I B μ`) and scaling `β > 0` reproduces `layerOp σ W b x` for every
`x ∈ insertPreDomain n₀ β I`. -/
theorem layerOp_eq_comp_insertPre {n₀ n₁ B : ℕ} {σ σ₀ : ℝ → ℝ} {I : Set ℝ} {μ β : ℝ}
    (hβ : 0 < β) (hσ₀ : SumsIdentityWith σ₀ I B μ)
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ)
    {x : Fin n₀ → ℝ} (hx : x ∈ insertPreDomain n₀ β I) :
    layerOp σ W b x =
      (layerOp σ (insertPreWeight1 B β W) b ∘
        layerOp σ₀ (insertPreWeight0 n₀ B β) (insertPreBias0 n₀ B μ)) x := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  funext r; simp only [Function.comp_apply, layerOp_apply]; congr 1; congr 1
  simp only [mulVec, dotProduct]
  rw [← (insertPreEquiv n₀ B).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum_id := hσ₀.eq_sum (hx i)
  calc
    W r i * x i = (W r i * β⁻¹) * (β * x i) := by field_simp
    _ = (W r i * β⁻¹) * ∑ l : Fin B, σ₀ (β * x i + μ - (l : ℕ)) := by rw [← hsum_id]
    _ = ∑ l : Fin B,
          insertPreWeight1 B β W r (insertPreEquiv n₀ B (i, l)) *
            layerOp σ₀ (insertPreWeight0 n₀ B β) (insertPreBias0 n₀ B μ) x
              (insertPreEquiv n₀ B (i, l)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [insertPreEquiv]
      rw [insertPreWeight1_apply, layerOp_apply, insertPreBias0_apply]
      have hrow :
          ((insertPreWeight0 n₀ B β *ᵥ x) ⟨(l : ℕ) + (i : ℕ) * B, add_mul_lt_mul_of_fin i l⟩) =
            β * x i := by simp [mulVec, dotProduct, insertPreWeight0_apply]
      have harg : β * x i + (μ - (l : ℕ)) = β * x i + μ - (l : ℕ) := by ring
      rw [hrow, harg]; ring

/-- `Set.EqOn` form of `layerOp_eq_comp_insertPre` on `insertPreDomain n₀ β I`. -/
theorem eqOn_layerOp_comp_insertPre {n₀ n₁ B : ℕ} {σ σ₀ : ℝ → ℝ} {I : Set ℝ} {μ β : ℝ}
    (hβ : 0 < β) (hσ₀ : SumsIdentityWith σ₀ I B μ)
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ) :
    Set.EqOn (layerOp σ W b)
      (layerOp σ (insertPreWeight1 B β W) b ∘
        layerOp σ₀ (insertPreWeight0 n₀ B β) (insertPreBias0 n₀ B μ))
      (insertPreDomain n₀ β I) :=
  fun _ hx ↦ layerOp_eq_comp_insertPre hβ hσ₀ W b hx

private lemma isOpen_insertPreDomain_Ioo (n₀ : ℕ) (β δ : ℝ) :
    IsOpen (insertPreDomain n₀ β (Set.Ioo (-δ) δ)) := by
  have heq : insertPreDomain n₀ β (Set.Ioo (-δ) δ) =
      ⋂ i : Fin n₀, (fun x : Fin n₀ → ℝ ↦ β * x i) ⁻¹' Set.Ioo (-δ) δ := by
    ext x; simp [insertPreDomain]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (continuous_const.mul (continuous_apply i))

/-- When `(-δ, δ) ⊆ I` with `0 < δ` and `S = {|y j| | y ∈ D, j}` is bounded above with
`0 < sSup S`, setting `β = δ / (2 * sSup S)` yields `0 < β` and an open neighborhood `U` of `D`
contained in `insertPreDomain n₀ β I`. -/
theorem exists_isOpen_subset_insertPreDomain {n₀ : ℕ} {I : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I) (D : Set (Fin n₀ → ℝ))
    (hBdd : BddAbove {r : ℝ | ∃ y ∈ D, ∃ j : Fin n₀, r = |y j|})
    (hPos : 0 < sSup {r : ℝ | ∃ y ∈ D, ∃ j : Fin n₀, r = |y j|}) :
    let S := {r : ℝ | ∃ y ∈ D, ∃ j : Fin n₀, r = |y j|}
    let β := δ / (2 * sSup S)
    0 < β ∧ ∃ U : Set (Fin n₀ → ℝ), IsOpen U ∧ D ⊆ U ∧ U ⊆ insertPreDomain n₀ β I := by
  dsimp only
  set S : Set ℝ := {r : ℝ | ∃ y ∈ D, ∃ j : Fin n₀, r = |y j|}
  set β : ℝ := δ / (2 * sSup S)
  have hβ : 0 < β := div_pos hδ (by linarith)
  refine ⟨hβ, insertPreDomain n₀ β (Set.Ioo (-δ) δ),
    isOpen_insertPreDomain_Ioo n₀ β δ, fun x hx i ↦ ?_, fun x hx i ↦ hI (hx i)⟩
  have hle : |x i| ≤ sSup S := le_csSup hBdd ⟨x, hx, i, rfl⟩
  apply abs_lt.mp; rw [abs_mul, abs_of_pos hβ]
  have hmul : β * |x i| ≤ β * sSup S := mul_le_mul_of_nonneg_left hle hβ.le
  have hhalf : β * sSup S = δ / 2 := by simp only [β]; field_simp
  linarith

/-- Corollary of `exists_isOpen_subset_insertPreDomain`: `D ⊆ insertPreDomain n₀ β I` for
`β = δ / (2 * sSup S)`. -/
theorem subset_insertPreDomain_of_sSup_pos {n₀ : ℕ} {I : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I) (D : Set (Fin n₀ → ℝ))
    (hBdd : BddAbove {r : ℝ | ∃ y ∈ D, ∃ j : Fin n₀, r = |y j|})
    (hPos : 0 < sSup {r : ℝ | ∃ y ∈ D, ∃ j : Fin n₀, r = |y j|}) :
    D ⊆ insertPreDomain n₀
      (δ / (2 * sSup {r : ℝ | ∃ y ∈ D, ∃ j : Fin n₀, r = |y j|})) I := by
  obtain ⟨_, U, _, hDU, hUI⟩ := exists_isOpen_subset_insertPreDomain hδ hI D hBdd hPos
  exact hDU.trans hUI

/-- Total finite-dataset scaling parameter for pre-insertion: equals `δ / (2 * ‖y‖)` whenever
`0 < ‖y‖` and falls back to `δ` when all entries vanish or the index set is empty. -/
noncomputable def chooseBetaPre {m_T n₀ : ℕ} (δ : ℝ) (y : Fin m_T → Fin n₀ → ℝ) : ℝ :=
  if 0 < ‖y‖ then δ / (2 * ‖y‖) else δ

theorem chooseBetaPre_def {m_T n₀ : ℕ} (δ : ℝ) (y : Fin m_T → Fin n₀ → ℝ) :
    chooseBetaPre δ y = if 0 < ‖y‖ then δ / (2 * ‖y‖) else δ := rfl

/-- `chooseBetaPre δ y` is strictly positive for every `δ > 0` and every finite dataset `y`. -/
theorem chooseBetaPre_pos {m_T n₀ : ℕ} {δ : ℝ} (hδ : 0 < δ) (y : Fin m_T → Fin n₀ → ℝ) :
    0 < chooseBetaPre δ y := by
  rw [chooseBetaPre_def]; split_ifs with h
  · exact div_pos hδ (by linarith)
  · exact hδ

/-- Whenever `0 < ‖y‖`, `chooseBetaPre δ y` coincides with `δ / (2 * ‖y‖)`. -/
theorem chooseBetaPre_eq_div_norm {m_T n₀ : ℕ} (δ : ℝ) {y : Fin m_T → Fin n₀ → ℝ} (hy : 0 < ‖y‖) :
    chooseBetaPre δ y = δ / (2 * ‖y‖) := by simp [chooseBetaPre_def, hy]

private lemma norm_matrix_vec_eq_sSup {m_T n : ℕ} {z : Fin m_T → Fin n → ℝ} (hz : 0 < ‖z‖) :
    ‖z‖ = sSup {r : ℝ | ∃ k : Fin m_T, ∃ j : Fin n, r = |z k j|} := by
  set S : Set ℝ := {r : ℝ | ∃ k : Fin m_T, ∃ j : Fin n, r = |z k j|}
  have hm : Nonempty (Fin m_T) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hz.ne' (norm_eq_zero.mpr (Subsingleton.elim z 0))
  have hn : Nonempty (Fin n) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hz.ne' (norm_eq_zero.mpr (funext fun k ↦ Subsingleton.elim (z k) 0))
  obtain ⟨k₀⟩ := hm; obtain ⟨j₀⟩ := hn
  have hbound : ∀ k j, |z k j| ≤ ‖z‖ := fun k j ↦
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (z k) j).trans (norm_le_pi_norm z k))
  have hS_bdd : BddAbove S := ⟨‖z‖, by rintro _ ⟨k, j, rfl⟩; exact hbound k j⟩
  apply le_antisymm
  · have hS_nn : 0 ≤ sSup S := (abs_nonneg (z k₀ j₀)).trans (le_csSup hS_bdd ⟨k₀, j₀, rfl⟩)
    rw [pi_norm_le_iff_of_nonneg hS_nn]; intro k
    rw [pi_norm_le_iff_of_nonneg hS_nn]; intro j
    rw [Real.norm_eq_abs]; exact le_csSup hS_bdd ⟨k, j, rfl⟩
  · exact csSup_le ⟨|z k₀ j₀|, k₀, j₀, rfl⟩ (by rintro _ ⟨k, j, rfl⟩; exact hbound k j)

/-- Whenever `0 < ‖y‖`, `chooseBetaPre δ y` equals `δ / (2 * sSup {|y k j| | k, j})`. -/
theorem chooseBetaPre_eq_div_sSup {m_T n₀ : ℕ} (δ : ℝ) {y : Fin m_T → Fin n₀ → ℝ} (hy : 0 < ‖y‖) :
    chooseBetaPre δ y =
      δ / (2 * sSup {r : ℝ | ∃ k : Fin m_T, ∃ j : Fin n₀, r = |y k j|}) := by
  rw [chooseBetaPre_eq_div_norm δ hy, norm_matrix_vec_eq_sSup hy]

/-- Unconditional finite-dataset guarantee for `chooseBetaPre`: for every `δ > 0` with
`(-δ, δ) ⊆ I` and every `y : Fin m_T → Fin n₀ → ℝ`, there exists an open set `U` containing
`Set.range y` with `U ⊆ insertPreDomain n₀ (chooseBetaPre δ y) I`. -/
theorem exists_isOpen_range_subset_insertPreDomain {m_T n₀ : ℕ} {I : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I) (y : Fin m_T → Fin n₀ → ℝ) :
    ∃ U : Set (Fin n₀ → ℝ), IsOpen U ∧ Set.range y ⊆ U ∧
      U ⊆ insertPreDomain n₀ (chooseBetaPre δ y) I := by
  set β := chooseBetaPre δ y
  have hβ : 0 < β := chooseBetaPre_pos hδ y
  refine ⟨insertPreDomain n₀ β (Set.Ioo (-δ) δ), isOpen_insertPreDomain_Ioo n₀ β δ,
    ?_, fun x hx i ↦ hI (hx i)⟩
  rintro _ ⟨k, rfl⟩ i
  apply abs_lt.mp; rw [abs_mul, abs_of_pos hβ]
  by_cases hy : 0 < ‖y‖
  · have hle : |y k i| ≤ ‖y‖ :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (y k) i).trans (norm_le_pi_norm y k))
    have hβ_eq : β = δ / (2 * ‖y‖) := chooseBetaPre_eq_div_norm δ hy
    have hmul : β * |y k i| ≤ β * ‖y‖ := mul_le_mul_of_nonneg_left hle hβ.le
    have hne : ‖y‖ ≠ 0 := hy.ne'
    have hhalf : β * ‖y‖ = δ / 2 := by rw [hβ_eq]; field_simp
    linarith
  · have hy_zero : y = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hy) (norm_nonneg y))
    simp [hy_zero, hδ]

/-- Every point `y k` of a finite dataset lies in `insertPreDomain n₀ (chooseBetaPre δ y) I`
whenever `0 < δ` and `(-δ, δ) ⊆ I`. -/
theorem chooseBetaPre_mem_insertPreDomain {m_T n₀ : ℕ} {I : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I) (y : Fin m_T → Fin n₀ → ℝ) (k : Fin m_T) :
    y k ∈ insertPreDomain n₀ (chooseBetaPre δ y) I := by
  obtain ⟨U, _, hrange, hUI⟩ := exists_isOpen_range_subset_insertPreDomain hδ hI y
  exact hUI (hrange ⟨k, rfl⟩)

end InsertPre

/-! ### Inserting Layers by Summing the Identity: Option 2 (Post-Insertion) -/

section InsertPost

/-- Index bound `i + l * n₁ < B * n₁` for `i : Fin n₁` and `l : Fin B`. -/
theorem add_mul_lt_mul_post_of_fin {n₁ B : ℕ} (i : Fin n₁) (l : Fin B) :
    (i : ℕ) + (l : ℕ) * n₁ < B * n₁ :=
  Nat.mul_comm n₁ B ▸ add_mul_lt_mul_of_fin l i

private lemma add_mul_mod_post_eq_of_fin {n₁ B : ℕ} (i : Fin n₁) (l : Fin B) :
    ((i : ℕ) + (l : ℕ) * n₁) % n₁ = (i : ℕ) := add_mul_mod_eq_of_fin l i

private lemma add_mul_div_post_eq_of_fin {n₁ B : ℕ} (i : Fin n₁) (l : Fin B) :
    ((i : ℕ) + (l : ℕ) * n₁) / n₁ = (l : ℕ) := add_mul_div_eq_of_fin l i

/-- Scaled pre-activation domain `{x ∈ ℝ^{n₀} | ∀ i, β * ((W *ᵥ x) i + b i) ∈ I}` on which
post-inserted layer pairs reproduce the original single-layer operator. -/
def insertPostDomain {n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ)
    (β : ℝ) (I : Set ℝ) : Set (Fin n₀ → ℝ) :=
  {x : Fin n₀ → ℝ | ∀ i : Fin n₁, β * ((W *ᵥ x) i + b i) ∈ I}

theorem insertPostDomain_def {n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ)
    (β : ℝ) (I : Set ℝ) :
    insertPostDomain W b β I = {x : Fin n₀ → ℝ | ∀ i : Fin n₁, β * ((W *ᵥ x) i + b i) ∈ I} := rfl

@[simp, grind =]
theorem mem_insertPostDomain_iff {n₀ n₁ : ℕ} {W : Matrix (Fin n₁) (Fin n₀) ℝ}
    {b : Fin n₁ → ℝ} {β : ℝ} {I : Set ℝ} {x : Fin n₀ → ℝ} :
    x ∈ insertPostDomain W b β I ↔ ∀ i : Fin n₁, β * ((W *ᵥ x) i + b i) ∈ I := Iff.rfl

/-- Characterization of `insertPostDomain` in terms of `TauCeti.Neuromanifold.dense`. -/
theorem mem_insertPostDomain_iff_dense {n₀ n₁ : ℕ} {W : Matrix (Fin n₁) (Fin n₀) ℝ}
    {b : Fin n₁ → ℝ} {β : ℝ} {I : Set ℝ} {x : Fin n₀ → ℝ} :
    x ∈ insertPostDomain W b β I ↔
      ∀ i : Fin n₁, β * TauCeti.Neuromanifold.dense (W, b) x i ∈ I := by
  simp [dense_apply]

/-- Post-insertion first-layer weight matrix in `ℝ^{(B * n₁) × n₀}` with rows
`W₀_{i + l n₁, :} = β W_{i, :}` for `i : Fin n₁` and `l : Fin B`. -/
def insertPostWeight0 {n₀ n₁ : ℕ} (B : ℕ) (β : ℝ)
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) : Matrix (Fin (B * n₁)) (Fin n₀) ℝ :=
  Matrix.of fun k j ↦ β * W ⟨(k : ℕ) % n₁,
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by have hk := k.isLt; simp [h] at hk)⟩ j

/-- Post-insertion first-layer bias vector in `ℝ^{B * n₁}` with entries
`b₀_{i + l n₁} = β b_i + μ - l` for `i : Fin n₁` and `l : Fin B`. -/
def insertPostBias0 {n₁ : ℕ} (B : ℕ) (β μ : ℝ) (b : Fin n₁ → ℝ) : Fin (B * n₁) → ℝ :=
  fun k ↦ β * b ⟨(k : ℕ) % n₁,
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by have hk := k.isLt; simp [h] at hk)⟩ +
      μ - (((k : ℕ) / n₁ : ℕ) : ℝ)

/-- Post-insertion second-layer weight matrix in `ℝ^{n₁ × (B * n₁)}` whose `i`-th row is
`β⁻¹ * ∑ l : Fin B, Pi.single ⟨i + l * n₁, _⟩ 1`. -/
noncomputable def insertPostWeight1 (n₁ B : ℕ) (β : ℝ) : Matrix (Fin n₁) (Fin (B * n₁)) ℝ :=
  Matrix.of fun i k ↦
    β⁻¹ * (∑ l : Fin B,
      (Pi.single ⟨(i : ℕ) + (l : ℕ) * n₁, add_mul_lt_mul_post_of_fin i l⟩ (1 : ℝ) :
        Fin (B * n₁) → ℝ)) k

@[simp, grind =]
theorem insertPostWeight0_apply {n₀ n₁ B : ℕ} (β : ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (i : Fin n₁) (l : Fin B)
    (hk : (i : ℕ) + (l : ℕ) * n₁ < B * n₁ := add_mul_lt_mul_post_of_fin i l) (j : Fin n₀) :
    insertPostWeight0 B β W ⟨(i : ℕ) + (l : ℕ) * n₁, hk⟩ j = β * W i j := by
  simp only [insertPostWeight0, of_apply]; congr 2; ext; exact add_mul_mod_post_eq_of_fin i l

/-- Row formula `W₀_{i + l n₁, :} = β • W_{i, :}` for `insertPostWeight0`. -/
theorem insertPostWeight0_row {n₀ n₁ B : ℕ} (β : ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (i : Fin n₁) (l : Fin B)
    (hk : (i : ℕ) + (l : ℕ) * n₁ < B * n₁ := add_mul_lt_mul_post_of_fin i l) :
    insertPostWeight0 B β W ⟨(i : ℕ) + (l : ℕ) * n₁, hk⟩ = β • W i := by
  ext j; simp

@[simp, grind =]
theorem insertPostBias0_apply {n₁ B : ℕ} (β μ : ℝ) (b : Fin n₁ → ℝ) (i : Fin n₁) (l : Fin B)
    (hk : (i : ℕ) + (l : ℕ) * n₁ < B * n₁ := add_mul_lt_mul_post_of_fin i l) :
    insertPostBias0 B β μ b ⟨(i : ℕ) + (l : ℕ) * n₁, hk⟩ = β * b i + μ - (l : ℕ) := by
  simp only [insertPostBias0, add_mul_div_post_eq_of_fin i l]
  congr 1; congr 1; congr 2; ext; exact add_mul_mod_post_eq_of_fin i l

/-- Row formula `W₁_{i, :} = β⁻¹ • ∑ l : Fin B, Pi.single ⟨i + l * n₁, _⟩ 1` for
`insertPostWeight1`. -/
theorem insertPostWeight1_row (n₁ B : ℕ) (β : ℝ) (i : Fin n₁) :
    insertPostWeight1 n₁ B β i =
      β⁻¹ • ∑ l : Fin B,
        Pi.single ⟨(i : ℕ) + (l : ℕ) * n₁, add_mul_lt_mul_post_of_fin i l⟩ (1 : ℝ) := rfl

@[simp, grind =]
theorem insertPostWeight1_apply (n₁ B : ℕ) (β : ℝ) (i j : Fin n₁) (l : Fin B)
    (hk : (j : ℕ) + (l : ℕ) * n₁ < B * n₁ := add_mul_lt_mul_post_of_fin j l) :
    insertPostWeight1 n₁ B β i ⟨(j : ℕ) + (l : ℕ) * n₁, hk⟩ = if j = i then β⁻¹ else 0 := by
  simp only [insertPostWeight1, of_apply, Finset.sum_apply, Pi.single_apply]
  by_cases hji : j = i
  · subst hji
    have heq_iff : ∀ l' : Fin B, ((⟨(j : ℕ) + (l : ℕ) * n₁, hk⟩ : Fin (B * n₁)) =
        ⟨(j : ℕ) + (l' : ℕ) * n₁, add_mul_lt_mul_post_of_fin j l'⟩) ↔ l' = l := fun l' ↦
      ⟨fun heq ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt j.isLt) (by
        have hv := Fin.mk.inj heq; omega)), by rintro rfl; rfl⟩
    simp [heq_iff]
  · have hterm : ∀ l' : Fin B, (if (⟨(j : ℕ) + (l : ℕ) * n₁, hk⟩ : Fin (B * n₁)) =
        ⟨(i : ℕ) + (l' : ℕ) * n₁, add_mul_lt_mul_post_of_fin i l'⟩ then (1 : ℝ) else 0) = 0 :=
      fun l' ↦ by
        split_ifs with heq
        · have hmod_eq := congrArg (· % n₁) (Fin.mk.inj heq)
          rw [add_mul_mod_post_eq_of_fin j l, add_mul_mod_post_eq_of_fin i l'] at hmod_eq
          exact absurd (Fin.ext hmod_eq) hji
        · rfl
    simp only [hterm, Finset.sum_const_zero, mul_zero, hji, ↓reduceIte]

/-- Diagonal entry formula `insertPostWeight1 n₁ B β i ⟨i + l * n₁, _⟩ = β⁻¹`. -/
theorem insertPostWeight1_apply_self (n₁ B : ℕ) (β : ℝ) (i : Fin n₁) (l : Fin B)
    (hk : (i : ℕ) + (l : ℕ) * n₁ < B * n₁ := add_mul_lt_mul_post_of_fin i l) :
    insertPostWeight1 n₁ B β i ⟨(i : ℕ) + (l : ℕ) * n₁, hk⟩ = β⁻¹ := by simp

/-- Post-inserting a new hidden layer of width `B * n₁` with activation `σ₀` summing the identity
(`SumsIdentityWith σ₀ I B μ`), scaling `β > 0`, and zero outer bias reproduces `layerOp σ W b x`
for every `x ∈ insertPostDomain W b β I`. -/
theorem layerOp_eq_comp_insertPost {n₀ n₁ B : ℕ} {σ σ₀ : ℝ → ℝ} {I : Set ℝ} {μ β : ℝ}
    (hβ : 0 < β) (hσ₀ : SumsIdentityWith σ₀ I B μ)
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ)
    {x : Fin n₀ → ℝ} (hx : x ∈ insertPostDomain W b β I) :
    layerOp σ W b x =
      (layerOp σ (insertPostWeight1 n₁ B β) 0 ∘
        layerOp σ₀ (insertPostWeight0 B β W) (insertPostBias0 B β μ b)) x := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  funext i; simp only [Function.comp_apply, layerOp_apply, Pi.zero_apply, add_zero]; congr 1
  simp only [mulVec]; rw [insertPostWeight1_row, smul_dotProduct, sum_dotProduct, smul_eq_mul]
  have hsum_id := hσ₀.eq_sum (hx i)
  calc
    (W *ᵥ x) i + b i = β⁻¹ * (β * ((W *ᵥ x) i + b i)) := by field_simp
    _ = β⁻¹ * ∑ l : Fin B, σ₀ (β * ((W *ᵥ x) i + b i) + μ - (l : ℕ)) := by rw [← hsum_id]
    _ = β⁻¹ * ∑ l : Fin B,
          (Pi.single ⟨(i : ℕ) + (l : ℕ) * n₁, add_mul_lt_mul_post_of_fin i l⟩ (1 : ℝ)) ⬝ᵥ
            layerOp σ₀ (insertPostWeight0 B β W) (insertPostBias0 B β μ b) x := by
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hdot : (Pi.single ⟨(i : ℕ) + (l : ℕ) * n₁, add_mul_lt_mul_post_of_fin i l⟩ (1 : ℝ)) ⬝ᵥ
          layerOp σ₀ (insertPostWeight0 B β W) (insertPostBias0 B β μ b) x =
          layerOp σ₀ (insertPostWeight0 B β W) (insertPostBias0 B β μ b) x
            ⟨(i : ℕ) + (l : ℕ) * n₁, add_mul_lt_mul_post_of_fin i l⟩ := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot, layerOp_apply, insertPostBias0_apply]
      have hrow : ((insertPostWeight0 B β W *ᵥ x)
          ⟨(i : ℕ) + (l : ℕ) * n₁, add_mul_lt_mul_post_of_fin i l⟩) = β * (W *ᵥ x) i := by
        simp only [mulVec, dotProduct, insertPostWeight0_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrow]; congr 1; ring

/-- `Set.EqOn` form of `layerOp_eq_comp_insertPost` on `insertPostDomain W b β I`. -/
theorem eqOn_layerOp_comp_insertPost {n₀ n₁ B : ℕ} {σ σ₀ : ℝ → ℝ} {I : Set ℝ} {μ β : ℝ}
    (hβ : 0 < β) (hσ₀ : SumsIdentityWith σ₀ I B μ)
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ) :
    Set.EqOn (layerOp σ W b)
      (layerOp σ (insertPostWeight1 n₁ B β) 0 ∘
        layerOp σ₀ (insertPostWeight0 B β W) (insertPostBias0 B β μ b))
      (insertPostDomain W b β I) :=
  fun _ hx ↦ layerOp_eq_comp_insertPost hβ hσ₀ W b hx

private lemma isOpen_insertPostDomain_Ioo {n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (β δ : ℝ) : IsOpen (insertPostDomain W b β (Set.Ioo (-δ) δ)) := by
  have hcont : Continuous (fun x : Fin n₀ → ℝ ↦ fun i : Fin n₁ ↦ (W *ᵥ x) i + b i) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun x : Fin n₀ → ℝ ↦ (∑ j : Fin n₀, W i j * x j) + b i; fun_prop
  exact (isOpen_insertPreDomain_Ioo n₁ β δ).preimage hcont

/-- When `(-δ, δ) ⊆ I` with `0 < δ` and the pre-activation magnitudes
`S = {|(W *ᵥ y) i + b i| | y ∈ D, i}` of a dataset `D ⊆ ℝ^{n₀}` are bounded above with
`0 < sSup S`, setting `β = δ / (2 * sSup S)` yields `0 < β` and an open neighborhood `U` of `D`
contained in `insertPostDomain W b β I`. -/
theorem exists_isOpen_subset_insertPostDomain {n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) {I : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I)
    (D : Set (Fin n₀ → ℝ))
    (hBdd : BddAbove {r : ℝ | ∃ y ∈ D, ∃ i : Fin n₁, r = |(W *ᵥ y) i + b i|})
    (hPos : 0 < sSup {r : ℝ | ∃ y ∈ D, ∃ i : Fin n₁, r = |(W *ᵥ y) i + b i|}) :
    let S := {r : ℝ | ∃ y ∈ D, ∃ i : Fin n₁, r = |(W *ᵥ y) i + b i|}
    let β := δ / (2 * sSup S)
    0 < β ∧ ∃ U : Set (Fin n₀ → ℝ), IsOpen U ∧ D ⊆ U ∧ U ⊆ insertPostDomain W b β I := by
  dsimp only
  set S : Set ℝ := {r : ℝ | ∃ y ∈ D, ∃ i : Fin n₁, r = |(W *ᵥ y) i + b i|}
  set β : ℝ := δ / (2 * sSup S)
  have hβ : 0 < β := div_pos hδ (by linarith)
  refine ⟨hβ, insertPostDomain W b β (Set.Ioo (-δ) δ),
    isOpen_insertPostDomain_Ioo W b β δ, fun x hx i ↦ ?_, fun _ hx i ↦ hI (hx i)⟩
  have hle : |(W *ᵥ x) i + b i| ≤ sSup S := le_csSup hBdd ⟨x, hx, i, rfl⟩
  apply abs_lt.mp; rw [abs_mul, abs_of_pos hβ]
  have hmul : β * |(W *ᵥ x) i + b i| ≤ β * sSup S := mul_le_mul_of_nonneg_left hle hβ.le
  have hhalf : β * sSup S = δ / 2 := by simp only [β]; field_simp
  linarith

/-- Corollary of `exists_isOpen_subset_insertPostDomain`: `D ⊆ insertPostDomain W b β I` for
`β = δ / (2 * sSup S)`. -/
theorem subset_insertPostDomain_of_sSup_pos {n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) {I : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I)
    (D : Set (Fin n₀ → ℝ))
    (hBdd : BddAbove {r : ℝ | ∃ y ∈ D, ∃ i : Fin n₁, r = |(W *ᵥ y) i + b i|})
    (hPos : 0 < sSup {r : ℝ | ∃ y ∈ D, ∃ i : Fin n₁, r = |(W *ᵥ y) i + b i|}) :
    D ⊆ insertPostDomain W b
      (δ / (2 * sSup {r : ℝ | ∃ y ∈ D, ∃ i : Fin n₁, r = |(W *ᵥ y) i + b i|})) I := by
  obtain ⟨_, U, _, hDU, hUI⟩ := exists_isOpen_subset_insertPostDomain W b hδ hI D hBdd hPos
  exact hDU.trans hUI

/-- Total finite-dataset scaling parameter for post-insertion: equals
`δ / (2 * ‖fun k ↦ W *ᵥ y k + b‖)` whenever the pre-activation sup-norm is positive, and falls back
to `δ` when all pre-activations vanish or the index set is empty. -/
noncomputable def chooseBetaPost {m_T n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (δ : ℝ) (y : Fin m_T → Fin n₀ → ℝ) : ℝ :=
  chooseBetaPre δ (fun k ↦ W *ᵥ y k + b)

theorem chooseBetaPost_def {m_T n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (δ : ℝ) (y : Fin m_T → Fin n₀ → ℝ) :
    chooseBetaPost W b δ y = chooseBetaPre δ (fun k ↦ W *ᵥ y k + b) := rfl

/-- `chooseBetaPost W b δ y` is strictly positive for every `δ > 0` and every finite dataset `y`. -/
theorem chooseBetaPost_pos {m_T n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) {δ : ℝ} (hδ : 0 < δ) (y : Fin m_T → Fin n₀ → ℝ) :
    0 < chooseBetaPost W b δ y := chooseBetaPre_pos hδ _

/-- Whenever `0 < ‖fun k ↦ W *ᵥ y k + b‖`, `chooseBetaPost W b δ y` equals
`δ / (2 * ‖fun k ↦ W *ᵥ y k + b‖)`. -/
theorem chooseBetaPost_eq_div_norm {m_T n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (δ : ℝ) {y : Fin m_T → Fin n₀ → ℝ} (hy : 0 < ‖fun k ↦ W *ᵥ y k + b‖) :
    chooseBetaPost W b δ y = δ / (2 * ‖fun k ↦ W *ᵥ y k + b‖) :=
  chooseBetaPre_eq_div_norm δ hy

/-- Whenever `0 < ‖fun k ↦ W *ᵥ y k + b‖`, `chooseBetaPost W b δ y` equals
`δ / (2 * sSup {|(W *ᵥ y k) i + b i| | k, i})`. -/
theorem chooseBetaPost_eq_div_sSup {m_T n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (δ : ℝ) {y : Fin m_T → Fin n₀ → ℝ} (hy : 0 < ‖fun k ↦ W *ᵥ y k + b‖) :
    chooseBetaPost W b δ y =
      δ / (2 * sSup {r : ℝ | ∃ k : Fin m_T, ∃ i : Fin n₁, r = |(W *ᵥ y k) i + b i|}) := by
  have hS : {r : ℝ | ∃ k : Fin m_T, ∃ i : Fin n₁, r = |(W *ᵥ y k + b) i|} =
      {r : ℝ | ∃ k : Fin m_T, ∃ i : Fin n₁, r = |(W *ᵥ y k) i + b i|} := by
    ext r; simp [Pi.add_apply]
  rw [chooseBetaPost_def, chooseBetaPre_eq_div_sSup δ hy, hS]

/-- Unconditional finite-dataset guarantee for `chooseBetaPost`: for every `δ > 0` with
`(-δ, δ) ⊆ I` and every `y : Fin m_T → Fin n₀ → ℝ`, there exists an open set `U` containing
`Set.range y` with `U ⊆ insertPostDomain W b (chooseBetaPost W b δ y) I`. -/
theorem exists_isOpen_range_subset_insertPostDomain {m_T n₀ n₁ : ℕ}
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ) {I : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I) (y : Fin m_T → Fin n₀ → ℝ) :
    ∃ U : Set (Fin n₀ → ℝ), IsOpen U ∧ Set.range y ⊆ U ∧
      U ⊆ insertPostDomain W b (chooseBetaPost W b δ y) I := by
  set β := chooseBetaPost W b δ y
  refine ⟨insertPostDomain W b β (Set.Ioo (-δ) δ),
    isOpen_insertPostDomain_Ioo W b β δ, ?_, fun x hx i ↦ hI (hx i)⟩
  rintro _ ⟨k, rfl⟩ i
  simpa [β, chooseBetaPost_def, Pi.add_apply] using
    chooseBetaPre_mem_insertPreDomain hδ Set.Subset.rfl (fun k ↦ W *ᵥ y k + b) k i

/-- Every point `y k` of a finite dataset lies in `insertPostDomain W b (chooseBetaPost W b δ y) I`
whenever `0 < δ` and `(-δ, δ) ⊆ I`. -/
theorem chooseBetaPost_mem_insertPostDomain {m_T n₀ n₁ : ℕ}
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ) {I : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I) (y : Fin m_T → Fin n₀ → ℝ) (k : Fin m_T) :
    y k ∈ insertPostDomain W b (chooseBetaPost W b δ y) I := by
  obtain ⟨U, _, hrange, hUI⟩ := exists_isOpen_range_subset_insertPostDomain W b hδ hI y
  exact hUI (hrange ⟨k, rfl⟩)

end InsertPost

end Papers.arxiv_2410_12625
