module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oisín M. Morrison, Federico Pichi, Jan S.
   Hesthaven, "GFN: A graph feedforward network for resolution-invariant reduced operator
   learning in multifidelity applications", arXiv:2406.03569, https://arxiv.org/abs/2406.03569.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2406_03569.Autoencoder

/-!
# Super- and Sub-Resolution Error Bounds and Loss Properties for GFN-ROM

This module proves the pointwise super- and sub-resolution error bounds for the GFN-ROM decoder,
mapper, and autoencoder, together with basic nonnegativity, vanishing, and pointwise-to-MSE
properties of the GFN-ROM loss functionals from Morrison, Pichi, and Hesthaven
(`arXiv:2406.03569`, Section 5 and Appendices A.6–A.8). All results are proved under standard
Lean axioms without assuming uniqueness of nearest neighbours.

## Main declarations

- `Papers.arxiv_2406_03569.gfnDecodeLast_eq_mean`,
  `Papers.arxiv_2406_03569.gfnDecode_eq_mean`,
  `Papers.arxiv_2406_03569.gfn_rom_error_bound_single`,
  `Papers.arxiv_2406_03569.gfn_rom_error_bound`: mean-representation identities and
  weight-independent super- and sub-resolution error bounds for the GFN-ROM decoder.
- `Papers.arxiv_2406_03569.gfnEncWeight_mulVec_sub_eq`,
  `Papers.arxiv_2406_03569.gfnEncode0_diff_le_sum_abs`,
  `Papers.arxiv_2406_03569.gfnEncode0_diff_le_norm`,
  `Papers.arxiv_2406_03569.hiddenStack_diff_le_absWeightMul`,
  `Papers.arxiv_2406_03569.hiddenStack_diff_le_norm`,
  `Papers.arxiv_2406_03569.gfn_mapper_error_bound_single`,
  `Papers.arxiv_2406_03569.gfn_mapper_error_bound_entrywise`,
  `Papers.arxiv_2406_03569.gfn_mapper_error_bound`: sum-exchange identity, Lipschitz stability
  through hidden layer stacks, and single- and multi-layer mapper error bounds.
- `Papers.arxiv_2406_03569.gfn_autoencoder_error_bound_single`,
  `Papers.arxiv_2406_03569.gfn_autoencoder_error_bound_entrywise`,
  `Papers.arxiv_2406_03569.gfn_autoencoder_error_bound`: single- and multi-layer autoencoder
  super- and sub-resolution error bounds.
- `Papers.arxiv_2406_03569.reconLoss_nonneg`, `Papers.arxiv_2406_03569.mapLoss_nonneg`,
  `Papers.arxiv_2406_03569.totalLoss_nonneg`, `Papers.arxiv_2406_03569.reconLoss_eq_zero_iff`,
  `Papers.arxiv_2406_03569.mapLoss_eq_zero_iff`,
  `Papers.arxiv_2406_03569.reconLoss_le_sq_of_pointwise`,
  `Papers.arxiv_2406_03569.mapLoss_le_sq_of_pointwise`: properties of the GFN-ROM training loss
  functionals.

## Source correspondence

From `main.tex` (`arXiv:2406.03569`):

- Section 5 (`\label{sec:GFN-ROM}`, lines 493–501): `reconLoss_nonneg`, `mapLoss_nonneg`,
  `totalLoss_nonneg`, `reconLoss_eq_zero_iff`, `mapLoss_eq_zero_iff`,
  `reconLoss_le_sq_of_pointwise`, `mapLoss_le_sq_of_pointwise`.
- Section 5.1.2 and Appendix A.6 (`\label{subsec:error_gfnrom}`, lines 517–527, 1135–1154):
  `gfnDecodeLast_eq_mean`, `gfnDecode_eq_mean`, `gfn_rom_error_bound_single`,
  `gfn_rom_error_bound`.
- Section 5.1.3 and Appendix A.7 (`\label{subsec:error_mapper}`, lines 529–538, 1156–1187):
  `gfnEncWeight_mulVec_sub_eq`, `gfnEncode0_diff_le_sum_abs`, `gfnEncode0_diff_le_norm`,
  `hiddenStack_diff_le_absWeightMul`, `hiddenStack_diff_le_norm`,
  `gfn_mapper_error_bound_single`, `gfn_mapper_error_bound_entrywise`, `gfn_mapper_error_bound`.
- Section 5.1.4 and Appendix A.8 (`\label{subsec:error_autoenc}`, lines 540–551, 1189–1239):
  `gfn_autoencoder_error_bound_single`, `gfn_autoencoder_error_bound_entrywise`,
  `gfn_autoencoder_error_bound`.

## Formalization Notes

The multi-layer uniform bounds `gfn_mapper_error_bound` and `gfn_autoencoder_error_bound` include
the hidden-layer weight-norm product from Appendices A.7 and A.8, which is omitted from the
summary formulas in Sections 5.1.3 and 5.1.4. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_03569

open NeuralNetwork
open scoped NNReal

/-! ### Private Algebraic Helpers -/

section Helpers

private lemma matLinftyNorm_eq_zero_of_zero_cols {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℝ) :
    matLinftyNorm A = 0 :=
  le_antisymm
    (matLinftyNorm_le_of_sum_abs_le A le_rfl fun _ ↦ by simp)
    (matLinftyNorm_nonneg A)

private lemma abs_mean_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) {B : ℝ}
    (hf : ∀ k ∈ s, |f k| ≤ B) :
    |(∑ k ∈ s, f k) / (s.card : ℝ)| ≤ B := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [abs_div, abs_of_pos hpos]
  calc |∑ k ∈ s, f k| / (s.card : ℝ)
      ≤ (∑ k ∈ s, |f k|) / (s.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs f s) hpos.le
    _ ≤ (∑ _k ∈ s, B) / (s.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hf) hpos.le
    _ = ((s.card : ℝ) * B) / (s.card : ℝ) := by simp
    _ = B := mul_div_cancel_left₀ B hpos.ne'

private lemma sub_mean_eq_mean_sub {α : Type*} {s : Finset α} (hs : s.Nonempty) (a : ℝ)
    (f : α → ℝ) :
    a - (∑ k ∈ s, f k) / (s.card : ℝ) = (∑ k ∈ s, (a - f k)) / (s.card : ℝ) := by
  have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ a hne]

private lemma delta_nonneg_of_hmesh {X : Type*} [MetricSpace X] {N_o N_n : ℕ} [NeZero N_n]
    {M_o : Mesh X N_o} {M_n : Mesh X N_n} {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (hN : 0 < N_o) : 0 ≤ δ := by
  let j₀ : Fin N_o := ⟨0, hN⟩
  obtain ⟨k_n, hk⟩ := eitherRightFinset_nonempty M_o M_n j₀
  exact le_trans (abs_nonneg _)
    (hmesh j₀ k_n ((mem_eitherRightFinset M_o M_n j₀ k_n).mp hk))

private lemma mse_eq_zero_iff {n : ℕ} (f g : Fin n → ℝ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, (f i - g i) ^ 2 = 0 ↔ f = g := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [funext_iff]
  · have hcoeff : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn)
    rw [mul_eq_zero, or_iff_right hcoeff,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp [funext_iff, sub_eq_zero]

private lemma mse_le_sq_of_pointwise {n : ℕ} (f g : Fin n → ℝ) {B : ℝ}
    (h : ∀ i : Fin n, |g i - f i| ≤ B) :
    (1 / (n : ℝ)) * ∑ i : Fin n, (f i - g i) ^ 2 ≤ B ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sq_nonneg]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ∑ i : Fin n, (f i - g i) ^ 2 ≤ (n : ℝ) * B ^ 2 := by
      calc ∑ i : Fin n, (f i - g i) ^ 2
          ≤ ∑ _i : Fin n, B ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs, abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        _ = (n : ℝ) * B ^ 2 := by simp
    calc (1 / (n : ℝ)) * ∑ i : Fin n, (f i - g i) ^ 2
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hpos.le)
      _ = B ^ 2 := by field_simp [hpos.ne']

end Helpers

/-! ### Super- and Sub-Resolution Error Bound for GFN-ROM -/

section DecoderBounds

variable {X : Type*} [MetricSpace X] {P : Type*} {N_o N_n L₁ L L_d : ℕ}

/-- The GFN-transformed final affine decoder layer at node `i_n` equals the arithmetic mean of
the reference decoder outputs over all nodes `k` in `M_o` linked to `i_n` by `EitherArrow`. -/
theorem gfnDecodeLast_eq_mean (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (dec : AffineLayer L_d N_o) (x : Fin L_d → ℝ) (i_n : Fin N_n) :
    gfnDecodeLast M_o M_n dec x i_n =
      (∑ k ∈ eitherLeftFinset M_o M_n i_n, gfnDecodeLast M_o M_o dec x k) /
        ((eitherLeftFinset M_o M_n i_n).card : ℝ) := by
  set S := eitherLeftFinset M_o M_n i_n
  rw [gfnDecodeLast_apply, gfnDecBias_apply]
  have hsum :
      ∑ j : Fin L_d, gfnDecWeight M_o M_n dec.weight i_n j * x j =
        (∑ k ∈ S, ∑ j : Fin L_d, dec.weight k j * x j) / (S.card : ℝ) := by
    calc ∑ j : Fin L_d, gfnDecWeight M_o M_n dec.weight i_n j * x j
        = ∑ j : Fin L_d, (∑ k ∈ S, dec.weight k j * x j) / (S.card : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [gfnDecWeight_apply, div_mul_eq_mul_div, Finset.sum_mul]
      _ = (∑ j : Fin L_d, ∑ k ∈ S, dec.weight k j * x j) / (S.card : ℝ) :=
          (Finset.sum_div ..).symm
      _ = (∑ k ∈ S, ∑ j : Fin L_d, dec.weight k j * x j) / (S.card : ℝ) := by rw [Finset.sum_comm]
  rw [hsum, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gfnDecodeLast_apply, gfnDecWeight_self, gfnDecBias_self]

/-- The multi-layer GFN decoder output at node `i_n` equals the arithmetic mean of the reference
decoder outputs over all nodes `k` in `M_o` linked to `i_n` by `EitherArrow`. -/
theorem gfnDecode_eq_mean (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (z : Fin L → ℝ) (i_n : Fin N_n) :
    gfnDecode M_o M_n ae σ z i_n =
      (∑ k ∈ eitherLeftFinset M_o M_n i_n, gfnDecode M_o M_o ae σ z k) /
        ((eitherLeftFinset M_o M_n i_n).card : ℝ) := by
  simp only [gfnDecode_def]
  exact gfnDecodeLast_eq_mean M_o M_n ae.decLast (ae.decHidden.eval σ z) i_n

/-- Super- and sub-resolution error bound for a single-layer GFN-ROM decoder: the pointwise error
on `M_n` is bounded by `τ + δ`, independent of weights and biases. -/
theorem gfn_rom_error_bound_single [NeZero N_o] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (dec : AffineLayer L N_o) (mapper : P → Fin L → ℝ) (μ : P)
    {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ τ : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (href : ∀ i_o, |u_o i_o - gfnDecodeLast M_o M_o dec (mapper μ) i_o| ≤ τ) :
    ∀ i_n : Fin N_n, |u_n i_n - gfnDecodeLast M_o M_n dec (mapper μ) i_n| ≤ τ + δ := by
  intro i_n
  have hne : (eitherLeftFinset M_o M_n i_n).Nonempty := eitherLeftFinset_nonempty M_o M_n i_n
  rw [gfnDecodeLast_eq_mean, sub_mean_eq_mean_sub hne]
  refine abs_mean_le hne _ fun k hk ↦ ?_
  have harrow : EitherArrow M_o M_n k i_n := (mem_eitherLeftFinset M_o M_n k i_n).mp hk
  calc |u_n i_n - gfnDecodeLast M_o M_o dec (mapper μ) k|
      = |(u_n i_n - u_o k) + (u_o k - gfnDecodeLast M_o M_o dec (mapper μ) k)| := by ring_nf
    _ ≤ |u_n i_n - u_o k| + |u_o k - gfnDecodeLast M_o M_o dec (mapper μ) k| := abs_add_le _ _
    _ = |u_o k - u_n i_n| + |u_o k - gfnDecodeLast M_o M_o dec (mapper μ) k| := by
        rw [abs_sub_comm]
    _ ≤ δ + τ := add_le_add (hmesh k i_n harrow) (href k)
    _ = τ + δ := add_comm δ τ

/-- Super- and sub-resolution error bound for a multi-layer GFN-ROM decoder: the pointwise error
on `M_n` is bounded by `τ + δ`, independent of weights, biases, and depth. -/
theorem gfn_rom_error_bound [NeZero N_o] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (mapper : P → Fin L → ℝ) (μ : P)
    {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ τ : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (href : ∀ i_o, |u_o i_o - gfnDecode M_o M_o ae σ (mapper μ) i_o| ≤ τ) :
    ∀ i_n : Fin N_n, |u_n i_n - gfnDecode M_o M_n ae σ (mapper μ) i_n| ≤ τ + δ := by
  simp only [gfnDecode_def] at href ⊢
  exact gfn_rom_error_bound_single M_o M_n ae.decLast
    (fun p ↦ ae.decHidden.eval σ (mapper p)) μ hmesh href

end DecoderBounds

/-! ### Hidden-Stack Stability and Mapper Error Bounds -/

section MapperBounds

variable {X : Type*} [MetricSpace X] {P : Type*} {N_o N_n L₁ L L_d : ℕ}

/-- Scalar multiplication commutes with entrywise absolute-weight propagation through a
`HiddenStack`. -/
theorem HiddenStack.absWeightMul_const_mul {m n : ℕ} (s : HiddenStack m n) (c : ℝ)
    (v : Fin m → ℝ) (i : Fin n) :
    s.absWeightMul (fun j ↦ c * v j) i = c * s.absWeightMul v i := by
  induction s with
  | nil => simp
  | cons head tail ih =>
    simp only [HiddenStack.absWeightMul_cons]
    have hfun : (fun r ↦ ∑ j, |head.weight r j| * (c * v j)) =
        fun r ↦ c * ∑ j, |head.weight r j| * v j := by
      ext r
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact ih _ i

/-- Entrywise absolute-weight propagation maps the zero vector to zero. -/
theorem HiddenStack.absWeightMul_zero {m n : ℕ} (s : HiddenStack m n) (i : Fin n) :
    s.absWeightMul (fun _ ↦ 0) i = 0 := by
  have h := s.absWeightMul_const_mul 0 (fun _ ↦ 0) i
  simpa using h

/-- Exact sum-exchange identity comparing the reference and GFN-transformed encoder
matrix-vector products. -/
theorem gfnEncWeight_mulVec_sub_eq [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_e : Matrix (Fin L₁) (Fin N_o) ℝ) (u_o : Fin N_o → ℝ) (u_n : Fin N_n → ℝ) (i : Fin L₁) :
    (∑ j_o : Fin N_o, W_e i j_o * u_o j_o) -
        (∑ k_n : Fin N_n, gfnEncWeight M_o M_n W_e i k_n * u_n k_n) =
      ∑ j_o : Fin N_o,
        (W_e i j_o / ((eitherRightFinset M_o M_n j_o).card : ℝ)) *
          ∑ k_n ∈ eitherRightFinset M_o M_n j_o, (u_o j_o - u_n k_n) := by
  classical
  set f : Fin N_o → Fin N_n → ℝ := fun j_o k_n ↦
    (W_e i j_o / ((eitherRightFinset M_o M_n j_o).card : ℝ)) * u_n k_n
  have hswap :
      ∑ k_n : Fin N_n, gfnEncWeight M_o M_n W_e i k_n * u_n k_n =
        ∑ j_o : Fin N_o, ∑ k_n ∈ eitherRightFinset M_o M_n j_o, f j_o k_n := by
    calc ∑ k_n : Fin N_n, gfnEncWeight M_o M_n W_e i k_n * u_n k_n
        = ∑ k_n : Fin N_n, ∑ j_o : Fin N_o,
            if EitherArrow M_o M_n j_o k_n then f j_o k_n else 0 := by
          refine Finset.sum_congr rfl fun k_n _ ↦ ?_
          rw [gfnEncWeight_apply, Finset.sum_mul, ← Finset.sum_filter]
          congr 1; ext j_o; simp
      _ = ∑ j_o : Fin N_o, ∑ k_n : Fin N_n,
            if EitherArrow M_o M_n j_o k_n then f j_o k_n else 0 := Finset.sum_comm
      _ = ∑ j_o : Fin N_o, ∑ k_n ∈ eitherRightFinset M_o M_n j_o, f j_o k_n := by
          refine Finset.sum_congr rfl fun j_o _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext k_n; simp
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j_o _ ↦ ?_
  have hne : ((eitherRightFinset M_o M_n j_o).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_eitherRightFinset_pos M_o M_n j_o).ne'
  simp only [f]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
  congr 1
  field_simp [hne]

/-- Entrywise absolute-row-sum difference bound for the first GFN encoder layer. -/
theorem gfnEncode0_diff_le_sum_abs [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L₁) {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (i : Fin L₁) :
    |gfnEncode0 M_o M_o enc σ u_o i - gfnEncode0 M_o M_n enc σ u_n i| ≤
      δ * (C : ℝ) * ∑ j_o : Fin N_o, |enc.weight i j_o| := by
  set R := eitherRightFinset M_o M_n
  rw [gfnEncode0_apply, gfnEncode0_apply, gfnEncWeight_self]
  have hlip :
      |σ (∑ j_o : Fin N_o, enc.weight i j_o * u_o j_o + enc.bias i) -
          σ (∑ k_n : Fin N_n, gfnEncWeight M_o M_n enc.weight i k_n * u_n k_n + enc.bias i)| ≤
        (C : ℝ) *
          |∑ j_o : Fin N_o, (enc.weight i j_o / ((R j_o).card : ℝ)) *
            ∑ k_n ∈ R j_o, (u_o j_o - u_n k_n)| := by
    have h := hσ.dist_le_mul
      (∑ j_o : Fin N_o, enc.weight i j_o * u_o j_o + enc.bias i)
      (∑ k_n : Fin N_n, gfnEncWeight M_o M_n enc.weight i k_n * u_n k_n + enc.bias i)
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub,
      gfnEncWeight_mulVec_sub_eq M_o M_n enc.weight u_o u_n i] at h
    exact h
  have hinner :
      |∑ j_o : Fin N_o, (enc.weight i j_o / ((R j_o).card : ℝ)) *
          ∑ k_n ∈ R j_o, (u_o j_o - u_n k_n)| ≤
        δ * ∑ j_o : Fin N_o, |enc.weight i j_o| := by
    calc |∑ j_o : Fin N_o, (enc.weight i j_o / ((R j_o).card : ℝ)) *
            ∑ k_n ∈ R j_o, (u_o j_o - u_n k_n)|
        ≤ ∑ j_o : Fin N_o, |(enc.weight i j_o / ((R j_o).card : ℝ)) *
            ∑ k_n ∈ R j_o, (u_o j_o - u_n k_n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j_o : Fin N_o, δ * |enc.weight i j_o| := by
          refine Finset.sum_le_sum fun j_o _ ↦ ?_
          have hpos : (0 : ℝ) < ((R j_o).card : ℝ) :=
            Nat.cast_pos.mpr (card_eitherRightFinset_pos M_o M_n j_o)
          rw [abs_mul, abs_div, abs_of_pos hpos]
          have hterm : |∑ k_n ∈ R j_o, (u_o j_o - u_n k_n)| ≤ ((R j_o).card : ℝ) * δ := by
            calc |∑ k_n ∈ R j_o, (u_o j_o - u_n k_n)|
                ≤ ∑ k_n ∈ R j_o, |u_o j_o - u_n k_n| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k_n ∈ R j_o, δ := Finset.sum_le_sum fun k_n hk ↦
                  hmesh j_o k_n ((mem_eitherRightFinset M_o M_n j_o k_n).mp hk)
              _ = ((R j_o).card : ℝ) * δ := by simp
          calc (|enc.weight i j_o| / ((R j_o).card : ℝ)) * |∑ k_n ∈ R j_o, (u_o j_o - u_n k_n)|
              ≤ (|enc.weight i j_o| / ((R j_o).card : ℝ)) * (((R j_o).card : ℝ) * δ) :=
                mul_le_mul_of_nonneg_left hterm (div_nonneg (abs_nonneg _) hpos.le)
            _ = δ * |enc.weight i j_o| := by field_simp [hpos.ne']
      _ = δ * ∑ j_o : Fin N_o, |enc.weight i j_o| := (Finset.mul_sum ..).symm
  calc _ ≤ (C : ℝ) * (δ * ∑ j_o : Fin N_o, |enc.weight i j_o|) :=
        le_trans hlip (mul_le_mul_of_nonneg_left hinner (NNReal.coe_nonneg C))
    _ = δ * (C : ℝ) * ∑ j_o : Fin N_o, |enc.weight i j_o| := by ring

/-- Uniform matrix $\ell^\infty$-norm difference bound for the first GFN encoder layer. -/
theorem gfnEncode0_diff_le_norm [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L₁) {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (i : Fin L₁) :
    |gfnEncode0 M_o M_o enc σ u_o i - gfnEncode0 M_o M_n enc σ u_n i| ≤
      δ * (C : ℝ) * matLinftyNorm enc.weight := by
  have hsum := gfnEncode0_diff_le_sum_abs M_o M_n enc hσ hmesh i
  rcases eq_or_ne N_o 0 with rfl | hN
  · have hnorm : matLinftyNorm enc.weight = 0 := matLinftyNorm_eq_zero_of_zero_cols enc.weight
    simpa [hnorm] using hsum
  · have hδ : 0 ≤ δ := delta_nonneg_of_hmesh hmesh (Nat.pos_of_ne_zero hN)
    exact le_trans hsum
      (mul_le_mul_of_nonneg_left (sum_abs_le_matLinftyNorm enc.weight i)
        (mul_nonneg hδ (NNReal.coe_nonneg C)))

/-- Entrywise Lipschitz error propagation through a `HiddenStack` with activation `σ`. -/
theorem hiddenStack_diff_le_absWeightMul {m n : ℕ} (s : HiddenStack m n)
    {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    {x y v : Fin m → ℝ} (hv : ∀ j : Fin m, |x j - y j| ≤ v j) :
    ∀ i : Fin n, |s.eval σ x i - s.eval σ y i| ≤ (C : ℝ) ^ s.depth * s.absWeightMul v i := by
  induction s with
  | nil =>
    intro i
    simpa using hv i
  | cons head tail ih =>
    intro i
    simp only [HiddenStack.eval_cons, HiddenStack.depth_cons, HiddenStack.absWeightMul_cons]
    have hstep : ∀ r,
        |multidimAct σ (head.eval x) r - multidimAct σ (head.eval y) r| ≤
          (C : ℝ) * ∑ j, |head.weight r j| * v j := by
      intro r
      rw [multidimAct_apply, multidimAct_apply]
      have hlip :
          |σ (head.eval x r) - σ (head.eval y r)| ≤
            (C : ℝ) * |head.eval x r - head.eval y r| := by
        simpa only [Real.dist_eq] using hσ.dist_le_mul (head.eval x r) (head.eval y r)
      have haff : |head.eval x r - head.eval y r| ≤ ∑ j, |head.weight r j| * v j := by
        rw [AffineLayer.eval_apply, AffineLayer.eval_apply, add_sub_add_right_eq_sub]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_sub_distrib]
        calc |∑ j, (head.weight r j * x j - head.weight r j * y j)|
            ≤ ∑ j, |head.weight r j * x j - head.weight r j * y j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |head.weight r j| * |x j - y j| :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, abs_mul]
          _ ≤ ∑ j, |head.weight r j| * v j :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      exact le_trans hlip (mul_le_mul_of_nonneg_left haff (NNReal.coe_nonneg C))
    have hrec := ih hstep i
    rw [HiddenStack.absWeightMul_const_mul] at hrec
    calc _ ≤ (C : ℝ) ^ tail.depth * ((C : ℝ) * tail.absWeightMul _ i) := hrec
      _ = (C : ℝ) ^ (tail.depth + 1) * tail.absWeightMul _ i := by rw [pow_succ]; ring

/-- Uniform matrix-norm Lipschitz error propagation through a `HiddenStack`. -/
theorem hiddenStack_diff_le_norm {m n : ℕ} (s : HiddenStack m n)
    {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    {x y : Fin m → ℝ} {M : ℝ} (hxy : ∀ j : Fin m, |x j - y j| ≤ M) :
    ∀ i : Fin n, |s.eval σ x i - s.eval σ y i| ≤ (C : ℝ) ^ s.depth * s.weightNormProd * M := by
  intro i
  rcases eq_or_ne m 0 with rfl | hm
  · have hxy' : x = y := funext fun j ↦ j.elim0
    subst hxy'
    cases s with
    | nil => exact i.elim0
    | cons head tail =>
      have hnorm : matLinftyNorm head.weight = 0 := matLinftyNorm_eq_zero_of_zero_cols head.weight
      simp [hnorm]
  · have hM : 0 ≤ M := le_trans (abs_nonneg _) (hxy ⟨0, Nat.pos_of_ne_zero hm⟩)
    have h1 := hiddenStack_diff_le_absWeightMul s hσ hxy i
    have h2 := HiddenStack.absWeightMul_le_weightNormProd s hM (fun _ ↦ ⟨hM, le_rfl⟩) i
    calc |s.eval σ x i - s.eval σ y i|
        ≤ (C : ℝ) ^ s.depth * s.absWeightMul (fun _ ↦ M) i := h1
      _ ≤ (C : ℝ) ^ s.depth * (s.weightNormProd * M) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (NNReal.coe_nonneg C) _)
      _ = (C : ℝ) ^ s.depth * s.weightNormProd * M := (mul_assoc ..).symm

/-- Entrywise difference bound between reference and GFN-transformed multi-layer encoders. -/
theorem gfnEncode_diff_le_absWeightMul [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ) :
    ∀ i : Fin L,
      |gfnEncode M_o M_o ae σ u_o i - gfnEncode M_o M_n ae σ u_n i| ≤
        δ * (C : ℝ) ^ (ae.encDepth + 1) *
          ae.encHidden.absWeightMul
            (fun l₁ ↦ ∑ j_o : Fin N_o, |ae.encFirst.weight l₁ j_o|) i := by
  intro i
  rw [gfnEncode_def, gfnEncode_def, GFNAutoencoder.encDepth_def]
  have h1 := hiddenStack_diff_le_absWeightMul ae.encHidden hσ
    (gfnEncode0_diff_le_sum_abs M_o M_n ae.encFirst hσ hmesh) i
  rw [HiddenStack.absWeightMul_const_mul] at h1
  calc _ ≤ (C : ℝ) ^ ae.encHidden.depth * ((δ * (C : ℝ)) *
            ae.encHidden.absWeightMul (fun l₁ ↦ ∑ j_o, |ae.encFirst.weight l₁ j_o|) i) := h1
    _ = δ * (C : ℝ) ^ (ae.encHidden.depth + 1) *
          ae.encHidden.absWeightMul (fun l₁ ↦ ∑ j_o, |ae.encFirst.weight l₁ j_o|) i := by
        rw [pow_succ]; ring

/-- Super- and sub-resolution error bound for a single-layer GFN-ROM mapper. -/
theorem gfn_mapper_error_bound_single [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L) {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    (mapper : P → Fin L → ℝ) (μ : P) {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ α : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (hmap : ∀ i : Fin L, |mapper μ i - gfnEncode0 M_o M_o enc σ u_o i| ≤ α) :
    ∀ i : Fin L,
      |mapper μ i - gfnEncode0 M_o M_n enc σ u_n i| ≤
        α + δ * (C : ℝ) * matLinftyNorm enc.weight := by
  intro i
  calc |mapper μ i - gfnEncode0 M_o M_n enc σ u_n i|
      = |(mapper μ i - gfnEncode0 M_o M_o enc σ u_o i) +
          (gfnEncode0 M_o M_o enc σ u_o i - gfnEncode0 M_o M_n enc σ u_n i)| := by ring_nf
    _ ≤ |mapper μ i - gfnEncode0 M_o M_o enc σ u_o i| +
          |gfnEncode0 M_o M_o enc σ u_o i - gfnEncode0 M_o M_n enc σ u_n i| := abs_add_le _ _
    _ ≤ α + δ * (C : ℝ) * matLinftyNorm enc.weight :=
        add_le_add (hmap i) (gfnEncode0_diff_le_norm M_o M_n enc hσ hmesh i)

/-- Entrywise super- and sub-resolution error bound for a multi-layer GFN-ROM mapper. -/
theorem gfn_mapper_error_bound_entrywise [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    (mapper : P → Fin L → ℝ) (μ : P) {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ α : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (hmap : ∀ i : Fin L, |mapper μ i - gfnEncode M_o M_o ae σ u_o i| ≤ α) :
    ∀ i : Fin L,
      |mapper μ i - gfnEncode M_o M_n ae σ u_n i| ≤
        α + δ * (C : ℝ) ^ (ae.encDepth + 1) *
          ae.encHidden.absWeightMul
            (fun l₁ ↦ ∑ j_o : Fin N_o, |ae.encFirst.weight l₁ j_o|) i := by
  intro i
  calc |mapper μ i - gfnEncode M_o M_n ae σ u_n i|
      = |(mapper μ i - gfnEncode M_o M_o ae σ u_o i) +
          (gfnEncode M_o M_o ae σ u_o i - gfnEncode M_o M_n ae σ u_n i)| := by ring_nf
    _ ≤ |mapper μ i - gfnEncode M_o M_o ae σ u_o i| +
          |gfnEncode M_o M_o ae σ u_o i - gfnEncode M_o M_n ae σ u_n i| := abs_add_le _ _
    _ ≤ α + δ * (C : ℝ) ^ (ae.encDepth + 1) *
          ae.encHidden.absWeightMul (fun l₁ ↦ ∑ j_o : Fin N_o, |ae.encFirst.weight l₁ j_o|) i :=
        add_le_add (hmap i) (gfnEncode_diff_le_absWeightMul M_o M_n ae hσ hmesh i)

/-- Uniform matrix-norm super- and sub-resolution error bound for a multi-layer GFN-ROM mapper,
including the hidden-layer weight-norm product. -/
theorem gfn_mapper_error_bound [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    (mapper : P → Fin L → ℝ) (μ : P) {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ α : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (hmap : ∀ i : Fin L, |mapper μ i - gfnEncode M_o M_o ae σ u_o i| ≤ α) :
    ∀ i : Fin L,
      |mapper μ i - gfnEncode M_o M_n ae σ u_n i| ≤
        α + δ * (C : ℝ) ^ (ae.encDepth + 1) *
          matLinftyNorm ae.encFirst.weight * ae.encHidden.weightNormProd := by
  intro i
  have hentry := gfn_mapper_error_bound_entrywise M_o M_n ae hσ mapper μ hmesh hmap i
  rcases eq_or_ne N_o 0 with rfl | hN
  · have hnorm : matLinftyNorm ae.encFirst.weight = 0 :=
      matLinftyNorm_eq_zero_of_zero_cols ae.encFirst.weight
    have hzero := ae.encHidden.absWeightMul_zero i
    simpa [hnorm, hzero] using hentry
  · have hδ : 0 ≤ δ := delta_nonneg_of_hmesh hmesh (Nat.pos_of_ne_zero hN)
    have habs :
        ae.encHidden.absWeightMul (fun l₁ ↦ ∑ j_o : Fin N_o, |ae.encFirst.weight l₁ j_o|) i ≤
          ae.encHidden.weightNormProd * matLinftyNorm ae.encFirst.weight :=
      HiddenStack.absWeightMul_le_weightNormProd ae.encHidden
        (matLinftyNorm_nonneg ae.encFirst.weight)
        (fun l₁ ↦ ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
          sum_abs_le_matLinftyNorm ae.encFirst.weight l₁⟩) i
    have hcoeff : 0 ≤ δ * (C : ℝ) ^ (ae.encDepth + 1) :=
      mul_nonneg hδ (pow_nonneg (NNReal.coe_nonneg C) _)
    calc _ ≤ α + δ * (C : ℝ) ^ (ae.encDepth + 1) *
            (ae.encHidden.weightNormProd * matLinftyNorm ae.encFirst.weight) :=
          le_trans hentry (add_le_add le_rfl (mul_le_mul_of_nonneg_left habs hcoeff))
      _ = α + δ * (C : ℝ) ^ (ae.encDepth + 1) *
            matLinftyNorm ae.encFirst.weight * ae.encHidden.weightNormProd := by ring

end MapperBounds

/-! ### Super- and Sub-Resolution Error Bound for GFN-ROM Autoencoder -/

section AutoencoderBounds

variable {X : Type*} [MetricSpace X] {N_o N_n L₁ L L_d : ℕ}

/-- Entrywise super- and sub-resolution error bound for a multi-layer GFN-ROM autoencoder. -/
theorem gfn_autoencoder_error_bound_entrywise [NeZero N_o] [NeZero N_n]
    (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ β : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (hauto : ∀ i_o : Fin N_o, |u_o i_o - gfnAutoencode M_o M_o ae σ u_o i_o| ≤ β) :
    ∀ i_n : Fin N_n,
      |u_n i_n - gfnAutoencode M_o M_n ae σ u_n i_n| ≤
        β + δ + δ * (C : ℝ) ^ (ae.totalHiddenDepth + 1) *
          ((∑ k_o ∈ eitherLeftFinset M_o M_n i_n,
              ∑ j : Fin L_d, |ae.decLast.weight k_o j| *
                (ae.encHidden.append ae.decHidden).absWeightMul
                  (fun l₁ ↦ ∑ m_o : Fin N_o, |ae.encFirst.weight l₁ m_o|) j) /
            ((eitherLeftFinset M_o M_n i_n).card : ℝ)) := by
  intro i_n
  set S := eitherLeftFinset M_o M_n i_n
  have hne : S.Nonempty := eitherLeftFinset_nonempty M_o M_n i_n
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  set y_o := gfnAutoencode M_o M_o ae σ u_o
  set y_n := gfnAutoencode M_o M_n ae σ u_n
  set s := ae.encHidden.append ae.decHidden
  set w : Fin L₁ → ℝ := fun l₁ ↦ ∑ m_o : Fin N_o, |ae.encFirst.weight l₁ m_o|
  set K : ℝ := δ * (C : ℝ) ^ (ae.totalHiddenDepth + 1)
  have hsplit :
      |u_n i_n - y_n i_n| ≤
        |u_n i_n - (∑ k_o ∈ S, u_o k_o) / (S.card : ℝ)| +
          |(∑ k_o ∈ S, u_o k_o) / (S.card : ℝ) - (∑ k_o ∈ S, y_o k_o) / (S.card : ℝ)| +
          |(∑ k_o ∈ S, y_o k_o) / (S.card : ℝ) - y_n i_n| := by
    have heq :
        u_n i_n - y_n i_n =
          (u_n i_n - (∑ k_o ∈ S, u_o k_o) / (S.card : ℝ)) +
            ((∑ k_o ∈ S, u_o k_o) / (S.card : ℝ) - (∑ k_o ∈ S, y_o k_o) / (S.card : ℝ)) +
            ((∑ k_o ∈ S, y_o k_o) / (S.card : ℝ) - y_n i_n) := by ring
    rw [heq]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  have h1 : |u_n i_n - (∑ k_o ∈ S, u_o k_o) / (S.card : ℝ)| ≤ δ := by
    rw [sub_mean_eq_mean_sub hne]
    refine abs_mean_le hne _ fun k_o hk ↦ ?_
    rw [abs_sub_comm]
    exact hmesh k_o i_n ((mem_eitherLeftFinset M_o M_n k_o i_n).mp hk)
  have h2 : |(∑ k_o ∈ S, u_o k_o) / (S.card : ℝ) - (∑ k_o ∈ S, y_o k_o) / (S.card : ℝ)| ≤ β := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    exact abs_mean_le hne _ fun k_o _ ↦ hauto k_o
  set z_o := s.eval σ (gfnEncode0 M_o M_o ae.encFirst σ u_o)
  set z_n := s.eval σ (gfnEncode0 M_o M_n ae.encFirst σ u_n)
  have hz_diff : ∀ j : Fin L_d, |z_o j - z_n j| ≤ K * s.absWeightMul w j := by
    intro j
    have hstack := hiddenStack_diff_le_absWeightMul s hσ
      (gfnEncode0_diff_le_sum_abs M_o M_n ae.encFirst hσ hmesh) j
    rw [HiddenStack.absWeightMul_const_mul, HiddenStack.depth_append,
      ← GFNAutoencoder.totalHiddenDepth_def] at hstack
    calc |z_o j - z_n j|
        ≤ (C : ℝ) ^ ae.totalHiddenDepth * ((δ * (C : ℝ)) * s.absWeightMul w j) := hstack
      _ = K * s.absWeightMul w j := by simp only [K, pow_succ]; ring
  have hy_o : ∀ k_o : Fin N_o, y_o k_o = gfnDecodeLast M_o M_o ae.decLast z_o k_o := fun k_o ↦ by
    simp only [y_o, z_o, s, gfnAutoencode_def, gfnDecode_def, gfnEncode_def,
      HiddenStack.eval_append]
  have hy_n : y_n i_n = (∑ k_o ∈ S, gfnDecodeLast M_o M_o ae.decLast z_n k_o) / (S.card : ℝ) := by
    have hzn : ae.decHidden.eval σ (gfnEncode M_o M_n ae σ u_n) = z_n := by
      simp only [z_n, s, gfnEncode_def, HiddenStack.eval_append]
    rw [show y_n i_n = gfnDecodeLast M_o M_n ae.decLast z_n i_n by
      simp only [y_n, gfnAutoencode_def, gfnDecode_def, hzn]]
    exact gfnDecodeLast_eq_mean M_o M_n ae.decLast z_n i_n
  have h3 :
      |(∑ k_o ∈ S, y_o k_o) / (S.card : ℝ) - y_n i_n| ≤
        K * ((∑ k_o ∈ S, ∑ j : Fin L_d, |ae.decLast.weight k_o j| * s.absWeightMul w j) /
          (S.card : ℝ)) := by
    rw [hy_n, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos]
    have hdiff_sum :
        ∑ k_o ∈ S, (y_o k_o - gfnDecodeLast M_o M_o ae.decLast z_n k_o) =
          ∑ k_o ∈ S, ∑ j : Fin L_d, ae.decLast.weight k_o j * (z_o j - z_n j) := by
      refine Finset.sum_congr rfl fun k_o _ ↦ ?_
      rw [hy_o k_o, gfnDecodeLast_apply, gfnDecodeLast_apply, gfnDecWeight_self, gfnDecBias_self,
        add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff_sum]
    have hnum :
        |∑ k_o ∈ S, ∑ j : Fin L_d, ae.decLast.weight k_o j * (z_o j - z_n j)| ≤
          K * ∑ k_o ∈ S, ∑ j : Fin L_d, |ae.decLast.weight k_o j| * s.absWeightMul w j := by
      calc |∑ k_o ∈ S, ∑ j : Fin L_d, ae.decLast.weight k_o j * (z_o j - z_n j)|
          ≤ ∑ k_o ∈ S, |∑ j : Fin L_d, ae.decLast.weight k_o j * (z_o j - z_n j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k_o ∈ S, ∑ j : Fin L_d, |ae.decLast.weight k_o j| * |z_o j - z_n j| := by
            refine Finset.sum_le_sum fun k_o _ ↦ ?_
            exact le_trans (Finset.abs_sum_le_sum_abs _ _)
              (le_of_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _))
        _ ≤ ∑ k_o ∈ S, ∑ j : Fin L_d, |ae.decLast.weight k_o j| * (K * s.absWeightMul w j) :=
            Finset.sum_le_sum fun k_o _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hz_diff j) (abs_nonneg _)
        _ = K * ∑ k_o ∈ S, ∑ j : Fin L_d, |ae.decLast.weight k_o j| * s.absWeightMul w j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k_o _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum hpos.le
  have htot := add_le_add (add_le_add h1 h2) h3
  rw [add_comm δ β] at htot
  exact le_trans hsplit htot

/-- Uniform matrix-norm super- and sub-resolution error bound for a multi-layer GFN-ROM
autoencoder, including the hidden-layer weight-norm product. -/
theorem gfn_autoencoder_error_bound [NeZero N_o] [NeZero N_n]
    (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) {σ : ℝ → ℝ} {C : ℝ≥0} (hσ : LipschitzWith C σ)
    {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ β : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (hauto : ∀ i_o : Fin N_o, |u_o i_o - gfnAutoencode M_o M_o ae σ u_o i_o| ≤ β) :
    ∀ i_n : Fin N_n,
      |u_n i_n - gfnAutoencode M_o M_n ae σ u_n i_n| ≤
        β + δ + δ * (C : ℝ) ^ (ae.totalHiddenDepth + 1) *
          matLinftyNorm ae.decLast.weight * matLinftyNorm ae.encFirst.weight *
          (ae.encHidden.append ae.decHidden).weightNormProd := by
  intro i_n
  have hentry := gfn_autoencoder_error_bound_entrywise M_o M_n ae hσ hmesh hauto i_n
  set S := eitherLeftFinset M_o M_n i_n
  set s := ae.encHidden.append ae.decHidden
  set w : Fin L₁ → ℝ := fun l₁ ↦ ∑ m_o : Fin N_o, |ae.encFirst.weight l₁ m_o|
  set P_enc : ℝ := s.weightNormProd * matLinftyNorm ae.encFirst.weight
  set B : ℝ := matLinftyNorm ae.decLast.weight * P_enc
  have hpos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (card_eitherLeftFinset_pos M_o M_n i_n)
  have hcoeff : 0 ≤ δ * (C : ℝ) ^ (ae.totalHiddenDepth + 1) :=
    mul_nonneg (delta_nonneg_of_hmesh hmesh (NeZero.pos N_o))
      (pow_nonneg (NNReal.coe_nonneg C) _)
  have hmean :
      (∑ k_o ∈ S, ∑ j : Fin L_d, |ae.decLast.weight k_o j| * s.absWeightMul w j) /
        (S.card : ℝ) ≤ B := by
    have habs : ∀ j : Fin L_d, s.absWeightMul w j ≤ P_enc := fun j ↦
      HiddenStack.absWeightMul_le_weightNormProd s (matLinftyNorm_nonneg ae.encFirst.weight)
        (fun l₁ ↦ ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
          sum_abs_le_matLinftyNorm ae.encFirst.weight l₁⟩) j
    have hP : 0 ≤ P_enc := mul_nonneg s.weightNormProd_nonneg (matLinftyNorm_nonneg _)
    have hrow : ∀ k_o : Fin N_o,
        ∑ j : Fin L_d, |ae.decLast.weight k_o j| * s.absWeightMul w j ≤ B := fun k_o ↦ by
      calc ∑ j : Fin L_d, |ae.decLast.weight k_o j| * s.absWeightMul w j
          ≤ ∑ j : Fin L_d, |ae.decLast.weight k_o j| * P_enc :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (habs j) (abs_nonneg _)
        _ = (∑ j : Fin L_d, |ae.decLast.weight k_o j|) * P_enc := (Finset.sum_mul ..).symm
        _ ≤ B := mul_le_mul_of_nonneg_right (sum_abs_le_matLinftyNorm ae.decLast.weight k_o) hP
    calc (∑ k_o ∈ S, ∑ j : Fin L_d, |ae.decLast.weight k_o j| * s.absWeightMul w j) /
            (S.card : ℝ)
        ≤ (∑ _k_o ∈ S, B) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun k_o _ ↦ hrow k_o) hpos.le
      _ = ((S.card : ℝ) * B) / (S.card : ℝ) := by simp
      _ = B := mul_div_cancel_left₀ B hpos.ne'
  calc _ ≤ β + δ + δ * (C : ℝ) ^ (ae.totalHiddenDepth + 1) * B :=
        le_trans hentry (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmean hcoeff))
    _ = β + δ + δ * (C : ℝ) ^ (ae.totalHiddenDepth + 1) *
          matLinftyNorm ae.decLast.weight * matLinftyNorm ae.encFirst.weight *
          s.weightNormProd := by simp only [B, P_enc]; ring

/-- Super- and sub-resolution error bound for a single-layer GFN-ROM autoencoder. -/
theorem gfn_autoencoder_error_bound_single [NeZero N_o] [NeZero N_n]
    (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L) (dec : AffineLayer L N_o) {σ : ℝ → ℝ} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) {u_o : Fin N_o → ℝ} {u_n : Fin N_n → ℝ} {δ β : ℝ}
    (hmesh : ∀ i_o j_n, EitherArrow M_o M_n i_o j_n → |u_o i_o - u_n j_n| ≤ δ)
    (hauto : ∀ i_o : Fin N_o,
      |u_o i_o - gfnAutoencode M_o M_o (GFNAutoencoder.single enc dec) σ u_o i_o| ≤ β) :
    ∀ i_n : Fin N_n,
      |u_n i_n - gfnAutoencode M_o M_n (GFNAutoencoder.single enc dec) σ u_n i_n| ≤
        β + δ + δ * (C : ℝ) * matLinftyNorm dec.weight * matLinftyNorm enc.weight := by
  intro i_n
  have h := gfn_autoencoder_error_bound M_o M_n (GFNAutoencoder.single enc dec) hσ hmesh hauto i_n
  simpa [GFNAutoencoder.totalHiddenDepth_def] using h

end AutoencoderBounds

/-! ### GFN-ROM Loss Function Properties -/

section LossProperties

variable {X : Type*} [MetricSpace X] {P : Type*} {N_o N_n L₁ L L_d T : ℕ}

/-- The per-example reconstruction loss is nonnegative. -/
theorem reconLoss_nonneg (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) :
    0 ≤ reconLoss M_o M_n ae σ u := by
  rw [reconLoss_def]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The per-example mapper loss is nonnegative. -/
theorem mapLoss_nonneg (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ)
    (μ : P) (u : Fin N_n → ℝ) :
    0 ≤ mapLoss M_o M_n ae mapper σ μ u := by
  rw [mapLoss_def]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The overall weighted GFN-ROM training loss is nonnegative whenever `0 ≤ ω`. -/
theorem totalLoss_nonneg (M_o : Mesh X N_o) (N_t : Fin T → ℕ)
    (M_t : ∀ t : Fin T, Mesh X (N_t t)) (ae : GFNAutoencoder N_o L₁ L L_d)
    (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (μ_t : Fin T → P) (u_t : ∀ t : Fin T, Fin (N_t t) → ℝ) :
    0 ≤ totalLoss M_o N_t M_t ae mapper σ ω μ_t u_t := by
  rw [totalLoss_def]
  refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Finset.sum_nonneg fun t _ ↦ ?_)
  refine mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) ?_
  exact add_nonneg (reconLoss_nonneg M_o (M_t t) ae σ (u_t t))
    (mul_nonneg hω (mapLoss_nonneg M_o (M_t t) ae mapper σ (μ_t t) (u_t t)))

/-- The per-example reconstruction loss vanishes if and only if the GFN autoencoder reproduces
`u` exactly. -/
theorem reconLoss_eq_zero_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) :
    reconLoss M_o M_n ae σ u = 0 ↔ gfnAutoencode M_o M_n ae σ u = u := by
  rw [reconLoss_def]
  exact mse_eq_zero_iff (gfnAutoencode M_o M_n ae σ u) u

/-- The per-example mapper loss vanishes if and only if the GFN encoder matches `mapper μ`
exactly. -/
theorem mapLoss_eq_zero_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ)
    (μ : P) (u : Fin N_n → ℝ) :
    mapLoss M_o M_n ae mapper σ μ u = 0 ↔ gfnEncode M_o M_n ae σ u = mapper μ := by
  rw [mapLoss_def]
  exact mse_eq_zero_iff (gfnEncode M_o M_n ae σ u) (mapper μ)

/-- A uniform pointwise reconstruction error bound `B` implies the reconstruction MSE loss is at
most `B ^ 2`. -/
theorem reconLoss_le_sq_of_pointwise (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) {B : ℝ}
    (h : ∀ i : Fin N_n, |u i - gfnAutoencode M_o M_n ae σ u i| ≤ B) :
    reconLoss M_o M_n ae σ u ≤ B ^ 2 := by
  rw [reconLoss_def]
  exact mse_le_sq_of_pointwise (gfnAutoencode M_o M_n ae σ u) u h

/-- A uniform pointwise mapper error bound `B` implies the mapper MSE loss is at most `B ^ 2`. -/
theorem mapLoss_le_sq_of_pointwise (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ)
    (μ : P) (u : Fin N_n → ℝ) {B : ℝ}
    (h : ∀ i : Fin L, |mapper μ i - gfnEncode M_o M_n ae σ u i| ≤ B) :
    mapLoss M_o M_n ae mapper σ μ u ≤ B ^ 2 := by
  rw [mapLoss_def]
  exact mse_le_sq_of_pointwise (gfnEncode M_o M_n ae σ u) (mapper μ) h

end LossProperties

end Papers.arxiv_2406_03569
