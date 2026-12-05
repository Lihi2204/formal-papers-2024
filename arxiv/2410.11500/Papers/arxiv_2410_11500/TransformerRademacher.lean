module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "On Generalization Error
   Bounds for Transformers" ("On Generalisation Error Bounds for Transformers"),
   arXiv:2410.11500 (IT2026_Transformerv6.tex; metadata v1),
   https://arxiv.org/abs/2410.11500. Original paper copyright (c) 2026 Lan V. Truong,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11500.TalagrandContraction

/-!
# Rank-Dependent Rademacher Complexity Bounds for `[CLS]` Transformers

Formalization of Dudley chaining and the rank-dependent Rademacher complexity theorems of
Lan V. Truong, *"On Generalization Error Bounds for Transformers"* (`arXiv:2410.11500v1`,
`IT2026_Transformerv6.tex`), under standard Lean axioms:

1. **Discrete dyadic Dudley entropy sum (`lem_dudley`)**: bridges `paperEmpiricalRademacher`
   to the dyadic empirical $L_\infty$ covering-number sum from `PaperLib`.
2. **Main rank-dependent Rademacher complexity bounds (`thm_main`, `thm_main_worstCase`,
   `cor_18`, `cor_18b`)**: proves the $O(1/\sqrt{n})$ multiscale Dudley bound under general
   metric-entropy profiles and specializes it to subspace-constrained $(2,1)$ and matrix-rank
   $(2,1)$ query-key classes via `cor_18_covering_hyp` and `cor_18b_covering_hyp`.

## Main declarations

- `Papers.«arxiv-2410.11500».lem_dudley`
- `Papers.«arxiv-2410.11500».thm_main`
- `Papers.«arxiv-2410.11500».thm_main_worstCase`
- `Papers.«arxiv-2410.11500».cor_18_covering_hyp`
- `Papers.«arxiv-2410.11500».cor_18b_covering_hyp`
- `Papers.«arxiv-2410.11500».cor_18`
- `Papers.«arxiv-2410.11500».cor_18b`

## Source correspondence

- `IT2026_Transformerv6.tex`:
  - Section II-C & Section V-A (`lem:dudley`, lines 222–228 & 1426–1432): `lem_dudley`.
  - Section V-A (`thm:main`, `cor:18`, `cor:18b`, lines 1434–1579):
    `thm_main`, `thm_main_worstCase`, `cor_18_covering_hyp`, `cor_18b_covering_hyp`,
    `cor_18`, `cor_18b`.

## Formalization Notes

See `Papers/arxiv-2410.11500/README.md` (`## Formalization Notes`) for compiled-source
discrepancies documented with counterexamples and sharp repaired statements (`thm:main1`,
`lem:aux2`, `lem:aux2b`, `lem:small-epsilon-rank-entropyb`, and `thm:main` / `cor:18` /
`cor:18b`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_11500

/-! ### 1. Dudley Entropy Sum and Rank-Dependent `[CLS]` Transformer Rademacher Bounds -/

section TransformerRademacher

/-- **Discrete dyadic Dudley entropy sum bound**: for any class $\mathcal{F} \subseteq
(\alpha \to \mathbb{R})$ bounded by $c_x > 0$ on a sample $x : \mathrm{Fin}\, n \to \alpha$
($n > 0$) and any dyadic depth $m \ge 1$, the empirical Rademacher complexity is bounded by
$2 c_x / 2^{m+1}$ plus $(12 / \sqrt{n}) \sum_{j=1}^m (c_x / 2^j - c_x / 2^{j+1})
\sqrt{\log N_\infty(\mathcal{F}, c_x / 2^j, x)}$. -/
theorem lem_dudley {α : Type*} {n : ℕ} (hn : 0 < n) {c_x : ℝ} (hc : 0 < c_x)
    (ℱ : Set (α → ℝ)) (x : Fin n → α)
    (hbdd : ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ c_x) {m : ℕ} (hm : 1 ≤ m) :
    paperEmpiricalRademacher ℱ x ≤
      2 * (c_x / (2 : ℝ) ^ (m + 1)) +
        (12 / Real.sqrt (n : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
          (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
            Real.sqrt (Real.log
              (ProbabilityTheory.empSupCoveringNumber ℱ (c_x / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal) := by
  rw [paperEmpiricalRademacher_def]
  simpa only [Fintype.card_fin] using
    ProbabilityTheory.empiricalRademacherComplexity_le_dyadic_sum
      (by simpa only [Fintype.card_fin] using hn) hc ℱ x hbdd hm

private lemma signed_feature_log_covering_le {T d n : ℕ} (hd : 0 < d)
    {Bx : ℝ} (hBx : 0 < Bx)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ)) (h𝒲_ne : 𝒲_qk.Nonempty)
    (x_cls : Fin d → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (hX : ∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx)
    {ε : ℝ} (hε : 0 < ε)
    (hfin : empSupCoveringNumber
      {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
        ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
      (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) < ⊤) :
    Real.log (ProbabilityTheory.empSupCoveringNumber
      {f : Matrix (Fin T) (Fin d) ℝ → ℝ |
        ∃ (s : ℝ) (j : Fin d) (W_qk : Matrix (Fin d) (Fin d) ℝ),
          (s = 1 ∨ s = -1) ∧ W_qk ∈ 𝒲_qk ∧
          f = fun M ↦ s * (Mᵀ *ᵥ Finset.univ.softmax (M *ᵥ (W_qkᵀ *ᵥ x_cls))) j}
      ε X : ℝ≥0∞).toReal ≤
      Real.log (2 * (d : ℝ)) +
        Real.log (empSupCoveringNumber
          {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
            ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
          (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal := by
  classical
  let ℋ_qk : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    {f | ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
  let 𝒮 : Set (Matrix (Fin T) (Fin d) ℝ → ℝ) :=
    {f | ∃ (s : ℝ) (j : Fin d) (W_qk : Matrix (Fin d) (Fin d) ℝ),
      (s = 1 ∨ s = -1) ∧ W_qk ∈ 𝒲_qk ∧
      f = fun M ↦ s * (Mᵀ *ᵥ Finset.univ.softmax (M *ᵥ (W_qkᵀ *ᵥ x_cls))) j}
  let z : Fin 1 → (Fin d → ℝ) := fun _ ↦ x_cls
  let δ : ℝ := ε / (2 * Bx ^ 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨W_qk0, hW_qk0⟩ := h𝒲_ne
  have hℋ_pos : 0 < empSupCoveringNumber ℋ_qk δ z := by
    rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_pos_iff]
    exact ⟨linearMapOfMatrix W_qk0ᵀ, W_qk0, hW_qk0, rfl⟩
  have h𝒮_pos : 0 < ProbabilityTheory.empSupCoveringNumber 𝒮 ε X :=
    (ProbabilityTheory.empSupCoveringNumber_pos_iff 𝒮 ε X).mpr
      ⟨_, 1, ⟨0, hd⟩, W_qk0, Or.inl rfl, hW_qk0, rfl⟩
  let N_H : ℕ := (empSupCoveringNumber ℋ_qk δ z).toNat
  have hNH_coe : (N_H : ℕ∞) = empSupCoveringNumber ℋ_qk δ z := ENat.natCast_toNat hfin.ne
  have hNH_pos : 0 < N_H := by
    by_contra h0; have hz : N_H = 0 := by omega
    rw [hz, Nat.cast_zero] at hNH_coe; exact hℋ_pos.ne hNH_coe
  have hNH_real : (empSupCoveringNumber ℋ_qk δ z : ℝ≥0∞).toReal = (N_H : ℝ) := by
    rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_toReal_eq_toNat]
    simp only [N_H, empSupCoveringNumber_def]
  obtain ⟨C_H, hCH_card, hCH_net⟩ :=
    (ProbabilityTheory.empSupCoveringNumber_le_iff ℋ_qk δ z N_H).mp
      (by rw [← empSupCoveringNumber_def, hNH_coe])
  let signs : Finset ℝ := {1, -1}
  have hsigns_card : signs.card ≤ 2 := (Finset.card_insert_le 1 {-1}).trans (by simp)
  let C_S : Finset (Fin n → ℝ) :=
    (signs ×ˢ Finset.univ ×ˢ C_H).image
      (fun p i ↦ p.1 * ((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (p.2.2 0).ofLp)) p.2.1)
  have hCS_card : C_S.card ≤ 2 * d * N_H := by
    calc C_S.card ≤ (signs ×ˢ Finset.univ ×ˢ C_H).card := Finset.card_image_le
      _ = signs.card * (d * C_H.card) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 * (d * N_H) := Nat.mul_le_mul hsigns_card (Nat.mul_le_mul_left d hCH_card)
      _ = 2 * d * N_H := by ring
  have hX_rows : ∀ (i : Fin n) (t : Fin T), ∑ j : Fin d, |X i t j| ≤ Bx := fun i t ↦
    (row_sum_abs_le_rowL1LInfNorm (X i) t).trans (hX i)
  have hCS_net : ∀ f ∈ 𝒮, ∃ c ∈ C_S, ∀ i : Fin n, ‖f (X i) - c i‖ ≤ max ε 0 := by
    rintro _ ⟨s, j, W_qk, hs, hWqk, rfl⟩
    obtain ⟨c_H, hc_H, hc_dist⟩ := hCH_net (linearMapOfMatrix W_qkᵀ) ⟨W_qk, hWqk, rfl⟩
    have hs_mem : s ∈ signs := by
      rcases hs with rfl | rfl
      · exact Finset.mem_insert_self 1 _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine ⟨fun i ↦ s * ((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (c_H 0).ofLp)) j,
      Finset.mem_image.mpr ⟨(s, j, c_H),
        Finset.mem_product.mpr ⟨hs_mem, Finset.mem_product.mpr ⟨Finset.mem_univ j, hc_H⟩⟩, rfl⟩,
      fun i ↦ ?_⟩
    rw [Real.norm_eq_abs, max_eq_left hε.le]
    have hvec_dist : ‖WithLp.toLp 2 (W_qkᵀ *ᵥ x_cls - (c_H 0).ofLp)‖ ≤ δ := by
      have h0 := hc_dist 0; rw [max_eq_left hδ.le] at h0
      have heq : WithLp.toLp 2 (W_qkᵀ *ᵥ x_cls - (c_H 0).ofLp) =
          linearMapOfMatrix W_qkᵀ (z 0) - c_H 0 := by
        ext r; simp [z, linearMapOfMatrix_apply]
      rwa [heq]
    have hsm := abs_transpose_mulVec_softmax_sub_le (X i) hBx.le (hX_rows i)
      (W_qkᵀ *ᵥ x_cls) (c_H 0).ofLp j
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc |s * ((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (W_qkᵀ *ᵥ x_cls))) j -
            s * ((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (c_H 0).ofLp)) j|
        = |s| * |((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (W_qkᵀ *ᵥ x_cls))) j -
            ((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (c_H 0).ofLp)) j| := by rw [← mul_sub, abs_mul]
      _ = |((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (W_qkᵀ *ᵥ x_cls))) j -
            ((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (c_H 0).ofLp)) j| := by rw [hs_abs, one_mul]
      _ ≤ 2 * Bx ^ 2 * ‖WithLp.toLp 2 (W_qkᵀ *ᵥ x_cls - (c_H 0).ofLp)‖ := hsm
      _ ≤ 2 * Bx ^ 2 * δ := mul_le_mul_of_nonneg_left hvec_dist (by positivity)
      _ = ε := by dsimp only [δ]; field_simp [hBx.ne']
  have hcov_le : ProbabilityTheory.empSupCoveringNumber 𝒮 ε X ≤ ((2 * d * N_H : ℕ) : ℕ∞) :=
    (ProbabilityTheory.empSupCoveringNumber_le_of_net C_S hCS_net).trans
      (ENat.natCast_le_natCast.mpr hCS_card)
  let N_S : ℕ := (ProbabilityTheory.empSupCoveringNumber 𝒮 ε X).toNat
  have hNS_coe : (N_S : ℕ∞) = ProbabilityTheory.empSupCoveringNumber 𝒮 ε X :=
    ENat.natCast_toNat (hcov_le.trans_lt (ENat.natCast_lt_top _)).ne
  have hNS_pos : 0 < N_S := by
    by_contra h0; have hz : N_S = 0 := by omega
    rw [hz, Nat.cast_zero] at hNS_coe; exact h𝒮_pos.ne hNS_coe
  have hNS_le : N_S ≤ 2 * d * N_H := ENat.natCast_le_natCast.mp (hNS_coe.trans_le hcov_le)
  rw [ProbabilityTheory.empSupCoveringNumber_toReal_eq_toNat, hNH_real]
  calc Real.log (N_S : ℝ)
      ≤ Real.log ((2 * d * N_H : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hNS_pos) (Nat.cast_le.mpr hNS_le)
    _ = Real.log ((2 * (d : ℝ)) * (N_H : ℝ)) := by push_cast; ring_nf
    _ = Real.log (2 * (d : ℝ)) + Real.log (N_H : ℝ) :=
        Real.log_mul (by positivity) (Nat.cast_pos.mpr hNH_pos).ne'

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (f j - f (j + 1)) = f a - f (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hak), ih]; ring

private lemma sqrt_add_le_sqrt_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith [mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))]

/-- **Rank-dependent Rademacher complexity bound for single-layer single-head `[CLS]`
Transformers**: under a multiscale metric-entropy bound $\min\{a \log(b / \varepsilon^2),
q^2 / \varepsilon^2\}$ on the query-key class $\mathcal{H}_{qk}$ with small-scale regime
$\varepsilon \le \varepsilon_0 \le B_x / 2$, the empirical Rademacher complexity decays as
$O(1 / \sqrt{n})$ with explicit $\sqrt{\log(2 d)}$ coordinate-selection overhead. -/
theorem thm_main {T d k n : ℕ} (hT : 0 < T) (hd : 0 < d) (hn : 0 < n)
    {Bw BWc BWv L_σ Bx a b q ε₀ : ℝ}
    (hBw : 0 < Bw) (hBWc : 0 < BWc) (hBWv : 0 < BWv) (hL : 0 < L_σ) (hBx : 0 < Bx)
    (ha : 0 ≤ a) (hb : a = 0 ∨ Bx ^ 2 ≤ b) (hq : 0 ≤ q) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ Bx / 2)
    (σ : ℝ → ℝ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ)) (h𝒲_ne : 𝒲_qk.Nonempty)
    (x_cls : Fin d → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (hX : ∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx)
    (hfin : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
          ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) < ⊤)
    (hcov : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      Real.log (empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
          ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
        min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2))
    (hcut : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) :
    paperEmpiricalRademacher (singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls) X ≤
      (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
        (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
          Real.sqrt (a * Real.log 4) * ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
        q * Real.log (Bx / ε₀)) +
      12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ) := by
  let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
  let 𝒮 : Set (Matrix (Fin T) (Fin d) ℝ → ℝ) :=
    {f | ∃ (s : ℝ) (j : Fin d) (W_qk : Matrix (Fin d) (Fin d) ℝ),
      (s = 1 ∨ s = -1) ∧ W_qk ∈ 𝒲_qk ∧
      f = fun M ↦ s * (Mᵀ *ᵥ Finset.univ.softmax (M *ᵥ (W_qkᵀ *ᵥ x_cls))) j}
  have h𝒮_bdd : ∀ f ∈ 𝒮, ∀ i : Fin n, |f (X i)| ≤ Bx := by
    rintro _ ⟨s, j, W_qk, hs, _, rfl⟩ i
    have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    let p : Fin T → ℝ := Finset.univ.softmax ((X i) *ᵥ (W_qkᵀ *ᵥ x_cls))
    have hp_nn : ∀ t : Fin T, 0 ≤ p t := fun t ↦ Finset.softmax_nonneg _ _ t
    have hrow_i : ∀ t : Fin T, |(X i) t j| ≤ Bx := fun t ↦
      (abs_entry_le_rowL1LInfNorm (X i) t j).trans (hX i)
    have hcol : |((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (W_qkᵀ *ᵥ x_cls))) j| ≤ Bx := by
      change |((X i)ᵀ *ᵥ p) j| ≤ Bx
      calc |((X i)ᵀ *ᵥ p) j| = |∑ t : Fin T, (X i) t j * p t| := rfl
        _ ≤ ∑ t : Fin T, |(X i) t j| * p t :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ by
              rw [abs_mul, abs_of_nonneg (hp_nn t)])
        _ ≤ ∑ t : Fin T, Bx * p t :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hrow_i t) (hp_nn t)
        _ = Bx * ∑ t : Fin T, p t := (Finset.mul_sum _ _ _).symm
        _ = Bx := by rw [Finset.sum_softmax hne _, mul_one]
    rcases hs with rfl | rfl <;> simpa using hcol
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) := by
    refine Real.log_nonneg ?_; have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
  have hratio_ge1 : 1 ≤ Real.log (Bx / ε₀) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hε₀_pos).mpr (by linarith)))
  let m₀ : ℕ := Nat.ceil (Real.log (Bx / ε₀) / Real.log 2)
  have hm₀_ge1 : 1 ≤ m₀ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle := Nat.ceil_eq_zero.mp h0; linarith
  let eps : ℕ → ℝ := fun j ↦ Bx / (2 : ℝ) ^ j
  have heps_pos : ∀ j : ℕ, 0 < eps j := fun j ↦ by dsimp only [eps]; positivity
  have heps_sub_nn : ∀ j : ℕ, 0 ≤ eps j - eps (j + 1) := fun j ↦
    sub_nonneg.mpr (div_le_div_of_nonneg_left hBx.le (by positivity)
      (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.le_succ j)))
  have heps_le_half : ∀ j : ℕ, 1 ≤ j → eps j ≤ Bx / 2 := fun j hj ↦ by
    dsimp only [eps]
    exact div_le_div_of_nonneg_left hBx.le (by norm_num)
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
  have heps_m₀_le : eps m₀ ≤ ε₀ := by
    have hlog_le : Real.log (Bx / ε₀) ≤ Real.log ((2 : ℝ) ^ m₀) := by
      rw [Real.log_pow]; exact (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
    have hpow := (Real.log_le_log_iff (div_pos hBx hε₀_pos) (by positivity)).mp hlog_le
    dsimp only [eps]; rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ hε₀_pos).mp hpow
    linarith [show ε₀ * (2 : ℝ) ^ m₀ = (2 : ℝ) ^ m₀ * ε₀ by ring]
  have hm₀_sub_le : ((m₀ - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Bx / ε₀) := by
    have hlt : (m₀ : ℝ) < Real.log (Bx / ε₀) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_sub hm₀_ge1]; exact (le_div_iff₀ hlog2_pos).mp (by linarith)
  let TargetS : ℝ :=
    (12 / Real.sqrt (n : ℝ)) *
      (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
        Real.sqrt (a * Real.log 4) * ((m₀ : ℝ) + 1)) +
      q * Real.log (Bx / ε₀)) +
    6 * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
  have h𝒮_step : ∀ m : ℕ, m₀ ≤ m → paperEmpiricalRademacher 𝒮 X ≤ 2 * eps (m + 1) + TargetS := by
    intro m hm
    have hm1 : 1 ≤ m := hm₀_ge1.trans hm
    have hterm_le : ∀ j ∈ Finset.Icc 1 m,
        (eps j - eps (j + 1)) *
          Real.sqrt (Real.log
            (ProbabilityTheory.empSupCoveringNumber 𝒮 (eps j) X : ℝ≥0∞).toReal) ≤
        (eps j - eps (j + 1)) * Real.sqrt (Real.log (2 * (d : ℝ))) +
          (eps j - eps (j + 1)) *
            Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2)) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hcov_j := signed_feature_log_covering_le hd hBx 𝒲_qk h𝒲_ne x_cls X hX
        (heps_pos j) (hfin (eps j) (heps_pos j) (heps_le_half j hj1))
      have hmin_j := hcov (eps j) (heps_pos j) (heps_le_half j hj1)
      have hmin_nn : 0 ≤ min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2) := by
        refine le_min ?_ (by positivity)
        rcases hb with rfl | hbx
        · simp
        · have hlog_eps_nn : 0 ≤ Real.log (b / (eps j) ^ 2) :=
            Real.log_nonneg ((one_le_div (sq_pos_of_pos (heps_pos j))).mpr
              ((pow_le_pow_left₀ (heps_pos j).le
                ((heps_le_half j hj1).trans (by linarith)) 2).trans hbx))
          exact mul_nonneg ha hlog_eps_nn
      have hsqrt_j := (Real.sqrt_le_sqrt (hcov_j.trans (add_le_add_right hmin_j _))).trans
        (sqrt_add_le_sqrt_add_sqrt hlog2d_nn hmin_nn)
      exact (mul_le_mul_of_nonneg_left hsqrt_j (heps_sub_nn j)).trans_eq (by ring)
    have hsum_2d : ∑ j ∈ Finset.Icc 1 m,
          (eps j - eps (j + 1)) * Real.sqrt (Real.log (2 * (d : ℝ))) ≤
        (Bx / 2) * Real.sqrt (Real.log (2 * (d : ℝ))) := by
      rw [← Finset.sum_mul, sum_Icc_sub_succ eps hm1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have heps1 : eps 1 = Bx / 2 := by simp [eps]
      linarith [heps_pos (m + 1)]
    have hsplit_Icc : Finset.Icc 1 m = Finset.Icc 1 (m₀ - 1) ∪ Finset.Icc m₀ m := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_Icc : Disjoint (Finset.Icc 1 (m₀ - 1)) (Finset.Icc m₀ m) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
    have hsum_low : ∑ j ∈ Finset.Icc 1 (m₀ - 1),
        (eps j - eps (j + 1)) *
          Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2)) ≤
        q * Real.log (Bx / ε₀) := by
      have hterm_low : ∀ j ∈ Finset.Icc 1 (m₀ - 1),
          (eps j - eps (j + 1)) *
            Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2)) ≤
          q * Real.log 2 := fun j _ ↦ by
        have hmin_le : Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2)) ≤
            q / eps j :=
          (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
            (by rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_sq hq, Real.sqrt_sq (heps_pos j).le])
        have hwidth : (eps j - eps (j + 1)) * (q / eps j) = q * (1 / 2) := by
          dsimp only [eps]; have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
          rw [pow_succ]; field_simp [hBx.ne', h2j]; ring
        exact ((mul_le_mul_of_nonneg_left hmin_le (heps_sub_nn j)).trans_eq hwidth).trans
          (mul_le_mul_of_nonneg_left hlog2_ge_half hq)
      calc ∑ j ∈ Finset.Icc 1 (m₀ - 1),
            (eps j - eps (j + 1)) *
              Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2))
          ≤ ∑ _j ∈ Finset.Icc 1 (m₀ - 1), q * Real.log 2 := Finset.sum_le_sum hterm_low
        _ = q * (((m₀ - 1 : ℕ) : ℝ) * Real.log 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
        _ ≤ q * Real.log (Bx / ε₀) := mul_le_mul_of_nonneg_left hm₀_sub_le hq
    have hsum_high : ∑ j ∈ Finset.Icc m₀ m,
        (eps j - eps (j + 1)) *
          Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2)) ≤
        ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
          Real.sqrt (a * Real.log 4) * ((m₀ : ℝ) + 1)) := by
      have hterm_high : ∀ j ∈ Finset.Icc m₀ m,
          (eps j - eps (j + 1)) *
            Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2)) ≤
          (eps j - eps (j + 1)) * Real.sqrt (a * Real.log (b / Bx ^ 2)) +
            ((eps j - eps (j + 1)) * (j : ℝ)) * Real.sqrt (a * Real.log 4) := fun j hj ↦ by
        have hjm₀ : m₀ ≤ j := (Finset.mem_Icc.mp hj).1
        have heps_j_le_ε₀ : eps j ≤ ε₀ :=
          (div_le_div_of_nonneg_left hBx.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) hjm₀)).trans heps_m₀_le
        rw [min_eq_left (hcut (eps j) (heps_pos j) heps_j_le_ε₀)]
        have harg_eq : b / (eps j) ^ 2 = (b / Bx ^ 2) * (4 : ℝ) ^ j := by
          dsimp only [eps]; have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
          have h4_eq : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
          rw [h4_eq]; field_simp [hBx.ne', h2j]
        have hsqrt_j_le : Real.sqrt (j : ℝ) ≤ (j : ℝ) := by
          have hj_real : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (hm₀_ge1.trans hjm₀)
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        have hsqrt_decomp : Real.sqrt (a * Real.log (b / (eps j) ^ 2)) ≤
            Real.sqrt (a * Real.log (b / Bx ^ 2)) + (j : ℝ) * Real.sqrt (a * Real.log 4) := by
          rcases hb with rfl | hbx
          · simp
          · have hb_pos : 0 < b := (sq_pos_of_pos hBx).trans_le hbx
            have hlog_b_Bx_nn : 0 ≤ Real.log (b / Bx ^ 2) :=
              Real.log_nonneg ((one_le_div (sq_pos_of_pos hBx)).mpr hbx)
            have hlog_eq : a * Real.log (b / (eps j) ^ 2) =
                a * Real.log (b / Bx ^ 2) + (j : ℝ) * (a * Real.log 4) := by
              rw [harg_eq, Real.log_mul (div_ne_zero hb_pos.ne' (sq_pos_of_pos hBx).ne')
                (pow_ne_zero j (by norm_num)), Real.log_pow]; ring
            rw [hlog_eq]
            refine (sqrt_add_le_sqrt_add_sqrt (mul_nonneg ha hlog_b_Bx_nn)
              (mul_nonneg (Nat.cast_nonneg j)
                (mul_nonneg ha (Real.log_nonneg (by norm_num))))).trans ?_
            rw [Real.sqrt_mul (Nat.cast_nonneg j)]
            exact add_le_add_right (mul_le_mul_of_nonneg_right hsqrt_j_le (Real.sqrt_nonneg _)) _
        exact (mul_le_mul_of_nonneg_left hsqrt_decomp (heps_sub_nn j)).trans_eq (by ring)
      have hpart1 : ∑ j ∈ Finset.Icc m₀ m,
          (eps j - eps (j + 1)) * Real.sqrt (a * Real.log (b / Bx ^ 2)) ≤
          ε₀ * Real.sqrt (a * Real.log (b / Bx ^ 2)) := by
        rw [← Finset.sum_mul, sum_Icc_sub_succ eps hm]
        exact mul_le_mul_of_nonneg_right (by linarith [heps_pos (m + 1), heps_m₀_le])
          (Real.sqrt_nonneg _)
      have hpart2 : ∑ j ∈ Finset.Icc m₀ m, (eps j - eps (j + 1)) * (j : ℝ) ≤
          ε₀ * ((m₀ : ℝ) + 1) := by
        let g : ℕ → ℝ := fun j ↦ 2 * Bx * ((j + 1 : ℝ) / (2 : ℝ) ^ (j + 1))
        have hg_diff : ∀ j : ℕ, (eps j - eps (j + 1)) * (j : ℝ) = g j - g (j + 1) := fun j ↦ by
          dsimp only [eps, g]; have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
          rw [pow_add, pow_add]; norm_num; field_simp [h2j]; ring
        simp_rw [hg_diff]; rw [sum_Icc_sub_succ g hm]
        have hg_m_nn : 0 ≤ g (m + 1) := by dsimp only [g]; positivity
        have hg_m₀_eq : g m₀ = eps m₀ * ((m₀ : ℝ) + 1) := by
          dsimp only [g, eps]; have h2m₀ : (2 : ℝ) ^ m₀ ≠ 0 := by positivity
          rw [pow_succ]; field_simp [h2m₀]
        linarith [mul_le_mul_of_nonneg_right heps_m₀_le (by positivity : (0 : ℝ) ≤ (m₀ : ℝ) + 1)]
      calc ∑ j ∈ Finset.Icc m₀ m,
            (eps j - eps (j + 1)) *
              Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2))
          ≤ ∑ j ∈ Finset.Icc m₀ m,
              ((eps j - eps (j + 1)) * Real.sqrt (a * Real.log (b / Bx ^ 2)) +
                ((eps j - eps (j + 1)) * (j : ℝ)) * Real.sqrt (a * Real.log 4)) :=
            Finset.sum_le_sum hterm_high
        _ = (∑ j ∈ Finset.Icc m₀ m,
              (eps j - eps (j + 1)) * Real.sqrt (a * Real.log (b / Bx ^ 2))) +
              (∑ j ∈ Finset.Icc m₀ m, (eps j - eps (j + 1)) * (j : ℝ)) *
                Real.sqrt (a * Real.log 4) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ ε₀ * Real.sqrt (a * Real.log (b / Bx ^ 2)) +
              (ε₀ * ((m₀ : ℝ) + 1)) * Real.sqrt (a * Real.log 4) :=
            add_le_add hpart1 (mul_le_mul_of_nonneg_right hpart2 (Real.sqrt_nonneg _))
        _ = ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
              Real.sqrt (a * Real.log 4) * ((m₀ : ℝ) + 1)) := by ring
    have htotal_sum : ∑ j ∈ Finset.Icc 1 m,
        (eps j - eps (j + 1)) *
          Real.sqrt (Real.log
            (ProbabilityTheory.empSupCoveringNumber 𝒮 (eps j) X : ℝ≥0∞).toReal) ≤
        (Bx / 2) * Real.sqrt (Real.log (2 * (d : ℝ))) +
          (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
            Real.sqrt (a * Real.log 4) * ((m₀ : ℝ) + 1)) +
          q * Real.log (Bx / ε₀)) := by
      have h1 := (Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_add_distrib)
      have h2 : ∑ j ∈ Finset.Icc 1 m,
          (eps j - eps (j + 1)) *
            Real.sqrt (min (a * Real.log (b / (eps j) ^ 2)) (q ^ 2 / (eps j) ^ 2)) ≤
          q * Real.log (Bx / ε₀) +
            ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
              Real.sqrt (a * Real.log 4) * ((m₀ : ℝ) + 1)) := by
        rw [hsplit_Icc, Finset.sum_union hdisj_Icc]; exact add_le_add hsum_low hsum_high
      linarith
    have hdud := lem_dudley hn hBx 𝒮 X h𝒮_bdd hm1
    have hmul_sum :=
      mul_le_mul_of_nonneg_left htotal_sum (by positivity : 0 ≤ 12 / Real.sqrt (n : ℝ))
    calc paperEmpiricalRademacher 𝒮 X
        ≤ 2 * eps (m + 1) + (12 / Real.sqrt (n : ℝ)) *
            ∑ j ∈ Finset.Icc 1 m, (eps j - eps (j + 1)) *
              Real.sqrt (Real.log
                (ProbabilityTheory.empSupCoveringNumber 𝒮 (eps j) X : ℝ≥0∞).toReal) := hdud
      _ ≤ 2 * eps (m + 1) + (12 / Real.sqrt (n : ℝ)) *
            ((Bx / 2) * Real.sqrt (Real.log (2 * (d : ℝ))) +
              (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
                Real.sqrt (a * Real.log 4) * ((m₀ : ℝ) + 1)) +
              q * Real.log (Bx / ε₀))) := by linarith
      _ = 2 * eps (m + 1) + TargetS := by dsimp only [TargetS]; ring
  have htend : Tendsto (fun m : ℕ ↦ 2 * eps (m + 1) + TargetS) atTop (𝓝 TargetS) := by
    have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    rw [show (fun m : ℕ ↦ 2 * eps (m + 1) + TargetS) =
        fun m : ℕ ↦ (2 * Bx) * (1 / 2 : ℝ) ^ (m + 1) + TargetS from by
      ext m; dsimp only [eps]; rw [one_div, inv_pow]; ring]
    simpa using (hpow.const_mul (2 * Bx)).add tendsto_const_nhds
  have h𝒮_le : paperEmpiricalRademacher 𝒮 X ≤ TargetS :=
    ge_of_tendsto' (f := fun m : ℕ ↦ 2 * eps (m + 1) + TargetS) htend fun m ↦ by
      by_cases hm : m₀ ≤ m
      · exact h𝒮_step m hm
      · push Not at hm
        have hstep_m₀ := h𝒮_step m₀ le_rfl
        have heps_mono : eps (m₀ + 1) ≤ eps (m + 1) :=
          div_le_div_of_nonneg_left hBx.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        linarith
  calc paperEmpiricalRademacher ℱ X
      ≤ 2 * Bw * BWc * L_σ * BWv * paperEmpiricalRademacher 𝒮 X :=
        cls_transformer_rademacher_le_signed_feature hBw.le hBWc.le hBWv.le hL.le
          σ hσ hσ0 𝒲_qk x_cls X
    _ ≤ 2 * Bw * BWc * L_σ * BWv * TargetS := mul_le_mul_of_nonneg_left h𝒮_le (by positivity)
    _ = (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
          (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
            Real.sqrt (a * Real.log 4) *
              ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
          q * Real.log (Bx / ε₀)) +
        12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) /
          Real.sqrt (n : ℝ) := by
        dsimp only [TargetS]; ring

private lemma log_toReal_mono_of_pos_of_lt_top_aux {A B : ℕ∞} (hA : 0 < A) (hAB : A ≤ B)
    (hB : B < ⊤) :
    Real.log (A : ℝ≥0∞).toReal ≤ Real.log (B : ℝ≥0∞).toReal := by
  have hA_ne : A ≠ ⊤ := (hAB.trans_lt hB).ne
  have hA1 : (1 : ℝ) ≤ (A : ℝ≥0∞).toReal := by
    have h1 := ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hA_ne)
      (ENat.toENNReal_mono (Order.one_le_iff_pos.mpr hA))
    rwa [ENat.toENNReal_one, ENNReal.toReal_one] at h1
  have hAB_real : (A : ℝ≥0∞).toReal ≤ (B : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hB.ne) (ENat.toENNReal_mono hAB)
  exact Real.log_le_log (zero_lt_one.trans_le hA1) hAB_real

private lemma empSupCoveringNumber_const_le {d n : ℕ} (hn : 0 < n)
    (ℋ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) (δ : ℝ) (x_cls : Fin d → ℝ)
    (hlt : empSupCoveringNumber ℋ δ (fun _ : Fin n ↦ x_cls) < ⊤) :
    empSupCoveringNumber ℋ δ (fun _ : Fin 1 ↦ x_cls) ≤
      empSupCoveringNumber ℋ δ (fun _ : Fin n ↦ x_cls) := by
  classical
  let N : ℕ := (empSupCoveringNumber ℋ δ (fun _ : Fin n ↦ x_cls)).toNat
  have hN_coe : (N : ℕ∞) = empSupCoveringNumber ℋ δ (fun _ : Fin n ↦ x_cls) :=
    ENat.natCast_toNat hlt.ne
  rw [empSupCoveringNumber_def] at hN_coe
  obtain ⟨C, hC_card, hC_net⟩ :=
    (ProbabilityTheory.empSupCoveringNumber_le_iff ℋ δ (fun _ : Fin n ↦ x_cls) N).mp hN_coe.ge
  let i₀ : Fin n := ⟨0, hn⟩
  let C₁ : Finset (Fin 1 → EuclideanSpace ℝ (Fin d)) := C.image (fun c _ ↦ c i₀)
  rw [empSupCoveringNumber_def]
  refine (ProbabilityTheory.empSupCoveringNumber_le_of_net C₁ ?_).trans
    ((ENat.natCast_le_natCast.mpr (Finset.card_image_le.trans hC_card)).trans_eq ?_)
  · intro f hf
    obtain ⟨c, hcC, hfc⟩ := hC_net f hf
    exact ⟨fun _ ↦ c i₀, Finset.mem_image_of_mem _ hcC, fun _ ↦ hfc i₀⟩
  · rw [hN_coe, ← empSupCoveringNumber_def]

/-- **Worst-case $n$-sample metric-entropy form of `thm_main`**: specialization of `thm_main` to
worst-case $\ell_1$-ball empirical covering numbers `worstCaseEmpSupL1CoveringNumber` over all
samples of size $n$ when $\|x_{\mathrm{[CLS]}}\|_1 \le B_x$. -/
theorem thm_main_worstCase {T d k n : ℕ} (hT : 0 < T) (hd : 0 < d) (hn : 0 < n)
    {Bw BWc BWv L_σ Bx a b q ε₀ : ℝ}
    (hBw : 0 < Bw) (hBWc : 0 < BWc) (hBWv : 0 < BWv) (hL : 0 < L_σ) (hBx : 0 < Bx)
    (ha : 0 ≤ a) (hb : a = 0 ∨ Bx ^ 2 ≤ b) (hq : 0 ≤ q) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ Bx / 2)
    (σ : ℝ → ℝ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ)) (h𝒲_ne : 𝒲_qk.Nonempty)
    (x_cls : Fin d → ℝ) (hx_cls : vecL1Norm x_cls ≤ Bx)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (hX : ∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx)
    (hfin : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      worstCaseEmpSupL1CoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
          ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
        (ε / (2 * Bx ^ 2)) Bx n < ⊤)
    (hcov : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      Real.log (worstCaseEmpSupL1CoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
          ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
        (ε / (2 * Bx ^ 2)) Bx n : ℝ≥0∞).toReal ≤
        min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2))
    (hcut : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) :
    paperEmpiricalRademacher (singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls) X ≤
      (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
        (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
          Real.sqrt (a * Real.log 4) * ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
        q * Real.log (Bx / ε₀)) +
      12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) /
        Real.sqrt (n : ℝ) := by
  let ℋ_qk : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    {f | ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
  obtain ⟨W_qk0, hW0⟩ := h𝒲_ne
  have hℋ_ne : ℋ_qk.Nonempty := ⟨linearMapOfMatrix W_qk0ᵀ, W_qk0, hW0, rfl⟩
  have hle_wc : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      empSupCoveringNumber ℋ_qk (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) ≤
        worstCaseEmpSupL1CoveringNumber ℋ_qk (ε / (2 * Bx ^ 2)) Bx n := by
    intro ε hε hε_le
    have hcn_le : empSupCoveringNumber ℋ_qk (ε / (2 * Bx ^ 2)) (fun _ : Fin n ↦ x_cls) ≤
        worstCaseEmpSupL1CoveringNumber ℋ_qk (ε / (2 * Bx ^ 2)) Bx n := by
      rw [worstCaseEmpSupL1CoveringNumber_def]
      exact le_iSup₂ (f := fun (z : Fin n → (Fin d → ℝ)) (_ : ∀ i, vecL1Norm (z i) ≤ Bx) ↦
        empSupCoveringNumber ℋ_qk (ε / (2 * Bx ^ 2)) z)
        (fun _ ↦ x_cls) (fun _ ↦ hx_cls)
    exact (empSupCoveringNumber_const_le hn ℋ_qk _ x_cls
      (hcn_le.trans_lt (hfin ε hε hε_le))).trans hcn_le
  exact thm_main hT hd hn hBw hBWc hBWv hL hBx ha hb hq hε₀_pos hε₀_le σ hσ hσ0
    𝒲_qk ⟨W_qk0, hW0⟩ x_cls X hX
    (fun ε hε hε_le ↦ (hle_wc ε hε hε_le).trans_lt (hfin ε hε hε_le))
    (fun ε hε hε_le ↦ by
      have hpos : 0 < empSupCoveringNumber ℋ_qk (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) := by
        rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_pos_iff]
        exact hℋ_ne
      exact (log_toReal_mono_of_pos_of_lt_top_aux hpos (hle_wc ε hε hε_le)
        (hfin ε hε hε_le)).trans (hcov ε hε hε_le))
    hcut

private lemma log_toReal_le_of_le_nat_aux {A : ℕ∞} {M : ℕ} (hA : 0 < A) (hAM : A ≤ M)
    {R : ℝ} (hMR : Real.log (M : ℝ) ≤ R) :
    Real.log (A : ℝ≥0∞).toReal ≤ R := by
  let N : ℕ := A.toNat
  have hN_coe : (N : ℕ∞) = A := ENat.natCast_toNat (hAM.trans_lt (ENat.natCast_lt_top M)).ne
  have hN_pos : 0 < N := by
    by_contra h0; have hz : N = 0 := by omega
    rw [hz, Nat.cast_zero] at hN_coe; exact hA.ne hN_coe
  have hN_le : N ≤ M := ENat.natCast_le_natCast.mp (hN_coe.trans_le hAM)
  have hreal : (A : ℝ≥0∞).toReal = (N : ℝ) := by
    rw [← hN_coe, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rw [hreal]
  exact (Real.log_le_log (Nat.cast_pos.mpr hN_pos) (Nat.cast_le.mpr hN_le)).trans hMR

open scoped Matrix.Norms.L2Operator in
private lemma empSupCoveringNumber_transpose_finOne_le {d : ℕ}
    (S : Set (Matrix (Fin d) (Fin d) ℝ)) {Bx ε : ℝ} (hBx : 0 < Bx) (hε : 0 < ε)
    (x_cls : Fin d → ℝ) (hx : vecL1Norm x_cls ≤ Bx) :
    empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) | ∃ W ∈ S, f = linearMapOfMatrix Wᵀ}
        ε (fun _ : Fin 1 ↦ x_cls) ≤
      Metric.coveringNumber ⟨ε / Bx, by positivity⟩ S := by
  classical
  let δ_nn : ℝ≥0 := ⟨ε / Bx, by positivity⟩
  by_cases htop : Metric.coveringNumber δ_nn S = ⊤
  · change _ ≤ Metric.coveringNumber δ_nn S; rw [htop]; exact le_top
  · obtain ⟨C_mat, _, _, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber htop
    let ℋ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      {f | ∃ W ∈ S, f = linearMapOfMatrix Wᵀ}
    let x : Fin 1 → (Fin d → ℝ) := fun _ ↦ x_cls
    let Ψ : Matrix (Fin d) (Fin d) ℝ → (Fin 1 → EuclideanSpace ℝ (Fin d)) :=
      fun W i ↦ linearMapOfMatrix Wᵀ (x i)
    have himg_eq : (fun f i ↦ f (x i)) '' ℋ = Ψ '' S := by
      ext v; simp only [Set.mem_image, ℋ, Set.mem_ofPred_eq, Ψ]
      exact ⟨by rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩; exact ⟨W, hW, rfl⟩,
        by rintro ⟨W, hW, rfl⟩; exact ⟨linearMapOfMatrix Wᵀ, ⟨W, hW, rfl⟩, rfl⟩⟩
    have hcov_img : Metric.IsCover (Real.toNNReal ε) (Ψ '' S) (Ψ '' C_mat) := by
      rintro _ ⟨W, hWS, rfl⟩
      obtain ⟨W', hW'C, hd⟩ := hC_cov hWS
      refine ⟨Ψ W', Set.mem_image_of_mem Ψ hW'C, ?_⟩
      change edist (Ψ W) (Ψ W') ≤ (Real.toNNReal ε : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), Real.coe_toNNReal ε hε.le]
      have hW_dist : ‖W - W'‖ ≤ ε / Bx := by
        change edist W W' ≤ (δ_nn : ℝ≥0∞) at hd
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg δ_nn), dist_eq_norm] at hd
        exact hd
      have hT_dist : ‖(W - W')ᵀ‖ ≤ ε / Bx := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
        exact hW_dist
      refine (dist_pi_le_iff hε.le).mpr fun i ↦ ?_
      rw [dist_eq_norm]
      have hdiff : Ψ W i - Ψ W' i = WithLp.toLp 2 ((W - W')ᵀ *ᵥ x i) := by
        ext r; simp [Ψ, linearMapOfMatrix_apply, Matrix.transpose_sub, Matrix.sub_mulVec]
      rw [hdiff]
      have hxi2 : ‖WithLp.toLp 2 (x i)‖ ≤ Bx := by
        simpa [vecL2Norm_def, x] using (vecL2Norm_le_vecL1Norm x_cls).trans hx
      calc ‖WithLp.toLp 2 ((W - W')ᵀ *ᵥ x i)‖
          ≤ ‖(W - W')ᵀ‖ * ‖WithLp.toLp 2 (x i)‖ :=
            (W - W')ᵀ.l2_opNorm_mulVec (WithLp.toLp 2 (x i))
        _ ≤ (ε / Bx) * Bx := mul_le_mul hT_dist hxi2 (norm_nonneg _) (by positivity)
        _ = ε := div_mul_cancel₀ ε hBx.ne'
    rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_def, himg_eq]
    exact (hcov_img.externalCoveringNumber_le_encard.trans
      (Set.encard_image_le Ψ C_mat)).trans_eq hC_card

private lemma log_empSupCoveringNumber_colL2L1_transpose_finOne_le {d : ℕ} (hd : 0 < d)
    (𝒲 : Set (Matrix (Fin d) (Fin d) ℝ)) (h𝒲_ne : 𝒲.Nonempty)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε)
    (h𝒲_col : ∀ W ∈ 𝒲, colL2L1Norm W ≤ Bw)
    (x_cls : Fin d → ℝ) (hx : vecL1Norm x_cls ≤ Bx) :
    let ℋ := {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) | ∃ W ∈ 𝒲, f = linearMapOfMatrix Wᵀ}
    empSupCoveringNumber ℋ ε (fun _ : Fin 1 ↦ x_cls) < ⊤ ∧
      (Bw * Bx ≤ ε → Real.log (empSupCoveringNumber ℋ ε (fun _ : Fin 1 ↦ x_cls) :
        ℝ≥0∞).toReal ≤ 0) ∧
      Real.log (empSupCoveringNumber ℋ ε (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
        (2 * Bw ^ 2 * Bx ^ 2 / ε ^ 2) * Real.log (2 * (d : ℝ) + 1) := by
  classical
  dsimp only
  let ℋ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    {f | ∃ W ∈ 𝒲, f = linearMapOfMatrix Wᵀ}
  let z : Fin 1 → (Fin d → ℝ) := fun _ ↦ x_cls
  obtain ⟨W₀, hW₀⟩ := h𝒲_ne
  have hpos : 0 < empSupCoveringNumber ℋ ε z := by
    rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_pos_iff]
    exact ⟨linearMapOfMatrix W₀ᵀ, W₀, hW₀, rfl⟩
  have hl1_bound : ∀ W ∈ 𝒲, ∑ j : Fin d, |(Wᵀ *ᵥ x_cls) j| ≤ Bw * Bx := fun W hW ↦ by
    have hx2 : ‖WithLp.toLp 2 x_cls‖ ≤ Bx := by
      simpa [vecL2Norm_def] using (vecL2Norm_le_vecL1Norm x_cls).trans hx
    have hcoord : ∀ j : Fin d,
        |(Wᵀ *ᵥ x_cls) j| ≤ ‖WithLp.toLp 2 (fun i : Fin d ↦ W i j)‖ * Bx := fun j ↦ by
      have hij : (Wᵀ *ᵥ x_cls) j =
          ⟪WithLp.toLp 2 (fun i : Fin d ↦ W i j), WithLp.toLp 2 x_cls⟫_ℝ := by
        rw [PiLp.inner_apply]; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hij]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hx2 (norm_nonneg _))
    calc ∑ j : Fin d, |(Wᵀ *ᵥ x_cls) j|
        ≤ ∑ j : Fin d, ‖WithLp.toLp 2 (fun i : Fin d ↦ W i j)‖ * Bx :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (∑ j : Fin d, ‖WithLp.toLp 2 (fun i : Fin d ↦ W i j)‖) * Bx :=
          (Finset.sum_mul _ _ _).symm
      _ = colL2L1Norm W * Bx := by rw [colL2L1Norm_def, Matrix.colL2L1Norm_eq_sum_norm_toLp]
      _ ≤ Bw * Bx := mul_le_mul_of_nonneg_right (h𝒲_col W hW) hBx.le
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) + 1) := Real.log_nonneg (by linarith)
  by_cases hε_ge : Bw * Bx ≤ ε
  · have hle1 : empSupCoveringNumber ℋ ε z ≤ (1 : ℕ) := by
      rw [empSupCoveringNumber_def]
      refine (ProbabilityTheory.empSupCoveringNumber_le_of_net
        ({0} : Finset (Fin 1 → EuclideanSpace ℝ (Fin d))) ?_).trans_eq (by simp)
      rintro _ ⟨W, hW, rfl⟩
      refine ⟨0, Finset.mem_singleton_self 0, fun _ ↦ ?_⟩
      rw [Pi.zero_apply, sub_zero, linearMapOfMatrix_def, ← vecL2Norm_def]
      have hnb : vecL2Norm (Wᵀ *ᵥ x_cls) ≤ Bw * Bx :=
        (vecL2Norm_le_vecL1Norm _).trans (by simpa [vecL1Norm_def] using hl1_bound W hW)
      exact hnb.trans (hε_ge.trans (le_max_left ε 0))
    have hlog1 := log_toReal_le_of_le_nat_aux hpos hle1 (R := 0) (by simp)
    exact ⟨hle1.trans_lt (ENat.natCast_lt_top 1), fun _ ↦ hlog1, hlog1.trans (by positivity)⟩
  · push Not at hε_ge
    let t : ℕ := Nat.floor (Bw ^ 2 * Bx ^ 2 / ε ^ 2) + 1
    have ht_ge1 : 1 ≤ t := Nat.le_add_left 1 _
    have ht_gt : Bw ^ 2 * Bx ^ 2 / ε ^ 2 < (t : ℝ) := by
      dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have ht_le : (t : ℝ) ≤ 2 * Bw ^ 2 * Bx ^ 2 / ε ^ 2 := by
      have h1 : (1 : ℝ) ≤ Bw ^ 2 * Bx ^ 2 / ε ^ 2 :=
        (one_le_div (sq_pos_of_pos hε)).mpr (by nlinarith)
      have hfl := Nat.floor_le (by positivity : 0 ≤ Bw ^ 2 * Bx ^ 2 / ε ^ 2)
      have hmul : 2 * (Bw ^ 2 * Bx ^ 2 / ε ^ 2) = 2 * Bw ^ 2 * Bx ^ 2 / ε ^ 2 := by ring
      dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; linarith
    let s : Finset (Bool × Fin d) := Finset.univ
    let g : Bool × Fin d → EuclideanSpace ℝ (Fin d) := fun p ↦
      ((if p.1 then (1 : ℝ) else -1) * (Bw * Bx)) • EuclideanSpace.single p.2 (1 : ℝ)
    let C : Finset (Fin 1 → EuclideanSpace ℝ (Fin d)) :=
      (ProbabilityTheory.maureyGrid s g t).image (fun u _ ↦ u)
    have hC_card : C.card ≤ (2 * d + 1) ^ t := by
      refine Finset.card_image_le.trans ((ProbabilityTheory.maureyGrid_card_le s g t).trans_eq ?_)
      simp [s, Fintype.card_prod]
    have hsingle_norm : ∀ l : Fin d, ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := fun l ↦ by
      have hsq : ‖EuclideanSpace.single l (1 : ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Finset.sum_ite_eq']
      nlinarith [norm_nonneg (EuclideanSpace.single l (1 : ℝ))]
    have hg_norm : ∀ p ∈ s, ‖g p‖ ≤ Bw * Bx := fun p _ ↦ by
      have hsign : |if p.1 then (1 : ℝ) else -1| = 1 := by cases p.1 <;> norm_num
      dsimp only [g]
      rw [norm_smul, hsingle_norm, mul_one, Real.norm_eq_abs, abs_mul, hsign, one_mul,
        abs_of_pos (mul_pos hBw hBx)]
    have hC_net : ∀ f ∈ ℋ, ∃ c ∈ C, ∀ i : Fin 1, ‖f (z i) - c i‖ ≤ max ε 0 := by
      rintro _ ⟨W, hW, rfl⟩
      let y : EuclideanSpace ℝ (Fin d) := linearMapOfMatrix Wᵀ x_cls
      let w : Bool × Fin d → ℝ := fun p ↦
        if p.1 then max (y.ofLp p.2) 0 / (Bw * Bx) else max (-y.ofLp p.2) 0 / (Bw * Bx)
      have hw_nn : ∀ p ∈ s, 0 ≤ w p := fun p _ ↦ by cases p.1 <;> dsimp [w] <;> positivity
      have hw_sum : ∑ p ∈ s, w p ≤ 1 := by
        dsimp only [s]; rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
        have hpt : ∀ j : Fin d, w (true, j) + w (false, j) = |y.ofLp j| / (Bw * Bx) := fun j ↦ by
          dsimp only [w]; simp only [↓reduceIte, Bool.false_eq_true, ← add_div]
          congr 1
          rcases le_total 0 (y.ofLp j) with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
        simp_rw [hpt, ← Finset.sum_div]
        have hy_lp : ∀ j : Fin d, y.ofLp j = (Wᵀ *ᵥ x_cls) j :=
          fun j ↦ linearMapOfMatrix_apply Wᵀ x_cls j
        exact (div_le_one (mul_pos hBw hBx)).mpr (by simpa only [hy_lp] using hl1_bound W hW)
      have hy_eq : ∑ p ∈ s, w p • g p = y := by
        dsimp only [s]; rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
        have hpt : ∀ j : Fin d,
            w (true, j) • g (true, j) + w (false, j) • g (false, j) =
              y.ofLp j • EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
          dsimp only [w, g]; simp only [↓reduceIte, Bool.false_eq_true, smul_smul, ← add_smul]
          congr 1
          have hsub : max (y.ofLp j) 0 - max (-y.ofLp j) 0 = y.ofLp j := by
            rcases le_total 0 (y.ofLp j) with h | h <;> simp [h]
          calc (max (y.ofLp j) 0 / (Bw * Bx)) * (1 * (Bw * Bx)) +
                (max (-y.ofLp j) 0 / (Bw * Bx)) * (-1 * (Bw * Bx))
              = max (y.ofLp j) 0 - max (-y.ofLp j) 0 := by
                  field_simp [(mul_pos hBw hBx).ne']; ring
            _ = y.ofLp j := hsub
        simp_rw [hpt]; ext j
        simp [y, linearMapOfMatrix_apply, Finset.sum_apply, Pi.single_apply]
      obtain ⟨u, hu_mem, _, _, hu_dist⟩ := ProbabilityTheory.maurey_sparsification
        s g w (Bw * Bx) t ht_ge1 (mul_pos hBw hBx).le hw_nn hw_sum hg_norm
      rw [hy_eq] at hu_dist
      have hu_sq : ‖y - u‖ ^ 2 ≤ ε ^ 2 := by
        have h1 : ((∑ p ∈ s, w p) * (Bw * Bx) ^ 2 - ‖y‖ ^ 2) / (t : ℝ) ≤
            Bw ^ 2 * Bx ^ 2 / (t : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg t)
          nlinarith [sq_nonneg ‖y‖, sq_nonneg (Bw * Bx)]
        have h2 : Bw ^ 2 * Bx ^ 2 / (t : ℝ) ≤ ε ^ 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr ht_ge1)]
          exact ((div_lt_iff₀ (sq_pos_of_pos hε)).mp ht_gt).le.trans_eq (by ring)
        exact hu_dist.2.trans (h1.trans h2)
      exact ⟨fun _ ↦ u, Finset.mem_image_of_mem _ hu_mem, fun _ ↦
        ((sq_le_sq₀ (norm_nonneg _) hε.le).mp hu_sq).trans (le_max_left ε 0)⟩
    have hcov_le : empSupCoveringNumber ℋ ε z ≤ (((2 * d + 1) ^ t : ℕ) : ℕ∞) := by
      rw [empSupCoveringNumber_def]
      exact (ProbabilityTheory.empSupCoveringNumber_le_of_net C hC_net).trans
        (ENat.natCast_le_natCast.mpr hC_card)
    have hlog_pow : Real.log (((2 * d + 1) ^ t : ℕ) : ℝ) ≤
        (2 * Bw ^ 2 * Bx ^ 2 / ε ^ 2) * Real.log (2 * (d : ℝ) + 1) := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Real.log_pow]
      exact mul_le_mul_of_nonneg_right ht_le hlog_nn
    exact ⟨hcov_le.trans_lt (ENat.natCast_lt_top _), fun h ↦ False.elim (not_le_of_gt hε_ge h),
      log_toReal_le_of_le_nat_aux hpos hcov_le hlog_pow⟩

private lemma cor_18_covering_combine_pointwise {d : ℕ} (hd : 0 < d)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ)) (h𝒲_ne : 𝒲_qk.Nonempty)
    {Bw Bx a b ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (ha : 0 ≤ a) (hb : Bx ^ 2 ≤ b)
    (hε : 0 < ε) (hε_le : ε ≤ Bx / 2)
    (h𝒲_col : ∀ W ∈ 𝒲_qk, colL2L1Norm W ≤ Bw) (x_cls : Fin d → ℝ) (hx_cls : vecL1Norm x_cls ≤ Bx)
    (hvol : ε / (2 * Bx ^ 2) < Bw * Bx →
      Real.log (empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) | ∃ W ∈ 𝒲_qk, f = linearMapOfMatrix Wᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
        a * Real.log (b / ε ^ 2)) :
    let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
    Real.log (empSupCoveringNumber
      {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) | ∃ W ∈ 𝒲_qk, f = linearMapOfMatrix Wᵀ}
      (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
      min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
  let ε' : ℝ := ε / (2 * Bx ^ 2)
  have hε' : 0 < ε' := by positivity
  obtain ⟨_, hlog_zero, hlog_maurey⟩ :=
    log_empSupCoveringNumber_colL2L1_transpose_finOne_le hd 𝒲_qk h𝒲_ne hBw hBx hε'
      h𝒲_col x_cls hx_cls
  have hq_eq : (2 * Bw ^ 2 * Bx ^ 2 / ε' ^ 2) * Real.log (2 * (d : ℝ) + 1) = q ^ 2 / ε ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) + 1) := Real.log_nonneg (by linarith)
    dsimp only [ε', q]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hBx.ne', hε.ne']
  refine le_min ?_ (hlog_maurey.trans_eq hq_eq)
  by_cases hε'_ge : Bw * Bx ≤ ε'
  · have hb_ge_ε : ε ^ 2 ≤ b :=
      (pow_le_pow_left₀ hε.le (hε_le.trans (by linarith)) 2).trans hb
    exact (hlog_zero hε'_ge).trans
      (mul_nonneg ha (Real.log_nonneg ((one_le_div (sq_pos_of_pos hε)).mpr hb_ge_ε)))
  · exact hvol (lt_of_not_ge hε'_ge)

open scoped Matrix.Norms.L2Operator in
/-- Finite-net and multiscale metric-entropy hypotheses for `cor_18` (`subspaceL21MatrixClass`). -/
lemma cor_18_covering_hyp {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hr : Module.finrank ℝ V = r_w)
    (x_cls : Fin d → ℝ) (hx_cls : vecL1Norm x_cls ≤ Bx) :
    let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
    let a : ℝ := (r_w * d : ℝ) / 2
    let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
    let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
    (∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) | ∃ W ∈ 𝒲_qk, f = linearMapOfMatrix Wᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) < ⊤) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      Real.log (empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) | ∃ W ∈ 𝒲_qk, f = linearMapOfMatrix Wᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
        min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2)) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (hrw.trans hrd)
  let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
  let a : ℝ := (r_w * d : ℝ) / 2
  let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
  have h𝒲_ne : 𝒲_qk.Nonempty := ⟨0, by
    dsimp only [𝒲_qk]
    rw [subspaceL21MatrixClass_def]
    exact ⟨fun _ ↦ by
      have h0 : WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin d)) := rfl
      simp [h0], by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact hBw.le⟩⟩
  have h𝒲_col : ∀ W ∈ 𝒲_qk, colL2L1Norm W ≤ Bw := fun W hW ↦ by
    dsimp only [𝒲_qk] at hW; rw [subspaceL21MatrixClass_def] at hW; exact hW.2
  refine ⟨fun ε hε _ ↦ (log_empSupCoveringNumber_colL2L1_transpose_finOne_le hd 𝒲_qk h𝒲_ne hBw hBx
    (by positivity) h𝒲_col x_cls hx_cls).1, fun ε hε hε_le ↦ ?_⟩
  refine cor_18_covering_combine_pointwise hd 𝒲_qk h𝒲_ne hBw hBx (by positivity)
    (le_max_right _ _) hε hε_le h𝒲_col x_cls hx_cls fun hε'_lt ↦ ?_
  let ε' : ℝ := ε / (2 * Bx ^ 2)
  have hε' : 0 < ε' := by positivity
  let ℋ_qk : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    {f | ∃ W ∈ 𝒲_qk, f = linearMapOfMatrix Wᵀ}
  let ℋ_op : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    {f | ∃ W ∈ subspaceOpMatrixClass d d V Bw, f = linearMapOfMatrix Wᵀ}
  have hsub_op : ℋ_qk ⊆ ℋ_op := by
    rintro _ ⟨W, hW, rfl⟩
    dsimp only [𝒲_qk] at hW
    rw [subspaceL21MatrixClass_def] at hW
    exact ⟨W, by
      rw [subspaceOpMatrixClass_def]
      exact ⟨hW.1, (l2OpNorm_le_colL2L1Norm W).trans hW.2⟩, rfl⟩
  let δ_nn : ℝ≥0 := ⟨ε' / Bx, by positivity⟩
  let M : ℕ := Nat.floor ((2 * Bw / (ε' / Bx) + 1) ^ (r_w * d))
  have hmat_eq : subspaceOpMatrixClass d d V Bw =
      {W : Matrix (Fin d) (Fin d) ℝ |
        (∀ j : Fin d, WithLp.toLp 2 (fun i : Fin d ↦ W i j) ∈ V) ∧ ‖W‖ ≤ Bw} := by
    ext W; simp only [subspaceOpMatrixClass_def, Set.mem_ofPred_eq, l2OpNorm_def]
  have hcov_mat : Metric.coveringNumber δ_nn (subspaceOpMatrixClass d d V Bw) ≤ (M : ℕ∞) := by
    have hcov := Matrix.coveringNumber_subspace_l2Op_le (d := Fin d) V hr hBw.le
      (by change (0 : ℝ) < ε' / Bx; positivity : 0 < δ_nn)
    have hδ_coe : (δ_nn : ℝ) = ε' / Bx := rfl
    rw [Fintype.card_fin, hδ_coe] at hcov; rwa [hmat_eq]
  have hcov_le_M : empSupCoveringNumber ℋ_qk ε' (fun _ : Fin 1 ↦ x_cls) ≤ (M : ℕ∞) := by
    have hmono : empSupCoveringNumber ℋ_qk ε' (fun _ : Fin 1 ↦ x_cls) ≤
        empSupCoveringNumber ℋ_op ε' (fun _ : Fin 1 ↦ x_cls) := by
      rw [empSupCoveringNumber_def, empSupCoveringNumber_def]
      exact ProbabilityTheory.empSupCoveringNumber_mono_set hsub_op ε' _
    exact hmono.trans ((empSupCoveringNumber_transpose_finOne_le (subspaceOpMatrixClass d d V Bw)
      hBx hε' x_cls hx_cls).trans hcov_mat)
  have hpos : 0 < empSupCoveringNumber ℋ_qk ε' (fun _ : Fin 1 ↦ x_cls) := by
    obtain ⟨W₀, hW₀⟩ := h𝒲_ne
    rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_pos_iff]
    exact ⟨linearMapOfMatrix W₀ᵀ, W₀, hW₀, rfl⟩
  have hMR : Real.log (M : ℝ) ≤ a * Real.log (b / ε ^ 2) := by
    have hbase_le : 2 * Bw / (ε' / Bx) + 1 ≤ 4 * Bx * Bw / ε' := by
      have h1 : 1 ≤ 2 * Bx * Bw / ε' := (one_le_div hε').mpr (by nlinarith)
      have heq : 2 * Bw / (ε' / Bx) = 2 * Bx * Bw / ε' := by field_simp [hBx.ne', hε'.ne']
      rw [heq]; linarith [show 2 * Bx * Bw / ε' + 2 * Bx * Bw / ε' = 4 * Bx * Bw / ε' by ring]
    have hM_le : (M : ℝ) ≤ (4 * Bx * Bw / ε') ^ (r_w * d) :=
      (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ (by positivity) hbase_le _)
    have hM_pos : (0 : ℝ) < M := by
      by_contra h0
      have hm0 : M = 0 := by exact_mod_cast le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      rw [hm0, Nat.cast_zero] at hcov_le_M; exact hpos.ne' (le_zero_iff.mp hcov_le_M)
    have harg : 64 * Bx ^ 6 * Bw ^ 2 / ε ^ 2 = (4 * Bx * Bw / ε') ^ 2 := by
      dsimp only [ε']; field_simp [hBx.ne', hε.ne']; ring
    calc Real.log (M : ℝ) ≤ Real.log ((4 * Bx * Bw / ε') ^ (r_w * d)) :=
          Real.log_le_log hM_pos hM_le
      _ = (r_w * d : ℝ) * Real.log (4 * Bx * Bw / ε') := by rw [Real.log_pow, Nat.cast_mul]
      _ = a * Real.log (64 * Bx ^ 6 * Bw ^ 2 / ε ^ 2) := by
          rw [harg, Real.log_pow]; dsimp only [a]; push_cast; ring
      _ ≤ a * Real.log (b / ε ^ 2) := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)))
          (by dsimp only [a]; positivity)
  exact log_toReal_le_of_le_nat_aux hpos hcov_le_M hMR

open scoped Matrix.Norms.L2Operator in
/-- Finite-net and multiscale metric-entropy hypotheses for `cor_18b` (`rankL21MatrixClass`). -/
lemma cor_18b_covering_hyp {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx)
    (x_cls : Fin d → ℝ) (hx_cls : vecL1Norm x_cls ≤ Bx) :
    let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
    let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
    let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
    let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
    (∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) | ∃ W ∈ 𝒲_qk, f = linearMapOfMatrix Wᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) < ⊤) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      Real.log (empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) | ∃ W ∈ 𝒲_qk, f = linearMapOfMatrix Wᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
        min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2)) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (hrw.trans hrd)
  let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
  let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
  let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
  have ha_nn : 0 ≤ a := by
    dsimp only [a]; have : (r_w : ℝ) ≤ d := Nat.cast_le.mpr hrd
    have : (0 : ℝ) ≤ 2 * (d : ℝ) - (r_w : ℝ) := by linarith
    positivity
  have h𝒲_ne : 𝒲_qk.Nonempty := ⟨0, by
    dsimp only [𝒲_qk]
    rw [rankL21MatrixClass_def]
    exact ⟨by simp, by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact hBw.le⟩⟩
  have h𝒲_col : ∀ W ∈ 𝒲_qk, colL2L1Norm W ≤ Bw := fun W hW ↦ by
    dsimp only [𝒲_qk] at hW; rw [rankL21MatrixClass_def] at hW; exact hW.2
  refine ⟨fun ε hε _ ↦ (log_empSupCoveringNumber_colL2L1_transpose_finOne_le hd 𝒲_qk h𝒲_ne hBw hBx
    (by positivity) h𝒲_col x_cls hx_cls).1, fun ε hε hε_le ↦ ?_⟩
  refine cor_18_covering_combine_pointwise hd 𝒲_qk h𝒲_ne hBw hBx ha_nn (le_max_right _ _)
    hε hε_le h𝒲_col x_cls hx_cls fun hε'_lt ↦ ?_
  let ε' : ℝ := ε / (2 * Bx ^ 2)
  have hε' : 0 < ε' := by positivity
  let ℋ_qk : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    {f | ∃ W ∈ 𝒲_qk, f = linearMapOfMatrix Wᵀ}
  let S_op : Set (Matrix (Fin d) (Fin d) ℝ) :=
    {W : Matrix (Fin d) (Fin d) ℝ | W.rank ≤ r_w ∧ ‖W‖ ≤ Bw}
  let ℋ_op : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    {f | ∃ W ∈ S_op, f = linearMapOfMatrix Wᵀ}
  have hsub_op : ℋ_qk ⊆ ℋ_op := by
    rintro _ ⟨W, hW, rfl⟩
    dsimp only [𝒲_qk] at hW
    rw [rankL21MatrixClass_def] at hW
    exact ⟨W, ⟨hW.1, by rw [← l2OpNorm_def]; exact (l2OpNorm_le_colL2L1Norm W).trans hW.2⟩, rfl⟩
  have hδ_pos : 0 < ε' / Bx := by positivity
  have hδ_le : ε' / Bx ≤ Bw := (div_le_iff₀ hBx).mpr hε'_lt.le
  let δ_nn : ℝ≥0 := ⟨ε' / Bx, hδ_pos.le⟩
  have hmat_cov := Matrix.coveringNumber_rank_le_l2Op_le (k := Fin d) (d := Fin d)
    hrw (by simpa using hrd) (by simpa using hrd) hBw hδ_pos hδ_le
  have hcov_le_mat : empSupCoveringNumber ℋ_qk ε' (fun _ : Fin 1 ↦ x_cls) ≤
      Metric.coveringNumber δ_nn S_op := by
    have hmono : empSupCoveringNumber ℋ_qk ε' (fun _ : Fin 1 ↦ x_cls) ≤
        empSupCoveringNumber ℋ_op ε' (fun _ : Fin 1 ↦ x_cls) := by
      rw [empSupCoveringNumber_def, empSupCoveringNumber_def]
      exact ProbabilityTheory.empSupCoveringNumber_mono_set hsub_op ε' _
    exact hmono.trans (empSupCoveringNumber_transpose_finOne_le S_op hBx hε' x_cls hx_cls)
  have hpos : 0 < empSupCoveringNumber ℋ_qk ε' (fun _ : Fin 1 ↦ x_cls) := by
    obtain ⟨W₀, hW₀⟩ := h𝒲_ne
    rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_pos_iff]
    exact ⟨linearMapOfMatrix W₀ᵀ, W₀, hW₀, rfl⟩
  have hlog_mono := log_toReal_mono_of_pos_of_lt_top_aux hpos hcov_le_mat
    (hmat_cov.trans_lt (ENat.natCast_lt_top _))
  have hlog_mat := Matrix.log_coveringNumber_rank_le_l2Op_le (k := Fin d) (d := Fin d)
    hrw (by simpa using hrd) (by simpa using hrd) hBw hδ_pos hδ_le
  rw [Fintype.card_fin] at hlog_mat
  refine hlog_mono.trans (hlog_mat.trans ?_)
  have hdim_eq : (r_w : ℝ) * ((d : ℝ) + (d : ℝ) - (r_w : ℝ)) = 2 * a := by
    dsimp only [a]; ring
  have harg : 4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2 / ε ^ 2 = (1331 * Bw / (ε' / Bx)) ^ 2 := by
    dsimp only [ε']; field_simp [hBx.ne', hε.ne']; ring
  have hlog_eq :
      (r_w : ℝ) * ((d : ℝ) + (d : ℝ) - (r_w : ℝ)) * Real.log (1331 * Bw / (ε' / Bx)) =
        a * Real.log (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2 / ε ^ 2) := by
    rw [hdim_eq, harg, Real.log_pow, Nat.cast_ofNat]; ring
  rw [hlog_eq]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)))
    ha_nn

/-- **Sharp rank-dependent Rademacher bound under subspace-constrained $(2,1)$ query-key
weights (`cor:18`)**: specialization of `thm_main` to
$\mathcal{W}_{QK} = \mathcal{W}^{(2,1)}(V_W, B_w)$ with $\dim V_W = r_w$. The threshold
$\varepsilon_0 \in (0, B_x/2]$ is chosen solely from $(d, r_w, B_w, B_x)$ independently of
the sample size $n$ and sample matrix tuple $X$. -/
theorem cor_18 {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Bx / 2 ∧
      let a : ℝ := (r_w * d : ℝ) / 2
      let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
      let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      ∀ {T k n : ℕ}, 0 < T → 0 < n →
        ∀ {BWc BWv L_σ : ℝ}, 0 < BWc → 0 < BWv → 0 < L_σ →
        ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))), Module.finrank ℝ V = r_w →
        ∀ (σ : ℝ → ℝ), (∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) → σ 0 = 0 →
        ∀ (x_cls : Fin d → ℝ), vecL1Norm x_cls ≤ Bx →
        ∀ (X : Fin n → Matrix (Fin T) (Fin d) ℝ), (∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx) →
        let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
        paperEmpiricalRademacher (singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls) X ≤
          (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
            (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
              Real.sqrt (a * Real.log 4) * ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
            q * Real.log (Bx / ε₀)) +
          12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) /
            Real.sqrt (n : ℝ) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (hrw.trans hrd)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let a : ℝ := (r_w * d : ℝ) / 2
  let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
  let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
  have ha_pos : 0 < a := by
    dsimp only [a]; have : (0 : ℝ) < r_w := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hrw)
    positivity
  have hb_pos : 0 < b := lt_of_lt_of_le (sq_pos_of_pos hBx) (le_max_right _ _)
  have hlog_pos : 0 < Real.log (2 * (d : ℝ) + 1) := Real.log_pos (by linarith)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hcut⟩ :=
    lem_small_epsilon_cutoff ha_pos hb_pos hq_pos (half_pos hBx)
  refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε0 hε ↦ (hcut ε hε0 hε).le, ?_⟩
  intro T k n hT hn BWc BWv L_σ hBWc hBWv hL V hr σ hσ hσ0 x_cls hx_cls X hX
  let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
  obtain ⟨hfin, hcov⟩ := cor_18_covering_hyp hrw hrd hBw hBx V hr x_cls hx_cls
  have h𝒲_ne : 𝒲_qk.Nonempty := ⟨0, by
    dsimp only [𝒲_qk]
    rw [subspaceL21MatrixClass_def]
    exact ⟨fun _ ↦ by
      have h0 : WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin d)) := rfl
      simp [h0], by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact hBw.le⟩⟩
  exact thm_main hT hd hn hBw hBWc hBWv hL hBx ha_pos.le (Or.inr (le_max_right _ _)) hq_pos.le
    hε₀_pos hε₀_le σ hσ hσ0 𝒲_qk h𝒲_ne x_cls X hX hfin hcov (fun ε hε0 hε ↦ (hcut ε hε0 hε).le)

/-- **Sharp rank-dependent Rademacher bound under matrix-rank $(2,1)$ query-key weights
(`cor:18b`)**: specialization of `thm_main` to
$\mathcal{W}_{QK} = \mathcal{W}_*^{(2,1)}(r_w, B_w)$ with $\mathrm{rank}(W) \le r_w$. The
threshold $\varepsilon_0 \in (0, B_x/2]$ is chosen solely from $(d, r_w, B_w, B_x)$ independently
of the sample size $n$ and sample matrix tuple $X$. -/
theorem cor_18b {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Bx / 2 ∧
      let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
      let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
      let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      ∀ {T k n : ℕ}, 0 < T → 0 < n →
        ∀ {BWc BWv L_σ : ℝ}, 0 < BWc → 0 < BWv → 0 < L_σ →
        ∀ (σ : ℝ → ℝ), (∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) → σ 0 = 0 →
        ∀ (x_cls : Fin d → ℝ), vecL1Norm x_cls ≤ Bx →
        ∀ (X : Fin n → Matrix (Fin T) (Fin d) ℝ), (∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx) →
        let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
        paperEmpiricalRademacher (singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls) X ≤
          (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
            (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
              Real.sqrt (a * Real.log 4) * ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
            q * Real.log (Bx / ε₀)) +
          12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) /
            Real.sqrt (n : ℝ) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (hrw.trans hrd)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
  let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
  let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
  have hdim_pos : (0 : ℝ) < 2 * (d : ℝ) - (r_w : ℝ) := by
    have : (r_w : ℝ) ≤ d := Nat.cast_le.mpr hrd; linarith
  have ha_pos : 0 < a := by
    dsimp only [a]; have : (0 : ℝ) < r_w := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hrw)
    positivity
  have hb_pos : 0 < b := lt_of_lt_of_le (sq_pos_of_pos hBx) (le_max_right _ _)
  have hlog_pos : 0 < Real.log (2 * (d : ℝ) + 1) := Real.log_pos (by linarith)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hcut⟩ :=
    lem_small_epsilon_cutoff ha_pos hb_pos hq_pos (half_pos hBx)
  refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε0 hε ↦ (hcut ε hε0 hε).le, ?_⟩
  intro T k n hT hn BWc BWv L_σ hBWc hBWv hL σ hσ hσ0 x_cls hx_cls X hX
  let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
  obtain ⟨hfin, hcov⟩ := cor_18b_covering_hyp hrw hrd hBw hBx x_cls hx_cls
  have h𝒲_ne : 𝒲_qk.Nonempty := ⟨0, by
    dsimp only [𝒲_qk]
    rw [rankL21MatrixClass_def]
    exact ⟨by simp, by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact hBw.le⟩⟩
  exact thm_main hT hd hn hBw hBWc hBWv hL hBx ha_pos.le (Or.inr (le_max_right _ _)) hq_pos.le
    hε₀_pos hε₀_le σ hσ hσ0 𝒲_qk h𝒲_ne x_cls X hX hfin hcov (fun ε hε0 hε ↦ (hcut ε hε0 hε).le)

end TransformerRademacher

end Papers.arxiv_2410_11500
