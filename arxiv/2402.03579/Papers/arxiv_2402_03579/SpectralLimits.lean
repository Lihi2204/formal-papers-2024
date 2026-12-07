module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vysogorets, Anna Dawid, Julia Kempe,
   "Deconstructing the Goldilocks Zone of Neural Network Initialization", arXiv:2402.03579 (v2),
   https://arxiv.org/abs/2402.03579. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03579.RandomLogitModel
public import PaperLib.Analysis.Matrix.Interlacing
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Analysis.Matrix.BlockPerturbation
import Mathlib.Topology.Algebra.Order.Field

/-!
# Eigenvalues of Expected G-Term, Rank-One Interlacing, and Cold-Softmax Limits

This module formalizes Appendices `\ref{App:EigenvaluesEG}` and `\ref{App:Limit}` of Vysogorets,
Dawid, and Kempe (`arXiv:2402.03579v2`):

1. **Eigenstructure of the expected G-term** (`App:EigenvaluesEG`, `main.tex:387-394`):
   vanishing of the smallest eigenvalue of $\mathrm{diag}(p) - pp^\top$ on the simplex, and the
   exact bi-level decreasing spectrum of $\mathbb{E}_e[G_*]$ consisting of $K - 1$ outlier
   eigenvalues $(1 - \|p\|_2^2)\sigma_e^2 + d\sigma_c^2 \tilde{\lambda}_i$ above a constant bulk
   $(1 - \|p\|_2^2)\sigma_e^2$ of multiplicity $d - (K - 1)$.
2. **Rank-one eigenvalue interlacing and uniform specialization** (`App:EigenvaluesEG`,
   `main.tex:395`): Bunch–Nielsen–Sorensen / Cauchy rank-one interlacing
   $p_{k_{i+1}} \le \tilde{\lambda}_i \le p_{k_i}$ between $\mathrm{diag}(p) - pp^\top$ and
   $\mathrm{diag}(p)$, squeezing of all $K - 1$ top eigenvalues of $\mathrm{diag}(u) - uu^\top$
   to $1/K$ for uniform $u_k = 1/K$, exact top eigenvalues
   $(1 - 1/K)\sigma_e^2 + d\sigma_c^2 / K$ of $\mathbb{E}_e[G_*]$, and a concrete `Fin 2`
   counterexample showing this differs from $1/K$.
3. **Cold-softmax family $p(S, \epsilon)$ and limiting behavior** (`App:Limit`,
   `main.tex:397-423`): definition of `coldDist`, simplex-weight and non-one-hot properties,
   exact rational formula for $\Gamma_{p(S,\epsilon)}^2$, right-hand limit
   $\lim_{\epsilon \to 0^+} \Gamma_{p(S,\epsilon)}^2 = 4(S - 1)/(S + 2)$ with specializations at
   $S = 2$ (limit $1$) and $S = 10$ (limit $3$), and the exact rank-one structure and spectrum of
   $\mathrm{diag}(p(2,\epsilon)) - p(2,\epsilon)p(2,\epsilon)^\top$ and its $O(\epsilon)$ leading
   term.

## Main declarations

* `Papers.arxiv_2402_03579.simplexCenteredCov_eigenvalues₀_last_eq_zero`,
  `Papers.arxiv_2402_03579.expectedG_simplexCenteredCov_eigenvalues₀_piecewise`,
  `Papers.arxiv_2402_03579.expectedG_simplexCenteredCov_eigenvalues₀_of_lt`,
  `Papers.arxiv_2402_03579.expectedG_simplexCenteredCov_eigenvalues₀_of_ge`.
* `Papers.arxiv_2402_03579.simplexCenteredCov_eigenvalues₀_interlace_diagonal`,
  `Papers.arxiv_2402_03579.exists_perm_antitone_interlace_simplexCenteredCov`,
  `Papers.arxiv_2402_03579.simplexCenteredCov_uniform_eigenvalues₀`,
  `Papers.arxiv_2402_03579.expectedG_uniform_eigenvalues₀_of_lt`,
  `Papers.arxiv_2402_03579.exists_counterexample_uniform_expectedG_eigenvalue`.
* `Papers.arxiv_2402_03579.coldDist`, `Papers.arxiv_2402_03579.coldDist_isSimplexWeight`,
  `Papers.arxiv_2402_03579.coldDist_ne_oneHot`,
  `Papers.arxiv_2402_03579.gammaP_sq_coldDist_eq`,
  `Papers.arxiv_2402_03579.tendsto_gammaP_sq_coldDist`,
  `Papers.arxiv_2402_03579.tendsto_gammaP_sq_coldDist_two`,
  `Papers.arxiv_2402_03579.tendsto_gammaP_coldDist_two`,
  `Papers.arxiv_2402_03579.tendsto_gammaP_sq_coldDist_ten`,
  `Papers.arxiv_2402_03579.simplexCenteredCov_coldDist_two`,
  `Papers.arxiv_2402_03579.simplexCenteredCov_coldDist_two_eigenvalues₀`,
  `Papers.arxiv_2402_03579.coldDist_two_leading_eigenvalues₀`.

## Source correspondence

* `main.tex` (`arXiv:2402.03579v2`):
  Appendix `\ref{App:EigenvaluesEG}` (lines 384–396) and Appendix `\ref{App:Limit}`
  (lines 397–423).

## Formalization Notes

* `README.md#formalization-notes`: in Appendix `\ref{App:EigenvaluesEG}` (`main.tex:395`), the
  prose states that when $p$ is uniform all $K - 1$ outlying eigenvalues of $\mathbb{E}_e G_*$
  equal $1/K$ (the value of $\tilde{\lambda}_i = \lambda_i(\mathrm{diag}(p) - pp^\top)$); by the
  displayed formula immediately above it (`main.tex:391`), the outlying eigenvalues of
  $\mathbb{E}_e G_*$ equal $(1 - 1/K)\sigma_e^2 + d\sigma_c^2 / K$
  (`expectedG_uniform_eigenvalues₀_of_lt`), disproved for $1/K$ on `Fin 2` by
  `exists_counterexample_uniform_expectedG_eigenvalue`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2402_03579

/-! ### 1. Eigenvalues of the Expected G-Term -/

section EigenvaluesExpectedG

variable {K d : ℕ}

private lemma card_ge_eq_sum_zero {m : ℕ} {α : Fin K → ℝ} {μ : Fin (K + m) → ℝ}
    (e : Fin (K + m) ≃ Fin K ⊕ Fin m)
    (he : ∀ r, μ r = Sum.elim α (fun _ : Fin m ↦ (0 : ℝ)) (e r))
    {x : ℝ} (hx : 0 < x) :
    (Finset.univ.filter fun r : Fin (K + m) ↦ x ≤ μ r).card =
      (Finset.univ.filter fun j : Fin K ↦ x ≤ α j).card := by
  classical
  let f : {r : Fin (K + m) // x ≤ μ r} → {j : Fin K // x ≤ α j} := fun r ↦
    match h : e r.1 with
    | Sum.inl j => ⟨j, by have hr := r.2; rwa [he r.1, h] at hr⟩
    | Sum.inr _ => False.elim (hx.not_ge (by have hr := r.2; rwa [he r.1, h] at hr))
  let g : {j : Fin K // x ≤ α j} → {r : Fin (K + m) // x ≤ μ r} := fun j ↦
    ⟨e.symm (Sum.inl j.1), by rw [he, Equiv.apply_symm_apply]; exact j.2⟩
  refine (Fintype.card_subtype _).symm.trans <| (Fintype.card_congr ⟨f, g, ?_, ?_⟩).trans
    (Fintype.card_subtype _)
  · intro r; apply Subtype.ext; dsimp [f]; split
    · next j hj => change e.symm (Sum.inl j) = r.1; rw [← hj, Equiv.symm_apply_apply]
    · next _ hb => exact False.elim (hx.not_ge (by have hr := r.2; rwa [he r.1, hb] at hr))
  · intro j; apply Subtype.ext; dsimp [g, f]
    have h' : e (e.symm (Sum.inl j.1)) = Sum.inl j.1 := Equiv.apply_symm_apply e _
    split
    · next j' hj' => change j' = j.1; rw [h'] at hj'; exact Sum.inl.inj hj'.symm
    · next _ hb => exfalso; rw [h'] at hb; cases hb

private lemma le_of_card_le_antitone' {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) {x : ℝ}
    (k : Fin N) (hcnt : k.1 + 1 ≤ (Finset.univ.filter fun j : Fin N ↦ x ≤ f j).card) :
    x ≤ f k := by
  classical
  by_contra! hlt
  have hsub : (Finset.univ.filter fun j : Fin N ↦ x ≤ f j) ⊆
      Finset.image (Fin.castLE k.2.le) (Finset.univ : Finset (Fin k.1)) := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjk : j < k := by by_contra! hge; exact absurd (hj.trans (hf hge)) hlt.not_ge
    exact Finset.mem_image.mpr ⟨⟨j.1, hjk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hle :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin k.1))
  omega

private lemma card_le_of_antitone' {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) (k : Fin N) :
    k.1 + 1 ≤ (Finset.univ.filter fun j : Fin N ↦ f k ≤ f j).card := by
  classical
  have hsub : Finset.image (Fin.castLE k.2) (Finset.univ : Finset (Fin (k.1 + 1))) ⊆
      (Finset.univ.filter fun j : Fin N ↦ f k ≤ f j) := by
    intro j hj; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hf (by rw [Fin.le_def]; dsimp; omega)
  simpa only [Finset.card_image_of_injective _ (Fin.castLE_injective _),
    Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub

private lemma antitone_nonneg_pad_zero_eq {m : ℕ} {α : Fin K → ℝ} {μ : Fin (K + m) → ℝ}
    (hα : Antitone α) (hα_nn : ∀ j : Fin K, 0 ≤ α j) (hμ : Antitone μ)
    (e : Fin (K + m) ≃ Fin K ⊕ Fin m)
    (he : ∀ r, μ r = Sum.elim α (fun _ : Fin m ↦ (0 : ℝ)) (e r))
    (r : Fin (K + m)) :
    μ r = if hr : r.1 < K then α ⟨r.1, hr⟩ else 0 := by
  have hμ_nn : ∀ s : Fin (K + m), 0 ≤ μ s := fun s ↦ by
    rw [he s]; rcases e s with j | _
    · exact hα_nn j
    · exact le_rfl
  split_ifs with hr
  · by_cases hpos : 0 < α ⟨r.1, hr⟩
    · have hlow : α ⟨r.1, hr⟩ ≤ μ r := le_of_card_le_antitone' hμ r (by
        rw [card_ge_eq_sum_zero e he hpos]
        exact card_le_of_antitone' hα ⟨r.1, hr⟩)
      exact le_antisymm (le_of_card_le_antitone' hα ⟨r.1, hr⟩ (by
        rw [← card_ge_eq_sum_zero e he (hpos.trans_le hlow)]
        exact card_le_of_antitone' hμ r)) hlow
    · have hα0 : α ⟨r.1, hr⟩ = 0 := le_antisymm (not_lt.mp hpos) (hα_nn ⟨r.1, hr⟩)
      rw [hα0]
      refine le_antisymm ?_ (hμ_nn r)
      by_contra! hμ_pos
      have hle := le_of_card_le_antitone' hα ⟨r.1, hr⟩ (by
        rw [← card_ge_eq_sum_zero e he hμ_pos]
        exact card_le_of_antitone' hμ r)
      linarith
  · refine le_antisymm ?_ (hμ_nn r)
    by_contra! hμ_pos
    have hcnt := card_le_of_antitone' hμ r
    rw [card_ge_eq_sum_zero e he hμ_pos] at hcnt
    have hcard_le : (Finset.univ.filter fun j : Fin K ↦ μ r ≤ α j).card ≤ K :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    omega

private lemma blockPad_eigenvalues₀_of_posSemidef (hKd : K ≤ d)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.PosSemidef) (i : Fin (Fintype.card (Fin d))) :
    (blockPad_isHermitian d K hA.isHermitian).eigenvalues₀ i =
      if hi : i.1 < K then hA.isHermitian.eigenvalues₀ ⟨i.1, by simp [hi]⟩ else 0 := by
  let m : ℕ := d - K
  have hKm : K + m = d := Nat.add_sub_of_le hKd
  let emb : Fin K ⊕ Fin m ≃ Fin d := finSumFinEquiv.trans (finCongr hKm)
  let hZ : (0 : Matrix (Fin m) (Fin m) ℝ).IsHermitian := Matrix.isHermitian_zero
  let hFB := hA.isHermitian.fromBlocks_zero hZ
  have hZ_eig : ∀ b : Fin (Fintype.card (Fin m)), hZ.eigenvalues₀ b = 0 := fun b ↦ by
    rw [← hZ.eigenvaluesInc_rev_eq_eigenvalues₀, Matrix.IsHermitian.eigenvaluesInc_zero]
  have hBP_eq : blockPad d K A = (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin m) (Fin m) ℝ)).reindex
      emb emb := by
    ext x y
    simp only [blockPad_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases h1 : emb.symm x with k₁ | m₁ <;> rcases h2 : emb.symm y with k₂ | m₂
    · have hx : x = emb (Sum.inl k₁) := by rw [← h1, Equiv.apply_symm_apply]
      have hy : y = emb (Sum.inl k₂) := by rw [← h2, Equiv.apply_symm_apply]
      have hxk : (x : ℕ) = k₁.1 := by simp [hx, emb, finSumFinEquiv_apply_left]
      have hyk : (y : ℕ) = k₂.1 := by simp [hy, emb, finSumFinEquiv_apply_left]
      simp [hxk, hyk, k₁.2, k₂.2]
    · have hx : x = emb (Sum.inl k₁) := by rw [← h1, Equiv.apply_symm_apply]
      have hy : y = emb (Sum.inr m₂) := by rw [← h2, Equiv.apply_symm_apply]
      have hxk : (x : ℕ) = k₁.1 := by simp [hx, emb, finSumFinEquiv_apply_left]
      have hyk : ¬ ((y : ℕ) < K) := by simp [hy, emb, finSumFinEquiv_apply_right]
      simp [hxk, hyk, k₁.2]
    · have hx : x = emb (Sum.inr m₁) := by rw [← h1, Equiv.apply_symm_apply]
      have hxk : ¬ ((x : ℕ) < K) := by simp [hx, emb, finSumFinEquiv_apply_right]
      simp [hxk]
    · have hx : x = emb (Sum.inr m₁) := by rw [← h1, Equiv.apply_symm_apply]
      have hxk : ¬ ((x : ℕ) < K) := by simp [hx, emb, finSumFinEquiv_apply_right]
      simp [hxk]
  rw [Matrix.IsHermitian.eigenvalues₀_congr hBP_eq
      (blockPad_isHermitian d K hA.isHermitian) (hFB.reindex emb),
    hFB.eigenvalues₀_reindex emb i]
  obtain ⟨e₀, he₀⟩ := hA.isHermitian.eigenvalues₀_fromBlocks_zero_equiv hZ
  have hcs : Fintype.card (Fin K ⊕ Fin m) = K + m := by simp [Fintype.card_sum]
  set μ : Fin (K + m) → ℝ := fun r ↦ hFB.eigenvalues₀ (Fin.cast hcs.symm r)
  have hμ_anti : Antitone μ := fun _ _ hab ↦
    hFB.eigenvalues₀_antitone (by simpa only [Fin.le_def, Fin.val_cast] using hab)
  set α : Fin K → ℝ := fun j ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin K).symm j)
  have hα_anti : Antitone α := fun _ _ hab ↦
    hA.isHermitian.eigenvalues₀_antitone (by simpa only [Fin.le_def, Fin.val_cast] using hab)
  have hα_nn : ∀ j : Fin K, 0 ≤ α j := fun j ↦ hA.eigenvalues₀_nonneg _
  set e : Fin (K + m) ≃ Fin K ⊕ Fin m :=
    ((finCongr hcs.symm).trans e₀).trans
      (Equiv.sumCongr (finCongr (Fintype.card_fin K)) (finCongr (Fintype.card_fin m)))
  have he : ∀ r, μ r = Sum.elim α (fun _ : Fin m ↦ (0 : ℝ)) (e r) := fun r ↦ by
    simp only [μ, e, Equiv.trans_apply, finCongr_apply, he₀, Equiv.sumCongr_apply]
    rcases e₀ (Fin.cast hcs.symm r) with a | b <;> simp [α, hZ_eig]
  let r : Fin (K + m) := ⟨i.1, by have := i.2; simp at this; omega⟩
  have hcast : hFB.eigenvalues₀ (Fin.cast (Fintype.card_congr emb).symm i) = μ r :=
    congrArg hFB.eigenvalues₀ (Fin.ext rfl)
  rw [hcast, antitone_nonneg_pad_zero_eq hα_anti hα_nn hμ_anti e he r]
  rfl

private lemma eigenvalues₀_smul_one_add_real_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hAff : (c₁ • (1 : Matrix ι ι ℝ) + c₂ • A).IsHermitian) (i : Fin (Fintype.card ι)) :
    hAff.eigenvalues₀ i = c₁ + c₂ * hA.eigenvalues₀ i := by
  rw [← hAff.eigenvaluesInc_rev_eq_eigenvalues₀,
    hA.eigenvaluesInc_smul_one_add_real_of_nonneg c₁ hc₂ hAff i.rev,
    hA.eigenvaluesInc_rev_eq_eigenvalues₀]

/-- When `1 ≤ K` and `p` is a simplex weight on `Fin K`, the smallest eigenvalue of
`simplexCenteredCov p` vanishes because `simplexCenteredCov p` is positive semidefinite of rank
at most `K - 1`. -/
theorem simplexCenteredCov_eigenvalues₀_last_eq_zero (hK : 1 ≤ K) {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p) :
    (simplexCenteredCov_isHermitian p).eigenvalues₀
      ⟨K - 1, by simp; omega⟩ = 0 := by
  have hpsd := simplexCenteredCov_posSemidef hp
  rw [Matrix.IsHermitian.eigenvalues₀_congr rfl
    (simplexCenteredCov_isHermitian p) hpsd.isHermitian]
  exact hpsd.eigenvalues₀_eq_zero_of_rank_le (rank_simplexCenteredCov_le (by omega) hp.2) _ le_rfl

/-- Piecewise decreasing spectrum of `expectedG (meanMatrix c) (simplexCenteredCov p) σ_e`
(`App:EigenvaluesEG`, `main.tex:387-394`): when `K ≤ d`, `0 < d`, `c` are pairwise orthogonal
with `‖c k‖ ^ 2 = d * σ_c ^ 2`, and `p` is a simplex weight on `Fin K`, the `i`-th decreasing
eigenvalue equals `(1 - ∑ k, p k ^ 2) * σ_e ^ 2 + d * σ_c ^ 2 * λ̃ᵢ` for `i < K - 1` and
`(1 - ∑ k, p k ^ 2) * σ_e ^ 2` otherwise. -/
theorem expectedG_simplexCenteredCov_eigenvalues₀_piecewise (hKd : K ≤ d) (hd : 0 < d)
    (c : Fin K → EuclideanSpace ℝ (Fin d)) {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p)
    (σ_c σ_e : ℝ)
    (horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0)
    (hnorm : ∀ k : Fin K, ‖c k‖ ^ 2 = (d : ℝ) * σ_c ^ 2)
    (i : Fin (Fintype.card (Fin d))) :
    (expectedG_isHermitian (meanMatrix c) (simplexCenteredCov_isHermitian p) σ_e).eigenvalues₀ i =
      if hi : i.1 < K - 1 then
        (1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2 +
          (d : ℝ) * σ_c ^ 2 *
            (simplexCenteredCov_isHermitian p).eigenvalues₀ ⟨i.1, by simp; omega⟩
      else
        (1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2 := by
  let A := simplexCenteredCov p
  have hA_psd : A.PosSemidef := simplexCenteredCov_posSemidef hp
  have hA_herm : A.IsHermitian := simplexCenteredCov_isHermitian p
  let hEG := expectedG_isHermitian (meanMatrix c) hA_herm σ_e
  have htrA : A.trace = 1 - ∑ k : Fin K, p k ^ 2 := trace_simplexCenteredCov_of_sum_eq_one hp.2
  have hstep : hEG.eigenvalues₀ i =
      if hi : i.1 < K then
        (1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2 +
          (d : ℝ) * σ_c ^ 2 * hA_herm.eigenvalues₀ ⟨i.1, by simp [hi]⟩
      else
        (1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2 := by
    by_cases hσc : σ_c = 0
    · subst hσc
      have hc0 : meanMatrix c = 0 := by
        ext k j
        have hck0 : c k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by simp [hnorm k]))
        simp [meanMatrix_apply, hck0]
      have hEG_eq : expectedG (meanMatrix c) A σ_e =
          ((1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [expectedG_def, hc0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add,
          htrA]
      have h1 := Matrix.IsHermitian.smul_one_real (ι := Fin d)
        ((1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2)
      rw [Matrix.IsHermitian.eigenvalues₀_congr hEG_eq hEG h1,
        ← h1.eigenvaluesInc_rev_eq_eigenvalues₀, Matrix.IsHermitian.eigenvaluesInc_smul_one_real]
      split_ifs <;> simp
    · obtain ⟨Q, hQTQ, _, hconj⟩ :=
        exists_orth_conj_expectedG_eq_blockPad hKd hd c A hσc σ_e horth hnorm
      have hQ_unit : Qᴴ * Q = 1 := by
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
      let hBP := blockPad_isHermitian d K hA_herm
      let c₁ : ℝ := (1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2
      let c₂ : ℝ := (d : ℝ) * σ_c ^ 2
      have hc₂_nn : 0 ≤ c₂ := by dsimp [c₂]; positivity
      have hconj' : Qᴴ * expectedG (meanMatrix c) A σ_e * Q =
          c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) + c₂ • blockPad d K A := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hconj, htrA, add_comm]
      have hAff := hBP.smul_one_add_smul_real c₁ c₂
      rw [← hEG.eigenvalues₀_conjTranspose_mul_mul_of_unitary hQ_unit i,
        Matrix.IsHermitian.eigenvalues₀_congr hconj'
          (Matrix.isHermitian_conjTranspose_mul_mul Q hEG) hAff,
        eigenvalues₀_smul_one_add_real_of_nonneg hBP c₁ hc₂_nn hAff i,
        Matrix.IsHermitian.eigenvalues₀_congr rfl hBP
          (blockPad_isHermitian d K hA_psd.isHermitian),
        blockPad_eigenvalues₀_of_posSemidef hKd hA_psd i]
      split_ifs with hi
      · rw [Matrix.IsHermitian.eigenvalues₀_congr rfl hA_psd.isHermitian hA_herm]
      · simp [c₁]
  rw [hstep]
  by_cases hi1 : i.1 < K - 1
  · have hiK : i.1 < K := by omega
    simp [hi1, hiK]
  · simp only [hi1, ↓reduceDIte]
    split_ifs with hiK
    · have hK1 : 1 ≤ K := by omega
      have hi_eq : i.1 = K - 1 := by omega
      have hlast := simplexCenteredCov_eigenvalues₀_last_eq_zero hK1 hp
      have hidx : (⟨i.1, by simp [hiK]⟩ : Fin (Fintype.card (Fin K))) =
          ⟨K - 1, by simp; omega⟩ := Fin.ext hi_eq
      rw [show hA_herm = simplexCenteredCov_isHermitian p from rfl, hidx, hlast,
        mul_zero, add_zero]
    · rfl

/-- Outlier branch (`i < K`, including `i < K - 1` and `i = K - 1` where `λ̃_{K-1} = 0`) of
`\lambda_i(\mathbb{E}_e G_*)` (`App:EigenvaluesEG`, `main.tex:391`). -/
theorem expectedG_simplexCenteredCov_eigenvalues₀_of_lt (hKd : K ≤ d) (hd : 0 < d)
    (c : Fin K → EuclideanSpace ℝ (Fin d)) {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p)
    (σ_c σ_e : ℝ)
    (horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0)
    (hnorm : ∀ k : Fin K, ‖c k‖ ^ 2 = (d : ℝ) * σ_c ^ 2)
    (i : Fin (Fintype.card (Fin d))) (hi : i.1 < K) :
    (expectedG_isHermitian (meanMatrix c) (simplexCenteredCov_isHermitian p) σ_e).eigenvalues₀ i =
      (1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2 +
        (d : ℝ) * σ_c ^ 2 *
          (simplexCenteredCov_isHermitian p).eigenvalues₀ ⟨i.1, by simp [hi]⟩ := by
  rw [expectedG_simplexCenteredCov_eigenvalues₀_piecewise hKd hd c hp σ_c σ_e horth hnorm i]
  by_cases hi1 : i.1 < K - 1
  · simp [hi1]
  · have hK1 : 1 ≤ K := by omega
    have hi_eq : i.1 = K - 1 := by omega
    have hlast := simplexCenteredCov_eigenvalues₀_last_eq_zero hK1 hp
    have hidx : (⟨i.1, by simp [hi]⟩ : Fin (Fintype.card (Fin K))) =
        ⟨K - 1, by simp; omega⟩ := Fin.ext hi_eq
    simp [hi1, hidx, hlast]

/-- Constant bulk branch (`K - 1 ≤ i`) of `\lambda_i(\mathbb{E}_e G_*)`
(`App:EigenvaluesEG`, `main.tex:392`), holding with multiplicity `d - (K - 1)` when `1 ≤ K`. -/
theorem expectedG_simplexCenteredCov_eigenvalues₀_of_ge (hKd : K ≤ d) (hd : 0 < d)
    (c : Fin K → EuclideanSpace ℝ (Fin d)) {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p)
    (σ_c σ_e : ℝ)
    (horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0)
    (hnorm : ∀ k : Fin K, ‖c k‖ ^ 2 = (d : ℝ) * σ_c ^ 2)
    (i : Fin (Fintype.card (Fin d))) (hi : K - 1 ≤ i.1) :
    (expectedG_isHermitian (meanMatrix c) (simplexCenteredCov_isHermitian p) σ_e).eigenvalues₀ i =
      (1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2 := by
  rw [expectedG_simplexCenteredCov_eigenvalues₀_piecewise hKd hd c hp σ_c σ_e horth hnorm i]
  have hnot : ¬ (i.1 < K - 1) := not_lt.mpr hi
  simp [hnot]

end EigenvaluesExpectedG

/-! ### 2. Rank-One Interlacing for `diag(p) - p p^T` and Uniform Distribution Spectrum -/

section RankOneInterlacingAndUniform

variable {K d : ℕ}

/-- Bunch–Nielsen–Sorensen / Cauchy rank-one eigenvalue interlacing (`App:EigenvaluesEG`,
`main.tex:395`): for any vector `p : Fin K → ℝ` and index `i` with `i.1 + 1 < K`,
`λ_{i+1}(diag(p)) ≤ λ_i(diag(p) - p p^T) ≤ λ_i(diag(p))`. -/
theorem simplexCenteredCov_eigenvalues₀_interlace_diagonal (p : Fin K → ℝ)
    (hDiag : (Matrix.diagonal p).IsHermitian)
    (i : Fin (Fintype.card (Fin K))) (hi : i.1 + 1 < K) :
    hDiag.eigenvalues₀ ⟨i.1 + 1, by simp [hi]⟩ ≤
        (simplexCenteredCov_isHermitian p).eigenvalues₀ i ∧
      (simplexCenteredCov_isHermitian p).eigenvalues₀ i ≤ hDiag.eigenvalues₀ i := by
  let hCov := simplexCenteredCov_isHermitian p
  have hsub : Matrix.diagonal p - simplexCenteredCov p = Matrix.vecMulVec p p := by
    rw [simplexCenteredCov_def, sub_sub_cancel]
  have hrank : (Matrix.diagonal p - simplexCenteredCov p).rank ≤ 1 := by
    rw [hsub]
    exact Matrix.rank_vecMulVec_le p p
  have hlow : hDiag.eigenvalues₀ ⟨i.1 + 1, by simp [hi]⟩ ≤ hCov.eigenvalues₀ i :=
    hDiag.eigenvalues₀_le_of_rank_sub_le hCov hrank (k := ⟨i.1 + 1, by simp [hi]⟩) le_rfl
  have hV_psd : (Matrix.vecMulVec p p).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star p
  have hadd : simplexCenteredCov p + Matrix.vecMulVec p p = Matrix.diagonal p := by
    rw [simplexCenteredCov_def, sub_add_cancel]
  let jLast : Fin (Fintype.card (Fin K)) := ⟨K - 1, by simp; omega⟩
  have hV_nn : 0 ≤ hV_psd.isHermitian.eigenvalues₀ jLast := hV_psd.eigenvalues₀_nonneg jLast
  have hle_add := hCov.le_eigenvalues₀_add hV_psd.isHermitian
    (i := i) (j := jLast) (k := i) (by simp [jLast]; omega)
  rw [Matrix.IsHermitian.eigenvalues₀_congr hadd (hCov.add hV_psd.isHermitian) hDiag] at hle_add
  exact ⟨hlow, by linarith⟩

/-- Sorted-entry form of rank-one interlacing (`App:EigenvaluesEG`, `main.tex:395`): there exists
a permutation `σ : Fin K ≃ Fin K` sorting `p` in non-increasing order (`Antitone (p ∘ σ)`) such
that `p (σ ⟨i + 1, hi⟩) ≤ λ̃_i ≤ p (σ i)` for all `i` with `i + 1 < K`. -/
theorem exists_perm_antitone_interlace_simplexCenteredCov (p : Fin K → ℝ) :
    ∃ σ : Fin K ≃ Fin K,
      Antitone (p ∘ σ) ∧
      ∀ (i : Fin K) (hi : i.1 + 1 < K),
        p (σ ⟨i.1 + 1, hi⟩) ≤
            (simplexCenteredCov_isHermitian p).eigenvalues₀ ⟨i.1, by simp [i.2]⟩ ∧
          (simplexCenteredCov_isHermitian p).eigenvalues₀ ⟨i.1, by simp [i.2]⟩ ≤ p (σ i) := by
  let σ : Fin K ≃ Fin K := Tuple.sortDesc p
  have hanti : Antitone (p ∘ σ) := Tuple.antitone_sortDesc p
  let hDiag : (Matrix.diagonal p).IsHermitian := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℝ) p
  let hDiag' : (Matrix.diagonal (p ∘ σ)).IsHermitian :=
    Matrix.isHermitian_diagonal_ofReal (𝕜 := ℝ) (p ∘ σ)
  have hreindex : (Matrix.diagonal p).reindex σ.symm σ.symm = Matrix.diagonal (p ∘ σ) := by
    ext a b
    simp [Matrix.reindex_apply, Matrix.diagonal_apply, σ.injective.eq_iff]
  have hDiag_eq : ∀ j : Fin K,
      hDiag.eigenvalues₀ ⟨j.1, by simp [j.2]⟩ = p (σ j) := fun j ↦ by
    have hr := hDiag.eigenvalues₀_reindex σ.symm ⟨j.1, by simp [j.2]⟩
    rw [Matrix.IsHermitian.eigenvalues₀_congr hreindex (hDiag.reindex σ.symm) hDiag',
      Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone (𝕜 := ℝ) hanti] at hr
    simpa using hr.symm
  refine ⟨σ, hanti, fun i hi ↦ ?_⟩
  have hinter := simplexCenteredCov_eigenvalues₀_interlace_diagonal p hDiag
    ⟨i.1, by simp [i.2]⟩ hi
  rwa [hDiag_eq ⟨i.1 + 1, hi⟩, hDiag_eq i] at hinter

private lemma isSimplexWeightOn_uniform (hK : 1 ≤ K) :
    (Finset.univ : Finset (Fin K)).IsSimplexWeightOn (fun _ : Fin K ↦ (K : ℝ)⁻¹) := by
  refine ⟨fun _ _ ↦ by positivity, ?_⟩
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, Fintype.card_fin, mul_inv_cancel₀ hKne]

/-- Complete decreasing spectrum of `simplexCenteredCov u` for the uniform distribution
`u = fun _ : Fin K ↦ (K : ℝ)⁻¹` (`K ≥ 2`): all `K - 1` top eigenvalues equal `(K : ℝ)⁻¹` (squeezed
between the diagonal entries of `diag(u)` via rank-one interlacing), and the last eigenvalue is
`0`. -/
theorem simplexCenteredCov_uniform_eigenvalues₀ (hK : 2 ≤ K)
    (i : Fin (Fintype.card (Fin K))) :
    let u : Fin K → ℝ := fun _ ↦ (K : ℝ)⁻¹
    (simplexCenteredCov_isHermitian u).eigenvalues₀ i =
      if i.1 < K - 1 then (K : ℝ)⁻¹ else 0 := by
  intro u
  split_ifs with hi
  · let hDiag : (Matrix.diagonal u).IsHermitian := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℝ) u
    have hDiag_eq : ∀ j : Fin (Fintype.card (Fin K)), hDiag.eigenvalues₀ j = (K : ℝ)⁻¹ := fun j ↦
      Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone (𝕜 := ℝ) (fun _ _ _ ↦ le_rfl) j
    have hinter := simplexCenteredCov_eigenvalues₀_interlace_diagonal u hDiag i (by omega)
    rw [hDiag_eq, hDiag_eq] at hinter
    exact le_antisymm hinter.2 hinter.1
  · have hi_eq : i = ⟨K - 1, by simp; omega⟩ := by
      have hi_lt : i.1 < K := by simpa using i.2
      exact Fin.ext (by dsimp; omega)
    rw [hi_eq]
    exact simplexCenteredCov_eigenvalues₀_last_eq_zero (by omega)
      (isSimplexWeightOn_uniform (by omega))

/-- Exact value of the `K - 1` outlying eigenvalues of `expectedG` for the uniform distribution
`u_k = 1 / K` (`App:EigenvaluesEG`, `main.tex:391,395`): for `i.1 < K - 1`,
`λ_i(𝔼_e G_*) = (1 - K⁻¹) * σ_e ^ 2 + d * σ_c ^ 2 * K⁻¹`. -/
theorem expectedG_uniform_eigenvalues₀_of_lt (hK : 2 ≤ K) (hKd : K ≤ d) (hd : 0 < d)
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (σ_c σ_e : ℝ)
    (horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0)
    (hnorm : ∀ k : Fin K, ‖c k‖ ^ 2 = (d : ℝ) * σ_c ^ 2)
    (i : Fin (Fintype.card (Fin d))) (hi : i.1 < K - 1) :
    let u : Fin K → ℝ := fun _ ↦ (K : ℝ)⁻¹
    (expectedG_isHermitian (meanMatrix c) (simplexCenteredCov_isHermitian u) σ_e).eigenvalues₀ i =
      (1 - (K : ℝ)⁻¹) * σ_e ^ 2 + (d : ℝ) * σ_c ^ 2 * (K : ℝ)⁻¹ := by
  intro u
  have hu : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn u :=
    isSimplexWeightOn_uniform (by omega)
  rw [expectedG_simplexCenteredCov_eigenvalues₀_of_lt
    hKd hd c hu σ_c σ_e horth hnorm i (by omega)]
  have hsum_sq : ∑ k : Fin K, u k ^ 2 = (K : ℝ)⁻¹ := by
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKne]
  have heig : (simplexCenteredCov_isHermitian u).eigenvalues₀ ⟨i.1, by simp; omega⟩ =
      (K : ℝ)⁻¹ := by
    have h := simplexCenteredCov_uniform_eigenvalues₀ hK ⟨i.1, by simp; omega⟩
    simpa [u, hi] using h
  rw [hsum_sq, heig]

/-- Concrete `Fin 2` counterexample documenting the prose slip in `main.tex:395`
(`README.md#formalization-notes`):
for `d = 2`, `K = 2`, `σ_c = 1`, `σ_e = 1`, orthogonal class means `c` with `‖c k‖ ^ 2 = 2`, and
uniform `u_k = 1 / 2`, the top outlying eigenvalue of `expectedG` is `3 / 2 ≠ 1 / 2`. -/
theorem exists_counterexample_uniform_expectedG_eigenvalue :
    let u : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
    ∃ c : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0) ∧
      (∀ k : Fin 2, ‖c k‖ ^ 2 = (2 : ℝ) * (1 : ℝ) ^ 2) ∧
      (expectedG_isHermitian (meanMatrix c) (simplexCenteredCov_isHermitian u) 1).eigenvalues₀
          ⟨0, by simp⟩ = 3 / 2 ∧
      (expectedG_isHermitian (meanMatrix c) (simplexCenteredCov_isHermitian u) 1).eigenvalues₀
          ⟨0, by simp⟩ ≠ (2 : ℝ)⁻¹ := by
  intro u
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ Real.sqrt 2 • e k
  have horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0 := by
    intro k₁ k₂ hne
    simp [c, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal k₁ k₂, hne]
  have hnorm : ∀ k : Fin 2, ‖c k‖ ^ 2 = (2 : ℝ) * (1 : ℝ) ^ 2 := by
    intro k
    simp [c, norm_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), e.orthonormal.1 k]
  have htop :
      (expectedG_isHermitian (meanMatrix c) (simplexCenteredCov_isHermitian u) 1).eigenvalues₀
        ⟨0, by simp⟩ = 3 / 2 := by
    have h := expectedG_uniform_eigenvalues₀_of_lt (K := 2) (d := 2) le_rfl le_rfl (by omega)
      c 1 1 horth hnorm ⟨0, by simp⟩ (by simp)
    dsimp [u] at h ⊢
    linarith
  exact ⟨c, horth, hnorm, htop, by rw [htop]; norm_num⟩

end RankOneInterlacingAndUniform

/-! ### 3. Cold-Softmax Family `coldDist` and Limiting Behavior (`App:Limit`) -/

section ColdSoftmaxLimits

/-- The `S`-support cold-softmax family `p(S, ε)` on `Fin K` (`App:Limit`, `main.tex:399`):
`p_k = ε` for the first `S - 1` classes (`k.1 + 1 < S`), `p_S = 1 - (S - 1) * ε` at `k.1 + 1 = S`,
and `0` otherwise. -/
def coldDist (K S : ℕ) (ε : ℝ) (k : Fin K) : ℝ :=
  if k.1 + 1 < S then ε else if k.1 + 1 = S then 1 - ((S : ℝ) - 1) * ε else 0

theorem coldDist_def (K S : ℕ) (ε : ℝ) :
    coldDist K S ε = fun k ↦
      if k.1 + 1 < S then ε else if k.1 + 1 = S then 1 - ((S : ℝ) - 1) * ε else 0 := by
  unfold coldDist
  rfl

@[simp, grind =]
theorem coldDist_apply (K S : ℕ) (ε : ℝ) (k : Fin K) :
    coldDist K S ε k =
      if k.1 + 1 < S then ε else if k.1 + 1 = S then 1 - ((S : ℝ) - 1) * ε else 0 := by
  rw [coldDist_def]

private lemma sum_comp_coldDist {K S : ℕ} (hS : 1 ≤ S) (hSK : S ≤ K) (ε : ℝ) (f : ℝ → ℝ) :
    ∑ k : Fin K, f (coldDist K S ε k) =
      ((S : ℝ) - 1) * f ε + f (1 - ((S : ℝ) - 1) * ε) + ((K : ℝ) - S) * f 0 := by
  let kS : Fin K := ⟨S - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ f (coldDist K S ε k)) (Finset.mem_univ kS)]
  have hkS : f (coldDist K S ε kS) = f (1 - ((S : ℝ) - 1) * ε) := by
    have h2 : kS.1 + 1 = S := by dsimp [kS]; omega
    simp [coldDist_apply, h2]
  let E : Finset (Fin K) := Finset.univ.erase kS
  rw [show Finset.univ.erase kS = E from rfl,
    ← Finset.sum_filter_add_sum_filter_not E (fun k : Fin K ↦ k.1 + 1 < S)]
  have hE1_eq : E.filter (fun k : Fin K ↦ k.1 + 1 < S) =
      Finset.image (Fin.castLE (by omega : S - 1 ≤ K)) (Finset.univ : Finset (Fin (S - 1))) := by
    ext k
    simp only [Finset.mem_filter, E, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_image]
    constructor
    · intro ⟨_, hlt⟩
      exact ⟨⟨k.1, by omega⟩, trivial, Fin.ext rfl⟩
    · rintro ⟨j, _, rfl⟩
      refine ⟨fun h ↦ ?_, by simp; omega⟩
      have hjv := congrArg Fin.val h
      dsimp [kS] at hjv
      omega
  have hE1_card : (E.filter (fun k : Fin K ↦ k.1 + 1 < S)).card = S - 1 := by
    rw [hE1_eq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  have hE_card : E.card = K - 1 := by
    simp [E, Finset.card_erase_of_mem]
  have hE2_card : (E.filter (fun k : Fin K ↦ ¬ (k.1 + 1 < S))).card = K - S := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := E) (p := fun k : Fin K ↦ k.1 + 1 < S)
    omega
  have hsum1 : ∑ k ∈ E.filter (fun k : Fin K ↦ k.1 + 1 < S), f (coldDist K S ε k) =
      ((S : ℝ) - 1) * f ε := by
    have hval : ∀ k ∈ E.filter (fun k : Fin K ↦ k.1 + 1 < S), f (coldDist K S ε k) = f ε := by
      intro k hk
      have hlt : k.1 + 1 < S := (Finset.mem_filter.mp hk).2
      simp [coldDist_apply, hlt]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hE1_card, nsmul_eq_mul,
      Nat.cast_sub hS, Nat.cast_one]
  have hsum2 : ∑ k ∈ E.filter (fun k : Fin K ↦ ¬ (k.1 + 1 < S)), f (coldDist K S ε k) =
      ((K : ℝ) - S) * f 0 := by
    have hval : ∀ k ∈ E.filter (fun k : Fin K ↦ ¬ (k.1 + 1 < S)), f (coldDist K S ε k) = f 0 := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkE, hnlt⟩
      have hne : k ≠ kS := (Finset.mem_erase.mp hkE).1
      have hneS : k.1 + 1 ≠ S := fun h ↦ hne (Fin.ext (by dsimp [kS]; omega))
      simp [coldDist_apply, hnlt, hneS]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hE2_card, nsmul_eq_mul, Nat.cast_sub hSK]
  rw [hkS, hsum1, hsum2]
  ring

/-- When `2 ≤ S`, `S ≤ K`, `0 < ε`, and `((S : ℝ) - 1) * ε < 1`, `coldDist K S ε` is a valid
probability vector on the `K`-simplex. -/
theorem coldDist_isSimplexWeight {K S : ℕ} (hS : 2 ≤ S) (hSK : S ≤ K) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ((S : ℝ) - 1) * ε < 1) :
    (Finset.univ : Finset (Fin K)).IsSimplexWeightOn (coldDist K S ε) := by
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · rw [coldDist_apply]
    split_ifs
    · exact hε.le
    · linarith
    · exact le_rfl
  · have hsum := sum_comp_coldDist (by omega) hSK ε (fun x ↦ x)
    linarith

/-- When `2 ≤ S`, `S ≤ K`, `0 < ε`, and `((S : ℝ) - 1) * ε < 1`, `coldDist K S ε` has `S ≥ 2`
strictly positive coordinates in `(0, 1)` and is therefore not one-hot. -/
theorem coldDist_ne_oneHot {K S : ℕ} (hS : 2 ≤ S) (_hSK : S ≤ K) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ((S : ℝ) - 1) * ε < 1) (c : Fin K) :
    coldDist K S ε ≠ Pi.single c 1 := by
  intro heq
  have hc1 : coldDist K S ε c = 1 := by
    simpa using congrFun heq c
  have hS_ge : (1 : ℝ) ≤ (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ S := Nat.ofNat_le_cast.mpr hS
    linarith
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (by nlinarith) hε1
  have hpos_prod : 0 < ((S : ℝ) - 1) * ε := mul_pos (by linarith) hε
  rw [coldDist_apply] at hc1
  split_ifs at hc1 <;> linarith

private lemma den_gammaP_sq_eq_power_sums {K : ℕ} (p : Fin K → ℝ) :
    ∑ k : Fin K, (p k - p k ^ 2) ^ 2 +
        ∑ k : Fin K, ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2 =
      ∑ k : Fin K, p k ^ 2 - 2 * ∑ k : Fin K, p k ^ 3 + (∑ k : Fin K, p k ^ 2) ^ 2 := by
  have hrow : ∀ k : Fin K,
      (p k - p k ^ 2) ^ 2 + ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2 =
        p k ^ 2 - 2 * p k ^ 3 + p k ^ 2 * ∑ c : Fin K, p c ^ 2 := fun k ↦ by
    rw [← Finset.mul_sum]
    have herase : ∑ c ∈ Finset.univ.erase k, p c ^ 2 = (∑ c : Fin K, p c ^ 2) - p k ^ 2 :=
      eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun c ↦ p c ^ 2) (Finset.mem_univ k))
    rw [herase]
    ring
  calc
    ∑ k : Fin K, (p k - p k ^ 2) ^ 2 +
        ∑ k : Fin K, ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2
      = ∑ k : Fin K, ((p k - p k ^ 2) ^ 2 + ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ k : Fin K, (p k ^ 2 - 2 * p k ^ 3 + p k ^ 2 * ∑ c : Fin K, p c ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ hrow k
    _ = ∑ k : Fin K, p k ^ 2 - 2 * ∑ k : Fin K, p k ^ 3 + (∑ k : Fin K, p k ^ 2) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            sq]

/-- Numerator and denominator $\epsilon^2$-expansions of $\Gamma_{p(S,\epsilon)}^2$
(`App:Limit`, `main.tex:407-408`), displaying the leading coefficients $4S^2 - 8S + 4$ and
$S^2 + S - 2$. -/
theorem gammaP_coldDist_num_den_eq {K S : ℕ} (hS : 2 ≤ S) (hSK : S ≤ K) (ε : ℝ) :
    (∑ k : Fin K, coldDist K S ε k - ∑ k : Fin K, coldDist K S ε k ^ 2) ^ 2 =
        ε ^ 2 * ((4 * (S : ℝ) ^ 2 - 8 * (S : ℝ) + 4) -
          4 * (S : ℝ) * ((S : ℝ) - 1) ^ 2 * ε + (S : ℝ) ^ 2 * ((S : ℝ) - 1) ^ 2 * ε ^ 2) ∧
      (∑ k : Fin K, (coldDist K S ε k - coldDist K S ε k ^ 2) ^ 2 +
          ∑ k : Fin K, ∑ c ∈ Finset.univ.erase k,
            coldDist K S ε k ^ 2 * coldDist K S ε c ^ 2) =
        ε ^ 2 * (((S : ℝ) ^ 2 + (S : ℝ) - 2) -
          2 * (S : ℝ) ^ 2 * ((S : ℝ) - 1) * ε + (S : ℝ) ^ 2 * ((S : ℝ) - 1) ^ 2 * ε ^ 2) := by
  have h1 := sum_comp_coldDist (by omega) hSK ε (fun x ↦ x)
  have h2 := sum_comp_coldDist (by omega) hSK ε (fun x ↦ x ^ 2)
  have h3 := sum_comp_coldDist (by omega) hSK ε (fun x ↦ x ^ 3)
  rw [den_gammaP_sq_eq_power_sums, h1, h2, h3]
  constructor <;> ring

/-- Exact rational identity for $\Gamma_{p(S,\epsilon)}^2$ (`App:Limit`, `main.tex:407-408`):
for `2 ≤ S ≤ K`, `0 < ε`, and `(S - 1) * ε < 1`, both numerator and denominator are strictly
positive and
$$\Gamma_{p(S,\epsilon)}^2 = \frac{(S - 1)(2 - S\epsilon)^2}{(S + 2) - 2S^2\epsilon +
  (S - 1)S^2\epsilon^2}.$$ -/
theorem gammaP_sq_coldDist_eq {K S : ℕ} (hS : 2 ≤ S) (hSK : S ≤ K) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ((S : ℝ) - 1) * ε < 1) :
    gammaP (coldDist K S ε) ^ 2 =
      (((S : ℝ) - 1) * (2 - (S : ℝ) * ε) ^ 2) /
        (((S : ℝ) + 2) - 2 * (S : ℝ) ^ 2 * ε + ((S : ℝ) - 1) * (S : ℝ) ^ 2 * ε ^ 2) := by
  set p := coldDist K S ε
  have hp_simp := coldDist_isSimplexWeight hS hSK hε hε1
  have hp_ne := coldDist_ne_oneHot hS hSK hε hε1
  have hcov_ne : simplexCenteredCov p ≠ 0 := simplexCenteredCov_ne_zero_of_ne_oneHot hp_simp hp_ne
  have hS_gt1 : (1 : ℝ) < S := Nat.one_lt_cast.mpr (by omega)
  obtain ⟨hnum, hden⟩ := gammaP_coldDist_num_den_eq hS hSK ε
  have hden_pos : 0 < ∑ k : Fin K, (p k - p k ^ 2) ^ 2 +
      ∑ k : Fin K, ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2 := by
    have hnorm_pos : 0 < ‖simplexCenteredCov p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcov_ne)
    have htr_pos : 0 < (simplexCenteredCov p).trace :=
      trace_simplexCenteredCov_pos_of_ne_oneHot hp_simp hp_ne
    have hgam_pos : 0 < gammaP p ^ 2 := by
      rw [gammaP_def, positiveCurvature_def, div_pow]
      exact div_pos (sq_pos_of_pos htr_pos) hnorm_pos
    rw [gammaP_sq_eq] at hgam_pos
    have hnum_pos : 0 < (∑ k : Fin K, p k - ∑ k : Fin K, p k ^ 2) ^ 2 := by
      rw [← trace_simplexCenteredCov]
      exact sq_pos_of_pos htr_pos
    by_contra! hle
    have hdiv_nonpos : (∑ k : Fin K, p k - ∑ k : Fin K, p k ^ 2) ^ 2 /
        (∑ k : Fin K, (p k - p k ^ 2) ^ 2 +
          ∑ k : Fin K, ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum_pos.le hle
    linarith
  have hden_fac : ∑ k : Fin K, (p k - p k ^ 2) ^ 2 +
      ∑ k : Fin K, ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2 =
      (ε ^ 2 * ((S : ℝ) - 1)) *
        (((S : ℝ) + 2) - 2 * (S : ℝ) ^ 2 * ε + ((S : ℝ) - 1) * (S : ℝ) ^ 2 * ε ^ 2) := by
    rw [hden]; ring
  have hfac_pos : 0 < ε ^ 2 * ((S : ℝ) - 1) := mul_pos (sq_pos_of_pos hε) (by linarith)
  have hq_pos :
      0 < ((S : ℝ) + 2) - 2 * (S : ℝ) ^ 2 * ε + ((S : ℝ) - 1) * (S : ℝ) ^ 2 * ε ^ 2 :=
    pos_of_mul_pos_right (hden_fac ▸ hden_pos) hfac_pos.le
  rw [gammaP_sq_eq, div_eq_div_iff hden_pos.ne' hq_pos.ne', hnum, hden_fac]
  ring

/-- Cold-softmax limit (`App:Limit`, `main.tex:408`): for `2 ≤ S ≤ K`,
$$\lim_{\epsilon \to 0^+} \Gamma_{p(S,\epsilon)}^2 = \frac{4(S - 1)}{S + 2}.$$ -/
theorem tendsto_gammaP_sq_coldDist {K S : ℕ} (hS : 2 ≤ S) (hSK : S ≤ K) :
    Filter.Tendsto (fun ε ↦ gammaP (coldDist K S ε) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * ((S : ℝ) - 1) / ((S : ℝ) + 2))) := by
  have hS1_pos : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ S := Nat.ofNat_le_cast.mpr hS
    linarith
  have hS2_ne : ((S : ℝ) + 2) ≠ 0 := by positivity
  let f : ℝ → ℝ := fun ε ↦
    (((S : ℝ) - 1) * (2 - (S : ℝ) * ε) ^ 2) /
      (((S : ℝ) + 2) - 2 * (S : ℝ) ^ 2 * ε + ((S : ℝ) - 1) * (S : ℝ) ^ 2 * ε ^ 2)
  have hev : f =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ gammaP (coldDist K S ε) ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hS1_pos)] with ε hε
    have hε1 : ((S : ℝ) - 1) * ε < 1 := by
      have hmul := mul_lt_mul_of_pos_left hε.2 hS1_pos
      rwa [mul_inv_cancel₀ hS1_pos.ne'] at hmul
    exact (gammaP_sq_coldDist_eq hS hSK hε.1 hε1).symm
  have hcont : ContinuousAt f 0 := by
    refine ContinuousAt.div ?_ ?_ (by simp [hS2_ne])
    · fun_prop
    · fun_prop
  have hf0 : f 0 = 4 * ((S : ℝ) - 1) / ((S : ℝ) + 2) := by
    dsimp [f]
    ring
  exact (hf0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

/-- Specialization of `tendsto_gammaP_sq_coldDist` to `S = 2` (`App:Limit`, `main.tex:410`):
$\lim_{\epsilon \to 0^+} \Gamma_{p(2,\epsilon)}^2 = 1$. -/
theorem tendsto_gammaP_sq_coldDist_two {K : ℕ} (hK : 2 ≤ K) :
    Filter.Tendsto (fun ε ↦ gammaP (coldDist K 2 ε) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h := tendsto_gammaP_sq_coldDist (K := K) (S := 2) le_rfl hK
  norm_num at h
  exact h

/-- Pre-collapse limit $\lim_{\epsilon \to 0^+} \Gamma_{p(2,\epsilon)} = 1$
(`App:Limit` and `App:PreCollapse`, `main.tex:410,434`). -/
theorem tendsto_gammaP_coldDist_two {K : ℕ} (hK : 2 ≤ K) :
    Filter.Tendsto (fun ε ↦ gammaP (coldDist K 2 ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hsq := tendsto_gammaP_sq_coldDist_two hK
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε1 : ((2 : ℕ) - 1 : ℝ) * ε < 1 := by norm_num; exact hε.2
  have hp := coldDist_isSimplexWeight le_rfl hK hε.1 hε1
  have hnn : 0 ≤ gammaP (coldDist K 2 ε) := by
    rw [gammaP_def]
    exact positiveCurvature_nonneg_of_posSemidef (simplexCenteredCov_posSemidef hp)
  exact Real.sqrt_sq hnn

/-- Specialization of `tendsto_gammaP_sq_coldDist` to `S = 10` (`App:Limit`, `main.tex:410`):
$\lim_{\epsilon \to 0^+} \Gamma_{p(10,\epsilon)}^2 = 3$. -/
theorem tendsto_gammaP_sq_coldDist_ten {K : ℕ} (hK : 10 ≤ K) :
    Filter.Tendsto (fun ε ↦ gammaP (coldDist K 10 ε) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) := by
  have h := tendsto_gammaP_sq_coldDist (K := K) (S := 10) (by omega) hK
  norm_num at h
  exact h

private lemma coldDist_two_apply_val {K : ℕ} (ε : ℝ) (i : Fin K) :
    coldDist K 2 ε i = if i.1 = 0 then ε else if i.1 = 1 then 1 - ε else 0 := by
  rw [coldDist_apply]
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · simp [hi0]
  · rcases eq_or_ne i.1 1 with hi1 | hi1
    · simp [hi1]; ring
    · have h1 : ¬ (i.1 + 1 < 2) := by omega
      have h2 : i.1 + 1 ≠ 2 := by omega
      simp [hi0, hi1, h1, h2]

/-- Exact rank-one outer-product formula for `simplexCenteredCov (coldDist K 2 ε)` (`App:Limit`,
`main.tex:412-420`): for `2 ≤ K`,
$\mathrm{diag}(p(2,\epsilon)) - p(2,\epsilon)p(2,\epsilon)^\top =
  \epsilon(1 - \epsilon)(e_0 - e_1)(e_0 - e_1)^\top$. -/
theorem simplexCenteredCov_coldDist_two {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) :
    let v : Fin K → ℝ :=
      Pi.single (⟨0, by omega⟩ : Fin K) 1 - Pi.single (⟨1, by omega⟩ : Fin K) 1
    simplexCenteredCov (coldDist K 2 ε) = (ε * (1 - ε)) • Matrix.vecMulVec v v := by
  intro v
  have hv_val : ∀ i : Fin K, v i = if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0 := by
    intro i
    dsimp [v]
    simp only [Pi.single_apply, Fin.ext_iff]
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · simp [hi0]
    · rcases eq_or_ne i.1 1 with hi1 | hi1
      · simp [hi1]
      · simp [hi0, hi1]
  ext i j
  rw [simplexCenteredCov_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    coldDist_two_apply_val, coldDist_two_apply_val, hv_val i, hv_val j]
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rcases eq_or_ne j.1 0 with hj0 | hj0
    · have hij : i = j := Fin.ext (hi0.trans hj0.symm)
      simp [hj0, hij]; ring
    · rcases eq_or_ne j.1 1 with hj1 | hj1
      · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
        simp [hi0, hj1, hij]
      · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
        simp [hi0, hj0, hj1, hij]
  · rcases eq_or_ne i.1 1 with hi1 | hi1
    · rcases eq_or_ne j.1 0 with hj0 | hj0
      · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
        simp [hi1, hj0, hij]; ring
      · rcases eq_or_ne j.1 1 with hj1 | hj1
        · have hij : i = j := Fin.ext (hi1.trans hj1.symm)
          simp [hj1, hij]; ring
        · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
          simp [hi1, hj0, hj1, hij]
    · simp [hi0, hi1]

private lemma dotProduct_e0_sub_e1_self {K : ℕ} (hK : 2 ≤ K) :
    let v : Fin K → ℝ :=
      Pi.single (⟨0, by omega⟩ : Fin K) 1 - Pi.single (⟨1, by omega⟩ : Fin K) 1
    v ⬝ᵥ v = 2 := by
  intro v
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨1, by omega⟩
  have hk01 : k₁ ≠ k₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
  rw [dotProduct, ← Finset.add_sum_erase Finset.univ (fun k ↦ v k * v k) (Finset.mem_univ k₀),
    ← Finset.add_sum_erase (Finset.univ.erase k₀) (fun k ↦ v k * v k)
      (Finset.mem_erase.mpr ⟨hk01, Finset.mem_univ k₁⟩)]
  have hv0 : v k₀ = 1 := by simp [v, k₀, k₁, hk01.symm]
  have hv1 : v k₁ = -1 := by simp [v, k₀, k₁, hk01]
  have hrest : ∑ k ∈ (Finset.univ.erase k₀).erase k₁, v k * v k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hk1, hk0'⟩
    have hk0 : k ≠ k₀ := (Finset.mem_erase.mp hk0').1
    simp [v, k₀, k₁, hk0, hk1]
  rw [hv0, hv1, hrest]
  norm_num

private lemma vecMulVec_mulVec_self {K : ℕ} (v : Fin K → ℝ) :
    Matrix.vecMulVec v v *ᵥ v = (v ⬝ᵥ v) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ k : Fin K, v i * v k * v k = v i * ∑ k : Fin K, v k * v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : Fin K, v k * v k) * v i := mul_comm _ _

private lemma smul_vecMulVec_e0_sub_e1_eigenvalues₀ {K : ℕ} (hK : 2 ≤ K) {c : ℝ} (hc : 0 ≤ c)
    (hM : (c • Matrix.vecMulVec
      (Pi.single (M := fun _ : Fin K ↦ ℝ) ⟨0, by omega⟩ 1 -
        Pi.single (M := fun _ : Fin K ↦ ℝ) ⟨1, by omega⟩ 1)
      (Pi.single (M := fun _ : Fin K ↦ ℝ) ⟨0, by omega⟩ 1 -
        Pi.single (M := fun _ : Fin K ↦ ℝ) ⟨1, by omega⟩ 1)).IsHermitian)
    (i : Fin (Fintype.card (Fin K))) :
    hM.eigenvalues₀ i = if i.1 = 0 then 2 * c else 0 := by
  let v : Fin K → ℝ :=
    Pi.single (M := fun _ : Fin K ↦ ℝ) ⟨0, by omega⟩ 1 -
      Pi.single (M := fun _ : Fin K ↦ ℝ) ⟨1, by omega⟩ 1
  have hv_psd : (Matrix.vecMulVec v v).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  have hM_psd : (c • Matrix.vecMulVec v v).PosSemidef := hv_psd.smul hc
  have hsmul_eq : c • Matrix.vecMulVec v v = Matrix.vecMulVec (c • v) v := by
    ext a b
    simp [Matrix.vecMulVec_apply, mul_assoc]
  have hrank : (c • Matrix.vecMulVec v v).rank ≤ 1 := by
    rw [hsmul_eq]
    exact Matrix.rank_vecMulVec_le (c • v) v
  have hzero_ge1 : ∀ j : Fin (Fintype.card (Fin K)), 1 ≤ j.1 →
      hM_psd.isHermitian.eigenvalues₀ j = 0 := fun j hj ↦
    hM_psd.eigenvalues₀_eq_zero_of_rank_le hrank j hj
  rw [Matrix.IsHermitian.eigenvalues₀_congr rfl hM hM_psd.isHermitian]
  split_ifs with hi0
  · have htr_val : (c • Matrix.vecMulVec v v).trace = 2 * c := by
      have hv_tr : (Matrix.vecMulVec v v).trace = v ⬝ᵥ v := by
        simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
      rw [Matrix.trace_smul, hv_tr, dotProduct_e0_sub_e1_self hK, smul_eq_mul, mul_comm]
    have htr_eig := hM_psd.isHermitian.trace_eq_sum_eigenvalues
    let eqv : Fin (Fintype.card (Fin K)) ≃ Fin K :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin K)))
    rw [← Equiv.sum_comp eqv] at htr_eig
    simp_rw [eqv, hM_psd.isHermitian.eigenvalues_apply_equivOfCardEq,
      RCLike.ofReal_real_eq_id, id_eq] at htr_eig
    have hsum_eq : ∑ j : Fin (Fintype.card (Fin K)), hM_psd.isHermitian.eigenvalues₀ j =
        hM_psd.isHermitian.eigenvalues₀ i := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_)
        (fun hmem ↦ absurd (Finset.mem_univ i) hmem)
      have hj1 : 1 ≤ j.1 := by
        have hne : j.1 ≠ 0 := fun h0 ↦ hji (Fin.ext (h0.trans hi0.symm))
        omega
      exact hzero_ge1 j hj1
    rw [hsum_eq, htr_val] at htr_eig
    exact htr_eig.symm
  · exact hzero_ge1 i (by omega)

/-- Exact eigenvector identity for `simplexCenteredCov (coldDist K 2 ε)`:
`e₀ - e₁` is an eigenvector with eigenvalue `2 * ε * (1 - ε)`. -/
theorem simplexCenteredCov_coldDist_two_mulVec {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) :
    let v : Fin K → ℝ :=
      Pi.single (⟨0, by omega⟩ : Fin K) 1 - Pi.single (⟨1, by omega⟩ : Fin K) 1
    simplexCenteredCov (coldDist K 2 ε) *ᵥ v = (2 * ε * (1 - ε)) • v := by
  intro v
  rw [simplexCenteredCov_coldDist_two hK ε, Matrix.smul_mulVec, vecMulVec_mulVec_self,
    dotProduct_e0_sub_e1_self hK, smul_smul]
  congr 1
  ring

/-- Complete decreasing spectrum of `simplexCenteredCov (coldDist K 2 ε)` (`App:Limit`,
`main.tex:412-422`): for `2 ≤ K` and `0 ≤ ε ≤ 1`, the top eigenvalue is `2 * ε * (1 - ε)` and all
remaining `K - 1` eigenvalues are `0`. -/
theorem simplexCenteredCov_coldDist_two_eigenvalues₀ {K : ℕ} (hK : 2 ≤ K) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin (Fintype.card (Fin K))) :
    (simplexCenteredCov_isHermitian (coldDist K 2 ε)).eigenvalues₀ i =
      if i.1 = 0 then 2 * ε * (1 - ε) else 0 := by
  let v : Fin K → ℝ :=
    Pi.single (⟨0, by omega⟩ : Fin K) 1 - Pi.single (⟨1, by omega⟩ : Fin K) 1
  have hc : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (sub_nonneg.mpr hε1)
  have hM : ((ε * (1 - ε)) • Matrix.vecMulVec v v).IsHermitian := by
    rw [← simplexCenteredCov_coldDist_two hK ε]
    exact simplexCenteredCov_isHermitian (coldDist K 2 ε)
  rw [Matrix.IsHermitian.eigenvalues₀_congr (simplexCenteredCov_coldDist_two hK ε)
      (simplexCenteredCov_isHermitian (coldDist K 2 ε)) hM,
    smul_vecMulVec_e0_sub_e1_eigenvalues₀ hK hc hM i]
  split_ifs <;> ring

/-- Leading $O(\epsilon)$ approximation of `simplexCenteredCov (coldDist K 2 ε)` (`App:Limit`,
`main.tex:414-422`): `ε • vecMulVec (e₀ - e₁) (e₀ - e₁)` has eigenvector `e₀ - e₁` with
eigenvalue `2 * ε`, remaining `K - 1` eigenvalues `0` (for `0 ≤ ε`), and Frobenius remainder norm
`2 * ε ^ 2`. -/
theorem coldDist_two_leading_eigenvalues₀ {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε) :
    let v : Fin K → ℝ :=
      Pi.single (⟨0, by omega⟩ : Fin K) 1 - Pi.single (⟨1, by omega⟩ : Fin K) 1
    let L : Matrix (Fin K) (Fin K) ℝ := ε • Matrix.vecMulVec v v
    L *ᵥ v = (2 * ε) • v ∧
      ‖simplexCenteredCov (coldDist K 2 ε) - L‖ = 2 * ε ^ 2 ∧
      ∀ (hL : L.IsHermitian) (i : Fin (Fintype.card (Fin K))),
        hL.eigenvalues₀ i = if i.1 = 0 then 2 * ε else 0 := by
  intro v L
  refine ⟨?_, ?_, fun hL i ↦ smul_vecMulVec_e0_sub_e1_eigenvalues₀ hK hε hL i⟩
  · dsimp [L]
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_self, dotProduct_e0_sub_e1_self hK, smul_smul,
      mul_comm]
  · have hdiff : simplexCenteredCov (coldDist K 2 ε) - L = -(ε ^ 2 • Matrix.vecMulVec v v) := by
      dsimp [L]
      rw [simplexCenteredCov_coldDist_two hK ε, ← sub_smul]
      have hsc : ε * (1 - ε) - ε = -(ε ^ 2) := by ring
      rw [hsc, neg_smul]
    have hv_herm : (Matrix.vecMulVec v v).IsHermitian :=
      (by simpa using Matrix.posSemidef_vecMulVec_self_star v :
        (Matrix.vecMulVec v v).PosSemidef).isHermitian
    have hv_sq :
        Matrix.vecMulVec v v * Matrix.vecMulVec v v = (2 : ℝ) • Matrix.vecMulVec v v := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ k : Fin K, v i * v k * (v k * v j)
          = v i * v j * ∑ k : Fin K, v k * v k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = v i * v j * (v ⬝ᵥ v) := rfl
        _ = 2 * (v i * v j) := by rw [dotProduct_e0_sub_e1_self hK]; ring
    have hv_norm : ‖Matrix.vecMulVec v v‖ = 2 := by
      rw [frobenius_norm_eq_sqrt_trace_mul_of_isHermitian hv_herm, hv_sq, Matrix.trace_smul,
        show (Matrix.vecMulVec v v).trace = v ⬝ᵥ v by
          simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct],
        dotProduct_e0_sub_e1_self hK, smul_eq_mul,
        show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg ε), hv_norm, mul_comm]

end ColdSoftmaxLimits

end Papers.arxiv_2402_03579
