module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian L. Cortes, Dario Rocca, Jerome
   Gonthier, Pauline J. Ollitrault, Robert M. Parrish, Gian-Luca R. Anselmetti, Matthias
   Degroote, Nikolaj Moll, Raffaele Santagati, Michael Streif, "Assessing the query complexity
   limits of quantum phase estimation using symmetry aware spectral bounds", arXiv:2403.04737,
   https://arxiv.org/abs/2403.04737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04737.MajoranaDecomp

/-!
# Exact One-Body Sector Spectral Bounds and Fermionic Semi-Norms (Appendix A.2.1)

This module formalizes Eqs. (A.11)–(A.13) (`main.tex:459-473`) of Cortes et al., arXiv:2403.04737:
exact one-body symmetry-sector spectral range `(1/2) Δ_μ^(1body)`, exact fermionic semi-norm
`‖H_1body‖_μ`, closed-shell equality and open-shell counterexample for Eq. (A.12), and the
non-traceless Majorana counterexample together with three sharp repairs for Eq. (A.13).

## Main definitions

- `Papers.arxiv_2403_04737.eqA12Rhs`: RHS of Eq. (A.12) (`main.tex:465`).
- `Papers.arxiv_2403_04737.maxAbsFin`: `max_k |λ_k|` on `Fin N`.

## Main results

- `Papers.arxiv_2403_04737.half_sectorSpectralRange_majoranaOneBody`: exact Eq. (A.11).
- `Papers.arxiv_2403_04737.sectorFermionicSeminorm_majoranaOneBody_closedShell` and
  `majoranaOneBody_eqA12_counterexample`: Eq. (A.12) analysis.
- `Papers.arxiv_2403_04737.majoranaOneBody_eqA13_counterexample`,
  `half_sectorSpectralRange_majoranaOneBody_le`, `sectorFermionicSeminorm_electronicOneBody_le`,
  and `sectorFermionicSeminorm_majoranaOneBody_le_of_trace_zero`: Eq. (A.13) repairs.
-/

public section

namespace Papers.arxiv_2403_04737

open scoped InnerProductSpace Matrix

variable {N : ℕ}

section ExactOneBodySpectrum

/-- Unitary orbital-rotation conjugation preserves sector spectral max, min, range, and
fermionic semi-norm. -/
private lemma sector_spectrum_conj_orbitalRotation {K : Matrix (Fin N) (Fin N) ℂ} (hK : Kᴴ = -K)
    {A : FockSpace N →L[ℂ] FockSpace N} (hAsa : IsSelfAdjoint A)
    (hAbd : (spinNumberDecomp N).IsBlockDiagonal A) (μ : Fin (N + 1) × Fin (N + 1)) :
    let G := orbitalRotation K
    let B := star G ∘L A ∘L G
    have hBbd : (spinNumberDecomp N).IsBlockDiagonal B := by
      have hGbd := isBlockDiagonal_orbitalRotation K
      have hGstar_bd : (spinNumberDecomp N).IsBlockDiagonal (star G) := by
        dsimp [G]; rw [star_orbitalRotation hK]; exact isBlockDiagonal_orbitalRotation (-K)
      exact (spinNumberDecomp N).isBlockDiagonal_comp hGstar_bd
        ((spinNumberDecomp N).isBlockDiagonal_comp hAbd hGbd)
    (spinNumberDecomp N).sectorSpectralMax B hBbd μ =
      (spinNumberDecomp N).sectorSpectralMax A hAbd μ ∧
    (spinNumberDecomp N).sectorSpectralMin B hBbd μ =
      (spinNumberDecomp N).sectorSpectralMin A hAbd μ ∧
    (spinNumberDecomp N).sectorSpectralRange B hBbd μ =
      (spinNumberDecomp N).sectorSpectralRange A hAbd μ ∧
    (spinNumberDecomp N).sectorFermionicSeminorm B hBbd μ =
      (spinNumberDecomp N).sectorFermionicSeminorm A hAbd μ := by
  intro G B hBbd
  have := (spinNumberDecomp N).complete μ
  have := (spinNumberDecomp N).nontrivial μ
  have hGbd := isBlockDiagonal_orbitalRotation K
  have hGstar_bd : (spinNumberDecomp N).IsBlockDiagonal (star G) := by
    dsimp [G]; rw [star_orbitalRotation hK]; exact isBlockDiagonal_orbitalRotation (-K)
  let Gμ : (spinNumberDecomp N).sector μ →L[ℂ] (spinNumberDecomp N).sector μ :=
    (spinNumberDecomp N).sectorBlock G hGbd μ
  let Gsμ : (spinNumberDecomp N).sector μ →L[ℂ] (spinNumberDecomp N).sector μ :=
    (spinNumberDecomp N).sectorBlock (star G) hGstar_bd μ
  have hstar_Gμ : star Gμ = Gsμ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff Gsμ Gμ).mpr fun x y ↦ ?_).symm
    rw [Submodule.coe_inner, Submodule.coe_inner]
    dsimp only [Gμ, Gsμ]
    rw [SymmetryDecomposition.coe_sectorBlock_apply, SymmetryDecomposition.coe_sectorBlock_apply,
      ← ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hG_unit : G ∈ unitary (FockSpace N →L[ℂ] FockSpace N) := orbitalRotation_mem_unitary hK
  have hGμ_unit : Gμ ∈ unitary ((spinNumberDecomp N).sector μ →L[ℂ]
      (spinNumberDecomp N).sector μ) := by
    rw [Unitary.mem_iff, hstar_Gμ]
    constructor
    · refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      rw [mul_apply_eq_comp]
      dsimp only [Gsμ, Gμ]
      rw [SymmetryDecomposition.coe_sectorBlock_apply, SymmetryDecomposition.coe_sectorBlock_apply]
      change (star G * G) (x : FockSpace N) = (x : FockSpace N)
      rw [(Unitary.mem_iff.mp hG_unit).1]; rfl
    · refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      rw [mul_apply_eq_comp]
      dsimp only [Gμ, Gsμ]
      rw [SymmetryDecomposition.coe_sectorBlock_apply, SymmetryDecomposition.coe_sectorBlock_apply]
      change (G * star G) (x : FockSpace N) = (x : FockSpace N)
      rw [(Unitary.mem_iff.mp hG_unit).2]; rfl
  have hblk : (spinNumberDecomp N).sectorBlock B hBbd μ =
      star Gμ ∘L (spinNumberDecomp N).sectorBlock A hAbd μ ∘L Gμ := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    simp only [hstar_Gμ, B, Gsμ, Gμ, ContinuousLinearMap.comp_apply,
      SymmetryDecomposition.coe_sectorBlock_apply]
  have hBsa : IsSelfAdjoint B := by
    rw [isSelfAdjoint_iff]
    change star (star G * (A * G)) = star G * (A * G)
    rw [star_mul, star_mul, star_star, hAsa.star_eq, mul_assoc]
  have hmax : (spinNumberDecomp N).sectorSpectralMax B hBbd μ =
      (spinNumberDecomp N).sectorSpectralMax A hAbd μ := by
    rw [SymmetryDecomposition.sectorSpectralMax_eq, SymmetryDecomposition.sectorSpectralMax_eq,
      hblk]
    exact spectralMax_conj_unitary ((spinNumberDecomp N).sectorBlock A hAbd μ) ⟨Gμ, hGμ_unit⟩
  have hmin : (spinNumberDecomp N).sectorSpectralMin B hBbd μ =
      (spinNumberDecomp N).sectorSpectralMin A hAbd μ := by
    rw [SymmetryDecomposition.sectorSpectralMin_eq, SymmetryDecomposition.sectorSpectralMin_eq,
      hblk]
    exact spectralMin_conj_unitary ((spinNumberDecomp N).sectorBlock A hAbd μ) ⟨Gμ, hGμ_unit⟩
  have hrange : (spinNumberDecomp N).sectorSpectralRange B hBbd μ =
      (spinNumberDecomp N).sectorSpectralRange A hAbd μ := by
    rw [SymmetryDecomposition.sectorSpectralRange_eq, SymmetryDecomposition.sectorSpectralRange_eq,
      hmax, hmin]
  have hsemi : (spinNumberDecomp N).sectorFermionicSeminorm B hBbd μ =
      (spinNumberDecomp N).sectorFermionicSeminorm A hAbd μ := by
    rw [SymmetryDecomposition.sectorFermionicSeminorm_eq,
      SymmetryDecomposition.sectorFermionicSeminorm_eq,
      norm_eq_max_abs_spectralMax_spectralMin
        ((spinNumberDecomp N).isSelfAdjoint_sectorBlock hBsa hBbd μ),
      norm_eq_max_abs_spectralMax_spectralMin
        ((spinNumberDecomp N).isSelfAdjoint_sectorBlock hAsa hAbd μ),
      ← SymmetryDecomposition.sectorSpectralMax_eq, ← SymmetryDecomposition.sectorSpectralMin_eq,
      ← SymmetryDecomposition.sectorSpectralMax_eq, ← SymmetryDecomposition.sectorSpectralMin_eq,
      hmax, hmin]
  exact ⟨hmax, hmin, hrange, hsemi⟩

/-- Combinatorial extrema of `m`-element sums of an ascending sequence `λ : Fin N → ℝ`. -/
private lemma sum_subset_bounds_of_monotone {lam : Fin N → ℝ} (hmono : Monotone lam)
    {S : Finset (Fin N)} {m : ℕ} (hcard : S.card = m) (hm : m ≤ N) :
    (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < m, lam k) ≤ (∑ k ∈ S, lam k) ∧
    (∑ k ∈ S, lam k) ≤ ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - m ≤ k.1, lam k := by
  let L : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ k.1 < m
  let R : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ N - m ≤ k.1
  have hLcard : L.card = m := by
    have hbij : L.card = (Finset.range m).card := by
      refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
      · intro k hk
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro a ha
        rw [Finset.mem_range] at ha
        exact ⟨⟨a, by omega⟩, by simp [L, ha], rfl⟩
    rw [hbij, Finset.card_range]
  have hRcard : R.card = m := by
    have hbij : R.card = (Finset.range m).card := by
      refine Finset.card_bij (fun k _ ↦ k.1 - (N - m)) ?_ ?_ ?_
      · intro k hk
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [Finset.mem_range]
        have := k.2; omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro a ha
        rw [Finset.mem_range] at ha
        refine ⟨⟨N - m + a, by omega⟩, ?_, by dsimp; omega⟩
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  constructor
  · rcases eq_or_lt_of_le hm with rfl | hlt
    · have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      have hLU : L = Finset.univ := Finset.eq_univ_of_card L (by simpa using hLcard)
      change ∑ k ∈ L, lam k ≤ ∑ k ∈ S, lam k
      rw [hSU, hLU]
    · let t : ℝ := lam ⟨m, hlt⟩
      have hdiff_card : (L \ S).card = (S \ L).card := by
        have h1 := Finset.card_sdiff_add_card_inter L S
        have h2 := Finset.card_sdiff_add_card_inter S L
        rw [Finset.inter_comm] at h2
        omega
      have hsplitL : ∑ k ∈ L, lam k = (∑ k ∈ L \ S, lam k) + ∑ k ∈ L ∩ S, lam k := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter L S), Finset.sdiff_union_inter]
      have hsplitS : ∑ k ∈ S, lam k = (∑ k ∈ S \ L, lam k) + ∑ k ∈ S ∩ L, lam k := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S L), Finset.sdiff_union_inter]
      have h1 : ∑ k ∈ L \ S, lam k ≤ (L \ S).card • t := by
        refine Finset.sum_le_card_nsmul (L \ S) lam t fun k hk ↦ ?_
        have hkL := (Finset.mem_sdiff.mp hk).1
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hkL
        exact hmono (show k ≤ ⟨m, hlt⟩ from le_of_lt hkL)
      have h2 : (S \ L).card • t ≤ ∑ k ∈ S \ L, lam k := by
        refine Finset.card_nsmul_le_sum (S \ L) lam t fun k hk ↦ ?_
        have hkL := (Finset.mem_sdiff.mp hk).2
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hkL
        exact hmono (show ⟨m, hlt⟩ ≤ k from hkL)
      change ∑ k ∈ L, lam k ≤ ∑ k ∈ S, lam k
      rw [hsplitL, hsplitS, Finset.inter_comm L S]
      linarith [hdiff_card ▸ h1]
  · rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      have hR0 : R = ∅ := Finset.card_eq_zero.mp hRcard
      change ∑ k ∈ S, lam k ≤ ∑ k ∈ R, lam k
      rw [hS0, hR0]
    · have hlt : N - m < N := by omega
      let t : ℝ := lam ⟨N - m, hlt⟩
      have hdiff_card : (S \ R).card = (R \ S).card := by
        have h1 := Finset.card_sdiff_add_card_inter S R
        have h2 := Finset.card_sdiff_add_card_inter R S
        rw [Finset.inter_comm] at h2
        omega
      have hsplitS : ∑ k ∈ S, lam k = (∑ k ∈ S \ R, lam k) + ∑ k ∈ S ∩ R, lam k := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S R), Finset.sdiff_union_inter]
      have hsplitR : ∑ k ∈ R, lam k = (∑ k ∈ R \ S, lam k) + ∑ k ∈ R ∩ S, lam k := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter R S), Finset.sdiff_union_inter]
      have h1 : ∑ k ∈ S \ R, lam k ≤ (S \ R).card • t := by
        refine Finset.sum_le_card_nsmul (S \ R) lam t fun k hk ↦ ?_
        have hkR := (Finset.mem_sdiff.mp hk).2
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hkR
        exact hmono (show k ≤ ⟨N - m, hlt⟩ from le_of_lt hkR)
      have h2 : (R \ S).card • t ≤ ∑ k ∈ R \ S, lam k := by
        refine Finset.card_nsmul_le_sum (R \ S) lam t fun k hk ↦ ?_
        have hkR := (Finset.mem_sdiff.mp hk).1
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hkR
        exact hmono (show ⟨N - m, hlt⟩ ≤ k from hkR)
      change ∑ k ∈ S, lam k ≤ ∑ k ∈ R, lam k
      rw [hsplitS, hsplitR, Finset.inter_comm S R]
      linarith [hdiff_card ▸ h1]

/-- For any diagonal operator on `FockSpace N` acting on `fockBasis n` with real eigenvalue `e n`,
exact `sectorSpectralMax` and `sectorSpectralMin` on `spinNumberSector N μ` equal the max and min
of `e n` over configurations in sector `μ`. -/
private lemma sector_extrema_of_diag_fockBasis {A : FockSpace N →L[ℂ] FockSpace N}
    (hAsa : IsSelfAdjoint A) (hAbd : (spinNumberDecomp N).IsBlockDiagonal A)
    (e : FockConfig N → ℝ) (he : ∀ n : FockConfig N, A (fockBasis n) = (e n : ℂ) • fockBasis n)
    (μ : Fin (N + 1) × Fin (N + 1)) {lo hi : ℝ}
    (hlo : ∀ n : FockConfig N, alphaCount n = μ.1.1 → betaCount n = μ.2.1 → lo ≤ e n)
    (hhi : ∀ n : FockConfig N, alphaCount n = μ.1.1 → betaCount n = μ.2.1 → e n ≤ hi)
    (nLo nHi : FockConfig N)
    (hnLo : alphaCount nLo = μ.1.1 ∧ betaCount nLo = μ.2.1 ∧ e nLo = lo)
    (hnHi : alphaCount nHi = μ.1.1 ∧ betaCount nHi = μ.2.1 ∧ e nHi = hi) :
    (spinNumberDecomp N).sectorSpectralMin A hAbd μ = lo ∧
    (spinNumberDecomp N).sectorSpectralMax A hAbd μ = hi := by
  have := (spinNumberDecomp N).complete μ
  have := (spinNumberDecomp N).nontrivial μ
  have hblk_sa := (spinNumberDecomp N).isSelfAdjoint_sectorBlock hAsa hAbd μ
  have hquad : ∀ x : (spinNumberDecomp N).sector μ,
      RCLike.re ⟪((spinNumberDecomp N).sectorBlock A hAbd μ) x, x⟫_ℂ =
        ∑ n : FockConfig N, e n * ‖(x : FockSpace N).ofLp n‖ ^ 2 := by
    intro x
    rw [Submodule.coe_inner, SymmetryDecomposition.coe_sectorBlock_apply]
    have hAx : A (x : FockSpace N) =
        ∑ n : FockConfig N, ((x : FockSpace N).ofLp n * (e n : ℂ)) • fockBasis n := by
      conv_lhs => rw [fockSpace_eq_sum_fockBasis (x : FockSpace N)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, he n, smul_smul]
    rw [hAx, sum_inner]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left]
    have h1 : ⟪fockBasis n, (x : FockSpace N)⟫_ℂ = (x : FockSpace N).ofLp n := by
      conv_lhs => rw [fockSpace_eq_sum_fockBasis (x : FockSpace N)]
      rw [inner_sum]
      simp [inner_smul_right, inner_fockBasis]
    rw [h1, (starRingEnd ℂ).map_mul, Complex.conj_ofReal]
    have hnorm : (starRingEnd ℂ) ((x : FockSpace N).ofLp n) * (x : FockSpace N).ofLp n =
        (‖(x : FockSpace N).ofLp n‖ ^ 2 : ℝ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hprod : (starRingEnd ℂ) ((x : FockSpace N).ofLp n) * (e n : ℂ) *
        (x : FockSpace N).ofLp n =
        ((e n * ‖(x : FockSpace N).ofLp n‖ ^ 2 : ℝ) : ℂ) := by
      calc (starRingEnd ℂ) ((x : FockSpace N).ofLp n) * (e n : ℂ) * (x : FockSpace N).ofLp n
          = (e n : ℂ) * ((starRingEnd ℂ) ((x : FockSpace N).ofLp n) *
              (x : FockSpace N).ofLp n) := by ring
        _ = (e n : ℂ) * (‖(x : FockSpace N).ofLp n‖ ^ 2 : ℝ) := by rw [hnorm]
        _ = _ := by push_cast; ring
    rw [hprod]
    exact Complex.ofReal_re _
  have hnorm_sq : ∀ x : (spinNumberDecomp N).sector μ,
      ‖x‖ ^ 2 = ∑ n : FockConfig N, ‖(x : FockSpace N).ofLp n‖ ^ 2 := fun x ↦ by
    change ‖(x : FockSpace N)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
  have hmem : ∀ (n : FockConfig N), alphaCount n = μ.1.1 → betaCount n = μ.2.1 →
      fockBasis n ∈ (spinNumberDecomp N).sector μ := fun n hα hβ ↦ by
    rw [spinNumberDecomp_sector]
    exact fockBasis_mem_spinNumberSector n μ hα hβ
  have hray_basis : ∀ (n : FockConfig N) (hα : alphaCount n = μ.1.1) (hβ : betaCount n = μ.2.1),
      ((spinNumberDecomp N).sectorBlock A hAbd μ).rayleighQuotient ⟨fockBasis n, hmem n hα hβ⟩ =
        e n := by
    intro n hα hβ
    unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
    rw [hquad, hnorm_sq]
    have h1 : ∀ x : FockConfig N,
        ‖(fockBasis n).ofLp x‖ ^ 2 = if x = n then (1 : ℝ) else 0 := fun x ↦ by
      by_cases hx : x = n <;> simp [fockBasis_ofLp, hx]
    simp [h1]
  have hne_basis : ∀ (n : FockConfig N) (hα : alphaCount n = μ.1.1) (hβ : betaCount n = μ.2.1),
      (⟨fockBasis n, hmem n hα hβ⟩ : (spinNumberDecomp N).sector μ) ≠ 0 := fun n hα hβ h0 ↦ by
    have hv : fockBasis n = 0 := congrArg Subtype.val h0
    have hn := norm_fockBasis n
    rw [hv, norm_zero] at hn
    norm_num at hn
  have hmin : (spinNumberDecomp N).sectorSpectralMin A hAbd μ = lo := by
    rw [SymmetryDecomposition.sectorSpectralMin_eq]
    apply le_antisymm
    · have h := spectralMin_le_rayleighQuotient hblk_sa (hne_basis nLo hnLo.1 hnLo.2.1)
      rw [hray_basis nLo hnLo.1 hnLo.2.1, hnLo.2.2] at h
      exact h
    · rw [spectralMin_eq_iInf_rayleighQuotient hblk_sa]
      obtain ⟨y₀, hy₀⟩ := exists_ne (0 : (spinNumberDecomp N).sector μ)
      have : Nonempty {x : (spinNumberDecomp N).sector μ // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
      refine le_ciInf fun ⟨x, hx0⟩ ↦ ?_
      unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
      rw [hquad x, hnorm_sq x]
      have hpos : 0 < ∑ n : FockConfig N, ‖(x : FockSpace N).ofLp n‖ ^ 2 := by
        rw [← hnorm_sq x]; exact pow_pos (norm_pos_iff.mpr hx0) 2
      rw [le_div_iff₀ hpos, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      by_cases hsec : alphaCount n = μ.1.1 ∧ betaCount n = μ.2.1
      · exact mul_le_mul_of_nonneg_right (hlo n hsec.1 hsec.2) (sq_nonneg _)
      · have hxmem : (x : FockSpace N) ∈ spinNumberSector N μ := by
          rw [← spinNumberDecomp_sector]; exact x.2
        have hzero : (x : FockSpace N).ofLp n = 0 := by
          rw [mem_spinNumberSector_iff] at hxmem
          exact hxmem n (not_and_or.mp hsec)
        simp [hzero]
  have hmax : (spinNumberDecomp N).sectorSpectralMax A hAbd μ = hi := by
    rw [SymmetryDecomposition.sectorSpectralMax_eq]
    apply le_antisymm
    · rw [spectralMax_eq_iSup_rayleighQuotient hblk_sa]
      obtain ⟨y₀, hy₀⟩ := exists_ne (0 : (spinNumberDecomp N).sector μ)
      have : Nonempty {x : (spinNumberDecomp N).sector μ // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
      refine ciSup_le fun ⟨x, hx0⟩ ↦ ?_
      unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
      rw [hquad x, hnorm_sq x]
      have hpos : 0 < ∑ n : FockConfig N, ‖(x : FockSpace N).ofLp n‖ ^ 2 := by
        rw [← hnorm_sq x]; exact pow_pos (norm_pos_iff.mpr hx0) 2
      rw [div_le_iff₀ hpos, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      by_cases hsec : alphaCount n = μ.1.1 ∧ betaCount n = μ.2.1
      · exact mul_le_mul_of_nonneg_right (hhi n hsec.1 hsec.2) (sq_nonneg _)
      · have hxmem : (x : FockSpace N) ∈ spinNumberSector N μ := by
          rw [← spinNumberDecomp_sector]; exact x.2
        have hzero : (x : FockSpace N).ofLp n = 0 := by
          rw [mem_spinNumberSector_iff] at hxmem
          exact hxmem n (not_and_or.mp hsec)
        simp [hzero]
    · have h := rayleighQuotient_le_spectralMax hblk_sa (hne_basis nHi hnHi.1 hnHi.2.1)
      rw [hray_basis nHi hnHi.1 hnHi.2.1, hnHi.2.2] at h
      exact h
  exact ⟨hmin, hmax⟩

private def topSlaterConfig (N : ℕ) (ηα ηβ : Fin (N + 1)) : FockConfig N :=
  fun ⟨p, σ⟩ ↦ match σ with
  | .alpha => decide (N - ηα.1 ≤ p.1)
  | .beta => decide (N - ηβ.1 ≤ p.1)

private lemma alphaCount_topSlaterConfig (ηα ηβ : Fin (N + 1)) :
    alphaCount (topSlaterConfig N ηα ηβ) = ηα.1 := by
  rw [alphaCount_eq]
  unfold topSlaterConfig
  have hbij : (Finset.univ.filter fun p : Fin N ↦ decide (N - ηα.1 ≤ p.1) = true).card =
      (Finset.range ηα.1).card := by
    refine Finset.card_bij (fun p _ ↦ p.1 - (N - ηα.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
      rw [Finset.mem_range]; have := p.2; have := ηα.2; omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp₁ hp₂
      exact Fin.ext (by omega)
    · intro a ha
      rw [Finset.mem_range] at ha
      have := ηα.2
      refine ⟨⟨N - ηα.1 + a, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      omega
  rw [hbij, Finset.card_range]

private lemma betaCount_topSlaterConfig (ηα ηβ : Fin (N + 1)) :
    betaCount (topSlaterConfig N ηα ηβ) = ηβ.1 := by
  rw [betaCount_eq]
  unfold topSlaterConfig
  have hbij : (Finset.univ.filter fun p : Fin N ↦ decide (N - ηβ.1 ≤ p.1) = true).card =
      (Finset.range ηβ.1).card := by
    refine Finset.card_bij (fun p _ ↦ p.1 - (N - ηβ.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
      rw [Finset.mem_range]; have := p.2; have := ηβ.2; omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp₁ hp₂
      exact Fin.ext (by omega)
    · intro a ha
      rw [Finset.mem_range] at ha
      have := ηβ.2
      refine ⟨⟨N - ηβ.1 + a, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      omega
  rw [hbij, Finset.card_range]

/-- Exact extremal eigenvalues of `majoranaOneBody κ` in sector `(η_α, η_β)` for any ascending
orthogonal eigendecomposition `κ = U diag(λ) Uᵀ`. -/
theorem sector_extrema_majoranaOneBody {κ U : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ}
    (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (ηα ηβ : Fin (N + 1)) :
    have hκ : κ.IsSymm := by
      rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    (spinNumberDecomp N).sectorSpectralMin (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) =
      ((∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηα.1, lam k) -
        (1 / 2 : ℝ) * ∑ k : Fin N, lam k) +
      ((∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηβ.1, lam k) -
        (1 / 2 : ℝ) * ∑ k : Fin N, lam k) ∧
    (spinNumberDecomp N).sectorSpectralMax (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) =
      ((∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηα.1 ≤ k.1, lam k) -
        (1 / 2 : ℝ) * ∑ k : Fin N, lam k) +
      ((∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηβ.1 ≤ k.1, lam k) -
        (1 / 2 : ℝ) * ∑ k : Fin N, lam k) := by
  intro hκ
  obtain ⟨K, hK, _, hmaj, _⟩ := givens_diagonalization_majoranaOneBody hUtU hκ_eq
  have hKneg : (-K)ᴴ = -(-K) := by rw [Matrix.conjTranspose_neg, hK, neg_neg]
  have hdiag_sa : IsSelfAdjoint (diagMajoranaOneBody lam) := by
    rw [diagMajoranaOneBody_eq_majoranaOneBody]
    exact isSelfAdjoint_majoranaOneBody (Matrix.isSymm_diagonal lam)
  have hdiag_bd : (spinNumberDecomp N).IsBlockDiagonal (diagMajoranaOneBody lam) := by
    rw [diagMajoranaOneBody_eq_majoranaOneBody]
    exact isBlockDiagonal_majoranaOneBody (Matrix.isSymm_diagonal lam)
  have hconj := sector_spectrum_conj_orbitalRotation hKneg hdiag_sa hdiag_bd (ηα, ηβ)
  have hmin_eq : (spinNumberDecomp N).sectorSpectralMin (majoranaOneBody κ)
      (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) =
      (spinNumberDecomp N).sectorSpectralMin (diagMajoranaOneBody lam) hdiag_bd (ηα, ηβ) := by
    have := hconj.2.1
    simpa only [hmaj] using this
  have hmax_eq : (spinNumberDecomp N).sectorSpectralMax (majoranaOneBody κ)
      (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) =
      (spinNumberDecomp N).sectorSpectralMax (diagMajoranaOneBody lam) hdiag_bd (ηα, ηβ) := by
    have := hconj.1
    simpa only [hmaj] using this
  rw [hmin_eq, hmax_eq]
  let e : FockConfig N → ℝ := fun n ↦
    ((∑ p ∈ Finset.univ.filter fun p : Fin N ↦ n (p, Spin.alpha) = true, lam p) -
      (1 / 2 : ℝ) * ∑ k : Fin N, lam k) +
    ((∑ p ∈ Finset.univ.filter fun p : Fin N ↦ n (p, Spin.beta) = true, lam p) -
      (1 / 2 : ℝ) * ∑ k : Fin N, lam k)
  refine sector_extrema_of_diag_fockBasis hdiag_sa hdiag_bd e (diagMajoranaOneBody_fockBasis lam)
    (ηα, ηβ) ?_ ?_ (slaterConfig N ηα ηβ) (topSlaterConfig N ηα ηβ) ?_ ?_
  · intro n hα hβ
    rw [alphaCount_eq] at hα; rw [betaCount_eq] at hβ
    have bα := (sum_subset_bounds_of_monotone hmono hα (Nat.lt_succ_iff.mp ηα.2)).1
    have bβ := (sum_subset_bounds_of_monotone hmono hβ (Nat.lt_succ_iff.mp ηβ.2)).1
    dsimp only [e]; linarith
  · intro n hα hβ
    rw [alphaCount_eq] at hα; rw [betaCount_eq] at hβ
    have bα := (sum_subset_bounds_of_monotone hmono hα (Nat.lt_succ_iff.mp ηα.2)).2
    have bβ := (sum_subset_bounds_of_monotone hmono hβ (Nat.lt_succ_iff.mp ηβ.2)).2
    dsimp only [e]; linarith
  · refine ⟨alphaCount_slaterConfig ηα ηβ, betaCount_slaterConfig ηα ηβ, ?_⟩
    simp [e, slaterConfig_alpha, slaterConfig_beta]
  · refine ⟨alphaCount_topSlaterConfig ηα ηβ, betaCount_topSlaterConfig ηα ηβ, ?_⟩
    simp [e, topSlaterConfig]

/-- **Exact One-Body Symmetry-Sector Spectral Bound (`main.tex:460`, Eq. (A.11))**:
`(1/2) Δ_μ^(1body) = (1/2) ((∑_{k ≥ N - η_α} λ_k + ∑_{k ≥ N - η_β} λ_k) -
(∑_{k < η_α} λ_k + ∑_{k < η_β} λ_k))`. -/
theorem half_sectorSpectralRange_majoranaOneBody {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (ηα ηβ : Fin (N + 1)) :
    have hκ : κ.IsSymm := by
      rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) =
      (1 / 2 : ℝ) *
        (((∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηα.1 ≤ k.1, lam k) +
          (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηβ.1 ≤ k.1, lam k)) -
         ((∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηα.1, lam k) +
          (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηβ.1, lam k))) := by
  intro hκ
  obtain ⟨hmin, hmax⟩ := sector_extrema_majoranaOneBody hmono hUtU hκ_eq ηα ηβ
  rw [SymmetryDecomposition.sectorSpectralRange_eq, hmin, hmax]
  ring

/-- Right-hand side of Eq. (A.12) (`main.tex:465`) and Eq. (A.19) (`main.tex:499`):
`∑_σ max(|½ ∑ λ_k - ∑_{k < η_σ} λ_k|, |½ ∑ λ_k - ∑_{k ≥ N - η_σ} λ_k|)`. -/
noncomputable def eqA12Rhs (lam : Fin N → ℝ) (ηα ηβ : Fin (N + 1)) : ℝ :=
  max |(1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
        ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηα.1, lam k|
      |(1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
        ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηα.1 ≤ k.1, lam k| +
  max |(1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
        ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηβ.1, lam k|
      |(1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
        ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηβ.1 ≤ k.1, lam k|

/-- Exact one-body fermionic semi-norm `‖H_1body‖_μ` in any `(η_α, η_β)` sector (`main.tex:465`). -/
theorem sectorFermionicSeminorm_majoranaOneBody {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (ηα ηβ : Fin (N + 1)) :
    have hκ : κ.IsSymm := by
      rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    (spinNumberDecomp N).sectorFermionicSeminorm (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) =
      max |((1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
              ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηα.1, lam k) +
           ((1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
              ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηβ.1, lam k)|
          |((1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
              ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηα.1 ≤ k.1, lam k) +
           ((1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
              ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηβ.1 ≤ k.1, lam k)| := by
  intro hκ
  have := (spinNumberDecomp N).complete (ηα, ηβ)
  have := (spinNumberDecomp N).nontrivial (ηα, ηβ)
  obtain ⟨hmin, hmax⟩ := sector_extrema_majoranaOneBody hmono hUtU hκ_eq ηα ηβ
  rw [SymmetryDecomposition.sectorFermionicSeminorm_eq,
    norm_eq_max_abs_spectralMax_spectralMin
      ((spinNumberDecomp N).isSelfAdjoint_sectorBlock (isSelfAdjoint_majoranaOneBody hκ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ)),
    ← SymmetryDecomposition.sectorSpectralMax_eq, ← SymmetryDecomposition.sectorSpectralMin_eq,
    hmax, hmin, max_comm]
  congr 1
  · rw [← abs_neg]; congr 1; ring
  · rw [← abs_neg]; congr 1; ring

/-- Exact closed-shell (`η_α = η_β`) equality with Eq. (A.12) (`main.tex:465`). -/
theorem sectorFermionicSeminorm_majoranaOneBody_closedShell {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (η : Fin (N + 1)) :
    have hκ : κ.IsSymm := by
      rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    (spinNumberDecomp N).sectorFermionicSeminorm (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (η, η) = eqA12Rhs lam η η := by
  intro hκ
  rw [sectorFermionicSeminorm_majoranaOneBody hmono hUtU hκ_eq η η]
  unfold eqA12Rhs
  set a := (1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
      ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < η.1, lam k
  set b := (1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
      ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - η.1 ≤ k.1, lam k
  have h2 : ∀ x : ℝ, |x + x| = 2 * |x| := fun x ↦ by
    rw [← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h2 a, h2 b]
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

/-- Universal upper bound `‖H_1body‖_μ ≤ eqA12Rhs` for all `(η_α, η_β)` sectors (`main.tex:465`). -/
theorem sectorFermionicSeminorm_majoranaOneBody_le_eqA12 {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (ηα ηβ : Fin (N + 1)) :
    have hκ : κ.IsSymm := by
      rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    (spinNumberDecomp N).sectorFermionicSeminorm (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) ≤ eqA12Rhs lam ηα ηβ := by
  intro hκ
  rw [sectorFermionicSeminorm_majoranaOneBody hmono hUtU hκ_eq ηα ηβ]
  unfold eqA12Rhs
  set a₁ := (1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
      ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηα.1, lam k
  set a₂ := (1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
      ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηα.1 ≤ k.1, lam k
  set b₁ := (1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
      ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < ηβ.1, lam k
  set b₂ := (1 / 2 : ℝ) * (∑ k : Fin N, lam k) -
      ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - ηβ.1 ≤ k.1, lam k
  refine max_le ?_ ?_
  · exact (abs_add_le a₁ b₁).trans (add_le_add (le_max_left |a₁| |a₂|) (le_max_left |b₁| |b₂|))
  · exact (abs_add_le a₂ b₂).trans (add_le_add (le_max_right |a₁| |a₂|) (le_max_right |b₁| |b₂|))

/-- Counterexample showing equality in Eq. (A.12) (`main.tex:465`) fails for open-shell sectors
`η_α ≠ η_β`: for `N = 2`, `κ = I_2` (`λ = (1, 1)`), and `(η_α, η_β) = (2, 0)`,
`‖H_1body‖_(2,0) = 0` while `eqA12Rhs = 2`. -/
theorem majoranaOneBody_eqA12_counterexample :
    let κ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    have hκ : κ.IsSymm := Matrix.isSymm_one
    (spinNumberDecomp 2).sectorFermionicSeminorm (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (⟨2, by omega⟩, ⟨0, by omega⟩) = 0 ∧
    eqA12Rhs lam ⟨2, by omega⟩ ⟨0, by omega⟩ = 2 := by
  intro κ lam hκ
  have hκ_eq : κ = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal lam * (1 : Matrix _ _ ℝ)ᵀ := by
    ext i j; simp [κ, lam, Matrix.diagonal, Matrix.one_apply]
  have hsemi := sectorFermionicSeminorm_majoranaOneBody (U := 1) (lam := lam)
    (fun _ _ _ ↦ le_rfl) (by simp) hκ_eq ⟨2, by omega⟩ ⟨0, by omega⟩
  have hc1 : (Finset.univ.filter fun k : Fin 2 ↦ k.1 < 2).card = 2 := by decide
  have hc2 : (Finset.univ.filter fun k : Fin 2 ↦ k.1 < 0).card = 0 := by decide
  have hc3 : (Finset.univ.filter fun k : Fin 2 ↦ 2 - 2 ≤ k.1).card = 2 := by decide
  have hc4 : (Finset.univ.filter fun k : Fin 2 ↦ 2 - 0 ≤ k.1).card = 0 := by decide
  constructor
  · rw [hsemi]
    simp only [lam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      hc1, hc2, hc3, hc4]
    norm_num
  · unfold eqA12Rhs
    simp only [lam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      hc1, hc2, hc3, hc4]
    norm_num

/-- Maximum absolute value `max_k |λ_k|` of a finite real family (0 when `N = 0`). -/
noncomputable def maxAbsFin (lam : Fin N → ℝ) : ℝ :=
  if h : 0 < N then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun k ↦ |lam k|) else 0

lemma maxAbsFin_nonneg (lam : Fin N → ℝ) : 0 ≤ maxAbsFin lam := by
  unfold maxAbsFin
  split_ifs with h
  · exact le_trans (abs_nonneg (lam ⟨0, h⟩))
      (Finset.le_sup' (f := fun k ↦ |lam k|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

lemma abs_le_maxAbsFin (lam : Fin N → ℝ) (k : Fin N) : |lam k| ≤ maxAbsFin lam := by
  have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le k.1) k.2
  unfold maxAbsFin
  simp only [hpos, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j ↦ |lam j|) (Finset.mem_univ k)

lemma maxAbsFin_le_iff {lam : Fin N → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    maxAbsFin lam ≤ M ↔ ∀ k : Fin N, |lam k| ≤ M := by
  constructor
  · intro h k; exact (abs_le_maxAbsFin lam k).trans h
  · intro h
    unfold maxAbsFin
    split_ifs with hpos
    · exact Finset.sup'_le _ _ fun k _ ↦ h k
    · exact hM

/-- One-body spectral gap lower-bounds the fermionic semi-norm (`main.tex:468`). -/
theorem half_sectorSpectralRange_le_seminorm_majoranaOneBody {κ : Matrix (Fin N) (Fin N) ℝ}
    (hκ : κ.IsSymm) (μ : Fin (N + 1) × Fin (N + 1)) :
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) μ ≤
      (spinNumberDecomp N).sectorFermionicSeminorm (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) μ :=
  (spinNumberDecomp N).half_sectorSpectralRange_le_seminorm
    (isSelfAdjoint_majoranaOneBody hκ) (isBlockDiagonal_majoranaOneBody hκ) μ

/-- Counterexample showing literal Eq. (A.13) (`main.tex:470`), `‖H_1body‖_μ ≤ max|Λ| · η`, is
false for non-traceless Majorana `H_1body` (which includes `-Tr(κ) • 1`):
(a) for `N = 3, κ = I_3, (η_α, η_β) = (1, 0)` (`η = 1 > 0`), `‖H_1body‖_(1,0) = 2 > 1 = max|Λ| · η`;
(b) for `N = 2, κ = I_2, (η_α, η_β) = (0, 0)` (`η = 0`), `‖H_1body‖_(0,0) = 2 > 0 = max|Λ| · η`. -/
theorem majoranaOneBody_eqA13_counterexample :
    (let κ : Matrix (Fin 3) (Fin 3) ℝ := 1
     let lam : Fin 3 → ℝ := fun _ ↦ 1
     have hκ : κ.IsSymm := Matrix.isSymm_one
     (spinNumberDecomp 3).sectorFermionicSeminorm (majoranaOneBody κ)
         (isBlockDiagonal_majoranaOneBody hκ) (⟨1, by omega⟩, ⟨0, by omega⟩) = 2 ∧
     maxAbsFin lam * ((1 : ℕ) + (0 : ℕ) : ℝ) = 1) ∧
    (let κ : Matrix (Fin 2) (Fin 2) ℝ := 1
     let lam : Fin 2 → ℝ := fun _ ↦ 1
     have hκ : κ.IsSymm := Matrix.isSymm_one
     (spinNumberDecomp 2).sectorFermionicSeminorm (majoranaOneBody κ)
         (isBlockDiagonal_majoranaOneBody hκ) (⟨0, by omega⟩, ⟨0, by omega⟩) = 2 ∧
     maxAbsFin lam * ((0 : ℕ) + (0 : ℕ) : ℝ) = 0) := by
  constructor
  · intro κ lam hκ
    have hκ_eq : κ = (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal lam *
        (1 : Matrix _ _ ℝ)ᵀ := by
      ext i j; simp [κ, lam, Matrix.diagonal, Matrix.one_apply]
    have hsemi := sectorFermionicSeminorm_majoranaOneBody (U := 1) (lam := lam)
      (fun _ _ _ ↦ le_rfl) (by simp) hκ_eq ⟨1, by omega⟩ ⟨0, by omega⟩
    have hc1 : (Finset.univ.filter fun k : Fin 3 ↦ k.1 < 1).card = 1 := by decide
    have hc2 : (Finset.univ.filter fun k : Fin 3 ↦ k.1 < 0).card = 0 := by decide
    have hc3 : (Finset.univ.filter fun k : Fin 3 ↦ 3 - 1 ≤ k.1).card = 1 := by decide
    have hc4 : (Finset.univ.filter fun k : Fin 3 ↦ 3 - 0 ≤ k.1).card = 0 := by decide
    constructor
    · rw [hsemi]
      simp only [lam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hc1, hc2, hc3, hc4]
      norm_num
    · have hmax : maxAbsFin lam = 1 := by
        apply le_antisymm
        · rw [maxAbsFin_le_iff (by norm_num)]; intro k; simp [lam]
        · simpa [lam] using abs_le_maxAbsFin lam ⟨0, by omega⟩
      rw [hmax]; norm_num
  · intro κ lam hκ
    have hκ_eq : κ = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal lam *
        (1 : Matrix _ _ ℝ)ᵀ := by
      ext i j; simp [κ, lam, Matrix.diagonal, Matrix.one_apply]
    have hsemi := sectorFermionicSeminorm_majoranaOneBody (U := 1) (lam := lam)
      (fun _ _ _ ↦ le_rfl) (by simp) hκ_eq ⟨0, by omega⟩ ⟨0, by omega⟩
    have hc1 : (Finset.univ.filter fun k : Fin 2 ↦ k.1 < 0).card = 0 := by decide
    have hc2 : (Finset.univ.filter fun k : Fin 2 ↦ 2 - 0 ≤ k.1).card = 0 := by decide
    constructor
    · rw [hsemi]
      simp only [lam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hc1, hc2]
      norm_num
    · simp

/-- **Sharp Repair 1 for Eq. (A.13) (matching prose conclusion `main.tex:472`)**:
`(1/2) Δ_μ^(1body) ≤ max|Λ| · (η_α + η_β)` holds unconditionally for EVERY symmetric `κ` and EVERY
sector `(η_α, η_β)`, because the `-Tr(κ) • 1` Majorana shift cancels in `Δ_μ`. -/
theorem half_sectorSpectralRange_majoranaOneBody_le {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (ηα ηβ : Fin (N + 1)) :
    have hκ : κ.IsSymm := by
      rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) ≤
      maxAbsFin lam * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) := by
  intro hκ
  rw [half_sectorSpectralRange_majoranaOneBody hmono hUtU hκ_eq ηα ηβ]
  have hbound : ∀ (m : ℕ), m ≤ N →
      (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - m ≤ k.1, lam k) -
      (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < m, lam k) ≤
      2 * maxAbsFin lam * (m : ℝ) := by
    intro m hm
    have hcardL : (Finset.univ.filter fun k : Fin N ↦ k.1 < m).card = m := by
      have hbij : (Finset.univ.filter fun k : Fin N ↦ k.1 < m).card = (Finset.range m).card := by
        refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr hk
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro a ha; rw [Finset.mem_range] at ha
          exact ⟨⟨a, by omega⟩, by simp [ha], rfl⟩
      rw [hbij, Finset.card_range]
    have hcardR : (Finset.univ.filter fun k : Fin N ↦ N - m ≤ k.1).card = m := by
      have hbij : (Finset.univ.filter fun k : Fin N ↦ N - m ≤ k.1).card =
          (Finset.range m).card := by
        refine Finset.card_bij (fun k _ ↦ k.1 - (N - m)) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [Finset.mem_range]; have := k.2; omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          exact Fin.ext (by omega)
        · intro a ha; rw [Finset.mem_range] at ha
          refine ⟨⟨N - m + a, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Finset.card_range]
    have hhi : ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ N - m ≤ k.1, lam k ≤
        (m : ℝ) * maxAbsFin lam := by
      have h1 := Finset.sum_le_card_nsmul (Finset.univ.filter fun k : Fin N ↦ N - m ≤ k.1)
        lam (maxAbsFin lam) fun k _ ↦ (le_abs_self (lam k)).trans (abs_le_maxAbsFin lam k)
      rw [hcardR, nsmul_eq_mul] at h1
      exact h1
    have hlo : -((m : ℝ) * maxAbsFin lam) ≤
        ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k.1 < m, lam k := by
      have h1 := Finset.card_nsmul_le_sum (Finset.univ.filter fun k : Fin N ↦ k.1 < m)
        lam (-maxAbsFin lam) fun k _ ↦ by
          have := neg_le_of_abs_le (abs_le_maxAbsFin lam k)
          linarith [neg_abs_le (lam k)]
      rw [hcardL, nsmul_eq_mul] at h1
      linarith
    linarith
  have bα := hbound ηα.1 (Nat.lt_succ_iff.mp ηα.2)
  have bβ := hbound ηβ.1 (Nat.lt_succ_iff.mp ηβ.2)
  linarith

/-- **Sharp Repair 2 for Eq. (A.13) (normal-ordered one-body operator, McArdle et al.)**:
`‖electronicOneBody κ‖_μ ≤ max|Λ| · (η_α + η_β)` holds unconditionally for EVERY symmetric `κ` and
EVERY `(η_α, η_β)` sector. -/
theorem sectorFermionicSeminorm_electronicOneBody_le {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (ηα ηβ : Fin (N + 1)) :
    have hbd : (spinNumberDecomp N).IsBlockDiagonal (electronicOneBody κ) := by
      rw [electronicOneBody_eq, oneBodyOp_eq]
      exact (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun p _ ↦
        (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun q _ ↦
          (spinNumberDecomp N).isBlockDiagonal_smul _ (isBlockDiagonal_excitation p q)
    (spinNumberDecomp N).sectorFermionicSeminorm (electronicOneBody κ) hbd (ηα, ηβ) ≤
      maxAbsFin lam * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) := by
  intro hbd
  obtain ⟨K, hK, _, _, helec⟩ := givens_diagonalization_majoranaOneBody hUtU hκ_eq
  have hKneg : (-K)ᴴ = -(-K) := by rw [Matrix.conjTranspose_neg, hK, neg_neg]
  have hdiag_sa : IsSelfAdjoint (electronicOneBody (Matrix.diagonal lam)) :=
    isSelfAdjoint_electronicOneBody (Matrix.isSymm_diagonal lam)
  have hdiag_bd :
      (spinNumberDecomp N).IsBlockDiagonal (electronicOneBody (Matrix.diagonal lam)) := by
    rw [electronicOneBody_eq, oneBodyOp_eq]
    exact (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun p _ ↦
      (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun q _ ↦
        (spinNumberDecomp N).isBlockDiagonal_smul _ (isBlockDiagonal_excitation p q)
  have hconj := sector_spectrum_conj_orbitalRotation hKneg hdiag_sa hdiag_bd (ηα, ηβ)
  have hsemi_eq : (spinNumberDecomp N).sectorFermionicSeminorm (electronicOneBody κ) hbd (ηα, ηβ) =
      (spinNumberDecomp N).sectorFermionicSeminorm
        (electronicOneBody (Matrix.diagonal lam)) hdiag_bd (ηα, ηβ) := by
    have := hconj.2.2.2
    simpa only [helec] using this
  rw [hsemi_eq]
  have := (spinNumberDecomp N).complete (ηα, ηβ)
  have := (spinNumberDecomp N).nontrivial (ηα, ηβ)
  let e : FockConfig N → ℝ := fun n ↦
    (∑ p ∈ Finset.univ.filter fun p : Fin N ↦ n (p, Spin.alpha) = true, lam p) +
    (∑ p ∈ Finset.univ.filter fun p : Fin N ↦ n (p, Spin.beta) = true, lam p)
  obtain ⟨hmin, hmax⟩ := sector_extrema_of_diag_fockBasis hdiag_sa hdiag_bd e
    (diagElectronicOneBody_fockBasis lam) (ηα, ηβ)
    (fun n hα hβ ↦ by
      rw [alphaCount_eq] at hα; rw [betaCount_eq] at hβ
      exact add_le_add
        (sum_subset_bounds_of_monotone hmono hα (Nat.lt_succ_iff.mp ηα.2)).1
        (sum_subset_bounds_of_monotone hmono hβ (Nat.lt_succ_iff.mp ηβ.2)).1)
    (fun n hα hβ ↦ by
      rw [alphaCount_eq] at hα; rw [betaCount_eq] at hβ
      exact add_le_add
        (sum_subset_bounds_of_monotone hmono hα (Nat.lt_succ_iff.mp ηα.2)).2
        (sum_subset_bounds_of_monotone hmono hβ (Nat.lt_succ_iff.mp ηβ.2)).2)
    (slaterConfig N ηα ηβ) (topSlaterConfig N ηα ηβ)
    ⟨alphaCount_slaterConfig ηα ηβ, betaCount_slaterConfig ηα ηβ, by
      simp [e, slaterConfig_alpha, slaterConfig_beta]⟩
    ⟨alphaCount_topSlaterConfig ηα ηβ, betaCount_topSlaterConfig ηα ηβ, by
      simp [e, topSlaterConfig]⟩
  rw [SymmetryDecomposition.sectorFermionicSeminorm_eq,
    norm_eq_max_abs_spectralMax_spectralMin
      ((spinNumberDecomp N).isSelfAdjoint_sectorBlock hdiag_sa hdiag_bd (ηα, ηβ)),
    ← SymmetryDecomposition.sectorSpectralMax_eq, ← SymmetryDecomposition.sectorSpectralMin_eq,
    hmax, hmin]
  have habs_sum : ∀ (S : Finset (Fin N)), |∑ k ∈ S, lam k| ≤ maxAbsFin lam * (S.card : ℝ) := by
    intro S
    calc |∑ k ∈ S, lam k| ≤ ∑ k ∈ S, |lam k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ S.card • maxAbsFin lam :=
          Finset.sum_le_card_nsmul S (fun k ↦ |lam k|) (maxAbsFin lam)
            fun k _ ↦ abs_le_maxAbsFin lam k
      _ = maxAbsFin lam * (S.card : ℝ) := by rw [nsmul_eq_mul, mul_comm]
  have hcard_lt : ∀ m : Fin (N + 1),
      (Finset.univ.filter fun k : Fin N ↦ k.1 < m.1).card = m.1 := fun m ↦ by
    have h := alphaCount_slaterConfig m m
    rw [alphaCount_eq] at h
    simpa [slaterConfig_alpha] using h
  have hcard_ge : ∀ m : Fin (N + 1),
      (Finset.univ.filter fun k : Fin N ↦ N - m.1 ≤ k.1).card = m.1 := fun m ↦ by
    have h := alphaCount_topSlaterConfig m m
    rw [alphaCount_eq] at h
    simp only [topSlaterConfig, decide_eq_true_eq] at h
    exact h
  refine max_le ?_ ?_
  · calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ maxAbsFin lam * (ηα.1 : ℝ) + maxAbsFin lam * (ηβ.1 : ℝ) := by
          have h1 := habs_sum (Finset.univ.filter fun k : Fin N ↦ N - ηα.1 ≤ k.1)
          have h2 := habs_sum (Finset.univ.filter fun k : Fin N ↦ N - ηβ.1 ≤ k.1)
          rw [hcard_ge ηα] at h1; rw [hcard_ge ηβ] at h2; linarith
      _ = maxAbsFin lam * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) := by ring
  · calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ maxAbsFin lam * (ηα.1 : ℝ) + maxAbsFin lam * (ηβ.1 : ℝ) := by
          have h1 := habs_sum (Finset.univ.filter fun k : Fin N ↦ k.1 < ηα.1)
          have h2 := habs_sum (Finset.univ.filter fun k : Fin N ↦ k.1 < ηβ.1)
          rw [hcard_lt ηα] at h1; rw [hcard_lt ηβ] at h2; linarith
      _ = maxAbsFin lam * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) := by ring

/-- **Sharp Repair 3 for Eq. (A.13) (Majorana trace-shift bound)**:
`‖H_1body‖_μ ≤ max|Λ| · (η_α + η_β) + |Tr κ|` holds unconditionally, and hence
`‖H_1body‖_μ ≤ max|Λ| · (η_α + η_β)` whenever `κ.trace = 0`. -/
theorem sectorFermionicSeminorm_majoranaOneBody_le_add_trace {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (ηα ηβ : Fin (N + 1)) :
    have hκ : κ.IsSymm := by
      rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    (spinNumberDecomp N).sectorFermionicSeminorm (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) ≤
      maxAbsFin lam * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) + |κ.trace| := by
  intro hκ
  have := (spinNumberDecomp N).complete (ηα, ηβ)
  have := (spinNumberDecomp N).nontrivial (ηα, ηβ)
  have hbd_e : (spinNumberDecomp N).IsBlockDiagonal (electronicOneBody κ) := by
    rw [electronicOneBody_eq, oneBodyOp_eq]
    exact (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun p _ ↦
      (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun q _ ↦
        (spinNumberDecomp N).isBlockDiagonal_smul _ (isBlockDiagonal_excitation p q)
  rw [SymmetryDecomposition.sectorFermionicSeminorm_eq]
  have hblk : (spinNumberDecomp N).sectorBlock (majoranaOneBody κ)
      (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) =
      (spinNumberDecomp N).sectorBlock (electronicOneBody κ) hbd_e (ηα, ηβ) -
      (κ.trace : ℂ) • (1 : (spinNumberDecomp N).sector (ηα, ηβ) →L[ℂ] _) := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    rw [SymmetryDecomposition.coe_sectorBlock_apply, sub_apply, Submodule.coe_sub,
      SymmetryDecomposition.coe_sectorBlock_apply, smul_apply,
      SetLike.val_smul, majoranaOneBody_eq_electronicOneBody_sub_trace hκ]
    rfl
  rw [hblk]
  have htri := norm_sub_le
    ((spinNumberDecomp N).sectorBlock (electronicOneBody κ) hbd_e (ηα, ηβ))
    ((κ.trace : ℂ) • (1 : (spinNumberDecomp N).sector (ηα, ηβ) →L[ℂ] _))
  have hnorm_e : (spinNumberDecomp N).sectorFermionicSeminorm (electronicOneBody κ) hbd_e (ηα, ηβ) ≤
      maxAbsFin lam * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) :=
    sectorFermionicSeminorm_electronicOneBody_le hmono hUtU hκ_eq ηα ηβ
  rw [SymmetryDecomposition.sectorFermionicSeminorm_eq] at hnorm_e
  have hnorm_id : ‖(κ.trace : ℂ) • (1 : (spinNumberDecomp N).sector (ηα, ηβ) →L[ℂ]
      (spinNumberDecomp N).sector (ηα, ηβ))‖ ≤ |κ.trace| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(1 : (spinNumberDecomp N).sector (ηα, ηβ) →L[ℂ]
        (spinNumberDecomp N).sector (ηα, ηβ))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    nlinarith [abs_nonneg κ.trace]
  linarith

/-- Traceless specialization of Eq. (A.13): when `κ.trace = 0`, `‖H_1body‖_μ ≤ max|Λ| · (η_α + η_β)`
holds literally. -/
theorem sectorFermionicSeminorm_majoranaOneBody_le_of_trace_zero {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hmono : Monotone lam) (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) (htr : κ.trace = 0) (ηα ηβ : Fin (N + 1)) :
    have hκ : κ.IsSymm := by
      rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    (spinNumberDecomp N).sectorFermionicSeminorm (majoranaOneBody κ)
        (isBlockDiagonal_majoranaOneBody hκ) (ηα, ηβ) ≤
      maxAbsFin lam * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) := by
  intro hκ
  have h := sectorFermionicSeminorm_majoranaOneBody_le_add_trace hmono hUtU hκ_eq ηα ηβ
  simpa [htr] using h

end ExactOneBodySpectrum

end Papers.arxiv_2403_04737

end
