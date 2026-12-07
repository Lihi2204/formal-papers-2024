module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2409_03423.Defs
public import Papers.arxiv_2409_03423.ModulationSets
public import Papers.arxiv_2409_03423.PeriodCounting
public import Papers.arxiv_2409_03423.RieszAdmissibility
public import Papers.arxiv_2409_03423.TightFrameAdmissibility

/-!
# Admissibility for Multi-window Gabor Frames, Parseval Frames, Riesz Bases, and Orthonormal Bases

Formalization of Theorems 4 and 5 and the concluding remark of Section 4 from Najib Khachiaa,
*"Discrete Zak Transform and Multi-window Gabor Systems on Discrete Periodic Sets"*
(`arXiv:2409.03423v3`):

- **Theorem 4** (`\label{cor4.7}`, `exists_isParsevalFrame_gaborSystem_iff`):
  existence of a Parseval `L`-window Gabor frame for `ℓ²(𝕊)` is equivalent to existence of an
  `L`-window Gabor frame for `ℓ²(𝕊)`, which is equivalent to `card(𝒦_j) ≤ qL` for all
  `j ∈ Fin (M / q)` (equivalently for all `j : ℤ`).
- **Theorem 5** (`\label{prop4.8}`, `exists_orthonormalBasis_gaborSystem_iff`):
  existence of an `L`-window Gabor orthonormal basis for `ℓ²(𝕊)` is equivalent to existence of an
  `L`-window Gabor Riesz basis for `ℓ²(𝕊)`, which is equivalent to `card(𝒦_j) = qL` for all
  `j ∈ Fin (M / q)` (equivalently for all `j : ℤ`).
- **Section 4 Remark** (`indexSetK_univ_eq_univ`, `exists_isParsevalFrame_gaborSystem_univ_iff`,
  `exists_orthonormalBasis_gaborSystem_univ_iff`):
  specialization to `𝕊 = ℤ`, recovering `N ≤ LM` for frame admissibility and `N = LM` for
  Riesz/orthonormal basis admissibility.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2409_03423

/-! ### Theorem 4 (`\label{cor4.7}`): Admissibility for multi-window Gabor (Parseval) frames -/

/-- **Theorem 4** (`khachiaa.tex` Theorem 4 / `\label{cor4.7}`):
Let `L, M, N, p, q > 0` with `gcd(p, q) = 1` and `N * q = p * M`, and let `𝕊 ⊆ ℤ` be `Nℤ`-periodic.
Then the following statements are equivalent:
1. There exists `g : Fin L → ℓ²(𝕊)` such that `𝒢(g, L, M, N)` is a Parseval frame for `ℓ²(𝕊)`.
2. There exists `g : Fin L → ℓ²(𝕊)` such that `𝒢(g, L, M, N)` is a frame for `ℓ²(𝕊)`.
3. For all `j ∈ Fin (M / q)`, `card(𝒦_j) ≤ qL` (equivalently, for all `j : ℤ`, `card(𝒦_j) ≤ qL`). -/
theorem exists_isParsevalFrame_gaborSystem_iff {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) :
    ((∃ g : Fin L → l2Subspace S, InnerProductSpace.IsParsevalFrame ℂ (gaborSystem g M N hS)) ↔
      (∃ g : Fin L → l2Subspace S, ∃ A B : ℝ,
        InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B)) ∧
    ((∃ g : Fin L → l2Subspace S, ∃ A B : ℝ,
        InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B) ↔
      (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) ∧
      (∀ j : ℤ, (indexSetK S M p j).card ≤ q * L)) := by
  have h12 : (∃ g : Fin L → l2Subspace S,
      InnerProductSpace.IsParsevalFrame ℂ (gaborSystem g M N hS)) →
      ∃ g : Fin L → l2Subspace S, ∃ A B : ℝ,
        InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B := by
    rintro ⟨g, hpf⟩
    exact ⟨g, 1, 1, InnerProductSpace.isParsevalFrame_iff.mp hpf⟩
  have h23 : (∃ g : Fin L → l2Subspace S, ∃ A B : ℝ,
      InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B) →
      (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) ∧
      (∀ j : ℤ, (indexSetK S M p j).card ≤ q * L) := by
    rintro ⟨g, A, B, hf⟩
    exact (exists_isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS).mp
      ⟨g, InnerProductSpace.isCompleteFamily_iff.mpr hf.dense_span_range⟩
  have h31 : (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) ∧
      (∀ j : ℤ, (indexSetK S M p j).card ≤ q * L) →
      ∃ g : Fin L → l2Subspace S,
        InnerProductSpace.IsParsevalFrame ℂ (gaborSystem g M N hS) := by
    intro hle
    obtain ⟨E, hE_fin, hE_sub, _, htf⟩ :=
      (exists_disjoint_sets_isTightFrame_gaborSystem_iff hM hN hp hq hcop hratio hS).mpr hle
    let g₀ : Fin L → l2Subspace S := fun l ↦
      ⟨finsetToLp (hE_fin l).toFinset 1,
        finsetToLp_mem_l2Subspace (fun x hx ↦ hE_sub l ((hE_fin l).mem_toFinset.mp hx)) 1⟩
    let c : ℂ := (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ)
    let g : Fin L → l2Subspace S := fun l ↦ c • g₀ l
    have hg_sys : ∀ idx : Fin M × ℤ × Fin L,
        gaborSystem g M N hS idx = c • gaborSystem g₀ M N hS idx := by
      rintro ⟨m, n, l⟩
      simp only [gaborSystem_apply, g, map_smul]
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hc_sq : ‖(starRingEnd ℂ) c‖ ^ 2 = (M : ℝ)⁻¹ := by
      rw [RCLike.norm_conj]
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt hM_pos_r.le]
    refine ⟨g, InnerProductSpace.isParsevalFrame_iff.mpr
      (InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩)⟩
    have htf_f := (InnerProductSpace.isHilbertFrame_iff.mp
      (InnerProductSpace.isTightFrame_iff.mp htf)).2.2 f
    have hterm : ∀ idx : Fin M × ℤ × Fin L,
        ‖⟪gaborSystem g M N hS idx, f⟫_ℂ‖ ^ 2 =
          (M : ℝ)⁻¹ * ‖⟪gaborSystem g₀ M N hS idx, f⟫_ℂ‖ ^ 2 := by
      intro idx
      rw [hg_sys idx, inner_smul_left, norm_mul, mul_pow, hc_sq]
    simp_rw [hterm]
    have hsum_eq : (∑' idx : Fin M × ℤ × Fin L,
        (M : ℝ)⁻¹ * ‖⟪gaborSystem g₀ M N hS idx, f⟫_ℂ‖ ^ 2) = ‖f‖ ^ 2 := by
      rw [tsum_mul_left, le_antisymm htf_f.2.2 htf_f.2.1, ← mul_assoc,
        inv_mul_cancel₀ hM_pos_r.ne', one_mul]
    refine ⟨htf_f.1.mul_left _, ?_, ?_⟩
    · rw [one_mul]; exact hsum_eq.ge
    · rw [one_mul]; exact hsum_eq.le
  exact ⟨⟨h12, fun h2 ↦ h31 (h23 h2)⟩, ⟨h23, fun h3 ↦ h12 (h31 h3)⟩⟩

/-! ### Theorem 5 (`\label{prop4.8}`): Admissibility for multi-window Gabor Riesz and
orthonormal bases -/

/-- **Theorem 5** (`khachiaa.tex` Theorem 5 / `\label{prop4.8}`):
Let `L, M, N, p, q > 0` with `gcd(p, q) = 1` and `N * q = p * M`, and let `𝕊 ⊆ ℤ` be `Nℤ`-periodic.
Then the following statements are equivalent:
1. There exists `g : Fin L → ℓ²(𝕊)` such that `𝒢(g, L, M, N)` is an orthonormal basis for `ℓ²(𝕊)`.
2. There exists `g : Fin L → ℓ²(𝕊)` such that `𝒢(g, L, M, N)` is a Riesz basis for `ℓ²(𝕊)`.
3. For all `j ∈ Fin (M / q)`, `card(𝒦_j) = qL` (equivalently, for all `j : ℤ`, `card(𝒦_j) = qL`). -/
theorem exists_orthonormalBasis_gaborSystem_iff {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) :
    ((∃ g : Fin L → l2Subspace S,
        Orthonormal ℂ (gaborSystem g M N hS) ∧
          Dense (Submodule.span ℂ (Set.range (gaborSystem g M N hS)) : Set (l2Subspace S))) ↔
      (∃ g : Fin L → l2Subspace S, ∃ A B : ℝ,
        InnerProductSpace.IsRieszBasis ℂ (gaborSystem g M N hS) A B)) ∧
    ((∃ g : Fin L → l2Subspace S, ∃ A B : ℝ,
        InnerProductSpace.IsRieszBasis ℂ (gaborSystem g M N hS) A B) ↔
      (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card = q * L) ∧
      (∀ j : ℤ, (indexSetK S M p j).card = q * L)) := by
  have h12 : (∃ g : Fin L → l2Subspace S,
      Orthonormal ℂ (gaborSystem g M N hS) ∧
        Dense (Submodule.span ℂ (Set.range (gaborSystem g M N hS)) : Set (l2Subspace S))) →
      ∃ g : Fin L → l2Subspace S, ∃ A B : ℝ,
        InnerProductSpace.IsRieszBasis ℂ (gaborSystem g M N hS) A B := by
    rintro ⟨g, horth, hdense⟩
    exact ⟨g, 1, 1, InnerProductSpace.isRieszBasis_iff.mpr ⟨horth.isRieszSequence, hdense⟩⟩
  have h23 : (∃ g : Fin L → l2Subspace S, ∃ A B : ℝ,
      InnerProductSpace.IsRieszBasis ℂ (gaborSystem g M N hS) A B) →
      (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card = q * L) ∧
      (∀ j : ℤ, (indexSetK S M p j).card = q * L) := by
    rintro ⟨g, A, B, hb⟩
    have hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B := hb.isHilbertFrame
    have hle := ((exists_isParsevalFrame_gaborSystem_iff hM hN hp hq hcop hratio hS).2.mp
      ⟨g, A, B, hf⟩).1
    have hcard := (isRieszBasis_gaborSystem_iff_card_periodSection_eq hM hN hp hq hcop hratio hS g
      hf).mp ⟨A, B, hb⟩
    have heq_fin := (card_periodSection_eq_iff_card_indexSetK_eq hM hN hp hq hcop hratio hS
      hle).mpr hcard
    exact ⟨heq_fin, (forall_card_indexSetK_iff_fin hM hN hq hcop hratio hS
      (fun n ↦ n = q * L)).mpr heq_fin⟩
  have h31 : (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card = q * L) ∧
      (∀ j : ℤ, (indexSetK S M p j).card = q * L) →
      ∃ g : Fin L → l2Subspace S,
        Orthonormal ℂ (gaborSystem g M N hS) ∧
          Dense (Submodule.span ℂ (Set.range (gaborSystem g M N hS)) : Set (l2Subspace S)) := by
    rintro ⟨heq_fin, heq_int⟩
    have hle : (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) ∧
        (∀ j : ℤ, (indexSetK S M p j).card ≤ q * L) :=
      ⟨fun j ↦ le_of_eq (heq_fin j), fun j ↦ le_of_eq (heq_int j)⟩
    obtain ⟨g, hpf⟩ := ((exists_isParsevalFrame_gaborSystem_iff hM hN hp hq hcop hratio hS).1.mpr
      ((exists_isParsevalFrame_gaborSystem_iff hM hN hp hq hcop hratio hS).2.mpr hle))
    have hcard := (card_periodSection_eq_iff_card_indexSetK_eq hM hN hp hq hcop hratio hS
      hle.1).mp heq_fin
    have hriesz := (isRieszBasis_gaborSystem_iff_card_periodSection_eq hM hN hp hq hcop hratio hS g
      (InnerProductSpace.isParsevalFrame_iff.mp hpf)).mpr hcard
    exact ⟨g, (isParsevalFrame_iff_orthonormal_iff_norm_eq_one hpf).1.mp hriesz⟩
  exact ⟨⟨h12, fun h2 ↦ h31 (h23 h2)⟩, ⟨h23, fun h3 ↦ h12 (h31 h3)⟩⟩

/-! ### Section 4 Remark: Specialization to `𝕊 = ℤ` (`N ≤ LM` and `N = LM`) -/

/-- When `𝕊 = ℤ`, `𝒦_j = Fin p` for every `j : ℤ`. -/
@[simp] theorem indexSetK_univ_eq_univ (M p : ℕ) (j : ℤ) :
    indexSetK Set.univ M p j = Finset.univ := by
  ext k
  simp

/-- **Section 4 Remark (part 1)** (`khachiaa.tex` Section 4 Remark):
For `𝕊 = ℤ`, `ℓ²(ℤ)` admits an `L`-window Gabor (Parseval) frame `𝒢(g, L, M, N)` if and only if
`N ≤ LM`. -/
theorem exists_isParsevalFrame_gaborSystem_univ_iff {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M) :
    let hU : IsPeriodicSet N Set.univ := ⟨Set.univ_nonempty, fun _ _ _ ↦ Set.mem_univ _⟩
    ((∃ g : Fin L → l2Subspace Set.univ,
        InnerProductSpace.IsParsevalFrame ℂ (gaborSystem g M N hU)) ↔ N ≤ L * M) ∧
    ((∃ g : Fin L → l2Subspace Set.univ, ∃ A B : ℝ,
        InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hU) A B) ↔ N ≤ L * M) := by
  intro hU
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  have hs_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd hM hq_dvd_M) hq
  have hp_iff : ((∀ j : Fin (M / q), (indexSetK Set.univ M p (j : ℤ)).card ≤ q * L) ∧
      (∀ j : ℤ, (indexSetK Set.univ M p j).card ≤ q * L)) ↔ N ≤ L * M := by
    simp only [indexSetK_univ_eq_univ, Finset.card_univ, Fintype.card_fin]
    have hfin_iff : (∀ _ : Fin (M / q), p ≤ q * L) ↔ p ≤ q * L :=
      ⟨fun h ↦ h ⟨0, hs_pos⟩, fun h _ ↦ h⟩
    have hint_iff : (∀ _ : ℤ, p ≤ q * L) ↔ p ≤ q * L :=
      ⟨fun h ↦ h 0, fun h _ ↦ h⟩
    rw [hfin_iff, hint_iff, and_self]
    refine ⟨fun hpq ↦ ?_, fun hNLM ↦ ?_⟩
    · have hmul : N * q ≤ (L * M) * q := by
        calc N * q = p * M := hratio
          _ ≤ (q * L) * M := Nat.mul_le_mul_right M hpq
          _ = (L * M) * q := by ring
      exact Nat.le_of_mul_le_mul_right hmul hq
    · have hmul : p * M ≤ (q * L) * M := by
        calc p * M = N * q := hratio.symm
          _ ≤ (L * M) * q := Nat.mul_le_mul_right q hNLM
          _ = (q * L) * M := by ring
      exact Nat.le_of_mul_le_mul_right hmul hM
  have hadm := exists_isParsevalFrame_gaborSystem_iff hM hN hp hq hcop hratio hU (L := L)
  exact ⟨hadm.1.trans (hadm.2.trans hp_iff), hadm.2.trans hp_iff⟩

/-- **Section 4 Remark (part 2)** (`khachiaa.tex` Section 4 Remark):
For `𝕊 = ℤ`, `ℓ²(ℤ)` admits an `L`-window Gabor orthonormal (or Riesz) basis `𝒢(g, L, M, N)` if
and only if `N = LM`. -/
theorem exists_orthonormalBasis_gaborSystem_univ_iff {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M) :
    let hU : IsPeriodicSet N Set.univ := ⟨Set.univ_nonempty, fun _ _ _ ↦ Set.mem_univ _⟩
    ((∃ g : Fin L → l2Subspace Set.univ,
        Orthonormal ℂ (gaborSystem g M N hU) ∧
          Dense (Submodule.span ℂ (Set.range (gaborSystem g M N hU)) : Set (l2Subspace Set.univ))) ↔
        N = L * M) ∧
    ((∃ g : Fin L → l2Subspace Set.univ, ∃ A B : ℝ,
        InnerProductSpace.IsRieszBasis ℂ (gaborSystem g M N hU) A B) ↔ N = L * M) := by
  intro hU
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  have hs_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd hM hq_dvd_M) hq
  have hp_iff : ((∀ j : Fin (M / q), (indexSetK Set.univ M p (j : ℤ)).card = q * L) ∧
      (∀ j : ℤ, (indexSetK Set.univ M p j).card = q * L)) ↔ N = L * M := by
    simp only [indexSetK_univ_eq_univ, Finset.card_univ, Fintype.card_fin]
    have hfin_iff : (∀ _ : Fin (M / q), p = q * L) ↔ p = q * L :=
      ⟨fun h ↦ h ⟨0, hs_pos⟩, fun h _ ↦ h⟩
    have hint_iff : (∀ _ : ℤ, p = q * L) ↔ p = q * L :=
      ⟨fun h ↦ h 0, fun h _ ↦ h⟩
    rw [hfin_iff, hint_iff, and_self]
    refine ⟨fun hpq ↦ ?_, fun hNLM ↦ ?_⟩
    · have hmul : N * q = (L * M) * q := by
        calc N * q = p * M := hratio
          _ = (q * L) * M := by rw [hpq]
          _ = (L * M) * q := by ring
      exact Nat.eq_of_mul_eq_mul_right hq hmul
    · have hmul : p * M = (q * L) * M := by
        calc p * M = N * q := hratio.symm
          _ = (L * M) * q := by rw [hNLM]
          _ = (q * L) * M := by ring
      exact Nat.eq_of_mul_eq_mul_right hM hmul
  have hadm := exists_orthonormalBasis_gaborSystem_iff hM hN hp hq hcop hratio hU (L := L)
  exact ⟨hadm.1.trans (hadm.2.trans hp_iff), hadm.2.trans hp_iff⟩

end Papers.arxiv_2409_03423
