module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16381.HarmonicA3Jacobi
import Papers.arxiv_2402_16381.CodazziCharacterization

/-!
# Harmonic Curvature for `{n, a3, α}` (`a ≠ α`): Ricci Formulas and Classification

Final part of Section 6 (and Appendix 7.7) of Aberaouze–Boucetta (`arXiv:2402.16381v1`):
vanishing trace of `ad_{C u}` for derivations `C`, Proposition `\ref{riccia3}` computing the full
Ricci bilinear form under `\eqref{b3abis}` (`x = z = 0, A₀ = 0, B₀ = μ₀ • C₀`), and
Theorem `\ref{mainbisa3}` classifying harmonic-curvature Lorentzian Lie algebras of type
`{n, a3}` with `α ≠ a` and proving they are never Ricci-parallel.

## Main declarations

- `trace_ad_derivation_eq_zero`: `tr(ad_{C u}) = 0` for any derivation `C` of a real Lie algebra
  (`main.tex:3270, 3317`).
- `ricciBilin_a3_formulas`: Proposition `\ref{riccia3}` (`main.tex:1829-1837, 2924-3347`).
- `hasHarmonicCurvature_a3_singleEigenvalue_iff`: Theorem `\ref{mainbisa3}` (`main.tex:1593-1610`).

## Source correspondence

- `main.tex:3270, 3317`: `trace_ad_derivation_eq_zero`.
- `main.tex:1829-1837`, `main.tex:2924-3347`: `ricciBilin_a3_formulas`.
- `main.tex:1593-1610`, `main.tex:1840-1858`:
  `hasHarmonicCurvature_a3_singleEigenvalue_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 4. Trace of Derivations and Proposition `\ref{riccia3}` -/

section RicciA3Formulas

private theorem lie_comm_neg {L : Type*} [LieRing L] (x y : L) : ⁅x, y⁆ = -⁅y, x⁆ :=
  (lie_skew x y).symm

private theorem coe_add_sub {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    (u v : H) : ((u + v : H) : L) = (u : L) + (v : L) := rfl

private theorem coe_sub_sub {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    (u v : H) : ((u - v : H) : L) = (u : L) - (v : L) := rfl

private theorem coe_smul_sub {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    (c : ℝ) (u : H) : ((c • u : H) : L) = c • (u : L) := rfl

private theorem coe_bracket_sub {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    (u v : H) : ⁅(u : L), (v : L)⁆ = ((⁅u, v⁆ : H) : L) := rfl

/-- For any derivation `C` of a real Lie algebra `H` and any `u : H`, `ad_{C u} = [C, ad_u]` has
trace `0` (`main.tex:3270, 3317`). -/
theorem trace_ad_derivation_eq_zero {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    (C : H →ₗ[ℝ] H) (hC : ∀ u v : H, C ⁅u, v⁆ = ⁅u, C v⁆ + ⁅C u, v⁆) (u : H) :
    LinearMap.trace ℝ H (LieAlgebra.ad ℝ H (C u) : H →ₗ[ℝ] H) = 0 := by
  have had : (LieAlgebra.ad ℝ H (C u) : H →ₗ[ℝ] H) =
      C * (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H) - (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H) * C := by
    ext v
    change ⁅C u, v⁆ = C ⁅u, v⁆ - ⁅u, C v⁆
    rw [hC u v]; abel
  rw [had, map_sub, LinearMap.trace_mul_comm, sub_self]

private theorem a3_b3abis_zero_setup {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) (hEucl : IsEuclideanBilin (subalgebraBilin g H))
    {e f₀ eb : L} {X Y T U : H} {B₀ C₀ : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hB₀ : IsGSkewAdjoint (subalgebraBilin g H) B₀)
    (hC₀ : IsGSkewAdjoint (subalgebraBilin g H) C₀)
    (heeb_lie : ⁅e, eb⁆ = 0) (hef_lie : ⁅e, f₀⁆ = 0) (hebf_lie : ⁅eb, f₀⁆ = 0)
    (heu_lie : ∀ u : H, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e)
    (hebu_lie : ∀ u : H, ⁅eb, (u : L)⁆ =
      g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L))
    (hfu_lie : ∀ u : H, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L)) :
    g eb e = 1 ∧ g f₀ e = 0 ∧ g f₀ eb = 0 ∧
    (∀ u : H, g e (u : L) = 0 ∧ g f₀ (u : L) = 0 ∧ g eb (u : L) = 0) ∧
    (∀ u v : H, g (u : L) (B₀ v : L) = -g (B₀ u : L) (v : L)) ∧
    (∀ u v : H, g (u : L) (C₀ v : L) = -g (C₀ u : L) (v : L)) ∧
    meanCurvVec g hg.nondegenerate =
      ((meanCurvVec (subalgebraBilin g H) hEucl.nondegenerate : H) : L) ∧
    (∃ bH : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H,
      (∀ M : L →ₗ[ℝ] L, LinearMap.trace ℝ L M =
        g (M e) eb + g (M f₀) f₀ + g (M eb) e + ∑ i, g (M (bH i : L)) (bH i : L)) ∧
      (∀ S : H →ₗ[ℝ] H, ∑ i, g (S (bH i) : L) (bH i : L) = LinearMap.trace ℝ H S) ∧
      (∀ u v : H, ∑ i, g (u : L) (bH i : L) * g (v : L) (bH i : L) = g (u : L) (v : L))) ∧
    adJ g hg.nondegenerate e e = 0 ∧
    adJ g hg.nondegenerate e f₀ = 0 ∧
    adJ g hg.nondegenerate e eb = -(X : L) ∧
    (∀ u : H, adJ g hg.nondegenerate e (u : L) = g (X : L) (u : L) • e) ∧
    adJ g hg.nondegenerate f₀ e = 0 ∧
    adJ g hg.nondegenerate f₀ f₀ = 0 ∧
    adJ g hg.nondegenerate f₀ eb = (T : L) ∧
    (∀ u : H, adJ g hg.nondegenerate f₀ (u : L) = -g (T : L) (u : L) • e) ∧
    adJ g hg.nondegenerate eb e = (X : L) ∧
    adJ g hg.nondegenerate eb f₀ = (U : L) ∧
    adJ g hg.nondegenerate eb eb = (Y : L) ∧
    (∀ u : H, adJ g hg.nondegenerate eb (u : L) =
      -g (Y : L) (u : L) • e - g (X : L) (u : L) • eb - g (U : L) (u : L) • f₀) ∧
    (∀ u : H, adJ g hg.nondegenerate (u : L) e = 0) ∧
    (∀ u : H, adJ g hg.nondegenerate (u : L) f₀ = -(C₀ u : L)) ∧
    (∀ u : H, adJ g hg.nondegenerate (u : L) eb = -(B₀ u : L)) ∧
    (∀ u v : H, adJ g hg.nondegenerate (u : L) (v : L) =
      -g (u : L) (B₀ v : L) • e - g (u : L) (C₀ v : L) • f₀ +
        (adJ (subalgebraBilin g H) hEucl.nondegenerate u v : L)) := by
  have hsymm := hg.symm
  obtain ⟨bH, hbH⟩ := hEucl.exists_orthonormal_basis
  obtain ⟨htrL, htrH⟩ := a3_subalgebra_trace hg H htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ bH hbH
  have hskB : ∀ u v : H, g (u : L) (B₀ v : L) = -g (B₀ u : L) (v : L) := fun u v ↦ by
    have h := (isGSkewAdjoint_iff _ B₀).mp hB₀ u v; simp only [subalgebraBilin_apply] at h; linarith
  have hskC : ∀ u v : H, g (u : L) (C₀ v : L) = -g (C₀ u : L) (v : L) := fun u v ↦ by
    have h := (isGSkewAdjoint_iff _ C₀).mp hC₀ u v; simp only [subalgebraBilin_apply] at h; linarith
  have hsum : ∀ u v : H, ∑ i, g (u : L) (bH i : L) * g (v : L) (bH i : L) = g (u : L) (v : L) :=
    fun u v ↦ by
      simpa only [subalgebraBilin_apply] using
        sum_onb_mul_eq (gH := subalgebraBilin g H) hEucl.symm bH hbH u v
  obtain ⟨hmean, hJ_ee, hJ_ef, hJ_eeb, hJ_eu, hJ_fe, hJ_ff, hJ_feb, hJ_fu, hJ_ebe, hJ_ebf,
    hJ_ebeb, hJ_ebu, hJ_ue, hJ_uf, hJ_ueb, hJ_uw⟩ :=
    a3_b3abis_adJ_and_mean (x := 0) (z := 0) hg H htop horth hee heb hef₀ hebf₀ heeb hf₀f₀
      (isGSkewAdjoint_zero _) hB₀ hC₀
      (by simp [heeb_lie]) hef_lie (by simp [hebf_lie])
      (fun u ↦ by simp [heu_lie u]) hebu_lie hfu_lie
  refine ⟨(hsymm.eq eb e).trans heeb, (hsymm.eq f₀ e).trans hef₀, (hsymm.eq f₀ eb).trans hebf₀,
    fun u ↦ ⟨(hsymm.eq e u).trans (horth u).1, (hsymm.eq f₀ u).trans (horth u).2.1,
      (hsymm.eq eb u).trans (horth u).2.2⟩,
    hskB, hskC, by simpa using hmean, ⟨bH, htrL, htrH, hsum⟩,
    hJ_ee, hJ_ef, hJ_eeb, hJ_eu, hJ_fe, by simpa using hJ_ff, by simpa using hJ_feb, hJ_fu,
    by simpa using hJ_ebe, by simpa using hJ_ebf, by simpa using hJ_ebeb, hJ_ebu,
    fun u ↦ by simpa using hJ_ue u, hJ_uf, hJ_ueb, fun u v ↦ by simpa using hJ_uw u v⟩

private theorem ricciBilin_a3_eb_eb {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) (hEucl : IsEuclideanBilin (subalgebraBilin g H))
    {e f₀ eb : L} {X Y T U : H} {B₀ C₀ : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hB₀ : IsGSkewAdjoint (subalgebraBilin g H) B₀)
    (hC₀ : IsGSkewAdjoint (subalgebraBilin g H) C₀)
    (heeb_lie : ⁅e, eb⁆ = 0) (hef_lie : ⁅e, f₀⁆ = 0) (hebf_lie : ⁅eb, f₀⁆ = 0)
    (heu_lie : ∀ u : H, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e)
    (hebu_lie : ∀ u : H, ⁅eb, (u : L)⁆ =
      g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L))
    (hfu_lie : ∀ u : H, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L)) :
    ricciBilin g hg.nondegenerate eb eb =
      2 * g (X : L) (Y : L) - (1 / 2 : ℝ) * g (T : L) (T : L) + (1 / 2 : ℝ) * g (U : L) (U : L) +
        LinearMap.trace ℝ H (LieAlgebra.ad ℝ H Y : H →ₗ[ℝ] H) := by
  have hsymm := hg.symm
  have hnd := hg.nondegenerate
  have hndH := hEucl.nondegenerate
  obtain ⟨hebe, hf₀e, hf₀eb, horth', hskB, _, hmean, ⟨bH, htrL, htrH, hsum_onb⟩,
    -, -, -, -, -, -, -, -, hJ_ebe, hJ_ebf, hJ_ebeb, hJ_ebu, -, -, -, -⟩ :=
    a3_b3abis_zero_setup hg H hEucl htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ hB₀ hC₀
      heeb_lie hef_lie hebf_lie heu_lie hebu_lie hfu_lie
  have htr1 : LinearMap.trace ℝ L
      ((LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L).comp (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)) =
      LinearMap.trace ℝ H (B₀.comp B₀) := by
    rw [htrL]
    have h4 : ∀ i, g ⁅eb, ⁅eb, (bH i : L)⁆⁆ (bH i : L) = g (B₀ (B₀ (bH i)) : L) (bH i : L) := by
      intro i; rw [hebu_lie (bH i)]
      simp only [lie_add, lie_sub, lie_smul, lie_self, lie_comm_neg eb e, heeb_lie,
        hebf_lie, hebu_lie (B₀ (bH i)), map_add, map_sub, map_neg, map_smul, map_zero,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul, (horth' (bH i)).1, (horth' (bH i)).2.1,
        (horth' (bH i)).2.2]
      ring
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, lie_comm_neg eb e, heeb_lie,
      hebf_lie, lie_self, map_zero, LinearMap.zero_apply, neg_zero, add_zero, zero_add, h4]
    exact htrH (B₀.comp B₀)
  have htr2 : LinearMap.trace ℝ L
      ((gAdjoint g hnd (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)).comp
        (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)) =
      -2 * g (X : L) (Y : L) + g (T : L) (T : L) - LinearMap.trace ℝ H (B₀.comp B₀) := by
    rw [htrL]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, lie_comm_neg eb e,
      heeb_lie, hebf_lie, lie_self, map_zero, LinearMap.zero_apply, neg_zero, zero_add, add_zero]
    have h4 : ∀ i, g ⁅eb, (bH i : L)⁆ ⁅eb, (bH i : L)⁆ =
        -2 * (g (X : L) (bH i : L) * g (Y : L) (bH i : L)) +
          g (T : L) (bH i : L) * g (T : L) (bH i : L) - g (B₀ (B₀ (bH i)) : L) (bH i : L) := by
      intro i; rw [hebu_lie (bH i)]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hee, heb, heeb, hebe, hf₀e, hef₀, hf₀f₀, hebf₀, hf₀eb,
        (horth (B₀ (bH i))).1, (horth (B₀ (bH i))).2.1, (horth (B₀ (bH i))).2.2,
        (horth' (B₀ (bH i))).1, (horth' (B₀ (bH i))).2.1, (horth' (B₀ (bH i))).2.2]
      have hsq := hskB (bH i) (B₀ (bH i))
      rw [hsymm.eq (B₀ (bH i) : L) (B₀ (bH i) : L)] at hsq
      have hneg : g (B₀ (bH i) : L) (B₀ (bH i) : L) = -g (B₀ (B₀ (bH i)) : L) (bH i : L) := by
        linarith [hsymm.eq (bH i : L) (B₀ (B₀ (bH i)) : L)]
      rw [hneg]; ring
    have htrB : ∑ i, g (B₀ (B₀ (bH i)) : L) (bH i : L) = LinearMap.trace ℝ H (B₀.comp B₀) := by
      simpa only [LinearMap.comp_apply] using htrH (B₀.comp B₀)
    simp_rw [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_onb X Y, hsum_onb T T, htrB]
  have htrJ : LinearMap.trace ℝ L ((adJ g hnd eb).comp (adJ g hnd eb)) =
      -4 * g (X : L) (Y : L) - 2 * g (U : L) (U : L) := by
    have hsk := (isGSkewAdjoint_iff g (adJ g hnd eb)).mp (isGSkewAdjoint_adJ hsymm hnd eb)
    rw [htrL]
    simp only [LinearMap.comp_apply]
    rw [hsk (adJ g hnd eb e) eb, hsk (adJ g hnd eb f₀) f₀, hsk (adJ g hnd eb eb) e,
      hJ_ebe, hJ_ebf, hJ_ebeb]
    have h4 : ∀ i, g (adJ g hnd eb (adJ g hnd eb (bH i : L))) (bH i : L) =
        -(2 * (g (X : L) (bH i : L) * g (Y : L) (bH i : L)) +
          g (U : L) (bH i : L) * g (U : L) (bH i : L)) := fun i ↦ by
      rw [hsk _ (bH i : L), hJ_ebu (bH i)]
      simp only [map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hee, heb, heeb, hebe, hf₀e, hef₀, hf₀f₀, hebf₀, hf₀eb]
      ring
    simp_rw [h4, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_onb X Y, hsum_onb U U]
    rw [hsymm.eq (Y : L) (X : L)]; ring
  let H₀ := meanCurvVec (subalgebraBilin g H) hndH
  have hmean_term : g ⁅meanCurvVec g hnd, eb⁆ eb =
      -LinearMap.trace ℝ H (LieAlgebra.ad ℝ H Y : H →ₗ[ℝ] H) := by
    rw [hmean, lie_comm_neg (H₀ : L) eb, hebu_lie H₀]
    have hYH₀ : g (Y : L) (H₀ : L) = LinearMap.trace ℝ H (LieAlgebra.ad ℝ H Y : H →ₗ[ℝ] H) := by
      rw [hsymm.eq (Y : L)]
      simpa only [subalgebraBilin_apply] using apply_meanCurvVec (subalgebraBilin g H) hndH Y
    simp only [map_neg, map_add, map_sub, map_smul, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, heeb, heb, hf₀eb,
      (horth (B₀ H₀)).2.2, hYH₀]
    ring
  rw [ricciBilin_eq_trace_formula hsymm hnd eb eb, htr1, htr2, htrJ, hmean_term]
  ring

private theorem ricciBilin_a3_subalgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) (hEucl : IsEuclideanBilin (subalgebraBilin g H))
    {e f₀ eb : L} {X Y T U : H} {B₀ C₀ : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hB₀ : IsGSkewAdjoint (subalgebraBilin g H) B₀)
    (hC₀ : IsGSkewAdjoint (subalgebraBilin g H) C₀)
    (heu_lie : ∀ u : H, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e)
    (hebu_lie : ∀ u : H, ⁅eb, (u : L)⁆ =
      g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L))
    (hfu_lie : ∀ u : H, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L))
    (heeb_lie : ⁅e, eb⁆ = 0) (hef_lie : ⁅e, f₀⁆ = 0) (hebf_lie : ⁅eb, f₀⁆ = 0)
    (u v : H) :
    ricciBilin g hg.nondegenerate (u : L) (v : L) =
      ricciBilin (subalgebraBilin g H) hEucl.nondegenerate u v := by
  have hsymm := hg.symm
  have hnd := hg.nondegenerate
  have hndH := hEucl.nondegenerate
  obtain ⟨hebe, hf₀e, _, horth', _, hskC, hmean, ⟨bH, htrL, htrH, hsum_onb⟩,
    -, -, -, -, -, -, -, -, -, -, -, -, hJ_ue, hJ_uf, hJ_ueb, hJ_uw⟩ :=
    a3_b3abis_zero_setup hg H hEucl htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ hB₀ hC₀
      heeb_lie hef_lie hebf_lie heu_lie hebu_lie hfu_lie
  have htr1 : LinearMap.trace ℝ L
      ((LieAlgebra.ad ℝ L (u : L) : L →ₗ[ℝ] L).comp
        (LieAlgebra.ad ℝ L (v : L) : L →ₗ[ℝ] L)) =
      2 * g (X : L) (u : L) * g (X : L) (v : L) +
        LinearMap.trace ℝ H
          ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp (LieAlgebra.ad ℝ H v : H →ₗ[ℝ] H)) := by
    rw [htrL]
    have h1 : g ⁅(u : L), ⁅(v : L), e⁆⁆ eb = g (X : L) (u : L) * g (X : L) (v : L) := by
      rw [lie_comm_neg (v : L) e, heu_lie v, lie_neg, lie_smul, lie_comm_neg (u : L) e,
        heu_lie u]
      simp [heeb]; ring
    have h2 : g ⁅(u : L), ⁅(v : L), f₀⁆⁆ f₀ = 0 := by
      rw [lie_comm_neg (v : L) f₀, hfu_lie v, lie_neg, lie_add, lie_smul, lie_comm_neg (u : L) e,
        heu_lie u, coe_bracket_sub H u (C₀ v)]
      simp only [map_neg, map_add, map_smul, LinearMap.neg_apply,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hef₀, (horth ⁅u, C₀ v⁆).2.1]
      ring
    have h3 : g ⁅(u : L), ⁅(v : L), eb⁆⁆ e = g (X : L) (u : L) * g (X : L) (v : L) := by
      rw [lie_comm_neg (v : L) eb, hebu_lie v, lie_neg, lie_add, lie_add, lie_sub, lie_smul,
        lie_smul, lie_smul, lie_comm_neg (u : L) e, lie_comm_neg (u : L) eb,
        lie_comm_neg (u : L) f₀, heu_lie u, hebu_lie u, hfu_lie u, coe_bracket_sub H u (B₀ v)]
      simp only [map_neg, map_add, map_sub, map_smul,
        LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hee, hebe, hf₀e, (horth (B₀ u)).1, (horth (C₀ u)).1, (horth ⁅u, B₀ v⁆).1]
      ring
    have h4 : ∑ i, g ⁅(u : L), ⁅(v : L), (bH i : L)⁆⁆ (bH i : L) =
        LinearMap.trace ℝ H
          ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp (LieAlgebra.ad ℝ H v : H →ₗ[ℝ] H)) :=
      htrH ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp (LieAlgebra.ad ℝ H v : H →ₗ[ℝ] H))
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, h1, h2, h3, h4]; ring
  have htr2 : LinearMap.trace ℝ L
      ((gAdjoint g hnd (LieAlgebra.ad ℝ L (u : L) : L →ₗ[ℝ] L)).comp
        (LieAlgebra.ad ℝ L (v : L) : L →ₗ[ℝ] L)) =
      -2 * g (X : L) (u : L) * g (X : L) (v : L) + g (C₀ u : L) (C₀ v : L) +
        LinearMap.trace ℝ H
          ((gAdjoint (subalgebraBilin g H) hndH
            (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)).comp (LieAlgebra.ad ℝ H v : H →ₗ[ℝ] H)) := by
    rw [htrL]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply]
    have h1 : g ⁅(v : L), e⁆ ⁅(u : L), eb⁆ = -(g (X : L) (u : L) * g (X : L) (v : L)) := by
      rw [lie_comm_neg (v : L) e, lie_comm_neg (u : L) eb, heu_lie v, hebu_lie u]
      simp [hee, heeb, hef₀, (horth' (B₀ u)).1]; ring
    have h2 : g ⁅(v : L), f₀⁆ ⁅(u : L), f₀⁆ = g (C₀ u : L) (C₀ v : L) := by
      rw [lie_comm_neg (v : L) f₀, lie_comm_neg (u : L) f₀, hfu_lie v, hfu_lie u]
      simp [hee, (horth' (C₀ u)).1, (horth (C₀ v)).1, hsymm.eq (C₀ v : L) (C₀ u : L)]
    have h3 : g ⁅(v : L), eb⁆ ⁅(u : L), e⁆ = -(g (X : L) (u : L) * g (X : L) (v : L)) := by
      rw [lie_comm_neg (v : L) eb, lie_comm_neg (u : L) e, hebu_lie v, heu_lie u]
      simp [hee, hebe, hf₀e, (horth (B₀ v)).1]; ring
    have h4 : ∑ i, g ⁅(v : L), (bH i : L)⁆ ⁅(u : L), (bH i : L)⁆ =
        LinearMap.trace ℝ H
          ((gAdjoint (subalgebraBilin g H) hndH
            (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)).comp (LieAlgebra.ad ℝ H v : H →ₗ[ℝ] H)) := by
      have hterm : ∀ i, g ⁅(v : L), (bH i : L)⁆ ⁅(u : L), (bH i : L)⁆ =
          g ((gAdjoint (subalgebraBilin g H) hndH
            (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H) ⁅v, bH i⁆ : H) : L) (bH i : L) := fun i ↦ by
        have had := apply_gAdjoint (subalgebraBilin g H) hndH
          (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H) ⁅v, bH i⁆ (bH i)
        simp only [subalgebraBilin_apply, LieAlgebra.ad_apply] at had
        exact had.symm
      simp_rw [hterm]
      exact htrH ((gAdjoint (subalgebraBilin g H) hndH
        (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)).comp (LieAlgebra.ad ℝ H v : H →ₗ[ℝ] H))
    rw [h1, h2, h3, h4]; ring
  have htrJ : LinearMap.trace ℝ L ((adJ g hnd (u : L)).comp (adJ g hnd (v : L))) =
      -2 * g (C₀ u : L) (C₀ v : L) +
        LinearMap.trace ℝ H
          ((adJ (subalgebraBilin g H) hndH u).comp (adJ (subalgebraBilin g H) hndH v)) := by
    have hsk := (isGSkewAdjoint_iff g (adJ g hnd (u : L))).mp (isGSkewAdjoint_adJ hsymm hnd (u : L))
    rw [htrL]
    simp only [LinearMap.comp_apply]
    rw [hsk (adJ g hnd (v : L) e) eb, hsk (adJ g hnd (v : L) f₀) f₀,
      hsk (adJ g hnd (v : L) eb) e, hJ_ue v, hJ_uf v, hJ_ueb v, hJ_ue u, hJ_uf u, hJ_ueb u]
    simp only [neg_zero, map_zero, LinearMap.zero_apply, zero_add, add_zero]
    have h2 : -g (-(C₀ v : L)) (-(C₀ u : L)) = -g (C₀ u : L) (C₀ v : L) := by
      simp [hsymm.eq (C₀ v : L) (C₀ u : L)]
    have h4 : ∀ i, g (adJ g hnd (u : L) (adJ g hnd (v : L) (bH i : L))) (bH i : L) =
        -(g (C₀ u : L) (bH i : L) * g (C₀ v : L) (bH i : L)) +
          g ((adJ (subalgebraBilin g H) hndH u
            (adJ (subalgebraBilin g H) hndH v (bH i)) : H) : L) (bH i : L) := fun i ↦ by
      rw [hsk _ (bH i : L), hJ_uw v (bH i), hJ_uw u (bH i)]
      have had_sk := (isGSkewAdjoint_iff _ (adJ (subalgebraBilin g H) hndH u)).mp
        (isGSkewAdjoint_adJ hEucl.symm hndH u) (adJ (subalgebraBilin g H) hndH v (bH i)) (bH i)
      simp only [subalgebraBilin_apply] at had_sk
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hee, hef₀, hf₀e, hf₀f₀,
        (horth _).1, (horth _).2.1, (horth' _).1, (horth' _).2.1,
        hskC u (bH i), hskC v (bH i)]
      have hsq : -g (adJ (subalgebraBilin g H) hndH v (bH i) : L)
          (adJ (subalgebraBilin g H) hndH u (bH i) : L) =
          g (adJ (subalgebraBilin g H) hndH u (adJ (subalgebraBilin g H) hndH v (bH i)) : L)
            (bH i : L) := by
        linarith
      linarith
    have htr_adJ : ∑ i, g ((adJ (subalgebraBilin g H) hndH u
        (adJ (subalgebraBilin g H) hndH v (bH i)) : H) : L) (bH i : L) =
        LinearMap.trace ℝ H
          ((adJ (subalgebraBilin g H) hndH u).comp (adJ (subalgebraBilin g H) hndH v)) := by
      simpa only [LinearMap.comp_apply] using
        htrH ((adJ (subalgebraBilin g H) hndH u).comp (adJ (subalgebraBilin g H) hndH v))
    simp_rw [h4, Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum_onb (C₀ u) (C₀ v), htr_adJ,
      h2]
    ring
  let H₀ := meanCurvVec (subalgebraBilin g H) hndH
  have hmean_term : g ⁅meanCurvVec g hnd, (u : L)⁆ (v : L) +
      g ⁅meanCurvVec g hnd, (v : L)⁆ (u : L) =
      subalgebraBilin g H ⁅H₀, u⁆ v + subalgebraBilin g H ⁅H₀, v⁆ u := by
    rw [hmean, subalgebraBilin_apply, subalgebraBilin_apply]; rfl
  rw [ricciBilin_eq_trace_formula hsymm hnd (u : L) (v : L),
    ricciBilin_eq_trace_formula hEucl.symm hndH u v, htr1, htr2, htrJ, hmean_term]
  ring

private theorem ricciBilin_a3_zero_entries {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) (hEucl : IsEuclideanBilin (subalgebraBilin g H))
    {e f₀ eb : L} {μ₀ : ℝ} {X Y T U : H} {B₀ C₀ : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hC₀ : IsGSkewAdjoint (subalgebraBilin g H) C₀)
    (hC₀_der : ∀ u v : H, C₀ ⁅u, v⁆ = ⁅u, C₀ v⁆ + ⁅C₀ u, v⁆)
    (hB₀ : B₀ = μ₀ • C₀) (hC₀X : C₀ X = 0) (hC₀T : C₀ T = 0) (hC₀U : C₀ U = 0)
    (heeb_lie : ⁅e, eb⁆ = 0) (hef_lie : ⁅e, f₀⁆ = 0) (hebf_lie : ⁅eb, f₀⁆ = 0)
    (heu_lie : ∀ u : H, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e)
    (hebu_lie : ∀ u : H, ⁅eb, (u : L)⁆ =
      g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L))
    (hfu_lie : ∀ u : H, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L)) :
    ricciBilin g hg.nondegenerate e e = 0 ∧
    ricciBilin g hg.nondegenerate e f₀ = 0 ∧
    ricciBilin g hg.nondegenerate e eb = 0 ∧
    ricciBilin g hg.nondegenerate f₀ f₀ = 0 ∧
    (∀ u : H, ricciBilin g hg.nondegenerate e (u : L) = 0) ∧
    (∀ u : H, ricciBilin g hg.nondegenerate (u : L) eb = 0) ∧
    (∀ u : H, ricciBilin g hg.nondegenerate (u : L) f₀ = 0) := by
  have hsymm := hg.symm
  have hnd := hg.nondegenerate
  have hndH := hEucl.nondegenerate
  have hB₀_sk : IsGSkewAdjoint (subalgebraBilin g H) B₀ := hB₀ ▸ hC₀.smul μ₀
  have hB₀X : B₀ X = 0 := by rw [hB₀, LinearMap.smul_apply, hC₀X, smul_zero]
  obtain ⟨hebe, hf₀e, hf₀eb, horth', hskB, hskC, hm, ⟨bH, htrL, htrH, hsum_onb⟩,
    hJ_ee, hJ_ef, hJ_eeb, hJ_eu, hJ_fe, hJ_ff, hJ_feb, hJ_fu, hJ_ebe, hJ_ebf,
    hJ_ebeb, hJ_ebu, hJ_ue, hJ_uf, hJ_ueb, hJ_uw⟩ :=
    a3_b3abis_zero_setup hg H hEucl htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ hB₀_sk hC₀
      heeb_lie hef_lie hebf_lie heu_lie hebu_lie hfu_lie
  let H₀ := meanCurvVec (subalgebraBilin g H) hndH
  have hm' : meanCurvVec g hnd = (H₀ : L) := hm
  have hskJ : ∀ p u v : L, g (adJ g hnd p u) v = -g u (adJ g hnd p v) := fun p u v ↦
    (isGSkewAdjoint_iff g _).mp (isGSkewAdjoint_adJ hsymm hnd p) u v
  refine ⟨?_, ?_, ?_, ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · -- (e, e)
    rw [ricciBilin_eq_trace_formula hsymm hnd e e, htrL, htrL, htrL]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply,
      lie_self, lie_comm_neg (H₀ : L) e, heeb_lie, hef_lie, hJ_ee, hJ_ef, hJ_eeb, hJ_eu,
      heu_lie, hm', Finset.sum_const_zero, map_zero, map_neg, map_smul, LinearMap.zero_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, mul_zero, hee]
    ring
  · -- (e, f₀)
    rw [ricciBilin_eq_trace_formula hsymm hnd e f₀, htrL, htrL, htrL]
    have ht1 : ∑ i, g ⁅e, ⁅f₀, (bH i : L)⁆⁆ (bH i : L) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hfu_lie (bH i), lie_add, lie_smul, lie_self, heu_lie (C₀ (bH i))]
      simp [(horth' (bH i)).1]
    have ht2 : ∑ i, g ⁅f₀, (bH i : L)⁆ ⁅e, (bH i : L)⁆ = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hfu_lie (bH i), heu_lie (bH i)]
      simp [hee, (horth (C₀ (bH i))).1]
    have ht3 : ∑ i, -g (adJ g hnd f₀ (bH i : L)) (adJ g hnd e (bH i : L)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hJ_fu, hJ_eu]; simp [hee]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, hskJ e,
      lie_self, lie_comm_neg f₀ e, lie_comm_neg f₀ eb, lie_comm_neg (H₀ : L) e,
      lie_comm_neg (H₀ : L) f₀, hef_lie, hebf_lie, heu_lie H₀, hfu_lie H₀,
      hJ_ee, hJ_fe, hJ_ff, hJ_feb, hm', ht1, ht2, ht3,
      map_zero, map_neg, map_add, map_smul, LinearMap.zero_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hee, hef₀, (horth (C₀ H₀)).1]
    ring
  · -- (e, eb)
    rw [ricciBilin_eq_trace_formula hsymm hnd e eb, htrL, htrL, htrL]
    have ht1 : ∑ i, g ⁅e, ⁅eb, (bH i : L)⁆⁆ (bH i : L) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hebu_lie (bH i), lie_add, lie_add, lie_sub, lie_smul, lie_smul, lie_smul, lie_self,
        heeb_lie, hef_lie, heu_lie (B₀ (bH i))]
      simp [(horth' (bH i)).1]
    have ht2 : ∑ i, g ⁅eb, (bH i : L)⁆ ⁅e, (bH i : L)⁆ = -g (X : L) (X : L) := by
      simp_rw [show ∀ i, g ⁅eb, (bH i : L)⁆ ⁅e, (bH i : L)⁆ =
          -(g (X : L) (bH i : L) * g (X : L) (bH i : L)) from fun i ↦ by
        rw [hebu_lie (bH i), heu_lie (bH i)]
        simp [hee, hebe, hf₀e, (horth (B₀ (bH i))).1],
        Finset.sum_neg_distrib, hsum_onb X X]
    have ht3 : ∑ i, -g (adJ g hnd eb (bH i : L)) (adJ g hnd e (bH i : L)) = g (X : L) (X : L) := by
      simp_rw [show ∀ i, -g (adJ g hnd eb (bH i : L)) (adJ g hnd e (bH i : L)) =
          g (X : L) (bH i : L) * g (X : L) (bH i : L) from fun i ↦ by
        rw [hJ_ebu (bH i), hJ_eu (bH i)]
        simp [hee, hebe, hf₀e], hsum_onb X X]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, hskJ e,
      lie_self, lie_comm_neg eb e, lie_comm_neg (H₀ : L) e, lie_comm_neg (H₀ : L) eb,
      heeb_lie, hebf_lie, heu_lie H₀, hebu_lie H₀,
      hJ_ee, hJ_ef, hJ_eeb, hJ_ebe, hJ_ebf, hJ_ebeb, hm', ht1, ht2, ht3,
      map_zero, map_neg, map_add, map_sub, map_smul, LinearMap.zero_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hee, hebe, heeb, hf₀e, (horth (B₀ H₀)).1]
    ring
  · -- (f₀, f₀)
    rw [ricciBilin_eq_trace_formula hsymm hnd f₀ f₀, htrL, htrL, htrL]
    have ht1 : ∑ i, g ⁅f₀, ⁅f₀, (bH i : L)⁆⁆ (bH i : L) = LinearMap.trace ℝ H (C₀.comp C₀) := by
      simp_rw [show ∀ i, g ⁅f₀, ⁅f₀, (bH i : L)⁆⁆ (bH i : L) =
          g (C₀ (C₀ (bH i)) : L) (bH i : L) from fun i ↦ by
        rw [hfu_lie (bH i), lie_add, lie_smul, lie_comm_neg f₀ e, hef_lie, hfu_lie (C₀ (bH i))]
        simp [(horth' (bH i)).1]]
      exact htrH (C₀.comp C₀)
    have ht2 : ∑ i, g ⁅f₀, (bH i : L)⁆ ⁅f₀, (bH i : L)⁆ = -LinearMap.trace ℝ H (C₀.comp C₀) := by
      have htrC : ∑ i, g (C₀ (C₀ (bH i)) : L) (bH i : L) = LinearMap.trace ℝ H (C₀.comp C₀) := by
        simpa only [LinearMap.comp_apply] using htrH (C₀.comp C₀)
      simp_rw [show ∀ i, g ⁅f₀, (bH i : L)⁆ ⁅f₀, (bH i : L)⁆ =
          -g (C₀ (C₀ (bH i)) : L) (bH i : L) from fun i ↦ by
        rw [hfu_lie (bH i)]
        have hsq := hskC (bH i) (C₀ (bH i))
        rw [hsymm.eq (C₀ (bH i) : L) (C₀ (bH i) : L),
          hsymm.eq (bH i : L) (C₀ (C₀ (bH i)) : L)] at hsq
        simp [hee, (horth (C₀ (bH i))).1, (horth' (C₀ (bH i))).1]; linarith,
        Finset.sum_neg_distrib, htrC]
    have ht3 : ∑ i, -g (adJ g hnd f₀ (bH i : L)) (adJ g hnd f₀ (bH i : L)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hJ_fu (bH i)]; simp [hee]
    have hsk_ff : ∀ w : L, g (adJ g hnd f₀ (adJ g hnd f₀ w)) w =
        -g (adJ g hnd f₀ w) (adJ g hnd f₀ w) := fun w ↦ hskJ f₀ _ w
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, hsk_ff,
      lie_self, lie_comm_neg f₀ e, lie_comm_neg f₀ eb, lie_comm_neg (H₀ : L) f₀,
      hef_lie, hebf_lie, hfu_lie H₀, hJ_fe, hJ_ff, hJ_feb, hJ_fu T, hm', ht1, ht2, ht3,
      map_zero, map_neg, map_add, map_smul, LinearMap.zero_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hee, hef₀, (horth (C₀ H₀)).2.1]
    ring
  · -- (e, u)
    rw [ricciBilin_eq_trace_formula hsymm hnd e (u : L), htrL, htrL, htrL]
    have ht1 : ∑ i, g ⁅e, ⁅(u : L), (bH i : L)⁆⁆ (bH i : L) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [coe_bracket_sub H u (bH i), heu_lie ⁅u, bH i⁆]
      simp [(horth' (bH i)).1]
    have ht2 : ∑ i, g ⁅(u : L), (bH i : L)⁆ ⁅e, (bH i : L)⁆ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [coe_bracket_sub H u (bH i), heu_lie (bH i), map_smul, smul_eq_mul,
          (horth ⁅u, bH i⁆).1, mul_zero]
    have ht3 : ∑ i, -g (adJ g hnd (u : L) (bH i : L)) (adJ g hnd e (bH i : L)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hJ_uw u (bH i), hJ_eu (bH i)]
        simp [hee, hf₀e, (horth _).1]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, hskJ e,
      lie_self, lie_comm_neg (u : L) e, lie_comm_neg (u : L) f₀, lie_comm_neg (u : L) eb,
      lie_comm_neg (H₀ : L) e, heeb_lie, hef_lie, heu_lie u, hfu_lie u, hebu_lie u,
      heu_lie H₀, heu_lie (C₀ u), heu_lie (B₀ u),
      hJ_ee, hJ_ef, hJ_ue u, hJ_uf u, hJ_ueb u, hm', ht1, ht2, ht3,
      map_zero, map_neg, map_add, map_sub, map_smul, LinearMap.zero_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hee, hef₀, coe_bracket_sub H H₀ u, (horth ⁅H₀, u⁆).1, (horth' u).1]
    ring
  · -- (u, eb)
    rw [ricciBilin_eq_trace_formula hsymm hnd (u : L) eb, htrL, htrL, htrL]
    have ht1 : ∑ i, g ⁅(u : L), ⁅eb, (bH i : L)⁆⁆ (bH i : L) =
        g (X : L) (B₀ u : L) - g (T : L) (C₀ u : L) +
          LinearMap.trace ℝ H ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp B₀) := by
      have hterm : ∀ i, g ⁅(u : L), ⁅eb, (bH i : L)⁆⁆ (bH i : L) =
          g (X : L) (bH i : L) * g (B₀ u : L) (bH i : L) -
            g (T : L) (bH i : L) * g (C₀ u : L) (bH i : L) +
            g ((⁅u, B₀ (bH i)⁆ : H) : L) (bH i : L) := fun i ↦ by
        rw [hebu_lie (bH i), lie_add, lie_add, lie_sub, lie_smul, lie_smul, lie_smul,
          lie_comm_neg (u : L) e, lie_comm_neg (u : L) eb, lie_comm_neg (u : L) f₀,
          heu_lie u, hebu_lie u, hfu_lie u, coe_bracket_sub H u (B₀ (bH i))]
        simp only [map_add, map_sub, map_neg, map_smul,
          LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          smul_eq_mul, (horth' (bH i)).1, (horth' (bH i)).2.1, (horth' (bH i)).2.2]
        ring
      have htrB : ∑ i, g ((⁅u, B₀ (bH i)⁆ : H) : L) (bH i : L) =
          LinearMap.trace ℝ H ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp B₀) := by
        simpa only [LinearMap.comp_apply, LieAlgebra.ad_apply] using
          htrH ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp B₀)
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hsum_onb X (B₀ u), hsum_onb T (C₀ u), htrB]
    have ht2 : ∑ i, g ⁅eb, (bH i : L)⁆ ⁅(u : L), (bH i : L)⁆ =
        -LinearMap.trace ℝ H (B₀.comp (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)) := by
      have hterm : ∀ i, g ⁅eb, (bH i : L)⁆ ⁅(u : L), (bH i : L)⁆ =
          -g ((B₀ ⁅u, bH i⁆ : H) : L) (bH i : L) := fun i ↦ by
        rw [hebu_lie (bH i), coe_bracket_sub H u (bH i)]
        have h := hskB (bH i) ⁅u, bH i⁆
        rw [hsymm.eq (bH i : L) (B₀ ⁅u, bH i⁆ : L)] at h
        simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, (horth' ⁅u, bH i⁆).1, (horth' ⁅u, bH i⁆).2.1,
          (horth' ⁅u, bH i⁆).2.2]
        linarith
      have htrB : ∑ i, g ((B₀ ⁅u, bH i⁆ : H) : L) (bH i : L) =
          LinearMap.trace ℝ H (B₀.comp (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)) := by
        simpa only [LinearMap.comp_apply, LieAlgebra.ad_apply] using
          htrH (B₀.comp (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H))
      simp_rw [hterm, Finset.sum_neg_distrib, htrB]
    have htr_comm : LinearMap.trace ℝ H ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp B₀) =
        LinearMap.trace ℝ H (B₀.comp (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)) := by
      rw [show (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp B₀ =
        (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H) * B₀ from rfl, LinearMap.trace_mul_comm]; rfl
    have ht3 : ∑ i, -g (adJ g hnd eb (bH i : L)) (adJ g hnd (u : L) (bH i : L)) =
        g (X : L) (B₀ u : L) + g (U : L) (C₀ u : L) := by
      have hterm : ∀ i, -g (adJ g hnd eb (bH i : L)) (adJ g hnd (u : L) (bH i : L)) =
          g (X : L) (bH i : L) * g (B₀ u : L) (bH i : L) +
            g (U : L) (bH i : L) * g (C₀ u : L) (bH i : L) := fun i ↦ by
        rw [hJ_ebu (bH i), hJ_uw u (bH i)]
        simp only [map_add, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hee, hebe, hf₀e,
          hef₀, hebf₀, hf₀f₀, (horth' _).1, (horth' _).2.1, (horth' _).2.2,
          hskB u (bH i), hskC u (bH i)]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, hsum_onb X (B₀ u), hsum_onb U (C₀ u)]
    have hXB : g (X : L) (B₀ u : L) = 0 := by rw [hskB X u, hB₀X]; simp
    have hTC : g (T : L) (C₀ u : L) = 0 := by rw [hskC T u, hC₀T]; simp
    have hUC : g (U : L) (C₀ u : L) = 0 := by rw [hskC U u, hC₀U]; simp
    have htrB₀ : g (B₀ H₀ : L) (u : L) = 0 := by
      rw [← neg_eq_zero, ← hskB H₀ u]
      have hH₀ : g (H₀ : L) (B₀ u : L) =
          LinearMap.trace ℝ H (LieAlgebra.ad ℝ H (B₀ u) : H →ₗ[ℝ] H) := by
        simpa only [subalgebraBilin_apply] using
          apply_meanCurvVec (subalgebraBilin g H) hndH (B₀ u)
      rw [hH₀, hB₀, LinearMap.smul_apply, map_smul (LieAlgebra.ad ℝ H), map_smul, smul_eq_mul,
        trace_ad_derivation_eq_zero C₀ hC₀_der u, mul_zero]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, hskJ (u : L),
      lie_self, lie_comm_neg eb e, lie_comm_neg (H₀ : L) eb,
      heeb_lie, hebf_lie, hebu_lie H₀,
      hJ_ue u, hJ_uf u, hJ_ueb u, hJ_ebe, hJ_ebf, hJ_ebeb, hm', ht1, ht2, ht3, htr_comm,
      map_zero, map_neg, map_add, map_sub, map_smul, LinearMap.zero_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      coe_bracket_sub H H₀ u, (horth ⁅H₀, u⁆).2.2, (horth' u).1, (horth' u).2.1, (horth' u).2.2,
      hXB, hTC, hUC, htrB₀]
    ring
  · -- (u, f₀)
    rw [ricciBilin_eq_trace_formula hsymm hnd (u : L) f₀, htrL, htrL, htrL]
    have ht1 : ∑ i, g ⁅(u : L), ⁅f₀, (bH i : L)⁆⁆ (bH i : L) =
        LinearMap.trace ℝ H ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp C₀) := by
      have hterm : ∀ i, g ⁅(u : L), ⁅f₀, (bH i : L)⁆⁆ (bH i : L) =
          g ((⁅u, C₀ (bH i)⁆ : H) : L) (bH i : L) := fun i ↦ by
        rw [hfu_lie (bH i), lie_add, lie_smul, lie_comm_neg (u : L) e, heu_lie u,
          coe_bracket_sub H u (C₀ (bH i))]
        simp [(horth' (bH i)).1]
      have htrC : ∑ i, g ((⁅u, C₀ (bH i)⁆ : H) : L) (bH i : L) =
          LinearMap.trace ℝ H ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp C₀) := by
        simpa only [LinearMap.comp_apply, LieAlgebra.ad_apply] using
          htrH ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp C₀)
      simp_rw [hterm, htrC]
    have ht2 : ∑ i, g ⁅f₀, (bH i : L)⁆ ⁅(u : L), (bH i : L)⁆ =
        -LinearMap.trace ℝ H (C₀.comp (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)) := by
      have hterm : ∀ i, g ⁅f₀, (bH i : L)⁆ ⁅(u : L), (bH i : L)⁆ =
          -g ((C₀ ⁅u, bH i⁆ : H) : L) (bH i : L) := fun i ↦ by
        rw [hfu_lie (bH i), coe_bracket_sub H u (bH i)]
        have h := hskC (bH i) ⁅u, bH i⁆
        rw [hsymm.eq (bH i : L) (C₀ ⁅u, bH i⁆ : L)] at h
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          (horth' ⁅u, bH i⁆).1]
        linarith
      have htrC : ∑ i, g ((C₀ ⁅u, bH i⁆ : H) : L) (bH i : L) =
          LinearMap.trace ℝ H (C₀.comp (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)) := by
        simpa only [LinearMap.comp_apply, LieAlgebra.ad_apply] using
          htrH (C₀.comp (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H))
      simp_rw [hterm, Finset.sum_neg_distrib, htrC]
    have htr_comm : LinearMap.trace ℝ H ((LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp C₀) =
        LinearMap.trace ℝ H (C₀.comp (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H)) := by
      rw [show (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H).comp C₀ =
        (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H) * C₀ from rfl, LinearMap.trace_mul_comm]; rfl
    have ht3 : ∑ i, -g (adJ g hnd f₀ (bH i : L)) (adJ g hnd (u : L) (bH i : L)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hJ_fu (bH i), hJ_uw u (bH i)]
        simp [hee, hef₀, (horth' _).1]
    have htrC₀ : g (C₀ H₀ : L) (u : L) = 0 := by
      rw [← neg_eq_zero, ← hskC H₀ u]
      have hH₀ : g (H₀ : L) (C₀ u : L) =
          LinearMap.trace ℝ H (LieAlgebra.ad ℝ H (C₀ u) : H →ₗ[ℝ] H) := by
        simpa only [subalgebraBilin_apply] using
          apply_meanCurvVec (subalgebraBilin g H) hndH (C₀ u)
      rw [hH₀, trace_ad_derivation_eq_zero C₀ hC₀_der u]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, hskJ (u : L),
      lie_self, lie_comm_neg f₀ e, lie_comm_neg f₀ eb, lie_comm_neg (H₀ : L) f₀,
      hef_lie, hebf_lie, hfu_lie H₀, hJ_ue u, hJ_fe, hJ_ff, hJ_feb, hm',
      ht1, ht2, ht3, htr_comm, map_zero, map_neg, map_add, map_smul,
      LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, coe_bracket_sub H H₀ u, (horth ⁅H₀, u⁆).2.1, (horth' u).1, htrC₀]
    ring

/-- Proposition `\ref{riccia3}` (`main.tex:1829-1837, 2924-3347`): full Ricci bilinear form
formulas on a Lorentzian Lie algebra `L = H ⊕ span{e, f₀, eb}` satisfying the `{n, a3}`
bracket `\eqref{b3abis}` with `x = z = 0`, `A₀ = 0`, `B₀ = μ₀ • C₀`, `C₀` a skew-adjoint
derivation killing `X` and `U`, and relations `\eqref{relations}` (`ρ ≠ 0`). -/
theorem ricciBilin_a3_formulas {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g) (H : LieSubalgebra ℝ L)
    (hEucl : IsEuclideanBilin (subalgebraBilin g H))
    {e f₀ eb : L} {ρ μ₀ : ℝ} {X Y T U : H} {B₀ C₀ : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hC₀ : IsGSkewAdjoint (subalgebraBilin g H) C₀)
    (hC₀_der : ∀ u v : H, C₀ ⁅u, v⁆ = ⁅u, C₀ v⁆ + ⁅C₀ u, v⁆)
    (hB₀ : B₀ = μ₀ • C₀) (hC₀X : C₀ X = 0) (hC₀U : C₀ U = 0)
    (hρ : ρ ≠ 0) (hY : Y = (1 / ρ) • ((2 : ℝ) • U - (3 / ρ) • X)) (hT : T = (2 / ρ) • X - U)
    (heeb_lie : ⁅e, eb⁆ = 0) (hef_lie : ⁅e, f₀⁆ = 0) (hebf_lie : ⁅eb, f₀⁆ = 0)
    (heu_lie : ∀ u : H, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e)
    (hebu_lie : ∀ u : H, ⁅eb, (u : L)⁆ =
      g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L))
    (hfu_lie : ∀ u : H, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L)) :
    ricciBilin g hg.nondegenerate e e = 0 ∧
    ricciBilin g hg.nondegenerate e f₀ = 0 ∧
    ricciBilin g hg.nondegenerate e eb = 0 ∧
    ricciBilin g hg.nondegenerate f₀ f₀ = 0 ∧
    ricciBilin g hg.nondegenerate eb eb =
      2 * g (X : L) (Y : L) - (1 / 2 : ℝ) * g (T : L) (T : L) + (1 / 2 : ℝ) * g (U : L) (U : L) +
        LinearMap.trace ℝ H (LieAlgebra.ad ℝ H Y : H →ₗ[ℝ] H) ∧
    ricciBilin g hg.nondegenerate eb f₀ =
      (1 / ρ) * (g (X : L) (X : L) + LinearMap.trace ℝ H (LieAlgebra.ad ℝ H X : H →ₗ[ℝ] H)) ∧
    (∀ u : H, ricciBilin g hg.nondegenerate e (u : L) = 0) ∧
    (∀ u : H, ricciBilin g hg.nondegenerate (u : L) eb = 0) ∧
    (∀ u : H, ricciBilin g hg.nondegenerate (u : L) f₀ = 0) ∧
    (∀ u v : H, ricciBilin g hg.nondegenerate (u : L) (v : L) =
      ricciBilin (subalgebraBilin g H) hEucl.nondegenerate u v) := by
  have hB₀_sk : IsGSkewAdjoint (subalgebraBilin g H) B₀ := hB₀ ▸ hC₀.smul μ₀
  have hC₀T : C₀ T = 0 := by rw [hT, map_sub, map_smul, hC₀X, hC₀U]; simp
  obtain ⟨hX_rel, hU_rel⟩ := (a3_relations_iff hρ X Y T U).mpr ⟨hY, hT⟩
  obtain ⟨hee_ric, hef_ric, heeb_ric, hff_ric, heu_ric, hueb_ric, huf_ric⟩ :=
    ricciBilin_a3_zero_entries hg H hEucl htop horth hee heb hef₀ hebf₀ heeb hf₀f₀
      hC₀ hC₀_der hB₀ hC₀X hC₀T hC₀U heeb_lie hef_lie hebf_lie heu_lie hebu_lie hfu_lie
  have hebeb_ric := ricciBilin_a3_eb_eb hg H hEucl htop horth hee heb hef₀ hebf₀ heeb hf₀f₀
    hB₀_sk hC₀ heeb_lie hef_lie hebf_lie heu_lie hebu_lie hfu_lie
  have hebf_ric := (ricciBilin_a3_eb_f (x := 0) (z := 0) hg H htop horth hee heb hef₀ hebf₀
    heeb hf₀f₀ (isGSkewAdjoint_zero _) hB₀_sk hC₀ hρ hX_rel hU_rel
    (by simp [heeb_lie]) hef_lie (by simp [hebf_lie])
    (fun u ↦ by simp [heu_lie u]) hebu_lie hfu_lie).1
  have huv_ric := ricciBilin_a3_subalgebra hg H hEucl htop horth hee heb hef₀ hebf₀ heeb hf₀f₀
    hB₀_sk hC₀ heu_lie hebu_lie hfu_lie heeb_lie hef_lie hebf_lie
  exact ⟨hee_ric, hef_ric, heeb_ric, hff_ric, hebeb_ric, hebf_ric,
    heu_ric, hueb_ric, huf_ric, huv_ric⟩

end RicciA3Formulas

/-! ### 5. Main Classification Theorem `\ref{mainbisa3}` -/

section ClassificationA3

/-- **Theorem `\ref{mainbisa3}`** (`main.tex:1593-1610, 1840-1858`): let `(L, g)` be a
Lorentzian Lie algebra whose Ricci operator is of type `{n, a3}` with unique spatial eigenvalue
`α ≠ a` (`Ric|_H = α id_H`, `Ric e = a e`, `Ric f₀ = e + a f₀`, `Ric eb = f₀ + a eb`). Then:
1. `(L, g)` has harmonic curvature if and only if `a = 0`, `α < 0`, `H` is an `α`-Einstein
   Euclidean Lie subalgebra, `span{e, f₀, eb}` is abelian, and there exist `0 ≠ X ∈ [H, H]^⊥`,
   `U ∈ H`, and a skew-adjoint derivation `C₀` of `H` killing `X` and `U` satisfying the bracket,
   orthogonality, and trace conditions of Theorem `\ref{mainbisa3}`.
2. Whenever `(L, g)` has harmonic curvature, `(L, g)` is **not** Ricci-parallel. -/
theorem hasHarmonicCurvature_a3_singleEigenvalue_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    {H : Submodule ℝ L} {e f₀ eb : L} {α a : ℝ} (hαa : α ≠ a)
    (htop : H ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hRicH : ∀ u ∈ H, ricciOp g hg.nondegenerate u = α • u)
    (hRice : ricciOp g hg.nondegenerate e = a • e)
    (hRicf₀ : ricciOp g hg.nondegenerate f₀ = e + a • f₀)
    (hRiceb : ricciOp g hg.nondegenerate eb = f₀ + a • eb) :
    (HasHarmonicCurvature g hg.nondegenerate ↔
      a = 0 ∧ α < 0 ∧
      ∃ (H_sub : LieSubalgebra ℝ L) (hEuc : IsEuclideanBilin (subalgebraBilin g H_sub)),
        H_sub.toSubmodule = H ∧
        IsEinsteinLieAlgebra (subalgebraBilin g H_sub) hEuc.nondegenerate α ∧
        (⁅e, eb⁆ = 0 ∧ ⁅e, f₀⁆ = 0 ∧ ⁅eb, f₀⁆ = 0) ∧
        ∃ (X U : H_sub) (C₀ : H_sub →ₗ[ℝ] H_sub),
          X ≠ 0 ∧ (∀ u v : H_sub, g (X : L) ⁅u, v⁆ = 0) ∧
          IsGSkewAdjoint (subalgebraBilin g H_sub) C₀ ∧
          (∀ u v : H_sub, C₀ ⁅u, v⁆ = ⁅u, C₀ v⁆ + ⁅C₀ u, v⁆) ∧
          C₀ X = 0 ∧ C₀ U = 0 ∧
          let Y := -(1 / α) • ((2 : ℝ) • U + (3 / α) • X)
          let T := -(2 / α) • X - U
          (∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e) ∧
          (∀ u : H_sub, ⁅eb, (u : L)⁆ =
            g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ +
              (g (T : L) (X : L) / g (X : L) (X : L)) • (C₀ u : L)) ∧
          (∀ u : H_sub, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L)) ∧
          (∀ u p : H_sub, g (p : L) (X : L) = 0 → g (p : L) (U : L) = 0 →
            g (U : L) ⁅u, p⁆ = 0) ∧
          g (U : L) ⁅U, X⁆ = g (U : L) (U : L) * g (X : L) (X : L) - g (X : L) (U : L) ^ 2 ∧
          LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub) =
            -α - g (X : L) (X : L) ∧
          LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub U : H_sub →ₗ[ℝ] H_sub) =
            -(5 / (2 * α)) * g (X : L) (X : L) - 3 * g (X : L) (U : L) + 3 / 2) ∧
    (HasHarmonicCurvature g hg.nondegenerate → ¬ IsRicciParallel g hg.nondegenerate) := by
  have hnd := hg.nondegenerate
  have hsymm := hg.symm
  have hSA_Ric := isGSelfAdjoint_ricciOp hsymm hnd
  have hD : IsA3EigenspaceDecomp g (ricciOp g hnd) (fun _ : Unit ↦ H) e f₀ eb
      (fun _ : Unit ↦ α) a :=
    (isA3EigenspaceDecomp_iff g (ricciOp g hnd) (fun _ : Unit ↦ H) e f₀ eb
      (fun _ : Unit ↦ α) a).mpr
      ⟨hSA_Ric, Function.injective_of_subsingleton _, by simpa using htop,
        fun _ ↦ horth, hee, heb, hef₀, hebf₀, heeb, hf₀f₀, fun _ ↦ hRicH,
        hRice, hRicf₀, hRiceb⟩
  have hiff : HasHarmonicCurvature g hnd ↔
      a = 0 ∧ α < 0 ∧
      ∃ (H_sub : LieSubalgebra ℝ L) (hEuc : IsEuclideanBilin (subalgebraBilin g H_sub)),
        H_sub.toSubmodule = H ∧
        IsEinsteinLieAlgebra (subalgebraBilin g H_sub) hEuc.nondegenerate α ∧
        (⁅e, eb⁆ = 0 ∧ ⁅e, f₀⁆ = 0 ∧ ⁅eb, f₀⁆ = 0) ∧
        ∃ (X U : H_sub) (C₀ : H_sub →ₗ[ℝ] H_sub),
          X ≠ 0 ∧ (∀ u v : H_sub, g (X : L) ⁅u, v⁆ = 0) ∧
          IsGSkewAdjoint (subalgebraBilin g H_sub) C₀ ∧
          (∀ u v : H_sub, C₀ ⁅u, v⁆ = ⁅u, C₀ v⁆ + ⁅C₀ u, v⁆) ∧
          C₀ X = 0 ∧ C₀ U = 0 ∧
          let Y := -(1 / α) • ((2 : ℝ) • U + (3 / α) • X)
          let T := -(2 / α) • X - U
          (∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e) ∧
          (∀ u : H_sub, ⁅eb, (u : L)⁆ =
            g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ +
              (g (T : L) (X : L) / g (X : L) (X : L)) • (C₀ u : L)) ∧
          (∀ u : H_sub, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L)) ∧
          (∀ u p : H_sub, g (p : L) (X : L) = 0 → g (p : L) (U : L) = 0 →
            g (U : L) ⁅u, p⁆ = 0) ∧
          g (U : L) ⁅U, X⁆ = g (U : L) (U : L) * g (X : L) (X : L) - g (X : L) (U : L) ^ 2 ∧
          LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub) =
            -α - g (X : L) (X : L) ∧
          LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub U : H_sub →ₗ[ℝ] H_sub) =
            -(5 / (2 * α)) * g (X : L) (X : L) - 3 * g (X : L) (U : L) + 3 / 2 := by
    constructor
    · intro hHarm
      have hCod : IsCodazziOp g hnd (ricciOp g hnd) := (hasHarmonicCurvature_iff g hnd).mp hHarm
      obtain ⟨H_sub, hH_eq, hEucl, x, y, z, X, Y, Z, T, U, u₀, A₀, B₀, C₀, hA₀, hB₀, hC₀,
        hX_rel, hZ_rel, hU_rel, heeb_lie, hef_lie, hebf_lie, heu_lie, hebu_lie, hfu_lie⟩ :=
        codazzi_a3_single_bracket_form hg hD hαa.symm hCod
      have htop_sub : H_sub.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤ := hH_eq.symm ▸ htop
      have horth_sub : ∀ u : H_sub, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0 :=
        fun u ↦ horth u (hH_eq ▸ u.2)
      obtain ⟨_, rfl, rfl⟩ := ricciBilin_a3_self_e_and_u0_eq_zero hg H_sub htop_sub horth_sub
        hee heb hef₀ hebf₀ heeb hf₀f₀ hA₀ hC₀ hαa.symm hRice
        heeb_lie hef_lie hebf_lie heu_lie hebu_lie hfu_lie
      have hρ : a - α ≠ 0 := sub_ne_zero.mpr hαa.symm
      have hX_rel' : X = (a - α) • ((a - α) • Y + (2 : ℝ) • T) := by simpa using hX_rel
      have hU_rel' : U = (2 * (a - α)) • Y + (3 : ℝ) • T := by simpa using hU_rel
      have hZ_eq : Z = -X := by rw [hX_rel', hZ_rel, neg_smul]
      have heeb_lie' : ⁅e, eb⁆ = x • e := by simpa using heeb_lie
      have hef_lie' : ⁅e, f₀⁆ = 0 := by simpa using hef_lie
      have hebf_lie' : ⁅eb, f₀⁆ = z • e - (1 / 2 * x) • f₀ := by simpa using hebf_lie
      have heu_lie' : ∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e + (A₀ u : L) :=
        fun u ↦ by simpa using heu_lie u
      have hebu_lie' : ∀ u : H_sub, ⁅eb, (u : L)⁆ =
          g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L) :=
        fun u ↦ by simpa [hZ_eq, neg_smul, sub_eq_add_neg, add_assoc] using hebu_lie u
      have hfu_lie' : ∀ u : H_sub, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L) :=
        fun u ↦ by simpa using hfu_lie u
      obtain ⟨hric_ebf, hX_from_1⟩ := ricciBilin_a3_eb_f hg H_sub htop_sub horth_sub
        hee heb hef₀ hebf₀ heeb hf₀f₀ hA₀ hB₀ hC₀ hρ hX_rel' hU_rel'
        heeb_lie' hef_lie' hebf_lie' heu_lie' hebu_lie' hfu_lie'
      have hric_ebf_one : ricciBilin g hnd eb f₀ = 1 := by
        rw [← apply_ricciOp, hRiceb, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hf₀f₀, hebf₀, mul_zero, add_zero]
      have hX_ne : X ≠ 0 := hX_from_1 hric_ebf_one
      let ιH : H_sub →ₗ[ℝ] L :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hrng : LinearMap.range ιH ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤ := by
        have hr : LinearMap.range ιH = H_sub.toSubmodule := by
          ext w; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
        rw [hr, htop_sub]
      let br : L →ₗ[ℝ] L →ₗ[ℝ] L :=
        LinearMap.mk₂ ℝ (fun p q ↦ ⁅p, q⁆) add_lie smul_lie lie_add lie_smul
      have hsys : IsA3JacobiSystem (subalgebraBilin g H_sub) hEucl.nondegenerate x z X Y T U
          A₀ B₀ C₀ :=
        (jacobi_a3_iff hEucl hsymm ιH (fun u v ↦ (subalgebraBilin_apply g H_sub u v).symm)
          hrng horth_sub hee heb hef₀ hebf₀ heeb hf₀f₀ br lie_self (fun _ _ ↦ rfl)
          hA₀ hB₀ hC₀ hρ ((a3_relations_iff hρ X Y T U).mp ⟨hX_rel', hU_rel'⟩).1
          ((a3_relations_iff hρ X Y T U).mp ⟨hX_rel', hU_rel'⟩).2
          heeb_lie' hef_lie' hebf_lie'
          (fun u ↦ by rw [subalgebraBilin_apply]; exact heu_lie' u)
          (fun u ↦ by simp only [subalgebraBilin_apply]; exact hebu_lie' u)
          (fun u ↦ by rw [subalgebraBilin_apply]; exact hfu_lie' u)).mp
          (fun p q r ↦ lie_jacobi p q r)
      obtain ⟨rfl, rfl, rfl, hB_eq, hCX, hCU, _, hC_der, hX_lie, hUUX, hUp⟩ :=
        (jacobi_a3_system_of_relations_iff hEucl hA₀ hB₀ hC₀ hρ hX_rel' hU_rel' hX_ne).mp hsys
      obtain ⟨hY_eq, hT_eq⟩ := (a3_relations_iff hρ X Y T U).mp ⟨hX_rel', hU_rel'⟩
      have heeb_0 : ⁅e, eb⁆ = 0 := by simpa using heeb_lie'
      have hebf_0 : ⁅eb, f₀⁆ = 0 := by simpa using hebf_lie'
      have heu_0 : ∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e :=
        fun u ↦ by simpa using heu_lie' u
      obtain ⟨-, -, heeb_ric, -, hebeb_ric, -, -, -, -, huv_ric⟩ :=
        ricciBilin_a3_formulas hg H_sub hEucl htop_sub horth_sub hee heb hef₀ hebf₀ heeb hf₀f₀
          hC₀ hC_der hB_eq hCX hCU hρ hY_eq hT_eq heeb_0 hef_lie' hebf_0 heu_0 hebu_lie' hfu_lie'
      have ha0 : a = 0 := by
        have h := heeb_ric.symm
        rw [← apply_ricciOp, hRice, map_smul, LinearMap.smul_apply, smul_eq_mul, heeb, mul_one]
          at h
        exact h.symm
      have hα_ne : α ≠ 0 := by rw [ha0] at hαa; exact hαa
      have hρ_val : a - α = -α := by rw [ha0, zero_sub]
      have hY_val : Y = -(1 / α) • ((2 : ℝ) • U + (3 / α) • X) := by
        rw [hY_eq, hρ_val]
        simp only [div_neg, neg_smul, sub_neg_eq_add]
      have hT_val : T = -(2 / α) • X - U := by
        rw [hT_eq, hρ_val]
        simp only [div_neg, neg_smul]
      have hEin : IsEinsteinLieAlgebra (subalgebraBilin g H_sub) hEucl.nondegenerate α := by
        rw [isEinsteinLieAlgebra_iff_ricciBilin]
        intro u v
        rw [← huv_ric u v, ← apply_ricciOp, hRicH (u : L) (hH_eq ▸ u.2), map_smul,
          LinearMap.smul_apply, smul_eq_mul, subalgebraBilin_apply]
      have htrX : LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub) =
          -α - g (X : L) (X : L) := by
        rw [hric_ebf_one, hρ_val] at hric_ebf
        have hmul : -α * 1 = (-α) * ((1 / -α) * (g (X : L) (X : L) +
            LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub))) :=
          congrArg (fun t ↦ (-α) * t) hric_ebf
        have hnegα : -α ≠ 0 := neg_ne_zero.mpr hα_ne
        field_simp at hmul
        linarith
      have hric_ebeb_zero : ricciBilin g hnd eb eb = 0 := by
        rw [← apply_ricciOp, hRiceb, ha0, zero_smul, add_zero, hsymm.eq, hebf₀]
      have htrY : LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub Y : H_sub →ₗ[ℝ] H_sub) =
          -(1 / α) * (2 * LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub U : H_sub →ₗ[ℝ] H_sub) +
            (3 / α) * LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) := by
        rw [hY_val, map_smul (LieAlgebra.ad ℝ H_sub), map_add (LieAlgebra.ad ℝ H_sub),
          map_smul (LieAlgebra.ad ℝ H_sub), map_smul (LieAlgebra.ad ℝ H_sub),
          map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hgXY : g (X : L) (Y : L) =
          -(1 / α) * (2 * g (X : L) (U : L) + (3 / α) * g (X : L) (X : L)) := by
        rw [hY_val, coe_smul_sub, coe_add_sub, coe_smul_sub, coe_smul_sub,
          map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hgTT : g (T : L) (T : L) =
          (4 / α ^ 2) * g (X : L) (X : L) + (4 / α) * g (X : L) (U : L) + g (U : L) (U : L) := by
        rw [hT_val, coe_sub_sub, coe_smul_sub]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hsymm.eq (U : L) (X : L)]
        ring
      have htrU : LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub U : H_sub →ₗ[ℝ] H_sub) =
          -(5 / (2 * α)) * g (X : L) (X : L) - 3 * g (X : L) (U : L) + 3 / 2 := by
        have h0 := hric_ebeb_zero.symm.trans hebeb_ric
        rw [hgXY, hgTT, htrY, htrX] at h0
        have hclear : -(2 / α) * (LinearMap.trace ℝ H_sub
            (LieAlgebra.ad ℝ H_sub U : H_sub →ₗ[ℝ] H_sub) -
            (-(5 / (2 * α)) * g (X : L) (X : L) - 3 * g (X : L) (U : L) + 3 / 2)) = 0 := by
          calc -(2 / α) * (LinearMap.trace ℝ H_sub
                (LieAlgebra.ad ℝ H_sub U : H_sub →ₗ[ℝ] H_sub) -
                (-(5 / (2 * α)) * g (X : L) (X : L) - 3 * g (X : L) (U : L) + 3 / 2))
              = 2 * (-(1 / α) * (2 * g (X : L) (U : L) + (3 / α) * g (X : L) (X : L))) -
                  (1 / 2 : ℝ) * ((4 / α ^ 2) * g (X : L) (X : L) +
                    (4 / α) * g (X : L) (U : L) + g (U : L) (U : L)) +
                  (1 / 2 : ℝ) * g (U : L) (U : L) +
                  -(1 / α) * (2 * LinearMap.trace ℝ H_sub
                    (LieAlgebra.ad ℝ H_sub U : H_sub →ₗ[ℝ] H_sub) +
                    (3 / α) * (-α - g (X : L) (X : L))) := by
                field_simp; ring
            _ = 0 := h0.symm
        have h2α : -(2 / α) ≠ 0 := neg_ne_zero.mpr (div_ne_zero two_ne_zero hα_ne)
        linarith [(mul_eq_zero.mp hclear).resolve_left h2α]
      have hα_neg : α < 0 := by
        rcases lt_trichotomy α 0 with hlt | heq | hgt
        · exact hlt
        · exact (hα_ne heq).elim
        · have htr0 := trace_ad_eq_zero_of_isEuclideanBilin_of_isEinstein_pos hEucl hEin hgt X
          rw [htrX] at htr0
          have hXX_pos : 0 < g (X : L) (X : L) := by
            simpa only [subalgebraBilin_apply] using hEucl.pos hX_ne
          linarith
      refine ⟨ha0, hα_neg, H_sub, hEucl, hH_eq, hEin, ⟨heeb_0, hef_lie', hebf_0⟩, X, U, C₀,
        hX_ne, fun u v ↦ by have h := hX_lie u v; rw [subalgebraBilin_apply] at h; exact h,
        hC₀, hC_der, hCX, hCU, heu_0, ?_, hfu_lie',
        fun u p hpX hpU ↦ by
          have h := hUp u p
          simp only [subalgebraBilin_apply] at h
          exact h hpX hpU,
        by have h := hUUX; simp only [subalgebraBilin_apply] at h; exact h, htrX, htrU⟩
      · intro u
        have h := hebu_lie' u
        rw [hB_eq, LinearMap.smul_apply, coe_smul_sub, subalgebraBilin_apply,
          subalgebraBilin_apply, hY_val, hT_val] at h
        exact h
    · rintro ⟨rfl, hα_neg, H_sub, hEucl, hH_eq, _, ⟨heeb_0, hef_0, hebf_0⟩, X, U, C₀,
        _, _, hC₀, _, _, _, heu_lie, hebu_lie, hfu_lie, _, _, _, _⟩
      have hmem : ∀ {w : L}, w ∈ H ↔ w ∈ H_sub := fun {w} ↦ by
        rw [← LieSubalgebra.mem_toSubmodule, hH_eq]
      have hskC : ∀ u v : H_sub, g (C₀ u : L) (v : L) + g (C₀ v : L) (u : L) = 0 := fun u v ↦ by
        have h := (isGSkewAdjoint_iff _ C₀).mp hC₀ u v
        simp only [subalgebraBilin_apply, hsymm.eq (u : L) (C₀ v : L)] at h
        linarith
      have horth_sub : ∀ u : H_sub, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0 :=
        fun u ↦ horth u (hH_eq ▸ u.2)
      let Y := -(1 / α) • ((2 : ℝ) • U + (3 / α) • X)
      let T := -(2 / α) • X - U
      have hρ : (0 : ℝ) - α ≠ 0 := by linarith
      have hY_eq : Y = (1 / (0 - α)) • ((2 : ℝ) • U - (3 / (0 - α)) • X) := by
        simp only [Y, zero_sub, div_neg, neg_smul, sub_neg_eq_add]
      have hT_eq : T = (2 / (0 - α)) • X - U := by
        simp only [T, zero_sub, div_neg, neg_smul]
      obtain ⟨hX_rel, hU_rel⟩ := (a3_relations_iff hρ X Y T U).mpr ⟨hY_eq, hT_eq⟩
      rw [hasHarmonicCurvature_iff, isCodazziOp_a3_single_iff hg hαa hD]
      refine ⟨⟨by simp [hef_0], by simp [lie_comm_neg f₀ e, hef_0], by simp [heeb_0],
          by simp [hebf_0, heeb_0], by simp [hebf_0, heeb_0], by simp [hef_0, heeb_0]⟩,
        fun u hu v hv ↦ hmem.mpr (H_sub.lie_mem (hmem.mp hu) (hmem.mp hv)),
        fun u hu v hv ↦ ?_, fun u hu ↦ ?_⟩
      · let u' : H_sub := ⟨u, hmem.mp hu⟩
        let v' : H_sub := ⟨v, hmem.mp hv⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [show u = (u' : L) from rfl, show v = (v' : L) from rfl, heu_lie u',
            heu_lie v', map_smul, LinearMap.smul_apply, smul_eq_mul,
            hsymm.eq e (v' : L), hsymm.eq e (u' : L), (horth_sub v').1, (horth_sub u').1]
          ring
        · simp only [show u = (u' : L) from rfl, show v = (v' : L) from rfl, hfu_lie u',
            hfu_lie v', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hsymm.eq e (v' : L), hsymm.eq e (u' : L), (horth_sub v').1, (horth_sub u').1]
          simpa using hskC u' v'
        · simp only [show u = (u' : L) from rfl, show v = (v' : L) from rfl, hebu_lie u',
            hebu_lie v', map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, smul_eq_mul, hsymm.eq e (v' : L), hsymm.eq e (u' : L),
            hsymm.eq eb (v' : L), hsymm.eq eb (u' : L), hsymm.eq f₀ (v' : L), hsymm.eq f₀ (u' : L),
            (horth_sub v').1, (horth_sub v').2.1, (horth_sub v').2.2,
            (horth_sub u').1, (horth_sub u').2.1, (horth_sub u').2.2]
          have h := hskC u' v'
          linear_combination (g (T : L) (X : L) / g (X : L) (X : L)) * h
      · let u' : H_sub := ⟨u, hmem.mp hu⟩
        have hfe_0 : ⁅f₀, eb⁆ = 0 := by rw [lie_comm_neg f₀ eb, hebf_0, neg_zero]
        have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
        have hf₀e : g f₀ e = 0 := (hsymm.eq f₀ e).trans hef₀
        have hf₀eb : g f₀ eb = 0 := (hsymm.eq f₀ eb).trans hebf₀
        have hebu_eb : g ⁅eb, (u' : L)⁆ eb = g (Y : L) (u' : L) := by
          dsimp only [Y]
          rw [hebu_lie u']
          simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, smul_eq_mul, heeb, heb, hf₀eb, (horth_sub (C₀ u')).2.2]
          ring
        have hebu_f₀ : g ⁅eb, (u' : L)⁆ f₀ = g (T : L) (u' : L) := by
          dsimp only [T]
          rw [hebu_lie u']
          simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, smul_eq_mul, hef₀, hebf₀, hf₀f₀, (horth_sub (C₀ u')).2.1]
          ring
        have hXu_rel : g (X : L) (u' : L) =
            (0 - α) * ((0 - α) * g (Y : L) (u' : L) + 2 * g (T : L) (u' : L)) := by
          have h := congrArg (fun w : H_sub ↦ g (w : L) (u' : L)) hX_rel
          simp only [coe_smul_sub, coe_add_sub, map_smul, map_add, LinearMap.smul_apply,
            LinearMap.add_apply, smul_eq_mul] at h
          linarith
        have hUu_rel : g (U : L) (u' : L) =
            2 * (0 - α) * g (Y : L) (u' : L) + 3 * g (T : L) (u' : L) := by
          have h := congrArg (fun w : H_sub ↦ g (w : L) (u' : L)) hU_rel
          simp only [coe_add_sub, coe_smul_sub, map_add, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, smul_eq_mul] at h
          linarith
        refine ⟨by simp [hef_0], by simp [show u = (u' : L) from rfl, heu_lie u', hee],
          by simp [heeb_0],
          by simp [show u = (u' : L) from rfl, heu_lie u', hfe_0, hef₀],
          by simp [show u = (u' : L) from rfl, hfu_lie u', hfe_0, hee, (horth_sub (C₀ u')).1],
          by simp [show u = (u' : L) from rfl, hfu_lie u', hfe_0, hef₀, (horth_sub (C₀ u')).2.1],
          ?_, ?_, ?_⟩
        · simp only [show u = (u' : L) from rfl, heu_lie u', hfe_0, hebu_eb, hebu_f₀,
            map_smul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply, smul_eq_mul, heeb]
          linarith
        · rw [show u = (u' : L) from rfl, hebu_eb, hebu_f₀, hebu_lie u']
          simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, smul_eq_mul, hee, hebe, hf₀e, (horth_sub (C₀ u')).1]
          linarith
        · simp only [show u = (u' : L) from rfl, hfu_lie u', hfe_0, hebu_eb, hebu_f₀, map_add,
            map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero, LinearMap.zero_apply,
            smul_eq_mul, heeb, (horth_sub (C₀ u')).2.2]
          linarith
  refine ⟨hiff, fun hHarm hp ↦ ?_⟩
  obtain ⟨rfl, _, H_sub, hEucl, hH_eq, _, ⟨heeb_0, _, _⟩, X, U, C₀, hX_ne, _, _, _, _, _,
    heu_lie, hebu_lie, _, _, _, _, _⟩ := hiff.mp hHarm
  have hbilin := (isRicciParallel_iff_bilin hsymm hnd).mp hp (X : L) f₀ eb
  have hf₀_ric : ricciBilin g hnd (leviCivita g hnd (X : L) f₀) eb = 0 := by
    rw [ricciBilin_comm hsymm hnd, ← apply_ricciOp, hRiceb]
    simp only [zero_smul, add_zero]
    have h := apply_leviCivita_add hsymm hnd (X : L) f₀ f₀
    rw [hsymm.eq f₀] at h ⊢
    linarith
  have heb_ric : ricciBilin g hnd f₀ (leviCivita g hnd (X : L) eb) = g (X : L) (X : L) := by
    rw [← apply_ricciOp, hRicf₀, zero_smul, add_zero, hsymm.eq e]
    have h2 := two_mul_apply_leviCivita g hnd (X : L) eb e
    have hXeb : ⁅(X : L), eb⁆ = -⁅eb, (X : L)⁆ := lie_comm_neg (X : L) eb
    have hebe_0 : ⁅eb, e⁆ = 0 := by rw [lie_comm_neg eb e, heeb_0, neg_zero]
    have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
    have hf₀e : g f₀ e = 0 := (hsymm.eq f₀ e).trans hef₀
    have horth_sub : ∀ u : H_sub, g (u : L) e = 0 := fun u ↦ (horth u (hH_eq ▸ u.2)).1
    rw [hXeb, hebu_lie X, hebe_0, heu_lie X] at h2
    simp only [map_neg, map_add, map_sub, map_smul, map_zero, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_mul, hee, hebe, hf₀e, heeb, horth_sub (C₀ X)] at h2
    linarith
  have hXX_pos : 0 < g (X : L) (X : L) := by
    simpa only [subalgebraBilin_apply] using hEucl.pos hX_ne
  linarith

end ClassificationA3

end Papers.arxiv_2402_16381
