module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
public import Papers.arxiv_2406_05121.MeyerWavelet
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import Mathlib.Analysis.CStarAlgebra.Matrix
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.MatrixDilations
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.SmoothWavelets
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Wavelet Scattering Filter Banks, Admissibility Consequences, and Slow Propagation

Consequences of wavelet admissibility (`hasSum_zpow_of_isWaveletAdmissible`,
`fourier_zero_eq_zero_of_isWaveletAdmissible`), exact `Set.InjOn` characterization of wavelet
scattering filter banks and semi-discrete Parseval frames (`waveletIndexSet_equiv`,
`isScatteringFilterBank_wavelet_of_injOn`, `isSemiDiscreteParsevalFrame_wavelet_of_injOn`,
`isScatteringFilterBank_wavelet_iff`), explicit Case 1 counterexample (`evenWavelet1D`) refuting
the unconditioned set-based Parseval-frame claim when distinct parameters collide, and Corollary 4.6
(`arbitrarily_slow_of_isWaveletGenerated`) for `arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.hasSum_zpow_of_isWaveletAdmissible`,
  `Papers.arxiv_2406_05121.fourier_zero_eq_zero_of_isWaveletAdmissible`: two-sided
  $\mathbb{Z} \times G$ Littlewood–Paley identity and vanishing moment $\widehat{\psi}(0) = 0$.
* `Papers.arxiv_2406_05121.waveletIndexSet_equiv`,
  `Papers.arxiv_2406_05121.waveletLowPass_not_mem_waveletSet_of_fourier_zero_ne_zero`,
  `Papers.arxiv_2406_05121.isScatteringFilterBank_wavelet_of_injOn`,
  `Papers.arxiv_2406_05121.isSemiDiscreteParsevalFrame_wavelet_of_injOn`,
  `Papers.arxiv_2406_05121.isScatteringFilterBank_wavelet_iff`: index-set bijection and exact
  injectivity characterization of `IsScatteringFilterBank` for wavelet filter banks.
* `Papers.arxiv_2406_05121.evenWavelet1D`,
  `Papers.arxiv_2406_05121.isWaveletAdmissible_evenWavelet1D`,
  `Papers.arxiv_2406_05121.not_injOn_evenWavelet1D`,
  `Papers.arxiv_2406_05121.not_isSemiDiscreteParsevalFrame_evenWavelet1D`,
  `Papers.arxiv_2406_05121.not_isScatteringFilterBank_evenWavelet1D`: symmetric 1D wavelet
  refuting the unconditioned Parseval-frame / filter-bank claim under set union.
* `Papers.arxiv_2406_05121.arbitrarily_slow_of_isWaveletGenerated`: arbitrarily slow energy
  propagation and nowhere-dense-union genericity for wavelet-generated banks (Corollary 4.6).

## Source correspondence

* Section 4.2 (`ACHA_FuGe25.tex`, lines 1608–1667): Definition 4.4, admissibility consequences
  (lines 1617–1619),
  wavelet Parseval frame construction (lines 1620–1636), Definition 4.5 (lines 1639–1641), and
  Corollary 4.6 (`\label{cor: negative findings applied to wavelet scattering}`, lines 1645–1667).

## Formalization notes

* Section 4.2 (`ACHA_FuGe25.tex`, lines 1629–1636): under the paper's set-based
  filter-bank convention (Remark at lines 352–354), distinct parameters
  $\lambda_1 \ne \lambda_2 \in \Lambda(a, G, J)$ yield distinct elements of
  $\mathrm{Wav}(\psi, a, G, J)$ if and only if $\lambda \mapsto \psi_\lambda$ is injective on
  $\Lambda(a, G, J)$. Without injectivity (`Set.InjOn (waveletFilter ψ)
  (waveletIndexSet a ha G J)`),
  the set-based claim that $\{\phi_J\} \cup \mathrm{Wav}(\psi, a, G, J)$ always forms a
  semi-discrete Parseval frame does not hold in general, as witnessed by `evenWavelet1D`.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Matrix.Norms.L2Operator

/-! ### Helper Lemmas for Wavelet Admissibility and Euclidean Geometry -/

private lemma nontrivial_eucl {d : ℕ} [NeZero d] : Nontrivial (Eucl d) := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : Eucl d ↦ v i₀) h
  simp at h0

private lemma ae_ne_zero_eucl {d : ℕ} [NeZero d] :
    ∀ᵐ ξ : Eucl d ∂volume, ξ ≠ 0 := by
  have : Nontrivial (Eucl d) := nontrivial_eucl
  rw [ae_iff]
  simp

private lemma volume_ae_neBot (d : ℕ) :
    (ae (volume : Measure (Eucl d))).NeBot := by
  have hne_zero_meas : (volume : Measure (Eucl d)) ≠ 0 := by
    intro h0
    have hpos := Metric.measure_ball_pos (volume : Measure (Eucl d)) (0 : Eucl d) zero_lt_one
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  exact ae_neBot.mpr hne_zero_meas

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tsum_option' {α : Type*} (a : ℝ) (f : α → ℝ) (hf : Summable f) :
    (∑' x : Option α, Option.elim' a f x) = a + ∑' x : α, f x := by
  let e : Option α ≃ α ⊕ Unit :=
    { toFun := fun
        | none => Sum.inr ()
        | some a => Sum.inl a
      invFun := Sum.elim some (fun _ ↦ none)
      left_inv := fun
        | none => rfl
        | some _ => rfl
      right_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr () => rfl }
  rw [← e.symm.tsum_eq]
  have heq : (fun c : α ⊕ Unit ↦ Option.elim' a f (e.symm c)) = Sum.elim f (fun _ ↦ a) := by
    ext (x | ⟨⟩) <;> rfl
  rw [heq, Summable.tsum_sum (f := Sum.elim f (fun _ ↦ a)) hf (hasSum_fintype _).summable]
  simp [add_comm]

private lemma toEuclideanLin_one_apply {d : ℕ} (ξ : Eucl d) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ = ξ := by
  ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.one_apply]

private lemma scaleOrthogonal_one_toEuclideanLin {d : ℕ} (s : ℝ) (hs : s ≠ 0) (ξ : Eucl d) :
    ((scaleOrthogonalGL s hs 1 : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ = s • ξ := by
  rw [coe_scaleOrthogonalGL, map_smul, LinearMap.smul_apply, OneMemClass.coe_one,
    toEuclideanLin_one_apply]

private def waveletTerm {d : ℕ} (a : ℝ) (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (ψ : FilterFun d) (ξ : Eucl d) (j : ℤ) (M : G) : ℝ :=
  ‖𝓕 (⇑ψ.1) ((a ^ (-j)) • (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2

private lemma waveletTerm_nonneg {d : ℕ} (a : ℝ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (ψ : FilterFun d) (ξ : Eucl d) (j : ℤ)
    (M : G) : 0 ≤ waveletTerm a G ψ ξ j M :=
  sq_nonneg _

private lemma waveletTerm_smul_zpow {d : ℕ} {a : ℝ} (ha : 0 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (ψ : FilterFun d) (ξ : Eucl d)
    (k j : ℤ) (M : G) :
    waveletTerm a G ψ ((a ^ k) • ξ) j M = waveletTerm a G ψ ξ (j - k) M := by
  dsimp only [waveletTerm]
  rw [map_smul, smul_smul, ← zpow_add₀ ha.ne', show -j + k = -(j - k) by ring]

private lemma abs_det_orthogonalGroup {d : ℕ} (M : Matrix.orthogonalGroup (Fin d) ℝ) :
    |(M : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
  have hmem := M.2
  rw [Matrix.mem_orthogonalGroup_iff] at hmem
  have hmul : (M : Matrix (Fin d) (Fin d) ℝ).det * (M : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    calc (M : Matrix (Fin d) (Fin d) ℝ).det * (M : Matrix (Fin d) (Fin d) ℝ).det
        = (M : Matrix (Fin d) (Fin d) ℝ).det * (M : Matrix (Fin d) (Fin d) ℝ)ᵀ.det := by
          rw [Matrix.det_transpose]
      _ = ((M : Matrix (Fin d) (Fin d) ℝ) * (M : Matrix (Fin d) (Fin d) ℝ)ᵀ).det := by
          rw [← Matrix.det_mul]
      _ = 1 := by rw [hmem, Matrix.det_one]
  rcases mul_self_eq_one_iff.mp hmul with h1 | h1 <;> simp [h1]

/-! ### Wavelet Admissibility Consequences -/

private lemma hasSum_nat_prod_of_nonneg_finite {G : Type*} [Finite G]
    (f : ℕ → G → ℝ) {S : ℝ} (hf_nonneg : ∀ j M, 0 ≤ f j M)
    (hf_sum : HasSum (fun j : ℕ ↦ ∑' M : G, f j M) S) :
    HasSum (fun p : ℕ × G ↦ f p.1 p.2) S := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hle : ∀ s : Finset (ℕ × G), ∑ p ∈ s, f p.1 p.2 ≤ ∑' j : ℕ, ∑' M : G, f j M := fun s ↦ by
    calc ∑ p ∈ s, f p.1 p.2
        ≤ ∑ p ∈ s.image Prod.fst ×ˢ Finset.univ, f p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩)
            (fun p _ _ ↦ hf_nonneg p.1 p.2)
      _ = ∑ j ∈ s.image Prod.fst, ∑ M : G, f j M := Finset.sum_product _ _ _
      _ = ∑ j ∈ s.image Prod.fst, ∑' M : G, f j M :=
          Finset.sum_congr rfl fun j _ ↦ (tsum_fintype _).symm
      _ ≤ ∑' j : ℕ, ∑' M : G, f j M :=
          hf_sum.summable.sum_le_tsum _ fun j _ ↦ tsum_nonneg fun M ↦ hf_nonneg j M
  have hsumm : Summable (fun p : ℕ × G ↦ f p.1 p.2) := summable_of_sum_le
    (fun p ↦ hf_nonneg p.1 p.2) hle
  rw [← hf_sum.tsum_eq, ← hsumm.tsum_prod]
  exact hsumm.hasSum

private lemma wavelet_zpow_shifted_hasSum {d : ℕ} {a : ℝ} (ha_pos : 0 < a)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Finite G] {ψ φ : FilterFun d}
    (ξ : Eucl d) (k : ℕ)
    (hξ_k : HasSum (fun j : ℕ ↦ ∑' M : G, waveletTerm a G ψ ((a ^ (k : ℤ)) • ξ) (j + 1 : ℤ) M)
      (1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2)) :
    HasSum (fun p : ℕ × G ↦ waveletTerm a G ψ ξ ((p.1 + 1 : ℤ) - (k : ℤ)) p.2)
      (1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2) := by
  have hk := hasSum_nat_prod_of_nonneg_finite
    (fun (j : ℕ) (M : G) ↦ waveletTerm a G ψ ((a ^ (k : ℤ)) • ξ) (j + 1 : ℤ) M)
    (fun _ M ↦ waveletTerm_nonneg a G ψ _ _ M) hξ_k
  exact hk.congr_fun fun p ↦ (waveletTerm_smul_zpow ha_pos G ψ ξ (k : ℤ) (p.1 + 1 : ℤ) p.2).symm

private lemma wavelet_zpow_finset_sum_le {d : ℕ} {a : ℝ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {ψ φ : FilterFun d} (ξ : Eucl d)
    (hhas_k : ∀ k : ℕ,
      HasSum (fun p : ℕ × G ↦ waveletTerm a G ψ ξ ((p.1 + 1 : ℤ) - (k : ℤ)) p.2)
        (1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2))
    (s : Finset (ℤ × G)) :
    ∑ p ∈ s, waveletTerm a G ψ ξ p.1 p.2 ≤ 1 := by
  classical
  let k : ℕ := (s.image fun p : ℤ × G ↦ (1 - p.1).toNat).sup id
  let emb : ℕ × G → ℤ × G := fun q ↦ ((q.1 + 1 : ℤ) - (k : ℤ), q.2)
  let lift : ℤ × G → ℕ × G := fun p ↦ ((p.1 + (k : ℤ) - 1).toNat, p.2)
  have hleft : ∀ p ∈ s, emb (lift p) = p := fun p hp ↦ by
    have hle : (1 - p.1).toNat ≤ k :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)
    have hp_ge : 1 - (k : ℤ) ≤ p.1 := by omega
    exact Prod.ext (by dsimp [emb, lift]; omega) rfl
  have hinjOn : Set.InjOn lift (s : Set (ℤ × G)) := fun p₁ hp₁ p₂ hp₂ h ↦ by
    rw [← hleft p₁ hp₁, ← hleft p₂ hp₂, h]
  calc ∑ p ∈ s, waveletTerm a G ψ ξ p.1 p.2
      = ∑ p ∈ s, waveletTerm a G ψ ξ (emb (lift p)).1 (emb (lift p)).2 :=
        Finset.sum_congr rfl fun p hp ↦ by rw [hleft p hp]
    _ = ∑ q ∈ s.image lift, waveletTerm a G ψ ξ (emb q).1 (emb q).2 :=
        (Finset.sum_image (f := fun q : ℕ × G ↦ waveletTerm a G ψ ξ (emb q).1 (emb q).2)
          (fun p₁ hp₁ p₂ hp₂ h ↦ hinjOn hp₁ hp₂ h)).symm
    _ ≤ ∑' q : ℕ × G, waveletTerm a G ψ ξ (emb q).1 (emb q).2 :=
        (hhas_k k).summable.sum_le_tsum _ fun _ _ ↦ waveletTerm_nonneg _ _ _ _ _ _
    _ = 1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2 := (hhas_k k).tsum_eq
    _ ≤ 1 := by linarith [sq_nonneg ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖]

private lemma wavelet_zpow_one_le_tsum {d : ℕ} {a : ℝ} (ha : 1 < a)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {ψ φ : FilterFun d} {ξ : Eucl d}
    (hξ_ne : ξ ≠ 0)
    (hhas_k : ∀ k : ℕ,
      HasSum (fun p : ℕ × G ↦ waveletTerm a G ψ ξ ((p.1 + 1 : ℤ) - (k : ℤ)) p.2)
        (1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2))
    (hsumm : Summable (fun p : ℤ × G ↦ waveletTerm a G ψ ξ p.1 p.2)) :
    1 ≤ ∑' p : ℤ × G, waveletTerm a G ψ ξ p.1 p.2 := by
  have ha_pos : 0 < a := by linarith
  have hk_le : ∀ k : ℕ, 1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2 ≤
      ∑' p : ℤ × G, waveletTerm a G ψ ξ p.1 p.2 := fun k ↦ by
    rw [← (hhas_k k).tsum_eq]
    let emb : ℕ × G → ℤ × G := fun q ↦ ((q.1 + 1 : ℤ) - (k : ℤ), q.2)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨n₁, M₁⟩ ⟨n₂, M₂⟩ h
      have h1 : (n₁ + 1 : ℤ) - k = (n₂ + 1 : ℤ) - k := (Prod.mk.inj h).1
      have h2 : M₁ = M₂ := (Prod.mk.inj h).2
      exact Prod.ext (by omega) h2
    exact (hhas_k k).summable.tsum_le_tsum_of_inj emb hemb_inj
      (fun _ _ ↦ waveletTerm_nonneg _ _ _ _ _ _) (fun _ ↦ le_rfl) hsumm
  have hnorm_tend : Tendsto (fun k : ℕ ↦ dist ((a ^ (k : ℤ)) • ξ) 0) atTop atTop := by
    simp_rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (zpow_pos ha_pos _).le,
      zpow_natCast]
    exact (tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const (norm_pos_iff.mpr hξ_ne)
  have hφ_tend : Tendsto (fun k : ℕ ↦ 1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ 𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)) atTop (𝓝 0) :=
      (tendsto_fourier_filter_cocompact φ).comp
        (tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : Eucl d) hnorm_tend)
    have hsq : Tendsto (fun k : ℕ ↦ ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_pow two_ne_zero] using h0.norm.pow 2
    simpa using tendsto_const_nhds.sub hsq
  exact le_of_tendsto hφ_tend (Eventually.of_forall hk_le)

/-- Two-sided Littlewood–Paley identity over $\mathbb{Z} \times G$ for any $(a, G)$-admissible
wavelet pair $(\psi, \phi)$ in positive dimension:
$\sum_{j \in \mathbb{Z}} \sum_{M \in G} |\widehat{\psi}(a^{-j} M^{-1} \xi)|^2 = 1$ a.e. -/
theorem hasSum_zpow_of_isWaveletAdmissible {d : ℕ} [NeZero d] {a : ℝ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ) :
    ∀ᵐ ξ : Eucl d ∂volume,
      HasSum (fun p : ℤ × G ↦ ‖𝓕 (⇑ψ.1) ((a ^ (-p.1)) •
        (((p.2.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2) 1 := by
  rw [isWaveletAdmissible_def] at hadm
  obtain ⟨ha, hfin, _, hlp⟩ := hadm
  have ha_pos : 0 < a := by linarith
  have : Finite G := hfin.to_subtype
  have hae_scale : ∀ k : ℕ, ∀ᵐ ξ : Eucl d ∂volume,
      HasSum (fun j : ℕ ↦ ∑' M : G, waveletTerm a G ψ ((a ^ (k : ℤ)) • ξ) (j + 1 : ℤ) M)
        (1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2) := by
    intro k
    let Ak := scaleOrthogonalGL (d := d) (a ^ (k : ℤ)) (zpow_ne_zero (k : ℤ) ha_pos.ne') 1
    have hcomp := ae_comp_glEquiv Ak hlp
    filter_upwards [hcomp] with ξ hξ
    rw [scaleOrthogonal_one_toEuclideanLin] at hξ
    exact hξ.congr_fun fun j ↦ tsum_congr fun M ↦ rfl
  filter_upwards [ae_ne_zero_eucl, ae_all_iff.mpr hae_scale] with ξ hξ_ne hξ_k
  have hhas_k : ∀ k : ℕ,
      HasSum (fun p : ℕ × G ↦ waveletTerm a G ψ ξ ((p.1 + 1 : ℤ) - (k : ℤ)) p.2)
        (1 - ‖𝓕 (⇑φ.1) ((a ^ (k : ℤ)) • ξ)‖ ^ 2) := fun k ↦
    wavelet_zpow_shifted_hasSum ha_pos ξ k (hξ_k k)
  have hfin_le : ∀ s : Finset (ℤ × G), ∑ p ∈ s, waveletTerm a G ψ ξ p.1 p.2 ≤ 1 :=
    wavelet_zpow_finset_sum_le ξ hhas_k
  have hsumm : Summable (fun p : ℤ × G ↦ waveletTerm a G ψ ξ p.1 p.2) :=
    summable_of_sum_le (fun _ ↦ waveletTerm_nonneg _ _ _ _ _ _) hfin_le
  have htsum_le : ∑' p : ℤ × G, waveletTerm a G ψ ξ p.1 p.2 ≤ 1 :=
    Real.tsum_le_of_sum_le (fun _ ↦ waveletTerm_nonneg _ _ _ _ _ _) hfin_le
  have htsum_ge : 1 ≤ ∑' p : ℤ × G, waveletTerm a G ψ ξ p.1 p.2 :=
    wavelet_zpow_one_le_tsum ha hξ_ne hhas_k hsumm
  have hhas_w : HasSum (fun p : ℤ × G ↦ waveletTerm a G ψ ξ p.1 p.2) 1 := by
    rw [← le_antisymm htsum_le htsum_ge]
    exact hsumm.hasSum
  exact hhas_w.congr_fun fun _ ↦ rfl

/-- Vanishing-moment property: any $(a, G)$-admissible wavelet $\psi$ satisfies
$\widehat{\psi}(0) = 0$. -/
theorem fourier_zero_eq_zero_of_isWaveletAdmissible {d : ℕ} {a : ℝ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ) :
    𝓕 (⇑ψ.1) 0 = 0 := by
  rw [isWaveletAdmissible_def] at hadm
  obtain ⟨ha, hfin, hneg, hlp⟩ := hadm
  have ha_pos : 0 < a := by linarith
  let _instG : Fintype G := hfin.fintype
  have _hne : (ae (volume : Measure (Eucl d))).NeBot := volume_ae_neBot d
  obtain ⟨ξ₀, hξ₀⟩ := hlp.exists
  let M₀ : G := ⟨negOrthogonal d, hneg⟩
  let v : Eucl d := (((M₀.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ₀)
  have htend0 : Tendsto (fun j : ℕ ↦ ‖𝓕 (⇑ψ.1) ((a ^ (-(j + 1 : ℤ))) • v)‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hξ₀.summable.tendsto_atTop_zero
    have hsumm_G : Summable (fun M : G ↦
        ‖𝓕 (⇑ψ.1) ((a ^ (-(j + 1 : ℤ))) • (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ₀))‖ ^ 2) :=
      (@hasSum_fintype _ _ _ _ _instG _).summable
    exact hsumm_G.le_tsum M₀ (fun _ _ ↦ sq_nonneg _)
  have ha_inv_tend : Tendsto (fun j : ℕ ↦ a ^ (-(j + 1 : ℤ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ ↦ a⁻¹ ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha_pos.le) (inv_lt_one_of_one_lt₀ ha)
    have hpow1 : Tendsto (fun j : ℕ ↦ a⁻¹ ^ (j + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hpow
    refine hpow1.congr fun j ↦ ?_
    rw [neg_add, zpow_add₀ ha_pos.ne', zpow_neg, zpow_neg_one, zpow_natCast, inv_pow,
      pow_succ, mul_inv]
  have htend_val : Tendsto (fun j : ℕ ↦ ‖𝓕 (⇑ψ.1) ((a ^ (-(j + 1 : ℤ))) • v)‖ ^ 2)
      atTop (𝓝 (‖𝓕 (⇑ψ.1) 0‖ ^ 2)) := by
    have hsm : Tendsto (fun j : ℕ ↦ (a ^ (-(j + 1 : ℤ))) • v) atTop (𝓝 ((0 : ℝ) • v)) :=
      ha_inv_tend.smul tendsto_const_nhds
    rw [zero_smul] at hsm
    exact ((continuous_fourier_filter ψ).norm.pow 2).continuousAt.tendsto.comp hsm
  have hsq0 : ‖𝓕 (⇑ψ.1) 0‖ ^ 2 = 0 := tendsto_nhds_unique htend_val htend0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-! ### Wavelet Index Set, Parseval Frame, and Scattering Filter-Bank Equivalence -/

/-- Injectivity of the parameterization $(j, M) \mapsto a^j M$ in $\mathrm{GL}_d(\mathbb{R})$
for $d \ge 1$ and $a > 1$. -/
theorem scaleOrthogonalGL_zpow_inj {d : ℕ} [NeZero d] {a : ℝ} (ha : 1 < a) {j₁ j₂ : ℤ}
    {M₁ M₂ : Matrix.orthogonalGroup (Fin d) ℝ}
    (h : scaleOrthogonalGL (a ^ j₁) (zpow_ne_zero j₁ (by linarith)) M₁ =
      scaleOrthogonalGL (a ^ j₂) (zpow_ne_zero j₂ (by linarith)) M₂) :
    j₁ = j₂ ∧ M₁ = M₂ := by
  have ha_pos : 0 < a := by linarith
  have hdet : |(scaleOrthogonalGL (a ^ j₁) (zpow_ne_zero j₁ ha_pos.ne') M₁ :
      Matrix (Fin d) (Fin d) ℝ).det| =
      |(scaleOrthogonalGL (a ^ j₂) (zpow_ne_zero j₂ ha_pos.ne') M₂ :
      Matrix (Fin d) (Fin d) ℝ).det| :=
    congrArg (fun L : Matrix.GeneralLinearGroup (Fin d) ℝ ↦
      |(L : Matrix (Fin d) (Fin d) ℝ).det|) h
  have hdet_eq : ∀ (j : ℤ) (M : Matrix.orthogonalGroup (Fin d) ℝ),
      |(scaleOrthogonalGL (a ^ j) (zpow_ne_zero j ha_pos.ne') M :
        Matrix (Fin d) (Fin d) ℝ).det| = (a ^ d) ^ j := fun j M ↦ by
    rw [coe_scaleOrthogonalGL, Matrix.det_smul, Fintype.card_fin, abs_mul,
      abs_det_orthogonalGroup, mul_one, abs_of_pos (pow_pos (zpow_pos ha_pos j) d),
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [hdet_eq j₁ M₁, hdet_eq j₂ M₂] at hdet
  have had_gt : 1 < a ^ d := one_lt_pow₀ ha (NeZero.ne d)
  have hj : j₁ = j₂ := zpow_right_injective₀ (by linarith) had_gt.ne' hdet
  subst hj
  refine ⟨rfl, Subtype.ext ?_⟩
  have hmat := congrArg (fun L : Matrix.GeneralLinearGroup (Fin d) ℝ ↦
    (L : Matrix (Fin d) (Fin d) ℝ)) h
  rw [coe_scaleOrthogonalGL, coe_scaleOrthogonalGL] at hmat
  exact (smul_right_inj (zpow_ne_zero j₁ ha_pos.ne')).mp hmat

/-- Bijection $(Ioi\,(-J) \times G) \simeq \Lambda(a, G, J)$ for $d \ge 1$ and $a > 1$. -/
def waveletIndexSet_equiv {d : ℕ} [NeZero d] (a : ℝ) (ha : 1 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ) :
    (Ioi (-J) × G) ≃ waveletIndexSet a ha G J :=
  Equiv.ofBijective
    (fun p : Ioi (-J) × G ↦
      ⟨scaleOrthogonalGL (a ^ p.1.1) (zpow_ne_zero p.1.1 (by linarith)) p.2.1,
        by rw [waveletIndexSet_def]; exact ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩)
    (by
      constructor
      · rintro ⟨⟨j₁, hj₁⟩, ⟨M₁, hM₁⟩⟩ ⟨⟨j₂, hj₂⟩, ⟨M₂, hM₂⟩⟩ heq
        have hL := congrArg Subtype.val heq
        rcases scaleOrthogonalGL_zpow_inj ha hL with ⟨rfl, rfl⟩
        rfl
      · rintro ⟨L, hL⟩
        rw [waveletIndexSet_def] at hL
        rcases hL with ⟨j, hj, M, hM, rfl⟩
        exact ⟨(⟨j, hj⟩, ⟨M, hM⟩), rfl⟩)

/-- Underlying $\mathrm{GL}_d(\mathbb{R})$ matrix of `waveletIndexSet_equiv`. -/
@[simp]
theorem waveletIndexSet_equiv_coe_apply {d : ℕ} [NeZero d] (a : ℝ) (ha : 1 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ) (p : Ioi (-J) × G) :
    ((waveletIndexSet_equiv a ha G J p).1 : Matrix.GeneralLinearGroup (Fin d) ℝ) =
      scaleOrthogonalGL (a ^ p.1.1) (zpow_ne_zero p.1.1 (by linarith)) p.2.1 := by
  rfl

/-- Countability of the wavelet index set $\Lambda(a, G, J)$ for $d \ge 1$ and finite $G$. -/
theorem countable_waveletIndexSet {d : ℕ} [NeZero d] {a : ℝ} (ha : 1 < a)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hfin : (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)).Finite) (J : ℤ) :
    (waveletIndexSet a ha G J).Countable := by
  have : Finite G := hfin.to_subtype
  have : Countable (Ioi (-J) × G) := inferInstance
  exact (Countable.of_equiv _ (waveletIndexSet_equiv a ha G J)).to_set

private lemma hasSum_waveletIndexSet_of_isWaveletAdmissible {d : ℕ} [NeZero d] {a : ℝ}
    {ha : 1 < a} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ) :
    ∀ᵐ ξ : Eucl d ∂volume,
      HasSum (fun L : waveletIndexSet a ha G J ↦ ‖𝓕 (⇑(waveletFilter ψ L.1).1) ξ‖ ^ 2)
        (1 - ‖𝓕 (⇑(waveletLowPass a ha J φ).1) ξ‖ ^ 2) := by
  rw [isWaveletAdmissible_def] at hadm
  obtain ⟨_, hfin, _, hlp⟩ := hadm
  have ha_pos : 0 < a := by linarith
  let _instG : Fintype G := hfin.fintype
  let AJ := scaleOrthogonalGL (d := d) (a ^ J) (zpow_ne_zero J ha_pos.ne') 1
  have hcomp := ae_comp_glEquiv AJ hlp
  filter_upwards [hcomp] with ξ hξ
  rw [scaleOrthogonal_one_toEuclideanLin, ← fourier_waveletLowPass a ha J φ ξ] at hξ
  let e_Ioi : ℕ ≃ Ioi (-J) :=
    { toFun := fun n ↦ ⟨-J + (n : ℤ) + 1, by simp only [mem_Ioi]; omega⟩
      invFun := fun k ↦ (k.1 + J - 1).toNat
      left_inv := fun n ↦ by dsimp; omega
      right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (by simp only [mem_Ioi] at hk; dsimp; omega) }
  let e_all : ℕ × G ≃ waveletIndexSet a ha G J :=
    (e_Ioi.prodCongr (Equiv.refl G)).trans (waveletIndexSet_equiv a ha G J)
  have hterm_eq : ∀ (n : ℕ) (M : G),
      ‖𝓕 (⇑(waveletFilter ψ (e_all (n, M)).1).1) ξ‖ ^ 2 =
        ‖𝓕 (⇑ψ.1) ((a ^ (-(n + 1 : ℤ))) • (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((a ^ J) • ξ)))‖ ^ 2 := fun n M ↦ by
    have hL : (e_all (n, M)).1 =
        scaleOrthogonalGL (a ^ (-J + (n : ℤ) + 1)) (zpow_ne_zero _ ha_pos.ne') M.1 := by
      simp only [e_all, Equiv.trans_apply, Equiv.prodCongr_apply,
        waveletIndexSet_equiv_coe_apply]
      rfl
    have hscale : (a ^ (-(n + 1 : ℤ))) •
        (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((a ^ J) • ξ)) =
        (a ^ (-J + (n : ℤ) + 1))⁻¹ •
          (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ) := by
      rw [map_smul, smul_smul, ← zpow_neg, ← zpow_add₀ ha_pos.ne',
        show (-(n + 1 : ℤ) + J : ℤ) = -(-J + (n : ℤ) + 1) by ring]
    rw [hL, fourier_waveletFilter_scaleOrthogonal, hscale]
  have hprod := hasSum_nat_prod_of_nonneg_finite
    (fun (n : ℕ) (M : G) ↦ ‖𝓕 (⇑(waveletFilter ψ (e_all (n, M)).1).1) ξ‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _)
    (hξ.congr_fun fun n ↦ tsum_congr fun M ↦ hterm_eq n M)
  exact (e_all.hasSum_iff (f := fun L : waveletIndexSet a ha G J ↦
    ‖𝓕 (⇑(waveletFilter ψ L.1).1) ξ‖ ^ 2)).mp hprod

/-- If $\widehat{\phi}(0) \ne 0$, the coarse low-pass filter $\phi_J$ cannot lie in the high-pass
wavelet set $\mathrm{Wav}(\psi, a, G, J)$. -/
theorem waveletLowPass_not_mem_waveletSet_of_fourier_zero_ne_zero {d : ℕ}
    {a : ℝ} {ha : 1 < a} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ}
    {ψ φ : FilterFun d} (hadm : IsWaveletAdmissible a G ψ φ) (hφ0 : 𝓕 (⇑φ.1) 0 ≠ 0) :
    waveletLowPass a ha J φ ∉ waveletSet ψ a ha G J := by
  rw [waveletSet_def]
  rintro ⟨L, hL, hEq⟩
  rw [waveletIndexSet_def] at hL
  rcases hL with ⟨j, _, M, _, rfl⟩
  have hf0 := congrArg (fun χ' : FilterFun d ↦ 𝓕 (⇑χ'.1) 0) hEq
  rw [fourier_waveletFilter_scaleOrthogonal, fourier_waveletLowPass, map_zero, smul_zero, smul_zero,
    fourier_zero_eq_zero_of_isWaveletAdmissible hadm] at hf0
  exact hφ0 hf0.symm

private lemma wavelet_orbitSum_le_of_eq {d : ℕ} [NeZero d] {a : ℝ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G] {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    (hlp : ∀ᵐ ξ : Eucl d ∂volume, HasSum (fun j : ℕ ↦ ∑' M : G,
      ‖𝓕 (⇑ψ.1) ((a ^ (-(j + 1 : ℤ))) •
        (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2)
      (1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2))
    {k₀ : ℤ} {M₀ : Matrix.orthogonalGroup (Fin d) ℝ} (hM₀ : M₀ ∈ G)
    (hφ_eq : ∀ ξ : Eucl d, 𝓕 (⇑φ.1) ξ = 𝓕 (⇑ψ.1) ((a ^ (-k₀)) •
      (((M₀⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))) :
    ∀ᵐ ξ : Eucl d ∂volume,
      (∑ M : G, ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ^ 2) ≤
      (∑ M : G, ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((a ^ (-k₀)) • ξ))‖ ^ 2) := by
  filter_upwards [hlp, hasSum_zpow_of_isWaveletAdmissible hadm] with ξ hξ_adm hξ_zpow
  let emb : (Unit ⊕ ℕ) × G → ℤ × G := fun q ↦
    match q.1 with
    | Sum.inl () => (0, q.2)
    | Sum.inr n => ((n + 1 : ℤ), q.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁ | n₁, M₁⟩ ⟨a₂ | n₂, M₂⟩ h <;> simp only [emb] at h
    · exact Prod.ext rfl (Prod.mk.inj h).2
    · exact absurd (Prod.mk.inj h).1 (by omega)
    · exact absurd (Prod.mk.inj h).1 (by omega)
    · exact Prod.ext (congrArg Sum.inr (by have := (Prod.mk.inj h).1; omega)) (Prod.mk.inj h).2
  have hsumm_sub : Summable (fun q : (Unit ⊕ ℕ) × G ↦ waveletTerm a G ψ ξ (emb q).1 (emb q).2) :=
    hξ_zpow.summable.comp_injective hemb_inj
  have hsub_le : ∑' q : (Unit ⊕ ℕ) × G, waveletTerm a G ψ ξ (emb q).1 (emb q).2 ≤ 1 := by
    rw [← hξ_zpow.tsum_eq]
    exact hsumm_sub.tsum_le_tsum_of_inj emb hemb_inj
      (fun _ _ ↦ waveletTerm_nonneg _ _ _ _ _ _) (fun _ ↦ le_rfl) hξ_zpow.summable
  let e_split : (Unit ⊕ ℕ) × G ≃ G ⊕ (ℕ × G) :=
    (Equiv.sumProdDistrib Unit ℕ G).trans ((Equiv.punitProd G).sumCongr (Equiv.refl (ℕ × G)))
  have hsumm_G : Summable (fun M : G ↦ waveletTerm a G ψ ξ 0 M) :=
    (hasSum_fintype _).summable
  have hsumm_N : Summable (fun p : ℕ × G ↦ waveletTerm a G ψ ξ (p.1 + 1 : ℤ) p.2) := by
    have hsub := hsumm_sub.comp_injective e_split.symm.injective
    refine (hsub.comp_injective (i := Sum.inr) Sum.inr_injective).congr fun p ↦ ?_
    simp [e_split, emb]
  have hsum_split : ∑' q : (Unit ⊕ ℕ) × G, waveletTerm a G ψ ξ (emb q).1 (emb q).2 =
      (∑ M : G, ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ^ 2) +
        ∑' p : ℕ × G, waveletTerm a G ψ ξ (p.1 + 1 : ℤ) p.2 := by
    rw [← e_split.symm.tsum_eq,
      Summable.tsum_sum (hsumm_G.congr fun M ↦ by simp [e_split, emb])
        (hsumm_N.congr fun p ↦ by simp [e_split, emb])]
    · congr 1
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      simp [e_split, emb, waveletTerm]
  have hadm_prod := hasSum_nat_prod_of_nonneg_finite
    (fun (n : ℕ) (M : G) ↦ waveletTerm a G ψ ξ (n + 1 : ℤ) M)
    (fun _ M ↦ waveletTerm_nonneg _ _ _ _ _ M)
    (hξ_adm.congr_fun fun _ ↦ tsum_congr fun _ ↦ rfl)
  have hprod_eq : ∑' p : ℕ × G, waveletTerm a G ψ ξ (p.1 + 1 : ℤ) p.2 =
      1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2 := hadm_prod.tsum_eq
  have hw_le_φ :
      (∑ M : G, ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ^ 2) ≤ ‖𝓕 (⇑φ.1) ξ‖ ^ 2 := by
    rw [hsum_split, hprod_eq] at hsub_le
    linarith
  have hφ_le_w : ‖𝓕 (⇑φ.1) ξ‖ ^ 2 ≤
      (∑ M : G, ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((a ^ (-k₀)) • ξ))‖ ^ 2) := by
    rw [hφ_eq ξ]
    have hterm_eq : ‖𝓕 (⇑ψ.1) ((a ^ (-k₀)) • (((M₀⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2 =
        ‖𝓕 (⇑ψ.1) ((((⟨M₀, hM₀⟩ : G).1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((a ^ (-k₀)) • ξ))‖ ^ 2 := by
      rw [map_smul]
    rw [hterm_eq]
    exact Finset.single_le_sum (f := fun M : G ↦ ‖𝓕 (⇑ψ.1) (((M.1⁻¹ :
        Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
          ((a ^ (-k₀)) • ξ))‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨M₀, hM₀⟩ : G))
  exact hw_le_φ.trans hφ_le_w

private lemma wavelet_iter_le_zero_of_orbit_le {d : ℕ} {a : ℝ} (ha_lt : 1 < a) {k₀ : ℤ}
    (hk₀_pos : 1 ≤ k₀) (w : Eucl d → ℝ) (hw_cont : Continuous w) (hw0 : w 0 = 0)
    (hw_nn : ∀ ξ : Eucl d, 0 ≤ w ξ)
    (hae_le : ∀ᵐ ξ : Eucl d ∂volume, w ξ ≤ w ((a ^ (-k₀)) • ξ)) :
    ∀ ξ : Eucl d, w ξ = 0 := by
  have ha_pos : 0 < a := by linarith
  have h_all : ∀ ξ : Eucl d, w ξ ≤ w ((a ^ (-k₀)) • ξ) := by
    intro ξ
    by_contra hlt
    have hopen : IsOpen {ζ : Eucl d | w ((a ^ (-k₀)) • ζ) < w ζ} :=
      isOpen_lt (hw_cont.comp (continuous_const_smul _)) hw_cont
    have hpos := hopen.measure_ne_zero volume ⟨ξ, not_le.mp hlt⟩
    have hnull : volume {ζ : Eucl d | ¬ w ζ ≤ w ((a ^ (-k₀)) • ζ)} = 0 := ae_iff.mp hae_le
    exact hpos (by simpa [not_le] using hnull)
  have h_iter : ∀ n : ℕ, ∀ ξ : Eucl d, w ξ ≤ w ((a ^ (-(n : ℤ) * k₀)) • ξ) := fun n ξ ↦ by
    induction n generalizing ξ with
    | zero => simp
    | succ n ih =>
      calc w ξ ≤ w ((a ^ (-(n : ℤ) * k₀)) • ξ) := ih ξ
        _ ≤ w ((a ^ (-k₀)) • ((a ^ (-(n : ℤ) * k₀)) • ξ)) := h_all _
        _ = w ((a ^ (-((n + 1 : ℕ) : ℤ) * k₀)) • ξ) := by
            rw [smul_smul, ← zpow_add₀ ha_pos.ne',
              show -k₀ + -(n : ℤ) * k₀ = -((n + 1 : ℕ) : ℤ) * k₀ by push_cast; ring]
  intro ξ
  have ha_inv_tend : Tendsto (fun n : ℕ ↦ a ^ (-(n : ℤ) * k₀)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ a⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha_pos.le)
        (inv_lt_one_of_one_lt₀ ha_lt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun _ ↦ (zpow_pos ha_pos _).le)
      (Eventually.of_forall fun n ↦ ?_)
    rw [← zpow_natCast, inv_zpow, ← zpow_neg]
    have hexp : -(n : ℤ) * k₀ ≤ -(n : ℤ) := by nlinarith
    exact zpow_le_zpow_right₀ ha_lt.le hexp
  have hw_tend : Tendsto (fun n : ℕ ↦ w ((a ^ (-(n : ℤ) * k₀)) • ξ)) atTop (𝓝 (w 0)) := by
    have hsm : Tendsto (fun n : ℕ ↦ (a ^ (-(n : ℤ) * k₀)) • ξ) atTop (𝓝 ((0 : ℝ) • ξ)) :=
      ha_inv_tend.smul tendsto_const_nhds
    rw [zero_smul] at hsm
    exact hw_cont.continuousAt.tendsto.comp hsm
  rw [hw0] at hw_tend
  have hle0 : w ξ ≤ 0 := ge_of_tendsto hw_tend (Eventually.of_forall fun n ↦ h_iter n ξ)
  exact le_antisymm hle0 (hw_nn ξ)

private def waveletOrbitSum {d : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (ψ : FilterFun d) (ξ : Eucl d) : ℝ :=
  ∑ M : G, ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ^ 2

private lemma waveletOrbitSum_continuous {d : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G] (ψ : FilterFun d) :
    Continuous (waveletOrbitSum (G := G) ψ) := by
  unfold waveletOrbitSum
  exact continuous_finset_sum_real Finset.univ
    (fun (M : G) (ξ : Eucl d) ↦ ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ^ 2)
    fun M _ ↦ ((continuous_fourier_filter ψ).comp
      (Matrix.toEuclideanLin ((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ)).continuous_of_finiteDimensional).norm.pow 2

private lemma waveletOrbitSum_zero {d : ℕ} {a : ℝ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G] {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ) :
    waveletOrbitSum (G := G) ψ 0 = 0 := by
  rw [waveletOrbitSum]
  simp only [map_zero, fourier_zero_eq_zero_of_isWaveletAdmissible hadm, norm_zero,
    zero_pow two_ne_zero, Finset.sum_const_zero]

private lemma fourier_eq_zero_of_waveletOrbitSum_eq_zero {d : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G] (ψ : FilterFun d)
    (hw0 : ∀ ξ : Eucl d, waveletOrbitSum (G := G) ψ ξ = 0) (ξ : Eucl d) :
    𝓕 (⇑ψ.1) ξ = 0 := by
  have h0 : (∑ M : G, ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ^ 2) = 0 := hw0 ξ
  have hle := (Finset.single_le_sum (f := fun M : G ↦
    ‖𝓕 (⇑ψ.1) (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨1, G.one_mem⟩ : G))).trans_eq h0
  have h1 : (((⟨1, G.one_mem⟩ : G).1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ = ξ := by
    rw [inv_one, OneMemClass.coe_one, toEuclideanLin_one_apply]
  rw [h1] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

private lemma waveletLowPass_eq_fourier_shift {d : ℕ} {a : ℝ} (ha : 1 < a) {J j₀ : ℤ}
    {M₀ : Matrix.orthogonalGroup (Fin d) ℝ} {ψ φ : FilterFun d}
    (hEq : waveletFilter ψ (scaleOrthogonalGL (a ^ j₀)
      (zpow_ne_zero j₀ (by linarith)) M₀) = waveletLowPass a ha J φ)
    (ξ : Eucl d) :
    𝓕 (⇑φ.1) ξ = 𝓕 (⇑ψ.1) ((a ^ (-(j₀ + J))) •
      (((M₀⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)) := by
  have ha_pos : 0 < a := by linarith
  have hf := congrArg (fun χ' : FilterFun d ↦ 𝓕 (⇑χ'.1) ((a ^ (-J)) • ξ)) hEq
  rw [fourier_waveletLowPass, fourier_waveletFilter_scaleOrthogonal, smul_smul,
    ← zpow_add₀ ha_pos.ne', add_neg_cancel, zpow_zero, one_smul] at hf
  rw [← hf, map_smul, smul_smul, ← zpow_neg a j₀, ← zpow_add₀ ha_pos.ne',
    show -j₀ + -J = -(j₀ + J) by ring]

private lemma waveletLowPass_not_mem_aux {d : ℕ} [NeZero d] {a : ℝ} (ha_lt : 1 < a)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Finite G] {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    (hlp : ∀ᵐ ξ : Eucl d ∂volume, HasSum (fun j : ℕ ↦ ∑' M : G,
      ‖𝓕 (⇑ψ.1) ((a ^ (-(j + 1 : ℤ))) •
        (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2)
      (1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2))
    {j₀ : ℤ} (hj₀ : -J < j₀) {M₀ : Matrix.orthogonalGroup (Fin d) ℝ} (hM₀ : M₀ ∈ G)
    (hEq : waveletFilter ψ (scaleOrthogonalGL (a ^ j₀)
      (zpow_ne_zero j₀ (by linarith)) M₀) = waveletLowPass a ha_lt J φ) :
    False := by
  let _instG : Fintype G := Fintype.ofFinite G
  have hk₀_pos : 1 ≤ j₀ + J := by omega
  have hae_le : ∀ᵐ ξ : Eucl d ∂volume,
      waveletOrbitSum (G := G) ψ ξ ≤ waveletOrbitSum (G := G) ψ ((a ^ (-(j₀ + J))) • ξ) :=
    wavelet_orbitSum_le_of_eq hadm hlp hM₀ (waveletLowPass_eq_fourier_shift ha_lt hEq)
  have hw_eq0 : ∀ ξ : Eucl d, waveletOrbitSum (G := G) ψ ξ = 0 :=
    wavelet_iter_le_zero_of_orbit_le ha_lt hk₀_pos (waveletOrbitSum (G := G) ψ)
      (waveletOrbitSum_continuous ψ) (waveletOrbitSum_zero hadm)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hae_le
  have hψ0 := fourier_eq_zero_of_waveletOrbitSum_eq_zero ψ hw_eq0
  have _hne : (ae (volume : Measure (Eucl d))).NeBot := volume_ae_neBot d
  obtain ⟨ξ, hξ⟩ := (hasSum_zpow_of_isWaveletAdmissible hadm).exists
  have hzero : ∀ p : ℤ × G, (0 : ℝ) = ‖𝓕 (⇑ψ.1) ((a ^ (-p.1)) •
      (((p.2.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2 := fun p ↦ by
    rw [hψ0, norm_zero, zero_pow two_ne_zero]
  have hts := (hξ.congr_fun hzero).tsum_eq
  rw [tsum_zero] at hts
  exact zero_ne_one hts

/-- Unconditional disjointness $\phi_J \notin \mathrm{Wav}(\psi, a, G, J)$ for any
$(a, G)$-admissible wavelet pair $(\psi, \phi)$ in positive dimension $d \ge 1$. -/
theorem waveletLowPass_not_mem_waveletSet {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ) :
    waveletLowPass a ha J φ ∉ waveletSet ψ a ha G J := by
  rw [waveletSet_def]
  rintro ⟨L₀, hL₀, hEq⟩
  rw [waveletIndexSet_def] at hL₀
  rcases hL₀ with ⟨j₀, hj₀, M₀, hM₀, rfl⟩
  have hadm' := hadm
  rw [isWaveletAdmissible_def] at hadm'
  obtain ⟨_, hfin, _, hlp⟩ := hadm'
  have : Finite G := hfin.to_subtype
  exact waveletLowPass_not_mem_aux ha hadm hlp hj₀ hM₀ hEq

/-- Sufficiency of injectivity of $\lambda \mapsto \psi_\lambda$ on $\Lambda(a, G, J)$ for
$(\phi_J, \mathrm{Wav}(\psi, a, G, J))$ to form a scattering filter bank. -/
theorem isScatteringFilterBank_wavelet_of_injOn {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    (hinj : Set.InjOn (waveletFilter ψ) (waveletIndexSet a ha G J))
    (hnotmem : waveletLowPass a ha J φ ∉ waveletSet ψ a ha G J) :
    IsScatteringFilterBank (waveletLowPass a ha J φ) (waveletSet ψ a ha G J) := by
  have hfin : (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)).Finite :=
    ((isWaveletAdmissible_def a G ψ φ).mp hadm).2.1
  have hcnt : (waveletSet ψ a ha G J).Countable := by
    rw [waveletSet_def]
    exact (countable_waveletIndexSet ha hfin J).image (waveletFilter ψ)
  refine isScatteringFilterBank_of_littlewoodPaley (waveletLowPass a ha J φ)
    (waveletSet ψ a ha G J) hcnt hnotmem ?_
  let f : waveletIndexSet a ha G J → waveletSet ψ a ha G J := fun L ↦
    ⟨waveletFilter ψ L.1, by rw [waveletSet_def]; exact mem_image_of_mem _ L.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun L₁ L₂ h ↦ Subtype.ext (hinj L₁.2 L₂.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨φ', hφ'⟩
    rw [waveletSet_def] at hφ'
    rcases hφ' with ⟨L, hL, rfl⟩
    exact ⟨⟨L, hL⟩, rfl⟩
  let e : waveletIndexSet a ha G J ≃ waveletSet ψ a ha G J := Equiv.ofBijective f hf_bij
  filter_upwards [hasSum_waveletIndexSet_of_isWaveletAdmissible (ha := ha) (J := J) hadm]
    with ξ hξ
  exact (e.hasSum_iff (f := fun φ' : waveletSet ψ a ha G J ↦ ‖𝓕 (⇑φ'.1.1) ξ‖ ^ 2)).mp hξ

/-- Under injectivity of $\lambda \mapsto \psi_\lambda$ on $\Lambda(a, G, J)$,
$\{\phi_J\} \cup \mathrm{Wav}(\psi, a, G, J)$ forms a semi-discrete Parseval frame. -/
theorem isSemiDiscreteParsevalFrame_wavelet_of_injOn {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    (hinj : Set.InjOn (waveletFilter ψ) (waveletIndexSet a ha G J)) :
    IsSemiDiscreteParsevalFrame (insert (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)) := by
  let _instBank := isScatteringFilterBank_wavelet_of_injOn hadm hinj
    (waveletLowPass_not_mem_waveletSet hadm)
  exact isSemiDiscreteParsevalFrame_insert _ _

/-- Exact equivalence: for an $(a, G)$-admissible pair $(\psi, \phi)$ in dimension $d \ge 1$ with
$\phi_J \notin \mathrm{Wav}(\psi, a, G, J)$, $(\phi_J, \mathrm{Wav}(\psi, a, G, J))$ is a
scattering filter bank if and only if $\lambda \mapsto \psi_\lambda$ is injective on
$\Lambda(a, G, J)$. -/
theorem isScatteringFilterBank_wavelet_iff {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    (hnotmem : waveletLowPass a ha J φ ∉ waveletSet ψ a ha G J) :
    IsScatteringFilterBank (waveletLowPass a ha J φ) (waveletSet ψ a ha G J) ↔
      Set.InjOn (waveletFilter ψ) (waveletIndexSet a ha G J) := by
  classical
  refine ⟨fun hbank ↦ ?_, fun hinj ↦ isScatteringFilterBank_wavelet_of_injOn hadm hinj hnotmem⟩
  let _instBank := hbank
  by_contra hnotinj
  rw [Set.InjOn] at hnotinj
  push Not at hnotinj
  obtain ⟨L₁, hL₁, L₂, hL₂, heq, hne⟩ := hnotinj
  let f : waveletIndexSet a ha G J → waveletSet ψ a ha G J := fun L ↦
    ⟨waveletFilter ψ L.1, by rw [waveletSet_def]; exact mem_image_of_mem _ L.2⟩
  have hf_surj : Function.Surjective f := fun ⟨φ', hφ'⟩ ↦ by
    rw [waveletSet_def] at hφ'
    rcases hφ' with ⟨L, hL, rfl⟩
    exact ⟨⟨L, hL⟩, rfl⟩
  let s : waveletSet ψ a ha G J → waveletIndexSet a ha G J := Function.surjInv hf_surj
  have hs_inv : ∀ φ' : waveletSet ψ a ha G J, f (s φ') = φ' := Function.surjInv_eq hf_surj
  have hs_inj : Function.Injective s := fun φ₁ φ₂ h ↦ by
    have := congrArg f h
    rwa [hs_inv, hs_inv] at this
  have hnot_both : ¬ (⟨L₁, hL₁⟩ ∈ Set.range s ∧ ⟨L₂, hL₂⟩ ∈ Set.range s) := by
    rintro ⟨⟨φ₁, h₁⟩, ⟨φ₂, h₂⟩⟩
    have hf1 : f ⟨L₁, hL₁⟩ = φ₁ := by rw [← h₁, hs_inv]
    have hf2 : f ⟨L₂, hL₂⟩ = φ₂ := by rw [← h₂, hs_inv]
    have hfeq : f ⟨L₁, hL₁⟩ = f ⟨L₂, hL₂⟩ := Subtype.ext heq
    have hφeq : φ₁ = φ₂ := hf1.symm.trans (hfeq.trans hf2)
    have hLeq : (⟨L₁, hL₁⟩ : waveletIndexSet a ha G J) = ⟨L₂, hL₂⟩ := by
      rw [← h₁, ← h₂, hφeq]
    exact hne (congrArg Subtype.val hLeq)
  let L₀ : waveletIndexSet a ha G J :=
    if ⟨L₁, hL₁⟩ ∈ Set.range s then ⟨L₂, hL₂⟩ else ⟨L₁, hL₁⟩
  have hL₀_not : L₀ ∉ Set.range s := by
    dsimp only [L₀]
    split_ifs with h1
    · exact fun h2 ↦ hnot_both ⟨h1, h2⟩
    · exact h1
  have hL₀_flt : waveletFilter ψ L₀.1 = waveletFilter ψ L₁ := by
    dsimp only [L₀]
    split_ifs
    · exact heq.symm
    · rfl
  let emb : Option (waveletSet ψ a ha G J) → waveletIndexSet a ha G J :=
    Option.elim' L₀ s
  have hemb_inj : Function.Injective emb := by
    rintro (a₁ | a₁) (a₂ | a₂) h
    · rfl
    · exact False.elim (hL₀_not ⟨a₂, h.symm⟩)
    · exact False.elim (hL₀_not ⟨a₁, h⟩)
    · exact congrArg some (hs_inj h)
  have hae_zero : ∀ᵐ ξ : Eucl d ∂volume, 𝓕 (⇑(waveletFilter ψ L₁).1) ξ = 0 := by
    filter_upwards [littlewoodPaley_ae (waveletLowPass a ha J φ) (waveletSet ψ a ha G J),
      hasSum_waveletIndexSet_of_isWaveletAdmissible hadm] with ξ hlp_set hlp_idx
    have hsumm_opt : Summable (fun q : Option (waveletSet ψ a ha G J) ↦
        ‖𝓕 (⇑(waveletFilter ψ (emb q).1).1) ξ‖ ^ 2) :=
      hlp_idx.summable.comp_injective hemb_inj
    have hle_sum : ∑' q : Option (waveletSet ψ a ha G J),
        ‖𝓕 (⇑(waveletFilter ψ (emb q).1).1) ξ‖ ^ 2 ≤
        1 - ‖𝓕 (⇑(waveletLowPass a ha J φ).1) ξ‖ ^ 2 := by
      rw [← hlp_idx.tsum_eq]
      exact hsumm_opt.tsum_le_tsum_of_inj emb hemb_inj
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hlp_idx.summable
    have hopt_eq : ∑' q : Option (waveletSet ψ a ha G J),
        ‖𝓕 (⇑(waveletFilter ψ (emb q).1).1) ξ‖ ^ 2 =
        ‖𝓕 (⇑(waveletFilter ψ L₁).1) ξ‖ ^ 2 +
          ∑' φ' : waveletSet ψ a ha G J, ‖𝓕 (⇑φ'.1.1) ξ‖ ^ 2 := by
      have hsumm_tail : Summable (fun φ' : waveletSet ψ a ha G J ↦ ‖𝓕 (⇑φ'.1.1) ξ‖ ^ 2) :=
        hlp_set.summable
      have heq_opt : (fun q : Option (waveletSet ψ a ha G J) ↦
          ‖𝓕 (⇑(waveletFilter ψ (emb q).1).1) ξ‖ ^ 2) =
          Option.elim' (‖𝓕 (⇑(waveletFilter ψ L₁).1) ξ‖ ^ 2)
            (fun φ' : waveletSet ψ a ha G J ↦ ‖𝓕 (⇑φ'.1.1) ξ‖ ^ 2) := by
        ext (φ' | φ')
        · simp [emb, hL₀_flt]
        · have hf_val : waveletFilter ψ (s φ').1 = φ'.1 := congrArg Subtype.val (hs_inv φ')
          simp [emb, hf_val]
      rw [heq_opt, tsum_option' _ _ hsumm_tail]
    rw [hopt_eq, hlp_set.tsum_eq] at hle_sum
    have hsq0 : ‖𝓕 (⇑(waveletFilter ψ L₁).1) ξ‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hflt_zero : ∀ ξ : Eucl d, 𝓕 (⇑(waveletFilter ψ L₁).1) ξ = 0 := by
    intro ξ
    by_contra hne0
    have hopen : IsOpen {ζ : Eucl d | 𝓕 (⇑(waveletFilter ψ L₁).1) ζ ≠ 0} :=
      isOpen_ne_fun (continuous_fourier_filter _) continuous_const
    have hpos := hopen.measure_ne_zero volume ⟨ξ, hne0⟩
    have hnull : volume {ζ : Eucl d | ¬ 𝓕 (⇑(waveletFilter ψ L₁).1) ζ = 0} = 0 :=
      ae_iff.mp hae_zero
    exact hpos hnull
  rw [waveletIndexSet_def] at hL₁
  rcases hL₁ with ⟨j₁, _, M₁, _, rfl⟩
  have ha_pos : 0 < a := by linarith [((isWaveletAdmissible_def a G ψ φ).mp hadm).1]
  have hψ_zero : ∀ ζ : Eucl d, 𝓕 (⇑ψ.1) ζ = 0 := fun ζ ↦ by
    have h0 := hflt_zero ((a ^ j₁) • (M₁ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ζ)
    rw [fourier_waveletFilter_scaleOrthogonal, map_smul, smul_smul, inv_mul_cancel₀
      (zpow_ne_zero j₁ ha_pos.ne'), one_smul, ← toEuclideanLin_mul_apply] at h0
    have hmul : ((M₁⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
        (M₁ : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    rw [hmul] at h0
    simpa using h0
  have _hne : (ae (volume : Measure (Eucl d))).NeBot := volume_ae_neBot d
  obtain ⟨ξ, hξ⟩ := (hasSum_zpow_of_isWaveletAdmissible hadm).exists
  have hzero : (fun p : ℤ × G ↦ ‖𝓕 (⇑ψ.1) ((a ^ (-p.1)) •
      (((p.2.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2) = fun _ ↦ 0 := by
    ext p; simp [hψ_zero]
  rw [hzero] at hξ
  exact zero_ne_one (hasSum_zero.unique hξ)

/-! ### Symmetric 1D Counterexample to Unconditioned Wavelet Parseval Frames -/

private lemma integrable_evenWavelet1D_aux :
    let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let ψ₀ := meyerMother 2 one_lt_two
    let ψ₁ := waveletFilter ψ₀ (scaleOrthogonalGL 1 one_ne_zero (negOrthogonal 1))
    Integrable (⇑(c • ψ₀.1 + c • ψ₁.1)) volume := by
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let ψ₀ := meyerMother 2 one_lt_two
  let ψ₁ := waveletFilter ψ₀ (scaleOrthogonalGL 1 one_ne_zero (negOrthogonal 1))
  have hae : (fun x : Eucl 1 ↦ c • ψ₀.1 x + c • ψ₁.1 x) =ᵐ[volume]
      (⇑(c • ψ₀.1 + c • ψ₁.1)) := by
    filter_upwards [Lp.coeFn_add (c • ψ₀.1) (c • ψ₁.1),
      Lp.coeFn_smul c ψ₀.1, Lp.coeFn_smul c ψ₁.1] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply]
  exact ((Integrable.smul c ψ₀.2).add (Integrable.smul c ψ₁.2)).congr hae

/-- Even 1D mother wavelet $\psi_{\mathrm{even}} = 2^{-1/2} (\psi_{\mathrm{Meyer}} +
\psi_{\mathrm{Meyer}}^-)$ constructed from the smooth base-2 Meyer mother wavelet and its
spatial reflection. -/
def evenWavelet1D : FilterFun 1 :=
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let ψ₀ := meyerMother 2 one_lt_two
  let ψ₁ := waveletFilter ψ₀ (scaleOrthogonalGL 1 one_ne_zero (negOrthogonal 1))
  ⟨c • ψ₀.1 + c • ψ₁.1, integrable_evenWavelet1D_aux⟩

/-- Definitional unfolding of the $L^2$ representative of `evenWavelet1D`. -/
theorem evenWavelet1D_def :
    evenWavelet1D.1 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (meyerMother 2 one_lt_two).1 +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (waveletFilter (meyerMother 2 one_lt_two)
          (scaleOrthogonalGL 1 one_ne_zero (negOrthogonal 1))).1 := by
  rfl

/-- Pointwise Fourier transform of `evenWavelet1D`. -/
@[simp]
theorem fourier_evenWavelet1D (ξ : Eucl 1) :
    𝓕 (⇑evenWavelet1D.1) ξ = ((Real.sqrt 2)⁻¹ : ℝ) *
      (𝓕 (⇑(meyerMother 2 one_lt_two).1) ξ + 𝓕 (⇑(meyerMother 2 one_lt_two).1) (-ξ)) := by
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let ψ₀ := meyerMother 2 one_lt_two
  let ψ₁ := waveletFilter ψ₀ (scaleOrthogonalGL 1 one_ne_zero (negOrthogonal 1))
  have hae : (evenWavelet1D.1 : Eucl 1 → ℂ) =ᵐ[volume]
      fun x ↦ c * ψ₀.1 x + c * ψ₁.1 x := by
    filter_upwards [Lp.coeFn_add (c • ψ₀.1) (c • ψ₁.1),
      Lp.coeFn_smul c ψ₀.1, Lp.coeFn_smul c ψ₁.1] with x hadd h1 h2
    rw [evenWavelet1D_def, hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
  rw [fourier_congr_ae hae ξ, Real.fourier_eq]
  have hchar : Continuous fun x : Eucl 1 ↦ (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg))
  have hint1 : Integrable (fun x : Eucl 1 ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (c * ψ₀.1 x)) volume := by
    have hmeas : AEStronglyMeasurable (fun x : Eucl 1 ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (c * ψ₀.1 x)) volume :=
      (hchar.aestronglyMeasurable.mul (Integrable.const_mul ψ₀.2 c).aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ by simp [Circle.smul_def, smul_eq_mul])
    refine Integrable.mono' ((Integrable.norm ψ₀.2).const_mul ‖c‖) hmeas
      (Eventually.of_forall fun x ↦ ?_)
    simp [Circle.smul_def, smul_eq_mul]
  have hint2 : Integrable (fun x : Eucl 1 ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (c * ψ₁.1 x)) volume := by
    have hmeas : AEStronglyMeasurable (fun x : Eucl 1 ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (c * ψ₁.1 x)) volume :=
      (hchar.aestronglyMeasurable.mul (Integrable.const_mul ψ₁.2 c).aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ by simp [Circle.smul_def, smul_eq_mul])
    refine Integrable.mono' ((Integrable.norm ψ₁.2).const_mul ‖c‖) hmeas
      (Eventually.of_forall fun x ↦ ?_)
    simp [Circle.smul_def, smul_eq_mul]
  simp_rw [smul_add]
  rw [integral_add hint1 hint2]
  have hleft : (∫ x : Eucl 1, 𝐞 (-⟪x, ξ⟫_ℝ) • (c * ψ₀.1 x)) = c * 𝓕 (⇑ψ₀.1) ξ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [Circle.smul_def, smul_eq_mul]; ring)
  have hψ₁ : 𝓕 (⇑ψ₁.1) ξ = 𝓕 (⇑ψ₀.1) (-ξ) := by
    simp only [ψ₁, fourier_waveletFilter_scaleOrthogonal, inv_one, one_smul, negOrthogonal_inv,
      coe_negOrthogonal]
    simp
  have hright : (∫ x : Eucl 1, 𝐞 (-⟪x, ξ⟫_ℝ) • (c * ψ₁.1 x)) = c * 𝓕 (⇑ψ₀.1) (-ξ) := by
    rw [← hψ₁, Real.fourier_eq, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [Circle.smul_def, smul_eq_mul]; ring)
  rw [hleft, hright, ← mul_add]

/-- Evenness of the Fourier transform of `evenWavelet1D`:
$\widehat{\psi_{\mathrm{even}}}(-\xi) = \widehat{\psi_{\mathrm{even}}}(\xi)$. -/
theorem fourier_evenWavelet1D_neg (ξ : Eucl 1) :
    𝓕 (⇑evenWavelet1D.1) (-ξ) = 𝓕 (⇑evenWavelet1D.1) ξ := by
  simp [fourier_evenWavelet1D, add_comm]

/-- Admissibility of `(evenWavelet1D, meyerFather 2 one_lt_two)` for $(2, O_1(\mathbb{R}))$-wavelet
scattering (`IsWaveletAdmissible`). -/
theorem isWaveletAdmissible_evenWavelet1D :
    IsWaveletAdmissible 2 ⊤ evenWavelet1D (meyerFather 2 one_lt_two) := by
  have hadm_meyer := isWaveletAdmissible_meyer 2 one_lt_two
  rw [isWaveletAdmissible_def] at hadm_meyer ⊢
  refine ⟨one_lt_two, hadm_meyer.2.1, Subgroup.mem_top _, Eventually.of_forall fun ξ ↦ ?_⟩
  let m₁ : (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)) := ⟨1, Subgroup.mem_top _⟩
  let m₂ : (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)) :=
    ⟨negOrthogonal 1, Subgroup.mem_top _⟩
  have hm_ne : m₁ ≠ m₂ := fun h ↦ one_ne_negOrthogonal_one (congrArg Subtype.val h)
  refine (meyer_two_satisfies_example_1_2.2 ξ).congr_fun fun j ↦ ?_
  have htsum : (∑' M : (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)),
      ‖𝓕 (⇑evenWavelet1D.1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) •
        (((M.1⁻¹ : Matrix.orthogonalGroup (Fin 1) ℝ) :
          Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ))‖ ^ 2) =
      2 * ‖𝓕 (⇑evenWavelet1D.1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ)‖ ^ 2 := by
    have hsum : (∑' M : (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)),
        ‖𝓕 (⇑evenWavelet1D.1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) •
          (((M.1⁻¹ : Matrix.orthogonalGroup (Fin 1) ℝ) :
            Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ))‖ ^ 2) =
        ∑ M ∈ ({m₁, m₂} : Finset _),
          ‖𝓕 (⇑evenWavelet1D.1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) •
            (((M.1⁻¹ : Matrix.orthogonalGroup (Fin 1) ℝ) :
              Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ))‖ ^ 2 := by
      refine tsum_eq_sum fun M hM ↦ False.elim (hM ?_)
      rcases orthogonalGroup_fin_one_cases M.1 with h | h
      · have : M = m₁ := Subtype.ext h; simp [this]
      · have : M = m₂ := Subtype.ext h; simp [this]
    rw [hsum, Finset.sum_pair hm_ne]
    simp only [m₁, m₂, inv_one, OneMemClass.coe_one, toEuclideanLin_one_apply, negOrthogonal_inv,
      coe_negOrthogonal, map_neg, LinearMap.neg_apply, smul_neg, fourier_evenWavelet1D_neg,
      two_mul]
  rw [htsum]
  let ζ := ((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ
  have hdisj : 𝓕 (⇑(meyerMother 2 one_lt_two).1) ζ = 0 ∨
      𝓕 (⇑(meyerMother 2 one_lt_two).1) (-ζ) = 0 := by
    rcases le_total (ζ 0) 0 with hle | hge
    · left
      exact fourier_meyerMother_eq_zero_of_le 2 one_lt_two (hle.trans (by norm_num))
    · right
      exact fourier_meyerMother_eq_zero_of_le 2 one_lt_two
        (show (-ζ) 0 ≤ (2 : ℝ)⁻¹ by change -ζ 0 ≤ 2⁻¹; linarith)
  have hnorm_sq : ‖𝓕 (⇑evenWavelet1D.1) ζ‖ ^ 2 =
      (1 / 2 : ℝ) * (‖𝓕 (⇑(meyerMother 2 one_lt_two).1) ζ‖ ^ 2 +
        ‖𝓕 (⇑(meyerMother 2 one_lt_two).1) (-ζ)‖ ^ 2) := by
    rw [fourier_evenWavelet1D, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, inv_pow,
      Real.sq_sqrt zero_le_two, one_div]
    rcases hdisj with h0 | h0 <;> simp [h0]
  rw [hnorm_sq]
  ring

/-- Failure of injectivity of `waveletFilter evenWavelet1D` on `waveletIndexSet 2 one_lt_two ⊤ 0`:
$(2, I_1)$ and $(2, -I_1)$ map to the same filter. -/
theorem not_injOn_evenWavelet1D :
    ¬ Set.InjOn (waveletFilter evenWavelet1D) (waveletIndexSet 2 one_lt_two ⊤ 0) := by
  intro hinj
  let L₁ : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
    scaleOrthogonalGL ((2 : ℝ) ^ (1 : ℤ)) (zpow_ne_zero 1 two_ne_zero) 1
  let L₂ : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
    scaleOrthogonalGL ((2 : ℝ) ^ (1 : ℤ)) (zpow_ne_zero 1 two_ne_zero) (negOrthogonal 1)
  have hL₁ : L₁ ∈ waveletIndexSet 2 one_lt_two ⊤ 0 := by
    rw [waveletIndexSet_def]
    exact ⟨1, by norm_num, 1, Subgroup.mem_top _, rfl⟩
  have hL₂ : L₂ ∈ waveletIndexSet 2 one_lt_two ⊤ 0 := by
    rw [waveletIndexSet_def]
    exact ⟨1, by norm_num, negOrthogonal 1, Subgroup.mem_top _, rfl⟩
  have hflt : waveletFilter evenWavelet1D L₁ = waveletFilter evenWavelet1D L₂ := by
    apply filterFun_ext_of_fourier_eq
    ext ξ
    rw [fourier_waveletFilter_scaleOrthogonal, fourier_waveletFilter_scaleOrthogonal,
      negOrthogonal_inv, coe_negOrthogonal]
    simp [smul_neg, add_comm]
  have hL_eq : L₁ = L₂ := hinj hL₁ hL₂ hflt
  exact one_ne_negOrthogonal_one (scaleOrthogonalGL_zpow_inj one_lt_two hL_eq).2

/-- Failure of `IsScatteringFilterBank` for the Meyer low-pass filter paired with
`waveletSet evenWavelet1D 2 one_lt_two ⊤ 0`. -/
theorem not_isScatteringFilterBank_evenWavelet1D :
    ¬ IsScatteringFilterBank (waveletLowPass 2 one_lt_two 0 (meyerFather 2 one_lt_two))
      (waveletSet evenWavelet1D 2 one_lt_two ⊤ 0) := by
  have hnotmem : waveletLowPass 2 one_lt_two 0 (meyerFather 2 one_lt_two) ∉
      waveletSet evenWavelet1D 2 one_lt_two ⊤ 0 :=
    waveletLowPass_not_mem_waveletSet_of_fourier_zero_ne_zero isWaveletAdmissible_evenWavelet1D
      (by
        rw [fourier_meyerFather_eq_one_of_norm_le_one 2 one_lt_two (by simp)]
        exact one_ne_zero)
  rw [isScatteringFilterBank_wavelet_iff isWaveletAdmissible_evenWavelet1D hnotmem]
  exact not_injOn_evenWavelet1D

/-- Failure of `IsSemiDiscreteParsevalFrame` for the union of the Meyer low-pass filter and the
high-pass wavelet set generated by `evenWavelet1D`. -/
theorem not_isSemiDiscreteParsevalFrame_evenWavelet1D :
    ¬ IsSemiDiscreteParsevalFrame
      (insert (waveletLowPass 2 one_lt_two 0 (meyerFather 2 one_lt_two))
        (waveletSet evenWavelet1D 2 one_lt_two ⊤ 0)) := by
  classical
  intro hframe
  let χ := waveletLowPass 2 one_lt_two 0 (meyerFather 2 one_lt_two)
  let Ψ := waveletSet evenWavelet1D 2 one_lt_two ⊤ 0
  have hnotmem : χ ∉ Ψ :=
    waveletLowPass_not_mem_waveletSet_of_fourier_zero_ne_zero isWaveletAdmissible_evenWavelet1D
      (by
        rw [fourier_meyerFather_eq_one_of_norm_le_one 2 one_lt_two (by simp)]
        exact one_ne_zero)
  have hfin : ((⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)) :
      Set (Matrix.orthogonalGroup (Fin 1) ℝ)).Finite :=
    ((isWaveletAdmissible_def 2 ⊤ evenWavelet1D (meyerFather 2 one_lt_two)).mp
      isWaveletAdmissible_evenWavelet1D).2.1
  have hcnt : Ψ.Countable := by
    dsimp only [Ψ]
    rw [waveletSet_def]
    exact (countable_waveletIndexSet one_lt_two hfin 0).image (waveletFilter evenWavelet1D)
  have hbank : IsScatteringFilterBank χ Ψ := by
    refine { countable_filters := hcnt, window_not_mem := hnotmem, hasSum_filter_norm_sq := ?_ }
    intro f
    have hf := (isSemiDiscreteParsevalFrame_iff.mp hframe).2 f
    let e : Option Ψ ≃ ↥(insert χ Ψ) :=
      { toFun := Option.elim' ⟨χ, mem_insert χ Ψ⟩ fun ψ ↦ ⟨ψ.1, mem_insert_of_mem χ ψ.2⟩
        invFun := fun φ ↦
          if h : φ.1 = χ then none else some ⟨φ.1, (mem_insert_iff.mp φ.2).resolve_left h⟩
        left_inv := fun
          | none => by simp
          | some ⟨ψ, hψ⟩ => by
            have hne : ψ ≠ χ := fun h ↦ hnotmem (h ▸ hψ)
            simp [hne]
        right_inv := fun ⟨φ, hφ⟩ ↦ by
          by_cases h : φ = χ
          · subst h; simp
          · simp [h] }
    have hopt := (e.hasSum_iff (f := fun φ : ↥(insert χ Ψ) ↦ ‖convL2 f φ.1‖ ^ 2)).mpr hf
    have hopt' : HasSum (Option.elim' (‖convL2 f χ‖ ^ 2) fun ψ : Ψ ↦ ‖convL2 f ψ.1‖ ^ 2)
        (‖f‖ ^ 2) := by
      refine hopt.congr_fun fun
        | none => rfl
        | some _ => rfl
    have hsumm_tail : Summable (fun ψ : Ψ ↦ ‖convL2 f ψ.1‖ ^ 2) :=
      hopt'.summable.comp_injective (Option.some_injective Ψ)
    have hsum_eq : ‖convL2 f χ‖ ^ 2 + ∑' ψ : Ψ, ‖convL2 f ψ.1‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← tsum_option' _ _ hsumm_tail, hopt'.tsum_eq]
    exact (eq_sub_of_add_eq' hsum_eq) ▸ hsumm_tail.hasSum
  exact not_isScatteringFilterBank_evenWavelet1D hbank

/-! ### Arbitrarily Slow Energy Propagation for Wavelet-Generated Banks -/

private lemma dilateFilter1_inv_pow_image_waveletSet {d : ℕ} {a : ℝ} (ha : 1 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ) (ψ : FilterFun d) (m : ℕ) :
    let A : Matrix.GeneralLinearGroup (Fin d) ℝ := scaleOrthogonalGL a (by linarith) 1
    dilateFilter1 (A ^ m)⁻¹ '' waveletSet ψ a ha G J = waveletSet ψ a ha G (J + m) := by
  have ha_pos : 0 < a := by linarith
  let A : Matrix.GeneralLinearGroup (Fin d) ℝ := scaleOrthogonalGL a ha_pos.ne' 1
  have hAm_inv : (A ^ m)⁻¹ =
      scaleOrthogonalGL (a ^ (-(m : ℤ))) (zpow_ne_zero (-(m : ℤ)) ha_pos.ne') 1 := by
    have hpow : A ^ m =
        scaleOrthogonalGL (d := d) (a ^ (m : ℤ)) (zpow_ne_zero (m : ℤ) ha_pos.ne') 1 := by
      induction m with
      | zero => apply Units.ext; simp [coe_scaleOrthogonalGL]
      | succ m ih =>
        apply Units.ext
        rw [pow_succ', Units.val_mul, ih]
        simp only [A, coe_scaleOrthogonalGL, Matrix.mul_smul, smul_smul,
          OneMemClass.coe_one, Matrix.mul_one]
        have hexp : a ^ (m : ℤ) * a = a ^ ((m + 1 : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_one, zpow_add₀ ha_pos.ne', zpow_one]
        rw [hexp]
    have hinv_eq : (((scaleOrthogonalGL (d := d) (a ^ (m : ℤ))
        (zpow_ne_zero (m : ℤ) ha_pos.ne') 1 :
        Matrix.GeneralLinearGroup (Fin d) ℝ)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) =
        ((scaleOrthogonalGL (d := d) (a ^ (-(m : ℤ)))
          (zpow_ne_zero (-(m : ℤ)) ha_pos.ne') 1 :
          Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.GeneralLinearGroup.coe_inv]
      refine Matrix.inv_eq_right_inv ?_
      rw [coe_scaleOrthogonalGL, coe_scaleOrthogonalGL, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, OneMemClass.coe_one, Matrix.mul_one, ← zpow_add₀ ha_pos.ne', add_neg_cancel,
        zpow_zero, one_smul]
    rw [hpow]
    exact Units.ext hinv_eq
  ext φ'
  simp only [Set.mem_image, waveletSet_def, waveletIndexSet_def]
  constructor
  · rintro ⟨_, ⟨L, ⟨j, hj, M, hM, rfl⟩, rfl⟩, rfl⟩
    refine ⟨scaleOrthogonalGL (a ^ (j - (m : ℤ))) (zpow_ne_zero _ ha_pos.ne') M,
      ⟨j - (m : ℤ), by omega, M, hM, rfl⟩, ?_⟩
    rw [waveletFilter_def, waveletFilter_def, ← dilateFilter1_mul]
    congr 1
    apply Units.ext
    rw [Units.val_mul, hAm_inv, coe_transposeGL, coe_transposeGL, coe_scaleOrthogonalGL,
      coe_scaleOrthogonalGL, coe_scaleOrthogonalGL, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, OneMemClass.coe_one, Matrix.mul_one,
      ← zpow_add₀ ha_pos.ne']
    congr 2
    ring
  · rintro ⟨L, ⟨j, hj, M, hM, rfl⟩, rfl⟩
    refine ⟨waveletFilter ψ (scaleOrthogonalGL (a ^ (j + (m : ℤ))) (zpow_ne_zero _ ha_pos.ne') M),
      ⟨scaleOrthogonalGL (a ^ (j + (m : ℤ))) (zpow_ne_zero _ ha_pos.ne') M,
        ⟨j + (m : ℤ), by omega, M, hM, rfl⟩, rfl⟩, ?_⟩
    rw [waveletFilter_def, waveletFilter_def, ← dilateFilter1_mul]
    congr 1
    apply Units.ext
    rw [Units.val_mul, hAm_inv, coe_transposeGL, coe_transposeGL, coe_scaleOrthogonalGL,
      coe_scaleOrthogonalGL, coe_scaleOrthogonalGL, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, OneMemClass.coe_one, Matrix.mul_one,
      ← zpow_add₀ ha_pos.ne']
    congr 2
    ring

private lemma waveletSet_mono_scale {d : ℕ} {a : ℝ} (ha : 1 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) {J₁ J₂ : ℤ} (hJ : J₁ ≤ J₂)
    (ψ : FilterFun d) :
    waveletSet ψ a ha G J₁ ⊆ waveletSet ψ a ha G J₂ := by
  rw [waveletSet_def, waveletSet_def]
  rintro φ' ⟨L, hL, rfl⟩
  rw [waveletIndexSet_def] at hL
  rcases hL with ⟨j, hj, M, hM, rfl⟩
  refine ⟨_, ?_, rfl⟩
  rw [waveletIndexSet_def]
  exact ⟨j, by omega, M, hM, rfl⟩

/-- Arbitrarily slow energy propagation and nowhere-dense-union genericity for any
wavelet-generated scattering filter bank. -/
theorem arbitrarily_slow_of_isWaveletGenerated {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] (hwav : IsWaveletGenerated Ψ) :
    (∀ g : L2Signal d, ∃ Cg > 0, ∃ δg > 0,
      (g ≠ 0 → δg = ‖g‖ ^ 2 / 8) ∧
      ∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
        ∃ f : L2Signal d,
          ‖f‖ ^ 2 ≤ Cg * (1 + E 1) ∧
          ‖f - g‖ ^ 2 ≤ Cg * E 1 ∧
          ∀ N ≥ 1, δg * E N ≤ energyRemainder Ψ N f) ∧
    (∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
      (∃ M : ℕ → Set (L2Signal d),
        (∀ p : ℕ, IsClosed (M p) ∧ IsNowhereDense (M p)) ∧
        decayRateSet Ψ E = ⋃ p : ℕ, M p) ∧
      Dense ((decayRateSet Ψ E)ᶜ)) := by
  rw [isWaveletGenerated_def] at hwav
  obtain ⟨a, ha, G, J, ψ, φ, _, rfl⟩ := hwav
  have ha_pos : 0 < a := by linarith
  let A : Matrix.GeneralLinearGroup (Fin d) ℝ := scaleOrthogonalGL a ha_pos.ne' 1
  have hA_min : 1 < (A : Matrix (Fin d) (Fin d) ℝ).minSingularValue := by
    have hA_unit : IsUnit (A : Matrix (Fin d) (Fin d) ℝ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ A.det_ne_zero)
    have hinv_coe : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
        Matrix.diagonal (fun _ : Fin d ↦ a⁻¹) := by
      have hmul : (A : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun _ : Fin d ↦ a⁻¹) = 1 := by
        rw [coe_scaleOrthogonalGL, Matrix.smul_mul]
        ext i j
        by_cases hij : i = j <;> simp [hij, ha_pos.ne', Matrix.one_apply]
      rw [← Matrix.inv_eq_right_inv hmul]
      exact Matrix.GeneralLinearGroup.coe_inv A
    have hinv_norm : ‖((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ)‖ = a⁻¹ := by
      rw [hinv_coe, Matrix.l2_opNorm_diagonal]
      have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
      rw [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
      simp [ha_pos.le]
    have hmin_eq : (A : Matrix (Fin d) (Fin d) ℝ).minSingularValue = a := by
      rw [Matrix.minSingularValue_def, Fintype.card_fin,
        ← inv_inv ((Matrix.toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ)).singularValues (d - 1)),
        ← Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hA_unit,
        ← Matrix.GeneralLinearGroup.coe_inv A, hinv_norm, inv_inv]
    rw [hmin_eq]
    exact ha
  have hΨ_mono : ∀ m ≥ 1,
      dilateFilter1 (A ^ m)⁻¹ '' waveletSet ψ a ha G J ⊆
        dilateFilter1 (A ^ (m + 1))⁻¹ '' waveletSet ψ a ha G J := fun m _ ↦ by
    rw [dilateFilter1_inv_pow_image_waveletSet ha G J ψ m,
      dilateFilter1_inv_pow_image_waveletSet ha G J ψ (m + 1)]
    exact waveletSet_mono_scale ha G (by omega) ψ
  have hsp := slow_propagation_single_expansive χ (waveletSet ψ a ha G J) A hA_min hΨ_mono
  exact ⟨hsp.2.2.2.1, hsp.2.2.2.2⟩

end Papers.arxiv_2406_05121
