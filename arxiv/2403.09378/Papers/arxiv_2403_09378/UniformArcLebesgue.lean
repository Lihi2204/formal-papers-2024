module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevAveraging.LowerBound
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevExterior
public import Papers.arxiv_2403_09378.UniformArcFekete

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lebesgue Constants and Fejér Characterization for Class `(C2)` Fekete Segments

Formalizes the cosine averaging operator `K_\rho` (`Approximation.chebyshevAvg`), its spectral
action on second-kind Chebyshev polynomials and invertibility on `\mathbb{P}_{r-1}` for
`0 < \rho < \pi / r`, automatic unisolvence of class `(C2)` segments, the polynomial intertwining
`\Pi_r(\mathcal{S}) f = K_{\rho,r}^{-1} \Pi_r(\mathcal{T}) K_\rho f`, the two-sided logarithmic
bounds on `\Vert \Pi_r(\mathcal{S}^{\mathrm{Fek}}) \Vert_{\mathrm{op}}`, Fejér's variational
characterization of `(C2)` Fekete segments, and the counterexamples for the two proof/indexing
errata in the uniform-arc analysis of Ludovico Bruni Bruno and Wolfgang Erb, *The Fekete problem in
segmental polynomial interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.chebyshevAvg_eq_arc_avg`: identification `(s_i).avg f =
  (K_\rho f)(\cos \tau_i)` on class `(C2)` uniform-arc segments.
* `Papers.arxiv_2403_09378.chebyshevAvg_U_eq`,
  `Papers.arxiv_2403_09378.isUnisolvent_arcSupports`: spectral decomposition of `K_\rho` on
  `U_j` and automatic unisolvence of all `(C2)` configurations with `0 < \rho < \pi / r`.
* `Papers.arxiv_2403_09378.chebyshevAvgPoly_lagrangeSupport_arcSupports`,
  `Papers.arxiv_2403_09378.supportProjectorPoly_arcSupports_eq_chebyshevAvgPolyInv`:
  Lagrange basis identity `K_\rho \ell_{s_k} = \ell_{\cos \tau_k}` and operator factorization
  `\Pi_r(\mathcal{S}) f = K_{\rho,r}^{-1} \Pi_r(\mathcal{T}) K_\rho f`.
* `Papers.arxiv_2403_09378.prop_lebesgueFeketeC2`: two-sided logarithmic conditioning bounds
  `(1/2)(4/\pi^2 \log(r - 1) - 1) \le \Vert \Pi_r(\mathcal{S}^{\mathrm{Fek}}) \Vert_{\mathrm{op}}
  \le C_\lambda \log r` with `C_\lambda > 0` independent of `r \ge 2`.
* `Papers.arxiv_2403_09378.fejer_arcSupports_min_max_sq_sum_eq_one`,
  `Papers.arxiv_2403_09378.fejer_arcSupports_max_sq_sum_eq_one_iff`: Fejér variational
  characterization of class `(C2)` Fekete segments.
* `Papers.arxiv_2403_09378.vandermonde_chebyshevU_index_typo_counterexample`,
  `Papers.arxiv_2403_09378.lebesgueFeketeC2_proof_step_counterexample`: genuine-carrier
  disproofs of the Chebyshev Vandermonde indexing/sign typo and the false `(1 + \sin \rho) /
  \cos \rho \le 1 + \sin \rho` and `\cosh(\lambda \pi)` exterior estimates in the source.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Chebyshev Vandermonde indexing discrepancy (`\eqref{eq:VandermMatrixChebyshev}`, `main.tex:690`):
  `vandermonde_chebyshevU_index_typo_counterexample`.
* Chebyshev averaging operator `K_\rho`, spectral relation `\eqref{eq:spectraldecompositionK}`,
  and polynomial invertibility (`main.tex:732-740`): `chebyshevAvg_eq_arc_avg`,
  `chebyshevAvg_eq_arcSupports_avg`, `chebyshevAvg_U_eq`, `isUnisolvent_arcSupports`.
* Two-sided logarithmic conditioning (`\label{prop:LebesgueFeketeC2}`, `main.tex:745-779`):
  `chebyshevAvgPoly_lagrangeSupport_arcSupports`,
  `supportProjectorPoly_arcSupports_eq_chebyshevAvgPolyInv`, `prop_lebesgueFeketeC2`.
* Exterior Chebyshev proof-step erratum (`main.tex:771-775`):
  `lebesgueFeketeC2_proof_step_counterexample`.
* Fejér characterization (`\label{eq:Fejersegments}`, `main.tex:783-805`):
  `fejer_arcSupports_max_sq_sum_ge_one`, `fejer_arcFekete_max_sq_sum_eq_one`,
  `fejer_arcSupports_min_max_sq_sum_eq_one`, `fejer_arcSupports_max_sq_sum_eq_one_iff`.

## Formalization Notes

See `README.md#formalization-notes` for full details on both uniform-arc errata:
1. In `\eqref{eq:VandermMatrixChebyshev}` (`main.tex:690`), all three literal expressions disagree
   at `r = 2`, `\rho = \pi / 4`, `\tau = (\pi / 3, \pi / 2)`, `i = 1`, `j = 1` (0-based matrix
   row `1`, 1-based column `1`): the literal `U_j` average is `0`, the middle `\arccos` difference
   is `-1`, and the rightmost trigonometric ratio is `1`
   (`vandermonde_chebyshevU_index_typo_counterexample`).
2. In the proof of `\label{prop:LebesgueFeketeC2}` (`main.tex:773-775`), dropping `\cos \rho \in
   (0, 1)` from the denominator increases rather than decreases `\ln((1 + \sin \rho) / \cos \rho)`
   for every `r \ge 2` and `0 < \rho < \pi / 2`, and the resulting claim
   `|T_{r-1}(1 / \cos \rho)| \le \cosh(\lambda \pi)` fails already at `r = 2`, `\lambda = 99 / 100`
   (`lebesgueFeketeC2_proof_step_counterexample`). Proposition `\label{prop:LebesgueFeketeC2}`
   itself remains true via the repaired bound `\cosh(\lambda \pi / \cos(\lambda \pi / 2))` in
   `prop_lebesgueFeketeC2`.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

/-! ### 1. Cosine Averaging Operator `K_ρ` and Class `(C2)` Unisolvence -/

/-- The Chebyshev cosine averaging operator evaluates to the normalized average over the class
`(C2)` segment `[\cos(\tau + \rho), \cos(\tau - \rho)]` at `\cos \tau`. -/
theorem chebyshevAvg_eq_arc_avg {ρ t : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (ht_lo : ρ ≤ t) (ht_hi : t ≤ Real.pi - ρ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Approximation.chebyshevAvg ρ f ⟨Real.cos t, Real.cos_mem_Icc t⟩ =
      (Support.seg (Real.cos (t + ρ)) (Real.cos (t - ρ))
        (arc_cos_endpoints hρ0 hρpi ht_lo ht_hi).1
        (arc_cos_endpoints hρ0 hρpi ht_lo ht_hi).2.1.le
        (arc_cos_endpoints hρ0 hρpi ht_lo ht_hi).2.2).avg f := by
  have hρ_lt_pi : ρ < Real.pi := hρpi.trans (half_lt_self Real.pi_pos)
  have ht0 : 0 < t := hρ0.trans_le ht_lo
  have ht_lt_pi : t < Real.pi := lt_of_le_of_lt ht_hi (by linarith)
  let g : ℝ → ℝ := fun x ↦ f (Set.projIcc (-1) 1 (by norm_num) x)
  have hg : ∀ x, ∀ hx : x ∈ Set.Icc (-1 : ℝ) 1, g x = f ⟨x, hx⟩ := fun x hx ↦ by
    dsimp [g]
    rw [Set.projIcc_of_mem _ hx]
  have hcos := Approximation.chebyshevAvg_apply_cos hρ0 hρ_lt_pi ht0 ht_lt_pi f hg
  let s := Support.seg (Real.cos (t + ρ)) (Real.cos (t - ρ))
    (arc_cos_endpoints hρ0 hρpi ht_lo ht_hi).1
    (arc_cos_endpoints hρ0 hρpi ht_lo ht_hi).2.1.le
    (arc_cos_endpoints hρ0 hρpi ht_lo ht_hi).2.2
  have hs_seg : s.IsSegment := by
    rw [Support.isSegment_iff, Support.seg_left, Support.seg_right]
    exact (arc_cos_endpoints hρ0 hρpi ht_lo ht_hi).2.1
  have hs_avg := s.avg_of_isSegment hs_seg f
  rw [s.length_def, s.rawIntegral_def, Support.seg_left, Support.seg_right] at hs_avg
  exact hcos.trans hs_avg.symm

/-- For every class `(C2)` support family `S = arcSupports ρ ...`, evaluating
`Approximation.chebyshevAvg ρ f` at the arc-midpoint `\cos \tau_i` equals `(S i).avg f`. -/
theorem chebyshevAvg_eq_arcSupports_avg {r : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi / 2) (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i)
    (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i : Fin r) :
    Approximation.chebyshevAvg ρ f ⟨Real.cos (τ i), Real.cos_mem_Icc (τ i)⟩ =
      (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi i).avg f := by
  rw [arcSupports_def]
  exact chebyshevAvg_eq_arc_avg hρ0 hρpi (hτ_lo i) (hτ_hi i) f

/-- Spectral eigenfunction relation for `K_\rho`: for `0 < \rho < \pi` and `j : \mathbb{N}`,
`K_\rho U_j = \frac{\sin((j + 1)\rho)}{(j + 1)\sin \rho} U_j` on `[-1, 1]`. -/
theorem chebyshevAvg_U_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi) (j : ℕ) :
    Approximation.chebyshevAvg ρ
        ((Polynomial.Chebyshev.U ℝ (j : ℤ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      (Real.sin (((j : ℝ) + 1) * ρ) / (((j : ℝ) + 1) * Real.sin ρ)) •
        (Polynomial.Chebyshev.U ℝ (j : ℤ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  rw [Approximation.chebyshevAvg_toContinuousMapOn_U hρ0.le hρpi j,
    Approximation.chebyshevAvgEig_eq_div hρ0 hρpi j]

private lemma strictAnti_cos_of_isArcSupports {r : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    {τ : Fin r → ℝ} (hτ : IsArcSupports ρ τ) :
    StrictAnti (fun i ↦ Real.cos (τ i)) := by
  have hτ' := (isArcSupports_iff _ _).mp hτ
  intro i j hij
  have hmi : τ i ∈ Set.Icc 0 Real.pi := ⟨hρ0.le.trans (hτ'.2.1 i), (hτ'.2.2 i).trans (by linarith)⟩
  have hmj : τ j ∈ Set.Icc 0 Real.pi := ⟨hρ0.le.trans (hτ'.2.1 j), (hτ'.2.2 j).trans (by linarith)⟩
  exact Real.strictAntiOn_cos hmi hmj (hτ'.1 hij)

private lemma isUnisolvent_arcMidpoints {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    {τ : Fin r → ℝ} (hτ : IsArcSupports ρ τ) :
    IsUnisolvent
      (nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i))) := by
  have hanti := strictAnti_cos_of_isArcSupports hρ0 hτ
  have hreg := (isRegular_nodeSupports_iff (fun i ↦ Real.cos_mem_Icc (τ i))).mpr hanti.injective
  exact hreg.isUnisolvent hr

/-- Every strictly ordered class `(C2)` support family `S` of size `r \ge 1` with uniform
arc-radius `0 < \rho < \pi / r` (and `\rho < \pi / 2`) is unisolvent for `\mathbb{P}_{r-1}`. -/
theorem isUnisolvent_arcSupports {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < Real.pi / r) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ : IsArcSupports ρ τ) :
    let hτ' := (isArcSupports_iff _ _).mp hτ
    IsUnisolvent (arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2) := by
  intro hτ'
  have hunis_T := isUnisolvent_arcMidpoints hr hρ0 hτ
  have hdet_T :
      (vandermondeSupport (chebyshevUBasis hr)
        (nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i)))).det ≠ 0 :=
    (isUnisolvent_iff_det_vandermondeSupport_ne_zero (chebyshevUBasis hr) _).mp hunis_T
  have hρ_lt_pi : ρ < Real.pi := hρpi.trans (half_lt_self Real.pi_pos)
  have hD_det :
      (Matrix.diagonal (fun j : Fin r ↦ Approximation.chebyshevAvgEig ρ j.1)).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro j _
    have hj_le : (j.1 : ℝ) + 1 ≤ r := by
      have : j.1 + 1 ≤ r := j.2
      exact_mod_cast this
    have hm_lt : ((j.1 : ℝ) + 1) * ρ < Real.pi := by
      calc ((j.1 : ℝ) + 1) * ρ ≤ (r : ℝ) * ρ := mul_le_mul_of_nonneg_right hj_le hρ0.le
        _ < (r : ℝ) * (Real.pi / r) :=
            mul_lt_mul_of_pos_left hρr (by exact_mod_cast (by omega : 0 < r))
        _ = Real.pi := mul_div_cancel₀ _ (by exact_mod_cast (by omega : r ≠ 0))
    exact (Approximation.chebyshevAvgEig_pos hρ0.le hρ_lt_pi hm_lt).ne'
  rw [isUnisolvent_iff_det_vandermondeSupport_ne_zero (chebyshevUBasis hr),
    vandermondeSupport_chebyshevUBasis_arcSupports_eq_mul_diagonal hr hρ0 hρpi τ hτ'.2.1 hτ'.2.2,
    Matrix.det_mul]
  exact mul_ne_zero hdet_T hD_det

/-! ### 2. Polynomial Intertwining and Conditioning of Class `(C2)` Fekete Segments -/

/-- Applying `Approximation.chebyshevAvgPoly \rho` to the segmental Lagrange basis polynomial
`\ell_{s_k}` yields the nodal Lagrange basis polynomial `\ell_{\cos \tau_k}` at the arc-midpoints.
-/
theorem chebyshevAvgPoly_lagrangeSupport_arcSupports {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < Real.pi / r) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ : IsArcSupports ρ τ) (k : Fin r) :
    let hτ' := (isArcSupports_iff _ _).mp hτ
    Approximation.chebyshevAvgPoly ρ
        (lagrangeSupport (arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2) k) =
      lagrangeSupport (nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i)))
        k := by
  intro hτ'
  let S := arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2
  let T := nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i))
  have hunis_S : IsUnisolvent S := isUnisolvent_arcSupports hr hρ0 hρr hρpi τ hτ
  have hunis_T : IsUnisolvent T := isUnisolvent_arcMidpoints hr hρ0 hτ
  have hρ_lt_pi : ρ < Real.pi := hρpi.trans (half_lt_self Real.pi_pos)
  refine eq_lagrangeSupport_of_avg hunis_T
    (Approximation.chebyshevAvgPoly_mem_degreeLE ρ (lagrangeSupport_mem_degreeLE S k)) fun i ↦ ?_
  dsimp only [T]
  have hco := congrArg
    (fun g : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ g ⟨Real.cos (τ i), Real.cos_mem_Icc (τ i)⟩)
    (Approximation.chebyshevAvg_toContinuousMapOn_poly hρ0.le hρ_lt_pi (lagrangeSupport S k))
  rw [nodeSupports_apply, Support.avg_node, ← hco,
    chebyshevAvg_eq_arcSupports_avg hρ0 hρpi τ hτ'.2.1 hτ'.2.2,
    avg_lagrangeSupport hunis_S i k]

/-- Polynomial intertwining on class `(C2)` supports:
`K_\rho (\Pi_r(\mathcal{S}) f) = \Pi_r(\mathcal{T}) (K_\rho f)`. -/
theorem chebyshevAvgPoly_supportProjectorPoly_arcSupports {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρr : ρ < Real.pi / r) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ : IsArcSupports ρ τ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    let hτ' := (isArcSupports_iff _ _).mp hτ
    Approximation.chebyshevAvgPoly ρ
        (supportProjectorPoly (arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2) f) =
      supportProjectorPoly
        (nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i)))
        (Approximation.chebyshevAvg ρ f) := by
  intro hτ'
  let S := arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2
  let T := nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i))
  change Approximation.chebyshevAvgPoly ρ (supportProjectorPoly S f) =
    supportProjectorPoly T (Approximation.chebyshevAvg ρ f)
  rw [supportProjectorPoly_def, supportProjectorPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, ← Polynomial.smul_eq_C_mul,
    chebyshevAvgPoly_lagrangeSupport_arcSupports hr hρ0 hρr hρpi τ hτ i]
  congr 1
  dsimp only [T]
  rw [nodeSupports_apply, Support.avg_node,
    ← chebyshevAvg_eq_arcSupports_avg hρ0 hρpi τ hτ'.2.1 hτ'.2.2 f i]

/-- Inverse factorization of the segmental interpolation operator on class `(C2)` supports:
`\Pi_r(\mathcal{S}) f = K_{\rho,r}^{-1} \Pi_r(\mathcal{T}) K_\rho f`. -/
theorem supportProjectorPoly_arcSupports_eq_chebyshevAvgPolyInv {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρr : ρ < Real.pi / r) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ : IsArcSupports ρ τ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    let hτ' := (isArcSupports_iff _ _).mp hτ
    supportProjectorPoly (arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2) f =
      Approximation.chebyshevAvgPolyInv ρ
        (supportProjectorPoly
          (nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i)))
          (Approximation.chebyshevAvg ρ f)) := by
  intro hτ'
  let S := arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2
  obtain ⟨hρ_lt_pi, hm_lt⟩ := Approximation.rho_lt_pi_and_mul_lt_pi_of_degreeLE hr hρ0.le hρr
    (supportProjectorPoly_mem_degreeLE S f)
  rw [← chebyshevAvgPoly_supportProjectorPoly_arcSupports hr hρ0 hρr hρpi τ hτ f,
    Approximation.chebyshevAvgPolyInv_chebyshevAvgPoly hρ0.le hρ_lt_pi hm_lt]

private lemma lagrange_basis_relabel {r p : ℕ} (σ : Fin r ≃ Fin (p + 1)) (g : Fin (p + 1) → ℝ)
    (hg : Function.Injective g) (i : Fin r) :
    Lagrange.basis Finset.univ (g ∘ σ) i = Lagrange.basis Finset.univ g (σ i) := by
  have hr_eq : r = p + 1 := by
    have := Fintype.card_congr σ
    simpa using this
  have hr : 1 ≤ r := by omega
  have hcomp : Function.Injective (g ∘ σ) := hg.comp σ.injective
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.image g Finset.univ) ?_ ?_
  · have hcard : (Finset.image g Finset.univ).card = p + 1 := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
    have hd1 : (Lagrange.basis Finset.univ (g ∘ σ) i).degree < (p + 1 : ℕ) := by
      refine (Lagrange.degree_basis hcomp.injOn (Finset.mem_univ i)).trans_lt ?_
      rw [Finset.card_fin, hr_eq]
      exact_mod_cast Nat.lt_succ_self p
    have hd2 : (Lagrange.basis Finset.univ g (σ i)).degree < (p + 1 : ℕ) := by
      refine (Lagrange.degree_basis hg.injOn (Finset.mem_univ (σ i))).trans_lt ?_
      rw [Finset.card_fin]
      exact_mod_cast Nat.lt_succ_self p
    rw [hcard]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hd1 hd2)
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    by_cases hji : j = σ i
    · subst hji
      have h1 : g (σ i) = (g ∘ σ) i := rfl
      rw [Lagrange.eval_basis_self hg.injOn (Finset.mem_univ (σ i)), h1,
        Lagrange.eval_basis_self hcomp.injOn (Finset.mem_univ i)]
    · have hsym : σ.symm j ≠ i := fun h ↦ hji (by rw [← h, σ.apply_symm_apply])
      have heq_y : g j = (g ∘ σ) (σ.symm j) := by simp
      rw [Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ j), heq_y,
        Lagrange.eval_basis_of_ne (Ne.symm hsym) (Finset.mem_univ (σ.symm j))]

private lemma sum_lagrange_relabel_eq {r p : ℕ} (σ : Fin r ≃ Fin (p + 1)) (g : Fin (p + 1) → ℝ)
    (hg : Function.Injective g) (f : Fin (p + 1) → ℝ) (t : ℝ) :
    ∑ i : Fin r, f (σ i) * (Lagrange.basis Finset.univ (g ∘ σ) i).eval t =
      ∑ j : Fin (p + 1), f j * (Lagrange.basis Finset.univ g j).eval t := by
  have hterm : ∀ i : Fin r,
      f (σ i) * (Lagrange.basis Finset.univ (g ∘ σ) i).eval t =
        f (σ i) * (Lagrange.basis Finset.univ g (σ i)).eval t := fun i ↦ by
    rw [lagrange_basis_relabel σ g hg i]
  simp_rw [hterm]
  exact σ.sum_comp fun j ↦ f j * (Lagrange.basis Finset.univ g j).eval t

/-- Two-sided logarithmic conditioning bounds for class `(C2)` Fekete segments: for every
`\lambda \in (0, 1)`, there is a constant `C_\lambda > 0` independent of `r \ge 2` such that for
`\rho = \lambda \pi / r`,
`(1 / 2)(4 / \pi^2 \log(r - 1) - 1) \le \Vert \Pi_r(\mathcal{S}^{\mathrm{Fek}})
\Vert_{\mathrm{op}} \le C_\lambda \log r`. -/
theorem prop_lebesgueFeketeC2 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} (hr : 2 ≤ r),
      let ρ := lam * Real.pi / r
      have hρ0 : 0 < ρ := div_pos (mul_pos hlam0 Real.pi_pos) (by exact_mod_cast (by omega : 0 < r))
      have hρr : ρ < Real.pi / r :=
        div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by exact_mod_cast (by omega : 0 < r))
      have hρpi : ρ < Real.pi / 2 := lt_of_lt_of_le hρr
        (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
      (1 / 2 : ℝ) * (4 / Real.pi ^ 2 * Real.log ((r : ℝ) - 1) - 1) ≤
          ‖supportProjector (arcFeketeSupports hr hρ0 hρpi)‖ ∧
        ‖supportProjector (arcFeketeSupports hr hρ0 hρpi)‖ ≤ C * Real.log r := by
  obtain ⟨Cinv, hCinv_pos, hCinv_bd⟩ :=
    PaperLib.Approximation.exists_uniform_bound_chebyshevAvgPolyInv hlam0 hlam1
  let A : ℝ := Real.cosh (lam * Real.pi / Real.cos (lam * Real.pi / 2))
  have hA_pos : 0 < A := Real.cosh_pos _
  let Klog : ℝ := Quadrature.gaussLobattoLebesgueConst * (1 / Real.log 2 + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKlog_pos : 0 < Klog :=
    mul_pos Quadrature.gaussLobattoLebesgueConst_pos (by positivity)
  let C : ℝ := Cinv * Klog * A
  refine ⟨C, mul_pos (mul_pos hCinv_pos hKlog_pos) hA_pos, fun {r} hr ↦ ?_⟩
  intro ρ hρ0 hρr hρpi
  let S := arcFeketeSupports hr hρ0 hρpi
  have hr1 : 1 ≤ r := by omega
  have hunis := isUnisolvent_arcFeketeSupports hr hρ0 hρr
  refine ⟨?_, ?_⟩
  · have hkl := kharshiladze_lozinski_supportProjector hr hunis
    linarith [show (1 / 2 : ℝ) * (4 / Real.pi ^ 2 * Real.log ((r : ℝ) - 1) - 1) =
      2 / Real.pi ^ 2 * Real.log ((r : ℝ) - 1) - 1 / 2 by ring]
  · have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hlogr_pos : 0 < Real.log r := lt_of_lt_of_le hlog2_pos
      (Real.log_le_log (by norm_num) hr2_real)
    have hC_nonneg : 0 ≤ C * Real.log r :=
      mul_nonneg (mul_pos (mul_pos hCinv_pos hKlog_pos) hA_pos).le hlogr_pos.le
    refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun f ↦ ?_
    let τ := arcFeketeAngles hr ρ
    have hτ := arcFeketeAngles_isArcSupports hr hρ0 hρpi
    have hτ' := (isArcSupports_iff _ _).mp hτ
    let T := nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i))
    let q : ℝ[X] := supportProjectorPoly T (Approximation.chebyshevAvg ρ f)
    have hq_mem : q ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) :=
      supportProjectorPoly_mem_degreeLE T (Approximation.chebyshevAvg ρ f)
    have hq_deg : q.natDegree ≤ r - 1 :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq_mem)
    have hproj_eq :
        supportProjector S f =
          (Approximation.chebyshevAvgPolyInv ρ q).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
      dsimp only [S]
      rw [supportProjector_def, arcFeketeSupports_def,
        supportProjectorPoly_arcSupports_eq_chebyshevAvgPolyInv hr1 hρ0 hρr hρpi τ hτ f]
    have hinv_le : ‖supportProjector S f‖ ≤ Cinv * ‖q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
      rw [hproj_eq]
      exact hCinv_bd hr1 hq_mem
    have hcos_pos : 0 < Real.cos ρ :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
    have hanti := strictAnti_cos_of_isArcSupports hρ0 hτ
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    let σ : Fin r ≃ Fin ((r - 1) + 1) := e.trans Fin.revPerm
    let gllS := Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
    have hgllS_inj : Function.Injective gllS :=
      Quadrature.injective_scaledGaussLobattoNodes (by linarith) (r - 1)
    have hcos_comp : (fun i : Fin r ↦ Real.cos (τ i)) = gllS ∘ σ := by
      funext i
      dsimp [σ, gllS, τ]
      exact cos_arcFeketeAngles hr hρ0 hρpi i
    let mkPt : Fin ((r - 1) + 1) → Set.Icc (-1 : ℝ) 1 := fun j ↦
      ⟨gllS j,
        let hm := Set.mem_Icc.mp (Quadrature.scaledGaussLobattoNodes_mem_Icc
          (by linarith : -Real.cos ρ ≤ Real.cos ρ) (r - 1) j)
        ⟨by linarith [hm.1, Real.cos_le_one ρ], by linarith [hm.2, Real.cos_le_one ρ]⟩⟩
    have hq_eval_eq : ∀ t : ℝ,
        q.eval t = ∑ j : Fin ((r - 1) + 1),
          (Approximation.chebyshevAvg ρ f) (mkPt j) *
            (Lagrange.basis Finset.univ gllS j).eval t := fun t ↦ by
      rw [show q = supportProjectorPoly T (Approximation.chebyshevAvg ρ f) from rfl,
        supportProjectorPoly_def, Polynomial.eval_finsetSum]
      have hterm : ∀ i : Fin r,
          (Polynomial.C ((T i).avg (Approximation.chebyshevAvg ρ f)) *
              lagrangeSupport T i).eval t =
            (Approximation.chebyshevAvg ρ f) (mkPt (σ i)) *
              (Lagrange.basis Finset.univ (gllS ∘ σ) i).eval t := fun i ↦ by
        dsimp only [T]
        rw [Polynomial.eval_mul, Polynomial.eval_C,
          lagrangeSupport_nodeSupports (fun i ↦ Real.cos_mem_Icc (τ i)) hanti.injective i,
          nodeSupports_apply, Support.avg_node]
        have heq_sub :
            (⟨Real.cos (τ i), Real.cos_mem_Icc (τ i)⟩ : Set.Icc (-1 : ℝ) 1) = mkPt (σ i) :=
          Subtype.ext (congrFun hcos_comp i)
        rw [heq_sub, hcos_comp]
      simp_rw [hterm]
      exact sum_lagrange_relabel_eq σ gllS hgllS_inj
        (fun j ↦ (Approximation.chebyshevAvg ρ f) (mkPt j)) t
    have havg_norm : ‖Approximation.chebyshevAvg ρ f‖ ≤ ‖f‖ := by
      have hle := (Approximation.chebyshevAvg ρ).le_opNorm f
      rwa [Approximation.norm_chebyshevAvg_eq_one, one_mul] at hle
    have hlog_bound :
        1 + Real.log ((r - 1 : ℕ) : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log r := by
      have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
      have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hlog_sub : Real.log ((r - 1 : ℕ) : ℝ) ≤ Real.log r :=
        Real.log_le_log hr1_pos hr1_le
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log r := by
        have hdiv : (1 : ℝ) ≤ Real.log r / Real.log 2 := (one_le_div hlog2_pos).mpr
          (Real.log_le_log (by norm_num) hr2_real)
        linarith [show (1 / Real.log 2) * Real.log r = Real.log r / Real.log 2 by ring]
      linarith
    let M : ℝ := Klog * Real.log r * ‖f‖
    have hM_nonneg : 0 ≤ M := mul_nonneg (mul_nonneg hKlog_pos.le hlogr_pos.le) (norm_nonneg f)
    have hq_Irho : ∀ t ∈ Set.Icc (-Real.cos ρ) (Real.cos ρ), |q.eval t| ≤ M := fun t ht ↦ by
      rw [hq_eval_eq t]
      let u : ℝ := t / Real.cos ρ
      have hu : u ∈ Set.Icc (-1 : ℝ) 1 := by
        dsimp [u]
        exact ⟨(le_div_iff₀ hcos_pos).mpr (by linarith [ht.1]),
          (div_le_iff₀ hcos_pos).mpr (by linarith [ht.2])⟩
      have hbasis_scale : ∀ j : Fin ((r - 1) + 1),
          (Lagrange.basis Finset.univ gllS j).eval t =
            (Lagrange.basis Finset.univ (Quadrature.gaussLobattoNodes (r - 1)) j).eval u :=
        fun j ↦ by
          have hgll_aff : gllS = fun m ↦
              0 + Real.cos ρ * Quadrature.gaussLobattoNodes (r - 1) m := by
            funext m
            dsimp only [gllS]
            rw [Quadrature.scaledGaussLobattoNodes_apply]
            ring
          have ht_aff : t = 0 + Real.cos ρ * u := by
            dsimp [u]
            rw [zero_add, mul_div_cancel₀ _ hcos_pos.ne']
          rw [hgll_aff, ht_aff]
          exact Lagrange.eval_basis_affine hcos_pos.ne' j u
      calc |∑ j : Fin ((r - 1) + 1), (Approximation.chebyshevAvg ρ f) (mkPt j) *
              (Lagrange.basis Finset.univ gllS j).eval t|
          ≤ ∑ j : Fin ((r - 1) + 1), |(Approximation.chebyshevAvg ρ f) (mkPt j) *
              (Lagrange.basis Finset.univ gllS j).eval t| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin ((r - 1) + 1), |(Approximation.chebyshevAvg ρ f) (mkPt j)| *
              |(Lagrange.basis Finset.univ gllS j).eval t| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : Fin ((r - 1) + 1), ‖f‖ *
              |(Lagrange.basis Finset.univ (Quadrature.gaussLobattoNodes (r - 1)) j).eval u| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [hbasis_scale j]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact (ContinuousMap.norm_coe_le_norm (Approximation.chebyshevAvg ρ f) _).trans
              havg_norm
        _ = ‖f‖ * Lagrange.lebesgueSum (Quadrature.gaussLobattoNodes (r - 1)) u := by
            rw [← Finset.mul_sum, Lagrange.lebesgueSum_apply]
        _ ≤ ‖f‖ * (Quadrature.gaussLobattoLebesgueConst * (1 + Real.log (r - 1 : ℕ))) :=
            mul_le_mul_of_nonneg_left (lebesgueSum_gaussLobatto_le_log hr hu) (norm_nonneg f)
        _ ≤ ‖f‖ * (Quadrature.gaussLobattoLebesgueConst * ((1 / Real.log 2 + 1) * Real.log r)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_bound Quadrature.gaussLobattoLebesgueConst_pos.le)
              (norm_nonneg f)
        _ = M := by dsimp [M, Klog]; ring
    have hT_bd : |(Polynomial.Chebyshev.T ℝ ((r - 1 : ℕ) : ℤ)).eval (1 / Real.cos ρ)| ≤ A := by
      have hnρ : (((r - 1 : ℕ) : ℝ) + 1) * ρ ≤ lam * Real.pi := by
        have hrc : (((r - 1 : ℕ) : ℝ) + 1) = (r : ℝ) := by
          have : (r - 1 : ℕ) + 1 = r := by omega
          exact_mod_cast this
        rw [hrc]
        dsimp [ρ]
        rw [mul_div_cancel₀ _ (by exact_mod_cast (by omega : r ≠ 0))]
      exact Polynomial.Chebyshev.abs_T_eval_inv_cos_le_cosh_succ (by omega : 1 ≤ r - 1)
        hlam0 hlam1 hρ0.le hnρ
    have hq_Icc : ‖q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ M * A := by
      refine (ContinuousMap.norm_le _ (mul_nonneg hM_nonneg hA_pos.le)).mpr fun y ↦ ?_
      rw [Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
      calc |q.eval y.1|
          ≤ M * |(Polynomial.Chebyshev.T ℝ ((r - 1 : ℕ) : ℤ)).eval (1 / Real.cos ρ)| :=
            Polynomial.Chebyshev.abs_eval_le_mul_T_inv_cos hq_deg hρ0.le hρpi hM_nonneg hq_Irho y.2
        _ ≤ M * A := mul_le_mul_of_nonneg_left hT_bd hM_nonneg
    calc ‖supportProjector S f‖
        ≤ Cinv * ‖q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := hinv_le
      _ ≤ Cinv * (M * A) := mul_le_mul_of_nonneg_left hq_Icc hCinv_pos.le
      _ = C * Real.log r * ‖f‖ := by dsimp [C, M]; ring

/-! ### 3. Fejér Variational Characterization of Class `(C2)` Fekete Segments -/

/-- For every valid class `(C2)` angle tuple `\tau` with `1 \le r` and `0 < \rho < \pi / r`, the
supremum over `I_\rho = [-\cos \rho, \cos \rho]` of `\sum_i (K_\rho \ell_{s_i}(x))^2` is at
least `1`. -/
theorem fejer_arcSupports_max_sq_sum_ge_one {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < Real.pi / r) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ : IsArcSupports ρ τ) :
    let hτ' := (isArcSupports_iff _ _).mp hτ
    let S := arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2
    (1 : ℝ) ≤ sSup (Set.range fun x : Set.Icc (-Real.cos ρ) (Real.cos ρ) ↦
      ∑ i : Fin r, ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval x.1) ^ 2) := by
  intro hτ' S
  let f : Set.Icc (-Real.cos ρ) (Real.cos ρ) → ℝ := fun x ↦
    ∑ i : Fin r, ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval x.1) ^ 2
  have hcont : Continuous f := by fun_prop
  have hne : (Set.univ : Set (Set.Icc (-Real.cos ρ) (Real.cos ρ))).Nonempty := by
    have hcos_pos : 0 < Real.cos ρ :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
    exact ⟨⟨0, ⟨by linarith, by linarith⟩⟩, trivial⟩
  have : CompactSpace (Set.Icc (-Real.cos ρ) (Real.cos ρ)) := isCompact_iff_compactSpace.mp
    isCompact_Icc
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn hne hcont.continuousOn
  have hbdd : BddAbove (Set.range f) := ⟨f xm, by rintro _ ⟨x, rfl⟩; exact hxm trivial⟩
  let i₀ : Fin r := ⟨0, hr⟩
  have hmem_i0 : Real.cos (τ i₀) ∈ Set.Icc (-Real.cos ρ) (Real.cos ρ) :=
    (cos_mem_Icc_neg_cos_cos_iff hρ0 hρpi (hρ0.le.trans (hτ'.2.1 i₀))
      ((hτ'.2.2 i₀).trans (by linarith))).mpr ⟨hτ'.2.1 i₀, hτ'.2.2 i₀⟩
  have hanti := strictAnti_cos_of_isArcSupports hρ0 hτ
  have hval_i0 : f ⟨Real.cos (τ i₀), hmem_i0⟩ = 1 := by
    dsimp [f]
    have hterm : ∀ i : Fin r,
        ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval (Real.cos (τ i₀))) ^ 2 =
          if i = i₀ then 1 else 0 := fun i ↦ by
      rw [chebyshevAvgPoly_lagrangeSupport_arcSupports hr hρ0 hρr hρpi τ hτ i,
        lagrangeSupport_nodeSupports (fun m ↦ Real.cos_mem_Icc (τ m)) hanti.injective i]
      by_cases hi : i = i₀
      · subst hi
        rw [Lagrange.eval_basis_self hanti.injective.injOn (Finset.mem_univ i₀)]
        simp
      · rw [Lagrange.eval_basis_of_ne (v := fun m ↦ Real.cos (τ m)) hi (Finset.mem_univ i₀)]
        simp [hi]
    simp_rw [hterm]
    simp
  calc (1 : ℝ) = f ⟨Real.cos (τ i₀), hmem_i0⟩ := hval_i0.symm
    _ ≤ sSup (Set.range f) := le_csSup hbdd ⟨⟨Real.cos (τ i₀), hmem_i0⟩, rfl⟩

/-- Class `(C2)` Fekete segments `arcFeketeSupports` attain equality
`\max_{x \in I_\rho} \sum_{i=1}^r (K_\rho \ell_{s_i}(x))^2 = 1`. -/
theorem fejer_arcFekete_max_sq_sum_eq_one {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < Real.pi / r) :
    let hρpi : ρ < Real.pi / 2 := lt_of_lt_of_le hρr
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
    let S := arcFeketeSupports hr hρ0 hρpi
    sSup (Set.range fun x : Set.Icc (-Real.cos ρ) (Real.cos ρ) ↦
      ∑ i : Fin r,
        ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval x.1) ^ 2) = 1 := by
  intro hρpi S
  have hr1 : 1 ≤ r := by omega
  let τ := arcFeketeAngles hr ρ
  have hτ := arcFeketeAngles_isArcSupports hr hρ0 hρpi
  have hge := fejer_arcSupports_max_sq_sum_ge_one hr1 hρ0 hρr hρpi τ hτ
  dsimp only at hge
  have hS_eq : S = arcSupports ρ hρ0 hρpi τ ((isArcSupports_iff _ _).mp hτ).2.1
      ((isArcSupports_iff _ _).mp hτ).2.2 := arcFeketeSupports_def hr hρ0 hρpi
  rw [← hS_eq] at hge
  refine le_antisymm ?_ hge
  have hcos_pos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
  let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
  let σ : Fin r ≃ Fin ((r - 1) + 1) := e.trans Fin.revPerm
  let gllS := Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
  have hanti := strictAnti_cos_of_isArcSupports hρ0 hτ
  have hcos_comp : (fun i : Fin r ↦ Real.cos (τ i)) = gllS ∘ σ := by
    funext i
    exact cos_arcFeketeAngles hr hρ0 hρpi i
  refine csSup_le ⟨_, ⟨⟨0, ⟨by linarith, by linarith⟩⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  have hsum_eq :
      (∑ i : Fin r,
          ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval x.1) ^ 2) =
        ∑ j : Fin ((r - 1) + 1), ((Lagrange.basis Finset.univ gllS j).eval x.1) ^ 2 := by
    have hterm : ∀ i : Fin r,
        ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval x.1) ^ 2 =
          ((Lagrange.basis Finset.univ gllS (σ i)).eval x.1) ^ 2 := fun i ↦ by
      rw [hS_eq, chebyshevAvgPoly_lagrangeSupport_arcSupports hr1 hρ0 hρr hρpi τ hτ i,
        lagrangeSupport_nodeSupports (fun m ↦ Real.cos_mem_Icc (τ m)) hanti.injective i,
        hcos_comp, lagrange_basis_relabel σ gllS
          (Quadrature.injective_scaledGaussLobattoNodes (by linarith) (r - 1)) i]
    simp_rw [hterm]
    exact σ.sum_comp fun j ↦ ((Lagrange.basis Finset.univ gllS j).eval x.1) ^ 2
  dsimp only
  rw [hsum_eq]
  exact Quadrature.sum_basis_sq_scaledGaussLobattoNodes_le_one (by linarith) (by omega) x.2

/-- Minimum over all valid class `(C2)` configurations of `\max_{x \in I_\rho} \sum_i
(K_\rho \ell_{s_i}(x))^2` equals `1`. -/
theorem fejer_arcSupports_min_max_sq_sum_eq_one {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < Real.pi / r) :
    let hρpi : ρ < Real.pi / 2 := lt_of_lt_of_le hρr
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
    sInf {m : ℝ | ∃ (τ : Fin r → ℝ) (hτ : IsArcSupports ρ τ),
      let hτ' := (isArcSupports_iff _ _).mp hτ
      m = sSup (Set.range fun x : Set.Icc (-Real.cos ρ) (Real.cos ρ) ↦
        ∑ i : Fin r,
          ((Approximation.chebyshevAvgPoly ρ
            (lagrangeSupport (arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2) i)).eval
              x.1) ^ 2)} = 1 := by
  intro hρpi
  have hr1 : 1 ≤ r := by omega
  have hFek_eq :
      sSup (Set.range fun x : Set.Icc (-Real.cos ρ) (Real.cos ρ) ↦
        ∑ i : Fin r,
          ((Approximation.chebyshevAvgPoly ρ
            (lagrangeSupport (arcSupports ρ hρ0 hρpi (arcFeketeAngles hr ρ)
              ((isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)).2.1
              ((isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)).2.2) i)).eval
            x.1) ^ 2) = 1 := by
    rw [← arcFeketeSupports_def hr hρ0 hρpi]
    exact fejer_arcFekete_max_sq_sum_eq_one hr hρ0 hρr
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨1, fun m ⟨τ, hτ, hm⟩ ↦ ?_⟩ ?_
    · dsimp only at hm
      rw [hm]
      exact fejer_arcSupports_max_sq_sum_ge_one hr1 hρ0 hρr hρpi τ hτ
    · exact ⟨arcFeketeAngles hr ρ, arcFeketeAngles_isArcSupports hr hρ0 hρpi, hFek_eq.symm⟩
  · refine le_csInf ⟨1, arcFeketeAngles hr ρ, arcFeketeAngles_isArcSupports hr hρ0 hρpi,
        hFek_eq.symm⟩ ?_
    intro m ⟨τ, hτ, hm⟩
    dsimp only at hm
    rw [hm]
    exact fejer_arcSupports_max_sq_sum_ge_one hr1 hρ0 hρr hρpi τ hτ

/-- Fejér uniqueness characterization for class `(C2)` Fekete segments: for `2 \le r`,
`0 < \rho < \pi / r`, and a strictly increasing class `(C2)` angle tuple `\tau`,
`\max_{x \in I_\rho} \sum_{i=1}^r (K_\rho \ell_{s_i}(x))^2 = 1` holds if and only if
`\tau = arcFeketeAngles hr \rho`. -/
theorem fejer_arcSupports_max_sq_sum_eq_one_iff {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < Real.pi / r) (τ : Fin r → ℝ) (hτ : IsArcSupports ρ τ) :
    let hρpi : ρ < Real.pi / 2 := lt_of_lt_of_le hρr
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
    let hτ' := (isArcSupports_iff _ _).mp hτ
    let S := arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2
    sSup (Set.range fun x : Set.Icc (-Real.cos ρ) (Real.cos ρ) ↦
        ∑ i : Fin r, ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval x.1) ^ 2) = 1 ↔
      τ = arcFeketeAngles hr ρ := by
  intro hρpi hτ' S
  constructor
  · intro heq
    have hr1 : 1 ≤ r := by omega
    have hcos_pos : 0 < Real.cos ρ :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
    let f : Set.Icc (-Real.cos ρ) (Real.cos ρ) → ℝ := fun x ↦
      ∑ i : Fin r, ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval x.1) ^ 2
    have hcont : Continuous f := by fun_prop
    have hne : (Set.univ : Set (Set.Icc (-Real.cos ρ) (Real.cos ρ))).Nonempty :=
      ⟨⟨0, ⟨by linarith, by linarith⟩⟩, trivial⟩
    have : CompactSpace (Set.Icc (-Real.cos ρ) (Real.cos ρ)) := isCompact_iff_compactSpace.mp
      isCompact_Icc
    obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn hne hcont.continuousOn
    have hbdd : BddAbove (Set.range f) := ⟨f xm, by rintro _ ⟨x, rfl⟩; exact hxm trivial⟩
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    let σ : Fin r ≃ Fin ((r - 1) + 1) := e.trans Fin.revPerm
    let z : Fin ((r - 1) + 1) → ℝ := fun j ↦ Real.cos (τ (σ.symm j))
    have hz_mem : ∀ j, z j ∈ Set.Icc (-Real.cos ρ) (Real.cos ρ) := fun j ↦ by
      let k := σ.symm j
      exact (cos_mem_Icc_neg_cos_cos_iff hρ0 hρpi (hρ0.le.trans (hτ'.2.1 k))
        ((hτ'.2.2 k).trans (by linarith))).mpr ⟨hτ'.2.1 k, hτ'.2.2 k⟩
    have hz_sm : StrictMono z := fun a b hab ↦ by
      have hab_rev : σ.symm b < σ.symm a := by
        simpa [σ, e, Fin.lt_def] using Fin.rev_lt_rev.mpr hab
      have hτ_lt := hτ'.1 hab_rev
      have hmb : τ (σ.symm b) ∈ Set.Icc 0 Real.pi :=
        ⟨hρ0.le.trans (hτ'.2.1 _), (hτ'.2.2 _).trans (by linarith)⟩
      have hma : τ (σ.symm a) ∈ Set.Icc 0 Real.pi :=
        ⟨hρ0.le.trans (hτ'.2.1 _), (hτ'.2.2 _).trans (by linarith)⟩
      exact Real.strictAntiOn_cos hmb hma hτ_lt
    have hanti := strictAnti_cos_of_isArcSupports hρ0 hτ
    have hcos_comp : (fun i : Fin r ↦ Real.cos (τ i)) = z ∘ σ := by
      funext i
      dsimp [z]
      simp
    have hfejer : ∀ t ∈ Set.Icc (-Real.cos ρ) (Real.cos ρ),
        ∑ j : Fin ((r - 1) + 1), ((Lagrange.basis Finset.univ z j).eval t) ^ 2 ≤ 1 := fun t ht ↦ by
      have hsum_eq :
          (∑ j : Fin ((r - 1) + 1), ((Lagrange.basis Finset.univ z j).eval t) ^ 2) =
            f ⟨t, ht⟩ := by
        dsimp [f]
        have hterm : ∀ i : Fin r,
            ((Approximation.chebyshevAvgPoly ρ (lagrangeSupport S i)).eval t) ^ 2 =
              ((Lagrange.basis Finset.univ z (σ i)).eval t) ^ 2 := fun i ↦ by
          rw [chebyshevAvgPoly_lagrangeSupport_arcSupports hr1 hρ0 hρr hρpi τ hτ i,
            lagrangeSupport_nodeSupports (fun m ↦ Real.cos_mem_Icc (τ m)) hanti.injective i,
            hcos_comp, lagrange_basis_relabel σ z hz_sm.injective i]
        simp_rw [hterm]
        exact (σ.sum_comp fun j ↦ ((Lagrange.basis Finset.univ z j).eval t) ^ 2).symm
      rw [hsum_eq, ← heq]
      exact le_csSup hbdd ⟨⟨t, ht⟩, rfl⟩
    have hz_eq := Quadrature.eq_scaledGaussLobattoNodes_of_sum_basis_sq_le_one
      (by linarith : -Real.cos ρ < Real.cos ρ) (by omega : 1 ≤ r - 1) hz_sm hz_mem hfejer
    have hFek_isArc := (isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)
    ext k
    have hjk := congrFun hz_eq (σ k)
    dsimp [z] at hjk
    rw [σ.symm_apply_apply] at hjk
    change Real.cos (τ k) =
      Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
        (Fin.rev (finCongr (by omega : r = (r - 1) + 1) k)) at hjk
    rw [← cos_arcFeketeAngles hr hρ0 hρpi k] at hjk
    have hk_mem : τ k ∈ Set.Icc 0 Real.pi :=
      ⟨hρ0.le.trans (hτ'.2.1 k), (hτ'.2.2 k).trans (by linarith)⟩
    have hfk_mem : arcFeketeAngles hr ρ k ∈ Set.Icc 0 Real.pi :=
      ⟨hρ0.le.trans (hFek_isArc.2.1 k), (hFek_isArc.2.2 k).trans (by linarith)⟩
    exact Real.injOn_cos hk_mem hfk_mem hjk
  · rintro rfl
    dsimp only [S]
    rw [← arcFeketeSupports_def hr hρ0 hρpi]
    exact fejer_arcFekete_max_sq_sum_eq_one hr hρ0 hρr

/-! ### 4. Source Discrepancy Counterexamples for Uniform Arc-Length Segments -/

/-- Counterexample for the Chebyshev-II Vandermonde indexing and sign discrepancy in the
uniform-arc Chebyshev formula: for `r = 2`, `\rho = \pi / 4`, `\tau = (\pi / 3, \pi / 2)` (so
all class `(C2)` hypotheses `0 < \rho < \pi / r` and `IsArcSupports \rho \tau` hold), at row
`i = 1` (midpoint `\cos(\pi / 2) = 0`) and 1-based column `j = 1`, the literal `U_j` average
equals `0`, the literal `\arccos` difference equals `-1`, the rightmost trigonometric ratio equals
`1`, and the actual `(1, 0)` matrix entry of `V^{\mathfrak{U}}(\mathcal{S})` (using `U_0 = 1`)
equals `1`. -/
theorem vandermonde_chebyshevU_index_typo_counterexample :
    let r : ℕ := 2
    let ρ : ℝ := Real.pi / 4
    let τ : Fin 2 → ℝ := ![Real.pi / 3, Real.pi / 2]
    have hρ0 : 0 < ρ := by positivity
    have hρr : ρ < Real.pi / r := by dsimp [r, ρ]; linarith [Real.pi_pos]
    have hρpi : ρ < Real.pi / 2 := by dsimp [ρ]; linarith [Real.pi_pos]
    have hτ : IsArcSupports ρ τ := by
      rw [isArcSupports_iff]
      refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
      · fin_cases a <;> fin_cases b <;> simp_all [τ]; linarith [Real.pi_pos]
      · fin_cases k <;> dsimp [τ, ρ] <;> linarith [Real.pi_pos]
      · fin_cases k <;> dsimp [τ, ρ] <;> linarith [Real.pi_pos]
    let hτ' := (isArcSupports_iff _ _).mp hτ
    let S := arcSupports ρ hρ0 hρpi τ hτ'.2.1 hτ'.2.2
    let i : Fin 2 := 1
    let j : ℕ := 1
    let α := (S i).left
    let β := (S i).right
    let expr1 : ℝ := (β - α)⁻¹ * ∫ x in α..β, (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x
    let expr2 : ℝ :=
      (Real.cos ((j : ℝ) * Real.arccos α) - Real.cos ((j : ℝ) * Real.arccos β)) /
        ((j : ℝ) * (β - α))
    let expr3 : ℝ :=
      (1 / (j : ℝ)) * (Real.sin ((j : ℝ) * τ i) / Real.sin (τ i)) *
        (Real.sin ((j : ℝ) * ρ) / Real.sin ρ)
    IsArcSupports ρ τ ∧ (0 < ρ ∧ ρ < Real.pi / r) ∧
      (expr1 = 0 ∧ expr2 = -1 ∧ expr3 = 1) ∧
      (vandermondeSupport (chebyshevUBasis (by decide : 1 ≤ 2)) S i 0 = 1) ∧
      (expr1 ≠ expr2 ∧ expr2 ≠ expr3 ∧ expr1 ≠ expr3) := by
  intro r ρ τ hρ0 hρr hρpi hτ hτ' S i j α β expr1 expr2 expr3
  have hτ1 : τ i = Real.pi / 2 := by simp [i, τ]
  have hα_val : α = Real.cos (3 * Real.pi / 4) := by
    dsimp [α, S]
    rw [arcSupports_left, hτ1]
    dsimp [ρ]
    ring_nf
  have hβ_val : β = Real.cos (Real.pi / 4) := by
    dsimp [β, S]
    rw [arcSupports_right, hτ1]
    dsimp [ρ]
    ring_nf
  have hα_neg_β : α = -β := by
    rw [hα_val, hβ_val]
    have harg : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_sub]
  have hβα_pos : 0 < β - α := by
    have h1 := ((isPureSegmental_iff _).mp
      (isPureSegmental_arcSupports hρ0 hρpi τ hτ'.2.1 hτ'.2.2) i)
    rw [Support.isSegment_iff] at h1
    exact sub_pos.mpr h1
  have hU1 : Polynomial.Chebyshev.U ℝ (1 : ℤ) = 2 * Polynomial.X := by
    simp
  have hexpr1 : expr1 = 0 := by
    dsimp [expr1, j]
    rw [hU1]
    have hint : ∫ x in α..β, (2 * Polynomial.X : ℝ[X]).eval x = 0 := by
      have hid : (fun x : ℝ ↦ (2 * Polynomial.X : ℝ[X]).eval x) = fun x ↦ 2 * x := by
        ext x; simp
      rw [hid, intervalIntegral.integral_const_mul, integral_id, hα_neg_β]
      ring
    rw [hint, mul_zero]
  have hα_mem : α ∈ Set.Icc (-1 : ℝ) 1 := (S i).left_mem_Icc
  have hβ_mem : β ∈ Set.Icc (-1 : ℝ) 1 := (S i).right_mem_Icc
  have hexpr2 : expr2 = -1 := by
    dsimp [expr2, j]
    simp only [Nat.cast_one, one_mul]
    rw [Real.cos_arccos hα_mem.1 hα_mem.2, Real.cos_arccos hβ_mem.1 hβ_mem.2]
    have hne : β - α ≠ 0 := hβα_pos.ne'
    have : α - β = -(β - α) := by ring
    rw [this, neg_div, div_self hne]
  have hexpr3 : expr3 = 1 := by
    dsimp [expr3, j]
    rw [hτ1]
    have hsin_ρ : Real.sin ρ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hρ0 (hρpi.trans (half_lt_self Real.pi_pos))).ne'
    simp [Real.sin_pi_div_two, div_self hsin_ρ]
  have hvdm : vandermondeSupport (chebyshevUBasis (by decide : 1 ≤ 2)) S i 0 = 1 := by
    rw [vandermondeSupport_chebyshevUBasis_arcSupports_apply (by decide : 1 ≤ 2) hρ0 hρpi
      τ hτ'.2.1 hτ'.2.2 i 0]
    rw [hτ1]
    have hsin_ρ : Real.sin ρ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hρ0 (hρpi.trans (half_lt_self Real.pi_pos))).ne'
    simp [Real.sin_pi_div_two, div_self hsin_ρ]
  refine ⟨hτ, ⟨hρ0, hρr⟩, ⟨hexpr1, hexpr2, hexpr3⟩, hvdm, ?_⟩
  rw [hexpr1, hexpr2, hexpr3]
  norm_num

/-- Counterexample for the exterior Chebyshev proof estimate on `I_\rho = [-\cos \rho, \cos \rho]`:
(1) for every `r \ge 2` and `0 < \rho < \pi / 2`, dropping `\cos \rho` strictly reverses both
`\frac{1 + \sin \rho}{\cos \rho} \le 1 + \sin \rho` and `\cosh((r - 1)\ln(\frac{1 + \sin \rho}
{\cos \rho})) \le \cosh((r - 1)\ln(1 + \sin \rho))`; and
(2) the resulting claimed upper bound `|T_{r-1}(1 / \cos(\lambda \pi / r))| \le \cosh(\lambda
\pi)` fails at `r = 2`, `\lambda = 99 / 100`. -/
theorem lebesgueFeketeC2_proof_step_counterexample :
    (∀ {r : ℕ} (_hr : 2 ≤ r) {ρ : ℝ} (_hρ0 : 0 < ρ) (_hρpi : ρ < Real.pi / 2),
      1 + Real.sin ρ < (1 + Real.sin ρ) / Real.cos ρ ∧
      Real.cosh (((r : ℝ) - 1) * Real.log (1 + Real.sin ρ)) <
        Real.cosh (((r : ℝ) - 1) * Real.log ((1 + Real.sin ρ) / Real.cos ρ))) ∧
    (∃ (r : ℕ) (lam : ℝ), 2 ≤ r ∧ 0 < lam ∧ lam < 1 ∧
      Real.cosh (lam * Real.pi) <
        |(Polynomial.Chebyshev.T ℝ (r - 1)).eval (1 / Real.cos (lam * Real.pi / r))|) := by
  constructor
  · intro r hr ρ hρ0 hρpi
    have hcos_pos : 0 < Real.cos ρ :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
    have hcos_lt_one : Real.cos ρ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hρ0.le, hρpi.le.trans (by linarith [Real.pi_pos])⟩ hρ0
    have hsin_nn : 0 ≤ Real.sin ρ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hρ0.le (hρpi.le.trans (by linarith [Real.pi_pos]))
    have h1s_pos : 0 < 1 + Real.sin ρ := by linarith
    have hlt1 : 1 + Real.sin ρ < (1 + Real.sin ρ) / Real.cos ρ :=
      (lt_div_iff₀ hcos_pos).mpr (by nlinarith)
    have hlog_lt : Real.log (1 + Real.sin ρ) < Real.log ((1 + Real.sin ρ) / Real.cos ρ) :=
      Real.log_lt_log h1s_pos hlt1
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hmul_lt : ((r : ℝ) - 1) * Real.log (1 + Real.sin ρ) <
        ((r : ℝ) - 1) * Real.log ((1 + Real.sin ρ) / Real.cos ρ) :=
      mul_lt_mul_of_pos_left hlog_lt hr1_pos
    have hlog_nn : 0 ≤ ((r : ℝ) - 1) * Real.log (1 + Real.sin ρ) :=
      mul_nonneg hr1_pos.le (Real.log_nonneg (by linarith))
    have hcosh_lt :
        Real.cosh (((r : ℝ) - 1) * Real.log (1 + Real.sin ρ)) <
          Real.cosh (((r : ℝ) - 1) * Real.log ((1 + Real.sin ρ) / Real.cos ρ)) := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg hlog_nn,
        abs_of_nonneg (hlog_nn.trans hmul_lt.le)]
      exact hmul_lt
    exact ⟨hlt1, hcosh_lt⟩
  · refine ⟨2, 99 / 100, le_rfl, by norm_num, by norm_num, ?_⟩
    have hlam_pi : (99 / 100 : ℝ) * Real.pi < 4 := by linarith [Real.pi_lt_four]
    have hlam_pi_nn : 0 ≤ (99 / 100 : ℝ) * Real.pi := by positivity
    have hexp_pos : 0 < Real.exp ((99 / 100 : ℝ) * Real.pi) := Real.exp_pos _
    have hexp_neg_le : Real.exp (-((99 / 100 : ℝ) * Real.pi)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hexp4 : Real.exp 4 < 56 := by
      have he1 : Real.exp 1 < 272 / 100 := by
        linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [he4]
      linarith [show (272 / 100 : ℝ) ^ 4 < 56 by norm_num]
    have hcosh_ub : Real.cosh ((99 / 100 : ℝ) * Real.pi) < 29 := by
      rw [Real.cosh_eq]
      have hexp_lt : Real.exp ((99 / 100 : ℝ) * Real.pi) < Real.exp 4 :=
        Real.exp_lt_exp.mpr hlam_pi
      linarith
    have hangle : Real.pi / 2 - (99 / 100 : ℝ) * Real.pi / 2 = Real.pi / 200 := by ring
    have hcos_eq : Real.cos ((99 / 100 : ℝ) * Real.pi / 2) = Real.sin (Real.pi / 200) := by
      rw [← hangle, Real.sin_pi_div_two_sub]
    have hsin_pos : 0 < Real.sin (Real.pi / 200) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsin_lt : Real.sin (Real.pi / 200) < 1 / 50 := by
      have h1 : Real.sin (Real.pi / 200) < Real.pi / 200 := Real.sin_lt (by positivity)
      have h2 : Real.pi / 200 < 1 / 50 := by linarith [Real.pi_lt_four]
      exact h1.trans h2
    have hT_cast : ((2 : ℕ) : ℤ) - 1 = (1 : ℤ) := rfl
    have hT1 :
        (Polynomial.Chebyshev.T ℝ ((2 : ℕ) - 1 : ℤ)).eval
            (1 / Real.cos ((99 / 100 : ℝ) * Real.pi / 2)) =
          1 / Real.sin (Real.pi / 200) := by
      rw [hT_cast]
      simp [hcos_eq]
    have h50_lt : (50 : ℝ) < 1 / Real.sin (Real.pi / 200) := by
      rw [lt_div_iff₀ hsin_pos]
      linarith
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast2, hT1, abs_of_pos (one_div_pos.mpr hsin_pos)]
    linarith

end Papers.arxiv_2403_09378
