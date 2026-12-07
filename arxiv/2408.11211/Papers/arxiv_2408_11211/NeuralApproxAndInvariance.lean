module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "Approximation
   of the Proximal Operator of the $\ell_\infty$ Norm Using a Neural Network", arXiv:2408.11211
   (v1), https://arxiv.org/abs/2408.11211v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11211.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Affine Equivariance, Continuity, Zero-Padding, and Neural Preprocessing

Formalizes Section 4 and Appendices D–F of `arXiv:2408.11211v1`:
1. Repaired affine equivariance of $\tau$ under positive scaling and non-negative shifts, with a
   concrete counterexample on $\mathbb{R}^2$ for negative shifts.
2. Proximal optimality, non-expansiveness of $\mathbf{prox}_{\alpha \|\cdot\|_\infty}$, and
   $1$-Lipschitz continuity of $\tau$ and $x \mapsto \tau(|x|)$.
3. Invariance of $\tau$ and equivariance of $\mathbf{prox}_{\alpha \|\cdot\|_\infty}$ under
   trailing zero-padding.
4. Preprocessing invariances, threshold recovery, ReLU network architectures, and relative error
   non-negativity.

## Main declarations

- Affine equivariance & counterexample:
  `tau_affine_equivariance_of_nonneg`, `tau_affine_equivariance`, `tau_scale_equivariance`,
  `tau_linop_counterexample`, `not_tau_linop_unrestricted`.
- Proximal non-expansiveness & continuity: `isProxLinfty_proxLinfty`,
  `norm_proxLinfty_sub_le`, `linftyNorm_proxLinfty`, `lipschitzWith_optTau`, `continuous_optTau`,
  `optTau_absVec`, `continuous_optTau_absVec`.
- Zero-padding invariance: `optTau_zeroPad`, `proxLinfty_zeroPad`.
- Preprocessing, architectures & metrics: `algFeaturesPre_isNone_iff`,
  `algFeaturesPre_centered_sum_zero`, `algFeaturesPre_recover_tau`, `algFeaturesPre_perm_invariant`,
  `algFeaturesPre_scale_invariant`, `algFeaturesPre_zero_moments_log`,
  `algVanillaPre_isNone_iff`, `algVanillaPre_zeroPad_invariant`,
  `algVanillaPre_recover_tau`, `IsFeatureApproxANN`, `featureNetworkApprox`, `IsVanillaApproxANN`,
  `vanillaNetworkApprox`, `proxRelError_nonneg`, `objRelError_nonneg`.

## Source correspondence

Formalizes Section 4 and Appendices D–F of `main.tex`
(`arXiv:2408.11211v1`).

## Formalization Notes

In Theorem 4.1 (`main.tex:290–293`), the identity requires $|x|/\alpha + \mu$ to have non-negative
entries and $0 \le \tau/\alpha + \mu$ (e.g. $\mu \ge 0$), since `optTau` minimizes $\psi$ over
$[0, \infty)$ while $\psi$ takes coordinatewise absolute values.
See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_11211

section Helpers

variable {m : ℕ}

private lemma sigmaClamp_of_abs_le {t u : ℝ} (hu : |u| ≤ t) : sigmaClamp t u = u := by
  have h1 := abs_le.mp hu
  rw [sigmaClamp_def, min_eq_right h1.2, max_eq_right h1.1]

private lemma sigmaClamp_sub_sq_le_of_abs_le {s u z : ℝ} (hs : 0 ≤ s) (hz : |z| ≤ s) :
    (sigmaClamp s u - u) ^ 2 ≤ (z - u) ^ 2 := by
  have hz' := abs_le.mp hz
  rcases le_total |u| s with hle | hge
  · rw [sigmaClamp_of_abs_le hle, sub_self]; norm_num; exact sq_nonneg _
  · rcases le_abs.mp hge with hp | hn
    · rw [sigmaClamp_of_ge hs hp]
      have h1 : 0 ≤ u - s := by linarith
      have habs : |u - s| ≤ |u - z| := by
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; linarith
      have hsq : (u - s) ^ 2 ≤ (u - z) ^ 2 := by simpa only [sq_abs] using sq_le_sq.mpr habs
      linarith [show (s - u) ^ 2 = (u - s) ^ 2 by ring, show (z - u) ^ 2 = (u - z) ^ 2 by ring]
    · rw [sigmaClamp_of_le_neg hs (by linarith)]
      have h1 : 0 ≤ -s - u := by linarith
      have habs : |-s - u| ≤ |z - u| := by
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; linarith
      simpa only [sq_abs] using sq_le_sq.mpr habs

private lemma sigmaClamp_shift_scale_sq {α μ t u : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (hs : 0 ≤ t / α + μ) (hu : 0 ≤ |u| / α + μ) :
    (sigmaClamp (t / α + μ) (|u| / α + μ) - (|u| / α + μ)) ^ 2 =
      (1 / α ^ 2) * (sigmaClamp t u - u) ^ 2 := by
  rw [sigmaClamp_sub_sq_eq hs, sigmaClamp_sub_sq_eq ht, abs_of_nonneg hu]
  by_cases h : t ≤ |u|
  · have h' : t / α + μ ≤ |u| / α + μ := by
      have := (div_le_div_iff_of_pos_right hα).mpr h; linarith
    simp only [h', h, ↓reduceIte]; field_simp [hα.ne']; ring
  · have h' : ¬ t / α + μ ≤ |u| / α + μ := fun hle ↦
      h ((div_le_div_iff_of_pos_right hα).mp (by linarith))
    simp only [h', h, ↓reduceIte]; ring

private lemma continuous_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) : Continuous (psi α x) := by
  have hfun : psi α x = fun t : ℝ ↦
      (1 / 2 : ℝ) * ∑ k : Fin m, (max (-t) (min t (x k)) - x k) ^ 2 + α * t := by
    ext t; rw [psi_def]; simp only [sigmaClamp_def]
  rw [hfun]; fun_prop

private lemma psi_eq_mul_of_linftyNorm_le (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) {t : ℝ}
    (ht : linftyNorm x ≤ t) : psi α x t = α * t := by
  rw [psi_def]
  have hsum : ∑ k : Fin m, (sigmaClamp t (x k) - x k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [sigmaClamp_of_abs_le ((abs_apply_le_linftyNorm x k).trans ht), sub_self]; ring
  rw [hsum, mul_zero, zero_add]

private lemma exists_isMinOn_psi {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) (linftyNorm x), IsMinOn (psi α x) (Set.Ici 0) t₀ := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (linftyNorm_nonneg x)) (continuous_psi α x).continuousOn
  refine ⟨t₀, ht₀, fun s hs ↦ ?_⟩
  rcases le_total s (linftyNorm x) with hsl | hsl
  · exact hmin ⟨hs, hsl⟩
  · refine (hmin ⟨linftyNorm_nonneg x, le_rfl⟩).trans ?_
    rw [psi_eq_mul_of_linftyNorm_le α x le_rfl, psi_eq_mul_of_linftyNorm_le α x hsl]
    exact mul_le_mul_of_nonneg_left hsl hα

private lemma isClosed_optTauSet (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    IsClosed {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t} := by
  have heq : {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t} =
      Set.Ici 0 ∩ ⋂ s ∈ Set.Ici (0 : ℝ), {t : ℝ | psi α x t ≤ psi α x s} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter, IsMinOn,
      IsMinFilter, Filter.eventually_principal]
  rw [heq]
  exact isClosed_Ici.inter
    (isClosed_biInter fun s _ ↦ isClosed_le (continuous_psi α x) continuous_const)

private lemma optTau_mem_set {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ optTau α x ∧ IsMinOn (psi α x) (Set.Ici 0) (optTau α x) := by
  obtain ⟨t₀, ht₀, hmin⟩ := exists_isMinOn_psi hα x
  rw [optTau_def]
  exact (isClosed_optTauSet α x).csInf_mem ⟨t₀, ht₀.1, hmin⟩ ⟨0, fun _ h ↦ h.1⟩

private lemma optTau_nonneg {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ optTau α x := (optTau_mem_set hα x).1

private lemma isMinOn_psi_optTau {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (psi α x) (Set.Ici 0) (optTau α x) := (optTau_mem_set hα x).2

private lemma optTau_le_of_isMinOn {α t₀ : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (ht₀ : 0 ≤ t₀) (hmin : IsMinOn (psi α x) (Set.Ici 0) t₀) :
    optTau α x ≤ t₀ := by
  rw [optTau_def]; exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht₀, hmin⟩

private lemma optTau_le_linftyNorm {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    optTau α x ≤ linftyNorm x := by
  obtain ⟨t₀, ht₀, hmin⟩ := exists_isMinOn_psi hα x
  exact (optTau_le_of_isMinOn ht₀.1 hmin).trans ht₀.2

private lemma optTau_eq_of_psi_eq {α : ℝ} {n : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hpsi : ∀ {t : ℝ}, 0 ≤ t → psi α y t = psi α x t) :
    optTau α y = optTau α x := by
  rw [optTau_def, optTau_def]; congr 1; ext t
  simp only [Set.mem_ofPred_eq, IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_Ici]
  exact ⟨fun ⟨ht, hmin⟩ ↦ ⟨ht, fun s hs ↦ by rw [← hpsi ht, ← hpsi hs]; exact hmin s hs⟩,
    fun ⟨ht, hmin⟩ ↦ ⟨ht, fun s hs ↦ by rw [hpsi ht, hpsi hs]; exact hmin s hs⟩⟩

private lemma optTau_eq_of_unique {α t₀ : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (ht₀ : 0 ≤ t₀) (hmin : IsMinOn (psi α x) (Set.Ici 0) t₀)
    (huniq : ∀ s : ℝ, 0 ≤ s → IsMinOn (psi α x) (Set.Ici 0) s → t₀ ≤ s) :
    optTau α x = t₀ := by
  refine le_antisymm (optTau_le_of_isMinOn ht₀ hmin) ?_
  rw [optTau_def]; exact le_csInf ⟨t₀, ht₀, hmin⟩ fun s ⟨hs, hmins⟩ ↦ huniq s hs hmins

end Helpers

/-! ### Theorem 4.1: Affine Equivariance and Counterexample -/

section Theorem41

variable {m : ℕ}

/-- Repaired affine equivariance of `optTau`: when `0 < α`, `α < l1Norm x`, every shifted entry
`|x k| / α + μ` is non-negative, and `0 ≤ optTau α x / α + μ`, the optimal threshold of
`|x| / α + μ` at parameter `1` equals `optTau α x / α + μ`. -/
theorem tau_affine_equivariance_of_nonneg {α μ : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x)
    (hnonneg : ∀ k : Fin m, 0 ≤ |x k| / α + μ)
    (hpos : 0 ≤ optTau α x / α + μ) :
    optTau 1 (WithLp.toLp 2 fun k ↦ |x k| / α + μ) = optTau α x / α + μ := by
  let τ := optTau α x
  let xHat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ |x k| / α + μ
  have hτ0 : 0 ≤ τ := optTau_nonneg hα.le x
  have hminx : IsMinOn (psi α x) (Set.Ici 0) τ := isMinOn_psi_optTau hα.le x
  have hm : m ≠ 0 := by intro hm0; subst hm0; simp [l1Norm_def] at hx; linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have harg : ∀ y : ℝ, α * (y / α + μ - μ) = y := fun y ↦ by field_simp [hα.ne']; ring
  have hxHat_ge : ∀ k : Fin m, μ ≤ xHat k := fun k ↦ by
    have : 0 ≤ |x k| / α := div_nonneg (abs_nonneg _) hα.le
    change μ ≤ |x k| / α + μ; linarith
  have hpsi_ge_mu : ∀ {s : ℝ}, 0 ≤ s → μ ≤ s →
      psi 1 xHat s = (1 / α ^ 2) * psi α x (α * (s - μ)) + μ := by
    intro s hs hmus
    let t := α * (s - μ)
    have hts : t / α + μ = s := by dsimp [t]; field_simp [hα.ne']; ring
    rw [psi_def, psi_def]
    have hsum : ∑ k : Fin m, (sigmaClamp s (xHat k) - xHat k) ^ 2 =
        (1 / α ^ 2) * ∑ k : Fin m, (sigmaClamp t (x k) - x k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (sigmaClamp s (|x k| / α + μ) - (|x k| / α + μ)) ^ 2 = _
      rw [← hts]
      exact sigmaClamp_shift_scale_sq hα (mul_nonneg hα.le (by linarith))
        (hts.symm ▸ hs) (hnonneg k)
    rw [hsum]; dsimp [t]; field_simp [hα.ne']; ring
  have hpsi_lt_mu : ∀ {s : ℝ}, 0 ≤ s → s < μ → psi 1 xHat μ < psi 1 xHat s := by
    intro s hs hsmu
    have hmu0 : 0 ≤ μ := hs.trans hsmu.le
    rw [psi_def, psi_def]
    have hsums : ∑ k : Fin m, (sigmaClamp s (xHat k) - xHat k) ^ 2 =
        ∑ k : Fin m, (s - xHat k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [sigmaClamp_of_ge hs (hsmu.le.trans (hxHat_ge k))]
    have hsummu : ∑ k : Fin m, (sigmaClamp μ (xHat k) - xHat k) ^ 2 =
        ∑ k : Fin m, (μ - xHat k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [sigmaClamp_of_ge hmu0 (hxHat_ge k)]
    rw [hsums, hsummu]
    have hsum_xHat : ∑ k : Fin m, xHat k = l1Norm x / α + (m : ℝ) * μ := by
      simp only [xHat, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, l1Norm_def]
    have hsq : ∑ k : Fin m, (s - xHat k) ^ 2 - ∑ k : Fin m, (μ - xHat k) ^ 2 =
        (μ - s) * (2 * ∑ k : Fin m, xHat k - (m : ℝ) * (s + μ)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin m, (s - xHat k) ^ 2 - (μ - xHat k) ^ 2 =
          (μ - s) * (2 * xHat k - (s + μ)) := fun k ↦ by ring
      simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiff : ((1 / 2 : ℝ) * ∑ k : Fin m, (s - xHat k) ^ 2 + 1 * s) -
        ((1 / 2 : ℝ) * ∑ k : Fin m, (μ - xHat k) ^ 2 + 1 * μ) =
        (μ - s) * ((l1Norm x / α - 1) + (m : ℝ) * (μ - s) / 2) := by
      calc _ = (1 / 2 : ℝ) * (∑ k : Fin m, (s - xHat k) ^ 2 - ∑ k : Fin m, (μ - xHat k) ^ 2) +
          (s - μ) := by ring
        _ = _ := by rw [hsq, hsum_xHat]; ring
    have hpos1 : 0 < μ - s := by linarith
    have hpos2 : 0 < l1Norm x / α - 1 := by have := (one_lt_div hα).mpr hx; linarith
    have hpos3 : 0 < (m : ℝ) * (μ - s) / 2 := by positivity
    nlinarith
  have hmin_target : IsMinOn (psi 1 xHat) (Set.Ici 0) (τ / α + μ) := by
    intro s hs
    change psi 1 xHat (τ / α + μ) ≤ psi 1 xHat s
    have hmu_le_target : μ ≤ τ / α + μ := by have := div_nonneg hτ0 hα.le; linarith
    have htarget_eq : psi 1 xHat (τ / α + μ) = (1 / α ^ 2) * psi α x τ + μ := by
      rw [hpsi_ge_mu hpos hmu_le_target, harg]
    have hsqpos : 0 ≤ 1 / α ^ 2 := by positivity
    rcases lt_or_ge s μ with hsmu | hmus
    · have hle_mu : psi 1 xHat (τ / α + μ) ≤ psi 1 xHat μ := by
        rw [htarget_eq, hpsi_ge_mu (hs.trans hsmu.le) le_rfl, show α * (μ - μ) = 0 by ring]
        have hle : psi α x τ ≤ psi α x 0 := hminx (le_refl (0 : ℝ))
        nlinarith
      exact hle_mu.trans (hpsi_lt_mu hs hsmu).le
    · rw [htarget_eq, hpsi_ge_mu hs hmus]
      have hle : psi α x τ ≤ psi α x (α * (s - μ)) := hminx (mul_nonneg hα.le (by linarith))
      nlinarith
  refine optTau_eq_of_unique hpos hmin_target fun s hs hmins ↦ ?_
  have hmus : μ ≤ s := by
    by_contra hsmu; push Not at hsmu
    have h1 : psi 1 xHat s ≤ psi 1 xHat μ := hmins (hs.trans hsmu.le)
    have h2 : psi 1 xHat μ < psi 1 xHat s := hpsi_lt_mu hs hsmu
    linarith
  let t := α * (s - μ)
  have hmint : IsMinOn (psi α x) (Set.Ici 0) t := by
    intro t' ht'
    change psi α x t ≤ psi α x t'
    let u' := max t' τ
    have hu'0 : 0 ≤ u' := le_max_of_le_right hτ0
    have hs' : 0 ≤ u' / α + μ := by
      have : τ / α ≤ u' / α := (div_le_div_iff_of_pos_right hα).mpr (le_max_right t' τ); linarith
    have hmus' : μ ≤ u' / α + μ := by have := div_nonneg hu'0 hα.le; linarith
    have hle' : psi 1 xHat s ≤ psi 1 xHat (u' / α + μ) := hmins hs'
    rw [hpsi_ge_mu hs hmus, hpsi_ge_mu hs' hmus', harg] at hle'
    have hsqpos : 0 < 1 / α ^ 2 := by positivity
    have htu' : psi α x t ≤ psi α x u' := by nlinarith
    have hu't' : psi α x u' ≤ psi α x t' := by
      dsimp [u']
      rcases le_total t' τ with hle | hge
      · rw [max_eq_right hle]; exact hminx ht'
      · rw [max_eq_left hge]
    exact htu'.trans hu't'
  have hdiv : optTau α x / α ≤ s - μ :=
    (div_le_iff₀' hα).mpr (optTau_le_of_isMinOn (mul_nonneg hα.le (by linarith)) hmint)
  linarith

/-- Repaired affine equivariance of `optTau`: for `0 < α`, `0 ≤ μ`, and
`α < l1Norm x`, `optTau 1 (|x| / α + μ) = optTau α x / α + μ`. -/
theorem tau_affine_equivariance {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    optTau 1 (WithLp.toLp 2 fun k ↦ |x k| / α + μ) = optTau α x / α + μ :=
  tau_affine_equivariance_of_nonneg hα hx
    (fun k ↦ by have := div_nonneg (abs_nonneg (x k)) hα.le; linarith)
    (by have := div_nonneg (optTau_nonneg hα.le x) hα.le; linarith)

/-- Positive scaling equivariance of `optTau` (`μ = 0` specialization of
Theorem 4.1, `main.tex:290–293`): for `0 < α` and `α < l1Norm x`,
`optTau 1 (|x| / α) = optTau α x / α`. -/
theorem tau_scale_equivariance {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    optTau 1 (WithLp.toLp 2 fun k ↦ |x k| / α) = optTau α x / α := by
  simpa using tau_affine_equivariance hα (le_refl (0 : ℝ)) hx

private lemma optTau_fin2_eq {x : EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hmin : ∀ t : ℝ, 0 ≤ t → psi 1 x t₀ ≤ psi 1 x t)
    (huniq : ∀ t : ℝ, 0 ≤ t → psi 1 x t ≤ psi 1 x t₀ → t₀ ≤ t) :
    optTau 1 x = t₀ :=
  optTau_eq_of_unique ht₀ (fun t ht ↦ hmin t ht) (fun s hs hmins ↦ huniq s hs (hmins ht₀))

/-- Concrete counterexample on `Fin 2` (`α = 1`, `x = (4, 1)`, `μ = -5/2`) showing that
Theorem 4.1 (`main.tex:290–293`) fails when `μ < 0` makes coordinates of `|x| / α + μ` negative. -/
theorem tau_linop_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    let μ : ℝ := -(5 / 2 : ℝ)
    1 < l1Norm x ∧
      optTau 1 (WithLp.toLp 2 fun k ↦ |x k| / 1 + μ) ≠ optTau 1 x / 1 + μ := by
  intro x μ
  have hl1 : 1 < l1Norm x := by rw [l1Norm_def, Fin.sum_univ_two]; dsimp [x]; norm_num
  have hpsi_x : ∀ t : ℝ, 0 ≤ t →
      psi 1 x t - psi 1 x 3 ≥ 0 ∧ (psi 1 x t ≤ psi 1 x 3 → 3 ≤ t) := by
    intro t ht
    have h34 : sigmaClamp 3 4 = 3 := sigmaClamp_of_ge (by norm_num) (by norm_num)
    have h31 : sigmaClamp 3 1 = 1 := sigmaClamp_of_abs_le (by norm_num)
    rw [psi_def, psi_def, Fin.sum_univ_two, Fin.sum_univ_two,
      show x 0 = 4 from rfl, show x 1 = 1 from rfl, h34, h31]
    rcases le_total t 1 with ht1 | ht1
    · rw [sigmaClamp_of_ge ht (by linarith), sigmaClamp_of_ge ht ht1]
      exact ⟨by nlinarith [sq_nonneg (t - 2)], fun h ↦ by nlinarith [sq_nonneg (t - 2)]⟩
    · rcases le_total t 4 with ht4 | ht4
      · rw [sigmaClamp_of_ge ht ht4,
          sigmaClamp_of_abs_le (by rw [abs_of_nonneg (by norm_num)]; exact ht1)]
        exact ⟨by nlinarith [sq_nonneg (t - 3)], fun h ↦ by nlinarith⟩
      · rw [sigmaClamp_of_abs_le (by rw [abs_of_nonneg (by norm_num)]; exact ht4),
          sigmaClamp_of_abs_le (by rw [abs_of_nonneg (by norm_num)]; linarith)]
        exact ⟨by linarith, fun h ↦ by linarith⟩
  have htau_x : optTau 1 x = 3 := optTau_fin2_eq (by norm_num)
    (fun t ht ↦ by linarith [(hpsi_x t ht).1]) (fun t ht ↦ (hpsi_x t ht).2)
  let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun k ↦ |x k| / 1 + μ
  have hxh0 : xHat 0 = 3 / 2 := by dsimp [xHat, x, μ]; norm_num
  have hxh1 : xHat 1 = -(3 / 2) := by dsimp [xHat, x, μ]; norm_num
  have hpsi_xHat : ∀ s : ℝ, 0 ≤ s →
      psi 1 xHat s - psi 1 xHat 1 ≥ 0 ∧ (psi 1 xHat s ≤ psi 1 xHat 1 → 1 ≤ s) := by
    intro s hs
    have h1p : sigmaClamp 1 (3 / 2) = 1 := sigmaClamp_of_ge (by norm_num) (by norm_num)
    have h1n : sigmaClamp 1 (-(3 / 2)) = -1 := sigmaClamp_of_le_neg (by norm_num) (by norm_num)
    rw [psi_def, psi_def, Fin.sum_univ_two, Fin.sum_univ_two, hxh0, hxh1, h1p, h1n]
    rcases le_total s (3 / 2) with hs32 | hs32
    · rw [sigmaClamp_of_ge hs hs32, sigmaClamp_of_le_neg hs (by linarith)]
      exact ⟨by nlinarith [sq_nonneg (s - 1)], fun h ↦ by nlinarith⟩
    · rw [sigmaClamp_of_abs_le (by rw [abs_of_nonneg (by norm_num)]; exact hs32),
        sigmaClamp_of_abs_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; exact hs32)]
      exact ⟨by linarith, fun h ↦ by linarith⟩
  have htau_xHat : optTau 1 xHat = 1 := optTau_fin2_eq (by norm_num)
    (fun s hs ↦ by linarith [(hpsi_xHat s hs).1]) (fun s hs ↦ (hpsi_xHat s hs).2)
  refine ⟨hl1, ?_⟩
  change optTau 1 xHat ≠ optTau 1 x / 1 + μ
  rw [htau_xHat, htau_x]; dsimp [μ]; norm_num

/-- Refutation of the unrestricted affine equivariance statement over
arbitrary `μ : ℝ`. -/
theorem not_tau_linop_unrestricted :
    ¬ (∀ (m : ℕ) (α μ : ℝ) (x : EuclideanSpace ℝ (Fin m)),
        0 < α → α < l1Norm x →
        optTau 1 (WithLp.toLp 2 fun k ↦ |x k| / α + μ) = optTau α x / α + μ) := by
  intro hall
  obtain ⟨hl1, hne⟩ := tau_linop_counterexample
  exact hne (hall 2 1 (-(5 / 2 : ℝ)) (WithLp.toLp 2 ![4, 1]) zero_lt_one hl1)

end Theorem41

/-! ### Theorem 4.2: Non-Expansiveness and Continuity of $\tau$ -/

section Theorem42

variable {m : ℕ}

private lemma norm_sub_sq_eq (u v : EuclideanSpace ℝ (Fin m)) :
    ‖u - v‖ ^ 2 = ∑ k : Fin m, (u k - v k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl

/-- For `0 ≤ α`, `proxLinfty α x` is a global minimizer of `proxObj α x` on
`EuclideanSpace ℝ (Fin m)`. -/
theorem isProxLinfty_proxLinfty {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    IsProxLinfty α x (proxLinfty α x) := by
  rw [isProxLinfty_iff]
  intro y
  let t := optTau α x
  let s := linftyNorm y
  have h1 : proxObj α x (proxLinfty α x) ≤ psi α x t := by
    rw [proxObj_def, psi_def, norm_sub_sq_eq]
    have hinf : linftyNorm (proxLinfty α x) ≤ t := by
      rw [proxLinfty_def]; exact linftyNorm_vecSigmaClamp_le (optTau_nonneg hα x) x
    have : α * linftyNorm (proxLinfty α x) ≤ α * t := mul_le_mul_of_nonneg_left hinf hα
    have hsq : ∑ k : Fin m, (proxLinfty α x k - x k) ^ 2 =
        ∑ k : Fin m, (sigmaClamp t (x k) - x k) ^ 2 := by
      simp [proxLinfty_apply, t]
    linarith
  have h2 : psi α x t ≤ psi α x s := isMinOn_psi_optTau hα x (linftyNorm_nonneg y)
  have h3 : psi α x s ≤ proxObj α x y := by
    rw [psi_def, proxObj_def, norm_sub_sq_eq]
    have hsum : ∑ k : Fin m, (sigmaClamp s (x k) - x k) ^ 2 ≤ ∑ k : Fin m, (y k - x k) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦
        sigmaClamp_sub_sq_le_of_abs_le (linftyNorm_nonneg y) (abs_apply_le_linftyNorm y k)
    linarith
  exact h1.trans (h2.trans h3)

private lemma proxLinfty_variational {α : ℝ} (hα : 0 ≤ α)
    (x v : EuclideanSpace ℝ (Fin m)) :
    0 ≤ inner ℝ (proxLinfty α x - x) (v - proxLinfty α x) +
      α * (linftyNorm v - linftyNorm (proxLinfty α x)) := by
  by_contra hneg; push Not at hneg
  set p := proxLinfty α x
  set A := inner ℝ (p - x) (v - p) + α * (linftyNorm v - linftyNorm p)
  let B := ‖v - p‖ ^ 2 + 1
  have hB : 0 < B := by positivity
  let θ := min (1 / 2 : ℝ) ((-A) / B)
  have hθpos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) hB)
  have hθle : θ ≤ 1 / 2 := min_le_left _ _
  let z : EuclideanSpace ℝ (Fin m) := (1 - θ) • p + θ • v
  have hz_eq : z - x = (p - x) + θ • (v - p) := by
    dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
  have hlinf : linftyNorm z ≤ (1 - θ) * linftyNorm p + θ * linftyNorm v := by
    have h1 := linftyNorm_smul_of_nonneg (show 0 ≤ 1 - θ by linarith) p
    have h2 := linftyNorm_smul_of_nonneg hθpos.le v
    simp only [linftyNorm_def] at h1 h2 ⊢
    exact (norm_add_le ((1 - θ) • p).ofLp (θ • v).ofLp).trans (by linarith)
  have hopt : proxObj α x p ≤ proxObj α x z :=
    (isProxLinfty_iff α x p).mp (isProxLinfty_proxLinfty hα x) z
  rw [proxObj_def, proxObj_def, hz_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hθpos.le, inner_smul_right] at hopt
  have hsq : (θ * ‖v - p‖) ^ 2 = θ ^ 2 * ‖v - p‖ ^ 2 := by ring
  rw [hsq] at hopt
  have hmul := mul_le_mul_of_nonneg_left hlinf hα
  have hquad : 0 ≤ θ * A + (θ ^ 2 / 2) * ‖v - p‖ ^ 2 := by dsimp [A]; linarith
  have hθB : θ * B ≤ -A := (le_div_iff₀ hB).mp (min_le_right _ _)
  have h1 : (θ / 2) * ‖v - p‖ ^ 2 < B := by dsimp [B]; nlinarith [sq_nonneg ‖v - p‖]
  have h2 : θ * (A + (θ / 2) * ‖v - p‖ ^ 2) < 0 := mul_neg_of_pos_of_neg hθpos (by linarith)
  linarith

/-- Non-expansiveness (`1`-Lipschitz continuity) of `proxLinfty α` for `0 ≤ α`. -/
theorem norm_proxLinfty_sub_le {α : ℝ} (hα : 0 ≤ α) (x y : EuclideanSpace ℝ (Fin m)) :
    ‖proxLinfty α x - proxLinfty α y‖ ≤ ‖x - y‖ := by
  set px := proxLinfty α x
  set py := proxLinfty α y
  have h1 := proxLinfty_variational hα x py
  have h2 := proxLinfty_variational hα y px
  have hid : inner ℝ (px - x) (py - px) + inner ℝ (py - y) (px - py) =
      -‖px - py‖ ^ 2 + inner ℝ (x - y) (px - py) := by
    have hswap : inner ℝ (px - x) (py - px) = -inner ℝ (px - x) (px - py) := by
      rw [← inner_neg_right, neg_sub]
    have hvec : (py - y) - (px - x) = (x - y) - (px - py) := by abel
    rw [hswap, ← sub_eq_neg_add, ← inner_sub_left, hvec, inner_sub_left,
      real_inner_self_eq_norm_sq]; ring
  have hcs := real_inner_le_norm (x - y) (px - py)
  have hsq : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ := by linarith
  rcases eq_or_lt_of_le (norm_nonneg (px - py)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) hpos

private lemma linftyNorm_proxLinfty {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    linftyNorm (proxLinfty α x) = optTau α x := by
  rw [proxLinfty_def]
  exact linftyNorm_vecSigmaClamp_eq_of_le (optTau_nonneg hα x) (optTau_le_linftyNorm hα x)

/-- For `0 ≤ α`, `optTau α` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_optTau {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith 1 (optTau α : EuclideanSpace ℝ (Fin m) → ℝ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← linftyNorm_proxLinfty hα x, ← linftyNorm_proxLinfty hα y, linftyNorm_def, linftyNorm_def]
  have h1 : |‖(proxLinfty α x).ofLp‖ - ‖(proxLinfty α y).ofLp‖| ≤
      ‖(proxLinfty α x - proxLinfty α y).ofLp‖ := abs_norm_sub_norm_le _ _
  have h2 : ‖(proxLinfty α x - proxLinfty α y).ofLp‖ ≤ ‖proxLinfty α x - proxLinfty α y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k; simpa using PiLp.norm_apply_le (proxLinfty α x - proxLinfty α y) k
  exact h1.trans (h2.trans (norm_proxLinfty_sub_le hα x y))

/-- Continuity of `x ↦ optTau α x` on `EuclideanSpace ℝ (Fin m)` for `0 < α`. -/
theorem continuous_optTau {α : ℝ} (hα : 0 < α) :
    Continuous (optTau α : EuclideanSpace ℝ (Fin m) → ℝ) :=
  (lipschitzWith_optTau hα.le).continuous

/-- `optTau` is invariant under componentwise absolute value `absVec`. -/
theorem optTau_absVec (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    optTau α (absVec x) = optTau α x :=
  optTau_eq_of_psi_eq fun {t} ht ↦ by
    rw [psi_eq_activeSet_sum α (absVec x) ht, psi_eq_activeSet_sum α x ht]
    congr 2
    have hset : activeSet (absVec x) t = activeSet x t := by ext k; simp
    rw [hset]; exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Continuity of `x ↦ optTau α (absVec x)` on `EuclideanSpace ℝ (Fin m)` for `0 < α`. -/
theorem continuous_optTau_absVec {α : ℝ} (hα : 0 < α) :
    Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ optTau α (absVec x) := by
  simpa only [optTau_absVec] using continuous_optTau hα

end Theorem42

/-! ### Theorem 4.3: Zero-Padding Invariance -/

section Theorem43

variable {m : ℕ}

private lemma psi_zeroPadVec (α : ℝ) {l : ℕ} (hml : m ≤ l) (x : EuclideanSpace ℝ (Fin m))
    {t : ℝ} (ht : 0 ≤ t) :
    psi α (zeroPadVec l x) t = psi α x t := by
  rw [psi_def, psi_def]; congr 2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin l ↦ i.1 < m)]
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ ¬ i.1 < m),
      (sigmaClamp t (zeroPadVec l x i) - zeroPadVec l x i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hnot : ¬ i.1 < m := (Finset.mem_filter.mp hi).2
      have hzero : zeroPadVec l x i = 0 := by rw [zeroPadVec_apply]; split_ifs; rfl
      rw [hzero, sigmaClamp_of_abs_le (by simpa using ht), sub_self]; ring
  have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i.1 < m),
      (sigmaClamp t (zeroPadVec l x i) - zeroPadVec l x i) ^ 2 =
      ∑ k : Fin m, (sigmaClamp t (x k) - x k) ^ 2 := by
    refine (Finset.sum_bij (fun (k : Fin m) _ ↦ (⟨k.1, Nat.lt_of_lt_of_le k.2 hml⟩ : Fin l))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)).symm
    have hval : zeroPadVec l x ⟨k.1, Nat.lt_of_lt_of_le k.2 hml⟩ = x k := by
      simp [zeroPadVec_apply, k.2]
    rw [hval]
  rw [hhead, htail, add_zero]

/-- Invariance of `optTau` under trailing zero-padding. -/
theorem optTau_zeroPad (α : ℝ) {l : ℕ} (hml : m ≤ l) (x : EuclideanSpace ℝ (Fin m)) :
    optTau α (zeroPadVec l x) = optTau α x :=
  optTau_eq_of_psi_eq (psi_zeroPadVec α hml x)

/-- Equivariance of `proxLinfty` under trailing zero-padding for `0 ≤ α`. -/
theorem proxLinfty_zeroPad {α : ℝ} (hα : 0 ≤ α) {l : ℕ} (hml : m ≤ l)
    (x : EuclideanSpace ℝ (Fin m)) :
    proxLinfty α (zeroPadVec l x) = zeroPadVec l (proxLinfty α x) := by
  ext i
  rw [proxLinfty_apply, optTau_zeroPad α hml x, zeroPadVec_apply, zeroPadVec_apply]
  split_ifs with hi
  · rw [proxLinfty_apply]
  · exact sigmaClamp_of_abs_le (by simpa using optTau_nonneg hα x)

end Theorem43

/-! ### Section 4 Preprocessing, Neural Architectures, and Error Metrics -/

section PreprocessingAndMetrics

variable {m : ℕ}

private def featuresOfScaled (k : ℕ) (g : Fin m → ℝ) (q : ℝ) :
    Option ((Fin (k + 3) → ℝ) × ℝ) :=
  if hm : m = 0 then none
  else if l1Norm (WithLp.toLp 2 g) ≤ 1 then none
  else
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    let mu := l1Norm (WithLp.toLp 2 g) / (m : ℝ)
    let xCent : Fin m → ℝ := fun i ↦ g i - mu
    let w : Fin (k + 3) → ℝ := fun idx ↦
      if idx.1 = 0 then Finset.univ.inf' hne xCent
      else if idx.1 = 1 then Finset.univ.sup' hne xCent
      else if idx.1 = k + 2 then Real.log (m : ℝ)
      else if idx.1 = 2 then ((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, |xCent i|
      else
        let j := idx.1 - 1
        realNthRoot j (((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, (xCent i) ^ j)
    some (w, q - mu)

private lemma algFeaturesPre_eq (α τ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    algFeaturesPre α τ k x = featuresOfScaled k (fun i ↦ |x i| / α) (τ / α) := by
  rw [algFeaturesPre_def]; rfl

/-- Characterization of when feature preprocessing returns `none`. -/
theorem algFeaturesPre_isNone_iff (α τ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    algFeaturesPre α τ k x = none ↔
      m = 0 ∨ l1Norm (WithLp.toLp 2 fun i ↦ |x i| / α) ≤ 1 := by
  rw [algFeaturesPre_eq, featuresOfScaled]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceDIte, false_or]; split_ifs with h1 <;> simp [h1]

/-- For `0 < α`, whenever `algFeaturesPre` succeeds, the centered scaled vector has zero mean. -/
theorem algFeaturesPre_centered_sum_zero {α τ : ℝ} (hα : 0 < α) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin m)} {w : Fin (k + 3) → ℝ} {tauHat : ℝ}
    (h : algFeaturesPre α τ k x = some (w, tauHat)) :
    let xHat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ |x i| / α
    let mu := l1Norm xHat / (m : ℝ)
    ∑ i : Fin m, (xHat i - mu) = 0 := by
  have hnotnone : algFeaturesPre α τ k x ≠ none := by simp [h]
  have hm : m ≠ 0 := fun hm0 ↦ hnotnone ((algFeaturesPre_isNone_iff α τ k x).mpr (Or.inl hm0))
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
  have hsum_eq : ∑ i : Fin m, (WithLp.toLp 2 (fun j ↦ |x j| / α) : EuclideanSpace ℝ (Fin m)) i =
      l1Norm (WithLp.toLp 2 fun j ↦ |x j| / α) := by
    rw [l1Norm_def]
    exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (div_nonneg (abs_nonneg _) hα.le)).symm
  rw [hsum_eq, sub_self]

/-- Exact threshold and proximal operator recovery from the target output `tauHat` of
Algorithm 3 (`main.tex:314–341`) when `0 < α`. -/
theorem algFeaturesPre_recover_tau {α τ : ℝ} (hα : 0 < α) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin m)} {w : Fin (k + 3) → ℝ} {tauHat : ℝ}
    (h : algFeaturesPre α τ k x = some (w, tauHat)) :
    let mu := l1Norm (WithLp.toLp 2 fun i ↦ |x i| / α) / (m : ℝ)
    α * (tauHat + mu) = τ ∧ approxProxFromTildeTau α mu tauHat x = vecSigmaClamp τ x := by
  have hnot : ¬ (m = 0 ∨ l1Norm (WithLp.toLp 2 fun i ↦ |x i| / α) ≤ 1) :=
    mt (algFeaturesPre_isNone_iff α τ k x).mpr (by simp [h])
  push Not at hnot
  have h0 := h
  rw [algFeaturesPre_eq, featuresOfScaled] at h0
  simp only [hnot.1, ↓reduceDIte, not_le.mpr hnot.2, ↓reduceIte, Option.some.injEq] at h0
  have htau : τ / α - l1Norm (WithLp.toLp 2 fun i ↦ |x i| / α) / (m : ℝ) = tauHat :=
    congrArg Prod.snd h0
  dsimp only
  have hrec : α * (tauHat + l1Norm (WithLp.toLp 2 fun i ↦ |x i| / α) / (m : ℝ)) = τ := by
    rw [← htau]; field_simp [hα.ne']; ring
  refine ⟨hrec, ?_⟩
  rw [approxProxFromTildeTau_def, hrec]

/-- For `k = 0` (`Fin 3`), the last feature entry `w 2` returned by `algFeaturesPre` is
`Real.log m`, matching Algorithm 3 (`main.tex:328–335`) when the moment loop is empty. -/
theorem algFeaturesPre_zero_moments_log (α τ : ℝ)
    {x : EuclideanSpace ℝ (Fin m)} {w : Fin 3 → ℝ} {tauHat : ℝ}
    (h : algFeaturesPre α τ 0 x = some (w, tauHat)) :
    w 2 = Real.log (m : ℝ) := by
  have hnot : ¬ (m = 0 ∨ l1Norm (WithLp.toLp 2 fun i ↦ |x i| / α) ≤ 1) :=
    mt (algFeaturesPre_isNone_iff α τ 0 x).mpr (by simp [h])
  push Not at hnot
  have h0 := h
  rw [algFeaturesPre_eq, featuresOfScaled] at h0
  simp only [hnot.1, ↓reduceDIte, not_le.mpr hnot.2, ↓reduceIte, Option.some.injEq] at h0
  have hw := congrArg (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2) h0
  simpa using hw.symm

/-- Coordinate permutation invariance of Algorithm 3 (`main.tex:314–341`). -/
theorem algFeaturesPre_perm_invariant (α τ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (e : Equiv.Perm (Fin m)) :
    algFeaturesPre α τ k (WithLp.toLp 2 fun i ↦ x (e i)) = algFeaturesPre α τ k x := by
  rw [algFeaturesPre_eq, algFeaturesPre_eq]
  set g : Fin m → ℝ := fun i ↦ |x i| / α
  change featuresOfScaled k (g ∘ e) (τ / α) = featuresOfScaled k g (τ / α)
  by_cases hm : m = 0
  · simp [featuresOfScaled, hm]
  · have hl1 : l1Norm (WithLp.toLp 2 (g ∘ e)) = l1Norm (WithLp.toLp 2 g) := by
      rw [l1Norm_def, l1Norm_def]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [featuresOfScaled, featuresOfScaled]
    simp only [hm, ↓reduceDIte, hl1]
    split_ifs with h1
    · rfl
    · congr 2; ext idx
      split_ifs with h0 h1' hk2 h2'
      · refine le_antisymm
          (Finset.le_inf' _ _ fun i _ ↦ (Finset.inf'_le
            (fun j : Fin m ↦ (g ∘ e) j - l1Norm (WithLp.toLp 2 g) / (m : ℝ))
            (Finset.mem_univ (e.symm i))).trans_eq (by simp [Function.comp]))
          (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le
            (fun j : Fin m ↦ g j - l1Norm (WithLp.toLp 2 g) / (m : ℝ)) (Finset.mem_univ (e i)))
      · refine le_antisymm
          (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup'
            (fun j : Fin m ↦ g j - l1Norm (WithLp.toLp 2 g) / (m : ℝ)) (Finset.mem_univ (e i)))
          (Finset.sup'_le _ _ fun i _ ↦ (Finset.le_sup'
            (fun j : Fin m ↦ (g ∘ e) j - l1Norm (WithLp.toLp 2 g) / (m : ℝ))
            (Finset.mem_univ (e.symm i))).trans_eq' (by simp [Function.comp]))
      · rfl
      · congr 1; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      · congr 2; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Positive joint scaling invariance of Algorithm 3 (`main.tex:314–341`) under
`(α, τ, x) ↦ (c * α, c * τ, c • x)` for `0 < c`. -/
theorem algFeaturesPre_scale_invariant {c : ℝ} (hc : 0 < c) (α τ : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    algFeaturesPre (c * α) (c * τ) k (c • x) = algFeaturesPre α τ k x := by
  rw [algFeaturesPre_eq, algFeaturesPre_eq]; congr 1
  · ext i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']
  · exact mul_div_mul_left _ _ hc.ne'

/-- Characterization of when vanilla preprocessing returns `none`. -/
theorem algVanillaPre_isNone_iff (l : ℕ) (α τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    algVanillaPre l α τ x = none ↔
      l1Norm (WithLp.toLp 2 fun i ↦ |zeroPadVec l x i| / α) ≤ 1 := by
  rw [algVanillaPre_def]
  dsimp only
  split_ifs with h1
  · exact iff_of_true rfl h1
  · exact iff_of_false id h1

/-- Invariance of vanilla preprocessing under prior zero-padding to
length `l ≥ m`. -/
theorem algVanillaPre_zeroPad_invariant (l : ℕ) (α τ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    algVanillaPre l α τ (zeroPadVec l x) = algVanillaPre l α τ x := by
  have hpad : zeroPadVec l (zeroPadVec l x) = zeroPadVec l x := by
    ext i; simp [zeroPadVec_apply, i.2]
  rw [algVanillaPre_def, algVanillaPre_def, hpad]

/-- Threshold and proximal operator recovery from the target output of Algorithm 4
(`main.tex:420–438`) when `0 < α`. -/
theorem algVanillaPre_recover_tau {l : ℕ} {α τ : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin m)} {xHat : EuclideanSpace ℝ (Fin l)} {tauHat : ℝ}
    (h : algVanillaPre l α τ x = some (xHat, tauHat)) :
    α * tauHat = τ ∧ approxProxFromTildeTau α 0 tauHat x = vecSigmaClamp τ x := by
  have h0 := h
  rw [algVanillaPre_def] at h0
  dsimp only at h0
  split_ifs at h0 with h1
  injection h0 with hpair
  have htau : τ / α = tauHat := congrArg Prod.snd hpair
  have hrec : α * tauHat = τ := by rw [← htau]; exact mul_div_cancel₀ τ hα.ne'
  refine ⟨hrec, ?_⟩
  rw [approxProxFromTildeTau_def, add_zero, hrec]

/-- Architecture predicate for the features-based feedforward network:
input dimension `k + 3`, two hidden layers of widths `25` and `10`, and scalar output `1`. -/
def IsFeatureApproxANN (k : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [k + 3, 25, 10, 1]

/-- Unfolding characterization of `IsFeatureApproxANN`. -/
theorem isFeatureApproxANN_iff (k : ℕ) (Φ : NeuralNetwork.ANN) :
    IsFeatureApproxANN k Φ ↔ Φ.dims = [k + 3, 25, 10, 1] := by rfl

/-- Input dimension of a network satisfying `IsFeatureApproxANN k Φ`. -/
theorem IsFeatureApproxANN.inDim_eq {k : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsFeatureApproxANN k Φ) : Φ.inDim = k + 3 := by
  rw [← Φ.dimAt_zero, Φ.dimAt_def, (isFeatureApproxANN_iff k Φ).mp h]; rfl

/-- Layer depth of a network satisfying `IsFeatureApproxANN k Φ`. -/
theorem IsFeatureApproxANN.length_eq {k : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsFeatureApproxANN k Φ) : Φ.length = 3 := by
  have hlen := congrArg List.length ((isFeatureApproxANN_iff k Φ).mp h)
  rw [Φ.length_dims] at hlen; exact Nat.succ.inj hlen

/-- Output dimension of a network satisfying `IsFeatureApproxANN k Φ`. -/
theorem IsFeatureApproxANN.outDim_eq {k : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsFeatureApproxANN k Φ) : Φ.outDim = 1 := by
  rw [← Φ.dimAt_length, h.length_eq, Φ.dimAt_def, (isFeatureApproxANN_iff k Φ).mp h]; rfl

/-- Scalar realization of a features-based ReLU network on `w : Fin (k + 3) → ℝ`. -/
def featureNetworkApprox {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hdims : IsFeatureApproxANN k Φ) (w : Fin (k + 3) → ℝ) : ℝ :=
  Φ.realizeAt NeuralNetwork.relu hdims.inDim_eq hdims.outDim_eq w 0

/-- Unfolding lemma for `featureNetworkApprox`. -/
theorem featureNetworkApprox_def {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hdims : IsFeatureApproxANN k Φ) (w : Fin (k + 3) → ℝ) :
    featureNetworkApprox Φ hdims w =
      Φ.realizeAt NeuralNetwork.relu hdims.inDim_eq hdims.outDim_eq w 0 := by rfl

/-- Continuity of the features-based ReLU network realization. -/
theorem continuous_featureNetworkApprox {k : ℕ} (Φ : NeuralNetwork.ANN)
    (hdims : IsFeatureApproxANN k Φ) :
    Continuous (featureNetworkApprox Φ hdims) :=
  (continuous_apply (0 : Fin 1)).comp
    (Φ.continuous_realizeAt NeuralNetwork.continuous_relu hdims.inDim_eq hdims.outDim_eq)

/-- Architecture predicate for the vanilla feedforward network:
input dimension `l`, three hidden layers of widths `200`, `100`, `50`, and scalar output `1`. -/
def IsVanillaApproxANN (l : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [l, 200, 100, 50, 1]

/-- Unfolding characterization of `IsVanillaApproxANN`. -/
theorem isVanillaApproxANN_iff (l : ℕ) (Φ : NeuralNetwork.ANN) :
    IsVanillaApproxANN l Φ ↔ Φ.dims = [l, 200, 100, 50, 1] := by rfl

/-- Input dimension of a network satisfying `IsVanillaApproxANN l Φ`. -/
theorem IsVanillaApproxANN.inDim_eq {l : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsVanillaApproxANN l Φ) : Φ.inDim = l := by
  rw [← Φ.dimAt_zero, Φ.dimAt_def, (isVanillaApproxANN_iff l Φ).mp h]; rfl

/-- Layer depth of a network satisfying `IsVanillaApproxANN l Φ`. -/
theorem IsVanillaApproxANN.length_eq {l : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsVanillaApproxANN l Φ) : Φ.length = 4 := by
  have hlen := congrArg List.length ((isVanillaApproxANN_iff l Φ).mp h)
  rw [Φ.length_dims] at hlen; exact Nat.succ.inj hlen

/-- Output dimension of a network satisfying `IsVanillaApproxANN l Φ`. -/
theorem IsVanillaApproxANN.outDim_eq {l : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsVanillaApproxANN l Φ) : Φ.outDim = 1 := by
  rw [← Φ.dimAt_length, h.length_eq, Φ.dimAt_def, (isVanillaApproxANN_iff l Φ).mp h]; rfl

/-- Scalar realization of a vanilla ReLU network on `xHat : Fin l → ℝ`. -/
def vanillaNetworkApprox {l : ℕ} (Φ : NeuralNetwork.ANN)
    (hdims : IsVanillaApproxANN l Φ) (xHat : Fin l → ℝ) : ℝ :=
  Φ.realizeAt NeuralNetwork.relu hdims.inDim_eq hdims.outDim_eq xHat 0

/-- Unfolding lemma for `vanillaNetworkApprox`. -/
theorem vanillaNetworkApprox_def {l : ℕ} (Φ : NeuralNetwork.ANN)
    (hdims : IsVanillaApproxANN l Φ) (xHat : Fin l → ℝ) :
    vanillaNetworkApprox Φ hdims xHat =
      Φ.realizeAt NeuralNetwork.relu hdims.inDim_eq hdims.outDim_eq xHat 0 := by rfl

/-- Continuity of the vanilla ReLU network realization. -/
theorem continuous_vanillaNetworkApprox {l : ℕ} (Φ : NeuralNetwork.ANN)
    (hdims : IsVanillaApproxANN l Φ) :
    Continuous (vanillaNetworkApprox Φ hdims) :=
  (continuous_apply (0 : Fin 1)).comp
    (Φ.continuous_realizeAt NeuralNetwork.continuous_relu hdims.inDim_eq hdims.outDim_eq)

/-- Non-negativity of the relative proximal operator error `proxRelError`. -/
theorem proxRelError_nonneg (pExact pApprox : EuclideanSpace ℝ (Fin m)) :
    0 ≤ proxRelError pExact pApprox := by
  rw [proxRelError_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Non-negativity of the relative objective error `objRelError` whenever `pExact` minimizes
`proxObj α x` and `0 < proxObj α x pExact`. -/
theorem objRelError_nonneg {α : ℝ} {x pExact pApprox : EuclideanSpace ℝ (Fin m)}
    (hmin : IsProxLinfty α x pExact) (hpos : 0 < proxObj α x pExact) :
    0 ≤ objRelError α x pExact pApprox := by
  have hle : proxObj α x pExact ≤ proxObj α x pApprox :=
    (isProxLinfty_iff α x pExact).mp hmin pApprox
  rw [objRelError_def]
  exact div_nonneg (by linarith) hpos.le

end PreprocessingAndMetrics

end Papers.arxiv_2408_11211
