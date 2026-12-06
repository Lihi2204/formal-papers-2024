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
public import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.ParsevalFrame
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stability, Non-Expansiveness, Dilation Covariance, and Sobolev Equivalence

Norm-preservation of the scattering propagator over the full Parseval frame (Lemma 1.4),
non-expansiveness of path-set, windowed, and full scattering operators (Proposition 1.5),
Lipschitz-type energy remainder estimates (Lemma 1.6), continuity of the energy remainder
(Corollary 1.7), $\mathrm{GL}_d(\mathbb{R})$ matrix-dilation covariance (Lemma 1.8), and the
canonical tempered-distribution Sobolev equivalence for `arXiv:2406.05121v2` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_05121.energyRemainder_fullFrame`: norm-preservation over
  $\mathfrak{F}^N$ (Lemma 1.4).
* `Papers.arxiv_2406_05121.nonexpansive_windowedPathSetPropagator`,
  `nonexpansive_pathSetPropagator_of_subset`, `nonexpansive_pathSetPropagator`,
  `nonexpansive_scatteringTransform_of_norm_preserving`: non-expansiveness (Proposition 1.5).
* `Papers.arxiv_2406_05121.abs_energyRemainder_sub_le`,
  `half_energyRemainder_sub_norm_sq_le`, `continuous_energyRemainder`: Lipschitz-type bounds and
  continuity of $W_N[\Phi]$ (Lemma 1.6, Corollary 1.7).
* `Papers.arxiv_2406_05121.pathPropagator_dilateL2`, `pathPropagator_dilateSignal1`,
  `energyRemainder_dilateL2`: matrix-dilation commutation and covariance (Lemma 1.8).
* `Papers.arxiv_2406_05121.mem_sobolevH_iff_memSobolev`: equivalence of `sobolevH` with
  `TemperedDistribution.MemSobolev`.

## Source correspondence

* Section 1.4 (`ACHA_FuGe25.tex`, lines 283–288): Sobolev space $H^s(\mathbb{R}^d)$.
* Lemma 1.4 (`\label{lem: U is norm-preserving if we consider the whole Parseval frame}`,
  lines 435–444).
* Proposition 1.5 (`\label{prop: U, S nonexpansive}`, lines 448–483).
* Lemma 1.6 (`\label{lem: Lipschitz-type bounds for W_N}`, lines 487–519).
* Corollary 1.7 (`\label{cor: W_N is continuous}`, lines 522–535).
* Lemma 1.8 (`\label{lemma: commuting U[p] with D_A}`, lines 539–558).

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal SchwartzMap

/-! ### Full-Frame Norm Preservation and Non-Expansiveness (Lemma 1.4, Proposition 1.5) -/

/-- Norm-preservation of the depth-$N$ scattering propagator over the full Parseval frame
$\mathfrak{F} = \{\chi\} \cup \Psi$: $W_N[\mathfrak{F}](f) = \|f\|_2^2$ for all
$N \in \mathbb{N}$ and $f \in L^2(\mathbb{R}^d)$. -/
theorem energyRemainder_fullFrame {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (N : ℕ) (f : L2Signal d) :
    energyRemainder (insert χ Ψ) N f = ‖f‖ ^ 2 := by
  induction N generalizing f with
  | zero => exact energyRemainder_zero (insert χ Ψ) f
  | succ N ih =>
    rw [energyRemainder_succ_cons χ Ψ Subset.rfl N f]
    simp_rw [ih, stepPropagator_apply, norm_modulusL2]
    exact ((isSemiDiscreteParsevalFrame_iff.mp
      (isSemiDiscreteParsevalFrame_insert χ Ψ)).2 f).tsum_eq

/-- Windowed non-expansiveness $\|S[P; \chi]f - S[P; \chi]g\|_{\ell^2} \le
\|U[P]f - U[P]g\|_{\ell^2}$ for any path subset $P \subseteq \Psi^N$. -/
theorem nonexpansive_windowedPathSetPropagator {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {P : Set (ScatPath d)} {N : ℕ} (hP : P ⊆ pathSet Ψ N)
    (f g : L2Signal d) :
    ‖windowedPathSetPropagator P χ f
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ hP f) -
      windowedPathSetPropagator P χ g
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ hP g)‖ ≤
      ‖pathSetPropagator P f (memℓp_pathPropagator χ Ψ hP f) -
        pathSetPropagator P g (memℓp_pathPropagator χ Ψ hP g)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_lp2, norm_sq_lp2]
  refine Summable.tsum_le_tsum (fun p ↦ ?_)
    (memℓp_two_iff_summable_sq.mp (lp.memℓp _)) (memℓp_two_iff_summable_sq.mp (lp.memℓp _))
  simp only [lp.coeFn_sub, Pi.sub_apply, windowedPathSetPropagator_apply,
    pathSetPropagator_apply, windowedPathPropagator_def, ← convL2_sub]
  have hle := norm_convL2_le_sup (pathPropagator p.1 f - pathPropagator p.1 g) χ
    (norm_fourier_window_le_one χ Ψ) zero_le_one
  rw [one_mul] at hle
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma summable_pathPropagator_sub_sq {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f g : L2Signal d) :
    Summable (fun p : pathSet Φ N ↦ ‖pathPropagator p.1 f - pathPropagator p.1 g‖ ^ 2) := by
  rw [← memℓp_two_iff_summable_sq]
  exact (memℓp_pathPropagator_of_subset χ Ψ hΦ Subset.rfl f).sub
    (memℓp_pathPropagator_of_subset χ Ψ hΦ Subset.rfl g)

private lemma norm_sq_stepPropagator_sub_le {d : ℕ} (u v : L2Signal d) (ψ : FilterFun d) :
    ‖stepPropagator ψ u - stepPropagator ψ v‖ ^ 2 ≤ ‖convL2 (u - v) ψ‖ ^ 2 := by
  rw [stepPropagator_apply, stepPropagator_apply, convL2_sub u v ψ]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_modulusL2_sub_le _ _) 2

private lemma tsum_pathPropagator_sub_sq_succ_le {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f g : L2Signal d) :
    (∑' q : pathSet Φ (N + 1), ‖pathPropagator q.1 f - pathPropagator q.1 g‖ ^ 2) ≤
      ∑' p : pathSet Φ N, ∑' ψ : Φ,
        ‖convL2 (pathPropagator p.1 f - pathPropagator p.1 g) ψ.1‖ ^ 2 := by
  have hconv_summ : ∀ u : L2Signal d, Summable (fun ψ : Φ ↦ ‖convL2 u ψ.1‖ ^ 2) ∧
      (∑' ψ : Φ, ‖convL2 u ψ.1‖ ^ 2) ≤ ‖u‖ ^ 2 := fun u ↦ by
    obtain ⟨hs, hle⟩ := summable_stepPropagator_norm_sq χ Ψ hΦ u
    have heq : ∀ ψ : Φ, ‖convL2 u ψ.1‖ ^ 2 = ‖stepPropagator ψ.1 u‖ ^ 2 := fun ψ ↦ by
      rw [stepPropagator_apply, norm_modulusL2]
    simp only [heq]
    exact ⟨hs, hle⟩
  have hstep_summ : ∀ p : pathSet Φ N, Summable (fun ψ : Φ ↦
      ‖stepPropagator ψ.1 (pathPropagator p.1 f) -
        stepPropagator ψ.1 (pathPropagator p.1 g)‖ ^ 2) := fun p ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun ψ ↦ norm_sq_stepPropagator_sub_le (pathPropagator p.1 f) (pathPropagator p.1 g) ψ.1)
      (hconv_summ _).1
  have houter_rhs : Summable (fun p : pathSet Φ N ↦ ∑' ψ : Φ,
      ‖convL2 (pathPropagator p.1 f - pathPropagator p.1 g) ψ.1‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun p ↦ (hconv_summ _).2) (summable_pathPropagator_sub_sq χ Ψ hΦ N f g)
  have houter_le : ∀ p : pathSet Φ N,
      (∑' ψ : Φ, ‖stepPropagator ψ.1 (pathPropagator p.1 f) -
        stepPropagator ψ.1 (pathPropagator p.1 g)‖ ^ 2) ≤
      ∑' ψ : Φ, ‖convL2 (pathPropagator p.1 f - pathPropagator p.1 g) ψ.1‖ ^ 2 := fun p ↦
    (hstep_summ p).tsum_le_tsum
      (fun ψ ↦ norm_sq_stepPropagator_sub_le (pathPropagator p.1 f) (pathPropagator p.1 g) ψ.1)
      (hconv_summ _).1
  have houter_lhs : Summable (fun p : pathSet Φ N ↦ ∑' ψ : Φ,
      ‖stepPropagator ψ.1 (pathPropagator p.1 f) -
        stepPropagator ψ.1 (pathPropagator p.1 g)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) houter_le houter_rhs
  have hinner_eq : ∀ p : pathSet Φ N, ∀ ψ : Φ,
      ‖pathPropagator ((pathSetSuccSnocEquiv Φ N).symm (p, ψ)).1 f -
        pathPropagator ((pathSetSuccSnocEquiv Φ N).symm (p, ψ)).1 g‖ ^ 2 =
      ‖stepPropagator ψ.1 (pathPropagator p.1 f) -
        stepPropagator ψ.1 (pathPropagator p.1 g)‖ ^ 2 := fun p ψ ↦ by
    simp only [pathSetSuccSnocEquiv_symm_val, pathPropagator_append, pathPropagator_singleton]
  have hhas := hasSum_equiv_prod_nonneg (pathSetSuccSnocEquiv Φ N).symm
    (g := fun q : pathSet Φ (N + 1) ↦ ‖pathPropagator q.1 f - pathPropagator q.1 g‖ ^ 2)
    (fun _ ↦ sq_nonneg _)
    (fun p ↦ (hstep_summ p).congr fun ψ ↦ (hinner_eq p ψ).symm)
    (houter_lhs.congr fun p ↦ tsum_congr fun ψ ↦ (hinner_eq p ψ).symm)
  rw [hhas.tsum_eq]
  exact (tsum_congr fun p ↦ tsum_congr fun ψ ↦ hinner_eq p ψ).trans_le
    (houter_lhs.tsum_le_tsum houter_le houter_rhs)

private lemma tsum_pathPropagator_sub_sq_le {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f g : L2Signal d) :
    (∑' p : pathSet Φ N, ‖pathPropagator p.1 f - pathPropagator p.1 g‖ ^ 2) ≤ ‖f - g‖ ^ 2 := by
  induction N with
  | zero =>
    have hsub : Subsingleton (pathSet Φ 0) := ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ Subtype.ext <| by
      rw [pathSet_zero, mem_singleton_iff] at hp hq; exact hp.trans hq.symm⟩
    rw [tsum_eq_single ⟨[], by simp⟩ (fun x hx ↦ False.elim (hx (hsub.elim x _)))]
    simp
  | succ N ih =>
    have hle : ∀ u : L2Signal d, (∑' ψ : Φ, ‖convL2 u ψ.1‖ ^ 2) ≤ ‖u‖ ^ 2 := fun u ↦ by
      have heq : ∀ ψ : Φ, ‖convL2 u ψ.1‖ ^ 2 = ‖stepPropagator ψ.1 u‖ ^ 2 := fun ψ ↦ by
        rw [stepPropagator_apply, norm_modulusL2]
      simp only [heq]
      exact (summable_stepPropagator_norm_sq χ Ψ hΦ u).2
    have houter : Summable (fun p : pathSet Φ N ↦ ∑' ψ : Φ,
        ‖convL2 (pathPropagator p.1 f - pathPropagator p.1 g) ψ.1‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (fun p ↦ hle _) (summable_pathPropagator_sub_sq χ Ψ hΦ N f g)
    exact (tsum_pathPropagator_sub_sq_succ_le χ Ψ hΦ N f g).trans
      ((houter.tsum_le_tsum (fun p ↦ hle _) (summable_pathPropagator_sub_sq χ Ψ hΦ N f g)).trans ih)

/-- Non-expansiveness $\|U[P]f - U[P]g\|_{\ell^2} \le \|f - g\|_2$ for any path subset
$P \subseteq \Phi^N$ with $\Phi \subseteq \mathfrak{F}$. -/
theorem nonexpansive_pathSetPropagator_of_subset {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ)
    {P : Set (ScatPath d)} {N : ℕ} (hP : P ⊆ pathSet Φ N) (f g : L2Signal d) :
    ‖pathSetPropagator P f (memℓp_pathPropagator_of_subset χ Ψ hΦ hP f) -
      pathSetPropagator P g (memℓp_pathPropagator_of_subset χ Ψ hΦ hP g)‖ ≤ ‖f - g‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_lp2]
  have hcongr : (∑' p : P,
      ‖(pathSetPropagator P f (memℓp_pathPropagator_of_subset χ Ψ hΦ hP f) -
        pathSetPropagator P g (memℓp_pathPropagator_of_subset χ Ψ hΦ hP g)) p‖ ^ 2) =
      ∑' p : P, ‖pathPropagator p.1 f - pathPropagator p.1 g‖ ^ 2 :=
    tsum_congr fun p ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, pathSetPropagator_apply, pathSetPropagator_apply]
  have hfull := summable_pathPropagator_sub_sq χ Ψ hΦ N f g
  have hsub : Summable (fun p : P ↦ ‖pathPropagator p.1 f - pathPropagator p.1 g‖ ^ 2) :=
    (hfull.comp_injective (Set.inclusion_injective hP)).congr fun _ ↦ rfl
  have hle : (∑' p : P, ‖pathPropagator p.1 f - pathPropagator p.1 g‖ ^ 2) ≤
      ∑' p : pathSet Φ N, ‖pathPropagator p.1 f - pathPropagator p.1 g‖ ^ 2 :=
    hsub.tsum_le_tsum_of_inj (Set.inclusion hP) (Set.inclusion_injective hP)
      (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hfull
  exact hcongr.trans_le (hle.trans (tsum_pathPropagator_sub_sq_le χ Ψ hΦ N f g))

/-- Non-expansiveness $\|U[P]f - U[P]g\|_{\ell^2} \le \|f - g\|_2$ for any path subset
$P \subseteq \Psi^N$. -/
theorem nonexpansive_pathSetPropagator {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {P : Set (ScatPath d)} {N : ℕ} (hP : P ⊆ pathSet Ψ N)
    (f g : L2Signal d) :
    ‖pathSetPropagator P f (memℓp_pathPropagator χ Ψ hP f) -
      pathSetPropagator P g (memℓp_pathPropagator χ Ψ hP g)‖ ≤ ‖f - g‖ :=
  nonexpansive_pathSetPropagator_of_subset χ Ψ (subset_insert χ Ψ) hP f g

/-- Non-expansiveness of the windowed scattering transform $\mathcal{S}[\mathfrak{F}]$ when it is
norm-preserving. -/
theorem nonexpansive_scatteringTransform_of_norm_preserving {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (hnorm : ∀ h : L2Signal d, ‖scatteringTransform χ Ψ h‖ = ‖h‖) (f g : L2Signal d) :
    ‖scatteringTransform χ Ψ f - scatteringTransform χ Ψ g‖ ≤ ‖f - g‖ := by
  let u := fun n : ℕ ↦ pathSetPropagator (pathSet Ψ n) f (memℓp_pathPropagator χ Ψ Subset.rfl f) -
    pathSetPropagator (pathSet Ψ n) g (memℓp_pathPropagator χ Ψ Subset.rfl g)
  let s := fun n : ℕ ↦ windowedPathSetPropagator (pathSet Ψ n) χ f
      (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl f) -
    windowedPathSetPropagator (pathSet Ψ n) χ g
      (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl g)
  have hu_eq : ∀ n : ℕ, ‖u n‖ ^ 2 =
      ∑' p : pathSet Ψ n, ‖pathPropagator p.1 f - pathPropagator p.1 g‖ ^ 2 := fun n ↦ by
    rw [norm_sq_lp2]
    exact tsum_congr fun p ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, pathSetPropagator_apply, pathSetPropagator_apply]
  have hs_eq : ∀ n : ℕ, ‖s n‖ ^ 2 =
      ∑' p : pathSet Ψ n, ‖windowedPathPropagator p.1 χ f - windowedPathPropagator p.1 χ g‖ ^ 2 :=
    fun n ↦ by
      rw [norm_sq_lp2]
      exact tsum_congr fun p ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, windowedPathSetPropagator_apply,
          windowedPathSetPropagator_apply]
  have hstep : ∀ n : ℕ, ‖u (n + 1)‖ ^ 2 + ‖s n‖ ^ 2 ≤ ‖u n‖ ^ 2 := by
    intro n
    rw [hu_eq (n + 1), hs_eq n, hu_eq n]
    have hle := tsum_pathPropagator_sub_sq_succ_le χ Ψ (subset_insert χ Ψ) n f g
    have hinner : ∀ p : pathSet Ψ n,
        (∑' ψ : Ψ, ‖convL2 (pathPropagator p.1 f - pathPropagator p.1 g) ψ.1‖ ^ 2) =
          ‖pathPropagator p.1 f - pathPropagator p.1 g‖ ^ 2 -
            ‖windowedPathPropagator p.1 χ f - windowedPathPropagator p.1 χ g‖ ^ 2 := fun p ↦ by
      rw [(IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) _).tsum_eq,
        windowedPathPropagator_def, windowedPathPropagator_def, ← convL2_sub]
    simp_rw [hinner] at hle
    have hsu := summable_pathPropagator_sub_sq χ Ψ (subset_insert χ Ψ) n f g
    have hss : Summable (fun p : pathSet Ψ n ↦
        ‖windowedPathPropagator p.1 χ f - windowedPathPropagator p.1 χ g‖ ^ 2) := by
      rw [← memℓp_two_iff_summable_sq]
      exact (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ (N := n) Subset.rfl f).sub
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ (N := n) Subset.rfl g)
    rw [hsu.tsum_sub hss] at hle
    linarith
  have htel : ∀ N : ℕ, (∑ n ∈ Finset.range N, ‖s n‖ ^ 2) + ‖u N‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
    intro N
    induction N with
    | zero =>
      simpa using pow_le_pow_left₀ (norm_nonneg _)
        (nonexpansive_pathSetPropagator χ Ψ (N := 0) Subset.rfl f g) 2
    | succ N ih => rw [Finset.sum_range_succ]; linarith [hstep N]
  have hu_tend : Tendsto (fun N : ℕ ↦ ‖u N‖ ^ 2) atTop (𝓝 0) := by
    have hWf := (tendsto_energyRemainder_zero_iff_norm_scatteringTransform_eq χ Ψ f).mpr
      (by rw [hnorm f])
    have hWg := (tendsto_energyRemainder_zero_iff_norm_scatteringTransform_eq χ Ψ g).mpr
      (by rw [hnorm g])
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
      (by simpa using (hWf.const_mul 2).add (hWg.const_mul 2))
    let uf := pathSetPropagator (pathSet Ψ N) f (memℓp_pathPropagator χ Ψ Subset.rfl f)
    let ug := pathSetPropagator (pathSet Ψ N) g (memℓp_pathPropagator χ Ψ Subset.rfl g)
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le uf ug) 2
    have h1 := norm_sq_pathSetPropagator_eq_energyRemainder χ Ψ (subset_insert χ Ψ) N f
    have h2 := norm_sq_pathSetPropagator_eq_energyRemainder χ Ψ (subset_insert χ Ψ) N g
    change ‖uf - ug‖ ^ 2 ≤ _
    nlinarith [sq_nonneg (‖uf‖ - ‖ug‖)]
  have hs_summ : Summable (fun n : ℕ ↦ ‖s n‖ ^ 2) :=
    summable_of_sum_range_le (c := ‖f - g‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ by
      linarith [htel N, sq_nonneg ‖u N‖]
  have hS_sq : ‖scatteringTransform χ Ψ f - scatteringTransform χ Ψ g‖ ^ 2 =
      ∑' n : ℕ, ‖s n‖ ^ 2 := by
    rw [norm_sq_lp2]
    have hcomp_eq : ∀ n : ℕ, ∀ q : pathSet Ψ n,
        ‖(scatteringTransform χ Ψ f - scatteringTransform χ Ψ g)
          ((allPathsEquivSigma Ψ).symm ⟨n, q⟩)‖ ^ 2 =
        ‖windowedPathPropagator q.1 χ f - windowedPathPropagator q.1 χ g‖ ^ 2 := fun n q ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, scatteringTransform_apply, scatteringTransform_apply,
        allPathsEquivSigma_symm_val]
    have hcongr : ∀ n : ℕ, ‖s n‖ ^ 2 = ∑' q : pathSet Ψ n,
        ‖(scatteringTransform χ Ψ f - scatteringTransform χ Ψ g)
          ((allPathsEquivSigma Ψ).symm ⟨n, q⟩)‖ ^ 2 := fun n ↦ by
      rw [hs_eq n]
      exact tsum_congr fun q ↦ (hcomp_eq n q).symm
    have hinner_summ : ∀ n : ℕ, Summable (fun q : pathSet Ψ n ↦
        ‖(scatteringTransform χ Ψ f - scatteringTransform χ Ψ g)
          ((allPathsEquivSigma Ψ).symm ⟨n, q⟩)‖ ^ 2) := fun n ↦ by
      have hs_mem : Summable (fun q : pathSet Ψ n ↦
          ‖windowedPathPropagator q.1 χ f - windowedPathPropagator q.1 χ g‖ ^ 2) := by
        rw [← memℓp_two_iff_summable_sq]
        exact (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ (N := n) Subset.rfl f).sub
          (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ (N := n) Subset.rfl g)
      exact hs_mem.congr fun q ↦ (hcomp_eq n q).symm
    have hhas := hasSum_equiv_sigma_nonneg (allPathsEquivSigma Ψ).symm
      (g := fun p : allPaths Ψ ↦ ‖(scatteringTransform χ Ψ f - scatteringTransform χ Ψ g) p‖ ^ 2)
      (fun _ ↦ sq_nonneg _) hinner_summ (hs_summ.congr hcongr)
    rw [hhas.tsum_eq]
    exact tsum_congr fun n ↦ (hcongr n).symm
  have hlim_le : (∑' n : ℕ, ‖s n‖ ^ 2) + 0 ≤ ‖f - g‖ ^ 2 :=
    le_of_tendsto_of_tendsto (hs_summ.hasSum.tendsto_sum_nat.add hu_tend) tendsto_const_nhds
      (Eventually.of_forall htel)
  rw [add_zero, ← hS_sq] at hlim_le
  exact le_of_sq_le_sq hlim_le (norm_nonneg _)

/-! ### Lipschitz-Type Bounds and Continuity of $W_N[\Phi]$ (Lemma 1.6, Corollary 1.7) -/

/-- Hölder-type difference estimate
$|W_N[\Phi](f) - W_N[\Phi](g)| \le \sqrt{2} \|f - g\|_2 \sqrt{W_N[\Phi](f) + W_N[\Phi](g)}$ for
any filter subset $\Phi \subseteq \mathfrak{F}$. -/
theorem abs_energyRemainder_sub_le {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f g : L2Signal d) :
    |energyRemainder Φ N f - energyRemainder Φ N g| ≤
      Real.sqrt 2 * ‖f - g‖ * Real.sqrt (energyRemainder Φ N f + energyRemainder Φ N g) := by
  let u := pathSetPropagator (pathSet Φ N) f (memℓp_pathPropagator_of_subset χ Ψ hΦ Subset.rfl f)
  let v := pathSetPropagator (pathSet Φ N) g (memℓp_pathPropagator_of_subset χ Ψ hΦ Subset.rfl g)
  have hu := (norm_sq_pathSetPropagator_eq_energyRemainder χ Ψ hΦ N f).symm
  have hv := (norm_sq_pathSetPropagator_eq_energyRemainder χ Ψ hΦ N g).symm
  have huv : |‖u‖ - ‖v‖| ≤ ‖f - g‖ :=
    (abs_norm_sub_norm_le u v).trans
      (nonexpansive_pathSetPropagator_of_subset χ Ψ hΦ Subset.rfl f g)
  have hdiff_sq : (‖u‖ - ‖v‖) ^ 2 ≤ ‖f - g‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) huv 2
  have hsum_sq : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hu, hv, sq_abs, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
  calc (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2
      = (‖u‖ - ‖v‖) ^ 2 * (‖u‖ + ‖v‖) ^ 2 := by ring
    _ ≤ ‖f - g‖ ^ 2 * (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :=
        mul_le_mul hdiff_sq hsum_sq (sq_nonneg _) (sq_nonneg _)
    _ = 2 * ‖f - g‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring

/-- Lower stability bound $\frac{1}{2} W_N[\Phi](g) - \|f - g\|_2^2 \le W_N[\Phi](f)$ for any
filter subset $\Phi \subseteq \mathfrak{F}$. -/
theorem half_energyRemainder_sub_norm_sq_le {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f g : L2Signal d) :
    (1 / 2 : ℝ) * energyRemainder Φ N g - ‖f - g‖ ^ 2 ≤ energyRemainder Φ N f := by
  let u := pathSetPropagator (pathSet Φ N) f (memℓp_pathPropagator_of_subset χ Ψ hΦ Subset.rfl f)
  let v := pathSetPropagator (pathSet Φ N) g (memℓp_pathPropagator_of_subset χ Ψ hΦ Subset.rfl g)
  have hu := (norm_sq_pathSetPropagator_eq_energyRemainder χ Ψ hΦ N f).symm
  have hv := (norm_sq_pathSetPropagator_eq_energyRemainder χ Ψ hΦ N g).symm
  have huv : ‖v‖ - ‖u‖ ≤ ‖f - g‖ := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_sub_comm]
    exact (abs_norm_sub_norm_le u v).trans
      (nonexpansive_pathSetPropagator_of_subset χ Ψ hΦ Subset.rfl f g)
  have hv_le : ‖v‖ ≤ ‖u‖ + ‖f - g‖ := sub_le_iff_le_add'.mp huv
  have h_alg : ∀ x y z : ℝ, z ≤ x + y → 0 ≤ z → (1 / 2 : ℝ) * z ^ 2 - y ^ 2 ≤ x ^ 2 :=
    fun x y z h hz ↦ by nlinarith [pow_le_pow_left₀ hz h 2, sq_nonneg (x - y)]
  rw [hu, hv]
  exact h_alg ‖u‖ ‖f - g‖ ‖v‖ hv_le (norm_nonneg _)

/-- Continuity of the depth-$N$ energy remainder $W_N[\Phi] : L^2(\mathbb{R}^d) \to \mathbb{R}$
for any filter subset $\Phi \subseteq \mathfrak{F}$. -/
theorem continuous_energyRemainder {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ) :
    Continuous (energyRemainder Φ N) := by
  let U : L2Signal d → lp (fun _ : pathSet Φ N ↦ L2Signal d) 2 :=
    fun f ↦ pathSetPropagator (pathSet Φ N) f (memℓp_pathPropagator_of_subset χ Ψ hΦ Subset.rfl f)
  have hlip : LipschitzWith 1 U := LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa [U, dist_eq_norm] using nonexpansive_pathSetPropagator_of_subset χ Ψ hΦ Subset.rfl f g
  have hfun : energyRemainder Φ N = fun f ↦ ‖U f‖ ^ 2 :=
    funext fun f ↦ (norm_sq_pathSetPropagator_eq_energyRemainder χ Ψ hΦ N f).symm
  rw [hfun]
  exact (continuous_norm.pow 2).comp hlip.continuous

/-! ### Matrix-Dilation Covariance (Lemma 1.8) and Sobolev Equivalence -/

private lemma convL2_dilateL2 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d)
    (g : FilterFun d) :
    convL2 (dilateL2 A f) g = dilateL2 A (convL2 f (dilateFilter1 A⁻¹ g)) := by
  apply (Lp.fourierTransformₗᵢ (Eucl d) ℂ).injective
  change 𝓕 (convL2 (dilateL2 A f) g) = 𝓕 (dilateL2 A (convL2 f (dilateFilter1 A⁻¹ g)))
  rw [fourier_dilateL2, Lp.ext_iff]
  have hmat : (transposeGL A⁻¹⁻¹ : Matrix (Fin d) (Fin d) ℝ) *
      (transposeGL A⁻¹ : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [inv_inv, coe_transposeGL, coe_transposeGL, ← Matrix.transpose_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.transpose_one]
  filter_upwards [fourier_convL2 (dilateL2 A f) g,
    (fourier_dilateL2 A f) ▸ coeFn_dilateL2 (transposeGL A⁻¹) (𝓕 f),
    coeFn_dilateL2 (transposeGL A⁻¹) (𝓕 (convL2 f (dilateFilter1 A⁻¹ g))),
    ae_comp_glEquiv (transposeGL A⁻¹) (fourier_convL2 f (dilateFilter1 A⁻¹ g))] with ξ h1 h2 h3 h4
  have h1ξ : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ = ξ := by
    rw [← Matrix.toEuclideanCLM_apply]
    simp
  rw [h1, h2, h3, h4, fourier_dilateFilter1, ← toEuclideanLin_mul_apply, hmat, h1ξ, mul_assoc]

private lemma stepPropagator_dilateL2 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (g : FilterFun d) (f : L2Signal d) :
    stepPropagator g (dilateL2 A f) = dilateL2 A (stepPropagator (dilateFilter1 A⁻¹ g) f) := by
  rw [stepPropagator_apply, stepPropagator_apply, convL2_dilateL2, Lp.ext_iff]
  let h := convL2 f (dilateFilter1 A⁻¹ g)
  have hc : 0 ≤ |(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) := by positivity
  filter_upwards [coeFn_modulusL2 (dilateL2 A h), coeFn_dilateL2 A h,
    coeFn_dilateL2 A (modulusL2 h), ae_comp_glEquiv A (coeFn_modulusL2 h)] with x hm1 hd1 hd2 hm2
  rw [hm1, hd1, hd2, hm2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Complex.ofReal_mul]

/-- Matrix-dilation commutation $U[p](D_A^2 f) = D_A^2 (U[D_{A^{-1}}^1 p] f)$ for the unitary
$L^2$-normalized dilation operator. -/
theorem pathPropagator_dilateL2 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (p : ScatPath d)
    (f : L2Signal d) :
    pathPropagator p (dilateL2 A f) =
      dilateL2 A (pathPropagator (p.map (dilateFilter1 A⁻¹)) f) := by
  induction p generalizing f with
  | nil => simp
  | cons g p ih => simp only [List.map_cons, pathPropagator_cons, stepPropagator_dilateL2, ih]

/-- Matrix-dilation commutation $U[p](D_A^1 f) = D_A^1 (U[D_{A^{-1}}^1 p] f)$ for the
$L^1$-normalized dilation operator. -/
theorem pathPropagator_dilateSignal1 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (p : ScatPath d) (f : L2Signal d) :
    pathPropagator p (dilateSignal1 A f) =
      dilateSignal1 A (pathPropagator (p.map (dilateFilter1 A⁻¹)) f) := by
  have hsmul : ∀ (c : ℝ) (_ : 0 ≤ c) (q : ScatPath d) (h : L2Signal d),
      pathPropagator q (((c : ℝ) : ℂ) • h) = ((c : ℝ) : ℂ) • pathPropagator q h := by
    intro c hc q
    induction q with
    | nil => intro h; simp only [pathPropagator_nil]
    | cons g q ih =>
      intro h
      have hmod : modulusL2 (((c : ℝ) : ℂ) • convL2 h g) =
          ((c : ℝ) : ℂ) • modulusL2 (convL2 h g) := by
        rw [Lp.ext_iff]
        filter_upwards [coeFn_modulusL2 (((c : ℝ) : ℂ) • convL2 h g),
          Lp.coeFn_smul ((c : ℝ) : ℂ) (convL2 h g),
          Lp.coeFn_smul ((c : ℝ) : ℂ) (modulusL2 (convL2 h g)),
          coeFn_modulusL2 (convL2 h g)] with x hm1 hs1 hs2 hm2
        rw [hm1, hs1, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hc, Complex.ofReal_mul, hs2, Pi.smul_apply, hm2, smul_eq_mul]
      simp only [pathPropagator_cons, stepPropagator_apply, convL2_smul, hmod, ih]
  rw [dilateSignal1_def, dilateSignal1_def, hsmul _ (by positivity) p (dilateL2 A f),
    pathPropagator_dilateL2]

/-- Matrix-dilation covariance $W_N[\Phi](D_A^2 f) = W_N[D_{A^{-1}}^1 \Phi](f)$ of the depth-$N$
energy remainder for any $A \in \mathrm{GL}_d(\mathbb{R})$ and $\Phi \subseteq L^1 \cap L^2$. -/
theorem energyRemainder_dilateL2 {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    energyRemainder Φ N (dilateL2 A f) = energyRemainder (dilateFilter1 A⁻¹ '' Φ) N f := by
  let f₁ : pathSet Φ N → pathSet (dilateFilter1 A⁻¹ '' Φ) N := fun p ↦
    ⟨p.1.map (dilateFilter1 A⁻¹), mem_pathSet_iff.mpr ⟨by
      rw [List.length_map, (mem_pathSet_iff.mp p.2).1], fun ψ hψ ↦ by
        obtain ⟨φ, hφ, hφeq⟩ := List.mem_map.mp hψ
        exact hφeq ▸ mem_image_of_mem _ ((mem_pathSet_iff.mp p.2).2 φ hφ)⟩⟩
  let f₂ : pathSet (dilateFilter1 A⁻¹ '' Φ) N → pathSet Φ N := fun q ↦
    ⟨q.1.map (dilateFilter1 A), mem_pathSet_iff.mpr ⟨by
      rw [List.length_map, (mem_pathSet_iff.mp q.2).1], fun ψ hψ ↦ by
        obtain ⟨φ, hφ, hφeq⟩ := List.mem_map.mp hψ
        obtain ⟨ψ₀, hψ₀, hψeq⟩ := (mem_pathSet_iff.mp q.2).2 φ hφ
        rw [← hφeq, ← hψeq, ← dilateFilter1_mul, inv_mul_cancel, dilateFilter1_one]
        exact hψ₀⟩⟩
  let e : pathSet Φ N ≃ pathSet (dilateFilter1 A⁻¹ '' Φ) N :=
    ⟨f₁, f₂, fun p ↦ Subtype.ext <| by
        change (p.1.map (dilateFilter1 A⁻¹)).map (dilateFilter1 A) = p.1
        rw [List.map_map]
        have hid : (dilateFilter1 A ∘ dilateFilter1 A⁻¹ : FilterFun d → FilterFun d) = id :=
          funext fun ψ ↦ by simp [← dilateFilter1_mul]
        rw [hid, List.map_id],
      fun q ↦ Subtype.ext <| by
        change (q.1.map (dilateFilter1 A)).map (dilateFilter1 A⁻¹) = q.1
        rw [List.map_map]
        have hid : (dilateFilter1 A⁻¹ ∘ dilateFilter1 A : FilterFun d → FilterFun d) = id :=
          funext fun ψ ↦ by simp [← dilateFilter1_mul]
        rw [hid, List.map_id]⟩
  rw [energyRemainder_def, energyRemainder_def, ← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  change ‖pathPropagator p.1 (dilateL2 A f)‖ ^ 2 =
    ‖pathPropagator (p.1.map (dilateFilter1 A⁻¹)) f‖ ^ 2
  rw [pathPropagator_dilateL2, LinearIsometryEquiv.norm_map]

/-- Equivalence between membership in `sobolevH d s` and Mathlib's canonical tempered-distribution
Bessel-potential predicate `TemperedDistribution.MemSobolev s 2`. -/
theorem mem_sobolevH_iff_memSobolev (d : ℕ) (s : ℝ) (f : L2Signal d) :
    f ∈ sobolevH d s ↔
      TemperedDistribution.MemSobolev s 2 (f : TemperedDistribution (Eucl d) ℂ) := by
  rw [sobolevH_def, mem_fourierWeightedL2_iff,
    TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    Lp.fourier_toTemperedDistribution_eq]
  let w : Eucl d → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw_temp : w.HasTemperateGrowth := by fun_prop
  have hw_cont : Continuous w :=
    Complex.continuous_ofReal.comp <|
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  simp only [sobolevWeight_apply]
  constructor
  · intro hf
    change MemLp (fun ξ : Eucl d ↦ w ξ * (𝓕 f : L2Signal d) ξ) 2 volume at hf
    refine ⟨hf.toLp (fun ξ : Eucl d ↦ w ξ * (𝓕 f : L2Signal d) ξ), ?_⟩
    ext φ
    change (TemperedDistribution.smulLeftCLM ℂ w
      ((𝓕 f : L2Signal d) : TemperedDistribution (Eucl d) ℂ)) φ = _
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw_temp (𝓕 f) φ,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ]
    simp only [smul_eq_mul]
  · rintro ⟨f', hf'⟩
    have hloc : LocallyIntegrable (fun ξ : Eucl d ↦ w ξ • (𝓕 f : L2Signal d) ξ) volume := by
      refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
      obtain ⟨C, hC⟩ := (hK.image hw_cont).isBounded.subset_closedBall (0 : ℂ)
      have hfK : IntegrableOn (⇑(𝓕 f : L2Signal d)) K volume :=
        ((Lp.memLp (𝓕 f)).locallyIntegrable one_le_two).integrableOn_isCompact hK
      refine Integrable.mono' (hfK.norm.const_mul (max C 0))
        (hw_cont.aestronglyMeasurable.smul hfK.aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem hK.measurableSet fun ξ hξ ↦ ?_
      have hwC0 : ‖w ξ‖ ≤ C := by
        simpa [Metric.mem_closedBall] using hC (mem_image_of_mem w hξ)
      have hwC : ‖w ξ‖ ≤ max C 0 := hwC0.trans (le_max_left C 0)
      simpa only [norm_smul] using mul_le_mul_of_nonneg_right hwC (norm_nonneg _)
    have hae : (f' : Eucl d → ℂ) =ᵐ[volume] fun ξ ↦ w ξ * (𝓕 f : L2Signal d) ξ :=
      Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hloc fun φ ↦ by
        have hf'' : (f' : TemperedDistribution (Eucl d) ℂ) φ =
            (TemperedDistribution.smulLeftCLM ℂ w
              ((𝓕 f : L2Signal d) : TemperedDistribution (Eucl d) ℂ)) φ := by
          rw [← hf']
        rw [hf'', Lp.smulLeftCLM_toTemperedDistribution_apply hw_temp (𝓕 f) φ]
        simp only [smul_eq_mul]
    exact (Lp.memLp f').ae_eq hae

end Papers.arxiv_2406_05121
