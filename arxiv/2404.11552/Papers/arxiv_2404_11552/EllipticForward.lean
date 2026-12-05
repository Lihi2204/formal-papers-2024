module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v1), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Semi-Discrete Elliptic Forward State Space, Norms, and Bilinear Form

This module defines the bounded Lipschitz electrode domain $\Omega \subset \mathbb{R} \times E$,
the boundary surface measure $dS$, the Sobolev trace operator $\gamma : H^1(\Omega) \to
L^2(\partial\Omega, dS)$, the Hilbert state space $\mathbb{H} = H^1(\Omega) \oplus \mathbb{R}^L$,
the product norm $\|(v, V)\|_{\mathbb{H}}$ and boundary-coupled energy norm $\|(v, V)\|_*$, the
norm equivalence of Lemma 3.1, the coupled bilinear form $B((u, U), (w, W); a, b)$, and the
boundary flux functional.

## Main declarations

* `Papers.«arxiv-2404.11552».ElectrodeDomain`: bounded Lipschitz open domain equipped with $L$
  pairwise disjoint positive-surface-measure boundary electrodes on $\partial\Omega$.
* `Papers.«arxiv-2404.11552».surfaceMeasure`, `Papers.«arxiv-2404.11552».traceOp`,
  `Papers.«arxiv-2404.11552».StateSpace`, `Papers.«arxiv-2404.11552».hNorm`,
  `Papers.«arxiv-2404.11552».starNormSq`, `Papers.«arxiv-2404.11552».starNorm`: boundary trace,
  Hilbert state space $\mathbb{H}$, product norm, and boundary-coupled energy norm.
* `Papers.«arxiv-2404.11552».lemma_3_2_norm_equiv`: equivalence of $\|\cdot\|_*$ and
  $\|\cdot\|_{\mathbb{H}}$ (Eq. `(3.15)`).
* `Papers.«arxiv-2404.11552».dotBilinForm`, `Papers.«arxiv-2404.11552».fluxFunctional`: continuous
  bilinear form (Eq. `(3.1)`) and applied electrode flux functional (Eq. `(3.2)`).

## Source correspondence

* `interacttfssample.tex`:
  Section 2 (Eqs. `(2.1)`--`(2.4)`), Section 3 (Lemma 3.1, Eqs. `(3.1)`, `(3.2)`, `(3.15)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11552

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

noncomputable section

section DomainAndState

/-- Ambient Euclidean model space $\mathbb{R} \times E$ with the $L^2$ product norm. -/
abbrev Amb (E : Type*) := WithLp 2 (ℝ × E)

/-- A bounded Lipschitz open domain $\Omega \subset \mathbb{R} \times E$ together with $L$
pairwise disjoint measurable boundary electrodes $\{O_l\}_{l=1}^L$ on $\partial\Omega$ having
positive finite $(d-1)$-dimensional Hausdorff surface measure. -/
structure ElectrodeDomain (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (L : ℕ) where
  /-- The open spatial domain $\Omega$. -/
  omega : Opens (Amb E)
  /-- Uniform Lipschitz constant for local boundary charts of $\Omega$. -/
  lipschitzConst : ℝ≥0
  /-- Boundary regularity of $\Omega$ as a Lipschitz domain. -/
  isLipschitzDomainWith : (omega : Set (Amb E)).IsLipschitzDomainWith lipschitzConst
  /-- Boundedness of $\Omega$. -/
  isBounded : Bornology.IsBounded (omega : Set (Amb E))
  /-- The $L$ discrete boundary electrodes $O_l \subseteq \partial\Omega$. -/
  electrodes : Fin L → Set (Amb E)
  /-- Each electrode $O_l$ is Borel measurable. -/
  measurableSet_electrodes : ∀ l : Fin L, MeasurableSet (electrodes l)
  /-- Each electrode $O_l$ lies on the topological boundary $\partial\Omega$. -/
  electrodes_subset_frontier : ∀ l : Fin L, electrodes l ⊆ frontier (omega : Set (Amb E))
  /-- The boundary electrodes are pairwise disjoint. -/
  pairwise_disjoint_electrodes : Pairwise fun i j ↦ Disjoint (electrodes i) (electrodes j)
  /-- Each electrode has strictly positive surface measure. -/
  surfaceMeasure_electrodes_pos :
    ∀ l : Fin L, 0 < (μHE[Module.finrank ℝ E] : Measure (Amb E)) (electrodes l)
  /-- Each electrode has finite surface measure. -/
  surfaceMeasure_electrodes_ne_top :
    ∀ l : Fin L, (μHE[Module.finrank ℝ E] : Measure (Amb E)) (electrodes l) ≠ ∞

end DomainAndState

section SurfaceAndState

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The $(d-1)$-dimensional Hausdorff surface measure restricted to $\partial\Omega$. -/
@[expose]
def surfaceMeasure {L : ℕ} (D : ElectrodeDomain E L) : Measure (Amb E) :=
  (μHE[Module.finrank ℝ E] : Measure (Amb E)).restrict (frontier (D.omega : Set (Amb E)))

/-- Unfolding equation for `surfaceMeasure`. -/
theorem surfaceMeasure_def {L : ℕ} (D : ElectrodeDomain E L) :
    surfaceMeasure D =
      (μHE[Module.finrank ℝ E] : Measure (Amb E)).restrict (frontier (D.omega : Set (Amb E))) := by
  rfl

/-- Surface measure of an electrode $O_l \subseteq \partial\Omega$ coincides with its ambient
$(d-1)$-dimensional Hausdorff measure. -/
@[simp]
theorem surfaceMeasure_electrodes {L : ℕ} (D : ElectrodeDomain E L) (l : Fin L) :
    surfaceMeasure D (D.electrodes l) =
      (μHE[Module.finrank ℝ E] : Measure (Amb E)) (D.electrodes l) := by
  rw [surfaceMeasure_def, Measure.restrict_apply (D.measurableSet_electrodes l),
    inter_eq_left.mpr (D.electrodes_subset_frontier l)]

/-- Real surface measure $|O_l| > 0$ of each electrode. -/
theorem surfaceMeasureReal_electrodes_pos {L : ℕ} (D : ElectrodeDomain E L) (l : Fin L) :
    0 < (surfaceMeasure D).real (D.electrodes l) := by
  rw [Measure.real, surfaceMeasure_electrodes]
  exact ENNReal.toReal_pos (D.surfaceMeasure_electrodes_pos l).ne'
    (D.surfaceMeasure_electrodes_ne_top l)

/-- Surface measure of each electrode is finite. -/
theorem surfaceMeasure_electrodes_ne_top {L : ℕ} (D : ElectrodeDomain E L) (l : Fin L) :
    surfaceMeasure D (D.electrodes l) ≠ ∞ := by
  rw [surfaceMeasure_electrodes]
  exact D.surfaceMeasure_electrodes_ne_top l

/-- The Sobolev boundary trace operator $\gamma : H^1(\Omega) \to_L L^2(\partial\Omega, dS)$. -/
def traceOp {L : ℕ} (D : ElectrodeDomain E L) :
    W1p volume D.omega 2 →L[ℝ] Lp ℝ 2 (surfaceMeasure D) :=
  W1p.frontierTrace (p := 2) (by norm_num) D.isLipschitzDomainWith D.isBounded

/-- Unfolding equation for `traceOp`. -/
theorem traceOp_def {L : ℕ} (D : ElectrodeDomain E L) :
    traceOp D = W1p.frontierTrace (p := 2) (by norm_num) D.isLipschitzDomainWith D.isBounded := by
  rfl

/-- The Hilbert state space $\mathbb{H} = H^1(\Omega) \oplus \mathbb{R}^L$ with $L^2$ product
inner product. -/
abbrev StateSpace {L : ℕ} (D : ElectrodeDomain E L) :=
  WithLp 2 (W1p volume D.omega 2 × EuclideanSpace ℝ (Fin L))

/-- Product norm $\|(v, V)\|_{\mathbb{H}} = \|v\|_{H^1(\Omega)} + \|V\|_{\ell^2}$ on
$\mathbb{H}$. -/
def hNorm {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) : ℝ :=
  ‖w.ofLp.1‖ + ‖w.ofLp.2‖

/-- Unfolding equation for `hNorm`. -/
theorem hNorm_def {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    hNorm D w = ‖w.ofLp.1‖ + ‖w.ofLp.2‖ := by rfl

/-- Squared boundary-coupled energy norm
$\|(u, U)\|_*^2 = \|u\|_{H^1(\Omega)}^2 + \sum_{l=1}^L \int_{O_l} (\gamma u - U_l)^2 \, dS$. -/
def starNormSq {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) : ℝ :=
  ‖w.ofLp.1‖ ^ 2 +
    ∑ l : Fin L,
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D

/-- Unfolding equation for `starNormSq`. -/
theorem starNormSq_def {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    starNormSq D w =
      ‖w.ofLp.1‖ ^ 2 +
        ∑ l : Fin L,
          ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D := by
  rfl

/-- Boundary-coupled energy norm $\|(u, U)\|_* = \sqrt{\|(u, U)\|_*^2}$. -/
def starNorm {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) : ℝ :=
  √(starNormSq D w)

/-- Unfolding equation for `starNorm`. -/
theorem starNorm_def {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    starNorm D w = √(starNormSq D w) := by rfl

/-- Nonnegativity of `starNormSq`. -/
theorem starNormSq_nonneg {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    0 ≤ starNormSq D w := by
  rw [starNormSq_def]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Squaring `starNorm` recovers `starNormSq`. -/
@[simp]
theorem sq_starNorm {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    starNorm D w ^ 2 = starNormSq D w :=
  Real.sq_sqrt (starNormSq_nonneg D w)

/-- Nonnegativity of `starNorm`. -/
theorem starNorm_nonneg {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    0 ≤ starNorm D w :=
  Real.sqrt_nonneg _

/-- Relation between the Hilbert norm on `StateSpace` and `hNorm`. -/
theorem norm_le_hNorm {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    ‖w‖ ≤ hNorm D w := by
  rw [hNorm_def]
  exact WithLp.prod_norm_le_norm_fst_add_norm_snd w

/-- Upper bound of `hNorm` by $\sqrt{2}$ times the Hilbert norm on `StateSpace`. -/
theorem hNorm_le_sqrt_two_mul_norm {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    hNorm D w ≤ √2 * ‖w‖ := by
  rw [hNorm_def]
  have hsq : ‖w‖ ^ 2 = ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 := by
    simpa [WithLp.ofLp_fst, WithLp.ofLp_snd] using WithLp.prod_norm_sq_eq_of_L2 w
  have h1 : (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 ≤ (√2 * ‖w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, hsq]
    nlinarith [sq_nonneg (‖w.ofLp.1‖ - ‖w.ofLp.2‖)]
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h2

end SurfaceAndState

section PrivateNormHelpers

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma lp_norm_sq_eq_integral {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact real_inner_self_eq_norm_sq (f x)

private lemma lp_integral_mul_norm_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f g : Lp F 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (Lp.memLp f).norm (Lp.memLp g).norm
  have hrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    ← lp_norm_sq_eq_integral f, ← lp_norm_sq_eq_integral g,
    Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg g)] at hrt
  exact hrt

private lemma norm_snd_le_norm {L : ℕ} (D : ElectrodeDomain E L) (z : StateSpace D) :
    ‖z.ofLp.2‖ ≤ ‖z‖ := by
  have hsq : ‖z.ofLp.2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have h : ‖z‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 := by
      simpa [WithLp.ofLp_fst, WithLp.ofLp_snd] using WithLp.prod_norm_sq_eq_of_L2 z
    linarith [sq_nonneg ‖z.ofLp.1‖]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt

private lemma integrableOn_sq_trace_sub {L : ℕ} (D : ElectrodeDomain E L)
    (u : W1p volume D.omega 2) (c : ℝ) (l : Fin L) :
    IntegrableOn (fun x ↦ (traceOp D u x - c) ^ 2) (D.electrodes l) (surfaceMeasure D) := by
  have ht2 : IntegrableOn (fun x ↦ (traceOp D u x) ^ 2) (D.electrodes l) (surfaceMeasure D) := by
    have h := (Lp.memLp (traceOp D u)).integrable_norm_pow (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs] using h.integrableOn
  have hc2 : IntegrableOn (fun _ : Amb E ↦ c ^ 2) (D.electrodes l) (surfaceMeasure D) :=
    integrableOn_const (hs := surfaceMeasure_electrodes_ne_top D l)
  have ht1 : IntegrableOn (fun x ↦ traceOp D u x) (D.electrodes l) (surfaceMeasure D) := by
    have hfin : Fact (surfaceMeasure D (D.electrodes l) < ∞) :=
      ⟨(surfaceMeasure_electrodes_ne_top D l).lt_top⟩
    have hm : MemLp (traceOp D u) 1 ((surfaceMeasure D).restrict (D.electrodes l)) :=
      ((Lp.memLp (traceOp D u)).restrict (D.electrodes l)).mono_exponent one_le_two
    exact hm.integrable le_rfl
  have h_eq : (fun x ↦ (traceOp D u x - c) ^ 2) =
      fun x ↦ (traceOp D u x) ^ 2 + c ^ 2 - (2 * c) * traceOp D u x := by
    ext x; ring
  rw [h_eq]
  exact (ht2.add hc2).sub (ht1.const_mul (2 * c))

private lemma setIntegral_sq_trace_le {L : ℕ} (D : ElectrodeDomain E L)
    (u : W1p volume D.omega 2) (l : Fin L) :
    ∫ x in D.electrodes l, (traceOp D u x) ^ 2 ∂surfaceMeasure D ≤ ‖traceOp D‖ ^ 2 * ‖u‖ ^ 2 := by
  have hint : Integrable (fun x ↦ (traceOp D u x) ^ 2) (surfaceMeasure D) := by
    have h := (Lp.memLp (traceOp D u)).integrable_norm_pow (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  calc ∫ x in D.electrodes l, (traceOp D u x) ^ 2 ∂surfaceMeasure D
      ≤ ∫ x, (traceOp D u x) ^ 2 ∂surfaceMeasure D :=
        setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
    _ = ‖traceOp D u‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, sq_abs]
    _ ≤ (‖traceOp D‖ * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((traceOp D).le_opNorm u) 2
    _ = ‖traceOp D‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _

private lemma setIntegral_sq_trace_sub_le {L : ℕ} (D : ElectrodeDomain E L)
    (w : StateSpace D) (l : Fin L) :
    ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D ≤
      2 * ‖traceOp D‖ ^ 2 * ‖w.ofLp.1‖ ^ 2 +
        2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 := by
  have h1 : IntegrableOn (fun x ↦ (traceOp D w.ofLp.1 x) ^ 2) (D.electrodes l)
      (surfaceMeasure D) := by
    have h := (Lp.memLp (traceOp D w.ofLp.1)).integrable_norm_pow (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs] using h.integrableOn
  have h2 : IntegrableOn (fun _ : Amb E ↦ w.ofLp.2 l ^ 2) (D.electrodes l) (surfaceMeasure D) :=
    integrableOn_const (hs := surfaceMeasure_electrodes_ne_top D l)
  calc ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D
      ≤ ∫ x in D.electrodes l,
            (2 * (traceOp D w.ofLp.1 x) ^ 2 + 2 * w.ofLp.2 l ^ 2) ∂surfaceMeasure D := by
        refine setIntegral_mono_on (integrableOn_sq_trace_sub D w.ofLp.1 (w.ofLp.2 l) l)
          ((h1.const_mul 2).add (h2.const_mul 2)) (D.measurableSet_electrodes l) fun x _ ↦ ?_
        nlinarith [sq_nonneg (traceOp D w.ofLp.1 x + w.ofLp.2 l)]
    _ = 2 * ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x) ^ 2 ∂surfaceMeasure D +
          2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 := by
        rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
    _ ≤ 2 * ‖traceOp D‖ ^ 2 * ‖w.ofLp.1‖ ^ 2 +
          2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 := by
        linarith [setIntegral_sq_trace_le D w.ofLp.1 l]

private lemma sq_coord_le_starNormSq {L : ℕ} (D : ElectrodeDomain E L)
    (w : StateSpace D) (l : Fin L) :
    (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 ≤
      (2 + 2 * ‖traceOp D‖ ^ 2) * starNormSq D w := by
  have h1 : IntegrableOn (fun x ↦ (traceOp D w.ofLp.1 x) ^ 2) (D.electrodes l)
      (surfaceMeasure D) := by
    have h := (Lp.memLp (traceOp D w.ofLp.1)).integrable_norm_pow (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs] using h.integrableOn
  have h2 := integrableOn_sq_trace_sub D w.ofLp.1 (w.ofLp.2 l) l
  have h_elem : (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 ≤
      2 * ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D +
        2 * ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x) ^ 2 ∂surfaceMeasure D := by
    calc (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2
        = ∫ _ in D.electrodes l, w.ofLp.2 l ^ 2 ∂surfaceMeasure D := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in D.electrodes l,
            (2 * (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 + 2 * (traceOp D w.ofLp.1 x) ^ 2)
            ∂surfaceMeasure D := by
          refine setIntegral_mono_on
            (integrableOn_const (hs := surfaceMeasure_electrodes_ne_top D l))
            ((h2.const_mul 2).add (h1.const_mul 2)) (D.measurableSet_electrodes l) fun x _ ↦ ?_
          nlinarith [sq_nonneg (2 * traceOp D w.ofLp.1 x - w.ofLp.2 l)]
      _ = 2 * ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D +
            2 * ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x) ^ 2 ∂surfaceMeasure D := by
          rw [integral_add (h2.const_mul 2) (h1.const_mul 2), integral_const_mul,
            integral_const_mul]
  have hsum_le : ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D ≤
      starNormSq D w := by
    rw [starNormSq_def]
    have hsingle := Finset.single_le_sum
      (f := fun i : Fin L ↦
        ∫ x in D.electrodes i, (traceOp D w.ofLp.1 x - w.ofLp.2 i) ^ 2 ∂surfaceMeasure D)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ l)
    linarith [sq_nonneg ‖w.ofLp.1‖]
  have hu_le : ‖w.ofLp.1‖ ^ 2 ≤ starNormSq D w := by
    rw [starNormSq_def]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun i : Fin L ↦
        ∫ x in D.electrodes i, (traceOp D w.ofLp.1 x - w.ofLp.2 i) ^ 2 ∂surfaceMeasure D)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  have htr_le := (setIntegral_sq_trace_le D w.ofLp.1 l).trans
    (mul_le_mul_of_nonneg_left hu_le (sq_nonneg _))
  nlinarith

private lemma dotBilin_terms_integrable {L : ℕ} (D : ElectrodeDomain E L)
    {a b : Amb E → ℝ} {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (w z : StateSpace D) :
    Integrable (fun x ↦ a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ)
        (volume.restrict D.omega) ∧
      Integrable (fun x ↦ b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x))
        (volume.restrict D.omega) ∧
      ∀ l : Fin L, IntegrableOn
        (fun x ↦ (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (traceOp D z.ofLp.1 x - z.ofLp.2 l))
        (D.electrodes l) (surfaceMeasure D) := by
  let M' := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hg_int : Integrable (fun x ↦ ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ)
      (volume.restrict D.omega) :=
    (Lp.memLp (W1p.gradient w.ofLp.1)).integrable_inner (Lp.memLp (W1p.gradient z.ofLp.1))
  have hv_int : Integrable (fun x ↦ W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)
      (volume.restrict D.omega) :=
    (Lp.memLp (W1p.value w.ofLp.1)).integrable_mul (Lp.memLp (W1p.value z.ofLp.1))
  refine ⟨?_, ?_, fun l ↦ ?_⟩
  · refine (hg_int.norm.const_mul M').mono' (ha_meas.mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ha_ub] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hx.trans (le_max_left M 0)) le_rfl (abs_nonneg _) hM'_nn
  · refine (hv_int.norm.const_mul M').mono' (hb_meas.mul hv_int.aestronglyMeasurable) ?_
    filter_upwards [hb_ub] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hx.trans (le_max_left M 0)) le_rfl (abs_nonneg _) hM'_nn
  · have hw2 := integrableOn_sq_trace_sub D w.ofLp.1 (w.ofLp.2 l) l
    have hz2 := integrableOn_sq_trace_sub D z.ofLp.1 (z.ofLp.2 l) l
    have hm1 : AEStronglyMeasurable (fun x ↦ traceOp D w.ofLp.1 x - w.ofLp.2 l)
        ((surfaceMeasure D).restrict (D.electrodes l)) :=
      ((Lp.aestronglyMeasurable (traceOp D w.ofLp.1)).restrict).sub aestronglyMeasurable_const
    have hm2 : AEStronglyMeasurable (fun x ↦ traceOp D z.ofLp.1 x - z.ofLp.2 l)
        ((surfaceMeasure D).restrict (D.electrodes l)) :=
      ((Lp.aestronglyMeasurable (traceOp D z.ofLp.1)).restrict).sub aestronglyMeasurable_const
    exact ((memLp_two_iff_integrable_sq hm1).mpr hw2).integrable_mul
      ((memLp_two_iff_integrable_sq hm2).mpr hz2)

private lemma abs_dotBilin_raw_le_starNorm {L : ℕ} (D : ElectrodeDomain E L)
    {a b : Amb E → ℝ} {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (w z : StateSpace D) :
    |(∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ) +
      (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)) +
      ∑ l : Fin L, (1 / 2 : ℝ) *
        ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
          (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D| ≤
      max M 1 * starNorm D w * starNorm D z := by
  let M₁ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨ha_int, hb_int, _⟩ := dotBilin_terms_integrable D ha_meas hb_meas ha_ub hb_ub w z
  have hg_cs : |∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ| ≤
      M₁ * ‖W1p.gradient w.ofLp.1‖ * ‖W1p.gradient z.ofLp.1‖ := by
    have h1 : |∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ| ≤
        ∫ x in D.omega, M₁ * (‖W1p.gradient w.ofLp.1 x‖ * ‖W1p.gradient z.ofLp.1 x‖) := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae ha_int.abs
        (((Lp.memLp (W1p.gradient w.ofLp.1)).norm.integrable_mul
          (Lp.memLp (W1p.gradient z.ofLp.1)).norm).const_mul M₁) ?_)
      filter_upwards [ha_ub] with x hx
      rw [abs_mul]
      exact mul_le_mul (hx.trans (le_max_left M 1)) (abs_real_inner_le_norm _ _)
        (abs_nonneg _) hM₁_pos.le
    have h2 := lp_integral_mul_norm_le (W1p.gradient w.ofLp.1) (W1p.gradient z.ofLp.1)
    rw [integral_const_mul] at h1
    nlinarith [norm_nonneg (W1p.gradient w.ofLp.1), norm_nonneg (W1p.gradient z.ofLp.1)]
  have hv_cs : |∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)| ≤
      M₁ * ‖W1p.value w.ofLp.1‖ * ‖W1p.value z.ofLp.1‖ := by
    have h1 : |∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)| ≤
        ∫ x in D.omega, M₁ * (‖W1p.value w.ofLp.1 x‖ * ‖W1p.value z.ofLp.1 x‖) := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hb_int.abs
        (((Lp.memLp (W1p.value w.ofLp.1)).norm.integrable_mul
          (Lp.memLp (W1p.value z.ofLp.1)).norm).const_mul M₁) ?_)
      filter_upwards [hb_ub] with x hx
      rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hx.trans (le_max_left M 1)) le_rfl
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM₁_pos.le
    have h2 := lp_integral_mul_norm_le (W1p.value w.ofLp.1) (W1p.value z.ofLp.1)
    rw [integral_const_mul] at h1
    nlinarith [norm_nonneg (W1p.value w.ofLp.1), norm_nonneg (W1p.value z.ofLp.1)]
  let x₁ := ‖W1p.gradient w.ofLp.1‖
  let x₂ := ‖W1p.value w.ofLp.1‖
  let x₃ := √(∑ l : Fin L,
    ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D)
  let y₁ := ‖W1p.gradient z.ofLp.1‖
  let y₂ := ‖W1p.value z.ofLp.1‖
  let y₃ := √(∑ l : Fin L,
    ∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D)
  have hbnd_cs : |∑ l : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D| ≤ M₁ * x₃ * y₃ := by
    have hterm : ∀ l : Fin L,
        |(1 / 2 : ℝ) * ∫ x in D.electrodes l,
          (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
            (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D| ≤
          M₁ * (√(∫ x in D.electrodes l,
              (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D) *
            √(∫ x in D.electrodes l,
              (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D)) := by
      intro l
      have hw2 := integrableOn_sq_trace_sub D w.ofLp.1 (w.ofLp.2 l) l
      have hz2 := integrableOn_sq_trace_sub D z.ofLp.1 (z.ofLp.2 l) l
      have hm1 : AEStronglyMeasurable (fun x ↦ traceOp D w.ofLp.1 x - w.ofLp.2 l)
          ((surfaceMeasure D).restrict (D.electrodes l)) :=
        ((Lp.aestronglyMeasurable (traceOp D w.ofLp.1)).restrict).sub aestronglyMeasurable_const
      have hm2 : AEStronglyMeasurable (fun x ↦ traceOp D z.ofLp.1 x - z.ofLp.2 l)
          ((surfaceMeasure D).restrict (D.electrodes l)) :=
        ((Lp.aestronglyMeasurable (traceOp D z.ofLp.1)).restrict).sub aestronglyMeasurable_const
      have hcs := Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        ((memLp_two_iff_integrable_sq hm1).mpr hw2) ((memLp_two_iff_integrable_sq hm2).mpr hz2))
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      have hM₁_ge : (1 / 2 : ℝ) ≤ M₁ := le_trans (by norm_num) (le_max_right M 1)
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
        (mul_le_mul_of_nonneg_right hM₁_ge
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hfin_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun l ↦ √(∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D))
      (fun l ↦ √(∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D))
    simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hfin_cs
    have hrt := Real.sqrt_le_sqrt hfin_cs
    have hsum_nn : 0 ≤ ∑ l : Fin L,
        √(∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D) *
          √(∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_sq hsum_nn,
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at hrt
    calc |∑ l : Fin L, (1 / 2 : ℝ) *
            ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D|
        ≤ ∑ l : Fin L, |(1 / 2 : ℝ) *
            ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin L, M₁ *
            (√(∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D) *
              √(∫ x in D.electrodes l,
                (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D)) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = M₁ * ∑ l : Fin L,
            √(∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D) *
              √(∫ x in D.electrodes l,
                (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D) := by
          rw [← Finset.mul_sum]
      _ ≤ M₁ * (x₃ * y₃) := mul_le_mul_of_nonneg_left hrt hM₁_pos.le
      _ = M₁ * x₃ * y₃ := by ring
  have hx_sq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = starNorm D w ^ 2 := by
    rw [sq_starNorm, starNormSq_def]
    have hw_h1 : ‖w.ofLp.1‖ ^ 2 = x₂ ^ 2 + x₁ ^ 2 := by
      dsimp [x₁, x₂]
      simpa [W1p.value_coe, W1p.gradient_coe] using
        Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
          (w.ofLp.1 : Sobolev1JetLp volume D.omega 2)
    have hx3_sq : x₃ ^ 2 = ∑ l : Fin L,
        ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hy_sq : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = starNorm D z ^ 2 := by
    rw [sq_starNorm, starNormSq_def]
    have hz_h1 : ‖z.ofLp.1‖ ^ 2 = y₂ ^ 2 + y₁ ^ 2 := by
      dsimp [y₁, y₂]
      simpa [W1p.value_coe, W1p.gradient_coe] using
        Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
          (z.ofLp.1 : Sobolev1JetLp volume D.omega 2)
    have hy3_sq : y₃ ^ 2 = ∑ l : Fin L,
        ∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have h_cs3 : (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) ^ 2 ≤ (starNorm D w * starNorm D z) ^ 2 := by
    rw [mul_pow, ← hx_sq, ← hy_sq]
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁), sq_nonneg (x₁ * y₃ - x₃ * y₁),
      sq_nonneg (x₂ * y₃ - x₃ * y₂)]
  have h_cs3' : x₁ * y₁ + x₂ * y₂ + x₃ * y₃ ≤ starNorm D w * starNorm D z := by
    have hrt := Real.sqrt_le_sqrt h_cs3
    have hnn1 : 0 ≤ x₁ * y₁ + x₂ * y₂ + x₃ * y₃ := by positivity
    have hnn2 : 0 ≤ starNorm D w * starNorm D z :=
      mul_nonneg (starNorm_nonneg D w) (starNorm_nonneg D z)
    rwa [Real.sqrt_sq hnn1, Real.sqrt_sq hnn2] at hrt
  let A₁ := ∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ
  let A₂ := ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)
  let A₃ := ∑ l : Fin L, (1 / 2 : ℝ) *
    ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
      (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D
  have h_tri : |A₁ + A₂ + A₃| ≤ |A₁| + |A₂| + |A₃| :=
    (abs_add_le (A₁ + A₂) A₃).trans (add_le_add (abs_add_le A₁ A₂) le_rfl)
  have h_sum_le : |A₁| + |A₂| + |A₃| ≤ M₁ * x₁ * y₁ + M₁ * x₂ * y₂ + M₁ * x₃ * y₃ :=
    add_le_add_three hg_cs hv_cs hbnd_cs
  have h_prod_le : M₁ * x₁ * y₁ + M₁ * x₂ * y₂ + M₁ * x₃ * y₃ ≤
      max M 1 * starNorm D w * starNorm D z := by
    calc M₁ * x₁ * y₁ + M₁ * x₂ * y₂ + M₁ * x₃ * y₃
        = M₁ * (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) := by ring
      _ ≤ M₁ * (starNorm D w * starNorm D z) := mul_le_mul_of_nonneg_left h_cs3' hM₁_pos.le
      _ = max M 1 * starNorm D w * starNorm D z := by dsimp [M₁]; ring
  exact h_tri.trans (h_sum_le.trans h_prod_le)

end PrivateNormHelpers

section NormEquivAndBilinear

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Lemma 3.1 (norm equivalence, Eq. (3.15))**: there exist strictly positive constants $c, C > 0$
independent of $(u, U) \in \mathbb{H}$ such that
$c \|(u, U)\|_* \le \|(u, U)\|_{\mathbb{H}} \le C \|(u, U)\|_*$. -/
theorem lemma_3_2_norm_equiv {L : ℕ} (D : ElectrodeDomain E L) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w : StateSpace D,
      c * starNorm D w ≤ hNorm D w ∧ hNorm D w ≤ C * starNorm D w := by
  let S_max : ℝ := ∑ l : Fin L, (surfaceMeasure D).real (D.electrodes l)
  let C₁ : ℝ := √(1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max) + 1
  let K_inv : ℝ := ∑ l : Fin L,
    ((2 + 2 * ‖traceOp D‖ ^ 2) / (surfaceMeasure D).real (D.electrodes l))
  let C₂ : ℝ := √(2 * (1 + K_inv)) + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₁⁻¹, C₂, inv_pos.mpr hC₁, hC₂, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hC₁, mul_comm]
    have hsq_le : starNormSq D w ≤ C₁ ^ 2 * hNorm D w ^ 2 := by
      rw [starNormSq_def]
      have hsum : ∑ l : Fin L,
          ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D ≤
          (2 * (L : ℝ) * ‖traceOp D‖ ^ 2) * ‖w.ofLp.1‖ ^ 2 + (2 * S_max) * ‖w.ofLp.2‖ ^ 2 := by
        calc ∑ l : Fin L,
              ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D
            ≤ ∑ l : Fin L, (2 * ‖traceOp D‖ ^ 2 * ‖w.ofLp.1‖ ^ 2 +
                2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2) :=
              Finset.sum_le_sum fun l _ ↦ setIntegral_sq_trace_sub_le D w l
          _ = (2 * (L : ℝ) * ‖traceOp D‖ ^ 2) * ‖w.ofLp.1‖ ^ 2 +
                ∑ l : Fin L, 2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              ring
          _ ≤ (2 * (L : ℝ) * ‖traceOp D‖ ^ 2) * ‖w.ofLp.1‖ ^ 2 + (2 * S_max) * ‖w.ofLp.2‖ ^ 2 := by
              have h2sum : ∑ l : Fin L,
                  2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 ≤
                  (2 * S_max) * ‖w.ofLp.2‖ ^ 2 := by
                have h_rhs : (2 * S_max) * ‖w.ofLp.2‖ ^ 2 =
                    ∑ l : Fin L, 2 * (surfaceMeasure D).real (D.electrodes l) * ‖w.ofLp.2‖ ^ 2 := by
                  dsimp [S_max]; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun _ _ ↦ by ring
                rw [h_rhs]
                refine Finset.sum_le_sum fun l _ ↦ ?_
                have hl_le : w.ofLp.2 l ^ 2 ≤ ‖w.ofLp.2‖ ^ 2 := by
                  have h := PiLp.norm_apply_le (p := 2) w.ofLp.2 l
                  rw [Real.norm_eq_abs] at h
                  nlinarith [abs_nonneg (w.ofLp.2 l), sq_abs (w.ofLp.2 l)]
                exact mul_le_mul_of_nonneg_left hl_le (by positivity)
              linarith
      have hA_le : 1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max ≤ C₁ ^ 2 := by
        dsimp [C₁]
        have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max)
        nlinarith [Real.sqrt_nonneg (1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max)]
      have hw1_le : ‖w.ofLp.1‖ ^ 2 ≤ (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 := by
        nlinarith [norm_nonneg w.ofLp.1, norm_nonneg w.ofLp.2]
      have hw2_le : ‖w.ofLp.2‖ ^ 2 ≤ (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 := by
        nlinarith [norm_nonneg w.ofLp.1, norm_nonneg w.ofLp.2]
      rw [hNorm_def]
      calc ‖w.ofLp.1‖ ^ 2 +
            ∑ l : Fin L,
              ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D
          ≤ ‖w.ofLp.1‖ ^ 2 +
              ((2 * (L : ℝ) * ‖traceOp D‖ ^ 2) * ‖w.ofLp.1‖ ^ 2 + (2 * S_max) * ‖w.ofLp.2‖ ^ 2) :=
            add_le_add le_rfl hsum
        _ ≤ (1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max) * (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 by positivity,
              show (0 : ℝ) ≤ 2 * S_max by positivity]
        _ ≤ C₁ ^ 2 * (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 :=
            mul_le_mul_of_nonneg_right hA_le (sq_nonneg _)
    have hsq_rt : starNorm D w ≤ C₁ * hNorm D w := by
      have h := Real.sqrt_le_sqrt hsq_le
      rw [← starNorm_def, Real.sqrt_mul (sq_nonneg C₁), Real.sqrt_sq hC₁.le,
        Real.sqrt_sq (by rw [hNorm_def]; positivity)] at h
      exact h
    rwa [mul_comm C₁] at hsq_rt
  · have hV_sq : ‖w.ofLp.2‖ ^ 2 ≤ K_inv * starNormSq D w := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      calc ∑ l : Fin L, w.ofLp.2 l ^ 2
          ≤ ∑ l : Fin L,
              ((2 + 2 * ‖traceOp D‖ ^ 2) / (surfaceMeasure D).real (D.electrodes l)) *
                starNormSq D w := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hpos := surfaceMeasureReal_electrodes_pos D l
            rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm (w.ofLp.2 l ^ 2)]
            exact sq_coord_le_starNormSq D w l
        _ = K_inv * starNormSq D w := by
            dsimp [K_inv]; rw [Finset.sum_mul]
    have hu_sq : ‖w.ofLp.1‖ ^ 2 ≤ starNormSq D w := by
      rw [starNormSq_def]
      linarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun i : Fin L ↦
          ∫ x in D.electrodes i, (traceOp D w.ofLp.1 x - w.ofLp.2 i) ^ 2 ∂surfaceMeasure D)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    have h_hnorm_sq : hNorm D w ^ 2 ≤ C₂ ^ 2 * starNormSq D w := by
      rw [hNorm_def]
      have h2 : 2 * (1 + K_inv) ≤ C₂ ^ 2 := by
        dsimp [C₂]
        have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + K_inv))
        nlinarith [Real.sqrt_nonneg (2 * (1 + K_inv))]
      nlinarith [sq_nonneg (‖w.ofLp.1‖ - ‖w.ofLp.2‖), starNormSq_nonneg D w]
    have h := Real.sqrt_le_sqrt h_hnorm_sq
    rw [Real.sqrt_sq (by rw [hNorm_def]; positivity),
      Real.sqrt_mul (sq_nonneg C₂), Real.sqrt_sq hC₂.le, ← starNorm_def] at h
    exact h

private def dotBilinRaw {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ)
    (w z : StateSpace D) : ℝ :=
  (∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ) +
    (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)) +
    ∑ l : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D

attribute [irreducible] dotBilinRaw

private lemma dotBilin_add_right {L : ℕ} (D : ElectrodeDomain E L) {a b : Amb E → ℝ} {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (w z₁ z₂ : StateSpace D) :
    dotBilinRaw D a b w (z₁ + z₂) = dotBilinRaw D a b w z₁ + dotBilinRaw D a b w z₂ := by
  obtain ⟨ha₁, hb₁, hl₁⟩ := dotBilin_terms_integrable D ha_meas hb_meas ha_ub hb_ub w z₁
  obtain ⟨ha₂, hb₂, hl₂⟩ := dotBilin_terms_integrable D ha_meas hb_meas ha_ub hb_ub w z₂
  have hgrad :
      (fun x ↦ a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient (z₁ + z₂).ofLp.1 x⟫_ℝ) =ᵐ[
        volume.restrict D.omega]
      fun x ↦ a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z₁.ofLp.1 x⟫_ℝ +
        a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z₂.ofLp.1 x⟫_ℝ := by
    have hm : ⇑(W1p.gradient (z₁.ofLp.1 + z₂.ofLp.1)) =ᵐ[volume.restrict D.omega]
        fun x ↦ W1p.gradient z₁.ofLp.1 x + W1p.gradient z₂.ofLp.1 x := by
      rw [W1p.gradient_add]
      exact Lp.coeFn_add (W1p.gradient z₁.ofLp.1) (W1p.gradient z₂.ofLp.1)
    filter_upwards [hm] with x hx
    change a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient (z₁.ofLp.1 + z₂.ofLp.1) x⟫_ℝ = _
    rw [hx, inner_add_right, mul_add]
  have hval :
      (fun x ↦ b x * (W1p.value w.ofLp.1 x * W1p.value (z₁ + z₂).ofLp.1 x)) =ᵐ[
        volume.restrict D.omega]
      fun x ↦ b x * (W1p.value w.ofLp.1 x * W1p.value z₁.ofLp.1 x) +
        b x * (W1p.value w.ofLp.1 x * W1p.value z₂.ofLp.1 x) := by
    filter_upwards [W1p.value_add_ae z₁.ofLp.1 z₂.ofLp.1] with x hx
    change b x * (W1p.value w.ofLp.1 x * W1p.value (z₁.ofLp.1 + z₂.ofLp.1) x) = _
    rw [hx, Pi.add_apply]; ring
  have htr : ∀ l : Fin L,
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D (z₁ + z₂).ofLp.1 x - (z₁ + z₂).ofLp.2 l) ∂surfaceMeasure D =
      (∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D z₁.ofLp.1 x - z₁.ofLp.2 l) ∂surfaceMeasure D) +
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D z₂.ofLp.1 x - z₂.ofLp.2 l) ∂surfaceMeasure D := by
    intro l
    have hm : ⇑(traceOp D (z₁.ofLp.1 + z₂.ofLp.1)) =ᵐ[surfaceMeasure D]
        fun x ↦ traceOp D z₁.ofLp.1 x + traceOp D z₂.ofLp.1 x := by
      rw [map_add]
      exact Lp.coeFn_add (traceOp D z₁.ofLp.1) (traceOp D z₂.ofLp.1)
    have hae : (fun x ↦ (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D (z₁ + z₂).ofLp.1 x - (z₁ + z₂).ofLp.2 l)) =ᵐ[
          (surfaceMeasure D).restrict (D.electrodes l)]
        fun x ↦ (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
          (traceOp D z₁.ofLp.1 x - z₁.ofLp.2 l) +
          (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
          (traceOp D z₂.ofLp.1 x - z₂.ofLp.2 l) := by
      filter_upwards [ae_restrict_of_ae hm] with x hx
      calc (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D (z₁ + z₂).ofLp.1 x - (z₁ + z₂).ofLp.2 l)
          = (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D (z₁.ofLp.1 + z₂.ofLp.1) x - (z₁.ofLp.2 l + z₂.ofLp.2 l)) := rfl
        _ = (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              ((traceOp D z₁.ofLp.1 x + traceOp D z₂.ofLp.1 x) -
                (z₁.ofLp.2 l + z₂.ofLp.2 l)) := by rw [hx]
        _ = (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (traceOp D z₁.ofLp.1 x - z₁.ofLp.2 l) +
              (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (traceOp D z₂.ofLp.1 x - z₂.ofLp.2 l) := by
            ring
    exact (integral_congr_ae hae).trans (integral_add (hl₁ l) (hl₂ l))
  have h_i1 : ∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient (z₁ + z₂).ofLp.1 x⟫_ℝ =
      (∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z₁.ofLp.1 x⟫_ℝ) +
      ∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z₂.ofLp.1 x⟫_ℝ :=
    (integral_congr_ae hgrad).trans (integral_add ha₁ ha₂)
  have h_i2 : ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value (z₁ + z₂).ofLp.1 x) =
      (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z₁.ofLp.1 x)) +
      ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z₂.ofLp.1 x) :=
    (integral_congr_ae hval).trans (integral_add hb₁ hb₂)
  have hsum_eq : ∑ l : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes l,
        (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
          (traceOp D (z₁ + z₂).ofLp.1 x - (z₁ + z₂).ofLp.2 l)
        ∂surfaceMeasure D =
      (∑ l : Fin L, (1 / 2 : ℝ) *
        ∫ x in D.electrodes l,
          (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (traceOp D z₁.ofLp.1 x - z₁.ofLp.2 l)
          ∂surfaceMeasure D) +
      ∑ l : Fin L, (1 / 2 : ℝ) *
        ∫ x in D.electrodes l,
          (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (traceOp D z₂.ofLp.1 x - z₂.ofLp.2 l)
          ∂surfaceMeasure D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [htr l, mul_add]
  unfold dotBilinRaw
  linarith

private lemma dotBilin_smul_right {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ)
    (r : ℝ) (w z : StateSpace D) :
    dotBilinRaw D a b w (r • z) = r * dotBilinRaw D a b w z := by
  have hgrad :
      (fun x ↦ a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient (r • z).ofLp.1 x⟫_ℝ) =ᵐ[
        volume.restrict D.omega]
      fun x ↦ r * (a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ) := by
    have hsmul : W1p.gradient (r • z.ofLp.1) = r • W1p.gradient z.ofLp.1 := by
      have h := W1p.gradientL.map_smul r z.ofLp.1
      rwa [W1p.gradientL_apply, W1p.gradientL_apply] at h
    have hm : ⇑(W1p.gradient (r • z.ofLp.1)) =ᵐ[volume.restrict D.omega]
        fun x ↦ r • W1p.gradient z.ofLp.1 x := by
      rw [hsmul]
      exact Lp.coeFn_smul r (W1p.gradient z.ofLp.1)
    filter_upwards [hm] with x hx
    change a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient (r • z.ofLp.1) x⟫_ℝ = _
    rw [hx, inner_smul_right]; ring
  have hval :
      (fun x ↦ b x * (W1p.value w.ofLp.1 x * W1p.value (r • z).ofLp.1 x)) =ᵐ[
        volume.restrict D.omega]
      fun x ↦ r * (b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)) := by
    filter_upwards [W1p.value_smul_ae r z.ofLp.1] with x hx
    change b x * (W1p.value w.ofLp.1 x * W1p.value (r • z.ofLp.1) x) = _
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  have htr : ∀ l : Fin L,
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D (r • z).ofLp.1 x - (r • z).ofLp.2 l) ∂surfaceMeasure D =
      r * ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D := by
    intro l
    have hm : ⇑(traceOp D (r • z.ofLp.1)) =ᵐ[surfaceMeasure D]
        fun x ↦ r * traceOp D z.ofLp.1 x := by
      rw [map_smul]
      exact Lp.coeFn_smul r (traceOp D z.ofLp.1)
    have hae : (fun x ↦ (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D (r • z).ofLp.1 x - (r • z).ofLp.2 l)) =ᵐ[
          (surfaceMeasure D).restrict (D.electrodes l)]
        fun x ↦ r * ((traceOp D w.ofLp.1 x - w.ofLp.2 l) *
          (traceOp D z.ofLp.1 x - z.ofLp.2 l)) := by
      filter_upwards [ae_restrict_of_ae hm] with x hx
      calc (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D (r • z).ofLp.1 x - (r • z).ofLp.2 l)
          = (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D (r • z.ofLp.1) x - r * z.ofLp.2 l) := rfl
        _ = (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (r * traceOp D z.ofLp.1 x - r * z.ofLp.2 l) := by rw [hx]
        _ = r * ((traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D z.ofLp.1 x - z.ofLp.2 l)) := by ring
    exact (integral_congr_ae hae).trans (integral_const_mul r _)
  have h_i1 : ∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient (r • z).ofLp.1 x⟫_ℝ =
      r * ∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ :=
    (integral_congr_ae hgrad).trans (integral_const_mul r _)
  have h_i2 : ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value (r • z).ofLp.1 x) =
      r * ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x) :=
    (integral_congr_ae hval).trans (integral_const_mul r _)
  have hsum_eq : ∑ l : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes l,
        (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
          (traceOp D (r • z).ofLp.1 x - (r • z).ofLp.2 l)
        ∂surfaceMeasure D =
      r * ∑ l : Fin L, (1 / 2 : ℝ) *
        ∫ x in D.electrodes l,
          (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (traceOp D z.ofLp.1 x - z.ofLp.2 l)
          ∂surfaceMeasure D := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [htr l]; ring
  unfold dotBilinRaw
  linarith

private lemma dotBilin_symm_expr {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ)
    (w z : StateSpace D) :
    dotBilinRaw D a b w z = dotBilinRaw D a b z w := by
  have h1 : ∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ =
      ∫ x in D.omega, a x * ⟪W1p.gradient z.ofLp.1 x, W1p.gradient w.ofLp.1 x⟫_ℝ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ = _
    rw [real_inner_comm]
  have h2 : ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x) =
      ∫ x in D.omega, b x * (W1p.value z.ofLp.1 x * W1p.value w.ofLp.1 x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      change b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x) = _; ring)
  have h3 : (∑ l : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D) =
      ∑ l : Fin L, (1 / 2 : ℝ) *
        ∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) *
          (traceOp D w.ofLp.1 x - w.ofLp.2 l) ∂surfaceMeasure D := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      change (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (traceOp D z.ofLp.1 x - z.ofLp.2 l) = _
      ring)
  unfold dotBilinRaw
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3

private lemma starNorm_le_explicit_mul_norm {L : ℕ} (D : ElectrodeDomain E L)
    (w : StateSpace D) :
    starNorm D w ≤
      (√(1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 +
        2 * ∑ l : Fin L, (surfaceMeasure D).real (D.electrodes l)) + 1) * √2 * ‖w‖ := by
  let S_max : ℝ := ∑ l : Fin L, (surfaceMeasure D).real (D.electrodes l)
  let C₁ : ℝ := √(1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max) + 1
  have hC₁ : 0 < C₁ := by positivity
  have hsum : ∑ l : Fin L,
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D ≤
      (2 * (L : ℝ) * ‖traceOp D‖ ^ 2) * ‖w.ofLp.1‖ ^ 2 + (2 * S_max) * ‖w.ofLp.2‖ ^ 2 := by
    calc ∑ l : Fin L,
          ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D
        ≤ ∑ l : Fin L, (2 * ‖traceOp D‖ ^ 2 * ‖w.ofLp.1‖ ^ 2 +
            2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ setIntegral_sq_trace_sub_le D w l
      _ = (2 * (L : ℝ) * ‖traceOp D‖ ^ 2) * ‖w.ofLp.1‖ ^ 2 +
            ∑ l : Fin L, 2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
      _ ≤ (2 * (L : ℝ) * ‖traceOp D‖ ^ 2) * ‖w.ofLp.1‖ ^ 2 + (2 * S_max) * ‖w.ofLp.2‖ ^ 2 := by
          have h2sum : ∑ l : Fin L,
              2 * (surfaceMeasure D).real (D.electrodes l) * w.ofLp.2 l ^ 2 ≤
              (2 * S_max) * ‖w.ofLp.2‖ ^ 2 := by
            have h_rhs : (2 * S_max) * ‖w.ofLp.2‖ ^ 2 =
                ∑ l : Fin L, 2 * (surfaceMeasure D).real (D.electrodes l) * ‖w.ofLp.2‖ ^ 2 := by
              dsimp [S_max]; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [h_rhs]
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hl_le : w.ofLp.2 l ^ 2 ≤ ‖w.ofLp.2‖ ^ 2 := by
              have h := PiLp.norm_apply_le (p := 2) w.ofLp.2 l
              rw [Real.norm_eq_abs] at h
              nlinarith [abs_nonneg (w.ofLp.2 l), sq_abs (w.ofLp.2 l)]
            exact mul_le_mul_of_nonneg_left hl_le (by positivity)
          linarith
  have hsq_le : starNormSq D w ≤ C₁ ^ 2 * hNorm D w ^ 2 := by
    rw [starNormSq_def, hNorm_def]
    have hA_le : 1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max ≤ C₁ ^ 2 := by
      dsimp [C₁]
      have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max)
      nlinarith [Real.sqrt_nonneg (1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max)]
    have hw1_le : ‖w.ofLp.1‖ ^ 2 ≤ (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 := by
      nlinarith [norm_nonneg w.ofLp.1, norm_nonneg w.ofLp.2]
    have hw2_le : ‖w.ofLp.2‖ ^ 2 ≤ (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 := by
      nlinarith [norm_nonneg w.ofLp.1, norm_nonneg w.ofLp.2]
    calc ‖w.ofLp.1‖ ^ 2 +
          ∑ l : Fin L,
            ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D
        ≤ ‖w.ofLp.1‖ ^ 2 +
            ((2 * (L : ℝ) * ‖traceOp D‖ ^ 2) * ‖w.ofLp.1‖ ^ 2 + (2 * S_max) * ‖w.ofLp.2‖ ^ 2) :=
          add_le_add le_rfl hsum
      _ ≤ (1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 + 2 * S_max) * (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 by positivity,
            show (0 : ℝ) ≤ 2 * S_max by positivity]
      _ ≤ C₁ ^ 2 * (‖w.ofLp.1‖ + ‖w.ofLp.2‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hA_le (sq_nonneg _)
  have hsq_rt : starNorm D w ≤ C₁ * hNorm D w := by
    have h := Real.sqrt_le_sqrt hsq_le
    rw [← starNorm_def, Real.sqrt_mul (sq_nonneg C₁), Real.sqrt_sq hC₁.le,
      Real.sqrt_sq (by rw [hNorm_def]; positivity)] at h
    exact h
  calc starNorm D w ≤ C₁ * hNorm D w := hsq_rt
    _ ≤ C₁ * (√2 * ‖w‖) := mul_le_mul_of_nonneg_left (hNorm_le_sqrt_two_mul_norm D w) hC₁.le
    _ = C₁ * √2 * ‖w‖ := by ring

private def dotBilinFormAux {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M) :
    StateSpace D →L[ℝ] StateSpace D →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (dotBilinRaw D a b)
      (fun w₁ w₂ z ↦ by
        rw [dotBilin_symm_expr D a b (w₁ + w₂) z,
          dotBilin_add_right D ha_meas hb_meas
            (ha_ub.mono fun _ h ↦ h.trans (le_max_left M 0))
            (hb_ub.mono fun _ h ↦ h.trans (le_max_left M 0)) z w₁ w₂,
          dotBilin_symm_expr D a b z w₁, dotBilin_symm_expr D a b z w₂])
      (fun r w z ↦ by
        rw [smul_eq_mul, dotBilin_symm_expr D a b (r • w) z, dotBilin_smul_right D a b r z w,
          dotBilin_symm_expr D a b z w])
      (fun w z₁ z₂ ↦
        dotBilin_add_right D ha_meas hb_meas
          (ha_ub.mono fun _ h ↦ h.trans (le_max_left M 0))
          (hb_ub.mono fun _ h ↦ h.trans (le_max_left M 0)) w z₁ z₂)
      (fun r w z ↦ by
        rw [smul_eq_mul]
        exact dotBilin_smul_right D a b r w z))
    (max (max M 0) 1 *
      ((√(1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 +
        2 * ∑ l : Fin L, (surfaceMeasure D).real (D.electrodes l)) + 1) * √2) ^ 2)
    (fun w z ↦ by
      let K := (√(1 + 2 * (L : ℝ) * ‖traceOp D‖ ^ 2 +
        2 * ∑ l : Fin L, (surfaceMeasure D).real (D.electrodes l)) + 1) * √2
      have hK_nn : 0 ≤ K := by positivity
      let M' := max M 0
      have ha_ub' : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M' :=
        ha_ub.mono fun _ h ↦ h.trans (le_max_left M 0)
      have hb_ub' : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M' :=
        hb_ub.mono fun _ h ↦ h.trans (le_max_left M 0)
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      have h1 : |dotBilinRaw D a b w z| ≤ max M' 1 * starNorm D w * starNorm D z := by
        unfold dotBilinRaw
        exact abs_dotBilin_raw_le_starNorm D ha_meas hb_meas ha_ub' hb_ub' w z
      have hw : starNorm D w ≤ K * ‖w‖ := starNorm_le_explicit_mul_norm D w
      have hz : starNorm D z ≤ K * ‖z‖ := starNorm_le_explicit_mul_norm D z
      have hM₁ : 0 ≤ max M' 1 := le_trans zero_le_one (le_max_right M' 1)
      have hmul : max M' 1 * (K * ‖w‖) * (K * ‖z‖) = max M' 1 * K ^ 2 * ‖w‖ * ‖z‖ := by ring
      exact (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw hM₁) hz
        (starNorm_nonneg D z) (mul_nonneg hM₁ (mul_nonneg hK_nn (norm_nonneg w))))).trans_eq hmul)

private lemma exists_dotBilinForm {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M) :
    ∃ B : StateSpace D →L[ℝ] StateSpace D →L[ℝ] ℝ,
      ∀ w z : StateSpace D,
        B w z =
          (∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ) +
            (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)) +
            ∑ l : Fin L, (1 / 2 : ℝ) *
              ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
                (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D := by
  refine ⟨dotBilinFormAux D a b ha_meas hb_meas ha_ub hb_ub, fun w z ↦ ?_⟩
  change dotBilinRaw D a b w z = _
  unfold dotBilinRaw
  rfl

/-- Continuous bilinear form $B((u, U), (w, W); a, b)$ of Eq. (3.1) on
$\mathbb{H} = H^1(\Omega) \oplus \mathbb{R}^L$ for bounded measurable coefficients $a, b$. -/
def dotBilinForm {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M) :
    StateSpace D →L[ℝ] StateSpace D →L[ℝ] ℝ :=
  (exists_dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub).choose

/-- Pointwise evaluation of `dotBilinForm`. -/
@[simp]
theorem dotBilinForm_apply {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (w z : StateSpace D) :
    dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z =
      (∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ) +
        (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)) +
        ∑ l : Fin L, (1 / 2 : ℝ) *
          ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
            (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D :=
  (exists_dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub).choose_spec w z

/-- Symmetry of `dotBilinForm`. -/
theorem dotBilinForm_symm {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (w z : StateSpace D) :
    dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z =
      dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub z w := by
  rw [dotBilinForm_apply, dotBilinForm_apply]
  have h := dotBilin_symm_expr D a b w z
  unfold dotBilinRaw at h
  exact h

/-- Diagonal formula for `dotBilinForm`. -/
theorem dotBilinForm_self {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (w : StateSpace D) :
    dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w w =
      (∫ x in D.omega, a x * ‖W1p.gradient w.ofLp.1 x‖ ^ 2) +
        (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x) ^ 2) +
        ∑ l : Fin L, (1 / 2 : ℝ) *
          ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D := by
  rw [dotBilinForm_apply]
  have h1 : ∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient w.ofLp.1 x⟫_ℝ =
      ∫ x in D.omega, a x * ‖W1p.gradient w.ofLp.1 x‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient w.ofLp.1 x⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]
  have h2 : ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value w.ofLp.1 x) =
      ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x) ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      change b x * (W1p.value w.ofLp.1 x * W1p.value w.ofLp.1 x) = _; ring)
  have h3 : (∑ l : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D w.ofLp.1 x - w.ofLp.2 l) ∂surfaceMeasure D) =
      ∑ l : Fin L, (1 / 2 : ℝ) *
        ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      change (traceOp D w.ofLp.1 x - w.ofLp.2 l) * (traceOp D w.ofLp.1 x - w.ofLp.2 l) = _
      ring)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3

/-- Continuous linear boundary-flux functional $(v, V) \mapsto -\sum_{l=1}^L F_l V_l$ on
$\mathbb{H}$. -/
def fluxFunctional {L : ℕ} (D : ElectrodeDomain E L) (F : EuclideanSpace ℝ (Fin L)) :
    StateSpace D →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ -∑ l : Fin L, F l * z.ofLp.2 l
      map_add' := fun z₁ z₂ ↦ by
        have h : ∀ l : Fin L, (z₁ + z₂).ofLp.2 l = z₁.ofLp.2 l + z₂.ofLp.2 l := fun _ ↦ rfl
        simp_rw [h, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r z ↦ by
        have h : ∀ l : Fin L, (r • z).ofLp.2 l = r * z.ofLp.2 l := fun _ ↦ rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        simp_rw [h, show ∀ l : Fin L, F l * (r * z.ofLp.2 l) = r * (F l * z.ofLp.2 l) by
          intro l; ring, ← Finset.mul_sum]
        ring }
    ‖F‖
    (fun z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_neg]
      have h_inner : ∑ l : Fin L, F l * z.ofLp.2 l = ⟪F, z.ofLp.2⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [mul_comm]
      rw [h_inner]
      exact (abs_real_inner_le_norm F z.ofLp.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le_norm D z) (norm_nonneg F)))

/-- Pointwise evaluation of `fluxFunctional`. -/
@[simp]
theorem fluxFunctional_apply {L : ℕ} (D : ElectrodeDomain E L) (F : EuclideanSpace ℝ (Fin L))
    (z : StateSpace D) :
    fluxFunctional D F z = -∑ l : Fin L, F l * z.ofLp.2 l := by rfl

end NormEquivAndBilinear

end

end Papers.arxiv_2404_11552

end
