module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aykut Has, Beyhan Yılmaz, "On non-Newtonian
   Helices in Multiplicative Euclidean Space", arXiv:2403.11282 (v1),
   https://arxiv.org/abs/2403.11282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_11282.Arithmetic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multiplicative Calculus and Frenet-Serret Theory in $\mathbb{E}_*^3$

Formalizes the multiplicative derivative $f^*(s)$, multiplicative integral
$\int_{*s_0}^s f(u)\cdot_* d_* u$, the six multiplicative differentiation rules, the limit
characterization, the Fundamental Theorem of Multiplicative Calculus, multiplicative arc length,
and the multiplicative Frenet-Serret apparatus $\{\mathbf{t}, \mathbf{n}, \mathbf{b}, \kappa,
\tau\}$ for curves in $\mathbb{E}_*^3$, bridged via `toEuclidean` to
`PaperLib.Geometry.DifferentialGeometry.FrenetSerret`.

## Main declarations

- `Papers.arxiv_2403_11282.mulStarDeriv`, `mulStarDerivIter`, `mulStarIntegral`:
  multiplicative derivative, iterated derivative, and definite integral.
- `Papers.arxiv_2403_11282.tendsto_mulStarDeriv`, `mulStarDeriv_const_mulStar`,
  `mulStarDeriv_addStar`, `mulStarDeriv_subStar`, `mulStarDeriv_mulStar`,
  `mulStarDeriv_divStar`, `mulStarDeriv_comp`, `mulStarDeriv_mulStarIntegral`,
  `mulStarIntegral_mulStarDeriv`: multiplicative differential and integral calculus.
- `Papers.arxiv_2403_11282.mulTangent`, `mulNormal`, `mulBinormal`, `mulCurvature`,
  `mulTorsion`: unit-speed multiplicative Frenet trihedron and curvature/torsion.
- `Papers.arxiv_2403_11282.mulCurveTangent`, `mulCurveNormal`, `mulCurveBinormal`,
  `mulCurveCurvature`, `mulCurveTorsion`: general-speed multiplicative Frenet invariants.
- `Papers.arxiv_2403_11282.vecMulStarDeriv_mulTangent`, `vecMulStarDeriv_mulNormal`,
  `vecMulStarDeriv_mulBinormal`: the multiplicative Frenet-Serret formulas.

## Source correspondence

- Section 2 and Section 3 (including the multiplicative arc length formula) of
  Has & Yılmaz, *On non-Newtonian Helices in Multiplicative Euclidean Space*, `arXiv:2403.11282v1`.

## Formalization Notes

None in the core definitions and Frenet-Serret formulas; see `README.md#formalization-notes`
for source notes on examples and Section 4 formulas.
-/

public section

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2403_11282

open RStar

section ScalarMulCalculus

/-- Real extension of `f : RStar → RStar` extended by `1` on `x ≤ 0`. -/
noncomputable def realExt (f : RStar → RStar) (x : ℝ) : ℝ :=
  if 0 < x then (f (ofReal (Real.log x))).val else 1

/-- Logarithmic pullback $\tilde{f}(t) = \log(f(e^t))$ of a function $f : \mathbb{R}_* \to
\mathbb{R}_*$. -/
noncomputable def logPullback (f : RStar → RStar) (t : ℝ) : ℝ :=
  logStar (f (ofReal t))

theorem logPullback_def (f : RStar → RStar) (t : ℝ) :
    logPullback f t = logStar (f (ofReal t)) := by rfl

@[simp]
theorem logPullback_logStar (f : RStar → RStar) (s : RStar) :
    logPullback f (logStar s) = logStar (f s) := by
  simp [logPullback_def]

theorem realExt_of_pos (f : RStar → RStar) {x : ℝ} (hx : 0 < x) :
    realExt f x = Real.exp (logPullback f (Real.log x)) := by
  simp only [realExt, hx, ↓reduceIte, logPullback_def, logStar_val,
    Real.exp_log (pos (f (ofReal (Real.log x))))]

/-- Multiplicative derivative $f^*(s) = \exp(s f'(s) / f(s))$ for $s \in \mathbb{R}_*$. -/
noncomputable def mulStarDeriv (f : RStar → RStar) (s : RStar) : RStar :=
  ofReal (s.val * deriv (realExt f) s.val / (f s).val)

/-- $k$-th iterated multiplicative derivative $f^{*^{(k)}}$. -/
noncomputable def mulStarDerivIter : ℕ → (RStar → RStar) → RStar → RStar
  | 0, f => f
  | k + 1, f => mulStarDeriv (mulStarDerivIter k f)

@[simp]
theorem mulStarDerivIter_zero (f : RStar → RStar) : mulStarDerivIter 0 f = f := by
  rfl

@[simp]
theorem mulStarDerivIter_succ (k : ℕ) (f : RStar → RStar) :
    mulStarDerivIter (k + 1) f = mulStarDeriv (mulStarDerivIter k f) := by
  rfl

/-- Multiplicative differentiability of $f$ at $s \in \mathbb{R}_*$. -/
def MulDifferentiableAt (f : RStar → RStar) (s : RStar) : Prop :=
  DifferentiableAt ℝ (logPullback f) (logStar s)

/-- Multiplicative differentiability of $f$ on a set $I \subset \mathbb{R}_*$. -/
def MulDifferentiableOn (f : RStar → RStar) (I : Set RStar) : Prop :=
  ∀ s ∈ I, MulDifferentiableAt f s

theorem mulDifferentiableAt_iff (f : RStar → RStar) (s : RStar) :
    MulDifferentiableAt f s ↔ DifferentiableAt ℝ (logPullback f) (logStar s) := by rfl

theorem mulDifferentiableOn_iff (f : RStar → RStar) (I : Set RStar) :
    MulDifferentiableOn f I ↔ ∀ s ∈ I, MulDifferentiableAt f s := by rfl

/-- Fundamental log-conjugacy of the multiplicative derivative:
$\log(f^*(s)) = (\log \circ f \circ \exp)'(\log s)$. -/
theorem logStar_mulStarDeriv {f : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) :
    logStar (mulStarDeriv f s) = deriv (logPullback f) (logStar s) := by
  have hspos : 0 < s.val := pos s
  have hev : (fun x ↦ Real.exp (logPullback f (Real.log x))) =ᶠ[nhds s.val] realExt f := by
    filter_upwards [eventually_gt_nhds hspos] with x hx
    exact (realExt_of_pos f hx).symm
  have hderiv_eq : deriv (realExt f) s.val =
      deriv (fun x ↦ Real.exp (logPullback f (Real.log x))) s.val :=
    hev.deriv_eq.symm
  have hf' : DifferentiableAt ℝ (logPullback f) (Real.log s.val) := by
    simpa [MulDifferentiableAt, logStar_val] using hf
  have hchain : HasDerivAt (fun x ↦ Real.exp (logPullback f (Real.log x)))
      (Real.exp (logPullback f (Real.log s.val)) *
        (deriv (logPullback f) (Real.log s.val) * s.val⁻¹)) s.val := by
    have h1 : HasDerivAt (fun x ↦ logPullback f (Real.log x))
        (deriv (logPullback f) (Real.log s.val) * s.val⁻¹) s.val :=
      hf'.hasDerivAt.comp s.val (Real.hasDerivAt_log hspos.ne')
    simpa using h1.exp
  have hval : Real.exp (logPullback f (Real.log s.val)) = (f s).val := by
    have h1 := realExt_of_pos f hspos
    have h2 : realExt f s.val = (f s).val := by
      simp only [realExt, hspos, ↓reduceIte]
      rw [← logStar_val, ofReal_logStar]
    rw [h2] at h1
    exact h1.symm
  have hfne : (f s).val ≠ 0 := (pos (f s)).ne'
  rw [mulStarDeriv, logStar_ofReal, hderiv_eq, hchain.deriv, hval, logStar_val]
  field_simp [hspos.ne', hfne]

/-- Limit characterization of the multiplicative derivative (Section 2):
$\lim_{h \to 0_*} (f(s +_* h) -_* f(s)) /_* h = f^*(s)$. -/
theorem tendsto_mulStarDeriv {f : RStar → RStar} {s : RStar} (hf : MulDifferentiableAt f s) :
    Tendsto (fun h : ℝ ↦ logStar (divStar (subStar (f (addStar s (ofReal h))) (f s)) (ofReal h)))
      (𝓝[≠] 0) (𝓝 (logStar (mulStarDeriv f s))) := by
  rw [logStar_mulStarDeriv hf]
  have hslope := (hf.hasDerivAt).tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [logStar_divStar, logStar_subStar, logStar_ofReal, smul_eq_mul, div_eq_inv_mul,
    logPullback_def, ofReal_logStar]
  congr 4
  apply logStar_injective
  simp [add_comm]

theorem mulStarDeriv_congr_nhds {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s)
    (hfg : logPullback f =ᶠ[nhds (logStar s)] logPullback g) :
    mulStarDeriv f s = mulStarDeriv g s := by
  have hg : MulDifferentiableAt g s := hf.congr_of_eventuallyEq hfg.symm
  apply logStar_injective
  rw [logStar_mulStarDeriv hf, logStar_mulStarDeriv hg, hfg.deriv_eq]

theorem mulDifferentiableAt_const (c s : RStar) : MulDifferentiableAt (fun _ ↦ c) s := by
  change DifferentiableAt ℝ (fun _ ↦ logStar c) (logStar s)
  exact differentiableAt_const _

theorem mulDifferentiableAt_const_mulStar (a : RStar) {f : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) : MulDifferentiableAt (fun u ↦ mulStar a (f u)) s := by
  have hlp : logPullback (fun u ↦ mulStar a (f u)) = fun t ↦ logStar a * logPullback f t := by
    ext t; simp [logPullback_def]
  rw [mulDifferentiableAt_iff, hlp]
  exact hf.const_mul _

theorem mulDifferentiableAt_addStar {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) (hg : MulDifferentiableAt g s) :
    MulDifferentiableAt (fun u ↦ addStar (f u) (g u)) s := by
  have hlp : logPullback (fun u ↦ addStar (f u) (g u)) =
      fun t ↦ logPullback f t + logPullback g t := by
    ext t; simp [logPullback_def]
  rw [mulDifferentiableAt_iff, hlp]
  exact hf.add hg

theorem mulDifferentiableAt_subStar {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) (hg : MulDifferentiableAt g s) :
    MulDifferentiableAt (fun u ↦ subStar (f u) (g u)) s := by
  have hlp : logPullback (fun u ↦ subStar (f u) (g u)) =
      fun t ↦ logPullback f t - logPullback g t := by
    ext t; simp [logPullback_def]
  rw [mulDifferentiableAt_iff, hlp]
  exact hf.sub hg

theorem mulDifferentiableAt_mulStar {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) (hg : MulDifferentiableAt g s) :
    MulDifferentiableAt (fun u ↦ mulStar (f u) (g u)) s := by
  have hlp : logPullback (fun u ↦ mulStar (f u) (g u)) =
      fun t ↦ logPullback f t * logPullback g t := by
    ext t; simp [logPullback_def]
  rw [mulDifferentiableAt_iff, hlp]
  exact hf.mul hg

theorem mulDifferentiableAt_divStar {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) (hg : MulDifferentiableAt g s) (hgs : g s ≠ zeroStar) :
    MulDifferentiableAt (fun u ↦ divStar (f u) (g u)) s := by
  have hgne : logPullback g (logStar s) ≠ 0 := by
    intro h0; apply hgs; apply logStar_injective; simpa using h0
  have hlp : logPullback (fun u ↦ divStar (f u) (g u)) =
      fun t ↦ logPullback f t / logPullback g t := by
    ext t; simp [logPullback_def]
  rw [mulDifferentiableAt_iff, hlp]
  exact hf.div hg hgne

theorem mulDifferentiableAt_comp {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f (g s)) (hg : MulDifferentiableAt g s) :
    MulDifferentiableAt (f ∘ g) s := by
  have hlp : logPullback (f ∘ g) = logPullback f ∘ logPullback g := by
    ext t; simp [logPullback_def]
  have hf' : DifferentiableAt ℝ (logPullback f) (logPullback g (logStar s)) := by
    simpa [MulDifferentiableAt] using hf
  rw [mulDifferentiableAt_iff, hlp]
  exact hf'.comp (logStar s) hg

theorem mulStarDeriv_const (c : RStar) (s : RStar) :
    mulStarDeriv (fun _ ↦ c) s = zeroStar := by
  have hdiff := mulDifferentiableAt_const c s
  apply logStar_injective
  rw [logStar_mulStarDeriv hdiff, logStar_zeroStar]
  have hlp : logPullback (fun _ ↦ c) = fun _ ↦ logStar c := by ext; simp [logPullback_def]
  rw [hlp]
  simp

/-- Rule 1 (Section 2): $(a \cdot_* f)^*(s) = a \cdot_* f^*(s)$. -/
theorem mulStarDeriv_const_mulStar (a : RStar) {f : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) :
    mulStarDeriv (fun u ↦ mulStar a (f u)) s = mulStar a (mulStarDeriv f s) := by
  have hlp : logPullback (fun u ↦ mulStar a (f u)) = fun t ↦ logStar a * logPullback f t := by
    ext t; simp [logPullback_def]
  have hdiff := mulDifferentiableAt_const_mulStar a hf
  apply logStar_injective
  rw [logStar_mulStarDeriv hdiff, logStar_mulStar, logStar_mulStarDeriv hf, hlp]
  exact deriv_const_mul (logStar a) hf

/-- Rule 2a (Section 2): $(f +_* g)^*(s) = f^*(s) +_* g^*(s)$. -/
theorem mulStarDeriv_addStar {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) (hg : MulDifferentiableAt g s) :
    mulStarDeriv (fun u ↦ addStar (f u) (g u)) s =
      addStar (mulStarDeriv f s) (mulStarDeriv g s) := by
  have hlp : logPullback (fun u ↦ addStar (f u) (g u)) =
      fun t ↦ logPullback f t + logPullback g t := by
    ext t; simp [logPullback_def]
  have hdiff := mulDifferentiableAt_addStar hf hg
  apply logStar_injective
  rw [logStar_mulStarDeriv hdiff, logStar_addStar, logStar_mulStarDeriv hf,
    logStar_mulStarDeriv hg, hlp]
  exact deriv_add hf hg

/-- Rule 2b (Section 2): $(f -_* g)^*(s) = f^*(s) -_* g^*(s)$. -/
theorem mulStarDeriv_subStar {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) (hg : MulDifferentiableAt g s) :
    mulStarDeriv (fun u ↦ subStar (f u) (g u)) s =
      subStar (mulStarDeriv f s) (mulStarDeriv g s) := by
  have hlp : logPullback (fun u ↦ subStar (f u) (g u)) =
      fun t ↦ logPullback f t - logPullback g t := by
    ext t; simp [logPullback_def]
  have hdiff := mulDifferentiableAt_subStar hf hg
  apply logStar_injective
  rw [logStar_mulStarDeriv hdiff, logStar_subStar, logStar_mulStarDeriv hf,
    logStar_mulStarDeriv hg, hlp]
  exact deriv_sub hf hg

/-- Rule 3 (Section 2, multiplicative Leibniz rule):
$(f \cdot_* g)^*(s) = f^*(s) \cdot_* g(s) +_* g^*(s) \cdot_* f(s)$. -/
theorem mulStarDeriv_mulStar {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) (hg : MulDifferentiableAt g s) :
    mulStarDeriv (fun u ↦ mulStar (f u) (g u)) s =
      addStar (mulStar (mulStarDeriv f s) (g s)) (mulStar (mulStarDeriv g s) (f s)) := by
  have hlp : logPullback (fun u ↦ mulStar (f u) (g u)) = logPullback f * logPullback g := by
    ext t; simp [logPullback_def]
  have hdiff := mulDifferentiableAt_mulStar hf hg
  apply logStar_injective
  rw [logStar_mulStarDeriv hdiff, logStar_addStar, logStar_mulStar, logStar_mulStar,
    logStar_mulStarDeriv hf, logStar_mulStarDeriv hg, hlp, deriv_mul hf hg]
  simp [add_comm, mul_comm]

/-- Rule 4 (Section 2, multiplicative quotient rule):
$(f /_* g)^*(s) = (f^*(s) \cdot_* g(s) -_* g^*(s) \cdot_* f(s)) /_* g^{2_*}(s)$. -/
theorem mulStarDeriv_divStar {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f s) (hg : MulDifferentiableAt g s) (hgs : g s ≠ zeroStar) :
    mulStarDeriv (fun u ↦ divStar (f u) (g u)) s =
      divStar (subStar (mulStar (mulStarDeriv f s) (g s)) (mulStar (mulStarDeriv g s) (f s)))
        (powStar (g s) 2) := by
  have hgne : logPullback g (logStar s) ≠ 0 := by
    intro h0; apply hgs; apply logStar_injective; simpa using h0
  have hlp : logPullback (fun u ↦ divStar (f u) (g u)) = logPullback f / logPullback g := by
    ext t; simp [logPullback_def]
  have hdiff := mulDifferentiableAt_divStar hf hg hgs
  apply logStar_injective
  rw [logStar_mulStarDeriv hdiff, logStar_divStar, logStar_subStar, logStar_mulStar,
    logStar_mulStar, logStar_powStar, logStar_mulStarDeriv hf, logStar_mulStarDeriv hg, hlp,
    deriv_div hf hg hgne]
  simp [mul_comm]

/-- Rule 5 (Section 2, multiplicative chain rule):
$(f \circ g)^*(s) = f^*(g(s)) \cdot_* g^*(s)$. -/
theorem mulStarDeriv_comp {f g : RStar → RStar} {s : RStar}
    (hf : MulDifferentiableAt f (g s)) (hg : MulDifferentiableAt g s) :
    mulStarDeriv (f ∘ g) s = mulStar (mulStarDeriv f (g s)) (mulStarDeriv g s) := by
  have hlp : logPullback (f ∘ g) = logPullback f ∘ logPullback g := by
    ext t; simp [logPullback_def]
  have hdiff := mulDifferentiableAt_comp hf hg
  have hf' : DifferentiableAt ℝ (logPullback f) (logPullback g (logStar s)) := by
    simpa [MulDifferentiableAt] using hf
  apply logStar_injective
  rw [logStar_mulStarDeriv hdiff, logStar_mulStar, logStar_mulStarDeriv hf,
    logStar_mulStarDeriv hg, hlp, deriv_comp (logStar s) hf' hg]
  simp

/-- Multiplicative definite integral $\int_{*s_0}^s f(u)\cdot_* d_* u =
\exp(\int_{s_0}^s \frac{1}{u}\log f(u)\,du)$. -/
noncomputable def mulStarIntegral (f : RStar → RStar) (s₀ s : RStar) : RStar :=
  ofReal (∫ u in s₀.val..s.val,
    if 0 < u then (1 / u) * logStar (f (ofReal (Real.log u))) else 0)

/-- Fundamental log-conjugacy of the multiplicative integral when $\tilde{f}$ has an
antiderivative $F$ on `Set.uIcc (logStar s₀) (logStar s)`. -/
theorem logStar_mulStarIntegral_of_hasDerivAt {f : RStar → RStar} {F : ℝ → ℝ}
    {s₀ s : RStar}
    (hF : ∀ t ∈ Set.uIcc (logStar s₀) (logStar s), HasDerivAt F (logPullback f t) t)
    (hcont : ContinuousOn (logPullback f) (Set.uIcc (logStar s₀) (logStar s))) :
    logStar (mulStarIntegral f s₀ s) = F (logStar s) - F (logStar s₀) := by
  have hseg : ∀ u ∈ Set.uIcc s₀.val s.val,
      HasDerivAt (fun x ↦ F (Real.log x))
        (if 0 < u then (1 / u) * logStar (f (ofReal (Real.log u))) else 0) u := by
    intro u hu
    have hpos : 0 < u := by
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le (pos s₀) h1
      · exact lt_of_lt_of_le (pos s) h1
    have hlog_mem : Real.log u ∈ Set.uIcc (logStar s₀) (logStar s) := by
      rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_uIcc.mpr
          (Or.inl ⟨logStar_val s₀ ▸ Real.log_le_log (pos s₀) h1,
            logStar_val s ▸ Real.log_le_log hpos h2⟩)
      · exact Set.mem_uIcc.mpr
          (Or.inr ⟨logStar_val s ▸ Real.log_le_log (pos s) h1,
            logStar_val s₀ ▸ Real.log_le_log hpos h2⟩)
    simp only [hpos, ↓reduceIte]
    have hcomp := (hF (Real.log u) hlog_mem).comp u (Real.hasDerivAt_log hpos.ne')
    have hval : logPullback f (Real.log u) * u⁻¹ =
        (1 / u) * logStar (f (ofReal (Real.log u))) := by
      rw [logPullback_def]; ring
    rwa [hval] at hcomp
  have hint : IntervalIntegrable
      (fun u ↦ if 0 < u then (1 / u) * logStar (f (ofReal (Real.log u))) else 0)
      MeasureTheory.volume s₀.val s.val := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hpos : 0 < u := by
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le (pos s₀) h1
      · exact lt_of_lt_of_le (pos s) h1
    have hev : (fun x ↦ if 0 < x then (1 / x) * logStar (f (ofReal (Real.log x))) else 0) =ᶠ[nhds u]
        fun x ↦ (1 / x) * logPullback f (Real.log x) := by
      filter_upwards [eventually_gt_nhds hpos] with x hx
      simp only [hx, ↓reduceIte, logPullback_def]
    have hcont_at : ContinuousWithinAt (fun x ↦ (1 / x) * logPullback f (Real.log x))
        (Set.uIcc s₀.val s.val) u := by
      refine (ContinuousAt.continuousWithinAt (continuousAt_const.div continuousAt_id hpos.ne')).mul
        ?_
      refine (hcont.comp (Real.continuousOn_log.mono fun x hx h0 ↦ ?_)
        fun x hx ↦ ?_).continuousWithinAt hu
      · rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (lt_of_lt_of_le (pos s₀) h1).ne' h0
        · exact (lt_of_lt_of_le (pos s) h1).ne' h0
      · have hxpos : 0 < x := by
          rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact lt_of_lt_of_le (pos s₀) h1
          · exact lt_of_lt_of_le (pos s) h1
        rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Set.mem_uIcc.mpr
            (Or.inl ⟨logStar_val s₀ ▸ Real.log_le_log (pos s₀) h1,
              logStar_val s ▸ Real.log_le_log hxpos h2⟩)
        · exact Set.mem_uIcc.mpr
            (Or.inr ⟨logStar_val s ▸ Real.log_le_log (pos s) h1,
              logStar_val s₀ ▸ Real.log_le_log hxpos h2⟩)
    exact hcont_at.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
      (hev.self_of_nhds)
  rw [mulStarIntegral, logStar_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt hseg hint]
  simp [logStar_val]

/-- Change of variables in the multiplicative integral:
$\log \int_{* s_0}^s f(u)\cdot_* d_* u = \int_{\log s_0}^{\log s} \tilde{f}(t)\, dt$. -/
theorem logStar_mulStarIntegral_eq_intervalIntegral {f : RStar → RStar} {U : Set ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn (logPullback f) U)
    {s₀ s : RStar} (hsub : Set.uIcc (logStar s₀) (logStar s) ⊆ U) :
    logStar (mulStarIntegral f s₀ s) = ∫ t in logStar s₀..logStar s, logPullback f t := by
  let F : ℝ → ℝ := fun t ↦ ∫ τ in logStar s₀..t, logPullback f τ
  have hF : ∀ t ∈ Set.uIcc (logStar s₀) (logStar s), HasDerivAt F (logPullback f t) t := by
    intro t ht
    have hint_t : IntervalIntegrable (logPullback f) MeasureTheory.volume (logStar s₀) t :=
      (hcont.mono (Set.uIcc_subset_uIcc_left ht |>.trans hsub)).intervalIntegrable
    have hcont_t : ContinuousAt (logPullback f) t :=
      (hcont _ (hsub ht)).continuousAt (hU.mem_nhds (hsub ht))
    exact intervalIntegral.integral_hasDerivAt_right hint_t
      ⟨U, hU.mem_nhds (hsub ht), hcont.aestronglyMeasurable hU.measurableSet⟩ hcont_t
  rw [logStar_mulStarIntegral_of_hasDerivAt hF (hcont.mono hsub)]
  simp [F]

/-- Fundamental theorem of multiplicative calculus (differentiating an integral):
$\left(\int_{*s_0}^s f(u)\cdot_* d_* u\right)^* = f(s)$. -/
theorem mulStarDeriv_mulStarIntegral {f : RStar → RStar} {U : Set ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn (logPullback f) U)
    {s₀ s : RStar} (hconn : Set.uIcc (logStar s₀) (logStar s) ⊆ U) :
    mulStarDeriv (fun u ↦ mulStarIntegral f s₀ u) s = f s := by
  have hs : logStar s ∈ U := hconn Set.right_mem_uIcc
  let F : ℝ → ℝ := fun t ↦ ∫ τ in logStar s₀..t, logPullback f τ
  have hlp_ev : logPullback (fun u ↦ mulStarIntegral f s₀ u) =ᶠ[nhds (logStar s)] F := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (logStar s) hs
    filter_upwards [Metric.ball_mem_nhds (logStar s) hδ] with t ht
    have hseg : Set.uIcc (logStar s₀) t ⊆ U := by
      intro w hw
      rcases Set.mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hw_s : w ≤ logStar s
        · exact hconn (Set.mem_uIcc.mpr (Or.inl ⟨h1, hw_s⟩))
        · have hsw : logStar s < w := lt_of_not_ge hw_s
          have hst : logStar s < t := lt_of_lt_of_le hsw h2
          exact hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsw.le)]
            have hwt : w - logStar s ≤ t - logStar s := sub_le_sub_right h2 _
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst.le)] at ht
            exact hwt.trans_lt ht)
      · by_cases hw_s : logStar s ≤ w
        · exact hconn (Set.mem_uIcc.mpr (Or.inr ⟨hw_s, h2⟩))
        · have hws : w < logStar s := lt_of_not_ge hw_s
          have hts : t < logStar s := lt_of_le_of_lt h1 hws
          exact hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hws), neg_sub]
            have htw : logStar s - w ≤ logStar s - t := sub_le_sub_left h1 _
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hts), neg_sub] at ht
            exact htw.trans_lt ht)
    rw [logPullback_def, logStar_mulStarIntegral_eq_intervalIntegral hU hcont (by simpa using hseg)]
    simp [F]
  have hF_deriv : HasDerivAt F (logPullback f (logStar s)) (logStar s) := by
    have hint_s :
        IntervalIntegrable (logPullback f) MeasureTheory.volume (logStar s₀) (logStar s) :=
      (hcont.mono hconn).intervalIntegrable
    have hcont_s : ContinuousAt (logPullback f) (logStar s) :=
      (hcont _ hs).continuousAt (hU.mem_nhds hs)
    exact intervalIntegral.integral_hasDerivAt_right hint_s
      ⟨U, hU.mem_nhds hs, hcont.aestronglyMeasurable hU.measurableSet⟩ hcont_s
  have hdiff : MulDifferentiableAt (fun u ↦ mulStarIntegral f s₀ u) s :=
    hF_deriv.differentiableAt.congr_of_eventuallyEq hlp_ev
  apply logStar_injective
  rw [logStar_mulStarDeriv hdiff, hlp_ev.deriv_eq, hF_deriv.deriv, logPullback_logStar]

/-- Fundamental theorem of multiplicative calculus (integrating a derivative):
$\int_{*s_0}^s f^*(u)\cdot_* d_* u = f(s) -_* f(s_0)$. -/
theorem mulStarIntegral_mulStarDeriv {f : RStar → RStar} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (logPullback f) U)
    {s₀ s : RStar} (hconn : Set.uIcc (logStar s₀) (logStar s) ⊆ U) :
    mulStarIntegral (mulStarDeriv f) s₀ s = subStar (f s) (f s₀) := by
  have hf_diff : ∀ t ∈ U, DifferentiableAt ℝ (logPullback f) t := fun t ht ↦
    (hf.differentiableOn one_ne_zero t ht).differentiableAt (hU.mem_nhds ht)
  have hlp : Set.EqOn (logPullback (mulStarDeriv f)) (deriv (logPullback f)) U := by
    intro t ht
    rw [logPullback_def]
    have h1 : MulDifferentiableAt f (ofReal t) := by
      rw [mulDifferentiableAt_iff, logStar_ofReal]
      exact hf_diff t ht
    rw [logStar_mulStarDeriv h1, logStar_ofReal]
  have hderiv_cont : ContinuousOn (deriv (logPullback f)) U := by
    have h1 : ContDiffOn ℝ 0 (deriv (logPullback f)) U := by
      have hfderiv : ContDiffOn ℝ 0 (fderivWithin ℝ (logPullback f) U) U :=
        hf.fderivWithin hU.uniqueDiffOn le_rfl
      have hclm : ContDiffOn ℝ 0 (fun t ↦ fderivWithin ℝ (logPullback f) U t 1) U :=
        hfderiv.clm_apply contDiffOn_const
      refine hclm.congr fun t ht ↦ ?_
      rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt ht) (hf_diff t ht)]
      exact (hf_diff t ht).hasFDerivAt.hasDerivAt.deriv.symm
    exact h1.continuousOn
  have hcont_lp : ContinuousOn (logPullback (mulStarDeriv f)) U :=
    hderiv_cont.congr hlp
  apply logStar_injective
  rw [logStar_mulStarIntegral_eq_intervalIntegral hU hcont_lp hconn, logStar_subStar,
    ← logPullback_logStar f s, ← logPullback_logStar f s₀]
  rw [intervalIntegral.integral_congr (fun t ht ↦ hlp (hconn ht))]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun t ht ↦ hf_diff t (hconn ht))
    ((hderiv_cont.mono hconn).intervalIntegrable)

end ScalarMulCalculus

section CurvesAndFrenet

/-- Logarithmic curve $\gamma(t) = \mathrm{toEuclidean}(\mathbf{x}(e^t)) \in \mathbb{R}^3$. -/
noncomputable def logCurve (x : RStar → EStar3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toEuclidean (x (ofReal t))

theorem logCurve_def (x : RStar → EStar3) (t : ℝ) :
    logCurve x t = toEuclidean (x (ofReal t)) := by rfl

@[simp]
theorem logCurve_logStar (x : RStar → EStar3) (s : RStar) :
    logCurve x (logStar s) = toEuclidean (x s) := by
  rw [logCurve_def, ofReal_logStar]

theorem logCurve_coord (x : RStar → EStar3) (t : ℝ) (i : Fin 3) :
    (logCurve x t).ofLp i = logPullback (fun u ↦ x u i) t := by
  rw [logCurve_def, toEuclidean_apply, logPullback_def]

/-- Multiplicative derivative $\mathbf{x}^*(s) = (x_1^*(s), x_2^*(s), x_3^*(s))$ of a curve
$\mathbf{x} : \mathbb{R}_* \to \mathbb{E}_*^3$. -/
noncomputable def vecMulStarDeriv (x : RStar → EStar3) (s : RStar) : EStar3 :=
  fun i ↦ mulStarDeriv (fun u ↦ x u i) s

/-- Second multiplicative derivative $\mathbf{x}^{**}(s) = (\mathbf{x}^*)^*(s)$. -/
noncomputable def vecMulStarDeriv2 (x : RStar → EStar3) (s : RStar) : EStar3 :=
  vecMulStarDeriv (vecMulStarDeriv x) s

theorem vecMulStarDeriv_apply (x : RStar → EStar3) (s : RStar) (i : Fin 3) :
    vecMulStarDeriv x s i = mulStarDeriv (fun u ↦ x u i) s := by rfl

theorem vecMulStarDeriv2_def (x : RStar → EStar3) (s : RStar) :
    vecMulStarDeriv2 x s = vecMulStarDeriv (vecMulStarDeriv x) s := by rfl

/-- $C_*^n$ smoothness of a multiplicative curve $\mathbf{x}$ on a multiplicative set $I$. -/
def IsMulSmoothOn (x : RStar → EStar3) (I : Set RStar) (n : WithTop ℕ∞) : Prop :=
  ContDiffOn ℝ n (logCurve x) (logStar '' I)

theorem isMulSmoothOn_iff (x : RStar → EStar3) (I : Set RStar) (n : WithTop ℕ∞) :
    IsMulSmoothOn x I n ↔ ContDiffOn ℝ n (logCurve x) (logStar '' I) := by rfl

theorem isMulSmoothOn_iff_coords (x : RStar → EStar3) (I : Set RStar) (n : WithTop ℕ∞) :
    IsMulSmoothOn x I n ↔
      ∀ i : Fin 3, ContDiffOn ℝ n (fun t ↦ logPullback (fun u ↦ x u i) t) (logStar '' I) := by
  rw [isMulSmoothOn_iff, contDiffOn_euclidean]
  refine forall_congr' fun i ↦ ?_
  simp_rw [logCurve_coord]

theorem IsMulSmoothOn.of_le {x : RStar → EStar3} {I : Set RStar} {m n : WithTop ℕ∞}
    (hx : IsMulSmoothOn x I n) (hmn : m ≤ n) : IsMulSmoothOn x I m :=
  ContDiffOn.of_le hx hmn

/-- Regularity condition $\|\mathbf{x}^*(s)\|_* \neq 0_*$ for all $s \in I$. -/
def IsRegularMulCurve (x : RStar → EStar3) (I : Set RStar) : Prop :=
  ∀ s ∈ I, vecMulStarDeriv x s ≠ vecZeroStar

/-- Multiplicative arc length $h(s) = \int_{*s_0}^s \|\mathbf{x}^*(u)\|_*\cdot_* d_* u$. -/
noncomputable def mulArcLength (x : RStar → EStar3) (s₀ s : RStar) : RStar :=
  mulStarIntegral (fun u ↦ normStar (vecMulStarDeriv x u)) s₀ s

/-- Multiplicative natural (unit-speed) parameterization $\|\mathbf{x}^*(s)\|_* = 1_*$ on $I$. -/
def IsUnitSpeedMulCurve (x : RStar → EStar3) (I : Set RStar) : Prop :=
  ∀ s ∈ I, normStar (vecMulStarDeriv x s) = oneStar

/-- Multiplicative curvature $\kappa(s) = \|\mathbf{x}^{**}(s)\|_*$. -/
noncomputable def mulCurvature (x : RStar → EStar3) (s : RStar) : RStar :=
  normStar (vecMulStarDeriv2 x s)

/-- Multiplicative unit tangent vector field $\mathbf{t}(s) = \mathbf{x}^*(s)$. -/
noncomputable def mulTangent (x : RStar → EStar3) (s : RStar) : EStar3 :=
  vecMulStarDeriv x s

/-- Multiplicative principal normal vector field
$\mathbf{n}(s) = \mathbf{x}^{**}(s) /_* \|\mathbf{x}^{**}(s)\|_*$. -/
noncomputable def mulNormal (x : RStar → EStar3) (s : RStar) : EStar3 :=
  smulStar (invStar (mulCurvature x s)) (vecMulStarDeriv2 x s)

/-- Multiplicative binormal vector field $\mathbf{b}(s) = \mathbf{t}(s) \times_* \mathbf{n}(s)$. -/
noncomputable def mulBinormal (x : RStar → EStar3) (s : RStar) : EStar3 :=
  crossStar (mulTangent x s) (mulNormal x s)

/-- Multiplicative torsion $\tau(s) = \langle \mathbf{n}^*(s), \mathbf{b}(s) \rangle_*$. -/
noncomputable def mulTorsion (x : RStar → EStar3) (s : RStar) : RStar :=
  innerStar (vecMulStarDeriv (mulNormal x) s) (mulBinormal x s)

theorem mulCurvature_def (x : RStar → EStar3) (s : RStar) :
    mulCurvature x s = normStar (vecMulStarDeriv2 x s) := by rfl

theorem mulTangent_def (x : RStar → EStar3) (s : RStar) :
    mulTangent x s = vecMulStarDeriv x s := by rfl

theorem mulNormal_def (x : RStar → EStar3) (s : RStar) :
    mulNormal x s = smulStar (invStar (mulCurvature x s)) (vecMulStarDeriv2 x s) := by rfl

theorem mulBinormal_def (x : RStar → EStar3) (s : RStar) :
    mulBinormal x s = crossStar (mulTangent x s) (mulNormal x s) := by rfl

theorem mulTorsion_def (x : RStar → EStar3) (s : RStar) :
    mulTorsion x s = innerStar (vecMulStarDeriv (mulNormal x) s) (mulBinormal x s) := by rfl

/-- General-speed multiplicative unit tangent via Euclidean Frenet theory. -/
noncomputable def mulCurveTangent (x : RStar → EStar3) (s : RStar) : EStar3 :=
  toEuclidean.symm (InnerProductGeometry.curveTangent (logCurve x) (logStar s))

/-- General-speed multiplicative principal normal via Euclidean Frenet theory. -/
noncomputable def mulCurveNormal (x : RStar → EStar3) (s : RStar) : EStar3 :=
  toEuclidean.symm (InnerProductGeometry.principalNormal (logCurve x) (logStar s))

/-- General-speed multiplicative binormal via Euclidean Frenet theory. -/
noncomputable def mulCurveBinormal (x : RStar → EStar3) (s : RStar) : EStar3 :=
  toEuclidean.symm (InnerProductGeometry.curveBinormal (logCurve x) (logStar s))

/-- General-speed multiplicative curvature via Euclidean Frenet theory. -/
noncomputable def mulCurveCurvature (x : RStar → EStar3) (s : RStar) : RStar :=
  ofReal (InnerProductGeometry.frenetCurvature (logCurve x) (logStar s))

/-- General-speed multiplicative torsion via Euclidean Frenet theory. -/
noncomputable def mulCurveTorsion (x : RStar → EStar3) (s : RStar) : RStar :=
  ofReal (InnerProductGeometry.frenetTorsion (logCurve x) (logStar s))

@[simp]
theorem toEuclidean_mulCurveTangent (x : RStar → EStar3) (s : RStar) :
    toEuclidean (mulCurveTangent x s) =
      InnerProductGeometry.curveTangent (logCurve x) (logStar s) := by
  rw [mulCurveTangent, toEuclidean.apply_symm_apply]

@[simp]
theorem toEuclidean_mulCurveNormal (x : RStar → EStar3) (s : RStar) :
    toEuclidean (mulCurveNormal x s) =
      InnerProductGeometry.principalNormal (logCurve x) (logStar s) := by
  rw [mulCurveNormal, toEuclidean.apply_symm_apply]

@[simp]
theorem toEuclidean_mulCurveBinormal (x : RStar → EStar3) (s : RStar) :
    toEuclidean (mulCurveBinormal x s) =
      InnerProductGeometry.curveBinormal (logCurve x) (logStar s) := by
  rw [mulCurveBinormal, toEuclidean.apply_symm_apply]

@[simp]
theorem logStar_mulCurveCurvature (x : RStar → EStar3) (s : RStar) :
    logStar (mulCurveCurvature x s) =
      InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) := by
  rw [mulCurveCurvature, logStar_ofReal]

@[simp]
theorem logStar_mulCurveTorsion (x : RStar → EStar3) (s : RStar) :
    logStar (mulCurveTorsion x s) =
      InnerProductGeometry.frenetTorsion (logCurve x) (logStar s) := by
  rw [mulCurveTorsion, logStar_ofReal]

theorem deriv_logCurve_coord (x : RStar → EStar3) (t : ℝ) (i : Fin 3)
    (hx : DifferentiableAt ℝ (logCurve x) t) :
    (deriv (logCurve x) t).ofLp i = deriv (fun τ ↦ (logCurve x τ).ofLp i) t := by
  have h := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  exact h.deriv.symm

theorem toEuclidean_vecMulStarDeriv {x : RStar → EStar3} {s : RStar}
    (hx : DifferentiableAt ℝ (logCurve x) (logStar s)) :
    toEuclidean (vecMulStarDeriv x s) = deriv (logCurve x) (logStar s) := by
  ext i
  rw [toEuclidean_apply, vecMulStarDeriv_apply, deriv_logCurve_coord x (logStar s) i hx]
  have hdiff_i : MulDifferentiableAt (fun u ↦ x u i) s := by
    rw [mulDifferentiableAt_iff]
    have hfun : logPullback (fun u ↦ x u i) = fun t ↦ (logCurve x t).ofLp i := by
      ext t; exact (logCurve_coord x t i).symm
    rw [hfun]
    exact (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp _ hx
  rw [logStar_mulStarDeriv hdiff_i]
  congr 1
  ext t; exact (logCurve_coord x t i).symm

private lemma eventually_logCurve_vecMulStarDeriv_eq_deriv {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 1)
    {s : RStar} (hs : s ∈ I) :
    logCurve (vecMulStarDeriv x) =ᶠ[nhds (logStar s)] deriv (logCurve x) := by
  filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with t ht
  rcases ht with ⟨u, hu, rfl⟩
  have hx_u : DifferentiableAt ℝ (logCurve x) (logStar u) :=
    (hsmooth.differentiableOn one_ne_zero (logStar u) ⟨u, hu, rfl⟩).differentiableAt
      (hopen.mem_nhds ⟨u, hu, rfl⟩)
  rw [logCurve_logStar, toEuclidean_vecMulStarDeriv hx_u]

private lemma eventually_norm_deriv_logCurve_eq_one {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 1)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    ∀ᶠ t in nhds (logStar s), ‖deriv (logCurve x) t‖ = 1 := by
  filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with t ht
  rcases ht with ⟨u, hu, rfl⟩
  have hx_u : DifferentiableAt ℝ (logCurve x) (logStar u) :=
    (hsmooth.differentiableOn one_ne_zero (logStar u) ⟨u, hu, rfl⟩).differentiableAt
      (hopen.mem_nhds ⟨u, hu, rfl⟩)
  rw [← toEuclidean_vecMulStarDeriv hx_u, ← logStar_normStar_eq_norm, hunit u hu, logStar_oneStar]

theorem toEuclidean_vecMulStarDeriv2 {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    {s : RStar} (hs : s ∈ I) :
    toEuclidean (vecMulStarDeriv2 x s) = deriv (deriv (logCurve x)) (logStar s) := by
  have hev := eventually_logCurve_vecMulStarDeriv_eq_deriv hopen (hsmooth.of_le (by norm_num)) hs
  have hd_diff : DifferentiableAt ℝ (deriv (logCurve x)) (logStar s) := by
    have hcont : ContDiffAt ℝ 2 (logCurve x) (logStar s) :=
      hsmooth.contDiffAt (hopen.mem_nhds ⟨s, hs, rfl⟩)
    exact (hcont.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hderiv_diff : DifferentiableAt ℝ (logCurve (vecMulStarDeriv x)) (logStar s) :=
    hd_diff.congr_of_eventuallyEq hev
  rw [vecMulStarDeriv2_def, toEuclidean_vecMulStarDeriv hderiv_diff, hev.deriv_eq]

/-- Multiplicative open interval $(a, b)_* = \{s \in \mathbb{R}_* \mid \log a < \log s < \log b\}$.
-/
def mulIoo (a b : RStar) : Set RStar :=
  {s | logStar a < logStar s ∧ logStar s < logStar b}

theorem mem_mulIoo_iff (a b s : RStar) :
    s ∈ mulIoo a b ↔ logStar a < logStar s ∧ logStar s < logStar b := by rfl

@[simp]
theorem logStar_image_mulIoo (a b : RStar) :
    logStar '' mulIoo a b = Set.Ioo (logStar a) (logStar b) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro ht
    exact ⟨ofReal t, by simpa [mulIoo, logStar_ofReal] using ht, logStar_ofReal t⟩

theorem isOpen_logStar_mulIoo (a b : RStar) : IsOpen (logStar '' mulIoo a b) := by
  rw [logStar_image_mulIoo]
  exact isOpen_Ioo

theorem isRegularMulCurve_iff (x : RStar → EStar3) (I : Set RStar) :
    IsRegularMulCurve x I ↔ ∀ s ∈ I, vecMulStarDeriv x s ≠ vecZeroStar := by rfl

theorem mulArcLength_def (x : RStar → EStar3) (s₀ s : RStar) :
    mulArcLength x s₀ s = mulStarIntegral (fun u ↦ normStar (vecMulStarDeriv x u)) s₀ s := by rfl

theorem isUnitSpeedMulCurve_iff (x : RStar → EStar3) (I : Set RStar) :
    IsUnitSpeedMulCurve x I ↔ ∀ s ∈ I, normStar (vecMulStarDeriv x s) = oneStar := by rfl

theorem isUnitSpeedMulCurve_iff_logCurve {x : RStar → EStar3} {I : Set RStar}
    (hx : ∀ s ∈ I, DifferentiableAt ℝ (logCurve x) (logStar s)) :
    IsUnitSpeedMulCurve x I ↔ ∀ t ∈ logStar '' I, ‖deriv (logCurve x) t‖ = 1 := by
  constructor
  · intro hunit t ht
    rcases ht with ⟨s, hs, rfl⟩
    have h1 := hunit s hs
    rw [← logStar_inj, logStar_normStar_eq_norm, logStar_oneStar,
      toEuclidean_vecMulStarDeriv (hx s hs)] at h1
    exact h1
  · intro hunit s hs
    rw [← logStar_inj, logStar_normStar_eq_norm, logStar_oneStar,
      toEuclidean_vecMulStarDeriv (hx s hs)]
    exact hunit (logStar s) ⟨s, hs, rfl⟩

theorem mulTangent_eq_mulCurveTangent {x : RStar → EStar3} {I : Set RStar}
    (hsmooth : IsMulSmoothOn x I 1) (hopen : IsOpen (logStar '' I))
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    mulTangent x s = mulCurveTangent x s := by
  have hx : DifferentiableAt ℝ (logCurve x) (logStar s) :=
    (hsmooth.differentiableOn one_ne_zero (logStar s) ⟨s, hs, rfl⟩).differentiableAt
      (hopen.mem_nhds ⟨s, hs, rfl⟩)
  apply toEuclidean.injective
  rw [mulTangent_def, toEuclidean_vecMulStarDeriv hx, toEuclidean_mulCurveTangent,
    InnerProductGeometry.curveTangent_def]
  have hn : ‖deriv (logCurve x) (logStar s)‖ = 1 := by
    rw [← toEuclidean_vecMulStarDeriv hx, ← logStar_normStar_eq_norm, hunit s hs, logStar_oneStar]
  rw [hn, inv_one, one_smul]

theorem mulCurvature_eq_mulCurveCurvature {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    mulCurvature x s = mulCurveCurvature x s := by
  have hcont : ContDiffAt ℝ 2 (logCurve x) (logStar s) :=
    hsmooth.contDiffAt (hopen.mem_nhds ⟨s, hs, rfl⟩)
  have hev_unit :=
    eventually_norm_deriv_logCurve_eq_one hopen (hsmooth.of_le (by norm_num)) hunit hs
  apply logStar_injective
  rw [mulCurvature_def, logStar_normStar_eq_norm, toEuclidean_vecMulStarDeriv2 hopen hsmooth hs,
    logStar_mulCurveCurvature, InnerProductGeometry.frenetCurvature_of_unitSpeed hcont hev_unit]

theorem mulNormal_eq_mulCurveNormal {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    mulNormal x s = mulCurveNormal x s := by
  have hcont : ContDiffAt ℝ 2 (logCurve x) (logStar s) :=
    hsmooth.contDiffAt (hopen.mem_nhds ⟨s, hs, rfl⟩)
  have hev_unit :=
    eventually_norm_deriv_logCurve_eq_one hopen (hsmooth.of_le (by norm_num)) hunit hs
  apply toEuclidean.injective
  rw [mulNormal_def, toEuclidean_smulStar, logStar_invStar,
    toEuclidean_vecMulStarDeriv2 hopen hsmooth hs, toEuclidean_mulCurveNormal,
    InnerProductGeometry.principalNormal_def,
    InnerProductGeometry.curveNormalAccel_of_unitSpeed hcont hev_unit,
    mulCurvature_def, logStar_normStar_eq_norm, toEuclidean_vecMulStarDeriv2 hopen hsmooth hs]

theorem mulBinormal_eq_mulCurveBinormal {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    mulBinormal x s = mulCurveBinormal x s := by
  apply toEuclidean.injective
  rw [mulBinormal_def, toEuclidean_crossStar,
    mulTangent_eq_mulCurveTangent (hsmooth.of_le (by norm_num)) hopen hunit hs,
    mulNormal_eq_mulCurveNormal hopen hsmooth hunit hs,
    toEuclidean_mulCurveTangent, toEuclidean_mulCurveNormal, toEuclidean_mulCurveBinormal,
    InnerProductGeometry.curveBinormal_def]

private lemma frenetCurvature_logCurve_pos {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    0 < InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) := by
  have hne : InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) ≠ 0 := by
    intro h0
    apply hκ
    rw [mulCurvature_eq_mulCurveCurvature hopen hsmooth hunit hs]
    apply logStar_injective
    rw [logStar_mulCurveCurvature, h0, logStar_zeroStar]
  exact lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg _ _) hne.symm

theorem mulTorsion_eq_mulCurveTorsion {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 3)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    mulTorsion x s = mulCurveTorsion x s := by
  have hcont3 : ContDiffAt ℝ 3 (logCurve x) (logStar s) :=
    hsmooth.contDiffAt (hopen.mem_nhds ⟨s, hs, rfl⟩)
  have hκ_pos := frenetCurvature_logCurve_pos hopen (hsmooth.of_le (by norm_num)) hunit hs hκ
  obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp hκ_pos
  have hev_n : logCurve (mulNormal x) =ᶠ[nhds (logStar s)]
      InnerProductGeometry.principalNormal (logCurve x) := by
    filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with t ht
    rcases ht with ⟨u, hu, rfl⟩
    rw [logCurve_logStar, mulNormal_eq_mulCurveNormal hopen (hsmooth.of_le (by norm_num)) hunit hu,
      toEuclidean_mulCurveNormal]
  have hN_has := InnerProductGeometry.hasDerivAt_principalNormal hcont3 hreg hacc
  have hN_diff : DifferentiableAt ℝ (logCurve (mulNormal x)) (logStar s) :=
    hN_has.differentiableAt.congr_of_eventuallyEq hev_n
  have hspeed :=
    (eventually_norm_deriv_logCurve_eq_one hopen
      (hsmooth.of_le (by norm_num)) hunit hs).self_of_nhds
  have hfs := InnerProductGeometry.frenet_serret_equations hcont3 hreg hacc
  apply logStar_injective
  rw [mulTorsion_def, logStar_innerStar_eq_inner, toEuclidean_vecMulStarDeriv hN_diff,
    hev_n.deriv_eq, hfs.2.1, mulBinormal_eq_mulCurveBinormal hopen (hsmooth.of_le (by norm_num))
    hunit hs, toEuclidean_mulCurveBinormal, logStar_mulCurveTorsion, hspeed, one_mul, one_mul,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    InnerProductGeometry.inner_curveTangent_curveBinormal, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, InnerProductGeometry.norm_curveBinormal hreg hacc, one_pow, mul_one]

theorem mulTangent_isUnitStar {x : RStar → EStar3} {I : Set RStar}
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    IsUnitStar (mulTangent x s) := by
  rw [isUnitStar_iff_norm_toEuclidean, mulTangent_def, ← logStar_normStar_eq_norm, hunit s hs,
    logStar_oneStar]

theorem mulNormal_isUnitStar {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    IsUnitStar (mulNormal x s) := by
  rw [mulNormal_eq_mulCurveNormal hopen hsmooth hunit hs, isUnitStar_iff_norm_toEuclidean,
    toEuclidean_mulCurveNormal]
  exact InnerProductGeometry.norm_principalNormal
    (InnerProductGeometry.frenetCurvature_pos_iff.mp
      (frenetCurvature_logCurve_pos hopen hsmooth hunit hs hκ)).2

theorem mulBinormal_isUnitStar {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    IsUnitStar (mulBinormal x s) := by
  rw [mulBinormal_eq_mulCurveBinormal hopen hsmooth hunit hs, isUnitStar_iff_norm_toEuclidean,
    toEuclidean_mulCurveBinormal]
  have ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp
    (frenetCurvature_logCurve_pos hopen hsmooth hunit hs hκ)
  exact InnerProductGeometry.norm_curveBinormal hreg hacc

theorem mulTangent_orth_mulNormal {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    IsOrthogonalStar (mulTangent x s) (mulNormal x s) := by
  rw [mulTangent_eq_mulCurveTangent (hsmooth.of_le (by norm_num)) hopen hunit hs,
    mulNormal_eq_mulCurveNormal hopen hsmooth hunit hs, isOrthogonalStar_iff_inner_toEuclidean,
    toEuclidean_mulCurveTangent, toEuclidean_mulCurveNormal,
    InnerProductGeometry.inner_curveTangent_principalNormal]

theorem mulTangent_orth_mulBinormal {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    IsOrthogonalStar (mulTangent x s) (mulBinormal x s) := by
  rw [mulTangent_eq_mulCurveTangent (hsmooth.of_le (by norm_num)) hopen hunit hs,
    mulBinormal_eq_mulCurveBinormal hopen hsmooth hunit hs, isOrthogonalStar_iff_inner_toEuclidean,
    toEuclidean_mulCurveTangent, toEuclidean_mulCurveBinormal,
    InnerProductGeometry.inner_curveTangent_curveBinormal]

theorem mulNormal_orth_mulBinormal {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    IsOrthogonalStar (mulNormal x s) (mulBinormal x s) := by
  rw [mulNormal_eq_mulCurveNormal hopen hsmooth hunit hs,
    mulBinormal_eq_mulCurveBinormal hopen hsmooth hunit hs, isOrthogonalStar_iff_inner_toEuclidean,
    toEuclidean_mulCurveNormal, toEuclidean_mulCurveBinormal,
    InnerProductGeometry.inner_principalNormal_curveBinormal]

theorem crossStar_mulNormal_mulBinormal {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    crossStar (mulNormal x s) (mulBinormal x s) = mulTangent x s := by
  obtain ⟨_, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp
    (frenetCurvature_logCurve_pos hopen hsmooth hunit hs hκ)
  have hN := InnerProductGeometry.norm_principalNormal hacc
  apply toEuclidean.injective
  rw [mulNormal_eq_mulCurveNormal hopen hsmooth hunit hs,
    mulBinormal_eq_mulCurveBinormal hopen hsmooth hunit hs,
    mulTangent_eq_mulCurveTangent (hsmooth.of_le (by norm_num)) hopen hunit hs,
    toEuclidean_crossStar, toEuclidean_mulCurveNormal, toEuclidean_mulCurveBinormal,
    toEuclidean_mulCurveTangent, InnerProductGeometry.curveBinormal_def, WithLp.ofLp_toLp]
  ext i
  let T := (InnerProductGeometry.curveTangent (logCurve x) (logStar s)).ofLp
  let N := (InnerProductGeometry.principalNormal (logCurve x) (logStar s)).ofLp
  have hNN : N ⬝ᵥ N = 1 := by
    have h1 := real_inner_self_eq_norm_sq
      (InnerProductGeometry.principalNormal (logCurve x) (logStar s))
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hN, one_pow] at h1
    exact h1
  have hTN : T ⬝ᵥ N = 0 := by
    have h1 := InnerProductGeometry.inner_curveTangent_principalNormal (logCurve x) (logStar s)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
    exact h1
  have hcc := congrFun (cross_cross_eq_smul_sub_smul T N N) i
  have hanti : crossProduct N (crossProduct T N) i = -crossProduct (crossProduct T N) N i := by
    have := congrFun (cross_anticomm (crossProduct T N) N) i
    simpa [Pi.neg_apply] using this.symm
  dsimp only [WithLp.ofLp_toLp]
  change crossProduct N (crossProduct T N) i = T i
  rw [hanti, hcc]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hNN, hTN, zero_mul, one_mul,
    zero_sub, neg_neg]

theorem crossStar_mulBinormal_mulTangent {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    crossStar (mulBinormal x s) (mulTangent x s) = mulNormal x s := by
  obtain ⟨hreg, _⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp
    (frenetCurvature_logCurve_pos hopen hsmooth hunit hs hκ)
  have hT := InnerProductGeometry.norm_curveTangent hreg
  apply toEuclidean.injective
  rw [mulNormal_eq_mulCurveNormal hopen hsmooth hunit hs,
    mulBinormal_eq_mulCurveBinormal hopen hsmooth hunit hs,
    mulTangent_eq_mulCurveTangent (hsmooth.of_le (by norm_num)) hopen hunit hs,
    toEuclidean_crossStar, toEuclidean_mulCurveNormal, toEuclidean_mulCurveBinormal,
    toEuclidean_mulCurveTangent, InnerProductGeometry.curveBinormal_def, WithLp.ofLp_toLp]
  ext i
  let T := (InnerProductGeometry.curveTangent (logCurve x) (logStar s)).ofLp
  let N := (InnerProductGeometry.principalNormal (logCurve x) (logStar s)).ofLp
  have hTT : T ⬝ᵥ T = 1 := by
    have h1 := real_inner_self_eq_norm_sq
      (InnerProductGeometry.curveTangent (logCurve x) (logStar s))
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hT, one_pow] at h1
    exact h1
  have hNT : N ⬝ᵥ T = 0 := by
    have h1 := InnerProductGeometry.inner_principalNormal_curveTangent (logCurve x) (logStar s)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
    exact h1
  have hcc := congrFun (cross_cross_eq_smul_sub_smul T N T) i
  dsimp only [WithLp.ofLp_toLp]
  change crossProduct (crossProduct T N) T i = N i
  rw [hcc]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hTT, hNT, one_mul, zero_mul, sub_zero]

/-- First multiplicative Frenet-Serret formula (Section 3):
$\mathbf{t}^*(s) = \kappa(s) \cdot_* \mathbf{n}(s)$. -/
theorem vecMulStarDeriv_mulTangent {x : RStar → EStar3} {s : RStar}
    (hκ : mulCurvature x s ≠ zeroStar) :
    vecMulStarDeriv (mulTangent x) s = smulStar (mulCurvature x s) (mulNormal x s) := by
  have hlogκ : logStar (mulCurvature x s) ≠ 0 :=
    fun h ↦ hκ (logStar_eq_zero_iff.mp h)
  have htan : mulTangent x = vecMulStarDeriv x := funext (mulTangent_def x)
  apply toEuclidean.injective
  ext i
  rw [htan, ← vecMulStarDeriv2_def, mulNormal_def]
  simp only [toEuclidean_smulStar, toEuclidean_apply, PiLp.smul_apply, smul_eq_mul,
    logStar_invStar]
  field_simp [hlogκ]

/-- Second multiplicative Frenet-Serret formula (Section 3):
$\mathbf{n}^*(s) = -_* \kappa(s) \cdot_* \mathbf{t}(s) +_* \tau(s) \cdot_* \mathbf{b}(s)$. -/
theorem vecMulStarDeriv_mulNormal {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 3)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    vecMulStarDeriv (mulNormal x) s =
      vecAddStar (vecNegStar (smulStar (mulCurvature x s) (mulTangent x s)))
        (smulStar (mulTorsion x s) (mulBinormal x s)) := by
  have hcont3 : ContDiffAt ℝ 3 (logCurve x) (logStar s) :=
    hsmooth.contDiffAt (hopen.mem_nhds ⟨s, hs, rfl⟩)
  obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp
    (frenetCurvature_logCurve_pos hopen (hsmooth.of_le (by norm_num)) hunit hs hκ)
  have hev_n : logCurve (mulNormal x) =ᶠ[nhds (logStar s)]
      InnerProductGeometry.principalNormal (logCurve x) := by
    filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with t ht
    rcases ht with ⟨u, hu, rfl⟩
    rw [logCurve_logStar, mulNormal_eq_mulCurveNormal hopen (hsmooth.of_le (by norm_num)) hunit hu,
      toEuclidean_mulCurveNormal]
  have hN_has := InnerProductGeometry.hasDerivAt_principalNormal hcont3 hreg hacc
  have hN_diff : DifferentiableAt ℝ (logCurve (mulNormal x)) (logStar s) :=
    hN_has.differentiableAt.congr_of_eventuallyEq hev_n
  have hspeed :=
    (eventually_norm_deriv_logCurve_eq_one hopen
      (hsmooth.of_le (by norm_num)) hunit hs).self_of_nhds
  have hfs := InnerProductGeometry.frenet_serret_equations hcont3 hreg hacc
  apply toEuclidean.injective
  rw [toEuclidean_vecMulStarDeriv hN_diff, hev_n.deriv_eq, hfs.2.1, toEuclidean_vecAddStar,
    toEuclidean_vecNegStar, toEuclidean_smulStar, toEuclidean_smulStar,
    mulCurvature_eq_mulCurveCurvature hopen (hsmooth.of_le (by norm_num)) hunit hs,
    mulTorsion_eq_mulCurveTorsion hopen hsmooth hunit hs hκ,
    mulTangent_eq_mulCurveTangent (hsmooth.of_le (by norm_num)) hopen hunit hs,
    mulBinormal_eq_mulCurveBinormal hopen (hsmooth.of_le (by norm_num)) hunit hs,
    logStar_mulCurveCurvature, logStar_mulCurveTorsion, toEuclidean_mulCurveTangent,
    toEuclidean_mulCurveBinormal, hspeed, one_mul, one_mul, neg_smul]

/-- Third multiplicative Frenet-Serret formula (Section 3):
$\mathbf{b}^*(s) = -_* \tau(s) \cdot_* \mathbf{n}(s)$. -/
theorem vecMulStarDeriv_mulBinormal {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 3)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    vecMulStarDeriv (mulBinormal x) s =
      vecNegStar (smulStar (mulTorsion x s) (mulNormal x s)) := by
  have hcont3 : ContDiffAt ℝ 3 (logCurve x) (logStar s) :=
    hsmooth.contDiffAt (hopen.mem_nhds ⟨s, hs, rfl⟩)
  obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp
    (frenetCurvature_logCurve_pos hopen (hsmooth.of_le (by norm_num)) hunit hs hκ)
  have hev_b : logCurve (mulBinormal x) =ᶠ[nhds (logStar s)]
      InnerProductGeometry.curveBinormal (logCurve x) := by
    filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with t ht
    rcases ht with ⟨u, hu, rfl⟩
    rw [logCurve_logStar,
      mulBinormal_eq_mulCurveBinormal hopen (hsmooth.of_le (by norm_num)) hunit hu,
      toEuclidean_mulCurveBinormal]
  have hB_has := InnerProductGeometry.hasDerivAt_curveBinormal hcont3 hreg hacc
  have hB_diff : DifferentiableAt ℝ (logCurve (mulBinormal x)) (logStar s) :=
    hB_has.differentiableAt.congr_of_eventuallyEq hev_b
  have hspeed :=
    (eventually_norm_deriv_logCurve_eq_one hopen
      (hsmooth.of_le (by norm_num)) hunit hs).self_of_nhds
  have hfs := InnerProductGeometry.frenet_serret_equations hcont3 hreg hacc
  apply toEuclidean.injective
  rw [toEuclidean_vecMulStarDeriv hB_diff, hev_b.deriv_eq, hfs.2.2, toEuclidean_vecNegStar,
    toEuclidean_smulStar, mulTorsion_eq_mulCurveTorsion hopen hsmooth hunit hs hκ,
    mulNormal_eq_mulCurveNormal hopen (hsmooth.of_le (by norm_num)) hunit hs,
    logStar_mulCurveTorsion, toEuclidean_mulCurveNormal, hspeed, one_mul, neg_smul]

end CurvesAndFrenet

section Reparameterization

/-- Under an orientation-preserving reparameterization $\gamma \circ \varphi$ ($\varphi'(t) > 0$),
the speed multiplies by $\varphi'(t)$. -/
theorem deriv_comp_of_pos_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ (φ t)) (hφ : DifferentiableAt ℝ φ t) :
    deriv (γ ∘ φ) t = deriv φ t • deriv γ (φ t) :=
  (hγ.hasDerivAt.scomp t hφ.hasDerivAt).deriv

/-- Under an orientation-preserving reparameterization ($\varphi'(t) > 0$), the unit tangent
`curveTangent` is invariant. -/
theorem curveTangent_comp_of_pos_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ (φ t)) (hφ : DifferentiableAt ℝ φ t) (hφ_pos : 0 < deriv φ t) :
    InnerProductGeometry.curveTangent (γ ∘ φ) t =
      InnerProductGeometry.curveTangent γ (φ t) := by
  rw [InnerProductGeometry.curveTangent_def, InnerProductGeometry.curveTangent_def,
    deriv_comp_of_pos_deriv hγ hφ, norm_smul, Real.norm_eq_abs, abs_of_pos hφ_pos,
    _root_.mul_inv_rev, smul_smul]
  congr 1
  field_simp [hφ_pos.ne']

private lemma curveNormalAccel_comp_of_pos_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ}
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hγ : ContDiffOn ℝ 2 γ V)
    (hφ : ContDiffOn ℝ 2 φ U) (hmaps : Set.MapsTo φ U V)
    (hφ_pos : ∀ s ∈ U, 0 < deriv φ s) {t : ℝ} (ht : t ∈ U) (hreg : deriv γ (φ t) ≠ 0) :
    InnerProductGeometry.curveNormalAccel (γ ∘ φ) t =
      (deriv φ t ^ 2) • InnerProductGeometry.curveNormalAccel γ (φ t) := by
  have hγ_at : ContDiffAt ℝ 2 γ (φ t) := hγ.contDiffAt (hV.mem_nhds (hmaps ht))
  have hφ_at : ContDiffAt ℝ 2 φ t := hφ.contDiffAt (hU.mem_nhds ht)
  have hφ_diff : DifferentiableAt ℝ φ t := hφ_at.differentiableAt (by norm_num)
  have hγ_diff : DifferentiableAt ℝ γ (φ t) := hγ_at.differentiableAt (by norm_num)
  have hdγ_diff : DifferentiableAt ℝ (deriv γ) (φ t) :=
    (hγ_at.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdφ_diff : DifferentiableAt ℝ (deriv φ) t :=
    (hφ_at.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_ev : deriv (γ ∘ φ) =ᶠ[nhds t] fun s ↦ deriv φ s • deriv γ (φ s) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact deriv_comp_of_pos_deriv
      ((hγ.contDiffAt (hV.mem_nhds (hmaps hs))).differentiableAt (by norm_num))
      ((hφ.contDiffAt (hU.mem_nhds hs)).differentiableAt (by norm_num))
  have hdd_has : HasDerivAt (fun s ↦ deriv φ s • deriv γ (φ s))
      (deriv (deriv φ) t • deriv γ (φ t) +
        deriv φ t • (deriv φ t • deriv (deriv γ) (φ t))) t :=
    (hdφ_diff.hasDerivAt.smul (hdγ_diff.hasDerivAt.scomp t hφ_diff.hasDerivAt)).congr_deriv
      (add_comm _ _)
  have hdd_eq : deriv (deriv (γ ∘ φ)) t =
      deriv (deriv φ) t • deriv γ (φ t) + (deriv φ t ^ 2) • deriv (deriv γ) (φ t) := by
    rw [hd_ev.deriv_eq, hdd_has.deriv, smul_smul, sq]
  have hd_eq : deriv (γ ∘ φ) t = deriv φ t • deriv γ (φ t) :=
    deriv_comp_of_pos_deriv hγ_diff hφ_diff
  have ha : 0 < deriv φ t := hφ_pos t ht
  have hv : ‖deriv γ (φ t)‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [InnerProductGeometry.curveNormalAccel_def, InnerProductGeometry.curveNormalAccel_def,
    hd_eq, hdd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, smul_sub, smul_smul, smul_smul]
  have hc1 : (deriv φ t ^ 2 * ‖deriv γ (φ t)‖ ^ 2)⁻¹ *
      (deriv (deriv φ) t * (deriv φ t * ‖deriv γ (φ t)‖ ^ 2) +
        deriv φ t ^ 2 * (deriv φ t * ⟪deriv (deriv γ) (φ t), deriv γ (φ t)⟫)) *
      deriv φ t =
      deriv (deriv φ) t +
        deriv φ t ^ 2 * ((‖deriv γ (φ t)‖ ^ 2)⁻¹ * ⟪deriv (deriv γ) (φ t), deriv γ (φ t)⟫) := by
    field_simp [ha.ne', hv]
  rw [hc1, add_smul, smul_smul, smul_smul]
  simp only [mul_assoc]
  abel_nf

private lemma principalNormal_comp_of_pos_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ}
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hγ : ContDiffOn ℝ 2 γ V)
    (hφ : ContDiffOn ℝ 2 φ U) (hmaps : Set.MapsTo φ U V)
    (hφ_pos : ∀ s ∈ U, 0 < deriv φ s) {t : ℝ} (ht : t ∈ U) (hreg : deriv γ (φ t) ≠ 0) :
    InnerProductGeometry.principalNormal (γ ∘ φ) t =
      InnerProductGeometry.principalNormal γ (φ t) := by
  have ha : 0 < deriv φ t := hφ_pos t ht
  have hnorm_acc := curveNormalAccel_comp_of_pos_deriv hU hV hγ hφ hmaps hφ_pos ht hreg
  rw [InnerProductGeometry.principalNormal_def, InnerProductGeometry.principalNormal_def,
    hnorm_acc, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ha 2), _root_.mul_inv_rev,
    smul_smul]
  congr 1
  field_simp [ha.ne']

/-- Reparameterization invariance of `frenetCurvature`, `principalNormal`, `curveBinormal`, and
`frenetTorsion` under an orientation-preserving $C^3$ reparameterization $\varphi$ ($\varphi' > 0$).
-/
theorem frenet_comp_of_pos_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hγ : ContDiffOn ℝ 3 γ V) (hφ : ContDiffOn ℝ 3 φ U)
    (hmaps : Set.MapsTo φ U V) (hφ_pos : ∀ s ∈ U, 0 < deriv φ s) {t : ℝ} (ht : t ∈ U)
    (hreg : deriv γ (φ t) ≠ 0) (hacc : InnerProductGeometry.curveNormalAccel γ (φ t) ≠ 0) :
    InnerProductGeometry.frenetCurvature (γ ∘ φ) t =
        InnerProductGeometry.frenetCurvature γ (φ t) ∧
      InnerProductGeometry.principalNormal (γ ∘ φ) t =
        InnerProductGeometry.principalNormal γ (φ t) ∧
      InnerProductGeometry.curveBinormal (γ ∘ φ) t =
        InnerProductGeometry.curveBinormal γ (φ t) ∧
      InnerProductGeometry.frenetTorsion (γ ∘ φ) t =
        InnerProductGeometry.frenetTorsion γ (φ t) := by
  have hγ_at : ContDiffAt ℝ 3 γ (φ t) := hγ.contDiffAt (hV.mem_nhds (hmaps ht))
  have hφ_at : ContDiffAt ℝ 3 φ t := hφ.contDiffAt (hU.mem_nhds ht)
  have hφ_diff : DifferentiableAt ℝ φ t := hφ_at.differentiableAt (by norm_num)
  have hγ_diff : DifferentiableAt ℝ γ (φ t) := hγ_at.differentiableAt (by norm_num)
  have hdγ_at : ContDiffAt ℝ 2 (deriv γ) (φ t) := hγ_at.derivWithin (m := 2) (by norm_num)
  have hd_eq : deriv (γ ∘ φ) t = deriv φ t • deriv γ (φ t) :=
    deriv_comp_of_pos_deriv hγ_diff hφ_diff
  have ha : 0 < deriv φ t := hφ_pos t ht
  have hnorm_acc := curveNormalAccel_comp_of_pos_deriv hU hV (hγ.of_le (by norm_num))
    (hφ.of_le (by norm_num)) hmaps hφ_pos ht hreg
  have hκ_eq : InnerProductGeometry.frenetCurvature (γ ∘ φ) t =
      InnerProductGeometry.frenetCurvature γ (φ t) := by
    rw [InnerProductGeometry.frenetCurvature_def, InnerProductGeometry.frenetCurvature_def,
      hd_eq, hnorm_acc, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos (pow_pos ha 2), mul_pow]
    field_simp [ha.ne']
  have hN_eq := principalNormal_comp_of_pos_deriv hU hV (hγ.of_le (by norm_num))
    (hφ.of_le (by norm_num)) hmaps hφ_pos ht hreg
  have hB_eq : InnerProductGeometry.curveBinormal (γ ∘ φ) t =
      InnerProductGeometry.curveBinormal γ (φ t) := by
    rw [InnerProductGeometry.curveBinormal_def, InnerProductGeometry.curveBinormal_def,
      curveTangent_comp_of_pos_deriv hγ_diff hφ_diff ha, hN_eq]
  have hB_ev : InnerProductGeometry.curveBinormal (γ ∘ φ) =ᶠ[nhds t]
      fun s ↦ InnerProductGeometry.curveBinormal γ (φ s) := by
    have hreg_ev : ∀ᶠ s in nhds t, deriv γ (φ s) ≠ 0 :=
      (hdγ_at.continuousAt.comp hφ_diff.continuousAt).eventually_ne hreg
    filter_upwards [hU.mem_nhds ht, hreg_ev] with s hsU hsreg
    have hφs : DifferentiableAt ℝ φ s :=
      (hφ.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by norm_num)
    have hγs : DifferentiableAt ℝ γ (φ s) :=
      (hγ.contDiffAt (hV.mem_nhds (hmaps hsU))).differentiableAt (by norm_num)
    have hN_s := principalNormal_comp_of_pos_deriv hU hV (hγ.of_le (by norm_num))
      (hφ.of_le (by norm_num)) hmaps hφ_pos hsU hsreg
    rw [InnerProductGeometry.curveBinormal_def, InnerProductGeometry.curveBinormal_def,
      curveTangent_comp_of_pos_deriv hγs hφs (hφ_pos s hsU), hN_s]
  have hB_diff : DifferentiableAt ℝ (InnerProductGeometry.curveBinormal γ) (φ t) :=
    (InnerProductGeometry.hasDerivAt_curveBinormal hγ_at hreg hacc).differentiableAt
  have hB_comp : deriv (fun s ↦ InnerProductGeometry.curveBinormal γ (φ s)) t =
      deriv φ t • deriv (InnerProductGeometry.curveBinormal γ) (φ t) :=
    (hB_diff.hasDerivAt.scomp t hφ_diff.hasDerivAt).deriv
  have hτ_eq : InnerProductGeometry.frenetTorsion (γ ∘ φ) t =
      InnerProductGeometry.frenetTorsion γ (φ t) := by
    rw [InnerProductGeometry.frenetTorsion_def, InnerProductGeometry.frenetTorsion_def,
      hB_ev.deriv_eq, hB_comp, hd_eq, hN_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      real_inner_smul_left]
    field_simp [ha.ne']
  exact ⟨hκ_eq, hN_eq, hB_eq, hτ_eq⟩

end Reparameterization

end Papers.arxiv_2403_11282
