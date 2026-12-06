module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Panos Giannopoulos,
   "Searching in Euclidean Spaces with Predictions", arXiv:2408.04964,
   https://arxiv.org/abs/2408.04964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Searching in Euclidean Spaces with Predictions — Core Definitions

Core mathematical definitions for the formalization of Sergio Cabello and Panos Giannopoulos,
"Searching in Euclidean Spaces with Predictions" (`arXiv:2408.04964`).

## Main definitions

* `Papers.arxiv_2408_04964.sphericalShell`: the closed spherical shell `S(p, r₁, r₂)`.
* `Papers.arxiv_2408_04964.IsCPrediction`: a `c`-prediction function `λ ∈ Λ(t, c)` satisfying
  `|pt| ≤ λ(p) ≤ c · |pt|` for all `p ∈ ℝ^d` (`main.tex:150-156`, Equation (1)).
* `Papers.arxiv_2408_04964.IsOpenCPrediction`: an open `c`-prediction (`main.tex:505-514`).
* `Papers.arxiv_2408_04964.IsCPredictionFamily` and `Papers.arxiv_2408_04964.IsPrediction`:
  the family `⋃ t, Λ(t, c)` of `c`-predictions and the family of all predictions across `c ≥ 1`.
* `Papers.arxiv_2408_04964.IsEpsNet`: an `ε`-net for a closed Euclidean ball `B(p, r)`
  (`main.tex:374-383`).
* `Papers.arxiv_2408_04964.pathLength`: the Euclidean arc length `eVariationOn π univ` of a
  continuous path `π : C(unitInterval, EuclideanSpace ℝ (Fin d))`.
* `Papers.arxiv_2408_04964.SearchStrategy`: deterministic online (prefix-causal) search
  strategies in `ℝ^d` defined on a family `P` of prediction functions (`main.tex:168-189`).
* `Papers.arxiv_2408_04964.SearchStrategy.IsCompetitive` and
  `Papers.arxiv_2408_04964.SearchStrategy.IsUnknownCCompetitive`: competitive ratio predicates
  for the known-`c` and unknown-`c` regimes (`main.tex:184-189`).
-/

public section

namespace Papers.arxiv_2408_04964

open scoped ENNReal unitInterval

/-- The closed spherical shell `S(p, r₁, r₂) = { q ∈ ℝ^d | r₁ ≤ |pq| ≤ r₂ }`
(`main.tex:320-321`). -/
def sphericalShell {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { q | r₁ ≤ dist p q ∧ dist p q ≤ r₂ }

/-- Membership characterization for `sphericalShell`. -/
theorem mem_sphericalShell {d : ℕ} {p q : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} :
    q ∈ sphericalShell p r₁ r₂ ↔ r₁ ≤ dist p q ∧ dist p q ≤ r₂ :=
  Iff.rfl

/-- A spherical shell is closed in `ℝ^d`. -/
theorem isClosed_sphericalShell {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ) :
    IsClosed (sphericalShell p r₁ r₂) := by
  have h1 : IsClosed { q : EuclideanSpace ℝ (Fin d) | r₁ ≤ dist p q } :=
    isClosed_le continuous_const (continuous_const.dist continuous_id)
  have h2 : IsClosed { q : EuclideanSpace ℝ (Fin d) | dist p q ≤ r₂ } :=
    isClosed_le (continuous_const.dist continuous_id) continuous_const
  exact h1.inter h2

/-- A spherical shell is compact in `ℝ^d`. -/
theorem isCompact_sphericalShell {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ) :
    IsCompact (sphericalShell p r₁ r₂) := by
  refine (isCompact_closedBall p r₂).of_isClosed_subset (isClosed_sphericalShell p r₁ r₂) ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_comm]
  exact hq.2

/-- A function `f : ℝ^d → ℝ` is a `c`-prediction for target `t ∈ ℝ^d` if
`∀ p, dist p t ≤ f p ≤ c * dist p t` (`main.tex:150-156`, Equation (1)). -/
def IsCPrediction {d : ℕ} (c : ℝ) (t : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ p, dist p t ≤ f p ∧ f p ≤ c * dist p t

/-- Characterization of `IsCPrediction`. -/
theorem isCPrediction_iff {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCPrediction c t f ↔ ∀ p, dist p t ≤ f p ∧ f p ≤ c * dist p t :=
  Iff.rfl

/-- Lower bound `dist p t ≤ f p` for a `c`-prediction. -/
theorem IsCPrediction.dist_le {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f)
    (p : EuclideanSpace ℝ (Fin d)) :
    dist p t ≤ f p :=
  (hf p).1

/-- Upper bound `f p ≤ c * dist p t` for a `c`-prediction. -/
theorem IsCPrediction.le_mul_dist {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f)
    (p : EuclideanSpace ℝ (Fin d)) :
    f p ≤ c * dist p t :=
  (hf p).2

/-- Every `c`-prediction is nonnegative everywhere. -/
theorem IsCPrediction.nonneg {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f)
    (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ f p :=
  dist_nonneg.trans (hf p).1

/-- Every `c`-prediction vanishes at the target `t`. -/
theorem IsCPrediction.apply_target {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f) :
    f t = 0 := by
  have h := hf t
  rw [dist_self, mul_zero] at h
  exact le_antisymm h.2 h.1

/-- A `c`-prediction vanishes only at the target `t` (`main.tex:171-172`). -/
theorem IsCPrediction.apply_eq_zero_iff {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f)
    (p : EuclideanSpace ℝ (Fin d)) :
    f p = 0 ↔ p = t := by
  constructor
  · intro hp
    have hle : dist p t ≤ 0 := hp ▸ (hf p).1
    exact dist_le_zero.mp hle
  · rintro rfl
    exact hf.apply_target

/-- A `c`-prediction locates the target inside `S(p, f(p)/c, f(p))` for `c > 0`
(`main.tex:322-325`). -/
theorem IsCPrediction.target_mem_sphericalShell {d : ℕ} {c : ℝ} (hc : 0 < c)
    {t : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsCPrediction c t f) (p : EuclideanSpace ℝ (Fin d)) :
    t ∈ sphericalShell p (f p / c) (f p) := by
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hc, mul_comm]
    exact (hf p).2
  · exact (hf p).1

/-- Any `c`-prediction for `t` is also a `c'`-prediction whenever `c ≤ c'`. -/
theorem IsCPrediction.mono {d : ℕ} {c c' : ℝ} (hcc' : c ≤ c') {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f) :
    IsCPrediction c' t f := fun p =>
  ⟨(hf p).1, (hf p).2.trans (mul_le_mul_of_nonneg_right hcc' dist_nonneg)⟩

/-- For `1`-predictions, `f p` is the exact Euclidean distance `dist p t` (`main.tex:158`). -/
theorem IsCPrediction.eq_dist_of_one {d : ℕ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction 1 t f)
    (p : EuclideanSpace ℝ (Fin d)) :
    f p = dist p t := by
  have h := hf p
  rw [one_mul] at h
  exact le_antisymm h.2 h.1

/-- An open `c`-prediction for target `t` satisfies strict inequalities
`dist p t < f p < c * dist p t` at every `p ≠ t` (`main.tex:505-514`). -/
def IsOpenCPrediction {d : ℕ} (c : ℝ) (t : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsCPrediction c t f ∧ ∀ p, p ≠ t → dist p t < f p ∧ f p < c * dist p t

/-- Characterization of `IsOpenCPrediction`. -/
theorem isOpenCPrediction_iff {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsOpenCPrediction c t f ↔
      IsCPrediction c t f ∧ ∀ p, p ≠ t → dist p t < f p ∧ f p < c * dist p t :=
  Iff.rfl

/-- An open `c`-prediction is in particular a `c`-prediction. -/
theorem IsOpenCPrediction.toCPrediction {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsOpenCPrediction c t f) :
    IsCPrediction c t f :=
  hf.1

/-- Strict lower bound `dist p t < f p` away from `t` for an open `c`-prediction. -/
theorem IsOpenCPrediction.dist_lt {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsOpenCPrediction c t f)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ t) :
    dist p t < f p :=
  (hf.2 p hp).1

/-- Strict upper bound `f p < c * dist p t` away from `t` for an open `c`-prediction. -/
theorem IsOpenCPrediction.lt_mul_dist {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsOpenCPrediction c t f)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ t) :
    f p < c * dist p t :=
  (hf.2 p hp).2

/-- The family `⋃ t ∈ ℝ^d, Λ(t, c)` of all `c`-prediction functions (`main.tex:182`). -/
def IsCPredictionFamily {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ t, IsCPrediction c t f

/-- Characterization of `IsCPredictionFamily`. -/
theorem isCPredictionFamily_iff {d : ℕ} {c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCPredictionFamily c f ↔ ∃ t, IsCPrediction c t f :=
  Iff.rfl

/-- The family of all valid prediction functions (for some unknown prediction factor `c ≥ 1` and
unknown target `t ∈ ℝ^d`). -/
def IsPrediction {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ c, 1 ≤ c ∧ ∃ t, IsCPrediction c t f

/-- Characterization of `IsPrediction`. -/
theorem isPrediction_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPrediction f ↔ ∃ c, 1 ≤ c ∧ ∃ t, IsCPrediction c t f :=
  Iff.rfl

/-- Every `c`-prediction with `c ≥ 1` belongs to `IsPrediction`. -/
theorem IsCPrediction.isPrediction {d : ℕ} {c : ℝ} (hc : 1 ≤ c) {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f) :
    IsPrediction f :=
  ⟨c, hc, t, hf⟩

/-- Every `c`-prediction for `t` belongs to `IsCPredictionFamily c`. -/
theorem IsCPrediction.mem_family {d : ℕ} {c : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f) :
    IsCPredictionFamily c f :=
  ⟨t, hf⟩

/-- Every member of `IsCPredictionFamily c` with `1 ≤ c` belongs to `IsPrediction`. -/
theorem IsCPredictionFamily.isPrediction {d : ℕ} {c : ℝ} (hc : 1 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPredictionFamily c f) :
    IsPrediction f :=
  let ⟨t, ht⟩ := hf
  ⟨c, hc, t, ht⟩

/-- An `ε`-net for the closed ball `B(p, r)` in `ℝ^d` is a finite subset `N ⊆ B(p, r)` such that
(i) every point of `B(p, r)` is within distance `ε` of some point of `N`, and
(ii) any two distinct points of `N` are at distance at least `ε` (`main.tex:374-383`). -/
def IsEpsNet {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (N : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ q ∈ N, q ∈ Metric.closedBall p r) ∧
  (∀ x ∈ Metric.closedBall p r, ∃ q ∈ N, dist x q ≤ ε) ∧
  (∀ q₁ ∈ N, ∀ q₂ ∈ N, q₁ ≠ q₂ → ε ≤ dist q₁ q₂)

/-- Characterization of `IsEpsNet`. -/
theorem isEpsNet_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} {r ε : ℝ}
    {N : Finset (EuclideanSpace ℝ (Fin d))} :
    IsEpsNet p r ε N ↔
      (∀ q ∈ N, q ∈ Metric.closedBall p r) ∧
      (∀ x ∈ Metric.closedBall p r, ∃ q ∈ N, dist x q ≤ ε) ∧
      (∀ q₁ ∈ N, ∀ q₂ ∈ N, q₁ ≠ q₂ → ε ≤ dist q₁ q₂) :=
  Iff.rfl

/-- Every point of an `ε`-net for `B(p, r)` lies in `B(p, r)`. -/
theorem IsEpsNet.mem_closedBall {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} {r ε : ℝ}
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hN : IsEpsNet p r ε N)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ N) :
    q ∈ Metric.closedBall p r :=
  hN.1 q hq

/-- Every point of `B(p, r)` is within distance `ε` of some point of an `ε`-net. -/
theorem IsEpsNet.exists_dist_le {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} {r ε : ℝ}
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hN : IsEpsNet p r ε N)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall p r) :
    ∃ q ∈ N, dist x q ≤ ε :=
  hN.2.1 x hx

/-- Distinct points of an `ε`-net are at distance at least `ε`. -/
theorem IsEpsNet.separated {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} {r ε : ℝ}
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hN : IsEpsNet p r ε N)
    {q₁ q₂ : EuclideanSpace ℝ (Fin d)} (hq₁ : q₁ ∈ N) (hq₂ : q₂ ∈ N) (hne : q₁ ≠ q₂) :
    ε ≤ dist q₁ q₂ :=
  hN.2.2 q₁ hq₁ q₂ hq₂ hne

/-- The Euclidean arc length of a continuous path `π : [0, 1] → ℝ^d`, formalized via its
extended total variation `eVariationOn π Set.univ : ℝ≥0∞` (`main.tex:143, 355`). -/
noncomputable def pathLength {d : ℕ} (π : C(I, EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  eVariationOn π Set.univ

/-- Express `pathLength` as `eVariationOn`. -/
theorem pathLength_eq_eVariationOn {d : ℕ} (π : C(I, EuclideanSpace ℝ (Fin d))) :
    pathLength π = eVariationOn π Set.univ := by
  rfl

/-- The length of a path is at least the Euclidean distance between any two of its points. -/
theorem edist_le_pathLength {d : ℕ} (π : C(I, EuclideanSpace ℝ (Fin d))) (s t : I) :
    edist (π s) (π t) ≤ pathLength π :=
  eVariationOn.edist_le π (Set.mem_univ s) (Set.mem_univ t)

/-- The length of a path is at least the distance between its endpoints. -/
theorem dist_endpoints_le_pathLength {d : ℕ} (π : C(I, EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal (dist (π 0) (π 1)) ≤ pathLength π := by
  rw [← edist_dist]
  exact edist_le_pathLength π 0 1

/-- The length of a constant path is `0`. -/
@[simp]
theorem pathLength_const {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    pathLength (ContinuousMap.const I p) = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup_le fun ⟨n, u, _, _⟩ => ?_
  simp

/-- A deterministic online search strategy in `ℝ^d` defined on a family `P` of prediction
functions (`main.tex:168-189`). It maps each prediction function `f` in `P` to a continuous path
`π : [0, 1] → ℝ^d` starting at the origin `0`, satisfying delayed (right-open) online prefix
causality: if two prediction functions agree at all points visited along `path f hf` up to any
time `s < 1`, then there exists `δ > 0` such that the strategy produces the exact same trajectory
on `[0, s + δ]` for both functions. -/
@[ext]
structure SearchStrategy (d : ℕ) (P : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop) where
  /-- The continuous search path executed on a prediction function `f` satisfying `P f`. -/
  path : (f : EuclideanSpace ℝ (Fin d) → ℝ) → P f → C(I, EuclideanSpace ℝ (Fin d))
  /-- Every search path starts at the origin `0`. -/
  start_zero : ∀ f (hf : P f), path f hf 0 = 0
  /-- Delayed (right-open) online prefix causality (non-anticipativity). -/
  causal : ∀ f (hf : P f) g (hg : P g) (s : I), (s : ℝ) < 1 →
    (∀ u ≤ s, f (path f hf u) = g (path f hf u)) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : I, (u : ℝ) ≤ (s : ℝ) + δ → path f hf u = path g hg u

/-- Restricting a search strategy from a larger prediction family `Q` to a sub-family `P`. -/
def SearchStrategy.restrict {d : ℕ} {P Q : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop}
    (S : SearchStrategy d Q) (hPQ : ∀ f, P f → Q f) : SearchStrategy d P where
  path f hf := S.path f (hPQ f hf)
  start_zero f hf := S.start_zero f (hPQ f hf)
  causal f hf g hg s hs hfg := S.causal f (hPQ f hf) g (hPQ g hg) s hs hfg

/-- Evaluation of a restricted search strategy. -/
@[simp]
theorem SearchStrategy.restrict_path {d : ℕ} {P Q : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop}
    (S : SearchStrategy d Q) (hPQ : ∀ f, P f → Q f)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : P f) :
    (S.restrict hPQ).path f hf = S.path f (hPQ f hf) := by rfl

/-- Two continuous paths on `[0, 1]` that agree on `[0, 1)` also agree at `1`. -/
theorem eq_at_one_of_eq_lt_one {d : ℕ}
    {π₁ π₂ : C(I, EuclideanSpace ℝ (Fin d))}
    (h : ∀ u : I, (u : ℝ) < 1 → π₁ u = π₂ u) :
    π₁ 1 = π₂ 1 := by
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hcont₁ :=
    (Metric.continuousAt_iff.mp (π₁.continuous.continuousAt (x := 1))) (ε / 2) (half_pos hε)
  have hcont₂ :=
    (Metric.continuousAt_iff.mp (π₂.continuous.continuousAt (x := 1))) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hcont₁
  obtain ⟨δ₂, hδ₂, h₂⟩ := hcont₂
  let δ := min (min δ₁ δ₂) 1 / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]
    linarith [min_le_right (min δ₁ δ₂) 1]
  let v : I := ⟨1 - δ, by constructor <;> linarith⟩
  have hv_lt1 : (v : ℝ) < 1 := by change 1 - δ < 1; linarith
  have hv_eq : π₁ v = π₂ v := h v hv_lt1
  have hdist_v1 : dist v (1 : I) = δ := by
    change |(1 - δ) - 1| = δ
    rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
  have hv₁ : dist (π₁ v) (π₁ 1) < ε / 2 := h₁ (by
    rw [hdist_v1]
    have : δ < min δ₁ δ₂ := by
      dsimp [δ]
      have hpos : 0 < min (min δ₁ δ₂) 1 := lt_min (lt_min hδ₁ hδ₂) zero_lt_one
      linarith [min_le_left (min δ₁ δ₂) 1]
    exact this.trans_le (min_le_left δ₁ δ₂))
  have hv₂ : dist (π₂ v) (π₂ 1) < ε / 2 := h₂ (by
    rw [hdist_v1]
    have : δ < min δ₁ δ₂ := by
      dsimp [δ]
      have hpos : 0 < min (min δ₁ δ₂) 1 := lt_min (lt_min hδ₁ hδ₂) zero_lt_one
      linarith [min_le_left (min δ₁ δ₂) 1]
    exact this.trans_le (min_le_right δ₁ δ₂))
  have htri := dist_triangle (π₁ 1) (π₁ v) (π₂ 1)
  rw [dist_comm (π₁ 1) (π₁ v), hv_eq] at htri
  rw [hv_eq] at hv₁
  linarith

/-- Closed-prefix causality for all `s : I` (including `s = 1` by continuity), derived from
right-open prefix causality `SearchStrategy.causal`. -/
theorem SearchStrategy.causal_le {d : ℕ} {P : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop}
    (S : SearchStrategy d P) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : P f)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : P g) (s : I)
    (hfg : ∀ u ≤ s, f (S.path f hf u) = g (S.path f hf u)) :
    ∀ u ≤ s, S.path f hf u = S.path g hg u := by
  have hlt : ∀ t : I, (t : ℝ) < 1 → t ≤ s → S.path f hf t = S.path g hg t := by
    intro t ht1 hts
    obtain ⟨δ, hδ, h⟩ := S.causal f hf g hg t ht1 (fun v hvt => hfg v (hvt.trans hts))
    exact h t (by linarith)
  intro u hu
  rcases (u.2.2).lt_or_eq with hult | hueq
  · exact hlt u hult hu
  · have hu1 : u = 1 := Subtype.ext hueq
    subst hu1
    have hs1 : s = 1 := le_antisymm s.2.2 hu
    subst hs1
    exact eq_at_one_of_eq_lt_one fun t ht1 => hlt t ht1 t.2.2

/-- A search strategy for known prediction factor `c` is `α`-competitive if for every target
`t ∈ ℝ^d` and every `c`-prediction `f ∈ Λ(t, c)`, the path reaches `t` and has length at most
`α · |0t|` (`main.tex:184-189`). -/
def SearchStrategy.IsCompetitive {d : ℕ} {c : ℝ}
    (S : SearchStrategy d (IsCPredictionFamily c)) (α : ℝ) : Prop :=
  ∀ t f (hf : IsCPrediction c t f),
    S.path f hf.mem_family 1 = t ∧
      pathLength (S.path f hf.mem_family) ≤ ENNReal.ofReal (α * dist 0 t)

/-- Characterization of `SearchStrategy.IsCompetitive`. -/
theorem SearchStrategy.isCompetitive_iff {d : ℕ} {c : ℝ}
    {S : SearchStrategy d (IsCPredictionFamily c)} {α : ℝ} :
    S.IsCompetitive α ↔
      ∀ t f (hf : IsCPrediction c t f),
        S.path f hf.mem_family 1 = t ∧
          pathLength (S.path f hf.mem_family) ≤ ENNReal.ofReal (α * dist 0 t) :=
  Iff.rfl

/-- A search strategy for unknown prediction factor achieves competitive ratio `α(c)` if for
every `c ≥ 1`, every target `t ∈ ℝ^d`, and every `c`-prediction `f ∈ Λ(t, c)`, the path reaches
`t` and has length at most `α(c) · |0t|` (`main.tex:184-189`, `main.tex:942-948`). -/
def SearchStrategy.IsUnknownCCompetitive {d : ℕ}
    (S : SearchStrategy d IsPrediction) (α : ℝ → ℝ) : Prop :=
  ∀ c (hc : 1 ≤ c) t f (hf : IsCPrediction c t f),
    S.path f (hf.isPrediction hc) 1 = t ∧
      pathLength (S.path f (hf.isPrediction hc)) ≤ ENNReal.ofReal (α c * dist 0 t)

/-- Characterization of `SearchStrategy.IsUnknownCCompetitive`. -/
theorem SearchStrategy.isUnknownCCompetitive_iff {d : ℕ}
    {S : SearchStrategy d IsPrediction} {α : ℝ → ℝ} :
    S.IsUnknownCCompetitive α ↔
      ∀ c (hc : 1 ≤ c) t f (hf : IsCPrediction c t f),
        S.path f (hf.isPrediction hc) 1 = t ∧
          pathLength (S.path f (hf.isPrediction hc)) ≤ ENNReal.ofReal (α c * dist 0 t) :=
  Iff.rfl

/-- Any unknown-`c` strategy with competitive ratio `α(c)` restricts to an `α(c)`-competitive
strategy for known `c ≥ 1`. -/
theorem SearchStrategy.IsUnknownCCompetitive.restrict_isCompetitive {d : ℕ}
    {S : SearchStrategy d IsPrediction} {α : ℝ → ℝ}
    (hS : S.IsUnknownCCompetitive α) {c : ℝ} (hc : 1 ≤ c) :
    (S.restrict (fun _ hf => hf.isPrediction hc)).IsCompetitive (α c) :=
  fun t f hf => hS c hc t f hf

end Papers.arxiv_2408_04964
