module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Expect
public import CslibFrontier.Probability.PMF.Event
public import Papers.arxiv_2401_13839.MainDet
public import Papers.arxiv_2401_13839.SinnamonAndAzuma
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Level Randomized Weak-Edge Coloring and Azuma Coupling

Compositional timing combinators for Las Vegas algorithms in `ProbComp (TimeM ℕ α)` and the
single-level randomized weak-edge coloring procedure (`main.tex:746-757`, Appendix A
`main.tex:819-842`) of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- Combinators `probTimeBind`, `probTimeTick`, `expectedTime`, and union-bound tail lemmas.
- Single-level randomized coloring `randColorRemainingM`, Las Vegas support correctness
  (`randColorRemainingM_support`), expected time `O(D * |E(H)| * log |V|)` via Sinnamon's
  Lemma 10 (`expectedTime_randColorRemainingM_le`), and high-probability tail bound via coupling
  to `Cslib.Probability.PMF.seqProcess` and `multiplicative_azuma_seqProcess`
  (`randColorRemainingM_whp`).
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib Cslib.Algorithms.Lean Cslib.Probability.PMF
open scoped ENNReal BigOperators

section ProbTimeCombinators

/-- Sequentially compose two timed probabilistic computations, summing their tick counts. -/
def probTimeBind {α β : Type*} (m : ProbComp (TimeM ℕ α))
    (k : α → ProbComp (TimeM ℕ β)) : ProbComp (TimeM ℕ β) :=
  PFunctor.FreeM.bind m fun r₁ ↦
    PFunctor.FreeM.map (fun r₂ ↦ ⟨r₂.ret, r₁.time + r₂.time⟩) (k r₁.ret)

/-- Prepend a deterministic cost `t` to a timed probabilistic computation. -/
def probTimeTick {α : Type*} (t : ℕ) (m : ProbComp (TimeM ℕ α)) : ProbComp (TimeM ℕ α) :=
  PFunctor.FreeM.map (fun r ↦ ⟨r.ret, t + r.time⟩) m

/-- Expected running time (in `ℝ≥0∞`) of a randomized timed computation `m`. -/
noncomputable def expectedTime {α : Type*} (m : ProbComp (TimeM ℕ α)) : ℝ≥0∞ :=
  ProbComp.expect (PFunctor.FreeM.map TimeM.time m) (fun t ↦ (t : ℝ≥0∞))

/-- Explicit `tsum` formula for `expectedTime`. -/
theorem expectedTime_eq_tsum {α : Type*} (m : ProbComp (TimeM ℕ α)) :
    expectedTime m = ∑' r : TimeM ℕ α, (ProbComp.eval m) r * (r.time : ℝ≥0∞) := by
  rw [expectedTime, ProbComp.expect, ProbComp.eval_freeMMap, tsum_map_mul]

/-- Expected time of a pure timed result `r` is `r.time`. -/
theorem expectedTime_pure {α : Type*} (r : TimeM ℕ α) :
    expectedTime (pure r) = (r.time : ℝ≥0∞) := by
  classical
  rw [expectedTime_eq_tsum, ProbComp.eval_pure,
    tsum_eq_single r fun b hb ↦ by simp [PMF.pure_apply, hb]]
  simp

/-- Prepending `t` deterministic ticks increases `expectedTime` by `t`. -/
theorem expectedTime_probTimeTick {α : Type*} (t : ℕ) (m : ProbComp (TimeM ℕ α)) :
    expectedTime (probTimeTick t m) = (t : ℝ≥0∞) + expectedTime m := by
  rw [expectedTime_eq_tsum, expectedTime_eq_tsum, probTimeTick, ProbComp.eval_freeMMap,
    tsum_map_mul]
  simp only [Nat.cast_add, mul_add, tsum_add, ENNReal.tsum_mul_right,
    (ProbComp.eval m).tsum_coe, one_mul]

/-- Tower law for `expectedTime` under `probTimeBind`. -/
theorem expectedTime_probTimeBind {α β : Type*} (m : ProbComp (TimeM ℕ α))
    (k : α → ProbComp (TimeM ℕ β)) :
    expectedTime (probTimeBind m k) =
      expectedTime m + ∑' r₁, (ProbComp.eval m) r₁ * expectedTime (k r₁.ret) := by
  rw [expectedTime_eq_tsum, expectedTime_eq_tsum, probTimeBind, ProbComp.eval_freeMBind,
    tsum_bind_mul]
  have hinner : ∀ r₁ : TimeM ℕ α,
      (∑' r : TimeM ℕ β, (ProbComp.eval (PFunctor.FreeM.map
          (fun r₂ : TimeM ℕ β ↦ (⟨r₂.ret, r₁.time + r₂.time⟩ : TimeM ℕ β))
          (k r₁.ret))) r * (r.time : ℝ≥0∞)) =
        (r₁.time : ℝ≥0∞) + expectedTime (k r₁.ret) := by
    intro r₁
    rw [ProbComp.eval_freeMMap, tsum_map_mul, expectedTime_eq_tsum]
    simp only [Nat.cast_add, mul_add, tsum_add, ENNReal.tsum_mul_right,
      (ProbComp.eval (k r₁.ret)).tsum_coe, one_mul]
  simp_rw [hinner, mul_add, tsum_add]

/-- Uniform bound on continuation expected time gives an additive bound on `probTimeBind`. -/
theorem expectedTime_probTimeBind_le {α β : Type*} (m : ProbComp (TimeM ℕ α))
    (k : α → ProbComp (TimeM ℕ β)) {B : ℝ≥0∞}
    (hk : ∀ r₁ ∈ (ProbComp.eval m).support, expectedTime (k r₁.ret) ≤ B) :
    expectedTime (probTimeBind m k) ≤ expectedTime m + B := by
  rw [expectedTime_probTimeBind]
  refine add_le_add_right ?_ _
  calc ∑' r₁, (ProbComp.eval m) r₁ * expectedTime (k r₁.ret)
      ≤ ∑' r₁, (ProbComp.eval m) r₁ * B := by
        refine tsum_le_tsum (fun r₁ ↦ ?_)
        by_cases hr : r₁ ∈ (ProbComp.eval m).support
        · exact mul_le_mul_right (hk r₁ hr) _
        · rw [((ProbComp.eval m).apply_eq_zero_iff r₁).mpr hr, zero_mul, zero_mul]
    _ = B := by rw [ENNReal.tsum_mul_right, (ProbComp.eval m).tsum_coe, one_mul]

/-- Support membership characterization for `probTimeTick`. -/
theorem mem_support_probTimeTick_iff {α : Type*} (t : ℕ) (m : ProbComp (TimeM ℕ α))
    (r : TimeM ℕ α) :
    r ∈ (ProbComp.eval (probTimeTick t m)).support ↔
      ∃ r₀ ∈ (ProbComp.eval m).support, r = ⟨r₀.ret, t + r₀.time⟩ := by
  rw [probTimeTick, ProbComp.eval_freeMMap, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨r₀, h₀, hEq⟩; exact ⟨r₀, h₀, hEq.symm⟩
  · rintro ⟨r₀, h₀, rfl⟩; exact ⟨r₀, h₀, rfl⟩

/-- Support membership characterization for `probTimeBind`. -/
theorem mem_support_probTimeBind_iff {α β : Type*} (m : ProbComp (TimeM ℕ α))
    (k : α → ProbComp (TimeM ℕ β)) (r : TimeM ℕ β) :
    r ∈ (ProbComp.eval (probTimeBind m k)).support ↔
      ∃ r₁ ∈ (ProbComp.eval m).support, ∃ r₂ ∈ (ProbComp.eval (k r₁.ret)).support,
        r = ⟨r₂.ret, r₁.time + r₂.time⟩ := by
  rw [probTimeBind, ProbComp.eval_freeMBind, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨r₁, hr₁, hr⟩
    rw [ProbComp.eval_freeMMap, PMF.mem_support_map_iff] at hr
    obtain ⟨r₂, hr₂, hEq⟩ := hr
    exact ⟨r₁, hr₁, r₂, hr₂, hEq.symm⟩
  · rintro ⟨r₁, hr₁, r₂, hr₂, rfl⟩
    refine ⟨r₁, hr₁, ?_⟩
    rw [ProbComp.eval_freeMMap, PMF.mem_support_map_iff]
    exact ⟨r₂, hr₂, rfl⟩

/-- Pushing an upper-tail event through a `PMF.map`. -/
private theorem toOuterMeasure_map_le {α β : Type*} (p : PMF α) (f : α → β)
    (S : Set α) (T : Set β) (hsub : ∀ a, f a ∈ T → a ∈ S) :
    (p.map f).toOuterMeasure T ≤ p.toOuterMeasure S := by
  rw [PMF.toOuterMeasure_map_apply]
  exact p.toOuterMeasure.mono fun a ha ↦ hsub a ha

/-- Tail-probability shift under `probTimeTick` (strict exceedance event `B < time`). -/
theorem toOuterMeasure_probTimeTick_gt_le {α : Type*} (t : ℕ) (m : ProbComp (TimeM ℕ α))
    {B : ℝ} :
    ((ProbComp.eval (probTimeTick t m)).toOuterMeasure {r | (t : ℝ) + B < (r.time : ℝ)}).toReal ≤
      ((ProbComp.eval m).toOuterMeasure {r | B < (r.time : ℝ)}).toReal := by
  rw [probTimeTick, ProbComp.eval_freeMMap]
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
  refine toOuterMeasure_map_le _ _ _ _ fun r hr ↦ ?_
  change (t : ℝ) + B < ((t + r.time : ℕ) : ℝ) at hr
  push_cast at hr
  change B < (r.time : ℝ)
  linarith

/-- Union-bound rule for upper-tail exceedance probabilities across `probTimeBind`. -/
theorem toOuterMeasure_probTimeBind_gt_le {α β : Type*} (m : ProbComp (TimeM ℕ α))
    (k : α → ProbComp (TimeM ℕ β)) {B₁ B₂ p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂)
    (hm : ((ProbComp.eval m).toOuterMeasure {r₁ | B₁ < (r₁.time : ℝ)}).toReal ≤ p₁)
    (hk : ∀ r₁ ∈ (ProbComp.eval m).support,
      ((ProbComp.eval (k r₁.ret)).toOuterMeasure {r₂ | B₂ < (r₂.time : ℝ)}).toReal ≤ p₂) :
    ((ProbComp.eval (probTimeBind m k)).toOuterMeasure {r | B₁ + B₂ < (r.time : ℝ)}).toReal ≤
      p₁ + p₂ := by
  rw [probTimeBind, ProbComp.eval_freeMBind]
  have h1 := toOuterMeasure_bind_failure_toReal_le (ProbComp.eval m)
    (fun r₁ ↦ (ProbComp.eval (k r₁.ret)).map fun r₂ : TimeM ℕ β ↦
      (⟨r₂.ret, r₁.time + r₂.time⟩ : TimeM ℕ β))
    {r₁ : TimeM ℕ α | (r₁.time : ℝ) ≤ B₁}
    {r : TimeM ℕ β | B₁ + B₂ < (r.time : ℝ)}
    hp₂
    (fun r₁ hr₁ hpre ↦ by
      have hle : (((ProbComp.eval (k r₁.ret)).map fun r₂ : TimeM ℕ β ↦
          (⟨r₂.ret, r₁.time + r₂.time⟩ : TimeM ℕ β)).toOuterMeasure
          {r : TimeM ℕ β | B₁ + B₂ < (r.time : ℝ)}).toReal ≤
          ((ProbComp.eval (k r₁.ret)).toOuterMeasure {r₂ | B₂ < (r₂.time : ℝ)}).toReal := by
        refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
        refine toOuterMeasure_map_le _ _ _ _ fun r₂ hr₂ ↦ ?_
        change B₁ + B₂ < ((r₁.time + r₂.time : ℕ) : ℝ) at hr₂
        push_cast at hr₂
        change (r₁.time : ℝ) ≤ B₁ at hpre
        change B₂ < (r₂.time : ℝ)
        linarith
      exact hle.trans (hk r₁ hr₁))
  have hcompl : ({r₁ : TimeM ℕ α | (r₁.time : ℝ) ≤ B₁})ᶜ = {r₁ | B₁ < (r₁.time : ℝ)} := by
    ext r₁; simp
  rw [hcompl] at h1
  have hbind_eq :
      ((ProbComp.eval m).bind fun a ↦
          ProbComp.eval (PFunctor.FreeM.map (fun r₂ : TimeM ℕ β ↦
            (⟨r₂.ret, a.time + r₂.time⟩ : TimeM ℕ β)) (k a.ret))) =
      ((ProbComp.eval m).bind fun r₁ ↦
          (ProbComp.eval (k r₁.ret)).map fun r₂ : TimeM ℕ β ↦
            (⟨r₂.ret, r₁.time + r₂.time⟩ : TimeM ℕ β)) := by
    congr 1; funext a; exact ProbComp.eval_freeMMap _ _
  rw [hbind_eq]
  linarith

end ProbTimeCombinators

section SingleLevelRandomized

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Every vertex on an alternating path with at least one edge lies in `activeVerts H`, so the
edge length of any alternating path is at most `(activeVerts H).card`. -/
theorem length_pathEdges_altPath_le_card_activeVerts (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (π : PartialEdgeColoring H D) {x : V} {c c' : Fin D}
    (hne : c ≠ c') (hfree : c' ∈ π.freeColors x) :
    (pathEdges (altPath π x c c')).length ≤ (activeVerts H).card := by
  classical
  set P := altPath π x c c'
  by_cases hlen : P.length ≤ 1
  · have h0 : (pathEdges P).length = 0 := by
      rw [length_pathEdges]; omega
    rw [h0]; exact Nat.zero_le _
  · have hnd : P.Nodup := nodup_altPath π hne hfree
    have hsub : P.toFinset ⊆ activeVerts H := by
      intro v hv
      rw [List.mem_toFinset, List.mem_iff_getElem] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have hP_len : (altPath π x c c').length = P.length := rfl
      by_cases hi1 : i + 1 < P.length
      · exact mem_activeVerts_of_adj (altPath_step_color π x c c' i (by omega)).1
      · have hadj := (altPath_step_color π x c c' (i - 1) (by omega)).1
        have hidx : (altPath π x c c')[i - 1 + 1]'(by omega) = P[i] := by
          congr 1; omega
        rw [hidx] at hadj
        exact mem_activeVerts_of_adj hadj.symm
    have hcard : P.length ≤ (activeVerts H).card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card hsub
    have hpe : (pathEdges P).length = P.length - 1 := length_pathEdges P
    omega

/-- One randomized step of Algorithm 1 / Lemma 13 (`main.tex:746-750`): sample a uniformly random
uncolored `D`-weak edge `e`, orient it at a weak endpoint `x`, sample a uniformly random free
color `c' ∈ π.freeColors x`, and invoke `algorithmicVALM`. Returns both the `TimeM` result
(charging `D + 1` ticks to list/sample free colors plus `out.time`) and the Kempe path length
`|E(P)|` for coupling with `PMF.seqProcess`. -/
noncomputable def randOneStepWithLen (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (π : PartialEdgeColoring H D)
    (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e)
    (hne : π.uncoloredEdges.Nonempty) :
    ProbComp (TimeM ℕ (PartialEdgeColoring H D) × ℕ) :=
  have : Nonempty π.uncoloredEdges := hne.to_subtype
  PFunctor.FreeM.bind (ProbComp.uniform π.uncoloredEdges) fun e ↦
    let orient := orientWeakEdge H e.1 (hweak e.1 e.2)
    let x := orient.1.1
    let y := orient.1.2
    have hxy_eq : s(x, y) = e.1 := orient.2.1
    have hweak_xy : IsWeakAt H D x y := orient.2.2
    have hnone_xy : π.color s(x, y) = none := hxy_eq.symm ▸ (π.mem_uncoloredEdges.mp e.2).2
    have hfree_ne : (π.freeColors x).Nonempty :=
      π.freeColors_nonempty_of_uncolored hweak_xy.1 hnone_xy ((H.degree_le_maxDegree x).trans hD)
    have : Nonempty (π.freeColors x) := hfree_ne.to_subtype
    PFunctor.FreeM.bind (ProbComp.uniform (π.freeColors x)) fun c' ↦
      let out := algorithmicVALM H hD π hweak_xy hnone_xy (some c'.1)
        (fun _ h ↦ Option.some.inj h ▸ c'.2)
      pure (⟨out.ret.coloring, (D + 1) + out.time⟩, (pathEdges out.ret.altPathVertices).length)

/-- One randomized VAL step returning the timed updated coloring. -/
noncomputable def randOneStep (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (π : PartialEdgeColoring H D)
    (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e)
    (hne : π.uncoloredEdges.Nonempty) :
    ProbComp (TimeM ℕ (PartialEdgeColoring H D)) :=
  PFunctor.FreeM.map Prod.fst (randOneStepWithLen H hD π hweak hne)

/-- Support invariants of `randOneStepWithLen`. -/
theorem randOneStepWithLen_support (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (π : PartialEdgeColoring H D)
    (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e)
    (hne : π.uncoloredEdges.Nonempty)
    {z : TimeM ℕ (PartialEdgeColoring H D) × ℕ}
    (hz : z ∈ (ProbComp.eval (randOneStepWithLen H hD π hweak hne)).support) :
    z.1.ret.uncoloredEdges.card + 1 = π.uncoloredEdges.card ∧
    (∀ e ∈ z.1.ret.uncoloredEdges, IsWeakEdge H D e) ∧
    z.1.time ≤ 9 * D + 8 + 2 * z.2 ∧
    z.2 ≤ (activeVerts H).card := by
  have : Nonempty π.uncoloredEdges := hne.to_subtype
  unfold randOneStepWithLen at hz
  rw [ProbComp.eval_freeMBind, PMF.mem_support_bind_iff] at hz
  obtain ⟨e, _, hz⟩ := hz
  set orient := orientWeakEdge H e.1 (hweak e.1 e.2)
  set x := orient.1.1
  set y := orient.1.2
  have hxy_eq : s(x, y) = e.1 := orient.2.1
  have hweak_xy : IsWeakAt H D x y := orient.2.2
  have hnone_xy : π.color s(x, y) = none := hxy_eq.symm ▸ (π.mem_uncoloredEdges.mp e.2).2
  have hfree_ne : (π.freeColors x).Nonempty :=
    π.freeColors_nonempty_of_uncolored hweak_xy.1 hnone_xy ((H.degree_le_maxDegree x).trans hD)
  have : Nonempty (π.freeColors x) := hfree_ne.to_subtype
  rw [ProbComp.eval_freeMBind, PMF.mem_support_bind_iff] at hz
  obtain ⟨c', _, hz⟩ := hz
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
  subst hz
  have hspec := algorithmicVALM_spec H hD π hweak_xy hnone_xy (some c'.1)
    (fun _ h ↦ Option.some.inj h ▸ c'.2)
  set out := algorithmicVALM H hD π hweak_xy hnone_xy (some c'.1)
    (fun _ h ↦ Option.some.inj h ▸ c'.2)
  have hnot_col : s(x, y) ∉ π.coloredEdges := by
    rw [π.mem_coloredEdges]; simp [hnone_xy]
  have hcard_col : out.ret.coloring.coloredEdges.card = π.coloredEdges.card + 1 := by
    rw [hspec.1, Finset.card_insert_of_notMem hnot_col]
  have h1 := π.card_coloredEdges_add_uncoloredEdges
  have h2 := out.ret.coloring.card_coloredEdges_add_uncoloredEdges
  refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
  · intro e' he'
    apply hweak e'
    rw [π.mem_uncoloredEdges]
    rw [out.ret.coloring.mem_uncoloredEdges] at he'
    refine ⟨he'.1, ?_⟩
    by_contra hne_c
    have hcol : e' ∈ π.coloredEdges :=
      π.mem_coloredEdges.mpr ⟨he'.1, Option.isSome_iff_ne_none.mpr hne_c⟩
    have hcol' : e' ∈ out.ret.coloring.coloredEdges := by
      rw [hspec.1]; exact Finset.mem_insert_of_mem hcol
    have his := (out.ret.coloring.mem_coloredEdges.mp hcol').2
    simp [he'.2] at his
  · have ht := hspec.2.1
    dsimp only
    omega
  · dsimp only
    rcases hspec.2.2.1 with ⟨hP0, _⟩ | ⟨c, c₀, hne_c, _, hc₀_free, _, hPeq, _⟩
    · rw [hP0]; simp [pathEdges_nil]
    · rw [hPeq]
      exact length_pathEdges_altPath_le_card_activeVerts H π hne_c hc₀_free

/-- Expected Kempe path length in one randomized step is at most
`2 * D * |E(H)| / |π.uncoloredEdges|` by Sinnamon's Lemma 10 (`lem:expected-length`). -/
theorem randOneStepWithLen_expected_len_le (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (hD2 : 2 ≤ D) (π : PartialEdgeColoring H D)
    (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e)
    (hne : π.uncoloredEdges.Nonempty) :
    ∑' z, ((ProbComp.eval (randOneStepWithLen H hD π hweak hne)) z).toReal * (z.2 : ℝ) ≤
      (2 * (D : ℝ) * (H.edgeFinset.card : ℝ)) / (π.uncoloredEdges.card : ℝ) := by
  have : Nonempty π.uncoloredEdges := hne.to_subtype
  have htsum_eq :
      ∑' z, ((ProbComp.eval (randOneStepWithLen H hD π hweak hne)) z).toReal * (z.2 : ℝ) =
      (∑' z, (ProbComp.eval (randOneStepWithLen H hD π hweak hne)) z * (z.2 : ℝ≥0∞)).toReal := by
    rw [ENNReal.tsum_toReal_eq fun z ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.natCast_ne_top _)]
    refine tsum_congr fun z ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [htsum_eq]
  -- Evaluate the `ℝ≥0∞` expectation by `tsum_bind_mul`.
  let ep : π.uncoloredEdges → V := fun e ↦ (orientWeakEdge H e.1 (hweak e.1 e.2)).1.1
  have hep : ∀ e : π.uncoloredEdges, ep e ∈ (e : Sym2 V) := fun e ↦ by
    have h := (orientWeakEdge H e.1 (hweak e.1 e.2)).2.1
    rw [← h]; exact Sym2.mem_mk_left _ _
  let lenOf : (e : π.uncoloredEdges) → π.freeColors (ep e) → ℕ := fun e c' ↦
    let orient := orientWeakEdge H e.1 (hweak e.1 e.2)
    have hweak_xy : IsWeakAt H D orient.1.1 orient.1.2 := orient.2.2
    have hnone_xy : π.color s(orient.1.1, orient.1.2) = none :=
      orient.2.1.symm ▸ (π.mem_uncoloredEdges.mp e.2).2
    (pathEdges (algorithmicVALM H hD π hweak_xy hnone_xy (some c'.1)
      (fun _ h ↦ Option.some.inj h ▸ c'.2)).ret.altPathVertices).length
  have hexp_eq :
      (∑' z, (ProbComp.eval (randOneStepWithLen H hD π hweak hne)) z * (z.2 : ℝ≥0∞)).toReal =
      (1 / (π.uncoloredEdges.card : ℝ)) *
        ∑ e : π.uncoloredEdges,
          (1 / ((π.freeColors (ep e)).card : ℝ)) *
            ∑ c' : π.freeColors (ep e), (lenOf e c' : ℝ) := by
    unfold randOneStepWithLen
    rw [ProbComp.eval_freeMBind, tsum_bind_mul, ProbComp.eval_uniform]
    have hinner : ∀ e : π.uncoloredEdges,
        let orient := orientWeakEdge H e.1 (hweak e.1 e.2)
        have hweak_xy : IsWeakAt H D orient.1.1 orient.1.2 := orient.2.2
        have hnone_xy : π.color s(orient.1.1, orient.1.2) = none :=
          orient.2.1.symm ▸ (π.mem_uncoloredEdges.mp e.2).2
        have hfree_ne : (π.freeColors orient.1.1).Nonempty :=
          π.freeColors_nonempty_of_uncolored hweak_xy.1 hnone_xy
            ((H.degree_le_maxDegree orient.1.1).trans hD)
        have : Nonempty (π.freeColors orient.1.1) := hfree_ne.to_subtype
        (∑' z, (ProbComp.eval (PFunctor.FreeM.bind (ProbComp.uniform (π.freeColors orient.1.1))
          (fun c' ↦
            let out := algorithmicVALM H hD π hweak_xy hnone_xy (some c'.1)
              (fun _ h ↦ Option.some.inj h ▸ c'.2)
            pure ((⟨out.ret.coloring, (D + 1) + out.time⟩ : TimeM ℕ (PartialEdgeColoring H D)),
              (pathEdges out.ret.altPathVertices).length)))) z * (z.2 : ℝ≥0∞)) =
        (∑ c' : π.freeColors (ep e), (lenOf e c' : ℝ≥0∞)) /
          ((π.freeColors (ep e)).card : ℝ≥0∞) := by
      intro e
      dsimp only
      set orient := orientWeakEdge H e.1 (hweak e.1 e.2)
      have hweak_xy : IsWeakAt H D orient.1.1 orient.1.2 := orient.2.2
      have hnone_xy : π.color s(orient.1.1, orient.1.2) = none :=
        orient.2.1.symm ▸ (π.mem_uncoloredEdges.mp e.2).2
      have hfree_ne : (π.freeColors orient.1.1).Nonempty :=
        π.freeColors_nonempty_of_uncolored hweak_xy.1 hnone_xy
          ((H.degree_le_maxDegree orient.1.1).trans hD)
      have : Nonempty (π.freeColors orient.1.1) := hfree_ne.to_subtype
      rw [ProbComp.eval_freeMBind, tsum_bind_mul, ProbComp.eval_uniform, tsum_fintype]
      simp only [ProbComp.eval_pure, uniformOfFintype_apply, Fintype.card_coe]
      have hpure : ∀ c' : π.freeColors orient.1.1,
          let out := algorithmicVALM H hD π hweak_xy hnone_xy (some c'.1)
            (fun _ h ↦ Option.some.inj h ▸ c'.2)
          (∑' z, (PMF.pure ((⟨out.ret.coloring, (D + 1) + out.time⟩ :
              TimeM ℕ (PartialEdgeColoring H D)),
            (pathEdges out.ret.altPathVertices).length)) z * (z.2 : ℝ≥0∞)) =
          (lenOf e c' : ℝ≥0∞) := by
        intro c'; classical
        dsimp only
        set out := algorithmicVALM H hD π hweak_xy hnone_xy (some c'.1)
          (fun _ h ↦ Option.some.inj h ▸ c'.2)
        rw [tsum_eq_single ((⟨out.ret.coloring, (D + 1) + out.time⟩ :
            TimeM ℕ (PartialEdgeColoring H D)), (pathEdges out.ret.altPathVertices).length)
          fun b hb ↦ by simp only [PMF.pure_apply, hb, ↓reduceIte, zero_mul]]
        simp only [PMF.pure_apply_self, one_mul, lenOf, out]
      simp_rw [hpure]
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    simp_rw [hinner]
    rw [tsum_fintype]
    simp only [uniformOfFintype_apply, Fintype.card_coe]
    rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      one_div, ENNReal.toReal_sum]
    · congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_sum, one_div, inv_mul_eq_div]
      · simp only [ENNReal.toReal_natCast]
      · intro c' _; exact ENNReal.natCast_ne_top _
    · intro e _
      have hfree_ne : (π.freeColors (ep e)).Nonempty := by
        have hor := (orientWeakEdge H e.1 (hweak e.1 e.2)).2
        exact π.freeColors_nonempty_of_uncolored hor.2.1
          (hor.1.symm ▸ (π.mem_uncoloredEdges.mp e.2).2) ((H.degree_le_maxDegree _).trans hD)
      exact ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.natCast_ne_top _)
        (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hfree_ne).ne')
  rw [hexp_eq]
  -- Pick `c₁ e c' ≠ c'.1` matching `algorithmicVALM`'s Kempe color whenever `altPathVertices ≠ []`.
  have hex_c₁ : ∀ (e : π.uncoloredEdges) (c' : π.freeColors (ep e)),
      ∃ c₁ : Fin D, c₁ ≠ c'.1 ∧
        lenOf e c' ≤ (pathEdges (altPath π (ep e) c₁ c'.1)).length := by
    intro e c'
    set orient := orientWeakEdge H e.1 (hweak e.1 e.2)
    have hspec := algorithmicVALM_spec H hD π orient.2.2
      (orient.2.1.symm ▸ (π.mem_uncoloredEdges.mp e.2).2)
      (some c'.1) (fun _ h ↦ Option.some.inj h ▸ c'.2)
    rcases hspec.2.2.1 with ⟨hP0, _⟩ | ⟨c, c₀, hne_c, _, _, hc₀_eq, hPeq, _⟩
    · have hother : ∃ c₁ : Fin D, c₁ ≠ c'.1 := by
        by_cases h0 : c'.1 = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by intro h; rw [h0] at h; simp at h⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      obtain ⟨c₁, hc₁⟩ := hother
      refine ⟨c₁, hc₁, ?_⟩
      change (pathEdges _).length ≤ _
      rw [hP0]; simp [pathEdges_nil]
    · have hc₀ : c₀ = c'.1 := hc₀_eq c'.1 rfl
      subst hc₀
      refine ⟨c, hne_c, ?_⟩
      change (pathEdges _).length ≤ _
      rw [hPeq]
  let c₁ : (e : π.uncoloredEdges) → π.freeColors (ep e) → Fin D :=
    fun e c' ↦ (hex_c₁ e c').choose
  have hc₁_ne : ∀ (e : π.uncoloredEdges) (c' : π.freeColors (ep e)), c₁ e c' ≠ c'.1 :=
    fun e c' ↦ (hex_c₁ e c').choose_spec.1
  have hmono :
      (1 / (π.uncoloredEdges.card : ℝ)) *
        ∑ e : π.uncoloredEdges,
          (1 / ((π.freeColors (ep e)).card : ℝ)) *
            ∑ c' : π.freeColors (ep e), (lenOf e c' : ℝ) ≤
      (1 / (π.uncoloredEdges.card : ℝ)) *
        ∑ e : π.uncoloredEdges,
          (1 / ((π.freeColors (ep e)).card : ℝ)) *
            ∑ c' : π.freeColors (ep e),
              ((pathEdges (altPath π (ep e) (c₁ e c') c'.1)).length : ℝ) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c' _ ↦
        Nat.cast_le.mpr (hex_c₁ e c').choose_spec.2) (by positivity)) (by positivity)
  exact hmono.trans (sinnamon_expected_altPath_length H hD π (Finset.card_pos.mpr hne)
    ep hep c₁ hc₁_ne)

/-- Expected running time of one randomized VAL step (`randOneStep`). -/
theorem expectedTime_randOneStep_le (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (hD2 : 2 ≤ D) (π : PartialEdgeColoring H D)
    (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e)
    (hne : π.uncoloredEdges.Nonempty) :
    expectedTime (randOneStep H hD π hweak hne) ≤
      ENNReal.ofReal ((9 * (D : ℝ) + 8) +
        (4 * (D : ℝ) * (H.edgeFinset.card : ℝ)) / (π.uncoloredEdges.card : ℝ)) := by
  rw [randOneStep, expectedTime_eq_tsum, ProbComp.eval_freeMMap, tsum_map_mul]
  set p := ProbComp.eval (randOneStepWithLen H hD π hweak hne)
  have hpt : ∀ z, p z * (z.1.time : ℝ≥0∞) ≤
      p z * ((9 * D + 8 : ℕ) : ℝ≥0∞) + (2 : ℝ≥0∞) * (p z * (z.2 : ℝ≥0∞)) := by
    intro z
    by_cases hz : z ∈ p.support
    · have hbd := (randOneStepWithLen_support H hD π hweak hne hz).2.2.1
      have hcast : (z.1.time : ℝ≥0∞) ≤ ((9 * D + 8 : ℕ) : ℝ≥0∞) + (2 : ℝ≥0∞) * (z.2 : ℝ≥0∞) := by
        exact_mod_cast hbd
      calc p z * (z.1.time : ℝ≥0∞)
          ≤ p z * (((9 * D + 8 : ℕ) : ℝ≥0∞) + (2 : ℝ≥0∞) * (z.2 : ℝ≥0∞)) :=
            mul_le_mul_right hcast _
        _ = p z * ((9 * D + 8 : ℕ) : ℝ≥0∞) + (2 : ℝ≥0∞) * (p z * (z.2 : ℝ≥0∞)) := by
            rw [mul_add, mul_left_comm]
    · rw [(p.apply_eq_zero_iff z).mpr hz, zero_mul, zero_mul, zero_mul, mul_zero, add_zero]
  have hlen_le : ∑' z, p z * (z.2 : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * (D : ℝ) * (H.edgeFinset.card : ℝ)) / (π.uncoloredEdges.card : ℝ)) := by
    have hfin : ∑' z, p z * (z.2 : ℝ≥0∞) ≠ ⊤ := by
      have hbd : ∑' z, p z * (z.2 : ℝ≥0∞) ≤ ((activeVerts H).card : ℝ≥0∞) := by
        calc ∑' z, p z * (z.2 : ℝ≥0∞)
            ≤ ∑' z, p z * ((activeVerts H).card : ℝ≥0∞) := by
              refine tsum_le_tsum (fun z ↦ ?_)
              by_cases hz : z ∈ p.support
              · exact mul_le_mul_right (Nat.cast_le.mpr
                  (randOneStepWithLen_support H hD π hweak hne hz).2.2.2) _
              · rw [(p.apply_eq_zero_iff z).mpr hz, zero_mul, zero_mul]
          _ = ((activeVerts H).card : ℝ≥0∞) := by
              rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hbd
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.tsum_toReal_eq fun z ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.natCast_ne_top _)]
    have hrew : (fun z ↦ (p z * (z.2 : ℝ≥0∞)).toReal) = fun z ↦ (p z).toReal * (z.2 : ℝ) := by
      funext z; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [hrew]
    exact randOneStepWithLen_expected_len_le H hD hD2 π hweak hne
  calc ∑' z, p z * (z.1.time : ℝ≥0∞)
      ≤ ∑' z, (p z * ((9 * D + 8 : ℕ) : ℝ≥0∞) + (2 : ℝ≥0∞) * (p z * (z.2 : ℝ≥0∞))) :=
        tsum_le_tsum hpt
    _ = ((9 * D + 8 : ℕ) : ℝ≥0∞) + (2 : ℝ≥0∞) * ∑' z, p z * (z.2 : ℝ≥0∞) := by
        rw [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (9 * (D : ℝ) + 8) +
        ENNReal.ofReal 2 *
          ENNReal.ofReal ((2 * (D : ℝ) * (H.edgeFinset.card : ℝ)) / (π.uncoloredEdges.card : ℝ))
            := by
        refine add_le_add ?_ (mul_le_mul_right hlen_le _ |>.trans (by simp))
        have hcast : ((9 * D + 8 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (9 * (D : ℝ) + 8) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
        rw [hcast]
    _ = ENNReal.ofReal ((9 * (D : ℝ) + 8) +
        (4 * (D : ℝ) * (H.edgeFinset.card : ℝ)) / (π.uncoloredEdges.card : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Run `m` randomized VAL steps sequentially starting from `π₀`, appending each step at the end
so that the distribution couples directly with `Cslib.Probability.PMF.seqProcess`. -/
noncomputable def randColorSteps (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (π₀ : PartialEdgeColoring H D) :
    ℕ → ProbComp (TimeM ℕ (PartialEdgeColoring H D))
  | 0 => pure (pure π₀)
  | m + 1 =>
    probTimeBind (randColorSteps H hD π₀ m) fun π ↦
      if h : (∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) ∧ π.uncoloredEdges.Nonempty then
        randOneStep H hD π h.1 h.2
      else
        pure (pure π)

/-- Color all remaining `D`-weak edges of `π₀` in `π₀.uncoloredEdges.card` randomized VAL steps. -/
noncomputable def randColorRemainingM (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (π₀ : PartialEdgeColoring H D) :
    ProbComp (TimeM ℕ (PartialEdgeColoring H D)) :=
  randColorSteps H hD π₀ π₀.uncoloredEdges.card

/-- Support invariant of `randColorSteps`: after `m ≤ π₀.uncoloredEdges.card` steps, every
supported coloring has exactly `π₀.uncoloredEdges.card - m` uncolored edges, all `D`-weak. -/
theorem randColorSteps_support (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (π₀ : PartialEdgeColoring H D)
    (hweak₀ : ∀ e ∈ π₀.uncoloredEdges, IsWeakEdge H D e) :
    ∀ (m : ℕ), m ≤ π₀.uncoloredEdges.card →
      ∀ r ∈ (ProbComp.eval (randColorSteps H hD π₀ m)).support,
        r.ret.uncoloredEdges.card + m = π₀.uncoloredEdges.card ∧
        (∀ e ∈ r.ret.uncoloredEdges, IsWeakEdge H D e)
  | 0, _, r, hr => by
    rw [randColorSteps, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨by simp, hweak₀⟩
  | m + 1, hm, r, hr => by
    rw [randColorSteps, mem_support_probTimeBind_iff] at hr
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hr
    have ih := randColorSteps_support H hD π₀ hweak₀ m (by omega) r₁ hr₁
    have hne₁ : r₁.ret.uncoloredEdges.Nonempty := Finset.card_pos.mp (by omega)
    rw [dite_eq_left ⟨ih.2, hne₁⟩, randOneStep, ProbComp.eval_freeMMap,
      PMF.mem_support_map_iff] at hr₂
    obtain ⟨z, hz, rfl⟩ := hr₂
    have hst := randOneStepWithLen_support H hD r₁.ret ih.2 hne₁ hz
    exact ⟨by dsimp only; omega, hst.2.1⟩

/-- Las Vegas correctness of `randColorRemainingM`: every outcome in its support is a total
coloring (`uncoloredEdges = ∅`). -/
theorem randColorRemainingM_support (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (π₀ : PartialEdgeColoring H D)
    (hweak₀ : ∀ e ∈ π₀.uncoloredEdges, IsWeakEdge H D e)
    {r : TimeM ℕ (PartialEdgeColoring H D)}
    (hr : r ∈ (ProbComp.eval (randColorRemainingM H hD π₀)).support) :
    r.ret.uncoloredEdges = ∅ := by
  have h := (randColorSteps_support H hD π₀ hweak₀ π₀.uncoloredEdges.card le_rfl r hr).1
  exact Finset.card_eq_zero.mp (by omega)

/-- Expected time of `randColorSteps` after `m ≤ k = π₀.uncoloredEdges.card` steps. -/
private theorem expectedTime_randColorSteps_le (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (hD2 : 2 ≤ D) (π₀ : PartialEdgeColoring H D)
    (hweak₀ : ∀ e ∈ π₀.uncoloredEdges, IsWeakEdge H D e) :
    ∀ (m : ℕ), m ≤ π₀.uncoloredEdges.card →
      expectedTime (randColorSteps H hD π₀ m) ≤
        ENNReal.ofReal ((m : ℝ) * (9 * (D : ℝ) + 8) +
          4 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
            ∑ j ∈ Finset.range m, (1 / ((π₀.uncoloredEdges.card - j : ℕ) : ℝ))) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [randColorSteps, expectedTime_pure]; simp
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    rw [randColorSteps]
    set stepBound : ℝ := (9 * (D : ℝ) + 8) +
      (4 * (D : ℝ) * (H.edgeFinset.card : ℝ)) / ((π₀.uncoloredEdges.card - m : ℕ) : ℝ)
    let cont : PartialEdgeColoring H D → ProbComp (TimeM ℕ (PartialEdgeColoring H D)) :=
      fun π ↦
        if h : (∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) ∧ π.uncoloredEdges.Nonempty then
          randOneStep H hD π h.1 h.2
        else
          pure (pure π)
    have hstep : ∀ r₁ ∈ (ProbComp.eval (randColorSteps H hD π₀ m)).support,
        expectedTime (cont r₁.ret) ≤ ENNReal.ofReal stepBound := by
      intro r₁ hr₁
      dsimp only [cont]
      have hinv := randColorSteps_support H hD π₀ hweak₀ m (by omega) r₁ hr₁
      have hne₁ : r₁.ret.uncoloredEdges.Nonempty := Finset.card_pos.mp (by omega)
      rw [dite_eq_left ⟨hinv.2, hne₁⟩]
      have hcard : r₁.ret.uncoloredEdges.card = π₀.uncoloredEdges.card - m := by omega
      have h1 := expectedTime_randOneStep_le H hD hD2 r₁.ret hinv.2 hne₁
      conv_rhs at h1 => rw [hcard]
      dsimp only [stepBound]
      exact h1
    have hnn1 : 0 ≤ (m : ℝ) * (9 * (D : ℝ) + 8) +
        4 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
          ∑ j ∈ Finset.range m, (1 / ((π₀.uncoloredEdges.card - j : ℕ) : ℝ)) :=
      add_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hnn2 : 0 ≤ stepBound := by
      dsimp only [stepBound]; positivity
    have hbind := expectedTime_probTimeBind_le (randColorSteps H hD π₀ m) cont hstep
    have hadd : expectedTime (randColorSteps H hD π₀ m) + ENNReal.ofReal stepBound ≤
        ENNReal.ofReal ((m : ℝ) * (9 * (D : ℝ) + 8) +
            4 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
              ∑ j ∈ Finset.range m, (1 / ((π₀.uncoloredEdges.card - j : ℕ) : ℝ))) +
          ENNReal.ofReal stepBound := add_le_add_left ih' _
    have heq : ENNReal.ofReal ((m : ℝ) * (9 * (D : ℝ) + 8) +
            4 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
              ∑ j ∈ Finset.range m, (1 / ((π₀.uncoloredEdges.card - j : ℕ) : ℝ))) +
          ENNReal.ofReal stepBound =
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * (9 * (D : ℝ) + 8) +
            4 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
              ∑ j ∈ Finset.range (m + 1), (1 / ((π₀.uncoloredEdges.card - j : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      dsimp only [stepBound]
      ring
    exact (hbind.trans hadd).trans heq.le

/-- Sum reindexing: `∑ j ∈ range k, 1 / (k - j) = ∑ i ∈ Icc 1 k, 1 / i`. -/
private theorem sum_range_sub_inv_eq_Icc (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / ((k - j : ℕ) : ℝ)) =
      ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) := by
  refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]; omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Single-level expected running time of `randColorRemainingM` (`main.tex:753-757`):
at most `25 * D * |E(H)| * log |V|`. -/
theorem expectedTime_randColorRemainingM_le (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (hD2 : 2 ≤ D) (π₀ : PartialEdgeColoring H D)
    (hweak₀ : ∀ e ∈ π₀.uncoloredEdges, IsWeakEdge H D e)
    (hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ)) :
    expectedTime (randColorRemainingM H hD π₀) ≤
      ENNReal.ofReal (25 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
        Real.log (Fintype.card V : ℝ)) := by
  set k := π₀.uncoloredEdges.card
  by_cases hk0 : k = 0
  · unfold randColorRemainingM
    rw [show π₀.uncoloredEdges.card = 0 from hk0, randColorSteps, expectedTime_pure]
    simp
  · have hk1 : 1 ≤ k := by omega
    have hk_le_m : k ≤ H.edgeFinset.card := by
      have := π₀.card_coloredEdges_add_uncoloredEdges; omega
    have hm1 : 1 ≤ H.edgeFinset.card := by omega
    have hlog_k : Real.log (k : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ) := by
      have hm_le_sq : (H.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have h1 : 2 * H.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
          rw [← H.sum_degrees_eq_twice_card_edges]
          calc ∑ v : V, H.degree v ≤ ∑ _v : V, Fintype.card V :=
                Finset.sum_le_sum fun v _ ↦ (H.degree_lt_card_verts v).le
            _ = Fintype.card V * Fintype.card V := by simp
        have h2 : H.edgeFinset.card ≤ Fintype.card V ^ 2 := by rw [sq]; omega
        exact_mod_cast h2
      have hk_le_sq : (k : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 :=
        (Nat.cast_le.mpr hk_le_m).trans hm_le_sq
      calc Real.log (k : ℝ) ≤ Real.log ((Fintype.card V : ℝ) ^ 2) :=
            Real.log_le_log (Nat.cast_pos.mpr hk1) hk_le_sq
        _ = 2 * Real.log (Fintype.card V : ℝ) := by rw [Real.log_pow]; norm_num
    have hbase := expectedTime_randColorSteps_le H hD hD2 π₀ hweak₀ k le_rfl
    refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sum_range_sub_inv_eq_Icc]
    have hharm : ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ≤ 3 * Real.log (Fintype.card V : ℝ) := by
      have h1 := harmonic_le_log_add_one k hk1
      linarith
    have hD2_r : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD2
    have hk_r : (k : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_le.mpr hk_le_m
    have hpart1 : (k : ℝ) * (9 * (D : ℝ) + 8) ≤
        13 * (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ) := by
      have h1 : (k : ℝ) * (9 * (D : ℝ) + 8) ≤ 13 * (D : ℝ) * (H.edgeFinset.card : ℝ) := by
        nlinarith only [hD2_r, hk_r]
      have h2 := mul_le_mul_of_nonneg_left hlog
        (show (0 : ℝ) ≤ 13 * (D : ℝ) * (H.edgeFinset.card : ℝ) by positivity)
      linarith only [h1, h2]
    have hpart2 : 4 * (D : ℝ) * (H.edgeFinset.card : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ≤
        12 * (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ) := by
      have hnn : 0 ≤ 4 * (D : ℝ) * (H.edgeFinset.card : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hharm hnn
      linarith
    linarith

/-- Transition kernel coupling `randColorSteps` to `Cslib.Probability.PMF.seqProcess`. -/
private noncomputable def randStepKernel (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (π₀ : PartialEdgeColoring H D) :
    ∀ t : ℕ, (Fin t → TimeM ℕ (PartialEdgeColoring H D) × ℕ) →
      PMF (TimeM ℕ (PartialEdgeColoring H D) × ℕ)
  | 0, _ =>
    if h : (∀ e ∈ π₀.uncoloredEdges, IsWeakEdge H D e) ∧ π₀.uncoloredEdges.Nonempty then
      ProbComp.eval (randOneStepWithLen H hD π₀ h.1 h.2)
    else
      PMF.pure (pure π₀, 0)
  | t + 1, hist =>
    let π := (hist (Fin.last t)).1.ret
    if h : (∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) ∧ π.uncoloredEdges.Nonempty then
      ProbComp.eval (randOneStepWithLen H hD π h.1 h.2)
    else
      PMF.pure (pure π, 0)

/-- Final coloring extracted from a `seqProcess` trajectory of length `m`. -/
private def seqFinalColoring {H : SimpleGraph V} {D : ℕ} (π₀ : PartialEdgeColoring H D) :
    ∀ {m : ℕ}, (Fin m → TimeM ℕ (PartialEdgeColoring H D) × ℕ) → PartialEdgeColoring H D
  | 0, _ => π₀
  | m + 1, hist => (hist (Fin.last m)).1.ret

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  rw [PMF.map, PMF.pure_bind]; rfl

private theorem pmf_map_map {α β γ : Type*} (p : PMF α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (g ∘ f) := by
  simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Exact distributional coupling between `randColorSteps` and `PMF.seqProcess`. -/
private theorem eval_randColorSteps_eq_seqProcess_map (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (hD : H.maxDegree ≤ D) (π₀ : PartialEdgeColoring H D) :
    ∀ (m : ℕ),
      ProbComp.eval (randColorSteps H hD π₀ m) =
        (seqProcess (randStepKernel H hD π₀) m).map fun hist ↦
          ⟨seqFinalColoring π₀ hist, ∑ t : Fin m, (hist t).1.time⟩
  | 0 => by
    rw [randColorSteps, ProbComp.eval_pure, seqProcess, pmf_map_pure]
    simp [seqFinalColoring]
    rfl
  | m + 1 => by
    have ih := eval_randColorSteps_eq_seqProcess_map H hD π₀ m
    rw [randColorSteps, probTimeBind, ProbComp.eval_freeMBind, ih, seqProcess, PMF.bind_map,
      PMF.map_bind]
    refine congrArg (PMF.bind (seqProcess (randStepKernel H hD π₀) m)) (funext fun hist ↦ ?_)
    rw [pmf_map_map]
    dsimp only [Function.comp_apply]
    set π := seqFinalColoring π₀ hist
    have hker : randStepKernel H hD π₀ m hist =
        if h : (∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) ∧ π.uncoloredEdges.Nonempty then
          ProbComp.eval (randOneStepWithLen H hD π h.1 h.2)
        else
          PMF.pure (pure π, 0) := by
      cases m <;> rfl
    rw [hker]
    split_ifs with h
    · rw [randOneStep, ProbComp.eval_freeMMap, ProbComp.eval_freeMMap, pmf_map_map]
      refine congrArg (PMF.map · (ProbComp.eval (randOneStepWithLen H hD π h.1 h.2)))
        (funext fun z ↦ ?_)
      simp only [Function.comp_apply, seqFinalColoring, Fin.snoc_last, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc]
    · rw [ProbComp.eval_freeMMap, ProbComp.eval_pure, pmf_map_pure, pmf_map_pure]
      simp only [Function.comp_apply, seqFinalColoring, Fin.snoc_last, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, TimeM.ret_pure, TimeM.time_pure]

/-- Support invariant along `seqProcess (randStepKernel H hD π₀) t`. -/
private theorem seqProcess_randStepKernel_support (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (hD : H.maxDegree ≤ D) (π₀ : PartialEdgeColoring H D)
    (hweak₀ : ∀ e ∈ π₀.uncoloredEdges, IsWeakEdge H D e)
    {t : ℕ} (ht : t ≤ π₀.uncoloredEdges.card)
    {hist : Fin t → TimeM ℕ (PartialEdgeColoring H D) × ℕ}
    (hhist : hist ∈ (seqProcess (randStepKernel H hD π₀) t).support) :
    (seqFinalColoring π₀ hist).uncoloredEdges.card + t = π₀.uncoloredEdges.card ∧
    (∀ e ∈ (seqFinalColoring π₀ hist).uncoloredEdges, IsWeakEdge H D e) := by
  have hmem : (⟨seqFinalColoring π₀ hist, ∑ j : Fin t, (hist j).1.time⟩ :
      TimeM ℕ (PartialEdgeColoring H D)) ∈
      (ProbComp.eval (randColorSteps H hD π₀ t)).support := by
    rw [eval_randColorSteps_eq_seqProcess_map, PMF.mem_support_map_iff]
    exact ⟨hist, hhist, rfl⟩
  exact randColorSteps_support H hD π₀ hweak₀ t ht _ hmem

/-- Stepwise time bound along every trajectory in `seqProcess (randStepKernel H hD π₀) m`. -/
private theorem seqProcess_randStepKernel_time_le (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (hD : H.maxDegree ≤ D) (π₀ : PartialEdgeColoring H D)
    (hweak₀ : ∀ e ∈ π₀.uncoloredEdges, IsWeakEdge H D e) :
    ∀ (m : ℕ), m ≤ π₀.uncoloredEdges.card →
      ∀ hist ∈ (seqProcess (randStepKernel H hD π₀) m).support,
        ∑ t : Fin m, (hist t).1.time ≤ m * (9 * D + 8) + 2 * ∑ t : Fin m, (hist t).2
  | 0, _, _, _ => by simp
  | m + 1, hm, hist, hhist => by
    rw [seqProcess, PMF.mem_support_bind_iff] at hhist
    obtain ⟨h₀, hh₀, hz⟩ := hhist
    rw [PMF.mem_support_map_iff] at hz
    obtain ⟨z, hz_supp, rfl⟩ := hz
    have ih := seqProcess_randStepKernel_time_le H hD π₀ hweak₀ m (by omega) h₀ hh₀
    have hinv := seqProcess_randStepKernel_support H hD π₀ hweak₀ (by omega) hh₀
    have hne : (seqFinalColoring π₀ h₀).uncoloredEdges.Nonempty := Finset.card_pos.mp (by omega)
    have hker : randStepKernel H hD π₀ m h₀ =
        ProbComp.eval (randOneStepWithLen H hD (seqFinalColoring π₀ h₀) hinv.2 hne) := by
      cases m with
      | zero => exact dite_eq_left ⟨hinv.2, hne⟩
      | succ n => exact dite_eq_left ⟨hinv.2, hne⟩
    rw [hker] at hz_supp
    have hst := (randOneStepWithLen_support H hD (seqFinalColoring π₀ h₀) hinv.2 hne hz_supp).2.2.1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hmul : (m + 1) * (9 * D + 8) = m * (9 * D + 8) + (9 * D + 8) := Nat.add_one_mul m _
    omega

/-- **Appendix A single-level high-probability bound** (`sec:whp`, `main.tex:819-842`):
for every exponent `κ > 0`, `randColorRemainingM` finishes within
`(28 * κ + 111) * D * |E(H)| * log |V|` ticks except with probability at most
`|V| ^ (-(κ + 3))`, proved unconditionally via `multiplicative_azuma_seqProcess`. -/
theorem randColorRemainingM_whp (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (hD2 : 2 ≤ D) (π₀ : PartialEdgeColoring H D)
    (hweak₀ : ∀ e ∈ π₀.uncoloredEdges, IsWeakEdge H D e)
    (hneH : H.edgeFinset.Nonempty)
    (hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ))
    {κ : ℝ} (hκ : 0 < κ) :
    ((ProbComp.eval (randColorRemainingM H hD π₀)).toOuterMeasure
      {r | (28 * κ + 111) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
        Real.log (Fintype.card V : ℝ) ≤ (r.time : ℝ)}).toReal ≤
      (Fintype.card V : ℝ) ^ (-(κ + 3)) := by
  set k := π₀.uncoloredEdges.card
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : Fintype.card V = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    rw [h0] at hlog; norm_num at hlog
  by_cases hk0 : k = 0
  · unfold randColorRemainingM
    rw [show π₀.uncoloredEdges.card = 0 from hk0, randColorSteps, ProbComp.eval_pure]
    have hnot : (pure π₀ : TimeM ℕ (PartialEdgeColoring H D)) ∉
        {r : TimeM ℕ (PartialEdgeColoring H D) |
          (28 * κ + 111) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
            Real.log (Fintype.card V : ℝ) ≤ (r.time : ℝ)} := by
      simp only [Set.mem_ofPred_eq, TimeM.time_pure, Nat.cast_zero, not_le]
      have hm_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hneH)
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
      positivity
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
    exact Real.rpow_nonneg hn_pos.le _
  · have hk1 : 1 ≤ k := by omega
    have hk_le_m : k ≤ H.edgeFinset.card := by
      have := π₀.card_coloredEdges_add_uncoloredEdges; omega
    have hm1 : 1 ≤ H.edgeFinset.card := by omega
    have hact_pos : 0 < (activeVerts H).card := by
      obtain ⟨e, he⟩ := hneH
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => exact Finset.card_pos.mpr ⟨u, mem_activeVerts_of_adj he⟩
    set c : ℝ := ((activeVerts H).card : ℝ)
    have hc_pos : 0 < c := Nat.cast_pos.mpr hact_pos
    have hc_le : c ≤ 2 * (H.edgeFinset.card : ℝ) := by
      dsimp only [c]
      exact_mod_cast card_activeVerts_le_two_mul_edges H
    -- Apply `multiplicative_azuma_seqProcess` to `X t hist = (hist (Fin.last t)).2`.
    let X : ∀ t : ℕ, (Fin (t + 1) → TimeM ℕ (PartialEdgeColoring H D) × ℕ) → ℝ :=
      fun t hist ↦ ((hist (Fin.last t)).2 : ℝ)
    let a : ℕ → ℝ := fun t ↦
      (2 * (D : ℝ) * (H.edgeFinset.card : ℝ)) / ((k - t : ℕ) : ℝ) +
        if t = 0 then c * Real.log (Fintype.card V : ℝ) else 0
    have hrange : ∀ t < k, ∀ hist ∈ (seqProcess (randStepKernel H hD π₀) t).support,
        ∀ z ∈ (randStepKernel H hD π₀ t hist).support, X t (Fin.snoc hist z) ∈ Set.Icc 0 c := by
      intro t ht hist hhist z hz
      have hinv := seqProcess_randStepKernel_support H hD π₀ hweak₀ (by omega) hhist
      have hne_t : (seqFinalColoring π₀ hist).uncoloredEdges.Nonempty :=
        Finset.card_pos.mp (by omega)
      have hker : randStepKernel H hD π₀ t hist =
          ProbComp.eval (randOneStepWithLen H hD (seqFinalColoring π₀ hist) hinv.2 hne_t) := by
        cases t with
        | zero => exact dite_eq_left ⟨hinv.2, hne_t⟩
        | succ n => exact dite_eq_left ⟨hinv.2, hne_t⟩
      rw [hker] at hz
      have hbd := (randOneStepWithLen_support H hD (seqFinalColoring π₀ hist) hinv.2 hne_t hz).2.2.2
      simp only [X, Fin.snoc_last, Set.mem_Icc]
      exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hbd⟩
    have hmean : ∀ t < k, ∀ hist ∈ (seqProcess (randStepKernel H hD π₀) t).support,
        ∑' z, ((randStepKernel H hD π₀ t hist) z).toReal * X t (Fin.snoc hist z) ≤ a t := by
      intro t ht hist hhist
      have hinv := seqProcess_randStepKernel_support H hD π₀ hweak₀ (by omega) hhist
      have hne_t : (seqFinalColoring π₀ hist).uncoloredEdges.Nonempty :=
        Finset.card_pos.mp (by omega)
      have hker : randStepKernel H hD π₀ t hist =
          ProbComp.eval (randOneStepWithLen H hD (seqFinalColoring π₀ hist) hinv.2 hne_t) := by
        cases t with
        | zero => exact dite_eq_left ⟨hinv.2, hne_t⟩
        | succ n => exact dite_eq_left ⟨hinv.2, hne_t⟩
      rw [hker]
      simp only [X, Fin.snoc_last]
      have hsin := randOneStepWithLen_expected_len_le H hD hD2 (seqFinalColoring π₀ hist)
        hinv.2 hne_t
      have hcard : (seqFinalColoring π₀ hist).uncoloredEdges.card = k - t := by omega
      conv_rhs at hsin => rw [hcard]
      dsimp only [a]
      split_ifs
      · have hnn : 0 ≤ c * Real.log (Fintype.card V : ℝ) := by positivity
        linarith
      · linarith
    set δ : ℝ := 2 * κ + 6
    have hδ_pos : 0 < δ := by linarith
    have haz := multiplicative_azuma_seqProcess (randStepKernel H hD π₀) X a hc_pos k
      hrange hmean hδ_pos
    set μ : ℝ := ∑ t ∈ Finset.range k, a t
    -- Lower bound `c * log n ≤ μ` and upper bound `μ ≤ 7 * D * |E(H)| * log n`.
    have hμ_sum : μ = c * Real.log (Fintype.card V : ℝ) +
        2 * (D : ℝ) * (H.edgeFinset.card : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) := by
      dsimp only [μ, a]
      rw [Finset.sum_add_distrib]
      have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hite : ∑ t ∈ Finset.range k, (if t = 0 then c * Real.log (Fintype.card V : ℝ) else 0) =
          c * Real.log (Fintype.card V : ℝ) := by
        simp [h0_mem]
      rw [hite, add_comm, ← sum_range_sub_inv_eq_Icc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hμ_ge : c * Real.log (Fintype.card V : ℝ) ≤ μ := by
      rw [hμ_sum]
      have hnn : 0 ≤ 2 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
          ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      linarith
    have hlog_k : Real.log (k : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ) := by
      have hm_le_sq : (H.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have h1 : 2 * H.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
          rw [← H.sum_degrees_eq_twice_card_edges]
          calc ∑ v : V, H.degree v ≤ ∑ _v : V, Fintype.card V :=
                Finset.sum_le_sum fun v _ ↦ (H.degree_lt_card_verts v).le
            _ = Fintype.card V * Fintype.card V := by simp
        have h2 : H.edgeFinset.card ≤ Fintype.card V ^ 2 := by rw [sq]; omega
        exact_mod_cast h2
      calc Real.log (k : ℝ) ≤ Real.log ((Fintype.card V : ℝ) ^ 2) :=
            Real.log_le_log (Nat.cast_pos.mpr hk1) ((Nat.cast_le.mpr hk_le_m).trans hm_le_sq)
        _ = 2 * Real.log (Fintype.card V : ℝ) := by rw [Real.log_pow]; norm_num
    have hμ_le : μ ≤ 7 * (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ) := by
      rw [hμ_sum]
      have hharm : ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ≤ 3 * Real.log (Fintype.card V : ℝ) := by
        linarith [harmonic_le_log_add_one k hk1]
      have hD2_r : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD2
      have h1 : c * Real.log (Fintype.card V : ℝ) ≤
          (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ) := by
        have hc_Dm : c ≤ (D : ℝ) * (H.edgeFinset.card : ℝ) := by nlinarith only [hc_le, hD2_r]
        exact mul_le_mul_of_nonneg_right hc_Dm (by linarith only [hlog])
      have h2 : 2 * (D : ℝ) * (H.edgeFinset.card : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ≤
          6 * (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ) := by
        have := mul_le_mul_of_nonneg_left hharm
          (show 0 ≤ 2 * (D : ℝ) * (H.edgeFinset.card : ℝ) by positivity)
        linarith
      linarith
    -- Relate `randColorRemainingM`'s tail event to `seqProcess`'s Azuma tail event.
    have htail_le :
        ((ProbComp.eval (randColorRemainingM H hD π₀)).toOuterMeasure
          {r | (28 * κ + 111) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
            Real.log (Fintype.card V : ℝ) ≤ (r.time : ℝ)}).toReal ≤
        ((seqProcess (randStepKernel H hD π₀) k).toOuterMeasure
          {hist | (1 + δ) * μ ≤ ∑ t : Fin k,
            X t.1 (fun j : Fin (t.1 + 1) ↦ hist (Fin.castLE (by omega) j))}).toReal := by
      unfold randColorRemainingM
      rw [eval_randColorSteps_eq_seqProcess_map]
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum (fun hist ↦ ?_)
      classical
      by_cases hsupp : hist ∈ (seqProcess (randStepKernel H hD π₀) k).support
      · by_cases hmem : hist ∈
            (fun hist : Fin k → TimeM ℕ (PartialEdgeColoring H D) × ℕ ↦
              (⟨seqFinalColoring π₀ hist, ∑ t : Fin k, (hist t).1.time⟩ :
                TimeM ℕ (PartialEdgeColoring H D))) ⁻¹'
            {r | (28 * κ + 111) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
              Real.log (Fintype.card V : ℝ) ≤ (r.time : ℝ)}
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem]
          change (1 + δ) * μ ≤ ∑ t : Fin k,
            X t.1 (fun j : Fin (t.1 + 1) ↦ hist (Fin.castLE (by omega) j))
          have hsumX : ∑ t : Fin k,
              X t.1 (fun j : Fin (t.1 + 1) ↦ hist (Fin.castLE (by omega) j)) =
              ∑ t : Fin k, ((hist t).2 : ℝ) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [X]
            rfl
          rw [hsumX]
          have htime_bd : (∑ t : Fin k, ((hist t).1.time : ℝ)) ≤
              (k : ℝ) * (9 * (D : ℝ) + 8) + 2 * ∑ t : Fin k, ((hist t).2 : ℝ) := by
            have := seqProcess_randStepKernel_time_le H hD π₀ hweak₀ k le_rfl hist hsupp
            exact_mod_cast this
          change (28 * κ + 111) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
              Real.log (Fintype.card V : ℝ) ≤ ((∑ t : Fin k, (hist t).1.time : ℕ) : ℝ) at hmem
          rw [Nat.cast_sum] at hmem
          have hD2_r : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD2
          have hk_r : (k : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_le.mpr hk_le_m
          have hdet : (k : ℝ) * (9 * (D : ℝ) + 8) ≤
              13 * (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ) := by
            have h1 : (k : ℝ) * (9 * (D : ℝ) + 8) ≤ 13 * (D : ℝ) * (H.edgeFinset.card : ℝ) := by
              nlinarith only [hD2_r, hk_r]
            have h2 := mul_le_mul_of_nonneg_left hlog
              (show (0 : ℝ) ≤ 13 * (D : ℝ) * (H.edgeFinset.card : ℝ) by positivity)
            linarith only [h1, h2]
          have h2mu : 2 * ((1 + δ) * μ) ≤
              (28 * κ + 98) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
                Real.log (Fintype.card V : ℝ) := by
            have h1d : 0 ≤ 2 * (1 + δ) := by linarith
            have := mul_le_mul_of_nonneg_left hμ_le h1d
            have heq : 2 * (1 + δ) * (7 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
                Real.log (Fintype.card V : ℝ)) =
                (28 * κ + 98) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
                  Real.log (Fintype.card V : ℝ) := by
              dsimp only [δ]; ring
            linarith
          linarith
        · rw [Set.indicator_of_notMem hmem]; exact zero_le
      · have hz : seqProcess (randStepKernel H hD π₀) π₀.uncoloredEdges.card hist = 0 :=
          ((seqProcess (randStepKernel H hD π₀) k).apply_eq_zero_iff hist).mpr hsupp
        simp [Set.indicator_apply, hz]
    -- Show `exp (-(δ^2 * μ / ((2 + δ) * c))) ≤ n ^ (-(κ + 3))`.
    have hexp_le : Real.exp (-(δ ^ 2 * μ / ((2 + δ) * c))) ≤
        (Fintype.card V : ℝ) ^ (-(κ + 3)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hratio_δ : (κ + 3) ≤ δ ^ 2 / (2 + δ) := by
        rw [le_div_iff₀ (by linarith : 0 < 2 + δ)]
        dsimp only [δ]; nlinarith
      have hratio_μ : Real.log (Fintype.card V : ℝ) ≤ μ / c :=
        (le_div_iff₀ hc_pos).mpr (by linarith)
      have hprod : (κ + 3) * Real.log (Fintype.card V : ℝ) ≤ (δ ^ 2 / (2 + δ)) * (μ / c) :=
        mul_le_mul hratio_δ hratio_μ (by linarith) (by positivity)
      have hrew : (δ ^ 2 / (2 + δ)) * (μ / c) = δ ^ 2 * μ / ((2 + δ) * c) :=
        div_mul_div_comm _ _ _ _
      linarith
    exact htail_le.trans (haz.trans hexp_le)

end SingleLevelRandomized

end Papers.arxiv_2401_13839
