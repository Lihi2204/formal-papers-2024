module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18777.Defs
public import Papers.arxiv_2403_18777.HypergraphContainer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Container Lemma for `(q,k)`-SAT

This module formalizes Section 3.3 of Eric Blais and Cameron Seth, *New Graph and Hypergraph
Container Lemmas with Applications in Property Testing* (`arXiv:2403.18777`): the CSP hypergraph
construction `H_φ`, Observation `prop:edgeConstraintEquiv`, and the hypergraph container lemma
(`lem:GCL-sat` and its container-family reformulation `lem:sat`).

## Main definitions

* `Papers.arxiv_2403_18777.cspHypergraph`: the `q`-uniform hypergraph representation `H_φ` of a
  `q`-uniform CSP `φ` on `V` with alphabet `Fin k`, having vertex set `V × Fin k`.
* `Papers.arxiv_2403_18777.varsOf`, `Papers.arxiv_2403_18777.DistinctVars`: the set of
  variables appearing in a vertex subset `U ⊆ V × Fin k` and the distinct-variable predicate.

## Main results

* `Papers.arxiv_2403_18777.card_inducedEdges_cspHypergraph` (`prop:edgeConstraintEquiv`): for
  any `U ⊆ V × Fin k` with distinct variables and matching assignment `a`, the number of edges in
  `H_φ[U]` equals the number of constraints of `φ[vars(U)]` falsified by `a`.
* `Papers.arxiv_2403_18777.hypergraph_container_lemma_sat` (`lem:GCL-sat`): if `φ` is `ε`-far
  from satisfiable (`ε ≤ exp(-8)`, `2 ≤ q`, `2 q ≤ n`, `1 ≤ k`), then for every independent set
  `I` in `H_φ` there exists `1 ≤ t ≤ 8 k q / ε` with
  `vars(C_t(I)) ≤ (1 - ε t / (4 k q^2 ln(k q / ε))) n`.
* `Papers.arxiv_2403_18777.hypergraph_container_family_sat` (`lem:sat`): container-family
  formulation derived from `lem:GCL-sat` and `prop:container-closure`.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Sections 1.2 & 3.3–3.4.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset TauCeti

/-! ### 1. Hypergraph Representation `H_φ` and Observation `prop:edgeConstraintEquiv` -/

section CSPHypergraph

variable {q k : ℕ} {V : Type*}

/-- The set of variables appearing as first coordinates in a subset `U ⊆ V × Fin k`. -/
noncomputable def varsOf (U : Finset (V × Fin k)) : Finset V := by
  classical
  exact U.image Prod.fst

/-- A subset `U ⊆ V × Fin k` has distinct variables if each variable appears at most once in `U`. -/
def DistinctVars (U : Finset (V × Fin k)) : Prop :=
  ∀ p ∈ U, ∀ p' ∈ U, p.1 = p'.1 → p.2 = p'.2

theorem distinctVars_iff {U : Finset (V × Fin k)} :
    DistinctVars U ↔ ∀ p ∈ U, ∀ p' ∈ U, p.1 = p'.1 → p.2 = p'.2 := Iff.rfl

theorem mem_varsOf {U : Finset (V × Fin k)} {v : V} :
    v ∈ varsOf U ↔ ∃ c : Fin k, (v, c) ∈ U := by
  classical
  unfold varsOf
  simp

theorem varsOf_mono {U₁ U₂ : Finset (V × Fin k)} (h : U₁ ⊆ U₂) :
    varsOf U₁ ⊆ varsOf U₂ := by
  classical
  unfold varsOf
  exact Finset.image_subset_image h

theorem card_varsOf_eq_of_distinctVars {U : Finset (V × Fin k)} (hU : DistinctVars U) :
    #(varsOf U) = #U := by
  classical
  unfold varsOf
  refine Finset.card_image_of_injOn fun p hp p' hp' heq => ?_
  exact Prod.ext heq (hU p hp p' hp' heq)

theorem distinctVars_subset {U₁ U₂ : Finset (V × Fin k)} (h : U₁ ⊆ U₂)
    (hU₂ : DistinctVars U₂) : DistinctVars U₁ :=
  fun p hp p' hp' heq => hU₂ p (h hp) p' (h hp') heq

/-- **Definition (`main.tex:661-665`)**: the `q`-uniform hypergraph representation `H_φ` of a
`q`-uniform CSP `φ` on `V` with alphabet `Fin k`. Vertices are pairs `(v, c) : V × Fin k`; a
`q`-subset `e ⊆ V × Fin k` is a hyperedge iff its `q` vertices have distinct variables and the
corresponding local assignment falsifies the constraint of `φ` on `varsOf e`. -/
noncomputable def cspHypergraph [Fintype V] (φ : UniformCSP q V k) :
    UniformHypergraph q (V × Fin k) := by
  classical
  exact
    { edges :=
        (Finset.univ.powersetCard q).filter fun e =>
          #(varsOf e) = q ∧ ∃ a : V → Fin k, (∀ p ∈ e, a p.1 = p.2) ∧ ¬ φ.accepts (varsOf e) a
      edge_card := fun _ he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }

theorem mem_cspHypergraph_edges [Fintype V] {φ : UniformCSP q V k} {e : Finset (V × Fin k)} :
    e ∈ (cspHypergraph φ).edges ↔
      e.card = q ∧ #(varsOf e) = q ∧
      ∃ a : V → Fin k, (∀ p ∈ e, a p.1 = p.2) ∧ ¬ φ.accepts (varsOf e) a := by
  classical
  simp [cspHypergraph, Finset.mem_powersetCard]

/-- **Observation `prop:edgeConstraintEquiv` (`main.tex:675-678`)**:
for any `U ⊆ V × Fin k` whose vertices correspond to distinct variables and any assignment `a`
agreeing with `U`, the number of edges in `H_φ[U]` equals the number of constraints of
`φ[varsOf U]` falsified by `a`. -/
theorem card_inducedEdges_cspHypergraph [Fintype V] (φ : UniformCSP q V k)
    {U : Finset (V × Fin k)} (hU : DistinctVars U) {a : V → Fin k}
    (ha : ∀ p ∈ U, a p.1 = p.2) :
    #(inducedEdges (cspHypergraph φ) U) = #((φ.restrict (varsOf U)).falsified a) := by
  classical
  refine Finset.card_bij (fun e _ => varsOf e) ?_ ?_ ?_
  · intro e he
    rw [mem_inducedEdges, mem_cspHypergraph_edges] at he
    rcases he with ⟨⟨_, hvars, b, hb, hnb⟩, heU⟩
    rw [UniformCSP.mem_falsified, UniformCSP.accepts_restrict]
    refine ⟨hvars, fun hacc => hnb ?_⟩
    have hsub : varsOf e ⊆ varsOf U := varsOf_mono heU
    have hacc_a : φ.accepts (varsOf e) a := hacc hsub
    refine (φ.local_ext (varsOf e) a b ?_).mp hacc_a
    intro v hv
    rcases mem_varsOf.mp hv with ⟨c, hvc⟩
    exact (ha (v, c) (heU hvc)).trans (hb (v, c) hvc).symm
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁ ⊆ U := (mem_inducedEdges.mp he₁).2
    have h2 : e₂ ⊆ U := (mem_inducedEdges.mp he₂).2
    ext ⟨v, c⟩
    constructor
    · intro hvc
      have hv : v ∈ varsOf e₂ := heq ▸ mem_varsOf.mpr ⟨c, hvc⟩
      rcases mem_varsOf.mp hv with ⟨c', hvc'⟩
      have hcc' : c = c' := hU (v, c) (h1 hvc) (v, c') (h2 hvc') rfl
      exact hcc' ▸ hvc'
    · intro hvc
      have hv : v ∈ varsOf e₁ := heq.symm ▸ mem_varsOf.mpr ⟨c, hvc⟩
      rcases mem_varsOf.mp hv with ⟨c', hvc'⟩
      have hcc' : c = c' := hU (v, c) (h2 hvc) (v, c') (h1 hvc') rfl
      exact hcc' ▸ hvc'
  · intro s hs
    rw [UniformCSP.mem_falsified, UniformCSP.accepts_restrict] at hs
    rcases hs with ⟨hscard, hns⟩
    push Not at hns
    rcases hns with ⟨hsU, hna⟩
    let e : Finset (V × Fin k) := s.image fun v => (v, a v)
    have heU : e ⊆ U := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, hvs, rfl⟩
      rcases mem_varsOf.mp (hsU hvs) with ⟨c, hvc⟩
      have hca : a v = c := ha (v, c) hvc
      exact hca ▸ hvc
    have hvars_e : varsOf e = s := by
      ext v
      simp only [e, mem_varsOf, Finset.mem_image]
      constructor
      · rintro ⟨c, v', hv', hpair⟩
        cases hpair
        exact hv'
      · intro hv
        exact ⟨a v, v, hv, rfl⟩
    have hecard : e.card = q := by
      rw [← card_varsOf_eq_of_distinctVars (distinctVars_subset heU hU), hvars_e, hscard]
    refine ⟨e, ?_, hvars_e⟩
    rw [mem_inducedEdges, mem_cspHypergraph_edges]
    refine ⟨⟨hecard, by rw [hvars_e, hscard], a, ?_, by rw [hvars_e]; exact hna⟩, heU⟩
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    rfl

/-- Satisfiability of `φ[S]` corresponds to an independent set `I` in `H_φ` with distinct
variables `varsOf I = S` (`main.tex:680, 758`). -/
theorem isSatisfiable_restrict_iff_exists_indep [Fintype V] [Nonempty (Fin k)]
    (φ : UniformCSP q V k) (S : Finset V) :
    (φ.restrict S).IsSatisfiable ↔
      ∃ I : Finset (V × Fin k),
        IsHyperIndepSet (cspHypergraph φ) I ∧ DistinctVars I ∧ varsOf I = S := by
  classical
  rw [UniformCSP.isSatisfiable_iff]
  constructor
  · rintro ⟨a, ha⟩
    let I : Finset (V × Fin k) := S.image fun v => (v, a v)
    have hI_dist : DistinctVars I := by
      intro p hp p' hp' heq
      rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      rcases Finset.mem_image.mp hp' with ⟨v', _, rfl⟩
      dsimp only at heq
      rw [heq]
    have hI_vars : varsOf I = S := by
      ext v
      simp only [I, mem_varsOf, Finset.mem_image]
      constructor
      · rintro ⟨c, v', hv', hpair⟩; cases hpair; exact hv'
      · intro hv; exact ⟨a v, v, hv, rfl⟩
    have hIa : ∀ p ∈ I, a p.1 = p.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      rfl
    have hcard0 : #(inducedEdges (cspHypergraph φ) I) = 0 := by
      rw [card_inducedEdges_cspHypergraph φ hI_dist hIa, hI_vars]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact (UniformCSP.mem_falsified.mp he).2 ((UniformCSP.satisfies_iff.mp ha) e)
    refine ⟨I, ?_, hI_dist, hI_vars⟩
    rw [isHyperIndepSet_iff]
    intro e he hsub
    have hmem : e ∈ inducedEdges (cspHypergraph φ) I := mem_inducedEdges.mpr ⟨he, hsub⟩
    have hpos : 0 < #(inducedEdges (cspHypergraph φ) I) := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  · rintro ⟨I, hIndep, hDist, hVars⟩
    let d : Fin k := Classical.arbitrary (Fin k)
    let a : V → Fin k := fun v =>
      if hv : ∃ c : Fin k, (v, c) ∈ I then hv.choose else d
    have ha : ∀ p ∈ I, a p.1 = p.2 := by
      intro p hp
      have hex : ∃ c : Fin k, (p.1, c) ∈ I := ⟨p.2, hp⟩
      simp only [a, hex, ↓reduceDIte]
      exact hDist (p.1, hex.choose) hex.choose_spec p hp rfl
    have hcard0 : #(inducedEdges (cspHypergraph φ) I) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases mem_inducedEdges.mp he with ⟨heH, heI⟩
      exact (isHyperIndepSet_iff.mp hIndep) e heH heI
    have hfals0 : #((φ.restrict S).falsified a) = 0 := by
      rw [← hVars, ← card_inducedEdges_cspHypergraph φ hDist ha, hcard0]
    refine ⟨a, UniformCSP.satisfies_iff.mpr fun e => ?_⟩
    by_cases hcard : e.card = q
    · by_contra hna
      have hmem : e ∈ (φ.restrict S).falsified a := UniformCSP.mem_falsified.mpr ⟨hcard, hna⟩
      have hpos : 0 < #((φ.restrict S).falsified a) := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    · exact (φ.restrict S).uniform e hcard a

end CSPHypergraph

/-! ### 2. Analytic Helpers: Harmonic Series and Abel Summation -/

section AnalyticHelpers

/-- Elementary harmonic series bound `∑_{j=1}^m 1/j ≤ ln m + 1` for `m ≥ 1`. -/
private lemma harmonic_le_log_add_one :
    ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)) ≤ Real.log (m : ℝ) + 1 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
          set r := m + 1
          have hr1 : 1 ≤ r := by omega
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
          have hr1pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have hlog_step : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤
              Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) := by
            rw [← Real.log_div hr1pos.ne' hrpos.ne']
            have h1 : (1 : ℝ) + 1 / (r : ℝ) = ((r + 1 : ℕ) : ℝ) / (r : ℝ) := by
              push_cast; field_simp [hrpos.ne']
            rw [← h1]
            have hinv : (1 : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = (r : ℝ) / ((r + 1 : ℕ) : ℝ) := by
              push_cast; field_simp [hr1pos.ne']; ring
            have hexp : (r : ℝ) / ((r + 1 : ℕ) : ℝ) ≤
                Real.exp (-(1 / ((r + 1 : ℕ) : ℝ))) := by
              rw [← hinv]
              linarith [Real.add_one_le_exp (-(1 / ((r + 1 : ℕ) : ℝ)))]
            have hpos_frac : (0 : ℝ) < (r : ℝ) / ((r + 1 : ℕ) : ℝ) := by positivity
            have hlog_le := Real.log_le_log hpos_frac hexp
            rw [Real.log_exp, Real.log_div hrpos.ne' hr1pos.ne'] at hlog_le
            have hlog_inv : Real.log (1 + 1 / (r : ℝ)) =
                Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) := by
              rw [h1, Real.log_div hr1pos.ne' hrpos.ne']
            rw [hlog_inv]
            linarith
          linarith [ih hr1]

/-- Summation by parts (Abel summation) for non-increasing nonnegative weights `c` and partial
sums bounded by `B * t`: `∑_{t=1}^T x_t c_t ≤ B * ∑_{t=1}^T c_t`. -/
private lemma abel_sum_le {T : ℕ} (x c : ℕ → ℝ) (B : ℝ)
    (hc_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ c t)
    (hc_anti : ∀ t, 1 ≤ t → t < T → c (t + 1) ≤ c t)
    (hpart : ∀ t ∈ Finset.Icc 1 T, (∑ j ∈ Finset.Icc 1 t, x j) ≤ (t : ℝ) * B) :
    (∑ t ∈ Finset.Icc 1 T, x t * c t) ≤ B * (∑ t ∈ Finset.Icc 1 T, c t) := by
  -- Prove by induction on `T` for a general `c`? Better: exact Abel identity!
  have habel : ∀ (m : ℕ) (a : ℕ → ℝ),
      (∑ t ∈ Finset.Icc 1 m, a t * c t) =
        (∑ j ∈ Finset.Icc 1 m, a j) * c m +
        ∑ t ∈ Finset.Icc 1 (m - 1), (∑ j ∈ Finset.Icc 1 t, a j) * (c t - c (t + 1)) := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp
        | succ m =>
            set r := m + 1
            have hIcc1 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hIcc2 : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot1 : r + 1 ∉ Finset.Icc 1 r := by simp
            have hnot2 : r ∉ Finset.Icc 1 (r - 1) := by simp; omega
            have hsub1 : (r + 1) - 1 = r := by omega
            have hrhs_split :
                (∑ t ∈ Finset.Icc 1 r, (∑ j ∈ Finset.Icc 1 t, a j) * (c t - c (t + 1))) =
                (∑ j ∈ Finset.Icc 1 r, a j) * (c r - c (r + 1)) +
                ∑ t ∈ Finset.Icc 1 (r - 1), (∑ j ∈ Finset.Icc 1 t, a j) * (c t - c (t + 1)) := by
              conv_lhs => rw [hIcc2, Finset.sum_insert hnot2]
            rw [hsub1, hIcc1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih, hrhs_split]
            ring
  cases T with
  | zero => simp
  | succ T' =>
      set T := T' + 1
      have h1 := habel T x
      have h2 := habel T (fun _ => B)
      have hconst : ∀ t : ℕ, (∑ _j ∈ Finset.Icc 1 t, B) = (t : ℝ) * B := fun t => by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : t + 1 - 1 = t := by omega
        rw [this]
      have hBsum : (∑ t ∈ Finset.Icc 1 T, B * c t) = B * (∑ t ∈ Finset.Icc 1 T, c t) := by
        rw [← Finset.mul_sum]
      rw [h1, ← hBsum, h2]
      have hterm1 : (∑ j ∈ Finset.Icc 1 T, x j) * c T ≤
          (∑ _j ∈ Finset.Icc 1 T, B) * c T := by
        rw [hconst T]
        exact mul_le_mul_of_nonneg_right
          (hpart T (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (hc_nonneg T (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      have hterm2 : ∑ t ∈ Finset.Icc 1 (T - 1), (∑ j ∈ Finset.Icc 1 t, x j) * (c t - c (t + 1)) ≤
          ∑ t ∈ Finset.Icc 1 (T - 1), (∑ _j ∈ Finset.Icc 1 t, B) * (c t - c (t + 1)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
        rw [hconst t]
        have hdiff : 0 ≤ c t - c (t + 1) := sub_nonneg.mpr (hc_anti t ht1 (by omega))
        exact mul_le_mul_of_nonneg_right
          (hpart t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)) hdiff
      linarith

/-- Edge-addition peel bound: adding a vertex set `A` to `S` increases the number of induced
edges in `H` by at most `∑ v ∈ A, hDegIn H (S ∪ A) v`. -/
private lemma card_inducedEdges_union_le {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph q V) (S A : Finset V) :
    #(inducedEdges H (S ∪ A)) ≤ #(inducedEdges H S) + ∑ v ∈ A, hDegIn H (S ∪ A) v := by
  have hsub : inducedEdges H (S ∪ A) \ inducedEdges H S ⊆
      A.biUnion fun v => H.edges.filter fun e => e ⊆ S ∪ A ∧ v ∈ e := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heSA, henotS⟩
    rw [mem_inducedEdges] at heSA henotS
    have hnotSub : ¬ e ⊆ S := fun hs => henotS ⟨heSA.1, hs⟩
    rw [Finset.not_subset] at hnotSub
    rcases hnotSub with ⟨v, hve, hvnotS⟩
    have hvA : v ∈ A := by
      rcases Finset.mem_union.mp (heSA.2 hve) with hvS | hvA
      · exact absurd hvS hvnotS
      · exact hvA
    exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨heSA.1, heSA.2, hve⟩⟩
  have hle1 : #(inducedEdges H (S ∪ A) \ inducedEdges H S) ≤ ∑ v ∈ A, hDegIn H (S ∪ A) v := by
    calc #(inducedEdges H (S ∪ A) \ inducedEdges H S)
        ≤ #(A.biUnion fun v => H.edges.filter fun e => e ⊆ S ∪ A ∧ v ∈ e) :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ A, #(H.edges.filter fun e => e ⊆ S ∪ A ∧ v ∈ e) := Finset.card_biUnion_le
      _ = ∑ v ∈ A, hDegIn H (S ∪ A) v :=
          Finset.sum_congr rfl fun v _ => (hDegIn_eq_card H (S ∪ A) v).symm
  have hSsub : inducedEdges H S ⊆ inducedEdges H (S ∪ A) :=
    inducedEdges_mono Finset.subset_union_left
  have hsd := Finset.card_sdiff_of_subset hSsub
  have hcle := Finset.card_le_card hSsub
  omega

/-- Absorption identity `n * C(n - 1, q - 1) = q * C(n, q)` for `1 ≤ q ≤ n`. -/
private lemma mul_choose_pred_eq_sat (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) :
    (n : ℝ) * ((n - 1).choose (q - 1) : ℝ) = (q : ℝ) * (n.choose q : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
      cases q with
      | zero => omega
      | succ q =>
          have hnat : (n + 1) * n.choose q = (q + 1) * (n + 1).choose (q + 1) := by
            simpa [mul_comm] using Nat.add_one_mul_choose_eq n q
          exact_mod_cast hnat

/-- Numeric coefficient bound for `lem:GCL-sat`: for `L ≥ 8 + ln 2`,
`1/4 + (2 + ln 8 + L) / (2 L) < 1`. -/
private lemma sat_container_coef_lt {L : ℝ} (hL_ge : 8 + Real.log 2 ≤ L) :
    (1 / 4 : ℝ) + (2 + Real.log 8 + L) / (2 * L) < 1 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : (0 : ℝ) < L := by linarith
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h32 : (32 : ℝ) < Real.exp 4 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h4
    norm_num at h4
    linarith
  have h5log2 : 5 * Real.log 2 < 4 := by
    have h := Real.log_lt_log (by norm_num) h32
    rw [Real.log_exp, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  have hlog_ineq : 2 * (2 + Real.log 8) < L := by linarith
  have h1 : (2 + Real.log 8 + L) / (2 * L) < 3 / 4 := by
    rw [div_lt_iff₀ (show (0 : ℝ) < 2 * L by positivity)]
    linarith
  linarith

end AnalyticHelpers

/-! ### 3. Hypergraph Container Lemma (`lem:GCL-sat` and `lem:sat`) -/

section HypergraphContainerLemma

variable {q k : ℕ} {V : Type*}

/-- **Lemma `lem:GCL-sat` (`main.tex:686-692`)**:
let `φ` be a `q`-uniform CSP on `n = |V|` variables over alphabet `Fin k` (`2 ≤ q`, `2 q ≤ n`,
`1 ≤ k`) that is `ε`-far from satisfiable (`0 < ε ≤ exp (-8)`). Then for every independent set
`I` in `H_φ`, there exists `1 ≤ t ≤ 8 k q / ε` such that the number of distinct variables
appearing in `C_t(I)` is at most `(1 - ε t / (4 k q^2 ln(k q / ε))) * n`. -/
theorem hypergraph_container_lemma_sat [Fintype V] (φ : UniformCSP q V k) {ε : ℝ}
    (hq : 2 ≤ q) (h2qn : 2 * q ≤ Fintype.card V) (hk : 1 ≤ k)
    (hε0 : 0 < ε) (hε8 : ε ≤ Real.exp (-8))
    (hfar : φ.IsFar ε) {I : Finset (V × Fin k)} (hI : IsHyperIndepSet (cspHypergraph φ) I) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ 8 * (k : ℝ) * (q : ℝ) / ε ∧
      (#(varsOf (hContainerSet (cspHypergraph φ) (Fintype.card V) I t)) : ℝ) ≤
        (1 - ε * (t : ℝ) /
          (4 * (k : ℝ) * ((q : ℝ) ^ 2) * Real.log ((k : ℝ) * (q : ℝ) / ε))) *
            (Fintype.card V : ℝ) := by
  classical
  set n := Fintype.card V
  set H := cspHypergraph φ
  set C : ℕ → Finset (V × Fin k) := hContainerSet H n I
  set L := Real.log ((k : ℝ) * (q : ℝ) / ε)
  set T := Nat.floor (8 * (k : ℝ) * (q : ℝ) / ε)
  have hkq_ge2 : (2 : ℝ) ≤ (k : ℝ) * (q : ℝ) := by
    have : 2 ≤ k * q := by nlinarith
    exact_mod_cast this
  have hε_lt1 : ε < 1 := by
    have h1 : Real.exp (-8 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact lt_of_le_of_lt hε8 h1
  have hL_ge : (8 : ℝ) + Real.log 2 ≤ L := by
    have hge : 2 * Real.exp 8 ≤ (k : ℝ) * (q : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hmul : Real.exp 8 * ε ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hε8 (Real.exp_pos 8).le
        rw [← Real.exp_add] at h1
        simpa using h1
      nlinarith
    have hlog := Real.log_le_log (by positivity) hge
    rw [Real.log_mul (by norm_num) (Real.exp_pos 8).ne', Real.log_exp] at hlog
    linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : (0 : ℝ) < L := by linarith
  have hT_le : (T : ℝ) ≤ 8 * (k : ℝ) * (q : ℝ) / ε := Nat.floor_le (by positivity)
  have hT_gt : 8 * (k : ℝ) * (q : ℝ) / ε - 1 < (T : ℝ) := by
    have h := Nat.lt_floor_add_one (8 * (k : ℝ) * (q : ℝ) / ε)
    linarith
  have hT_ge2 : 2 ≤ T := by
    have hexp8 : (16 : ℝ) ≤ Real.exp 8 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      linarith
    have hbig : (3 : ℝ) ≤ 8 * (k : ℝ) * (q : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hmul : Real.exp 8 * ε ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hε8 (Real.exp_pos 8).le
        rw [← Real.exp_add] at h1
        simpa using h1
      nlinarith
    have hle : 2 ≤ Nat.floor (8 * (k : ℝ) * (q : ℝ) / ε) :=
      Nat.le_floor (by norm_num; linarith)
    exact hle
  -- Prove by contradiction: assume every `t ∈ [1, T]` violates the bound
  by_contra hnone
  push Not at hnone
  have hviol : ∀ t ∈ Finset.Icc 1 T,
      (1 - ε * (t : ℝ) / (4 * (k : ℝ) * ((q : ℝ) ^ 2) * L)) * (n : ℝ) <
        (#(varsOf (C t)) : ℝ) := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    exact hnone t ht1 ((by exact_mod_cast htT : (t : ℝ) ≤ (T : ℝ)).trans hT_le)
  have hC_anti : Antitone C := hContainerSet_antitone H n hI
  have hvars_anti : Antitone (fun t => varsOf (C t)) := fun a b hab => varsOf_mono (hC_anti hab)
  have hvars0 : varsOf (C 0) = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true, mem_varsOf, C, hContainerSet_zero]
    exact ⟨⟨0, hk⟩, trivial⟩
  -- Define partition `Z = varsOf (C T)` and `Z_t = varsOf (C (t-1)) \ varsOf (C t)`
  set Z : Finset V := varsOf (C T)
  let Zt : ℕ → Finset V := fun t => varsOf (C (t - 1)) \ varsOf (C t)
  -- For each variable `z ∈ Z`, pick a vertex in `C T` with variable `z`
  have hchooseU : ∀ z : V, z ∈ Z → ∃ c : Fin k, (z, c) ∈ C T := fun z hz => mem_varsOf.mp hz
  let U : Finset (V × Fin k) :=
    Z.attach.image fun z => (z.1, (hchooseU z.1 z.2).choose)
  -- For each `t ∈ 1..T` and `z ∈ Zt t`, pick a vertex in `C (t-1)` with variable `z`
  have hchooseV : ∀ t : ℕ, ∀ z : V, z ∈ Zt t → ∃ c : Fin k, (z, c) ∈ C (t - 1) :=
    fun t z hz => mem_varsOf.mp (Finset.mem_sdiff.mp hz).1
  let Vt : ℕ → Finset (V × Fin k) := fun t =>
    (Zt t).attach.image fun z => (z.1, (hchooseV t z.1 z.2).choose)
  have hU_sub : U ⊆ C T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    exact (hchooseU z.1 z.2).choose_spec
  have hU_vars : varsOf U = Z := by
    ext v
    simp only [U, mem_varsOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨c, v', hv', hpair⟩; cases hpair; exact hv'
    · intro hv; exact ⟨(hchooseU v hv).choose, v, hv, rfl⟩
  have hU_dist : DistinctVars U := by
    intro p hp p' hp' heq
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp hp' with ⟨z', _, rfl⟩
    dsimp only at heq
    have : z = z' := Subtype.ext heq
    rw [this]
  have hVt_sub : ∀ t : ℕ, Vt t ⊆ C (t - 1) := by
    intro t p hp
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    exact (hchooseV t z.1 z.2).choose_spec
  have hVt_vars : ∀ t : ℕ, varsOf (Vt t) = Zt t := by
    intro t
    ext v
    simp only [Vt, mem_varsOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨c, v', hv', hpair⟩; cases hpair; exact hv'
    · intro hv; exact ⟨(hchooseV t v hv).choose, v, hv, rfl⟩
  have hVt_dist : ∀ t : ℕ, DistinctVars (Vt t) := by
    intro t p hp p' hp' heq
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp hp' with ⟨z', _, rfl⟩
    dsimp only at heq
    have : z = z' := Subtype.ext heq
    rw [this]
  have hVt_card : ∀ t : ℕ, #(Vt t) = #(Zt t) := fun t => by
    rw [← card_varsOf_eq_of_distinctVars (hVt_dist t), hVt_vars t]
  -- Pairwise disjointness of `Z` and `Zt t` (`1 ≤ t ≤ T`)
  have hZt_disj : ∀ a b : ℕ, 1 ≤ a → a < b → Disjoint (Zt a) (Zt b) := by
    intro a b _ hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    have hva2 : v ∉ varsOf (C a) := (Finset.mem_sdiff.mp hva).2
    have hvb1 : v ∈ varsOf (C (b - 1)) := (Finset.mem_sdiff.mp hvb).1
    exact hva2 (hvars_anti (show a ≤ b - 1 by omega) hvb1)
  have hZ_disj_Zt : ∀ t : ℕ, 1 ≤ t → t ≤ T → Disjoint Z (Zt t) := by
    intro t _ htT
    rw [Finset.disjoint_left]
    intro v hvZ hvt
    exact (Finset.mem_sdiff.mp hvt).2 (hvars_anti htT hvZ)
  -- Partial sum identity: `∑_{j=1}^t #(Zt j) = n - #(varsOf (C t))`
  have hZt_sum : ∀ t : ℕ, (∑ j ∈ Finset.Icc 1 t, #(Zt j)) + #(varsOf (C t)) = n := by
    intro t
    induction t with
    | zero => simp [hvars0, n]
    | succ t ih =>
        have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
        rw [hIcc, Finset.sum_insert hnot]
        have hsub : varsOf (C (t + 1)) ⊆ varsOf (C t) := hvars_anti (Nat.le_succ t)
        have hsd : #(Zt (t + 1)) + #(varsOf (C (t + 1))) = #(varsOf (C t)) := by
          dsimp only [Zt]
          simp only [Nat.add_sub_cancel]
          rw [Finset.card_sdiff_of_subset hsub]
          exact Nat.sub_add_cancel (Finset.card_le_card hsub)
        omega
  -- Define suffix unions `S t = U ∪ ⋃_{j = t + 1}^T Vt j`
  let S : ℕ → Finset (V × Fin k) := fun t => U ∪ (Finset.Icc (t + 1) T).biUnion Vt
  have hS_sub_C : ∀ t : ℕ, t ≤ T → S t ⊆ C t := by
    intro t htT
    refine Finset.union_subset (hU_sub.trans (hC_anti htT)) ?_
    rw [Finset.biUnion_subset]
    intro j hj
    have hj1 : t ≤ j - 1 := by
      have := (Finset.mem_Icc.mp hj).1; omega
    exact (hVt_sub j).trans (hC_anti hj1)
  have hW_dist : DistinctVars (S 0) := by
    intro p hp p' hp' heq
    have hmem_case : ∀ x ∈ S 0,
        x ∈ U ∨ ∃ j ∈ Finset.Icc 1 T, x ∈ Vt j := fun x hx => by
      rcases Finset.mem_union.mp hx with hxU | hxV
      · exact Or.inl hxU
      · rcases Finset.mem_biUnion.mp hxV with ⟨j, hj, hxj⟩
        exact Or.inr ⟨j, hj, hxj⟩
    rcases hmem_case p hp with hpU | ⟨j, hj, hpj⟩ <;>
    rcases hmem_case p' hp' with hp'U | ⟨j', hj', hp'j'⟩
    · exact hU_dist p hpU p' hp'U heq
    · exfalso
      have h1 : p.1 ∈ Z := hU_vars ▸ mem_varsOf.mpr ⟨p.2, hpU⟩
      have h2 : p.1 ∈ Zt j' := heq ▸ (hVt_vars j' ▸ mem_varsOf.mpr ⟨p'.2, hp'j'⟩)
      exact Finset.disjoint_left.mp (hZ_disj_Zt j' (Finset.mem_Icc.mp hj').1
        (Finset.mem_Icc.mp hj').2) h1 h2
    · exfalso
      have h1 : p'.1 ∈ Z := hU_vars ▸ mem_varsOf.mpr ⟨p'.2, hp'U⟩
      have h2 : p'.1 ∈ Zt j := heq.symm ▸ (hVt_vars j ▸ mem_varsOf.mpr ⟨p.2, hpj⟩)
      exact Finset.disjoint_left.mp (hZ_disj_Zt j (Finset.mem_Icc.mp hj).1
        (Finset.mem_Icc.mp hj).2) h1 h2
    · have hjj' : j = j' := by
        by_contra hne
        have h1 : p.1 ∈ Zt j := hVt_vars j ▸ mem_varsOf.mpr ⟨p.2, hpj⟩
        have h2 : p.1 ∈ Zt j' := heq ▸ (hVt_vars j' ▸ mem_varsOf.mpr ⟨p'.2, hp'j'⟩)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.disjoint_left.mp
            (hZt_disj j j' (Finset.mem_Icc.mp hj).1 hlt) h1 h2
        · exact Finset.disjoint_left.mp
            (hZt_disj j' j (Finset.mem_Icc.mp hj').1 hgt) h2 h1
      subst hjj'
      exact hVt_dist j p hpj p' hp'j' heq
  have hW_vars : varsOf (S 0) = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_cases hvZ : v ∈ Z
    · exact varsOf_mono Finset.subset_union_left (hU_vars ▸ hvZ)
    · -- Find the smallest `t ∈ 1..T` with `v ∉ varsOf (C t)`
      have hex : ∃ t : ℕ, t ≤ T ∧ v ∉ varsOf (C t) := ⟨T, le_rfl, hvZ⟩
      let t₀ := Nat.find hex
      have ht₀_spec := Nat.find_spec hex
      have ht₀_pos : 1 ≤ t₀ := by
        by_contra h0
        have : t₀ = 0 := by omega
        have hv0 : v ∉ varsOf (C 0) := this ▸ ht₀_spec.2
        rw [hvars0] at hv0
        exact hv0 (Finset.mem_univ v)
      have hv_prev : v ∈ varsOf (C (t₀ - 1)) := by
        by_contra hnot
        have hle := Nat.find_min' hex ⟨show t₀ - 1 ≤ T by omega, hnot⟩
        omega
      have hv_Zt : v ∈ Zt t₀ := Finset.mem_sdiff.mpr ⟨hv_prev, ht₀_spec.2⟩
      have hv_Vt : v ∈ varsOf (Vt t₀) := hVt_vars t₀ ▸ hv_Zt
      refine varsOf_mono (Finset.subset_union_right) ?_
      exact varsOf_mono (Finset.subset_biUnion_of_mem Vt
        (Finset.mem_Icc.mpr ⟨ht₀_pos, ht₀_spec.1⟩)) hv_Vt
  have hS_card_le : ∀ t : ℕ, #(S t) ≤ n := fun t => by
    have hsub : S t ⊆ S 0 := Finset.union_subset_union_right
      (Finset.biUnion_subset_biUnion_of_subset_left Vt fun j hj => by
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩)
    calc #(S t) ≤ #(S 0) := Finset.card_le_card hsub
      _ = #(varsOf (S 0)) := (card_varsOf_eq_of_distinctVars hW_dist).symm
      _ = n := by rw [hW_vars, Finset.card_univ]
  -- Extract complete assignment `a : V → Fin k` agreeing with `S 0`
  have hchooseW : ∀ v : V, ∃ c : Fin k, (v, c) ∈ S 0 := fun v =>
    mem_varsOf.mp (hW_vars ▸ Finset.mem_univ v)
  let a : V → Fin k := fun v => (hchooseW v).choose
  have haW : ∀ p ∈ S 0, a p.1 = p.2 := fun p hp =>
    hW_dist (p.1, (hchooseW p.1).choose) (hchooseW p.1).choose_spec p hp rfl
  -- Step 1: bound `#(inducedEdges H U) ≤ (ε / 4) * C(n, q)`
  have hVcard : Fintype.card (V × Fin k) ≤ k * n := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have habs_nq := mul_choose_pred_eq_sat n q (by omega) (by omega)
  have hU_edges : (#(inducedEdges H U) : ℝ) ≤ (ε / 4) * (n.choose q : ℝ) := by
    have hhs := sum_hDegIn_eq_mul_card_inducedEdges H U
    have hdeg_each : ∀ u ∈ U, (hDegIn H U u : ℝ) ≤
        (2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ)) * (((n - 1).choose (q - 1) : ℕ) : ℝ) := by
      intro u _
      have hUle : #U ≤ n := by
        calc #U = #Z := by rw [← card_varsOf_eq_of_distinctVars hU_dist, hU_vars]
          _ ≤ n := Finset.card_le_univ Z
      exact hContainer_maxSubDeg_le_pred H hq h2qn hk hVcard (by omega) hI hU_sub hUle u
    have hsum_real : (q : ℝ) * (#(inducedEdges H U) : ℝ) ≤
        (n : ℝ) * ((2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ)) *
          (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by
      have h1 : (q : ℝ) * (#(inducedEdges H U) : ℝ) = ∑ u ∈ U, (hDegIn H U u : ℝ) := by
        exact_mod_cast hhs.symm
      rw [h1]
      have hUle_r : (#U : ℝ) ≤ (n : ℝ) := by
        have : #U ≤ n := by
          calc #U = #Z := by rw [← card_varsOf_eq_of_distinctVars hU_dist, hU_vars]
            _ ≤ n := Finset.card_le_univ Z
        exact_mod_cast this
      calc ∑ u ∈ U, (hDegIn H U u : ℝ)
          ≤ ∑ _u ∈ U, ((2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ)) *
              (((n - 1).choose (q - 1) : ℕ) : ℝ)) := Finset.sum_le_sum hdeg_each
        _ = (#U : ℝ) * ((2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ)) *
              (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ)) *
              (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by gcongr
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hqm1_T : ((q - 1 : ℕ) : ℝ) * (8 * (k : ℝ) * (q : ℝ) / ε) ≤ (q : ℝ) * (T : ℝ) := by
      have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        have : (q - 1) + 1 = q := by omega
        have h' : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast this
        linarith
      rw [hqm1]
      have h8kq : (q : ℝ) ≤ 8 * (k : ℝ) * (q : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      nlinarith [hT_gt]
    have hrhs : (n : ℝ) * ((2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ)) *
        (((n - 1).choose (q - 1) : ℕ) : ℝ)) ≤ (q : ℝ) * ((ε / 4) * (n.choose q : ℝ)) := by
      have hrew : (n : ℝ) * ((2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ)) *
          (((n - 1).choose (q - 1) : ℕ) : ℝ)) =
          (2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ)) * ((q : ℝ) * (n.choose q : ℝ)) := by
        rw [← habs_nq]; ring
      rw [hrew]
      have hcoef : 2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (T : ℝ) ≤ ε / 4 := by
        rw [div_le_iff₀ hTpos]
        have hstep : 2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) * (4 * (q : ℝ)) ≤
            ε * ((q : ℝ) * (T : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hqm1_T hε0.le
          have heq : ε * (((q - 1 : ℕ) : ℝ) * (8 * (k : ℝ) * (q : ℝ) / ε)) =
              2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) * (4 * (q : ℝ)) := by
            field_simp [hε0.ne']; ring
          linarith
        nlinarith
      have hqn_nn : (0 : ℝ) ≤ (q : ℝ) * (n.choose q : ℝ) := by positivity
      nlinarith
    nlinarith
  -- Step 2: inductively peel `V_1, …, V_T` from `S 0` down to `S T = U`
  let wt : ℕ → ℝ := fun t => if t ≤ 1 then 1 else 1 / ((t - 1 : ℕ) : ℝ)
  have hpeel : ∀ t : ℕ, t ≤ T →
      (#(inducedEdges H (S t)) : ℝ) ≤ (#(inducedEdges H U) : ℝ) +
        (∑ j ∈ Finset.Icc (t + 1) T, (#(Vt j) : ℝ) * wt j) *
          (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by
    intro t
    induction hrem : T - t generalizing t with
    | zero =>
        intro htT
        have htEq : t = T := by omega
        subst htEq
        have hST : S T = U := by
          dsimp only [S]
          have : Finset.Icc (T + 1) T = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.biUnion_empty, Finset.union_empty]
        have hIcc_empty : Finset.Icc (T + 1) T = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hST, hIcc_empty, Finset.sum_empty, zero_mul, add_zero]
    | succ d ih =>
        intro htT
        have htp1 : t + 1 ≤ T := by omega
        have hih := ih (t + 1) (by omega) htp1
        have hS_step : S t = S (t + 1) ∪ Vt (t + 1) := by
          dsimp only [S]
          have hIcc : Finset.Icc (t + 1) T = insert (t + 1) (Finset.Icc (t + 2) T) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.biUnion_insert]
          ac_rfl
        have hadd : (#(inducedEdges H (S t)) : ℝ) ≤
            (#(inducedEdges H (S (t + 1))) : ℝ) +
              ∑ v ∈ Vt (t + 1), (hDegIn H (S t) v : ℝ) := by
          rw [hS_step]
          exact_mod_cast card_inducedEdges_union_le H (S (t + 1)) (Vt (t + 1))
        have hdeg_step : ∀ v ∈ Vt (t + 1), (hDegIn H (S t) v : ℝ) ≤
            wt (t + 1) * (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by
          intro v _
          cases t with
          | zero =>
              have hwt : wt 1 = 1 := by simp [wt]
              rw [hwt, one_mul]
              have h1 : hDegIn H (S 0) v ≤ (n - 1).choose (q - 1) := by
                have hle := hDegIn_le_choose H (S 0) v
                have hSc := hS_card_le 0
                exact hle.trans (Nat.choose_le_choose (q - 1) (by omega))
              have h1r : (hDegIn H (S 0) v : ℝ) ≤ (((n - 1).choose (q - 1) : ℕ) : ℝ) := by
                exact_mod_cast h1
              have h2kq : (1 : ℝ) ≤ 2 * (k : ℝ) * (q : ℝ) := by
                have : 1 ≤ 2 * k * q := by nlinarith
                exact_mod_cast this
              nlinarith [show (0 : ℝ) ≤ (((n - 1).choose (q - 1) : ℕ) : ℝ) by positivity]
          | succ t' =>
              have hwt : wt (t' + 2) = 1 / ((t' + 1 : ℕ) : ℝ) := by
                simp [wt]
              rw [hwt]
              have hdeg := hContainer_maxSubDeg_le H hq h2qn hk hVcard
                (show 1 ≤ t' + 1 by omega) hI (hS_sub_C (t' + 1) (by omega))
                (hS_card_le (t' + 1)) v
              have hrew : (2 * (k : ℝ) * (q : ℝ) / ((t' + 1 : ℕ) : ℝ)) *
                  (((n - 1).choose (q - 1) : ℕ) : ℝ) =
                  1 / ((t' + 1 : ℕ) : ℝ) *
                    (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by ring
              linarith
        have hsum_step : ∑ v ∈ Vt (t + 1), (hDegIn H (S t) v : ℝ) ≤
            (#(Vt (t + 1)) : ℝ) * wt (t + 1) *
              (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by
          calc ∑ v ∈ Vt (t + 1), (hDegIn H (S t) v : ℝ)
              ≤ ∑ _v ∈ Vt (t + 1), (wt (t + 1) *
                  (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ))) :=
                Finset.sum_le_sum hdeg_step
            _ = (#(Vt (t + 1)) : ℝ) * wt (t + 1) *
                  (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hIcc : Finset.Icc (t + 1) T = insert (t + 1) (Finset.Icc (t + 2) T) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : t + 1 ∉ Finset.Icc (t + 2) T := by simp
        rw [hIcc, Finset.sum_insert hnot]
        linarith
  have hW_edges_le := hpeel 0 (Nat.zero_le T)
  -- Step 3: apply Abel summation to `∑_{j=1}^T #(Vt j) * wt j`
  set B := ε * (n : ℝ) / (4 * (k : ℝ) * ((q : ℝ) ^ 2) * L)
  have hpart_le : ∀ t ∈ Finset.Icc 1 T,
      (∑ j ∈ Finset.Icc 1 t, (#(Vt j) : ℝ)) ≤ (t : ℝ) * B := by
    intro t ht
    have hsum_eq : (∑ j ∈ Finset.Icc 1 t, (#(Vt j) : ℝ)) =
        (n : ℝ) - (#(varsOf (C t)) : ℝ) := by
      have hnat : ∑ j ∈ Finset.Icc 1 t, #(Vt j) = ∑ j ∈ Finset.Icc 1 t, #(Zt j) :=
        Finset.sum_congr rfl fun j _ => hVt_card j
      have htot := hZt_sum t
      have hr : (∑ j ∈ Finset.Icc 1 t, (#(Vt j) : ℝ)) + (#(varsOf (C t)) : ℝ) = (n : ℝ) := by
        rw [← Nat.cast_sum, hnat]
        exact_mod_cast htot
      linarith
    have hv := hviol t ht
    have hrew : (1 - ε * (t : ℝ) / (4 * (k : ℝ) * ((q : ℝ) ^ 2) * L)) * (n : ℝ) =
        (n : ℝ) - (t : ℝ) * B := by
      dsimp only [B]; ring
    linarith
  have habel := abel_sum_le (T := T) (fun j => (#(Vt j) : ℝ)) wt B
    (fun t _ => by dsimp only [wt]; split_ifs <;> positivity)
    (fun t ht1 _ => by
      dsimp only [wt]
      split_ifs with h1 h2
      · linarith
      · omega
      · have : (1 : ℝ) ≤ ((t + 1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ t + 1 - 1 by omega)
        exact div_le_one_of_le₀ this (by positivity)
      · have hpos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < t - 1 by omega)
        have hle : ((t - 1 : ℕ) : ℝ) ≤ ((t + 1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show t - 1 ≤ t + 1 - 1 by omega)
        exact one_div_le_one_div_of_le hpos hle)
    hpart_le
  -- Bound `∑_{t=1}^T wt t = 1 + H(T - 1) ≤ 2 + ln 8 + L`
  have hwt_sum : (∑ t ∈ Finset.Icc 1 T, wt t) ≤ 2 + Real.log 8 + L := by
    have hsplit : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : 1 ∉ Finset.Icc 2 T := by simp
    rw [hsplit, Finset.sum_insert hnot1]
    have hwt1 : wt 1 = 1 := by simp [wt]
    have hshift : (∑ t ∈ Finset.Icc 2 T, wt t) = ∑ j ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / (j : ℝ) := by
      refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
      · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Icc.mp ha with ⟨ha2, _⟩
        rcases Finset.mem_Icc.mp hb with ⟨hb2, _⟩
        omega
      · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h2, _⟩
        have : ¬ t ≤ 1 := by omega
        simp [wt, this]
    rw [hwt1, hshift]
    have hharm := harmonic_le_log_add_one (T - 1) (by omega)
    have hTm1_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < T - 1 by omega)
    have hTm1_le : ((T - 1 : ℕ) : ℝ) ≤ 8 * ((k : ℝ) * (q : ℝ) / ε) := by
      have hle : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
      have hrew : 8 * ((k : ℝ) * (q : ℝ) / ε) = 8 * (k : ℝ) * (q : ℝ) / ε := by ring
      linarith [hT_le, hrew]
    have hlog_le := Real.log_le_log hTm1_pos hTm1_le
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog_le
    linarith
  -- Combine Steps 1, 2, 3 and compare with `ε * C(n, q)`
  have hB_factor : B * (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) =
      (ε / (2 * L)) * (n.choose q : ℝ) := by
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have hkne : (k : ℝ) ≠ 0 := by positivity
    dsimp only [B]
    calc ε * (n : ℝ) / (4 * (k : ℝ) * (q : ℝ) ^ 2 * L) *
          (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ))
        = ε / (2 * (q : ℝ) * L) * ((n : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by
          field_simp [hqne, hkne, hL_pos.ne']; ring
      _ = ε / (2 * (q : ℝ) * L) * ((q : ℝ) * (n.choose q : ℝ)) := by rw [habs_nq]
      _ = (ε / (2 * L)) * (n.choose q : ℝ) := by field_simp [hqne, hL_pos.ne']
  have hcoef_lt : (1 / 4 : ℝ) + (2 + Real.log 8 + L) / (2 * L) < 1 :=
    sat_container_coef_lt hL_ge
  have hch_pos : (0 : ℝ) < (n.choose q : ℝ) := by
    exact_mod_cast Nat.choose_pos (show q ≤ n by omega)
  have hW_lt : (#(inducedEdges H (S 0)) : ℝ) < ε * (n.choose q : ℝ) := by
    have hfac_nn : 0 ≤ 2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ) := by positivity
    have hstep1 : (∑ j ∈ Finset.Icc 1 T, (#(Vt j) : ℝ) * wt j) *
        (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) ≤
        (ε / (2 * L)) * (n.choose q : ℝ) * (2 + Real.log 8 + L) := by
      calc (∑ j ∈ Finset.Icc 1 T, (#(Vt j) : ℝ) * wt j) *
            (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ))
          ≤ (B * ∑ j ∈ Finset.Icc 1 T, wt j) *
            (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right habel hfac_nn
        _ = (B * (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ))) *
            (∑ j ∈ Finset.Icc 1 T, wt j) := by ring
        _ = (ε / (2 * L)) * (n.choose q : ℝ) * (∑ j ∈ Finset.Icc 1 T, wt j) := by rw [hB_factor]
        _ ≤ (ε / (2 * L)) * (n.choose q : ℝ) * (2 + Real.log 8 + L) := by gcongr
    have htot_le : (#(inducedEdges H (S 0)) : ℝ) ≤
        ((1 / 4 : ℝ) + (2 + Real.log 8 + L) / (2 * L)) * (ε * (n.choose q : ℝ)) := by
      have hrew : (ε / 4) * (n.choose q : ℝ) +
          (ε / (2 * L)) * (n.choose q : ℝ) * (2 + Real.log 8 + L) =
          ((1 / 4 : ℝ) + (2 + Real.log 8 + L) / (2 * L)) * (ε * (n.choose q : ℝ)) := by ring
      have hW' : (#(inducedEdges H (S 0)) : ℝ) ≤ (#(inducedEdges H U) : ℝ) +
          (∑ j ∈ Finset.Icc 1 T, (#(Vt j) : ℝ) * wt j) *
            (2 * (k : ℝ) * (q : ℝ) * (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by
        rwa [Nat.zero_add] at hW_edges_le
      linarith [hW', hU_edges, hstep1, hrew]
    have hmul_lt : ((1 / 4 : ℝ) + (2 + Real.log 8 + L) / (2 * L)) * (ε * (n.choose q : ℝ)) <
        1 * (ε * (n.choose q : ℝ)) :=
      mul_lt_mul_of_pos_right hcoef_lt (by positivity)
    linarith [htot_le, hmul_lt]
  -- Contradiction with `φ.IsFar ε` via `prop:edgeConstraintEquiv`
  have hfals_eq : #(inducedEdges H (S 0)) = #(φ.falsified a) := by
    have h := card_inducedEdges_cspHypergraph φ hW_dist haW
    rw [hW_vars] at h
    have hreq : (φ.restrict Finset.univ).falsified a = φ.falsified a := by
      ext e
      simp [UniformCSP.mem_falsified, UniformCSP.accepts_restrict]
    rw [hreq] at h
    exact h
  have hfar_a := (UniformCSP.isFar_iff_forall_falsified.mp hfar) a
  rw [← hfals_eq] at hfar_a
  linarith [hW_lt, hfar_a]

/-- **Lemma `lem:sat` (`main.tex:309-317`, container-family formulation)**:
for an `ε`-far `q`-uniform CSP `φ` (`ε ≤ exp (-8)`, `2 ≤ q`, `2 q ≤ n`, `1 ≤ k`), the
fingerprints and containers generated by Algorithm 1 form a container family indexed by
`(F, t)` with `1 ≤ t ≤ 8 k q / ε`, `#F ≤ t (q - 1) ≤ 8 k q (q - 1) / ε`, `F ⊆ I`,
`I \ F ⊆ C_t(F)`, and `vars(C_t(F)) ≤ (1 - ε t / (4 k q^2 ln(k q / ε))) n`. -/
theorem hypergraph_container_family_sat [Fintype V] (φ : UniformCSP q V k) {ε : ℝ}
    (hq : 2 ≤ q) (h2qn : 2 * q ≤ Fintype.card V) (hk : 1 ≤ k)
    (hε0 : 0 < ε) (hε8 : ε ≤ Real.exp (-8)) (hfar : φ.IsFar ε) :
    ∃ (Cfn : Finset (V × Fin k) → ℕ → Finset (V × Fin k)),
      ∀ I : Finset (V × Fin k), IsHyperIndepSet (cspHypergraph φ) I →
        ∃ (F : Finset (V × Fin k)) (t : ℕ),
          1 ≤ t ∧ (t : ℝ) ≤ 8 * (k : ℝ) * (q : ℝ) / ε ∧
          F ⊆ I ∧ #F ≤ t * (q - 1) ∧
          (∀ x ∈ I, x ∉ F → x ∈ Cfn F t) ∧
          (#(varsOf (Cfn F t)) : ℝ) ≤
            (1 - ε * (t : ℝ) /
              (4 * (k : ℝ) * ((q : ℝ) ^ 2) * Real.log ((k : ℝ) * (q : ℝ) / ε))) *
                (Fintype.card V : ℝ) := by
  refine ⟨fun F t => hContainerSet (cspHypergraph φ) (Fintype.card V) F t, fun I hI => ?_⟩
  obtain ⟨t, ht1, ht_le, hvars⟩ :=
    hypergraph_container_lemma_sat φ hq h2qn hk hε0 hε8 hfar hI
  set F := hContainerFingerprint (cspHypergraph φ) (Fintype.card V) I t
  have hinv := hContainer_invariants (cspHypergraph φ) (Fintype.card V) hI t
  have hclos := hContainer_closure (cspHypergraph φ) (Fintype.card V) hI t
  have hFcard := card_hContainerFingerprint_le (cspHypergraph φ) (Fintype.card V) hq hI t
  refine ⟨F, t, ht1, ht_le, hinv.1, hFcard, ?_, ?_⟩
  · intro x hxI hxF
    dsimp only
    rw [hclos]
    exact hinv.2.1 x hxI hxF
  · dsimp only
    rw [hclos]
    exact hvars

end HypergraphContainerLemma


end Papers.arxiv_2403_18777
