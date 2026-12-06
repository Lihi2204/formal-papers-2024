module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Derangements.Finite
public import Papers.arxiv_2411_04572.DigraphHomology
import Mathlib.Tactic.Abel

/-!
# Complete Digraph Flag Homology, Functoriality Failure, and Compass Homology

Explicit directed flag homology theorems for complete digraphs, coned reciprocal edges, and the
compass digraph over an arbitrary field `𝔽`, proved under standard Lean axioms:

1. **Complete digraphs, suspension cycles, vanishing of `H_1`, and derangement conjecture**:
   `completeDigraph V`, explicit `H_1 ≃ₗ[𝔽] 𝔽` for `n = 2`, inductive suspension cycles
   `completeDigraphSuspensionCycle` showing `H_{n-1} ≠ 0` for all `n ≥ 2`, vanishing of `H_1` for
   all `n ≥ 3`, and `CompleteDigraphFlagHomologyConjecture` with unconditional proofs for `k = 0`,
   `k = 1` (`n ≥ 3`), `k ≥ n`, `n = 2`, and `n = 3` (`!3 = 2`).
2. **Coned reciprocal edge and failure of `WkDgr → Ch` functoriality**: `conedReciprocalDigraph`,
   vanishing of `H_1`, and non-existence of any functor `WkDgr ⥤ ChainComplex (ModuleCat 𝔽) ℕ`
   agreeing on objects (up to equality or isomorphism) with `Ω ∘ dFl`.
3. **Compass digraph homology**: full homology of `dFl compassDigraph` in every degree `k`
   (`finrank = 1` in degrees `0` and `2` via `compassFundamentalCycle`, and `0` otherwise).

## Main declarations

- `completeDigraph`, `completeDigraphFinTwoHomologyOneEquiv`, `completeDigraphSuspensionCycle`,
  `not_isZero_dFl_completeDigraph_top_homology`, `isZero_dFl_completeDigraph_homology_one`,
  `CompleteDigraphFlagHomologyConjecture`.
- `conedReciprocalDigraph`, `not_exists_wkDgr_dFl_omega_functor_iso`,
  `not_exists_wkDgr_dFl_omega_functor`.
- `compassFundamentalCycle`, `finrank_dFl_compassDigraph_homology`.

## Source correspondence

- `arXiv:2411.04572v1`, Section 5.3 (`prop:dflag_func_failure`, complete digraphs lines 2286–2337,
  `ex:dfl_neq_a_revisit` lines 2339–2347) and Section 6.3 (`sec:instabilities`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory Limits

universe u v

/-! ### Complete digraphs, suspension cycles, vanishing of `H_1`, and derangement conjecture -/

section CompleteDigraph
variable (𝔽 : Type v) [Field 𝔽]

/-- The complete loopless digraph on `V` with directed arcs between all distinct vertex pairs. -/
@[expose] def completeDigraph (V : Type u) : Digraph V where
  Adj x y := x ≠ y

@[simp] lemma completeDigraph_adj {V : Type u} {x y : V} :
    (completeDigraph V).Adj x y ↔ x ≠ y := Iff.rfl

/-- `completeDigraph V` is loopless on any vertex type `V`. -/
theorem isLoopless_completeDigraph (V : Type u) : (completeDigraph V).IsLoopless :=
  fun _ h ↦ h rfl

/-- A path on `V` is a directed clique in `completeDigraph V` iff it is simplicial. -/
@[simp] theorem isDirectedClique_completeDigraph {V : Type u} {k : ℕ} {p : ElementaryPath V k} :
    IsDirectedClique (completeDigraph V) p ↔ p.IsSimplicial :=
  ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, fun _ _ hij hEq ↦ hij.ne (hp hEq)⟩⟩

/-- Every simplicial path on `V` is a directed clique in `completeDigraph V`. -/
theorem mem_dFl_completeDigraph {V : Type u} {k : ℕ} {p : ElementaryPath V k} :
    p ∈ (dFl (completeDigraph V)).simplices k ↔ p.IsSimplicial :=
  isDirectedClique_completeDigraph

/-- On any nonempty vertex type `V`, `completeDigraph V` is weakly connected. -/
noncomputable instance uniqueWCCCompleteDigraph (V : Type u) [Nonempty V] :
    Unique (completeDigraph V).WCC :=
  let v₀ := Classical.arbitrary V
  { default := (completeDigraph V).toWCC v₀
    uniq := fun W ↦ by
      classical
      obtain ⟨v, rfl⟩ := (completeDigraph V).toWCC_surjective W
      exact if hv : v = v₀ then hv ▸ rfl else (completeDigraph V).toWCC_eq_of_adj hv }

/-- On any nonempty vertex type `V`, `finrank_𝔽 H_0(dFl (completeDigraph V)) = 1`. -/
theorem finrank_dFl_completeDigraph_homology_zero {V : Type u} [Nonempty V] :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 (dFl (completeDigraph V)).toPathComplex).homology 0) =
      1 := by
  rw [finrank_dFl_homology_zero 𝔽 (completeDigraph V), Fintype.card_unique]

/-- Fundamental `1`-cycle `(0, 1) + (1, 0)` on `completeDigraph (Fin 2)`. -/
noncomputable def completeDigraphTwoCycle :
    omegaSubmodule 𝔽 (dFl (completeDigraph (Fin 2))).toPathComplex 1 :=
  oscOmegaBasis 𝔽 (dFl (completeDigraph (Fin 2))) 1 ⟨ElementaryPath.pair 0 1, by simp⟩ +
    oscOmegaBasis 𝔽 (dFl (completeDigraph (Fin 2))) 1 ⟨ElementaryPath.pair 1 0, by simp⟩

lemma completeDigraphTwoCycle_mem_ker :
    completeDigraphTwoCycle 𝔽 ∈
      LinearMap.ker (omegaBoundary 𝔽 (dFl (completeDigraph (Fin 2))).toPathComplex 0) := by
  rw [LinearMap.mem_ker, completeDigraphTwoCycle, map_add,
    omegaBoundary_oscOmegaBasis_pair, omegaBoundary_oscOmegaBasis_pair]; abel

/-- Explicit isomorphism `H_1(dFl(completeDigraph (Fin 2))) ≃ₗ[𝔽] 𝔽`. -/
noncomputable def completeDigraphFinTwoHomologyOneEquiv :
    ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin 2))).toPathComplex).homology 1 : Type v)
      ≃ₗ[𝔽] 𝔽 := by
  let K := dFl (completeDigraph (Fin 2))
  have hran : (LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 1)).comap
      (LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 0)).subtype = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨x, _⟩ ⟨y, hy⟩
    have hy0 : y = 0 := Subtype.ext ((Submodule.mem_bot 𝔽).mp
      ((omegaSubmodule_eq_bot_of_card_le 𝔽 K (k := 2) (by simp)) ▸ y.2))
    subst hy0; simp at hy; exact Subtype.ext hy.symm
  let eKer : LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 0) ≃ₗ[𝔽] 𝔽 :=
    { toFun z := z.1.1 (ElementaryPath.pair 0 1), map_add' _ _ := rfl, map_smul' _ _ := rfl,
      invFun a := ⟨a • completeDigraphTwoCycle 𝔽,
        Submodule.smul_mem _ a (completeDigraphTwoCycle_mem_ker 𝔽)⟩,
      left_inv z := by
        rcases z with ⟨c, hc⟩; apply Subtype.ext
        have hrepr : c = c.1 (ElementaryPath.pair 0 1) •
              oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair 0 1, by simp [K]⟩ +
            c.1 (ElementaryPath.pair 1 0) •
              oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair 1 0, by simp [K]⟩ := by
          apply Subtype.ext; ext p; rw [p.eq_pair]; generalize p 0 = a; generalize p 1 = b
          fin_cases a <;> fin_cases b
          · have h0 := (mem_allowedSubmodule_iff 𝔽).mp c.2.1
              (ElementaryPath.pair 0 0) (by simp [K])
            simp [h0]
          · simp
          · simp
          · have h0 := (mem_allowedSubmodule_iff 𝔽).mp c.2.1
              (ElementaryPath.pair 1 1) (by simp [K])
            simp [h0]
        have hbd : omegaBoundary 𝔽 K.toPathComplex 0 c = 0 := hc
        rw [hrepr, map_add, map_smul, map_smul, omegaBoundary_oscOmegaBasis_pair,
          omegaBoundary_oscOmegaBasis_pair] at hbd
        have h1 := congrArg (evalSingleton 𝔽 K 1) hbd
        simp only [map_add, map_smul, map_sub, map_zero, evalSingleton_basis, smul_eq_mul] at h1
        have h1' : c.1 (ElementaryPath.pair 0 1) - c.1 (ElementaryPath.pair 1 0) = 0 := by
          simpa [sub_eq_add_neg] using h1
        have hab : c.1 (ElementaryPath.pair 1 0) = c.1 (ElementaryPath.pair 0 1) :=
          (sub_eq_zero.mp h1').symm
        change c.1 (ElementaryPath.pair 0 1) • completeDigraphTwoCycle 𝔽 = c
        conv_rhs => rw [hrepr, hab]
        rw [completeDigraphTwoCycle, smul_add]
      right_inv a := by simp [completeDigraphTwoCycle] }
  exact (omegaHomologySuccEquiv 𝔽 K.toPathComplex 0).trans <|
    (Submodule.quotEquivOfEqBot _ hran).trans eKer

/-- Degree-`1` directed flag homology of `completeDigraph (Fin 2)` is non-zero. -/
theorem not_isZero_dFl_completeDigraph_finTwo_homology_one :
    ¬ IsZero
      ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin 2))).toPathComplex).homology 1) := by
  intro hz
  have h0 := finrank_eq_zero_of_isZero 𝔽 hz
  rw [(completeDigraphFinTwoHomologyOneEquiv 𝔽).finrank_eq, Module.finrank_self] at h0
  exact one_ne_zero h0

/-- Prepending `Fin.last (n + 1)` to an elementary `k`-path on `Fin (n + 1)`. -/
def prependLast {n k : ℕ} (p : ElementaryPath (Fin (n + 1)) k) :
    ElementaryPath (Fin (n + 2)) (k + 1) :=
  ⟨Fin.cases (Fin.last (n + 1)) fun i ↦ (p i).castSucc⟩

/-- Appending `Fin.last (n + 1)` to an elementary `k`-path on `Fin (n + 1)`. -/
def appendLast {n k : ℕ} (p : ElementaryPath (Fin (n + 1)) k) :
    ElementaryPath (Fin (n + 2)) (k + 1) :=
  ⟨Fin.snoc (fun i ↦ (p i).castSucc) (Fin.last (n + 1))⟩

private lemma isSimplicial_prependLast {n k : ℕ} {p : ElementaryPath (Fin (n + 1)) k}
    (hp : p.IsSimplicial) : (prependLast p).IsSimplicial := by
  intro i j hij; cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact absurd hij.symm (Fin.castSucc_lt_last _).ne
  · exact absurd hij (Fin.castSucc_lt_last _).ne
  · exact congrArg Fin.succ (hp (Fin.castSucc_inj.mp hij))

private lemma isSimplicial_appendLast {n k : ℕ} {p : ElementaryPath (Fin (n + 1)) k}
    (hp : p.IsSimplicial) : (appendLast p).IsSimplicial := by
  intro i j hij; cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rfl
  · simp only [appendLast, ElementaryPath.mk_apply, Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact absurd hij.symm (Fin.castSucc_lt_last _).ne
  · simp only [appendLast, ElementaryPath.mk_apply, Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact absurd hij (Fin.castSucc_lt_last _).ne
  · simp only [appendLast, ElementaryPath.mk_apply, Fin.snoc_castSucc] at hij
    exact congrArg Fin.castSucc (hp (Fin.castSucc_inj.mp hij))

private lemma prependLast_injective {n k : ℕ} :
    Function.Injective (prependLast (n := n) (k := k)) := fun _ _ h ↦
  ElementaryPath.ext fun i ↦ Fin.ext <| congrArg Fin.val <|
    Fin.castSucc_inj.mp (congrArg (fun r ↦ r i.succ) h)

private lemma prependLast_ne_appendLast {n k : ℕ} (p q : ElementaryPath (Fin (n + 1)) k) :
    prependLast p ≠ appendLast q := fun h ↦ by
  have h0 := congrArg (fun r ↦ r 0) h
  have hzero : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
  simp only [prependLast, appendLast, ElementaryPath.mk_apply, hzero, Fin.snoc_castSucc] at h0
  exact (Fin.castSucc_lt_last _).ne h0.symm

private lemma appendLast_deleteVertex_castSucc {n k : ℕ}
    (p : ElementaryPath (Fin (n + 1)) (k + 1)) (i : Fin (k + 2)) :
    (appendLast p).deleteVertex i.castSucc = appendLast (p.deleteVertex i) := by
  ext m; cases m using Fin.lastCases with
  | last =>
    simp [appendLast, Fin.succAbove, Fin.lt_def, not_lt.mpr (Nat.le_of_lt_succ i.isLt)]
  | cast m =>
    simp only [ElementaryPath.deleteVertex_apply, appendLast, ElementaryPath.mk_apply,
      Fin.snoc_castSucc]
    by_cases h : m.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h), Fin.snoc_castSucc]
    · have h' : ¬ m.castSucc.castSucc < i.castSucc :=
        fun hc ↦ h (Fin.castSucc_lt_castSucc_iff.mp hc)
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h),
        Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h'), ← Fin.castSucc_succ, Fin.snoc_castSucc]

private lemma regBoundary_eq_nonRegBoundary_of_mem_osc {V : Type u} (K : OrderedSimplicialComplex V)
    {k : ℕ} {x : ElementaryPath V (k + 1) →₀ 𝔽}
    (hx : x ∈ allowedSubmodule 𝔽 K.toPathComplex (k + 1)) :
    regBoundary 𝔽 V k x = nonRegBoundary 𝔽 V k x := by
  rw [allowedSubmodule_toPathComplex_eq_supported, Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hy hz => simp [map_add, hy, hz]
  | smul _ _ _ hy => simp [map_smul, hy]
  | mem _ hp =>
    rcases hp with ⟨p, hp, rfl⟩
    rw [regBoundary_single_of_mem_simplices 𝔽 K hp, nonRegBoundary_single_one]

private lemma lmapDomain_mem_complete_allowed {n k : ℕ}
    {f : ElementaryPath (Fin (n + 1)) k → ElementaryPath (Fin (n + 2)) (k + 1)}
    (hf : ∀ {p}, p.IsSimplicial → (f p).IsSimplicial) {x : ElementaryPath (Fin (n + 1)) k →₀ 𝔽}
    (hx : x ∈ allowedSubmodule 𝔽 (dFl (completeDigraph (Fin (n + 1)))).toPathComplex k) :
    Finsupp.lmapDomain 𝔽 𝔽 f x ∈
      allowedSubmodule 𝔽 (dFl (completeDigraph (Fin (n + 2)))).toPathComplex (k + 1) := by
  rw [allowedSubmodule_toPathComplex_eq_supported, Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a _ _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy
  | mem _ hp =>
    rcases hp with ⟨p, hp, rfl⟩
    have hmem : f p ∈ (dFl (completeDigraph (Fin (n + 2)))).toPathComplex.paths (k + 1) :=
      mem_dFl_completeDigraph.mpr (hf (mem_dFl_completeDigraph.mp hp))
    simpa using single_mem_allowedSubmodule 𝔽 hmem 1

/-- Suspension operator `Ω_{m+1}(dFl(K_{m+2})) → Ω_{m+2}(dFl(K_{m+3}))` sending `c` to
`c_s + (-1)^{m+3} • c_t`. -/
noncomputable def suspendCompleteChain (m : ℕ)
    (c : omegaSubmodule 𝔽 (dFl (completeDigraph (Fin (m + 2)))).toPathComplex (m + 1)) :
    omegaSubmodule 𝔽 (dFl (completeDigraph (Fin (m + 3)))).toPathComplex (m + 2) :=
  ⟨Finsupp.lmapDomain 𝔽 𝔽 prependLast c.1 +
      (-1 : 𝔽) ^ (m + 3) • Finsupp.lmapDomain 𝔽 𝔽 appendLast c.1, by
    rw [omegaSubmodule_toPathComplex]
    exact Submodule.add_mem _ (lmapDomain_mem_complete_allowed 𝔽 isSimplicial_prependLast c.2.1)
      (Submodule.smul_mem _ _ (lmapDomain_mem_complete_allowed 𝔽 isSimplicial_appendLast c.2.1))⟩

private lemma omegaBoundary_suspendCompleteChain (m : ℕ)
    (c : omegaSubmodule 𝔽 (dFl (completeDigraph (Fin (m + 2)))).toPathComplex (m + 1))
    (hc : omegaBoundary 𝔽 (dFl (completeDigraph (Fin (m + 2)))).toPathComplex m c = 0) :
    omegaBoundary 𝔽 (dFl (completeDigraph (Fin (m + 3)))).toPathComplex (m + 1)
      (suspendCompleteChain 𝔽 m c) = 0 := by
  apply Subtype.ext
  rw [coe_omegaBoundary_apply, Submodule.coe_zero,
    regBoundary_eq_nonRegBoundary_of_mem_osc 𝔽 _ (suspendCompleteChain 𝔽 m c).2.1]
  have hbd0 : nonRegBoundary 𝔽 (Fin (m + 2)) m c.1 = 0 := by
    rw [← regBoundary_eq_nonRegBoundary_of_mem_osc 𝔽 _ c.2.1]; exact congrArg Subtype.val hc
  have hprep_lm : (nonRegBoundary 𝔽 (Fin (m + 3)) (m + 1)).comp
      (Finsupp.lmapDomain 𝔽 𝔽 (prependLast (n := m + 1))) =
      Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map Fin.castSucc) -
        (Finsupp.lmapDomain 𝔽 𝔽 prependLast).comp (nonRegBoundary 𝔽 (Fin (m + 2)) m) := by
    refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, nonRegBoundary_single_one,
      map_sum, map_smul]
    rw [Fin.sum_univ_succ, show (prependLast p).deleteVertex 0 = p.map Fin.castSucc by ext i; rfl]
    have hps : ∀ i : Fin (m + 2),
        (prependLast p).deleteVertex i.succ = prependLast (p.deleteVertex i) := fun i ↦ by
      ext j; cases j using Fin.cases <;> simp [prependLast]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ', neg_one_mul, neg_smul,
      Finset.sum_neg_distrib, hps, sub_eq_add_neg]
  have happ_lm : (nonRegBoundary 𝔽 (Fin (m + 3)) (m + 1)).comp
      (Finsupp.lmapDomain 𝔽 𝔽 (appendLast (n := m + 1))) =
      (Finsupp.lmapDomain 𝔽 𝔽 appendLast).comp (nonRegBoundary 𝔽 (Fin (m + 2)) m) +
        (-1 : 𝔽) ^ (m + 2) • Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map Fin.castSucc) := by
    refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      nonRegBoundary_single_one, map_sum, map_smul]
    rw [Fin.sum_univ_castSucc, show (appendLast p).deleteVertex (Fin.last (m + 2)) =
      p.map Fin.castSucc by ext i; simp [appendLast, Fin.succAbove_last]]
    simp only [Fin.val_castSucc, appendLast_deleteVertex_castSucc, Fin.val_last]
  have hprep := LinearMap.congr_fun hprep_lm c.1; have happ := LinearMap.congr_fun happ_lm c.1
  change nonRegBoundary 𝔽 (Fin (m + 3)) (m + 1)
    (Finsupp.lmapDomain 𝔽 𝔽 prependLast c.1 +
      (-1 : 𝔽) ^ (m + 3) • Finsupp.lmapDomain 𝔽 𝔽 appendLast c.1) = 0
  rw [map_add, map_smul]; dsimp only [LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply] at hprep happ
  rw [hprep, happ, hbd0, map_zero, map_zero, sub_zero, zero_add, smul_smul, ← pow_add,
    show m + 3 + (m + 2) = 2 * (m + 2) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
    one_mul, neg_one_smul, add_neg_cancel]

/-- Inductive suspension cycle in `Ω_{m+1}(dFl(completeDigraph (Fin (m + 2))))`. -/
noncomputable def completeDigraphSuspensionCycle :
    ∀ m : ℕ, omegaSubmodule 𝔽 (dFl (completeDigraph (Fin (m + 2)))).toPathComplex (m + 1)
  | 0 => completeDigraphTwoCycle 𝔽
  | m + 1 => suspendCompleteChain 𝔽 m (completeDigraphSuspensionCycle m)

/-- Every inductive suspension cycle on `completeDigraph (Fin (m + 2))` is non-zero. -/
theorem completeDigraphSuspensionCycle_ne_zero (m : ℕ) :
    completeDigraphSuspensionCycle 𝔽 m ≠ 0 := by
  induction m with
  | zero =>
    intro h
    have h0 := congrArg (fun u : omegaSubmodule 𝔽 _ 1 ↦ u.1 (ElementaryPath.pair 0 1)) h
    simp [completeDigraphSuspensionCycle, completeDigraphTwoCycle] at h0
  | succ m ih =>
    have hc1 : (completeDigraphSuspensionCycle 𝔽 m).1 ≠ 0 := fun h ↦ ih (Subtype.ext h)
    obtain ⟨p, hp⟩ : ∃ p, (completeDigraphSuspensionCycle 𝔽 m).1 p ≠ 0 := by
      by_contra hall; push Not at hall; exact hc1 (Finsupp.ext hall)
    intro hzero
    have heval := congrArg (fun u : omegaSubmodule 𝔽 _ (m + 2) ↦ u.1 (prependLast p)) hzero
    simp only [completeDigraphSuspensionCycle, suspendCompleteChain, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.lmapDomain_apply, Submodule.coe_zero, Finsupp.zero_apply] at heval
    have h1 := Finsupp.mapDomain_apply_of_injective
      (prependLast_injective (n := m + 1) (k := m + 1))
      (completeDigraphSuspensionCycle 𝔽 m).1 p
    have h2 := Finsupp.mapDomain_of_notMem_range (f := appendLast)
      (completeDigraphSuspensionCycle 𝔽 m).1 (prependLast p)
      fun ⟨q, hq⟩ ↦ prependLast_ne_appendLast p q hq.symm
    rw [h1, h2, smul_zero, add_zero] at heval; exact hp heval

/-- Every inductive suspension cycle on `completeDigraph (Fin (m + 2))` is a cycle. -/
theorem omegaBoundary_completeDigraphSuspensionCycle (m : ℕ) :
    omegaBoundary 𝔽 (dFl (completeDigraph (Fin (m + 2)))).toPathComplex m
      (completeDigraphSuspensionCycle 𝔽 m) = 0 := by
  induction m with
  | zero => exact completeDigraphTwoCycle_mem_ker 𝔽
  | succ m ih => exact omegaBoundary_suspendCompleteChain 𝔽 m _ ih

/-- For every `n ≥ 2`, `H_{n-1}(dFl(completeDigraph (Fin n)))` is non-zero. -/
theorem not_isZero_dFl_completeDigraph_top_homology {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsZero ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology
        (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  change ¬ IsZero ((omegaChainComplex 𝔽
    (dFl (completeDigraph (Fin (m + 2)))).toPathComplex).homology (m + 1))
  rw [isZero_omegaHomology_succ_iff]; intro hle
  rcases hle (omegaBoundary_completeDigraphSuspensionCycle 𝔽 m) with ⟨y, hy⟩
  have hy0 : y = 0 := Subtype.ext ((Submodule.mem_bot 𝔽).mp
    ((omegaSubmodule_eq_bot_of_card_le 𝔽
      (dFl (completeDigraph (Fin (m + 2)))) (k := m + 2) (by simp)) ▸ y.2))
  subst hy0; simp at hy; exact completeDigraphSuspensionCycle_ne_zero 𝔽 m hy.symm

/-- For every `n ≥ 3`, `H_1(dFl(completeDigraph (Fin n)))` vanishes. -/
theorem isZero_dFl_completeDigraph_homology_one {n : ℕ} (hn : 3 ≤ n) :
    IsZero ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology 1) := by
  let K := dFl (completeDigraph (Fin n)); rw [isZero_omegaHomology_succ_iff]; intro z hz
  let v₀ : Fin n := ⟨0, by omega⟩; let B := LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 1)
  let edge : ∀ u v : Fin n, u ≠ v → omegaSubmodule 𝔽 K.toPathComplex 1 := fun u v huv ↦
    oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair u v, by simp [K, huv]⟩
  let tri : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → omegaSubmodule 𝔽 K.toPathComplex 2 :=
    fun u v w huv huw hvw ↦
      oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple u v w, by
        rw [mem_dFl_simplices, isDirectedClique_triple_iff]
        exact ⟨huv, huw, hvw, huv, huw, hvw⟩⟩
  have hsingle : ∀ (u₀ : {u : Fin n // u ≠ v₀}) (a : 𝔽),
      (∑ u : {u : Fin n // u ≠ v₀}, (if u = u₀ then a else 0) • edge v₀ u.1 u.2.symm) =
        a • edge v₀ u₀.1 u₀.2.symm := fun u₀ a ↦ by
    rw [Finset.sum_eq_single u₀]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  have hrel_uv : ∀ {u v : Fin n} (hu : u ≠ v₀) (hv : v ≠ v₀) (huv : u ≠ v),
      edge u v huv - (edge v₀ v hv.symm - edge v₀ u hu.symm) ∈ B := fun hu hv huv ↦
    ⟨tri v₀ _ _ hu.symm hv.symm huv, by
      dsimp [tri, edge]; rw [omegaBoundary_oscOmegaBasis_triple]; abel⟩
  have hrel_u0 : ∀ {u : Fin n} (hu : u ≠ v₀), edge u v₀ hu - (-edge v₀ u hu.symm) ∈ B := by
    intro u hu
    let w : Fin n := if u.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hw0 : w ≠ v₀ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [w, v₀] at hv; split_ifs at hv
    have hwu : w ≠ u := fun h ↦ by
      have hv := congrArg Fin.val h
      by_cases h1 : u.1 = 1 <;> simp [w, h1] at hv
      exact h1 hv.symm
    refine ⟨tri w u v₀ hwu hw0 hu + tri w v₀ u hw0 hwu hu.symm, ?_⟩
    dsimp [tri, edge]
    rw [map_add, omegaBoundary_oscOmegaBasis_triple, omegaBoundary_oscOmegaBasis_triple]; abel
  have hred_all : ∀ x : omegaSubmodule 𝔽 K.toPathComplex 1,
      ∃ α : {u : Fin n // u ≠ v₀} → 𝔽,
        x - ∑ u : {u : Fin n // u ≠ v₀}, α u • edge v₀ u.1 u.2.symm ∈ B := fun x ↦ by
    have hx : x ∈ Submodule.span 𝔽 (Set.range (oscOmegaBasis 𝔽 K 1)) := by
      rw [(oscOmegaBasis 𝔽 K 1).span_eq]; trivial
    induction hx using Submodule.span_induction with
    | zero => exact ⟨0, by simp [B.zero_mem]⟩
    | smul c _ _ hy =>
      rcases hy with ⟨α, hα⟩; refine ⟨fun u ↦ c * α u, ?_⟩
      convert B.smul_mem c hα using 1
      rw [smul_sub, Finset.smul_sum]; congr 1; ext u; simp [mul_smul]
    | add _ _ _ _ hy₁ hy₂ =>
      rcases hy₁ with ⟨α₁, hα₁⟩; rcases hy₂ with ⟨α₂, hα₂⟩; refine ⟨fun u ↦ α₁ u + α₂ u, ?_⟩
      convert B.add_mem hα₁ hα₂ using 1; simp only [add_smul, Finset.sum_add_distrib]; abel
    | mem _ hs =>
      rcases hs with ⟨⟨p, hp⟩, rfl⟩
      have hne : p 0 ≠ p 1 := fun h ↦ absurd ((mem_dFl_completeDigraph.mp hp) h) (by decide)
      rw [show oscOmegaBasis 𝔽 K 1 ⟨p, hp⟩ = edge (p 0) (p 1) hne from
        congrArg (oscOmegaBasis 𝔽 K 1) (Subtype.ext p.eq_pair)]
      generalize p 0 = a at hne; generalize p 1 = b at hne
      by_cases h0 : a = v₀
      · subst h0; refine ⟨fun u ↦ if u = ⟨b, hne.symm⟩ then 1 else 0, ?_⟩
        rw [hsingle ⟨b, hne.symm⟩ 1, one_smul, sub_self]; exact B.zero_mem
      · by_cases h1 : b = v₀
        · subst h1; refine ⟨fun u ↦ if u = ⟨a, h0⟩ then -1 else 0, ?_⟩
          rw [hsingle ⟨a, h0⟩ (-1), neg_one_smul]; exact hrel_u0 h0
        · refine ⟨fun u ↦ (if u = ⟨b, h1⟩ then 1 else 0) - (if u = ⟨a, h0⟩ then 1 else 0), ?_⟩
          simp only [sub_smul, Finset.sum_sub_distrib, hsingle, one_smul]; exact hrel_uv h0 h1 hne
  rcases hred_all z with ⟨α, hb⟩
  have hbd_rem := omegaBoundary_rem_eq_zero 𝔽 K.toPathComplex hz hb
  have hα0 : ∀ u : {u : Fin n // u ≠ v₀}, α u = 0 := fun u ↦ by
    have heval := congrArg (evalSingleton 𝔽 K u.1) hbd_rem
    rw [map_zero, map_sum, map_sum, Finset.sum_eq_single u] at heval
    · rw [map_smul, map_smul, omegaBoundary_oscOmegaBasis_pair, map_sub, evalSingleton_basis,
        evalSingleton_basis, ite_eq_left rfl, ite_eq_right u.2.symm, sub_zero, smul_eq_mul,
        mul_one] at heval; exact heval
    · intro b _ hbu
      rw [map_smul, map_smul, omegaBoundary_oscOmegaBasis_pair, map_sub, evalSingleton_basis,
        evalSingleton_basis, ite_eq_right (fun h ↦ hbu (Subtype.ext h)), ite_eq_right u.2.symm,
        sub_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hzB : z ∈ B := by simpa [hα0] using hb
  exact hzB

/-- For every `n ≥ 3`, `finrank_𝔽 H_1(dFl (completeDigraph (Fin n))) = 0`. -/
theorem finrank_dFl_completeDigraph_homology_one {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank 𝔽
      ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology 1) = 0 :=
  finrank_eq_zero_of_isZero 𝔽 (isZero_dFl_completeDigraph_homology_one 𝔽 hn)

/-- Degree-`1` directed flag homology of `completeDigraph (Fin 4)` vanishes. -/
theorem isZero_dFl_completeDigraph_finFour_homology_one :
    IsZero ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin 4))).toPathComplex).homology 1) :=
  isZero_dFl_completeDigraph_homology_one 𝔽 (by omega)

/-- Expected Betti-number formula for `dFl (completeDigraph (Fin n))` (`n > 1`) in terms of
`numDerangements n`. -/
@[expose] def CompleteDigraphFlagHomologyFormula (n k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = n - 1 then numDerangements n else 0

/-- Conjectured Betti numbers of `dFl (completeDigraph (Fin n))` for all `n > 1` and `k : ℕ`. -/
@[expose] def CompleteDigraphFlagHomologyConjecture : Prop :=
  ∀ n : ℕ, 1 < n → ∀ k : ℕ,
    Module.finrank 𝔽
      ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology k) =
      CompleteDigraphFlagHomologyFormula n k

lemma completeDigraphFlagHomologyConjecture_def :
    CompleteDigraphFlagHomologyConjecture 𝔽 =
      (∀ n : ℕ, 1 < n → ∀ k : ℕ,
        Module.finrank 𝔽
          ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology k) =
          CompleteDigraphFlagHomologyFormula n k) := rfl

theorem completeDigraphFlagHomologyConjecture_iff :
    CompleteDigraphFlagHomologyConjecture 𝔽 ↔
      ∀ n : ℕ, 1 < n → ∀ k : ℕ,
        Module.finrank 𝔽
          ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology k) =
          CompleteDigraphFlagHomologyFormula n k := Iff.rfl

/-- Unconditional verification of the complete-digraph Betti formula in degree `k = 0`. -/
theorem finrank_dFl_completeDigraph_eq_formula_zero {n : ℕ} (hn : 1 < n) :
    Module.finrank 𝔽
      ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology 0) =
      CompleteDigraphFlagHomologyFormula n 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [finrank_dFl_completeDigraph_homology_zero, CompleteDigraphFlagHomologyFormula]; simp

/-- Unconditional verification of the complete-digraph Betti formula in degrees `k ≥ n`. -/
theorem finrank_dFl_completeDigraph_eq_formula_of_le {n k : ℕ} (hn : 1 < n) (hk : n ≤ k) :
    Module.finrank 𝔽
      ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology k) =
      CompleteDigraphFlagHomologyFormula n k := by
  rw [finrank_eq_zero_of_isZero 𝔽
      (isZero_osc_homology_of_card_le 𝔽 (dFl (completeDigraph (Fin n))) (by simpa using hk)),
    CompleteDigraphFlagHomologyFormula]; split_ifs <;> omega

/-- Unconditional verification of the complete-digraph Betti formula in degree `k = 1` (`n ≥ 3`). -/
theorem finrank_dFl_completeDigraph_eq_formula_one {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank 𝔽
      ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin n))).toPathComplex).homology 1) =
      CompleteDigraphFlagHomologyFormula n 1 := by
  rw [finrank_dFl_completeDigraph_homology_one 𝔽 hn, CompleteDigraphFlagHomologyFormula]
  split_ifs <;> omega

/-- Unconditional verification of the complete-digraph Betti formula for `n = 2` in all degrees. -/
theorem finrank_dFl_completeDigraph_eq_formula_two (k : ℕ) :
    Module.finrank 𝔽
      ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin 2))).toPathComplex).homology k) =
      CompleteDigraphFlagHomologyFormula 2 k := by
  match k with
  | 0 => exact finrank_dFl_completeDigraph_eq_formula_zero 𝔽 (by omega)
  | 1 => rw [(completeDigraphFinTwoHomologyOneEquiv 𝔽).finrank_eq, Module.finrank_self]; rfl
  | k + 2 => exact finrank_dFl_completeDigraph_eq_formula_of_le 𝔽 (by omega) (by omega)

/-- Unconditional verification of the complete-digraph Betti formula for `n = 3` in all degrees. -/
theorem finrank_dFl_completeDigraph_eq_formula_three (k : ℕ) :
    Module.finrank 𝔽
      ((omegaChainComplex 𝔽 (dFl (completeDigraph (Fin 3))).toPathComplex).homology k) =
      CompleteDigraphFlagHomologyFormula 3 k := by
  let K := dFl (completeDigraph (Fin 3))
  match k with
  | 0 => exact finrank_dFl_completeDigraph_eq_formula_zero 𝔽 (by omega)
  | 1 => exact finrank_dFl_completeDigraph_eq_formula_one 𝔽 (by omega)
  | 2 =>
    have heuler := three_term_osc_euler_finrank 𝔽 K
      (simplices_eq_empty_of_card_le K (k := 3) (by simp))
    have hh0 := finrank_dFl_completeDigraph_homology_zero 𝔽 (V := Fin 3)
    have hh1 := finrank_dFl_completeDigraph_homology_one 𝔽 (n := 3) (by omega)
    let : DecidableRel (completeDigraph (Fin 3)).Adj :=
      fun _ _ ↦ inferInstanceAs (Decidable (_ ≠ _))
    have hc0 : Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 0) = 3 := by
      rw [(oscOmegaEquiv 𝔽 K 0).finrank_eq, Module.finrank_finsupp_self]; decide
    have hc1 : Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 1) = 6 := by
      rw [(oscOmegaEquiv 𝔽 K 1).finrank_eq, Module.finrank_finsupp_self]; decide
    have hc2 : Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 2) = 6 := by
      rw [(oscOmegaEquiv 𝔽 K 2).finrank_eq, Module.finrank_finsupp_self]; decide
    change _ + _ + _ = _ + _ + _ at heuler; rw [hh0, hh1, hc0, hc1, hc2] at heuler
    change Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 2) = 2; omega
  | k + 3 => exact finrank_dFl_completeDigraph_eq_formula_of_le 𝔽 (by omega) (by omega)

end CompleteDigraph

/-! ### Coned reciprocal edge and failure of `WkDgr → Ch` functoriality -/

section FunctorialityFailure
variable (𝔽 : Type v) [Field 𝔽]

/-- Boolean adjacency predicate of the 3-node coned reciprocal digraph (`0 → 1`, `0 → 2`,
`1 ↔ 2`). -/
@[expose] def conedReciprocalAdjBool : Fin 3 → Fin 3 → Bool
  | 0, 1 | 0, 2 | 1, 2 | 2, 1 => true
  | _, _ => false

/-- Three-vertex simple digraph with reciprocal edge `1 ↔ 2` coned from `0`. -/
@[expose] def conedReciprocalDigraph : Digraph (Fin 3) where
  Adj x y := conedReciprocalAdjBool x y = true

/-- Decidability of adjacency in `conedReciprocalDigraph`. -/
instance instDecidableRelConedReciprocalAdj : DecidableRel conedReciprocalDigraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (conedReciprocalAdjBool x y = true))

/-- `conedReciprocalDigraph` is loopless. -/
theorem isLoopless_conedReciprocalDigraph : conedReciprocalDigraph.IsLoopless := by
  intro x; fin_cases x <;> decide

/-- Degree-`1` directed flag homology of `conedReciprocalDigraph` vanishes. -/
theorem isZero_dFl_conedReciprocalDigraph_homology_one :
    IsZero ((omegaChainComplex 𝔽 (dFl conedReciprocalDigraph).toPathComplex).homology 1) := by
  let K := dFl conedReciprocalDigraph; rw [isZero_omegaHomology_succ_iff]; intro z hz
  let B := LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 1)
  let e01 := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair 0 1, by decide⟩
  let e02 := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair 0 2, by decide⟩
  let e12 := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair 1 2, by decide⟩
  let e21 := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair 2 1, by decide⟩
  let t012 := oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple 0 1 2, by decide⟩
  let t021 := oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple 0 2 1, by decide⟩
  have h12 : e12 - (e02 - e01) ∈ B :=
    ⟨t012, by dsimp [t012, e12, e02, e01]; rw [omegaBoundary_oscOmegaBasis_triple]; abel⟩
  have h21 : e21 - (e01 - e02) ∈ B := by
    have hsum : e12 + e21 ∈ B := ⟨t012 + t021, by
      dsimp [t012, t021, e12, e21]
      rw [map_add, omegaBoundary_oscOmegaBasis_triple, omegaBoundary_oscOmegaBasis_triple]; abel⟩
    convert B.sub_mem hsum h12 using 1; abel
  let c01 := z.1 (ElementaryPath.pair 0 1); let c02 := z.1 (ElementaryPath.pair 0 2)
  let c12 := z.1 (ElementaryPath.pair 1 2); let c21 := z.1 (ElementaryPath.pair 2 1)
  have hz0 : ∀ a b : Fin 3, ElementaryPath.pair a b ∉ K.simplices 1 →
      z.1 (ElementaryPath.pair a b) = 0 := fun _ _ h ↦ (mem_allowedSubmodule_iff 𝔽).mp z.2.1 _ h
  have hz_exp : z = c01 • e01 + c02 • e02 + c12 • e12 + c21 • e21 := by
    apply Subtype.ext; ext p; rw [p.eq_pair]; generalize p 0 = a; generalize p 1 = b
    fin_cases a <;> fin_cases b
    · have h0 := hz0 0 0 (by decide); simp [e01, e02, e12, e21, h0]
    · simp [c01, e01, e02, e12, e21]
    · simp [c02, e01, e02, e12, e21]
    · have h0 := hz0 1 0 (by decide); simp [e01, e02, e12, e21, h0]
    · have h0 := hz0 1 1 (by decide); simp [e01, e02, e12, e21, h0]
    · simp [c12, e01, e02, e12, e21]
    · have h0 := hz0 2 0 (by decide); simp [e01, e02, e12, e21, h0]
    · simp [c21, e01, e02, e12, e21]
    · have h0 := hz0 2 2 (by decide); simp [e01, e02, e12, e21, h0]
  let α := c01 - c12 + c21; let β := c02 + c12 - c21
  have hdiff : z - (α • e01 + β • e02) ∈ B := by
    convert B.add_mem (B.smul_mem c12 h12) (B.smul_mem c21 h21) using 1
    rw [hz_exp]; dsimp only [α, β]; simp only [smul_sub, add_smul, sub_smul]; abel
  have hbd_rem := omegaBoundary_rem_eq_zero 𝔽 K.toPathComplex hz hdiff
  rw [map_add, map_smul, map_smul, omegaBoundary_oscOmegaBasis_pair,
    omegaBoundary_oscOmegaBasis_pair] at hbd_rem
  have hα : α = 0 := by
    have h1 := congrArg (evalSingleton 𝔽 K 1) hbd_rem
    simp only [map_add, map_smul, map_sub, map_zero, evalSingleton_basis, smul_eq_mul] at h1
    simpa using h1
  have hβ : β = 0 := by
    have h2 := congrArg (evalSingleton 𝔽 K 2) hbd_rem
    simp only [map_add, map_smul, map_sub, map_zero, evalSingleton_basis, smul_eq_mul] at h2
    simpa using h2
  have hzB : z ∈ B := by simpa [hα, hβ] using hdiff
  exact hzB

/-- Universe-lifted copy of a `Type`-indexed digraph into `Type u`. -/
def uliftDigraph {V : Type} (G : Digraph V) : Digraph (ULift.{u} V) where
  Adj x y := G.Adj x.down y.down

private lemma isZero_omegaHomology_succ_ulift {V : Type} (G : Digraph V) (m : ℕ) :
    IsZero ((omegaChainComplex 𝔽 (dFl (uliftDigraph.{u} G)).toPathComplex).homology (m + 1)) ↔
      IsZero ((omegaChainComplex 𝔽 (dFl G).toPathComplex).homology (m + 1)) := by
  rw [isZero_omegaHomology_succ_iff, isZero_omegaHomology_succ_iff]
  have hP0 : IsStrongSimplicialMorphism (dFl G) (dFl (uliftDigraph.{u} G)) ULift.up :=
    fun _ _ hp ↦ ⟨fun _ _ hij ↦ hp.1 (congrArg ULift.down hij), fun _ _ hij ↦ hp.2 hij⟩
  have hQ0 : IsStrongSimplicialMorphism (dFl (uliftDigraph.{u} G)) (dFl G) ULift.down :=
    fun _ _ hp ↦ ⟨fun _ _ hij ↦ hp.1 (ULift.ext hij), fun _ _ hij ↦ hp.2 hij⟩
  have hP := (isStrongSimplicialMorphism_iff_isStrongPathMorphism.mp hP0).isWeakPathMorphism
  have hQ := (isStrongSimplicialMorphism_iff_isStrongPathMorphism.mp hQ0).isWeakPathMorphism
  have hQP : ∀ k, (omegaComponentMap 𝔽 hQ k).comp (omegaComponentMap 𝔽 hP k) = LinearMap.id :=
    fun k ↦ (omegaComponentMap_comp 𝔽 hQ hP k).trans
      (omegaComponentMap_id 𝔽 (dFl G).isRegular_toPathComplex k)
  have hPQ : ∀ k, (omegaComponentMap 𝔽 hP k).comp (omegaComponentMap 𝔽 hQ k) = LinearMap.id :=
    fun k ↦ (omegaComponentMap_comp 𝔽 hP hQ k).trans
      (omegaComponentMap_id 𝔽 (dFl (uliftDigraph.{u} G)).isRegular_toPathComplex k)
  constructor <;> intro hle z hz
  · have hz' : omegaComponentMap 𝔽 hP (m + 1) z ∈
        LinearMap.ker (omegaBoundary 𝔽 (dFl (uliftDigraph.{u} G)).toPathComplex m) := by
      have hc := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hP m) z
      rw [LinearMap.mem_ker]; dsimp at hc; rw [hc, LinearMap.mem_ker.mp hz, map_zero]
    rcases hle hz' with ⟨y, hy⟩; refine ⟨omegaComponentMap 𝔽 hQ (m + 2) y, ?_⟩
    have hc := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hQ (m + 1)) y
    dsimp at hc; rw [hc, hy]; exact LinearMap.congr_fun (hQP (m + 1)) z
  · have hz' : omegaComponentMap 𝔽 hQ (m + 1) z ∈
        LinearMap.ker (omegaBoundary 𝔽 (dFl G).toPathComplex m) := by
      have hc := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hQ m) z
      rw [LinearMap.mem_ker]; dsimp at hc; rw [hc, LinearMap.mem_ker.mp hz, map_zero]
    rcases hle hz' with ⟨y, hy⟩; refine ⟨omegaComponentMap 𝔽 hP (m + 2) y, ?_⟩
    have hc := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hP (m + 1)) y
    dsimp at hc; rw [hc, hy]; exact LinearMap.congr_fun (hPQ (m + 1)) z

/-- No functor `WkDgr ⥤ ChainComplex (ModuleCat 𝔽) ℕ` can agree on objects up to isomorphism with
`X ↦ Ω(dFl(X))`. -/
theorem not_exists_wkDgr_dFl_omega_functor_iso :
    ¬ ∃ F : WkDgr.{u} ⥤ ChainComplex (ModuleCat.{max u v} 𝔽) ℕ,
      ∀ X : WkDgr.{u},
        Nonempty (F.obj X ≅ omegaChainComplex 𝔽 (dFl X.digraph).toPathComplex) := by
  rintro ⟨F, hF⟩
  let XG : WkDgr.{u} := ⟨ULift.{u} (Fin 2), uliftDigraph.{u} (completeDigraph (Fin 2)),
    fun x h ↦ isLoopless_completeDigraph (Fin 2) x.down h⟩
  let XH : WkDgr.{u} := ⟨ULift.{u} (Fin 3), uliftDigraph.{u} conedReciprocalDigraph,
    fun x h ↦ isLoopless_conedReciprocalDigraph x.down h⟩
  have hf : IsWeakDigraphMap XG.digraph XH.digraph (ULift.map ![1, 2]) := by
    rintro ⟨x⟩ ⟨y⟩ hxy; fin_cases x <;> fin_cases y <;>
      simp [XG, XH, uliftDigraph, conedReciprocalDigraph, conedReciprocalAdjBool] at hxy ⊢
  have hg : IsWeakDigraphMap XH.digraph XG.digraph (ULift.map ![0, 0, 1]) := by
    rintro ⟨x⟩ ⟨y⟩ hxy; fin_cases x <;> fin_cases y <;>
      simp [XG, XH, uliftDigraph, conedReciprocalDigraph, conedReciprocalAdjBool] at hxy ⊢
  let fHom : XG ⟶ XH := ⟨ULift.map ![1, 2], hf⟩; let gHom : XH ⟶ XG := ⟨ULift.map ![0, 0, 1], hg⟩
  have hcomp : fHom ≫ gHom = 𝟙 XG := WkDgr.Hom.ext (funext fun ⟨x⟩ ↦ by fin_cases x <;> rfl)
  let H₁ := F ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) 1
  obtain ⟨eG⟩ := hF XG; obtain ⟨eH⟩ := hF XH
  have hzH : IsZero (H₁.obj XH) :=
    IsZero.of_iso ((isZero_omegaHomology_succ_ulift.{u} 𝔽 conedReciprocalDigraph 0).mpr
      (isZero_dFl_conedReciprocalDigraph_homology_one 𝔽)) (HomologicalComplex.homologyMapIso eH 1)
  have hid0 : 𝟙 (H₁.obj XG) = 0 := by
    rw [← H₁.map_id, ← hcomp, H₁.map_comp, hzH.eq_of_tgt (H₁.map fHom) 0, zero_comp]
  have hzG : IsZero ((omegaChainComplex 𝔽 (dFl XG.digraph).toPathComplex).homology 1) :=
    IsZero.of_iso ((IsZero.iff_id_eq_zero _).mpr hid0)
      (HomologicalComplex.homologyMapIso eG 1).symm
  exact not_isZero_dFl_completeDigraph_finTwo_homology_one 𝔽
    ((isZero_omegaHomology_succ_ulift.{u} 𝔽 (completeDigraph (Fin 2)) 0).mp hzG)

/-- The object assignment `X ↦ Ω(dFl(X))` cannot be extended to a functor
`WkDgr ⥤ ChainComplex (ModuleCat 𝔽) ℕ`. -/
theorem not_exists_wkDgr_dFl_omega_functor :
    ¬ ∃ F : WkDgr.{u} ⥤ ChainComplex (ModuleCat.{max u v} 𝔽) ℕ,
      ∀ X : WkDgr.{u}, F.obj X = omegaChainComplex 𝔽 (dFl X.digraph).toPathComplex :=
  fun ⟨F, hF⟩ ↦ not_exists_wkDgr_dFl_omega_functor_iso.{u, v} 𝔽 ⟨F, fun X ↦ ⟨eqToIso (hF X)⟩⟩

end FunctorialityFailure

/-! ### Compass digraph directed flag homology (`H_*(S^2)`) -/

section CompassHomology
variable (𝔽 : Type v) [Field 𝔽]

/-- No directed cliques of length `k ≥ 3` exist in `compassDigraph`. -/
theorem dFl_compassDigraph_simplices_eq_empty_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (dFl compassDigraph).simplices k = ∅ := by
  ext p; simp only [Set.mem_empty_iff_false, iff_false]; intro hp
  let q : Fin 4 → CompassVertex := fun i ↦ p ⟨i.1, by omega⟩
  have hq_surj : Function.Surjective q := (Fintype.bijective_iff_injective_and_card q).mpr
    ⟨fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val (hp.1 hij)), rfl⟩ |>.2
  obtain ⟨i, hi⟩ := hq_surj .N; obtain ⟨j, hj⟩ := hq_surj .S
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hadj : compassDigraph.Adj (q i) (q j) :=
      hp.2 (show (⟨i.1, by omega⟩ : Fin (k + 1)) < ⟨j.1, by omega⟩ from hlt)
    rw [hi, hj] at hadj; exact absurd hadj (by decide)
  · rw [hi] at hj; cases hj
  · have hadj : compassDigraph.Adj (q j) (q i) :=
      hp.2 (show (⟨j.1, by omega⟩ : Fin (k + 1)) < ⟨i.1, by omega⟩ from hgt)
    rw [hi, hj] at hadj; exact absurd hadj (by decide)

/-- Directed flag homology of `compassDigraph` vanishes in degrees `k ≥ 3`. -/
theorem isZero_dFl_compassDigraph_homology_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    IsZero ((omegaChainComplex 𝔽 (dFl compassDigraph).toPathComplex).homology k) :=
  isZero_osc_homology_of_simplices_empty 𝔽 (dFl compassDigraph)
    (dFl_compassDigraph_simplices_eq_empty_of_three_le hk)

/-- `compassDigraph` is weakly connected. -/
noncomputable instance uniqueWCCCompassDigraph : Unique compassDigraph.WCC where
  default := compassDigraph.toWCC .E
  uniq W := by
    obtain ⟨v, rfl⟩ := compassDigraph.toWCC_surjective W
    cases v <;> first | rfl | exact compassDigraph.toWCC_eq_of_adj (by decide)

/-- Degree-`1` directed flag homology of `compassDigraph` vanishes. -/
theorem isZero_dFl_compassDigraph_homology_one :
    IsZero ((omegaChainComplex 𝔽 (dFl compassDigraph).toPathComplex).homology 1) := by
  let K := dFl compassDigraph; rw [isZero_omegaHomology_succ_iff]; intro z hz
  let B := LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 1)
  let eEW := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair .E .W, by decide⟩
  let eWE := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair .W .E, by decide⟩
  let eNW := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair .N .W, by decide⟩
  let eNE := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair .N .E, by decide⟩
  let eSW := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair .S .W, by decide⟩
  let eSE := oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair .S .E, by decide⟩
  let tNEW := oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple .N .E .W, by decide⟩
  let tNWE := oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple .N .W .E, by decide⟩
  let tSEW := oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple .S .E .W, by decide⟩
  have hWE : eWE - (-eEW) ∈ B := ⟨tNEW + tNWE, by
    dsimp [tNEW, tNWE, eEW, eWE]
    rw [map_add, omegaBoundary_oscOmegaBasis_triple, omegaBoundary_oscOmegaBasis_triple]; abel⟩
  have hNE : eNE - (eNW - eEW) ∈ B :=
    ⟨tNEW, by dsimp [tNEW, eNE, eNW, eEW]; rw [omegaBoundary_oscOmegaBasis_triple]; abel⟩
  have hSE : eSE - (eSW - eEW) ∈ B :=
    ⟨tSEW, by dsimp [tSEW, eSE, eSW, eEW]; rw [omegaBoundary_oscOmegaBasis_triple]; abel⟩
  let cEW := z.1 (ElementaryPath.pair .E .W); let cWE := z.1 (ElementaryPath.pair .W .E)
  let cNW := z.1 (ElementaryPath.pair .N .W); let cNE := z.1 (ElementaryPath.pair .N .E)
  let cSW := z.1 (ElementaryPath.pair .S .W); let cSE := z.1 (ElementaryPath.pair .S .E)
  have hz0 : ∀ a b : CompassVertex, ElementaryPath.pair a b ∉ K.simplices 1 →
      z.1 (ElementaryPath.pair a b) = 0 := fun _ _ h ↦ (mem_allowedSubmodule_iff 𝔽).mp z.2.1 _ h
  have hz_exp : z = cEW • eEW + cWE • eWE + cNW • eNW + cNE • eNE + cSW • eSW + cSE • eSE := by
    apply Subtype.ext; ext p; rw [p.eq_pair]; generalize p 0 = a; generalize p 1 = b
    cases a <;> cases b
    · have h0 := hz0 .N .N (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · have h0 := hz0 .N .S (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · simp [cNE, eEW, eWE, eNW, eNE, eSW, eSE]
    · simp [cNW, eEW, eWE, eNW, eNE, eSW, eSE]
    · have h0 := hz0 .S .N (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · have h0 := hz0 .S .S (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · simp [cSE, eEW, eWE, eNW, eNE, eSW, eSE]
    · simp [cSW, eEW, eWE, eNW, eNE, eSW, eSE]
    · have h0 := hz0 .E .N (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · have h0 := hz0 .E .S (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · have h0 := hz0 .E .E (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · simp [cEW, eEW, eWE, eNW, eNE, eSW, eSE]
    · have h0 := hz0 .W .N (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · have h0 := hz0 .W .S (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
    · simp [cWE, eEW, eWE, eNW, eNE, eSW, eSE]
    · have h0 := hz0 .W .W (by decide); simp [eEW, eWE, eNW, eNE, eSW, eSE, h0]
  let α := cNW + cNE; let β := cSW + cSE; let γ := cEW - cWE - cNE - cSE
  have hdiff : z - (α • eNW + β • eSW + γ • eEW) ∈ B := by
    convert B.add_mem (B.add_mem (B.smul_mem cWE hWE) (B.smul_mem cNE hNE))
      (B.smul_mem cSE hSE) using 1
    rw [hz_exp]; dsimp only [α, β, γ]; simp only [smul_neg, smul_sub, add_smul, sub_smul]; abel
  have hbd_rem := omegaBoundary_rem_eq_zero 𝔽 K.toPathComplex hz hdiff
  rw [map_add, map_add, map_smul, map_smul, map_smul, omegaBoundary_oscOmegaBasis_pair,
    omegaBoundary_oscOmegaBasis_pair, omegaBoundary_oscOmegaBasis_pair] at hbd_rem
  have hα : α = 0 := by
    have hN := congrArg (evalSingleton 𝔽 K .N) hbd_rem
    simp only [map_add, map_smul, map_sub, map_zero, evalSingleton_basis, smul_eq_mul] at hN
    simpa using hN
  have hβ : β = 0 := by
    have hS := congrArg (evalSingleton 𝔽 K .S) hbd_rem
    simp only [map_add, map_smul, map_sub, map_zero, evalSingleton_basis, smul_eq_mul] at hS
    simpa using hS
  have hγ : γ = 0 := by
    have hE := congrArg (evalSingleton 𝔽 K .E) hbd_rem
    simp only [map_add, map_smul, map_sub, map_zero, evalSingleton_basis, smul_eq_mul] at hE
    simpa using hE
  have hzB : z ∈ B := by simpa [hα, hβ, hγ] using hdiff
  exact hzB

/-- Non-zero fundamental `2`-cycle `(NEW + NWE) - (SEW + SWE)` of `dFl compassDigraph`. -/
noncomputable def compassFundamentalCycle :
    omegaSubmodule 𝔽 (dFl compassDigraph).toPathComplex 2 :=
  let K := dFl compassDigraph
  (oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple .N .E .W, by decide⟩ +
      oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple .N .W .E, by decide⟩) -
    (oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple .S .E .W, by decide⟩ +
      oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple .S .W .E, by decide⟩)

/-- `compassFundamentalCycle` is non-zero in `Ω_2(dFl compassDigraph)`. -/
theorem compassFundamentalCycle_ne_zero : compassFundamentalCycle 𝔽 ≠ 0 := by
  intro h
  have h0 := congrArg (fun w : omegaSubmodule 𝔽 _ 2 ↦ w.1 (ElementaryPath.triple .N .E .W)) h
  have h1 : ElementaryPath.triple CompassVertex.N .W .E ≠ ElementaryPath.triple .N .E .W := by
    decide
  have h2 : ElementaryPath.triple CompassVertex.S .E .W ≠ ElementaryPath.triple .N .E .W := by
    decide
  have h3 : ElementaryPath.triple CompassVertex.S .W .E ≠ ElementaryPath.triple .N .E .W := by
    decide
  simp [compassFundamentalCycle, h1, h2, h3] at h0

/-- `compassFundamentalCycle` is a `2`-cycle (`∂_2 = 0`). -/
theorem omegaBoundary_compassFundamentalCycle :
    omegaBoundary 𝔽 (dFl compassDigraph).toPathComplex 1 (compassFundamentalCycle 𝔽) = 0 := by
  simp only [compassFundamentalCycle, map_sub, map_add, omegaBoundary_oscOmegaBasis_triple]; abel

/-- The Betti numbers of `dFl compassDigraph` agree with those of the `2`-sphere `S^2`. -/
theorem finrank_dFl_compassDigraph_homology (k : ℕ) :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 (dFl compassDigraph).toPathComplex).homology k) =
      if k = 0 ∨ k = 2 then 1 else 0 := by
  let K := dFl compassDigraph
  match k with
  | 0 => rw [finrank_dFl_homology_zero 𝔽 compassDigraph, Fintype.card_unique]; simp
  | 1 => rw [finrank_eq_zero_of_isZero 𝔽 (isZero_dFl_compassDigraph_homology_one 𝔽)]; simp
  | 2 =>
    have heuler := three_term_osc_euler_finrank 𝔽 K
      (dFl_compassDigraph_simplices_eq_empty_of_three_le (by omega))
    have hh0 : Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 0) = 1 := by
      rw [finrank_dFl_homology_zero 𝔽 compassDigraph, Fintype.card_unique]
    have hh1 := finrank_eq_zero_of_isZero 𝔽 (isZero_dFl_compassDigraph_homology_one 𝔽)
    have hc0 : Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 0) = 4 := by
      rw [(oscOmegaEquiv 𝔽 K 0).finrank_eq, Module.finrank_finsupp_self]; decide
    have hc1 : Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 1) = 6 := by
      rw [(oscOmegaEquiv 𝔽 K 1).finrank_eq, Module.finrank_finsupp_self]; decide
    have hc2 : Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 2) = 4 := by
      rw [(oscOmegaEquiv 𝔽 K 2).finrank_eq, Module.finrank_finsupp_self]; decide
    rw [hh0, hh1, hc0, hc1, hc2] at heuler
    change Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 2) = _; simp; omega
  | k + 3 =>
    rw [finrank_eq_zero_of_isZero 𝔽
      (isZero_dFl_compassDigraph_homology_of_three_le 𝔽 (by omega))]; simp

end CompassHomology

end Papers.arxiv_2411_04572
