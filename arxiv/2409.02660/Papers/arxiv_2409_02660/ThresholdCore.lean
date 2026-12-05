module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.AutomatonBridge
public import Papers.arxiv_2409_02660.Sharpness
public import Papers.arxiv_2409_02660.PearlThreshold
public import Papers.arxiv_2409_02660.TreeComparison

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Critical Thresholds, Quantile Convergence, and Nonreactive Strategy Bound

Formalizes the threshold-existence, quantile-convergence, nonreactive-strategy, and comparison
results from Sections 1.1, 2.7, and 2.8 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`):

1. **Nonreactive Alice strategy and subcritical bound** (`nonreactiveAliceStrategy`,
   `exists_aliceWinningStrategy_of_all_false_fiber`, `probAb_le_nonreactive`,
   `probAb_tendsto_zero_of_lt_half`, `minmax.tex` L407): partitioning $\partial G_{2n}(\mathbb{T}
   \ltimes \mathbb{N}^2)$ into $2^n$ fibers of size $n + 1$ yields $P^{\rm Ab}_n(p) \le
   (1 - (1 - p)^{n + 1})^{2^n} \to 0$ for every $p < 1 / 2$.
2. **Critical threshold $p^{\rm Ab}_{\rm c}$ and sharp transition for ${\rm Ab}_n(p)$**
   (`critAb`, `probAbInv_tendsto_critAb`, `probAb_tendsto_zero_iff`, `probAb_tendsto_one_of_gt`,
   `half_le_critAb`, `critAb_le_of_tendsto_one`, `minmax.tex` L1460–1495): monotonicity of
   $(P^{\rm Ab}_n)^{-1}(1/4)$, quantile convergence $(P^{\rm Ab}_n)^{-1}(q) \to p^{\rm Ab}_{\rm c}$
   for $q \in (0, 1)$, equivalence $P^{\rm Ab}_n(p) \to 0 \iff p < p^{\rm Ab}_{\rm c}$ via openness
   of $\mathcal{D}_0$, and $1/2 \le p^{\rm Ab}_{\rm c}$.
3. **Critical threshold $p^{\rm aB}_{\rm c}$ and sharp transition for ${\rm aB}_n(p)$**
   (`critaB`, `probaBInv_tendsto_critaB`, `probaB_tendsto_zero_of_lt`, `probaB_tendsto_one_iff`,
   `critaB_le_pearlCrit`, `le_critaB_of_tendsto_zero`, `minmax.tex` L1497–1509): antitonicity of
   $(P^{\rm aB}_n)^{-1}(3/4)$, quantile convergence $(P^{\rm aB}_n)^{-1}(q) \to p^{\rm aB}_{\rm c}$
   for $q \in (0, 1)$, equivalence $P^{\rm aB}_n(p) \to 1 \iff p > p^{\rm aB}_{\rm c}$ via openness
   of $\widehat{\mathcal{D}}_0$, and $p^{\rm aB}_{\rm c} \le p^{\rm AB}_{\rm c}$.
4. **Counterexamples to typographical slips in the proof of Proposition `P:domain`**
   (`exists_not_mem_closure_domainZero_in_all_measures`,
   `exists_not_mem_closure_domainHatZero_in_all_measures`,
   `exists_colMapF_iterate_mixZero_ne_typo`, `minmax.tex` L1449–1451).

## Main declarations

- `Papers.arxiv_2409_02660.nonreactiveAliceStrategy`,
  `Papers.arxiv_2409_02660.exists_aliceWinningStrategy_of_all_false_fiber`,
  `Papers.arxiv_2409_02660.probAb_le_nonreactive`,
  `Papers.arxiv_2409_02660.probAb_tendsto_zero_of_lt_half`
- `Papers.arxiv_2409_02660.critAb`, `Papers.arxiv_2409_02660.probAbInv_tendsto_critAb`,
  `Papers.arxiv_2409_02660.probAb_tendsto_zero_iff`,
  `Papers.arxiv_2409_02660.probAb_tendsto_one_of_gt`,
  `Papers.arxiv_2409_02660.half_le_critAb`,
  `Papers.arxiv_2409_02660.critAb_le_of_tendsto_one`
- `Papers.arxiv_2409_02660.critaB`, `Papers.arxiv_2409_02660.probaBInv_tendsto_critaB`,
  `Papers.arxiv_2409_02660.probaB_tendsto_zero_of_lt`,
  `Papers.arxiv_2409_02660.probaB_tendsto_one_iff`,
  `Papers.arxiv_2409_02660.critaB_le_pearlCrit`,
  `Papers.arxiv_2409_02660.le_critaB_of_tendsto_zero`
- `Papers.arxiv_2409_02660.exists_not_mem_closure_domainZero_in_all_measures`,
  `Papers.arxiv_2409_02660.exists_not_mem_closure_domainHatZero_in_all_measures`,
  `Papers.arxiv_2409_02660.exists_colMapF_iterate_mixZero_ne_typo`

## Source correspondence

- `minmax.tex` §§1.1, 2.7, 2.8 (Theorem `T:threshold`, Proposition
  `P:bounds`, L376–408, L1449–1509).

## Formalization Notes

- Two typographical slips in the proof of Proposition `P:domain` (`minmax.tex` L1449–1451,
  `arXiv:2409.02660v1`) are witnessed on genuine stationary/non-stationary probability measures:
  `exists_not_mem_closure_domainZero_in_all_measures` /
  `exists_not_mem_closure_domainHatZero_in_all_measures` witness that $\delta_{(1,0,0,\dots)} \in
  \mathcal{M} \setminus \mathcal{S}$ does not lie in $\overline{\mathcal{D}_0}$ or
  $\overline{\widehat{\mathcal{D}}_0}$ (so density holds in $\mathcal{S}$, as stated in Proposition
  `P:domain`, rather than $\mathcal{M}$), and `exists_colMapF_iterate_mixZero_ne_typo` witnesses at
  $n = 2$, $r = 1/2$, $\mu = \delta_{\underline{1}} \in \mathcal{S}$ that $\mathcal{F}^n(r \mu +
  (1 - r) \pi_0)$ has density $1/16 \ne 1/8$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ### Nonreactive Alice Strategy and Subcritical Bound ($p < 1/2$) -/

section NonreactiveStrategy

/-- At an Alice interior state of $G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$, Alice and Bob have
made equally many moves and strictly fewer than $n$ moves each. -/
lemma gameAb_alice_word_eq_and_lt {n : ℕ} {v : treeGrid.LeDepth (2 * n)}
    (hvInt : v ∈ (gameAb n).interior) (ht : (gameAb n).turn v = .alice) :
    v.1.1.1.length = v.1.1.2.1 + v.1.1.2.2 ∧ v.1.1.1.length < n := by
  have hNotBd : v ∉ (gameAb n).boundary :=
    ((gameAb n).not_mem_boundary_iff_mem_interior).mpr hvInt
  rw [gameAb_def, treeGrid.mem_boundary_truncateGraph_iff] at hNotBd
  have hDepthLt : treeGrid.depth v.1 < 2 * n := lt_of_le_of_ne v.2 hNotBd
  rw [gameAb_def, DecisionGraph.truncateGraph_turn] at ht
  have hEven : treeGrid.depth v.1 % 2 = 0 := by
    split_ifs at ht with hE
    exact hE
  rw [treeGrid_depth] at hDepthLt hEven
  have hRel := v.1.2
  simp only [binTreeGraph_depth, gridGraph_depth] at hRel
  rcases hRel with hEq | hSucc
  · exact ⟨hEq, by omega⟩
  · omega

/-- Alice's nonreactive strategy on $G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$ that deterministically
follows the predetermined word $a \in \partial_n \mathbb{T}$ regardless of Bob's moves
(`minmax.tex` L407). -/
def nonreactiveAliceStrategy (n : ℕ) (a : binTreeGraph.Layer n) : (gameAb n).AliceStrategy :=
  fun v ↦
    let h := gameAb_alice_word_eq_and_lt v.2.1 v.2.2
    have hLenA : a.1.length = n := a.2
    have hk : v.1.1.1.1.length < a.1.length := by have := h.2; omega
    let c : Fin 2 := a.1[v.1.1.1.1.length]'hk
    let p' : DecisionGraph.LtimesVert binTreeGraph gridGraph :=
      ⟨(v.1.1.1.1 ++ [c], v.1.1.1.2), Or.inr (by simp [h.1])⟩
    have hDepthLe : treeGrid.depth p' ≤ 2 * n := by
      rw [treeGrid_depth]
      dsimp only [p']
      simp only [List.length_append, List.length_singleton]
      have := h.1
      have := h.2
      omega
    let u : treeGrid.LeDepth (2 * n) := v.1
    let u' : treeGrid.LeDepth (2 * n) := ⟨p', hDepthLe⟩
    ⟨u', by
      change (treeGrid.truncateGraph (2 * n)).graph.Adj u u'
      rw [DecisionGraph.truncateGraph_adj]
      change (DecisionGraph.ltimes binTreeGraph gridGraph).graph.Adj u.1 u'.1
      rw [DecisionGraph.ltimes_adj]
      exact Or.inl ⟨by simp [u, h.1], ⟨c, rfl⟩, rfl⟩⟩

private lemma outcomeFrom_nonreactiveAliceStrategy_fst (n : ℕ) (a : binTreeGraph.Layer n)
    (σ₂ : (gameAb n).BobStrategy) (v : treeGrid.LeDepth (2 * n))
    (hPref : v.1.1.1 = a.1.take v.1.1.1.length) :
    ((gameAb n).outcomeFrom (nonreactiveAliceStrategy n a) σ₂ v).1.1.1.1 = a.1 := by
  induction v using (gameAb n).wellFounded_flip.induction with
  | h v ih =>
    by_cases hv : v ∈ (gameAb n).boundary
    · rw [(gameAb n).outcomeFrom_boundary _ _ hv]
      rw [gameAb_def, treeGrid.mem_boundary_truncateGraph_iff] at hv
      rw [treeGrid_depth] at hv
      have hRel := v.1.2
      simp only [binTreeGraph_depth, gridGraph_depth] at hRel
      have hLenA : a.1.length = n := a.2
      have hLen : v.1.1.1.length = a.1.length := by rcases hRel with hEq | hSucc <;> omega
      rw [hPref, hLen, List.take_length]
    · have hvInt : v ∈ (gameAb n).interior :=
        ((gameAb n).not_mem_boundary_iff_mem_interior).mp hv
      cases ht : (gameAb n).turn v with
      | alice =>
        rw [(gameAb n).outcomeFrom_alice _ _ hvInt ht]
        set nxt := nonreactiveAliceStrategy n a ⟨v, hvInt, ht⟩
        refine ih nxt.1 nxt.2 ?_
        have h := gameAb_alice_word_eq_and_lt hvInt ht
        have hLenA : a.1.length = n := a.2
        have hk : v.1.1.1.length < a.1.length := by have := h.2; omega
        have hWord : nxt.1.1.1.1 = v.1.1.1 ++ [a.1[v.1.1.1.length]'hk] := rfl
        rw [hWord, List.length_append, List.length_singleton,
          List.take_succ_eq_append_getElem hk, ← hPref]
      | bob =>
        rw [(gameAb n).outcomeFrom_bob _ _ hvInt ht]
        set nxt := σ₂ ⟨v, hvInt, ht⟩
        refine ih nxt.1 nxt.2 ?_
        have hAdj : (DecisionGraph.ltimes binTreeGraph gridGraph).graph.Adj v.1 nxt.1.1 := nxt.2
        rw [DecisionGraph.ltimes_adj] at hAdj
        rw [gameAb_def, DecisionGraph.truncateGraph_turn] at ht
        have hOdd : treeGrid.depth v.1 % 2 ≠ 0 := by
          split_ifs at ht with hEven
          exact hEven
        rw [treeGrid_depth] at hOdd
        rcases hAdj with ⟨hEq, _, _⟩ | ⟨_, hFst, _⟩
        · simp only [binTreeGraph_depth, gridGraph_depth] at hEq
          omega
        · rw [← hFst]
          exact hPref

/-- Playing `nonreactiveAliceStrategy n a` forces the terminal boundary vertex of
$G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$ to lie in the fiber over $a \in \partial_n \mathbb{T}$
against every Bob strategy (`minmax.tex` L407). -/
theorem outcome_nonreactiveAliceStrategy_fst (n : ℕ) (a : binTreeGraph.Layer n)
    (σ₂ : (gameAb n).BobStrategy) :
    ((gameAb n).outcome (nonreactiveAliceStrategy n a) σ₂).1.1.1.1 = a.1 := by
  rw [(gameAb n).outcome_def]
  refine outcomeFrom_nonreactiveAliceStrategy_fst n a σ₂ (gameAb n).root ?_
  have hRoot : ((gameAb n).root).1 = treeGrid.root := by
    rw [gameAb_def, DecisionGraph.truncateGraph_root_val]
  simp [hRoot]

/-- If every boundary outcome in the fiber over $a \in \partial_n \mathbb{T}$ is a win for Alice
(`false`), then Alice has a nonreactive winning strategy in ${\rm Ab}_n$ (`minmax.tex` L407). -/
theorem exists_aliceWinningStrategy_of_all_false_fiber (n : ℕ)
    (x : (gameAb n).boundary → Bool) (a : binTreeGraph.Layer n)
    (hFiber : ∀ v : (gameAb n).boundary, v.1.1.1.1 = a.1 → x v = false) :
    ∃ σ₁ : (gameAb n).AliceStrategy, ∀ σ₂ : (gameAb n).BobStrategy,
      x ((gameAb n).outcome σ₁ σ₂) = false :=
  ⟨nonreactiveAliceStrategy n a, fun σ₂ ↦ hFiber _ (outcome_nonreactiveAliceStrategy_fst n a σ₂)⟩

/-- If a fiber over $a \in \partial_n \mathbb{T}$ is all `false`, then the game Boolean function
evaluates to `false` (`minmax.tex` L407). -/
theorem booleanFn_gameAb_eq_false_of_all_false_fiber (n : ℕ)
    (x : (gameAb n).boundary → Bool) (a : binTreeGraph.Layer n)
    (hFiber : ∀ v : (gameAb n).boundary, v.1.1.1.1 = a.1 → x v = false) :
    (gameAb n).booleanFn x = false :=
  ((gameAb n).alice_winning_iff_booleanFn_eq_false x).mp
    (exists_aliceWinningStrategy_of_all_false_fiber n x a hFiber)

private lemma caAb_two_mul_eq_iterate (n : ℕ) (x : ℕ × ℕ → Bool) :
    caAb (2 * n) x = (stepA ∘ stepb)^[n] x := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, caAb_def, Function.iterate_zero_apply]
    rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, caAb_def, caEvol_succ_even stepA stepb (2 * k + 1) (by omega),
      caEvol_succ_odd stepA stepb (2 * k) (by omega), ← caAb_def, ih,
      Function.iterate_succ_apply']
    rfl

private lemma caAb_eq_false_div_of_all_false_col :
    ∀ (n : ℕ) (x : ℕ × ℕ → Bool) (i₀ : ℕ),
      (∀ j < n + 1, x (i₀, j) = false) → caAb (2 * n) x (i₀ / 2 ^ n, 0) = false
  | 0, x, i₀, hcol => by
    rw [Nat.mul_zero, pow_zero, Nat.div_one, caAb_def]
    exact hcol 0 (by omega)
  | n + 1, x, i₀, hcol => by
    rw [caAb_two_mul_eq_iterate (n + 1), Function.iterate_succ_apply,
      ← caAb_two_mul_eq_iterate n]
    have hStep : ∀ j < n + 1, (stepA (stepb x)) (i₀ / 2, j) = false := fun j hj ↦ by
      have hb : stepb x (i₀, j) = false := by
        rw [stepb_def, hcol j (by omega), hcol (j + 1) (by omega)]
        rfl
      rw [stepA_def]
      rcases Nat.even_or_odd' i₀ with ⟨q, hq | hq⟩
      · have hq' : i₀ / 2 = q := by omega
        rw [hq', ← hq, hb]
        rfl
      · have hq' : i₀ / 2 = q := by omega
        rw [hq', ← hq, hb]
        simp
    have hRec := caAb_eq_false_div_of_all_false_col n (stepA (stepb x)) (i₀ / 2) hStep
    have hDiv : (i₀ / 2) / 2 ^ n = i₀ / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hDiv] at hRec
    exact hRec

/-- Cellular-automaton form of Alice's nonreactive strategy: if some column $i_0 < 2^n$ vanishes on
$\{0, \dots, n\}$, then $L^{\rm Ab}_{2n}(x)(0, 0) = 0$. -/
theorem caAb_eq_false_of_all_false_col (n : ℕ) (x : ℕ × ℕ → Bool) {i₀ : ℕ} (hi₀ : i₀ < 2 ^ n)
    (hcol : ∀ j < n + 1, x (i₀, j) = false) :
    caAb (2 * n) x (0, 0) = false := by
  have h := caAb_eq_false_div_of_all_false_col n x i₀ hcol
  rwa [Nat.div_eq_of_lt hi₀] at h

private lemma bernoulliHomMeasure_fin_exists_true (m : ℕ) (p : unitInterval) :
    bernoulliHomMeasure (Fin m) p {z : Fin m → Bool | ∃ j : Fin m, z j = true} =
      ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ m) := by
  let A : Set (Fin m → Bool) := Set.pi (Finset.univ : Finset (Fin m)) (fun _ ↦ ({false} : Set Bool))
  have hCompl : {z : Fin m → Bool | ∃ j : Fin m, z j = true} = Aᶜ := by
    ext z
    simp [A]
  have hMeasA : MeasurableSet A :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton false
  have hA : bernoulliHomMeasure (Fin m) p A = ENNReal.ofReal ((1 - (p : ℝ)) ^ m) := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton false)]
    have hSingle : bernoulliMeasure true false p ({false} : Set Bool) =
        ENNReal.ofReal (1 - (p : ℝ)) := by
      rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
      rfl
    simp only [hSingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
  rw [hCompl, prob_compl_eq_one_sub hMeasA, hA, ← ENNReal.ofReal_one,
    ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr p.2.2) m)]

private lemma bernoulliHomMeasure_rect_forall_exists_true (k m : ℕ) (p : unitInterval) :
    (bernoulliHomMeasure (ℕ × ℕ) p).real
      {x : ℕ × ℕ → Bool | ∀ i : Fin k, ∃ j : Fin m, x (i.1, j.1) = true} =
      (1 - (1 - (p : ℝ)) ^ m) ^ k := by
  let e : Fin k × Fin m → ℕ × ℕ := fun q ↦ (q.1.1, q.2.1)
  have heInj : Function.Injective e := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  let pull : (ℕ × ℕ → Bool) → (Fin k × Fin m → Bool) := fun x q ↦ x (e q)
  have hMeasPull : Measurable pull :=
    Measurable.of_eval fun q ↦ measurable_pi_apply (e q)
  let φ : (ℕ × ℕ → Bool) → (Fin k → Fin m → Bool) :=
    (MeasurableEquiv.curry (Fin k) (Fin m) Bool) ∘ pull
  have hMeasφ : Measurable φ :=
    (MeasurableEquiv.curry (Fin k) (Fin m) Bool).measurable.comp hMeasPull
  have hMapPull : (bernoulliHomMeasure (ℕ × ℕ) p).map pull =
      bernoulliHomMeasure (Fin k × Fin m) p := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj heInj
  have hMapφ : (bernoulliHomMeasure (ℕ × ℕ) p).map φ =
      Measure.infinitePi (fun _ : Fin k ↦ bernoulliHomMeasure (Fin m) p) := by
    rw [← Measure.map_map (MeasurableEquiv.curry (Fin k) (Fin m) Bool).measurable hMeasPull,
      hMapPull, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      Measure.infinitePi_map_curry (fun (_ : Fin k) (_ : Fin m) ↦ bernoulliMeasure true false p)]
    exact congrArg Measure.infinitePi (funext fun _ ↦ rfl)
  let S : Set (Fin m → Bool) := {z : Fin m → Bool | ∃ j : Fin m, z j = true}
  have hMeasS : MeasurableSet S := by
    have hEq : S = ⋃ j : Fin m, (fun z : Fin m → Bool ↦ z j) ⁻¹' {true} := by
      ext z; simp [S]
    rw [hEq]
    exact MeasurableSet.iUnion fun j ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply j)
  let T : Set (Fin k → Fin m → Bool) := Set.pi (Finset.univ : Finset (Fin k)) (fun _ ↦ S)
  have hMeasT : MeasurableSet T := MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hMeasS
  have hPre : {x : ℕ × ℕ → Bool | ∀ i : Fin k, ∃ j : Fin m, x (i.1, j.1) = true} = φ ⁻¹' T := by
    ext x
    simp [φ, pull, e, T, S]
  have hNonneg : 0 ≤ 1 - (1 - (p : ℝ)) ^ m :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1))
  rw [hPre, MeasureTheory.measureReal_def, ← Measure.map_apply hMeasφ hMeasT, hMapφ,
    Measure.infinitePi_pi _ (fun _ _ ↦ hMeasS)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  dsimp only [S]
  rw [bernoulliHomMeasure_fin_exists_true, ← ENNReal.ofReal_pow hNonneg,
    ENNReal.toReal_ofReal (pow_nonneg hNonneg k)]

/-- Explicit nonreactive upper bound (`minmax.tex` L407):
$P^{\rm Ab}_n(p) \le (1 - (1 - p)^{n + 1})^{2^n}$ for all $n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem probAb_le_nonreactive (n : ℕ) (p : unitInterval) :
    probAb n (p : ℝ) ≤ (1 - (1 - (p : ℝ)) ^ (n + 1)) ^ (2 ^ n) := by
  rw [probAb_eq_caAb n p, ← bernoulliHomMeasure_rect_forall_exists_true (2 ^ n) (n + 1) p]
  refine MeasureTheory.measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx i
  by_contra hNo
  push Not at hNo
  have hCol : ∀ j < n + 1, x (i.1, j) = false := fun j hj ↦
    Bool.eq_false_iff.mpr (hNo ⟨j, hj⟩)
  have hFalse := caAb_eq_false_of_all_false_col n x i.2 hCol
  have hx' : caAb (2 * n) x (0, 0) = true := hx
  rw [hx'] at hFalse
  exact Bool.noConfusion hFalse

/-- Subcritical decay below $1 / 2$ (`minmax.tex` L407): for every $p \in [0, 1/2)$,
$P^{\rm Ab}_n(p) \to 0$ as $n \to \infty$. -/
theorem probAb_tendsto_zero_of_lt_half {p : unitInterval} (hp : (p : ℝ) < 1 / 2) :
    Tendsto (fun n ↦ probAb n (p : ℝ)) atTop (nhds 0) := by
  set q : ℝ := 1 - (p : ℝ)
  have hqPos : 0 < q := by linarith [p.2.1]
  have hqLe : q ≤ 1 := by linarith [p.2.1]
  have h2q : 1 < 2 * q := by linarith
  have hPowTop : Tendsto (fun n : ℕ ↦ (2 * q) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h2q
  have hMulTop : Tendsto (fun n : ℕ ↦ q * (2 * q) ^ n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hqPos hPowTop
  have hNegBot : Tendsto (fun n : ℕ ↦ -(q * (2 * q) ^ n)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hMulTop
  have hExpZero : Tendsto (fun n : ℕ ↦ Real.exp (-(q * (2 * q) ^ n))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hNegBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hExpZero
    (fun n ↦ (probAb_mem_unitInterval n (p : ℝ)).1) (fun n ↦ ?_)
  calc
    probAb n (p : ℝ) ≤ (1 - q ^ (n + 1)) ^ (2 ^ n) := probAb_le_nonreactive n p
    _ ≤ (Real.exp (-(q ^ (n + 1)))) ^ (2 ^ n) := by
      have hNonneg : 0 ≤ 1 - q ^ (n + 1) :=
        sub_nonneg.mpr (pow_le_one₀ hqPos.le hqLe)
      have hLeExp : 1 - q ^ (n + 1) ≤ Real.exp (-(q ^ (n + 1))) := by
        linarith [Real.add_one_le_exp (-(q ^ (n + 1)))]
      exact pow_le_pow_left₀ hNonneg hLeExp (2 ^ n)
    _ = Real.exp (-(q * (2 * q) ^ n)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [mul_pow, pow_succ]
      ring

end NonreactiveStrategy

/-! ### Shared Quantile-Convergence and Sharp-Regime Helpers -/

section QuantileHelpers

private lemma tendsto_inv_of_sharpness {inv : ℕ → unitInterval → unitInterval}
    (hMono : ∀ n, Monotone (inv n))
    (hSharp : ∀ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2), ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (inv n ⟨1 - ε, sub_nonneg.mpr (hε1.trans (by norm_num)), sub_le_self 1 hε0.le⟩ : ℝ) -
        (inv n ⟨ε, hε0.le, hε1.trans (by norm_num)⟩ : ℝ) ≤ C / (n : ℝ))
    {q₀ : unitInterval} (hq₀0 : 0 < (q₀ : ℝ)) (hq₀1 : (q₀ : ℝ) < 1) {pc : ℝ}
    (hLim₀ : Tendsto (fun n : ℕ ↦ (inv n q₀ : ℝ)) atTop (nhds pc))
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ (inv n q : ℝ)) atTop (nhds pc) := by
  set ε : ℝ := min (min (q₀ : ℝ) (1 - (q₀ : ℝ))) (min (q : ℝ) (1 - (q : ℝ)))
  have hε0 : 0 < ε :=
    lt_min (lt_min hq₀0 (sub_pos.mpr hq₀1)) (lt_min hq0 (sub_pos.mpr hq1))
  have hεq₀ : ε ≤ (q₀ : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hεq₀' : ε ≤ 1 - (q₀ : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hεq : ε ≤ (q : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hεq' : ε ≤ 1 - (q : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have hεHalf : ε ≤ 1 / 2 := by linarith
  let qLow : unitInterval := ⟨ε, hε0.le, hεHalf.trans (by norm_num)⟩
  let qHigh : unitInterval :=
    ⟨1 - ε, sub_nonneg.mpr (hεHalf.trans (by norm_num)), sub_le_self 1 hε0.le⟩
  have hLowQ : qLow ≤ q := hεq
  have hQHigh : q ≤ qHigh := by change (q : ℝ) ≤ 1 - ε; linarith
  have hLowQ₀ : qLow ≤ q₀ := hεq₀
  have hQ₀High : q₀ ≤ qHigh := by change (q₀ : ℝ) ≤ 1 - ε; linarith
  obtain ⟨C, _, hBound⟩ := hSharp hε0 hεHalf
  have hDiffZero : Tendsto
      (fun n : ℕ ↦ (inv n q : ℝ) - (inv n q₀ : ℝ)) atTop (nhds 0) := by
    have hDivZero : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    have hNegDivZero : Tendsto (fun n : ℕ ↦ -(C / (n : ℝ))) atTop (nhds 0) := by
      simpa using hDivZero.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hNegDivZero hDivZero ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have h1 : (inv n qLow : ℝ) ≤ (inv n q : ℝ) := hMono n hLowQ
      have h2 : (inv n q₀ : ℝ) ≤ (inv n qHigh : ℝ) := hMono n hQ₀High
      linarith [hBound n hn]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have h1 : (inv n q : ℝ) ≤ (inv n qHigh : ℝ) := hMono n hQHigh
      have h2 : (inv n qLow : ℝ) ≤ (inv n q₀ : ℝ) := hMono n hLowQ₀
      linarith [hBound n hn]
  simpa using hDiffZero.add hLim₀

private lemma tendsto_zero_of_inv_tendsto {P : ℕ → ℝ → ℝ} {inv : ℕ → unitInterval → unitInterval}
    (hNonneg : ∀ n (p : unitInterval), 0 ≤ P n (p : ℝ))
    (hStrictMono : ∀ n, StrictMono (fun p : unitInterval ↦ P n (p : ℝ)))
    (hInvEq : ∀ n (q : unitInterval), P n (inv n q : ℝ) = (q : ℝ))
    {pc : ℝ}
    (hInvLim : ∀ {q : unitInterval}, 0 < (q : ℝ) → (q : ℝ) < 1 →
      Tendsto (fun n : ℕ ↦ (inv n q : ℝ)) atTop (nhds pc))
    {p : unitInterval} (hp : (p : ℝ) < pc) :
    Tendsto (fun n ↦ P n (p : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q : unitInterval :=
    ⟨min (ε / 2) (1 / 2), le_min (by positivity) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
  have hq0 : 0 < (q : ℝ) := lt_min (by positivity) (by norm_num)
  have hq1 : (q : ℝ) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hqLt : (q : ℝ) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  filter_upwards [(hInvLim hq0 hq1).eventually (Ioi_mem_nhds hp)] with n hn
  have hProbLt : P n (p : ℝ) < (q : ℝ) := by
    rw [← hInvEq n q]
    exact hStrictMono n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hNonneg n p)]
  exact hProbLt.trans hqLt

private lemma tendsto_one_of_inv_tendsto {P : ℕ → ℝ → ℝ} {inv : ℕ → unitInterval → unitInterval}
    (hLeOne : ∀ n (p : unitInterval), P n (p : ℝ) ≤ 1)
    (hStrictMono : ∀ n, StrictMono (fun p : unitInterval ↦ P n (p : ℝ)))
    (hInvEq : ∀ n (q : unitInterval), P n (inv n q : ℝ) = (q : ℝ))
    {pc : ℝ}
    (hInvLim : ∀ {q : unitInterval}, 0 < (q : ℝ) → (q : ℝ) < 1 →
      Tendsto (fun n : ℕ ↦ (inv n q : ℝ)) atTop (nhds pc))
    {p : unitInterval} (hp : pc < (p : ℝ)) :
    Tendsto (fun n ↦ P n (p : ℝ)) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q : unitInterval :=
    ⟨max (1 - ε / 2) (1 / 2), le_trans (by norm_num) (le_max_right _ _),
      max_le (by linarith) (by norm_num)⟩
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : (q : ℝ) < 1 := max_lt (by linarith) (by norm_num)
  have hqGt : 1 - ε < (q : ℝ) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  filter_upwards [(hInvLim hq0 hq1).eventually (Iio_mem_nhds hp)] with n hn
  have hProbGt : (q : ℝ) < P n (p : ℝ) := by
    rw [← hInvEq n q]
    exact hStrictMono n hn
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hLeOne n p))]
  linarith

end QuantileHelpers

/-! ### Critical Threshold $p^{\rm Ab}_{\rm c}$ for ${\rm Ab}_n(p)$ -/

section ThresholdAb

/-- Critical threshold $p^{\rm Ab}_{\rm c} := \sup_{n \in \mathbb{N}} (P^{\rm Ab}_n)^{-1}(1/4)$
for ${\rm Ab}_n(p)$ (Theorem `T:threshold`, `minmax.tex` L1482). -/
def critAb : ℝ :=
  ⨆ n : ℕ, (probAbInv n ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ)

/-- Definitional expansion of `critAb`. -/
lemma critAb_def :
    critAb = ⨆ n : ℕ, (probAbInv n ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ) := rfl

/-- Stepwise monotonicity $(P^{\rm Ab}_n)^{-1}(1/4) \le (P^{\rm Ab}_{n+1})^{-1}(1/4)$
(`minmax.tex` L1474–1479). -/
lemma probAbInv_quarter_le_succ (n : ℕ) :
    (probAbInv n ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ) ≤
      (probAbInv (n + 1) ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ) := by
  let q4 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  set p : unitInterval := probAbInv n q4
  have hp : probAb n (p : ℝ) = 1 / 4 := (probAbInv_eq_iff n p q4).mp rfl
  have hp1 : probAb (n + 1) (p : ℝ) ≤ 1 / 4 := by
    rw [probAb_eq_meanCol_iterate (n + 1) p, Function.iterate_succ_apply']
    have hStat : colMapF^[n] (prodCol p) ∈ stationaryMeasures :=
      colMapF_iterate_mem_stationaryMeasures (prodCol_mem_stationaryMeasures p) n
    have hLe := meanCol_colMapF_le hStat
    rw [← probAb_eq_meanCol_iterate n p, hp] at hLe
    linarith
  have hNext : probAb (n + 1) (probAbInv (n + 1) q4 : ℝ) = 1 / 4 :=
    (probAbInv_eq_iff (n + 1) (probAbInv (n + 1) q4) q4).mp rfl
  have hLe : p ≤ probAbInv (n + 1) q4 :=
    (strictMono_probAb_unitInterval (n + 1)).le_iff_le.mp (by rw [hNext]; exact hp1)
  exact hLe

/-- The $1/4$-quantile sequence $n \mapsto (P^{\rm Ab}_n)^{-1}(1/4)$ is monotone increasing. -/
theorem monotone_probAbInv_quarter :
    Monotone (fun n : ℕ ↦ (probAbInv n ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ)) :=
  monotone_nat_of_le_succ probAbInv_quarter_le_succ

/-- The $1/4$-quantiles converge to `critAb` (`minmax.tex` L1482). -/
theorem probAbInv_quarter_tendsto_critAb :
    Tendsto (fun n : ℕ ↦ (probAbInv n ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ))
      atTop (nhds critAb) := by
  have hBdd : BddAbove (Set.range
      fun n : ℕ ↦ (probAbInv n ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (probAbInv n _).2.2⟩
  rw [critAb_def]
  exact tendsto_atTop_ciSup monotone_probAbInv_quarter hBdd

/-- Quantile convergence (`minmax.tex` L1486): for every $q \in (0, 1)$,
$(P^{\rm Ab}_n)^{-1}(q) \to p^{\rm Ab}_{\rm c}$ as $n \to \infty$. -/
theorem probAbInv_tendsto_critAb {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ (probAbInv n q : ℝ)) atTop (nhds critAb) :=
  tendsto_inv_of_sharpness (fun n ↦ (strictMono_probAbInv n).monotone)
    (fun hε0 hε1 ↦ sharpness_probAb hε0 hε1)
    (q₀ := ⟨1 / 4, by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    probAbInv_quarter_tendsto_critAb hq0 hq1

/-- Subcritical limit (`minmax.tex` L1490): if $p < p^{\rm Ab}_{\rm c}$, then
$P^{\rm Ab}_n(p) \to 0$. -/
theorem probAb_tendsto_zero_of_lt {p : unitInterval} (hp : (p : ℝ) < critAb) :
    Tendsto (fun n ↦ probAb n (p : ℝ)) atTop (nhds 0) :=
  tendsto_zero_of_inv_tendsto (fun n q ↦ (probAb_mem_unitInterval n (q : ℝ)).1)
    strictMono_probAb_unitInterval (fun n q ↦ (probAbInv_eq_iff n _ q).mp rfl)
    probAbInv_tendsto_critAb hp

/-- Supercritical limit (`minmax.tex` L1492): if $p > p^{\rm Ab}_{\rm c}$, then
$P^{\rm Ab}_n(p) \to 1$. -/
theorem probAb_tendsto_one_of_gt {p : unitInterval} (hp : critAb < (p : ℝ)) :
    Tendsto (fun n ↦ probAb n (p : ℝ)) atTop (nhds 1) :=
  tendsto_one_of_inv_tendsto (fun n q ↦ (probAb_mem_unitInterval n (q : ℝ)).2)
    strictMono_probAb_unitInterval (fun n q ↦ (probAbInv_eq_iff n _ q).mp rfl)
    probAbInv_tendsto_critAb hp

/-- Identification of the subcritical set with the domain of attraction $\mathcal{D}_0$
(`minmax.tex` L1466): $P^{\rm Ab}_n(p) \to 0 \iff \pi_p \in \mathcal{D}_0$. -/
theorem probAb_tendsto_zero_iff_mem_domainZero (p : unitInterval) :
    Tendsto (fun n ↦ probAb n (p : ℝ)) atTop (nhds 0) ↔ prodCol p ∈ domainZero := by
  constructor
  · intro hLim
    rw [mem_domainZero_iff_exists_meanCol_lt (prodCol_mem_stationaryMeasures p)]
    have hMeanLim : Tendsto (fun n ↦ meanCol (colMapF^[n] (prodCol p))) atTop (nhds 0) := by
      simpa only [probAb_eq_meanCol_iterate] using hLim
    exact (hMeanLim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  · intro hMem
    have hConv : Tendsto (fun n ↦ colMapF^[n] (prodCol p)) atTop (nhds diracZero) :=
      (mem_domainZero_iff.mp hMem).2
    have hMean : Tendsto (fun n ↦ meanCol (colMapF^[n] (prodCol p))) atTop
        (nhds (meanCol diracZero)) :=
      (continuous_meanCol.continuousAt).tendsto.comp hConv
    rw [meanCol_diracZero] at hMean
    simpa only [probAb_eq_meanCol_iterate] using hMean

/-- Exact subcritical regime characterization (`minmax.tex` L380, L1470): for $p \in [0, 1]$,
$P^{\rm Ab}_n(p) \to 0 \iff p < p^{\rm Ab}_{\rm c}$. -/
theorem probAb_tendsto_zero_iff (p : unitInterval) :
    Tendsto (fun n ↦ probAb n (p : ℝ)) atTop (nhds 0) ↔ (p : ℝ) < critAb := by
  refine ⟨fun hLim ↦ ?_, probAb_tendsto_zero_of_lt⟩
  have hpLtOne : (p : ℝ) < 1 := by
    by_contra hGe
    have hpEq : (p : ℝ) = 1 := le_antisymm p.2.2 (not_lt.mp hGe)
    have hOne : Tendsto (fun n ↦ probAb n (p : ℝ)) atTop (nhds 1) := by
      simp [hpEq, probAb_one_param]
    exact zero_ne_one (tendsto_nhds_unique hLim hOne)
  have hpMem : prodCol p ∈ domainZero := (probAb_tendsto_zero_iff_mem_domainZero p).mp hLim
  let f : unitInterval → stationaryMeasures :=
    fun q ↦ ⟨prodCol q, prodCol_mem_stationaryMeasures q⟩
  have hfCont : Continuous f := continuous_prodCol.subtype_mk _
  have hOpen : IsOpen {q : unitInterval | prodCol q ∈ domainZero} :=
    isOpen_domainZero.preimage hfCont
  obtain ⟨δ, hδPos, hBall⟩ := Metric.isOpen_iff.mp hOpen p hpMem
  set t : ℝ := min ((p : ℝ) + δ / 2) (((p : ℝ) + 1) / 2)
  have hpt : (p : ℝ) < t := lt_min (by linarith) (by linarith)
  have ht0 : 0 ≤ t := le_trans p.2.1 hpt.le
  have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (by linarith)
  let p' : unitInterval := ⟨t, ht0, ht1⟩
  have hDist : dist p' p < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hpt)]
    have htLe : t ≤ (p : ℝ) + δ / 2 := min_le_left _ _
    linarith
  have hp'Mem : prodCol p' ∈ domainZero := hBall hDist
  have hp'Lim : Tendsto (fun n ↦ probAb n (p' : ℝ)) atTop (nhds 0) :=
    (probAb_tendsto_zero_iff_mem_domainZero p').mpr hp'Mem
  have hp'Le : (p' : ℝ) ≤ critAb := by
    by_contra hGt
    exact zero_ne_one (tendsto_nhds_unique hp'Lim (probAb_tendsto_one_of_gt (not_le.mp hGt)))
  exact hpt.trans_le hp'Le

/-- Nonreactive lower bound on the critical threshold (Proposition `P:bounds`, `minmax.tex` L402,
L407): $1 / 2 \le p^{\rm Ab}_{\rm c}$. -/
theorem half_le_critAb : 1 / 2 ≤ critAb := by
  by_contra hLt
  push Not at hLt
  have hNonneg : 0 ≤ critAb := by
    rw [critAb_def]
    have hBdd : BddAbove (Set.range
        fun n : ℕ ↦ (probAbInv n ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ)) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact (probAbInv n _).2.2⟩
    exact le_trans (probAbInv 0 _).2.1 (le_ciSup hBdd 0)
  let p : unitInterval := ⟨(critAb + 1 / 2) / 2, by linarith, by linarith⟩
  have hpGt : critAb < (p : ℝ) := by change critAb < (critAb + 1 / 2) / 2; linarith
  have hpLt : (p : ℝ) < 1 / 2 := by change (critAb + 1 / 2) / 2 < 1 / 2; linarith
  exact zero_ne_one
    (tendsto_nhds_unique (probAb_tendsto_zero_of_lt_half hpLt) (probAb_tendsto_one_of_gt hpGt))

/-- Positivity of $p^{\rm Ab}_{\rm c}$. -/
lemma critAb_pos : 0 < critAb :=
  lt_of_lt_of_le (by norm_num) half_le_critAb

/-- Upper bound $p^{\rm Ab}_{\rm c} \le 1$. -/
lemma critAb_le_one : critAb ≤ 1 := by
  rw [critAb_def]
  exact ciSup_le fun n ↦ (probAbInv n _).2.2

/-- At the critical parameter $p = p^{\rm Ab}_{\rm c}$, $P^{\rm Ab}_n(p^{\rm Ab}_{\rm c})$ does not
converge to $0$ (`minmax.tex` L390). -/
theorem not_probAb_tendsto_zero_at_critAb :
    ¬ Tendsto (fun n ↦ probAb n critAb) atTop (nhds 0) := by
  let pc : unitInterval := ⟨critAb, critAb_pos.le, critAb_le_one⟩
  intro hLim
  have h := (probAb_tendsto_zero_iff pc).mp hLim
  exact lt_irrefl critAb h

/-- Any parameter $p \in [0, 1]$ with $P^{\rm Ab}_n(p) \to 1$ upper-bounds $p^{\rm Ab}_{\rm c}$. -/
theorem critAb_le_of_tendsto_one {p : unitInterval}
    (hLim : Tendsto (fun n ↦ probAb n (p : ℝ)) atTop (nhds 1)) :
    critAb ≤ (p : ℝ) := by
  by_contra hLt
  exact zero_ne_one (tendsto_nhds_unique (probAb_tendsto_zero_of_lt (not_le.mp hLt)) hLim)

end ThresholdAb

/-! ### Critical Threshold $p^{\rm aB}_{\rm c}$ for ${\rm aB}_n(p)$ -/

section ThresholdaB

/-- Critical threshold $p^{\rm aB}_{\rm c} := \inf_{n \in \mathbb{N}} (P^{\rm aB}_n)^{-1}(3/4)$
for ${\rm aB}_n(p)$ (Theorem `T:threshold`, `minmax.tex` L1497–1509). -/
def critaB : ℝ :=
  ⨅ n : ℕ, (probaBInv n ⟨3 / 4, by norm_num, by norm_num⟩ : ℝ)

/-- Definitional expansion of `critaB`. -/
lemma critaB_def :
    critaB = ⨅ n : ℕ, (probaBInv n ⟨3 / 4, by norm_num, by norm_num⟩ : ℝ) := rfl

/-- Stepwise antitonicity $(P^{\rm aB}_{n+1})^{-1}(3/4) \le (P^{\rm aB}_n)^{-1}(3/4)$
(`minmax.tex` L1497–1501). -/
lemma probaBInv_threeQuarters_succ_le (n : ℕ) :
    (probaBInv (n + 1) ⟨3 / 4, by norm_num, by norm_num⟩ : ℝ) ≤
      (probaBInv n ⟨3 / 4, by norm_num, by norm_num⟩ : ℝ) := by
  let q34 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  set p : unitInterval := probaBInv n q34
  have hp : probaB n (p : ℝ) = 3 / 4 := (probaBInv_eq_iff n p q34).mp rfl
  have hMean : meanCol (colMapFHat^[n] (prodCol (unitInterval.symm p))) = 1 / 4 := by
    have hEq := probaB_eq_one_sub_meanCol_iterate n p
    linarith
  have hMeanNext : meanCol (colMapFHat^[n + 1] (prodCol (unitInterval.symm p))) ≤ 1 / 4 := by
    rw [Function.iterate_succ_apply']
    have hStat : colMapFHat^[n] (prodCol (unitInterval.symm p)) ∈ stationaryMeasures :=
      colMapFHat_iterate_mem_stationaryMeasures (prodCol_mem_stationaryMeasures _) n
    have hLe := meanCol_colMapFHat_le hStat
    rw [hMean] at hLe
    linarith
  have hp1 : 3 / 4 ≤ probaB (n + 1) (p : ℝ) := by
    rw [probaB_eq_one_sub_meanCol_iterate (n + 1) p]
    linarith
  have hNext : probaB (n + 1) (probaBInv (n + 1) q34 : ℝ) = 3 / 4 :=
    (probaBInv_eq_iff (n + 1) (probaBInv (n + 1) q34) q34).mp rfl
  have hLe : probaBInv (n + 1) q34 ≤ p :=
    (strictMono_probaB_unitInterval (n + 1)).le_iff_le.mp (by rw [hNext]; exact hp1)
  exact hLe

/-- The $3/4$-quantile sequence $n \mapsto (P^{\rm aB}_n)^{-1}(3/4)$ is antitone. -/
theorem antitone_probaBInv_threeQuarters :
    Antitone (fun n : ℕ ↦ (probaBInv n ⟨3 / 4, by norm_num, by norm_num⟩ : ℝ)) :=
  antitone_nat_of_succ_le probaBInv_threeQuarters_succ_le

/-- The $3/4$-quantiles converge to `critaB`. -/
theorem probaBInv_threeQuarters_tendsto_critaB :
    Tendsto (fun n : ℕ ↦ (probaBInv n ⟨3 / 4, by norm_num, by norm_num⟩ : ℝ))
      atTop (nhds critaB) := by
  have hBdd : BddBelow (Set.range
      fun n : ℕ ↦ (probaBInv n ⟨3 / 4, by norm_num, by norm_num⟩ : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (probaBInv n _).2.1⟩
  rw [critaB_def]
  exact tendsto_atTop_ciInf antitone_probaBInv_threeQuarters hBdd

/-- Quantile convergence for ${\rm aB}_n(p)$ (`minmax.tex` L1501): for every $q \in (0, 1)$,
$(P^{\rm aB}_n)^{-1}(q) \to p^{\rm aB}_{\rm c}$ as $n \to \infty$. -/
theorem probaBInv_tendsto_critaB {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ (probaBInv n q : ℝ)) atTop (nhds critaB) :=
  tendsto_inv_of_sharpness (fun n ↦ (strictMono_probaBInv n).monotone)
    (fun hε0 hε1 ↦ sharpness_probaB hε0 hε1)
    (q₀ := ⟨3 / 4, by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    probaBInv_threeQuarters_tendsto_critaB hq0 hq1

/-- Subcritical limit (`minmax.tex` L1504): if $p < p^{\rm aB}_{\rm c}$, then
$P^{\rm aB}_n(p) \to 0$. -/
theorem probaB_tendsto_zero_of_lt {p : unitInterval} (hp : (p : ℝ) < critaB) :
    Tendsto (fun n ↦ probaB n (p : ℝ)) atTop (nhds 0) :=
  tendsto_zero_of_inv_tendsto (fun n q ↦ (probaB_mem_unitInterval n (q : ℝ)).1)
    strictMono_probaB_unitInterval (fun n q ↦ (probaBInv_eq_iff n _ q).mp rfl)
    probaBInv_tendsto_critaB hp

/-- Supercritical limit (`minmax.tex` L1505): if $p > p^{\rm aB}_{\rm c}$, then
$P^{\rm aB}_n(p) \to 1$. -/
theorem probaB_tendsto_one_of_gt {p : unitInterval} (hp : critaB < (p : ℝ)) :
    Tendsto (fun n ↦ probaB n (p : ℝ)) atTop (nhds 1) :=
  tendsto_one_of_inv_tendsto (fun n q ↦ (probaB_mem_unitInterval n (q : ℝ)).2)
    strictMono_probaB_unitInterval (fun n q ↦ (probaBInv_eq_iff n _ q).mp rfl)
    probaBInv_tendsto_critaB hp

/-- Identification of the supercritical set with the domain of attraction $\widehat{\mathcal{D}}_0$
(`minmax.tex` L1499): $P^{\rm aB}_n(p) \to 1 \iff \pi_{1 - p} \in \widehat{\mathcal{D}}_0$. -/
theorem probaB_tendsto_one_iff_mem_domainHatZero (p : unitInterval) :
    Tendsto (fun n ↦ probaB n (p : ℝ)) atTop (nhds 1) ↔
      prodCol (unitInterval.symm p) ∈ domainHatZero := by
  constructor
  · intro hLim
    rw [mem_domainHatZero_iff_exists_meanCol_lt (prodCol_mem_stationaryMeasures _)]
    have hSub : Tendsto (fun n ↦ 1 - probaB n (p : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hLim
    have hMeanLim : Tendsto (fun n ↦ meanCol (colMapFHat^[n] (prodCol (unitInterval.symm p))))
        atTop (nhds 0) := by
      have hEq : (fun n ↦ meanCol (colMapFHat^[n] (prodCol (unitInterval.symm p)))) =
          fun n ↦ 1 - probaB n (p : ℝ) := by
        ext n
        linarith [probaB_eq_one_sub_meanCol_iterate n p]
      rwa [hEq]
    exact (hMeanLim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  · intro hMem
    have hConv : Tendsto (fun n ↦ colMapFHat^[n] (prodCol (unitInterval.symm p))) atTop
        (nhds diracZero) :=
      (mem_domainHatZero_iff.mp hMem).2
    have hMean : Tendsto (fun n ↦ meanCol (colMapFHat^[n] (prodCol (unitInterval.symm p))))
        atTop (nhds 0) := by
      rw [← meanCol_diracZero]
      exact (continuous_meanCol.continuousAt).tendsto.comp hConv
    have hOne : Tendsto (fun n ↦ 1 - meanCol (colMapFHat^[n] (prodCol (unitInterval.symm p))))
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hMean
    simpa only [probaB_eq_one_sub_meanCol_iterate] using hOne

/-- Exact supercritical regime characterization (`minmax.tex` L385, L1505): for $p \in [0, 1]$,
$P^{\rm aB}_n(p) \to 1 \iff p^{\rm aB}_{\rm c} < p$. -/
theorem probaB_tendsto_one_iff (p : unitInterval) :
    Tendsto (fun n ↦ probaB n (p : ℝ)) atTop (nhds 1) ↔ critaB < (p : ℝ) := by
  refine ⟨fun hLim ↦ ?_, probaB_tendsto_one_of_gt⟩
  have hpPos : 0 < (p : ℝ) := by
    by_contra hLe
    have hpEq : (p : ℝ) = 0 := le_antisymm (not_lt.mp hLe) p.2.1
    have hZero : Tendsto (fun n ↦ probaB n (p : ℝ)) atTop (nhds 0) := by
      simp [hpEq, probaB_zero_param]
    exact zero_ne_one (tendsto_nhds_unique hZero hLim)
  have hpMem : prodCol (unitInterval.symm p) ∈ domainHatZero :=
    (probaB_tendsto_one_iff_mem_domainHatZero p).mp hLim
  have hSymmCont : Continuous unitInterval.symm :=
    (continuous_const.sub continuous_subtype_val).subtype_mk _
  let f : unitInterval → stationaryMeasures :=
    fun q ↦ ⟨prodCol (unitInterval.symm q), prodCol_mem_stationaryMeasures _⟩
  have hfCont : Continuous f := (continuous_prodCol.comp hSymmCont).subtype_mk _
  have hOpen : IsOpen {q : unitInterval | prodCol (unitInterval.symm q) ∈ domainHatZero} :=
    isOpen_domainHatZero.preimage hfCont
  obtain ⟨δ, hδPos, hBall⟩ := Metric.isOpen_iff.mp hOpen p hpMem
  set t : ℝ := max ((p : ℝ) - δ / 2) ((p : ℝ) / 2)
  have htp : t < (p : ℝ) := max_lt (by linarith) (by linarith)
  have ht0 : 0 ≤ t := le_trans (by linarith) (le_max_right _ _)
  have ht1 : t ≤ 1 := htp.le.trans p.2.2
  let p' : unitInterval := ⟨t, ht0, ht1⟩
  have hDist : dist p' p < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr htp)]
    have htGe : (p : ℝ) - δ / 2 ≤ t := le_max_left _ _
    linarith
  have hp'Mem : prodCol (unitInterval.symm p') ∈ domainHatZero := hBall hDist
  have hp'Lim : Tendsto (fun n ↦ probaB n (p' : ℝ)) atTop (nhds 1) :=
    (probaB_tendsto_one_iff_mem_domainHatZero p').mpr hp'Mem
  have hp'Ge : critaB ≤ (p' : ℝ) := by
    by_contra hLt
    exact zero_ne_one (tendsto_nhds_unique (probaB_tendsto_zero_of_lt (not_le.mp hLt)) hp'Lim)
  exact hp'Ge.trans_lt htp

/-- Nonnegativity $0 \le p^{\rm aB}_{\rm c}$. -/
lemma critaB_nonneg : 0 ≤ critaB := by
  rw [critaB_def]
  exact le_ciInf fun n ↦ (probaBInv n _).2.1

/-- Upper bound $p^{\rm aB}_{\rm c} \le 1$. -/
lemma critaB_le_one : critaB ≤ 1 := by
  rw [critaB_def]
  have hBdd : BddBelow (Set.range
      fun n : ℕ ↦ (probaBInv n ⟨3 / 4, by norm_num, by norm_num⟩ : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (probaBInv n _).2.1⟩
  exact le_trans (ciInf_le hBdd 0) (probaBInv 0 _).2.2

/-- Comparison upper bound (Proposition `P:bounds`, `minmax.tex` L402, L405, L1508):
$p^{\rm aB}_{\rm c} \le p^{\rm AB}_{\rm c} = \frac{1}{2}(3 - \sqrt{5})$. -/
theorem critaB_le_pearlCrit : critaB ≤ pearlCrit := by
  by_contra hGt
  push Not at hGt
  have ht0 : 0 ≤ (pearlCrit + critaB) / 2 := by linarith [pearlCrit_pos, critaB_nonneg]
  have ht1 : (pearlCrit + critaB) / 2 ≤ 1 := by linarith [pearlCrit_lt_one, critaB_le_one]
  let p : unitInterval := ⟨(pearlCrit + critaB) / 2, ht0, ht1⟩
  have hpGt : pearlCrit < (p : ℝ) := by change pearlCrit < (pearlCrit + critaB) / 2; linarith
  have hpLt : (p : ℝ) < critaB := by change (pearlCrit + critaB) / 2 < critaB; linarith
  have hAB : Tendsto (fun n ↦ probAB n (p : ℝ)) atTop (nhds 1) :=
    probAB_tendsto_one_of_gt hpGt
  have haBOne : Tendsto (fun n ↦ probaB n (p : ℝ)) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hAB tendsto_const_nhds
      (fun n ↦ probAB_le_probaB n (p : ℝ)) (fun n ↦ (probaB_mem_unitInterval n (p : ℝ)).2)
  exact zero_ne_one (tendsto_nhds_unique (probaB_tendsto_zero_of_lt hpLt) haBOne)

/-- Strict upper bound $p^{\rm aB}_{\rm c} < 1$. -/
lemma critaB_lt_one : critaB < 1 :=
  critaB_le_pearlCrit.trans_lt pearlCrit_lt_one

/-- At the critical parameter $p = p^{\rm aB}_{\rm c}$, $P^{\rm aB}_n(p^{\rm aB}_{\rm c})$ does not
converge to $1$ (`minmax.tex` L390). -/
theorem not_probaB_tendsto_one_at_critaB :
    ¬ Tendsto (fun n ↦ probaB n critaB) atTop (nhds 1) := by
  let pc : unitInterval := ⟨critaB, critaB_nonneg, critaB_le_one⟩
  intro hLim
  have h := (probaB_tendsto_one_iff pc).mp hLim
  exact lt_irrefl critaB h

/-- Any parameter $p \in [0, 1]$ with $P^{\rm aB}_n(p) \to 0$ lower-bounds $p^{\rm aB}_{\rm c}$. -/
theorem le_critaB_of_tendsto_zero {p : unitInterval}
    (hLim : Tendsto (fun n ↦ probaB n (p : ℝ)) atTop (nhds 0)) :
    (p : ℝ) ≤ critaB := by
  by_contra hGt
  exact zero_ne_one (tendsto_nhds_unique hLim (probaB_tendsto_one_of_gt (not_le.mp hGt)))

end ThresholdaB

/-! ### Errata Counterexamples for Proposition `P:domain` Proof (`minmax.tex` L1449–1451) -/

section DomainErrata

private def diracHeadTrue : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Measure.dirac (fun k : ℕ ↦ decide (k = 0)), Measure.dirac.isProbabilityMeasure⟩

private lemma diracHeadTrue_notMem_stationaryMeasures :
    diracHeadTrue ∉ stationaryMeasures := by
  intro hStat
  have h0 := meanCol_eq_eval hStat 0
  have h1 := meanCol_eq_eval hStat 1
  have hEq : (diracHeadTrue : Measure (ℕ → Bool)).real {y | y 0 = true} =
      (diracHeadTrue : Measure (ℕ → Bool)).real {y | y 1 = true} := h0.trans h1.symm
  have hMeas0 : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hMeas1 : MeasurableSet {y : ℕ → Bool | y 1 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 1)
  have hEval0 : (diracHeadTrue : Measure (ℕ → Bool)).real {y | y 0 = true} = 1 := by
    change (Measure.dirac (fun k : ℕ ↦ decide (k = 0))).real {y | y 0 = true} = 1
    rw [MeasureTheory.measureReal_def, Measure.dirac_apply' _ hMeas0]
    simp
  have hEval1 : (diracHeadTrue : Measure (ℕ → Bool)).real {y | y 1 = true} = 0 := by
    change (Measure.dirac (fun k : ℕ ↦ decide (k = 0))).real {y | y 1 = true} = 0
    rw [MeasureTheory.measureReal_def, Measure.dirac_apply' _ hMeas1]
    simp
  rw [hEval0, hEval1] at hEq
  norm_num at hEq

/-- Counterexample to the remark at the end of the proof of Proposition `P:domain` (`minmax.tex`
L1451, `arXiv:2409.02660v1`): the non-stationary measure $\delta_{(1, 0, 0, \dots)} \in \mathcal{M}$
does not lie in $\overline{\mathcal{D}_0}$, so $\mathcal{D}_0$ is dense in $\mathcal{S}$ rather than
all of $\mathcal{M}$. -/
theorem exists_not_mem_closure_domainZero_in_all_measures :
    ∃ μ : ProbabilityMeasure (ℕ → Bool), μ ∉ closure domainZero := by
  refine ⟨diracHeadTrue, fun hMem ↦ diracHeadTrue_notMem_stationaryMeasures ?_⟩
  have hSub : closure domainZero ⊆ stationaryMeasures := by
    rw [← isClosed_stationaryMeasures.closure_eq]
    exact closure_mono domainZero_subset_stationaryMeasures
  exact hSub hMem

/-- Counterexample to the remark at the end of the proof of Proposition `P:domain` (`minmax.tex`
L1451, `arXiv:2409.02660v1`): $\delta_{(1, 0, 0, \dots)} \in \mathcal{M}$ does not lie in
$\overline{\widehat{\mathcal{D}}_0}$. -/
theorem exists_not_mem_closure_domainHatZero_in_all_measures :
    ∃ μ : ProbabilityMeasure (ℕ → Bool), μ ∉ closure domainHatZero := by
  refine ⟨diracHeadTrue, fun hMem ↦ diracHeadTrue_notMem_stationaryMeasures ?_⟩
  have hSub : closure domainHatZero ⊆ stationaryMeasures := by
    rw [← isClosed_stationaryMeasures.closure_eq]
    exact closure_mono domainHatZero_subset_stationaryMeasures
  exact hSub hMem

/-- $\mathcal{D}_0$ is not dense in $\mathcal{M} = \mathcal{P}(\{0, 1\}^{\mathbb{N}})$. -/
theorem not_dense_domainZero_in_all_measures : ¬ Dense domainZero := by
  intro hDense
  obtain ⟨μ, hμ⟩ := exists_not_mem_closure_domainZero_in_all_measures
  exact hμ (hDense μ)

/-- $\widehat{\mathcal{D}}_0$ is not dense in $\mathcal{M} = \mathcal{P}(\{0, 1\}^{\mathbb{N}})$. -/
theorem not_dense_domainHatZero_in_all_measures : ¬ Dense domainHatZero := by
  intro hDense
  obtain ⟨μ, hμ⟩ := exists_not_mem_closure_domainHatZero_in_all_measures
  exact hμ (hDense μ)

private lemma meanCol_diracOne : meanCol diracOne = 1 := by
  rw [meanCol_def, diracOne_def, ProbabilityMeasure.coe_mk, MeasureTheory.measureReal_def]
  have hMeas : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  rw [Measure.dirac_apply' _ hMeas]
  simp

private lemma colMapb_diracOne : colMapb diracOne = diracOne := by
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, colMapb_def,
    ProbabilityMeasure.toMeasure_map, diracOne_def, ProbabilityMeasure.coe_mk,
    Measure.map_dirac' measurable_phib]
  exact congrArg Measure.dirac (funext fun k ↦ by simp [phib_def])

private lemma colMapA_diracOne : colMapA diracOne = diracOne := by
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, colMapA_def,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod, diracOne_def,
    ProbabilityMeasure.coe_mk, Measure.dirac_prod_dirac, Measure.map_dirac' measurable_phiA]
  exact congrArg Measure.dirac (funext fun k ↦ by simp [phiA_def])

private lemma colMapF_diracOne : colMapF diracOne = diracOne := by
  rw [colMapF_def, colMapb_diracOne, colMapA_diracOne]

private lemma colMapFHat_diracOne : colMapFHat diracOne = diracOne := by
  rw [colMapFHat_def, colMapA_diracOne, colMapb_diracOne]

private lemma meanCol_mixZero_eq (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    meanCol (mixZero r μ) = (r : ℝ) * meanCol μ := by
  rw [meanCol_def, meanCol_def, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    mixZero_def]
  have hMeas : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hZero : (diracZero : Measure (ℕ → Bool)) {y : ℕ → Bool | y 0 = true} = 0 := by
    rw [diracZero_def, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ hMeas]
    simp
  simp only [add_apply, smul_apply, smul_eq_mul, hZero, mul_zero, add_zero]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal r.2.1]

/-- Counterexample to the displayed iterate formula in the proof of Proposition `P:domain`
(`minmax.tex` L1449, `arXiv:2409.02660v1`): at $n = 2$, $r = 1/2$, and $\mu = \delta_{\underline{1}}
\in \mathcal{S}$, $\mathcal{F}^2(r \mu + (1 - r) \pi_0)$ has density $(1/2)^4 = 1/16$, whereas the
printed expression $r^{n + 1} \widehat{\mathcal{F}}(\mu) + (1 - r^{n + 1}) \pi_0$ has density
$(1/2)^3 = 1/8$. -/
theorem exists_colMapF_iterate_mixZero_ne_typo :
    ∃ (n : ℕ) (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)),
      μ ∈ stationaryMeasures ∧ (r : ℝ) < 1 ∧
      colMapF^[n] (mixZero r μ) ≠
        mixZero ⟨(r : ℝ) ^ (n + 1), pow_nonneg r.2.1 _, pow_le_one₀ r.2.1 r.2.2⟩
          (colMapFHat μ) := by
  let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨2, r, diracOne, diracOne_mem_stationaryMeasures, by norm_num [r], fun hEq ↦ ?_⟩
  have hMean := congrArg meanCol hEq
  rw [colMapF_iterate_mixZero, meanCol_mixZero_eq, meanCol_mixZero_eq,
    Function.iterate_succ_apply', Function.iterate_one, colMapF_diracOne, colMapF_diracOne,
    colMapFHat_diracOne, meanCol_diracOne] at hMean
  norm_num [r] at hMean

end DomainErrata

end Papers.arxiv_2409_02660
