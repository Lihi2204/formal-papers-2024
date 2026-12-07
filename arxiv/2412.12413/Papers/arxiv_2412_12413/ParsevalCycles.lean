module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Sym.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.Enumerative.Multinomial.Deficient
import PaperLib.Combinatorics.Enumerative.Twelvefold

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Parseval Frame Cycle Factors and Permutation Probabilities

Formalization in Lean with standard axioms of the cycle-factor combinatorics and permutation
occurrence probability bounds from Appendix A.1--A.2 of Albert Senen-Cerda, *"The suboptimality
ratio of projective measurements restricted to low-rank subspaces"*, `arXiv:2412.12413v1` (see
`Papers/arxiv_2412_12413/ParsevalOrbits.lean` for Appendix A.3--A.4).

## Main declarations

- `Papers.arxiv_2412_12413.cycleBlockEquiv`,
  `Papers.arxiv_2412_12413.permBlock`,
  `Papers.arxiv_2412_12413.permPos`,
  `Papers.arxiv_2412_12413.permVertex`,
  `Papers.arxiv_2412_12413.partitionSet`: block-position coordinates on
  `Fin T × Fin r ≃ Fin (T * r)` and induced partition blocks $\mathcal{V}_t^\pi$.
- `Papers.arxiv_2412_12413.CycleFactor`,
  `Papers.arxiv_2412_12413.CycleFactor.eval`,
  `Papers.arxiv_2412_12413.CycleFactor.mult`,
  `Papers.arxiv_2412_12413.CycleFactor.support`,
  `Papers.arxiv_2412_12413.CycleFactor.numDistinct`,
  `Papers.arxiv_2412_12413.CycleFactor.isDiagonal`,
  `Papers.arxiv_2412_12413.CycleFactor.norm_eval_le`,
  `Papers.arxiv_2412_12413.CycleFactor.ofDiag`: balanced directed edge multisets $V_\gamma$,
  inner-product evaluations, support, multiplicity profiles, and Cauchy--Schwarz bound.
- `Papers.arxiv_2412_12413.ValidCycle`,
  `Papers.arxiv_2412_12413.ExpIndex`,
  `Papers.arxiv_2412_12413.appearingFactors`,
  `Papers.arxiv_2412_12413.allAppearingFactors`,
  `Papers.arxiv_2412_12413.ExpFactorData`,
  `Papers.arxiv_2412_12413.AppearsInForPerm`,
  `Papers.arxiv_2412_12413.AppearsIn`,
  `Papers.arxiv_2412_12413.constraints_cycle`,
  `Papers.arxiv_2412_12413.diagonal_of_appearsIn_of_numDistinct_eq`: valid closed walks on
  $K_r \Box K_T$, factor sets $B(\ell, \pi)$ and $B(\ell)$, blockwise balance and transition
  congruence constraints, and diagonal collapse when $n(V) = n(\ell)$.
- `Papers.arxiv_2412_12413.factorial_mul_stirlingSecond_eq_sum`,
  `Papers.arxiv_2412_12413.stirlingSecond_le_pow_div_factorial`,
  `Papers.arxiv_2412_12413.CycleFactor.numSubcycles`,
  `Papers.arxiv_2412_12413.expIndexMultinomial`,
  `Papers.arxiv_2412_12413.metaMultinomial`,
  `Papers.arxiv_2412_12413.permProb`,
  `Papers.arxiv_2412_12413.permProb_appearsInForPerm_eq`,
  `Papers.arxiv_2412_12413.permProb_appearsInForPerm_le`: Stirling alternating sum and upper
  bound, maximal connected subcycle count $d(V)$ with $n(\Gamma) \le d(V) \le n(V)$, and exact
  and upper-bound occurrence probabilities under $\pi \sim \mathrm{Unif}(S_{Tr})$.

## Source correspondence

- Source TeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Appendix A.1 (lines 1755–2137, Definition 6 at line 1999):
    `cycleBlockEquiv`, `partitionSet`, `CycleFactor`, `CycleFactor.eval`,
    `CycleFactor.norm_eval_le`, `ValidCycle`.
  - Appendix A.2 (lines 2139–2405, Definition 7 at line 2182, Lemmas 11–14 at lines 2195,
    2241, 2252, 2287): `ExpIndex`, `appearingFactors`, `allAppearingFactors`,
    `ExpFactorData`, `AppearsInForPerm`, `AppearsIn`, `constraints_cycle`,
    `diagonal_of_appearsIn_of_numDistinct_eq`, `factorial_mul_stirlingSecond_eq_sum`,
    `stirlingSecond_le_pow_div_factorial`, `CycleFactor.numSubcycles`,
    `permProb_appearsInForPerm_eq`, `permProb_appearsInForPerm_le`.

## Formalization Notes

1. In Lemma 13 (`arXiv:2412.12413v1`, Eq. (117) at line 2255 and proof display at line 2383),
   the printed alternating sum writes $\binom{d}{j}$ instead of $\binom{n}{j}$ (for $d = 3,
   n = 2$, $2! \genfrac{\{}{\}}{0pt}{}{3}{2} = 6 \ne 5 = \sum_{j=0}^{1} (-1)^j (2-j)^3
   \binom{3}{j}$); `factorial_mul_stirlingSecond_eq_sum` proves the exact identity.
2. In Lemma 14, Part (i) ($n(V) > n(\Gamma)$, lines 2292–2295 and Eq. (128) at line 2398),
   the printed bound omits the combinatorial factor bounding the choice of the $n(\Gamma) - 1$
   transition-matching vertex pairs among the $n(V)$ distinct vertices of $V$ (for $T = 2, r = 3,
   k = 4$ with $m = 6$, $\ell = (0, 0, 1, 1)$, and $V = (0, 1)(1, 0)(3, 4)(4, 3)$, there are
   $144 > 108$ ordered placements giving $\mathbb{P}_\pi[V \in B(\Gamma, \pi)] = \frac{1}{5} >
   \frac{3}{20}$, verified in `lemma_bound_prob_cycle_counterexample`);
   `permProb_appearsInForPerm_le` proves the sharp bound carrying $n(V)^{2(n(\Gamma) - 1)}$.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace Nat

namespace Papers.arxiv_2412_12413

/-! ### Block Coordinates, Cycle Factors, and Valid Cycles (Appendix A.1--A.2) -/

section CycleFactorsAndValidCycles

/-- Equivalence identifying block-position pairs `(t, q) : Fin T × Fin r` with linear frame
indices in `Fin (T * r)`. -/
@[expose] def cycleBlockEquiv (T r : ℕ) : Fin T × Fin r ≃ Fin (T * r) := finProdFinEquiv

theorem cycleBlockEquiv_def (T r : ℕ) : cycleBlockEquiv T r = finProdFinEquiv := rfl

@[simp, grind =]
theorem cycleBlockEquiv_apply (T r : ℕ) (t : Fin T) (q : Fin r) :
    (cycleBlockEquiv T r (t, q) : ℕ) = t.1 * r + q.1 := by
  simp [cycleBlockEquiv, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Partition block index $t \in \mathrm{Fin}\, T$ of a vertex $u \in \mathrm{Fin}\, (T r)$ under
a permutation $\pi \in S_{T r}$. -/
@[expose] def permBlock {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (u : Fin (T * r)) : Fin T :=
  ((cycleBlockEquiv T r).symm (π.symm u)).1

theorem permBlock_def {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (u : Fin (T * r)) :
    permBlock π u = ((cycleBlockEquiv T r).symm (π.symm u)).1 := rfl

/-- Within-block relative position $q \in \mathrm{Fin}\, r$ of a vertex
$u \in \mathrm{Fin}\, (T r)$ under $\pi^{-1}$. -/
@[expose] def permPos {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (u : Fin (T * r)) : Fin r :=
  ((cycleBlockEquiv T r).symm (π.symm u)).2

theorem permPos_def {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (u : Fin (T * r)) :
    permPos π u = ((cycleBlockEquiv T r).symm (π.symm u)).2 := rfl

/-- Vertex $\pi(t, q) \in \mathrm{Fin}\, (T r)$ at block $t$ and relative position $q$ under
permutation $\pi$. -/
@[expose] def permVertex {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (t : Fin T) (q : Fin r) :
    Fin (T * r) :=
  π (cycleBlockEquiv T r (t, q))

@[simp, grind =]
theorem permBlock_permVertex {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (t : Fin T) (q : Fin r) :
    permBlock π (permVertex π t q) = t := by simp [permBlock, permVertex]

@[simp, grind =]
theorem permPos_permVertex {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (t : Fin T) (q : Fin r) :
    permPos π (permVertex π t q) = q := by simp [permPos, permVertex]

@[simp]
theorem permVertex_permBlock_permPos {T r : ℕ} (π : Equiv.Perm (Fin (T * r)))
    (u : Fin (T * r)) : permVertex π (permBlock π u) (permPos π u) = u := by
  simp [permBlock, permPos, permVertex]

theorem permVertex_injective {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) :
    Function.Injective (fun p : Fin T × Fin r ↦ permVertex π p.1 p.2) :=
  π.injective.comp (cycleBlockEquiv T r).injective

theorem permPos_val_eq_mod {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (u : Fin (T * r)) :
    (permPos π u).1 = (π.symm u).1 % r := by
  obtain ⟨t, q, hq⟩ : ∃ t q, π.symm u = cycleBlockEquiv T r (t, q) :=
    ⟨permBlock π u, permPos π u, by simp [permBlock, permPos]⟩
  have hpos : permPos π u = q := by simp [permPos, hq]
  rw [hpos, hq, cycleBlockEquiv_apply, Nat.mul_add_mod_of_lt q.2]

theorem permPos_eq_iff_mod_eq {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (u v : Fin (T * r)) :
    permPos π u = permPos π v ↔ (π.symm u).1 % r = (π.symm v).1 % r := by
  rw [Fin.ext_iff, permPos_val_eq_mod, permPos_val_eq_mod]

/-- Partition cell $\mathcal{V}_t^\pi = \{\pi(t, q) \mid q \in \mathrm{Fin}\, r\}$ induced by a
permutation $\pi \in S_{T r}$. -/
def partitionSet {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (t : Fin T) : Finset (Fin (T * r)) :=
  Finset.univ.filter fun u ↦ permBlock π u = t

theorem mem_partitionSet_iff {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (t : Fin T)
    (u : Fin (T * r)) : u ∈ partitionSet π t ↔ permBlock π u = t := by simp [partitionSet]

theorem permVertex_mem_partitionSet {T r : ℕ} (π : Equiv.Perm (Fin (T * r)))
    (t : Fin T) (q : Fin r) : permVertex π t q ∈ partitionSet π t := by simp [partitionSet]

theorem disjoint_partitionSet {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) {t₁ t₂ : Fin T}
    (hne : t₁ ≠ t₂) : Disjoint (partitionSet π t₁) (partitionSet π t₂) :=
  Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- A balanced multiset $V_\gamma$ of $k$ directed edges in
$\mathrm{Fin}\, m \times \mathrm{Fin}\, m$ representing a nonvanishing inner-product factor
$\prod_{(a,b) \in V_\gamma} \langle v_a, v_b \rangle$. -/
@[ext]
structure CycleFactor (m k : ℕ) where
  /-- Balanced multiset of $k$ directed edges in $\mathrm{Fin}\, m \times \mathrm{Fin}\, m$. -/
  edges : Multiset (Fin m × Fin m)
  card_eq : edges.card = k
  balanced : ∀ x : Fin m, (edges.filter (·.1 = x)).card = (edges.filter (·.2 = x)).card

instance (m k : ℕ) : DecidableEq (CycleFactor m k) := fun V₁ V₂ ↦
  decidable_of_iff (V₁.edges = V₂.edges) CycleFactor.ext_iff.symm

instance (m k : ℕ) : Fintype (CycleFactor m k) :=
  Fintype.ofEquiv
    { s : Sym (Fin m × Fin m) k //
      ∀ x : Fin m, (s.1.filter (·.1 = x)).card = (s.1.filter (·.2 = x)).card }
    ⟨fun s ↦ ⟨s.1.1, s.1.2, s.2⟩, fun V ↦ ⟨⟨V.edges, V.card_eq⟩, V.balanced⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation $V_\gamma(v) = \prod_{(a,b) \in V_\gamma} \langle v_a, v_b \rangle_{\mathbb{C}}$ of a
cycle factor on a family of vectors $v : \mathrm{Fin}\, m \to S$. -/
@[expose] def CycleFactor.eval {m k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (V : CycleFactor m k) (v : Fin m → S) : ℂ :=
  (V.edges.map fun e ↦ ⟪v e.1, v e.2⟫_ℂ).prod

theorem CycleFactor.eval_def {m k : ℕ} {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (V : CycleFactor m k) (v : Fin m → S) :
    V.eval v = (V.edges.map fun e ↦ ⟪v e.1, v e.2⟫_ℂ).prod := rfl

/-- Multiplicity $k_i$ of vertex $i \in \mathrm{Fin}\, m$ as a primal (and dual) endpoint in $V$. -/
@[expose] def CycleFactor.mult {m k : ℕ} (V : CycleFactor m k) (i : Fin m) : ℕ :=
  (V.edges.filter (·.1 = i)).card

theorem CycleFactor.mult_def {m k : ℕ} (V : CycleFactor m k) (i : Fin m) :
    V.mult i = (V.edges.filter (·.1 = i)).card := rfl

theorem CycleFactor.mult_snd_eq {m k : ℕ} (V : CycleFactor m k) (i : Fin m) :
    (V.edges.filter (·.2 = i)).card = V.mult i := (V.balanced i).symm

private lemma multiset_sum_card_filter {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Multiset α) (f : α → β) :
    ∑ b : β, (s.filter (f · = b)).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hpos : ((a ::ₘ s).filter (f · = f a)).card = (s.filter (f · = f a)).card + 1 := by
      rw [Multiset.filter_cons_of_pos s (rfl : f a = f a), Multiset.card_cons]
    rw [Multiset.card_cons, ← ih, ← Finset.add_sum_erase _ _ (Finset.mem_univ (f a)),
      ← Finset.add_sum_erase _ (fun b ↦ (s.filter (f · = b)).card) (Finset.mem_univ (f a)), hpos]
    have hrest : ∑ b ∈ Finset.univ.erase (f a), ((a ::ₘ s).filter (f · = b)).card =
        ∑ b ∈ Finset.univ.erase (f a), (s.filter (f · = b)).card :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [Multiset.filter_cons_of_neg (p := fun x ↦ f x = b) s
          (Ne.symm (Finset.ne_of_mem_erase hb))]
    rw [hrest]; omega

theorem CycleFactor.sum_mult {m k : ℕ} (V : CycleFactor m k) : ∑ i : Fin m, V.mult i = k := by
  simpa [CycleFactor.mult, V.card_eq] using multiset_sum_card_filter V.edges Prod.fst

/-- Support $N(V) \subseteq \mathrm{Fin}\, m$ of vertices appearing in $V$. -/
@[expose] def CycleFactor.support {m k : ℕ} (V : CycleFactor m k) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ 0 < V.mult i

@[simp, grind =]
theorem CycleFactor.mem_support_iff {m k : ℕ} (V : CycleFactor m k) (i : Fin m) :
    i ∈ V.support ↔ 0 < V.mult i := by
  rw [show V.support = Finset.univ.filter fun j ↦ 0 < V.mult j from rfl]; simp

theorem CycleFactor.mult_eq_zero_of_notMem_support {m k : ℕ} (V : CycleFactor m k)
    {i : Fin m} (hi : i ∉ V.support) : V.mult i = 0 := by
  rw [V.mem_support_iff] at hi; omega

theorem CycleFactor.mem_support_iff_exists_fst {m k : ℕ} (V : CycleFactor m k) (i : Fin m) :
    i ∈ V.support ↔ ∃ b : Fin m, (i, b) ∈ V.edges := by
  rw [CycleFactor.mem_support_iff, CycleFactor.mult, Multiset.card_pos_iff_exists_mem]
  simp only [Multiset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, hmem, ha⟩ ↦ ⟨b, ha ▸ hmem⟩, fun ⟨b, hmem⟩ ↦ ⟨i, b, hmem, rfl⟩⟩

theorem CycleFactor.mem_support_iff_exists_snd {m k : ℕ} (V : CycleFactor m k) (i : Fin m) :
    i ∈ V.support ↔ ∃ a : Fin m, (a, i) ∈ V.edges := by
  rw [CycleFactor.mem_support_iff, ← V.mult_snd_eq, Multiset.card_pos_iff_exists_mem]
  simp only [Multiset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, hmem, hb⟩ ↦ ⟨a, hb ▸ hmem⟩, fun ⟨a, hmem⟩ ↦ ⟨a, i, hmem, rfl⟩⟩

theorem CycleFactor.mem_support_of_mem_edges {m k : ℕ} {V : CycleFactor m k}
    {a b : Fin m} (h : (a, b) ∈ V.edges) : a ∈ V.support ∧ b ∈ V.support :=
  ⟨(V.mem_support_iff_exists_fst a).mpr ⟨b, h⟩, (V.mem_support_iff_exists_snd b).mpr ⟨a, h⟩⟩

theorem CycleFactor.sum_mult_support {m k : ℕ} (V : CycleFactor m k) :
    ∑ i ∈ V.support, V.mult i = k :=
  (Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦
    V.mult_eq_zero_of_notMem_support hi).trans V.sum_mult

/-- Number $n(V) = |N(V)|$ of distinct vertices appearing in $V$. -/
@[expose] def CycleFactor.numDistinct {m k : ℕ} (V : CycleFactor m k) : ℕ := V.support.card

theorem CycleFactor.numDistinct_le {m k : ℕ} (V : CycleFactor m k) :
    V.numDistinct ≤ k :=
  (by simp [CycleFactor.numDistinct] : V.numDistinct = ∑ _ ∈ V.support, 1).trans_le
    ((Finset.sum_le_sum fun i hi ↦ (V.mem_support_iff i).mp hi).trans_eq V.sum_mult_support)

theorem CycleFactor.numDistinct_pos_of_pos {m k : ℕ} (hk : 0 < k) (V : CycleFactor m k) :
    0 < V.numDistinct := by
  by_contra h0
  simp only [CycleFactor.numDistinct, not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
  have hsum := V.sum_mult_support
  rw [h0, Finset.sum_empty] at hsum; omega

private lemma multiset_prod_map_comp {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Multiset α) (f : α → β) (g : β → ℝ) :
    (s.map fun a ↦ g (f a)).prod = ∏ b : β, g b ^ (s.filter (f · = b)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hpos : ((a ::ₘ s).filter (f · = f a)).card = (s.filter (f · = f a)).card + 1 := by
      rw [Multiset.filter_cons_of_pos s (rfl : f a = f a), Multiset.card_cons]
    rw [Multiset.map_cons, Multiset.prod_cons, ih,
      ← Finset.mul_prod_erase _ (fun b ↦ g b ^ ((a ::ₘ s).filter (f · = b)).card)
        (Finset.mem_univ (f a)),
      ← Finset.mul_prod_erase _ (fun b ↦ g b ^ (s.filter (f · = b)).card)
        (Finset.mem_univ (f a)), hpos, pow_succ']
    have hrest :
        ∏ b ∈ Finset.univ.erase (f a), g b ^ ((a ::ₘ s).filter (f · = b)).card =
          ∏ b ∈ Finset.univ.erase (f a), g b ^ (s.filter (f · = b)).card :=
      Finset.prod_congr rfl fun b hb ↦ by
        rw [Multiset.filter_cons_of_neg (p := fun x ↦ f x = b) s
          (Ne.symm (Finset.ne_of_mem_erase hb))]
    rw [hrest, mul_assoc]

private lemma multiset_prod_map_le {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hfg a (Multiset.mem_cons_self a s))
      (ih (fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx)))
      (Multiset.prod_nonneg (by simpa using fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)))
      ((hf a (Multiset.mem_cons_self a s)).trans (hfg a (Multiset.mem_cons_self a s)))

/-- Cauchy--Schwarz upper bound
$\|V_\gamma(v)\| \le \prod_{i \in \mathrm{Fin}\, m} \|v_i\|^{2 k_i}$ for a cycle factor. -/
theorem CycleFactor.norm_eval_le {m k : ℕ} {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (V : CycleFactor m k) (v : Fin m → S) :
    ‖V.eval v‖ ≤ ∏ i : Fin m, ‖v i‖ ^ (2 * V.mult i) := by
  rw [CycleFactor.eval_def]
  have h0 : ‖(V.edges.map fun e : Fin m × Fin m ↦ ⟪v e.1, v e.2⟫_ℂ).prod‖ ≤
      (V.edges.map fun e : Fin m × Fin m ↦ ‖⟪v e.1, v e.2⟫_ℂ‖).prod := by simp
  have h1 : (V.edges.map fun e : Fin m × Fin m ↦ ‖⟪v e.1, v e.2⟫_ℂ‖).prod ≤
      (V.edges.map fun e : Fin m × Fin m ↦ ‖v e.1‖ * ‖v e.2‖).prod :=
    multiset_prod_map_le V.edges (fun e ↦ ‖⟪v e.1, v e.2⟫_ℂ‖) (fun e ↦ ‖v e.1‖ * ‖v e.2‖)
      (fun _ _ ↦ norm_nonneg _) (fun e _ ↦ norm_inner_le_norm (v e.1) (v e.2))
  have h2 : (V.edges.map fun e : Fin m × Fin m ↦ ‖v e.1‖ * ‖v e.2‖).prod =
      (V.edges.map fun e : Fin m × Fin m ↦ ‖v e.1‖).prod *
        (V.edges.map fun e : Fin m × Fin m ↦ ‖v e.2‖).prod := Multiset.prod_map_mul
  rw [multiset_prod_map_comp V.edges Prod.fst (fun i ↦ ‖v i‖),
    multiset_prod_map_comp V.edges Prod.snd (fun i ↦ ‖v i‖)] at h2
  refine (h0.trans h1).trans (le_of_eq (h2.trans ?_))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [V.mult_snd_eq i, ← pow_add, two_mul]; rfl

/-- Predicate stating that every edge in `V` is a diagonal self-pair `(i, i)`. -/
@[expose] def CycleFactor.isDiagonal {m k : ℕ} (V : CycleFactor m k) : Prop :=
  ∀ e ∈ V.edges, e.1 = e.2

instance {m k : ℕ} (V : CycleFactor m k) : Decidable V.isDiagonal :=
  inferInstanceAs (Decidable (∀ e ∈ V.edges, e.1 = e.2))

theorem CycleFactor.eval_of_isDiagonal {m k : ℕ} {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {V : CycleFactor m k} (hV : V.isDiagonal) (v : Fin m → S) :
    V.eval v = ((∏ i : Fin m, ‖v i‖ ^ (2 * V.mult i) : ℝ) : ℂ) := by
  rw [CycleFactor.eval_def]
  have hmap : V.edges.map (fun e ↦ ⟪v e.1, v e.2⟫_ℂ) =
      (V.edges.map fun e : Fin m × Fin m ↦ ‖v e.1‖ ^ 2).map (algebraMap ℝ ℂ) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun e he ↦ ?_
    change ⟪v e.1, v e.2⟫_ℂ = ((‖v e.1‖ ^ 2 : ℝ) : ℂ)
    rw [← hV e he, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hmap, ← map_multiset_prod (algebraMap ℝ ℂ)
    (V.edges.map fun e : Fin m × Fin m ↦ ‖v e.1‖ ^ 2)]
  exact congrArg (algebraMap ℝ ℂ)
    ((multiset_prod_map_comp V.edges Prod.fst (fun i ↦ ‖v i‖ ^ 2)).trans
      (Finset.prod_congr rfl fun i _ ↦ (pow_mul ‖v i‖ 2 (V.mult i)).symm))

private lemma filter_replicate_eq {α : Type*} (n : ℕ) (a : α)
    (p : α → Prop) [DecidablePred p] :
    (Multiset.replicate n a).filter p = if p a then Multiset.replicate n a else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ]; split_ifs with h <;> simp [h, ih]

private lemma sum_map_finset_univ {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → M) :
    ((Finset.univ : Finset α).val.map f).sum = ∑ a : α, f a := rfl

private lemma card_filter_replicate_pair {m : ℕ} (g : Fin m → ℕ) (x : Fin m) :
    (∑ y : Fin m, ((Multiset.replicate (g y) (y, y)).filter (·.1 = x)).card = g x) ∧
      (∑ y : Fin m, ((Multiset.replicate (g y) (y, y)).filter (·.2 = x)).card = g x) := by
  have h1 : ∀ y : Fin m, ((Multiset.replicate (g y) (y, y)).filter (·.1 = x)).card =
      if y = x then g x else 0 := fun y ↦ by
    rw [filter_replicate_eq]; split_ifs with h <;> [cases h; skip] <;> simp
  have h2 : ∀ y : Fin m, ((Multiset.replicate (g y) (y, y)).filter (·.2 = x)).card =
      if y = x then g x else 0 := fun y ↦ by
    rw [filter_replicate_eq]; split_ifs with h <;> [cases h; skip] <;> simp
  simp [h1, h2]

/-- Construction of a diagonal cycle factor $\prod_i |v_i|^{2 g_i}$ from a multiplicity profile
$g : \mathrm{Fin}\, m \to \mathbb{N}$ summing to $k$. -/
@[expose] def CycleFactor.ofDiag {m k : ℕ} (g : Fin m → ℕ) (hg : ∑ i : Fin m, g i = k) :
    CycleFactor m k where
  edges := Finset.univ.val.bind fun i : Fin m ↦ Multiset.replicate (g i) (i, i)
  card_eq := by rw [Multiset.card_bind, sum_map_finset_univ]; simp [hg]
  balanced x := by
    rw [Multiset.filter_bind, Multiset.card_bind, sum_map_finset_univ,
      Multiset.filter_bind, Multiset.card_bind, sum_map_finset_univ]
    exact (card_filter_replicate_pair g x).1.trans (card_filter_replicate_pair g x).2.symm

theorem CycleFactor.ofDiag_edges {m k : ℕ} (g : Fin m → ℕ) (hg : ∑ i : Fin m, g i = k) :
    (CycleFactor.ofDiag g hg).edges =
      Finset.univ.val.bind fun i : Fin m ↦ Multiset.replicate (g i) (i, i) := rfl

@[simp]
theorem CycleFactor.mult_ofDiag {m k : ℕ} (g : Fin m → ℕ) (hg : ∑ i : Fin m, g i = k)
    (x : Fin m) :
    (CycleFactor.ofDiag g hg).mult x = g x := by
  rw [CycleFactor.mult, CycleFactor.ofDiag_edges, Multiset.filter_bind, Multiset.card_bind,
    sum_map_finset_univ]
  exact (card_filter_replicate_pair g x).1

theorem CycleFactor.isDiagonal_ofDiag {m k : ℕ} (g : Fin m → ℕ) (hg : ∑ i : Fin m, g i = k) :
    (CycleFactor.ofDiag g hg).isDiagonal := by
  intro e he
  rw [CycleFactor.ofDiag_edges, Multiset.mem_bind] at he
  obtain ⟨i, _, hi⟩ := he
  exact (Multiset.mem_replicate.mp hi).2 ▸ rfl

theorem CycleFactor.eq_ofDiag_of_isDiagonal {m k : ℕ} {V : CycleFactor m k}
    (hV : V.isDiagonal) :
    V = CycleFactor.ofDiag V.mult V.sum_mult := by
  ext ⟨a, b⟩
  by_cases hab : a = b
  · subst hab
    have hcount : V.edges.count (a, a) = (V.edges.filter (·.1 = a)).card := by
      rw [Multiset.count_eq_card_filter_eq]
      exact congrArg Multiset.card (Multiset.filter_congr fun e he ↦
        ⟨fun h ↦ (congrArg Prod.fst h).symm, fun h ↦ Prod.ext h.symm (h.symm.trans (hV e he))⟩)
    rw [hcount, CycleFactor.ofDiag_edges, Multiset.count_bind, sum_map_finset_univ]
    simp [Multiset.count_replicate]
    rfl
  · rw [Multiset.count_eq_zero.mpr fun h ↦ hab (hV (a, b) h),
      Multiset.count_eq_zero.mpr fun h ↦ hab ((CycleFactor.isDiagonal_ofDiag _ _) (a, b) h)]

/-- Cyclic successor `(j + 1) mod k` on `Fin k` for arbitrary `k : ℕ`. -/
@[expose] def finNext {k : ℕ} (j : Fin k) : Fin k :=
  ⟨(j.1 + 1) % k, Nat.mod_lt _ j.pos⟩

theorem finNext_def {k : ℕ} (j : Fin k) :
    finNext j = ⟨(j.1 + 1) % k, Nat.mod_lt _ j.pos⟩ := rfl

@[simp, grind =]
theorem finNext_apply {k : ℕ} (j : Fin k) :
    (finNext j).1 = (j.1 + 1) % k := rfl

/-- A valid cycle $\gamma$ for a permutation $\pi \in S_{T r}$: a closed walk of length $k$ in
$\mathrm{Fin}\, T \times \mathrm{Fin}\, r$ visiting block `block j` from relative position
`pos j` to `pos (finNext j)` at each step $j \in \mathrm{Fin}\, k$, whose permuted multiset of
intra-block directed edges is balanced at every vertex. -/
structure ValidCycle (T r k : ℕ) (π : Equiv.Perm (Fin (T * r))) where
  /-- Sequence of block indices visited at each step of the cycle. -/
  block : Fin k → Fin T
  /-- Sequence of relative positions within each visited block. -/
  pos : Fin k → Fin r
  balanced : ∀ x : Fin (T * r),
    ((Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (block j) (pos j), permVertex π (block j) (pos (finNext j)))).filter
      (fun e ↦ e.1 = x)).card =
    ((Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (block j) (pos j), permVertex π (block j) (pos (finNext j)))).filter
      (fun e ↦ e.2 = x)).card

/-- Cycle factor $V_\gamma$ associated to a valid cycle $\gamma$. -/
@[expose] def ValidCycle.toCycleFactor {T r k : ℕ} {π : Equiv.Perm (Fin (T * r))}
    (γ : ValidCycle T r k π) : CycleFactor (T * r) k where
  edges := Finset.univ.val.map fun j : Fin k ↦
    (permVertex π (γ.block j) (γ.pos j), permVertex π (γ.block j) (γ.pos (finNext j)))
  card_eq := by simp
  balanced := γ.balanced

/-- Set $\mathfrak{L}(k) = [T]^k$ of exponent-index tuples $\ell = (\ell_0, \dots, \ell_{k-1})$. -/
abbrev ExpIndex (T k : ℕ) := Fin k → Fin T

/-- Support $N(\ell) \subseteq \mathrm{Fin}\, T$ of distinct block indices appearing in $\ell$. -/
@[expose] def expIndexSupport {T k : ℕ} (ℓ : ExpIndex T k) : Finset (Fin T) :=
  Finset.univ.image ℓ

@[simp, grind =]
theorem mem_expIndexSupport_iff {T k : ℕ} (ℓ : ExpIndex T k) (t : Fin T) :
    t ∈ expIndexSupport ℓ ↔ ∃ j : Fin k, ℓ j = t := by simp [expIndexSupport]

/-- Number $n(\ell) = |N(\ell)|$ of distinct block indices appearing in $\ell$. -/
@[expose] def expIndexCard {T k : ℕ} (ℓ : ExpIndex T k) : ℕ := (expIndexSupport ℓ).card

theorem expIndexCard_le_min {T k : ℕ} (ℓ : ExpIndex T k) :
    expIndexCard ℓ ≤ min T k :=
  le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
    (Finset.card_image_le.trans_eq (by simp))

theorem expIndexCard_pos_of_pos {T k : ℕ} (hk : 0 < k) (ℓ : ExpIndex T k) :
    0 < expIndexCard ℓ :=
  Finset.card_pos.mpr ⟨ℓ ⟨0, hk⟩, (mem_expIndexSupport_iff ℓ _).mpr ⟨⟨0, hk⟩, rfl⟩⟩

/-- Multiplicity of block index $t \in \mathrm{Fin}\, T$ in $\ell : \mathrm{Fin}\, k \to
\mathrm{Fin}\, T$. -/
@[expose] def expIndexMult {T k : ℕ} (ℓ : ExpIndex T k) (t : Fin T) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ ℓ j = t).card

theorem expIndexMult_def {T k : ℕ} (ℓ : ExpIndex T k) (t : Fin T) :
    expIndexMult ℓ t = (Finset.univ.filter fun j : Fin k ↦ ℓ j = t).card := rfl

theorem mem_expIndexSupport_iff_pos_mult {T k : ℕ} (ℓ : ExpIndex T k) (t : Fin T) :
    t ∈ expIndexSupport ℓ ↔ 0 < expIndexMult ℓ t := by
  rw [mem_expIndexSupport_iff, expIndexMult, Finset.card_pos]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩⟩

theorem expIndexMult_eq_zero_of_notMem_support {T k : ℕ} (ℓ : ExpIndex T k) {t : Fin T}
    (ht : t ∉ expIndexSupport ℓ) : expIndexMult ℓ t = 0 := by
  rw [mem_expIndexSupport_iff_pos_mult, not_lt, Nat.le_zero] at ht; exact ht

theorem sum_expIndexMult {T k : ℕ} (ℓ : ExpIndex T k) :
    ∑ t : Fin T, expIndexMult ℓ t = k := by
  simpa [expIndexMult] using (Finset.card_eq_sum_card_fiberwise
    (f := ℓ) (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin T)))
    (fun j _ ↦ Finset.mem_univ (ℓ j))).symm

theorem sum_expIndexMult_support {T k : ℕ} (ℓ : ExpIndex T k) :
    ∑ t ∈ expIndexSupport ℓ, expIndexMult ℓ t = k :=
  (Finset.sum_subset (Finset.subset_univ _) fun _ _ ht ↦
    expIndexMult_eq_zero_of_notMem_support ℓ ht).trans (sum_expIndexMult ℓ)

/-- Set $B(\ell, \pi)$ of cycle factors appearing in
$\mathbb{E}_\Theta[\mathrm{Tr}(\prod_{j=1}^k \mathcal{L}_{\ell_j}^\pi(\Theta))]$. -/
def appearingFactors (T r k : ℕ) (ℓ : ExpIndex T k) (π : Equiv.Perm (Fin (T * r))) :
    Finset (CycleFactor (T * r) k) :=
  Finset.univ.filter fun V ↦
    ∃ pos : Fin k → Fin r,
      (Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) = V.edges

theorem mem_appearingFactors_iff {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (V : CycleFactor (T * r) k) :
    V ∈ appearingFactors T r k ℓ π ↔
      ∃ pos : Fin k → Fin r,
        (Finset.univ.val.map fun j : Fin k ↦
          (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) = V.edges := by
  rw [appearingFactors, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ V)

theorem mem_appearingFactors_iff_validCycle {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (V : CycleFactor (T * r) k) :
    V ∈ appearingFactors T r k ℓ π ↔
      ∃ γ : ValidCycle T r k π, γ.block = ℓ ∧ γ.toCycleFactor = V := by
  rw [mem_appearingFactors_iff]
  refine ⟨fun ⟨pos, hpos⟩ ↦ ⟨⟨ℓ, pos, fun x ↦ ?_⟩, rfl, CycleFactor.ext hpos⟩,
    fun ⟨γ, hγ, hV⟩ ↦ ⟨γ.pos, hγ ▸ hV ▸ rfl⟩⟩
  rw [hpos]; exact V.balanced x

/-- Set $B(\ell) = \bigcup_{\pi \in S_{Tr}} B(\ell, \pi)$ of all cycle factors appearing for
$\ell \in \mathfrak{L}(k)$ across all permutations. -/
def allAppearingFactors (T r k : ℕ) (ℓ : ExpIndex T k) :
    Finset (CycleFactor (T * r) k) :=
  Finset.univ.biUnion fun π : Equiv.Perm (Fin (T * r)) ↦ appearingFactors T r k ℓ π

theorem mem_allAppearingFactors_iff {T r k : ℕ} (ℓ : ExpIndex T k) (V : CycleFactor (T * r) k) :
    V ∈ allAppearingFactors T r k ℓ ↔
      ∃ π : Equiv.Perm (Fin (T * r)), V ∈ appearingFactors T r k ℓ π := by
  rw [allAppearingFactors, Finset.mem_biUnion]
  exact ⟨fun ⟨π, _, h⟩ ↦ ⟨π, h⟩, fun ⟨π, h⟩ ↦ ⟨π, Finset.mem_univ π, h⟩⟩

/-- Element $\Gamma = \{\ell, B(\ell)\} \in \mathcal{G}(k)$ pairing an exp-index $\ell$ with
its appearing factor set $B(\ell)$. -/
@[ext]
structure ExpFactorData (T r k : ℕ) where
  /-- Exponent-index tuple $\ell \in \mathfrak{L}(k)$. -/
  index : ExpIndex T k

instance (T r k : ℕ) : DecidableEq (ExpFactorData T r k) := fun Γ₁ Γ₂ ↦
  decidable_of_iff (Γ₁.index = Γ₂.index) ExpFactorData.ext_iff.symm

instance (T r k : ℕ) : Fintype (ExpFactorData T r k) :=
  Fintype.ofEquiv (ExpIndex T k) ⟨fun ℓ ↦ ⟨ℓ⟩, fun Γ ↦ Γ.index, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Appearing factor set $B(\Gamma) = B(\ell)$ associated to $\Gamma \in \mathcal{G}(k)$. -/
@[expose] def ExpFactorData.factors {T r k : ℕ} (Γ : ExpFactorData T r k) :
    Finset (CycleFactor (T * r) k) := allAppearingFactors T r k Γ.index

/-- Support $N(\Gamma) = N(\ell)$ of distinct block indices in $\Gamma$. -/
@[expose] def ExpFactorData.support {T r k : ℕ} (Γ : ExpFactorData T r k) : Finset (Fin T) :=
  expIndexSupport Γ.index

/-- Number $n(\Gamma) = n(\ell)$ of distinct block indices in $\Gamma$. -/
@[expose] def ExpFactorData.numDistinct {T r k : ℕ} (Γ : ExpFactorData T r k) : ℕ :=
  expIndexCard Γ.index

/-- Factor $V$ appears in $\Gamma$ for permutation $\pi$ ($V \in B(\Gamma, \pi)$). -/
@[expose] def AppearsInForPerm {T r k : ℕ} (V : CycleFactor (T * r) k) (Γ : ExpFactorData T r k)
    (π : Equiv.Perm (Fin (T * r))) : Prop :=
  V ∈ appearingFactors T r k Γ.index π

instance {T r k : ℕ} (V : CycleFactor (T * r) k) (Γ : ExpFactorData T r k) :
    DecidablePred (AppearsInForPerm V Γ) :=
  fun π ↦ inferInstanceAs (Decidable (V ∈ appearingFactors T r k Γ.index π))

/-- Factor $V$ appears in $\Gamma$ ($V \in B(\Gamma)$). -/
@[expose] def AppearsIn {T r k : ℕ} (V : CycleFactor (T * r) k) (Γ : ExpFactorData T r k) : Prop :=
  V ∈ Γ.factors

theorem appearsIn_iff_exists_perm {T r k : ℕ} (V : CycleFactor (T * r) k)
    (Γ : ExpFactorData T r k) :
    AppearsIn V Γ ↔ ∃ π : Equiv.Perm (Fin (T * r)), AppearsInForPerm V Γ π := by
  rw [AppearsIn, ExpFactorData.factors, mem_allAppearingFactors_iff Γ.index V]; rfl

/-- Necessary conditions for a valid cycle $\gamma$ to generate a factor in $B(\Gamma, \pi)$:
- every edge lies within a single partition cell $\mathcal{V}_t^\pi$ with $t \in N(\Gamma)$,
  each cell $\mathcal{V}_t^\pi$ is vertex-balanced, and $N(V_\gamma)$ meets $\mathcal{V}_t^\pi$
  iff $t \in N(\Gamma)$;
- transitions between consecutive steps $j$ and `finNext j` connect vertices with equal
  relative position under $\pi^{-1}$ (and equal residue modulo $r$). -/
theorem constraints_cycle {T r k : ℕ} (π : Equiv.Perm (Fin (T * r)))
    (Γ : ExpFactorData T r k) {γ : ValidCycle T r k π} (hγ : γ.block = Γ.index) :
    (∀ e ∈ γ.toCycleFactor.edges,
        permBlock π e.1 = permBlock π e.2 ∧ permBlock π e.1 ∈ Γ.support) ∧
      (∀ t : Fin T, ∀ x : Fin (T * r),
        ((γ.toCycleFactor.edges.filter
            (fun e ↦ e.1 ∈ partitionSet π t ∧ e.2 ∈ partitionSet π t)).filter (·.1 = x)).card =
        ((γ.toCycleFactor.edges.filter
            (fun e ↦ e.1 ∈ partitionSet π t ∧ e.2 ∈ partitionSet π t)).filter (·.2 = x)).card) ∧
      (∀ t : Fin T, (γ.toCycleFactor.support ∩ partitionSet π t).Nonempty ↔ t ∈ Γ.support) ∧
      (∀ j : Fin k,
        let w := permVertex π (γ.block j) (γ.pos (finNext j))
        let u := permVertex π (γ.block (finNext j)) (γ.pos (finNext j))
        w ∈ γ.toCycleFactor.support ∧ u ∈ γ.toCycleFactor.support ∧
          permPos π w = permPos π u ∧
          (π.symm w).1 % r = (π.symm u).1 % r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [ValidCycle.toCycleFactor, Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and] at he
    obtain ⟨j, rfl⟩ := he
    exact ⟨by simp, by
      rw [permBlock_permVertex, hγ]
      exact (mem_expIndexSupport_iff _ _).mpr ⟨j, rfl⟩⟩
  · intro t x
    have hfilt : γ.toCycleFactor.edges.filter
        (fun e ↦ e.1 ∈ partitionSet π t ∧ e.2 ∈ partitionSet π t) =
        γ.toCycleFactor.edges.filter (fun e ↦ permBlock π e.1 = t) := by
      refine Multiset.filter_congr fun e he ↦ ?_
      dsimp only [ValidCycle.toCycleFactor] at he
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp he
      simp [mem_partitionSet_iff]
    rw [hfilt, Multiset.filter_filter, Multiset.filter_filter]
    by_cases hx : permBlock π x = t
    · have h1 : γ.toCycleFactor.edges.filter (fun e ↦ e.1 = x ∧ permBlock π e.1 = t) =
          γ.toCycleFactor.edges.filter (·.1 = x) :=
        Multiset.filter_congr fun e _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx⟩⟩
      have h2 : γ.toCycleFactor.edges.filter (fun e ↦ e.2 = x ∧ permBlock π e.1 = t) =
          γ.toCycleFactor.edges.filter (·.2 = x) := by
        refine Multiset.filter_congr fun e he ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        dsimp only [ValidCycle.toCycleFactor] at he
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp he
        simpa [hx] using congrArg (permBlock π) h
      rw [h1, h2]
      exact γ.toCycleFactor.balanced x
    · have h1 : γ.toCycleFactor.edges.filter (fun e ↦ e.1 = x ∧ permBlock π e.1 = t) = 0 :=
        Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦
          hx ((Multiset.mem_filter.mp he).2.1 ▸ (Multiset.mem_filter.mp he).2.2)
      have h2 : γ.toCycleFactor.edges.filter (fun e ↦ e.2 = x ∧ permBlock π e.1 = t) = 0 :=
        Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦ by
          obtain ⟨hemem, he2, hbt⟩ := Multiset.mem_filter.mp he
          dsimp only [ValidCycle.toCycleFactor] at hemem
          obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hemem
          simp only [permBlock_permVertex] at hbt he2
          exact hx (he2 ▸ (by simpa using hbt))
      rw [h1, h2]
  · intro t
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ht ↦ ?_⟩
    · rw [Finset.mem_inter, mem_partitionSet_iff, CycleFactor.mem_support_iff_exists_fst] at hx
      obtain ⟨⟨b, hb⟩, rfl⟩ := hx
      dsimp only [ValidCycle.toCycleFactor] at hb
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hb
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hj
      rw [permBlock_permVertex, hγ]
      exact (mem_expIndexSupport_iff Γ.index _).mpr ⟨j, rfl⟩
    · obtain ⟨j, hj⟩ := (mem_expIndexSupport_iff Γ.index t).mp ht
      let u := permVertex π (γ.block j) (γ.pos j)
      have hedge : (u, permVertex π (γ.block j) (γ.pos (finNext j))) ∈ γ.toCycleFactor.edges := by
        dsimp only [ValidCycle.toCycleFactor]
        exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      exact ⟨u, Finset.mem_inter.mpr
        ⟨(γ.toCycleFactor.mem_support_iff_exists_fst u).mpr ⟨_, hedge⟩,
          by rw [mem_partitionSet_iff, permBlock_permVertex, hγ, hj]⟩⟩
  · intro j
    dsimp only
    have hedge1 : (permVertex π (γ.block j) (γ.pos j),
        permVertex π (γ.block j) (γ.pos (finNext j))) ∈ γ.toCycleFactor.edges := by
      dsimp only [ValidCycle.toCycleFactor]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hedge2 : (permVertex π (γ.block (finNext j)) (γ.pos (finNext j)),
        permVertex π (γ.block (finNext j)) (γ.pos (finNext (finNext j)))) ∈
        γ.toCycleFactor.edges := by
      dsimp only [ValidCycle.toCycleFactor]
      exact Multiset.mem_map.mpr ⟨finNext j, Finset.mem_univ (finNext j), rfl⟩
    exact ⟨(γ.toCycleFactor.mem_support_iff_exists_snd _).mpr ⟨_, hedge1⟩,
      (γ.toCycleFactor.mem_support_iff_exists_fst _).mpr ⟨_, hedge2⟩, by simp,
      by rw [← permPos_eq_iff_mod_eq]; simp⟩

/-- If $V \in B(\ell)$ satisfies $n(V) = n(\ell)$, then every edge in $V$ is diagonal and
$V(v) = \prod_{i \in N(V)} \|v_i\|^{2 k_i}$. -/
theorem diagonal_of_appearsIn_of_numDistinct_eq {T r k : ℕ} {ℓ : ExpIndex T k}
    {V : CycleFactor (T * r) k} (hV : V ∈ allAppearingFactors T r k ℓ)
    (hcard : V.numDistinct = expIndexCard ℓ) :
    V.isDiagonal ∧
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (v : Fin (T * r) → S),
        V.eval v = ((∏ i ∈ V.support, ‖v i‖ ^ (2 * V.mult i) : ℝ) : ℂ) := by
  obtain ⟨π, hVmem⟩ := (mem_allAppearingFactors_iff ℓ V).mp hV
  obtain ⟨γ, hγ, hVeq⟩ := (mem_appearingFactors_iff_validCycle ℓ π V).mp hVmem
  subst hVeq
  have hcon := constraints_cycle π ⟨ℓ⟩ hγ
  have hmaps : Set.MapsTo (permBlock π)
      (γ.toCycleFactor.support : Set (Fin (T * r))) (expIndexSupport ℓ) := fun x hx ↦ by
    obtain ⟨b, hb⟩ := (γ.toCycleFactor.mem_support_iff_exists_fst x).mp hx
    exact (hcon.1 (x, b) hb).2
  have hsurj : Set.SurjOn (permBlock π)
      (γ.toCycleFactor.support : Set (Fin (T * r))) (expIndexSupport ℓ) := fun t ht ↦ by
    obtain ⟨x, hx⟩ := (hcon.2.2.1 t).mpr ht
    rw [Finset.mem_inter, mem_partitionSet_iff] at hx
    exact ⟨x, hx.1, hx.2⟩
  have hinj : Set.InjOn (permBlock π) (γ.toCycleFactor.support : Set (Fin (T * r))) :=
    Finset.injOn_of_surjOn_of_card_le (permBlock π) hmaps hsurj
      (by simpa [CycleFactor.numDistinct, expIndexCard] using hcard.le)
  have hdiag : γ.toCycleFactor.isDiagonal := fun e he ↦ by
    obtain ⟨ha, hb⟩ := γ.toCycleFactor.mem_support_of_mem_edges he
    exact hinj ha hb (hcon.1 e he).1
  refine ⟨hdiag, fun v ↦ ?_⟩
  rw [γ.toCycleFactor.eval_of_isDiagonal hdiag]
  congr 1; symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [γ.toCycleFactor.mult_eq_zero_of_notMem_support hi, mul_zero, pow_zero]

end CycleFactorsAndValidCycles

/-! ### Stirling Numbers, Maximal Connected Subcycles, and Permutation Probabilities -/

section StirlingAndCycleProbabilities

private lemma card_surjective_fin (d n : ℕ) :
    Fintype.card { f : Fin d → Fin n // Function.Surjective f } = n ! * Nat.stirlingSecond d n := by
  simpa using (Fintype.card_surjective (α := Fin d) (β := Fin n))

/-- Alternating binomial sum formula: for $d \ge 1$ and $n \ge 0$,
$n! \genfrac{\{}{\}}{0pt}{}{d}{n} = \sum_{j=0}^{n-1} (-1)^j (n - j)^d \binom{n}{j}$. -/
theorem factorial_mul_stirlingSecond_eq_sum {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((n ! * Nat.stirlingSecond d n : ℕ) : ℤ) =
      ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * ((n - j : ℕ) : ℤ) ^ d * (Nat.choose n j : ℤ) := by
  rw [Nat.factorial_mul_stirlingSecond_eq_alternating_sum d n]
  cases n with
  | zero => obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd; simp
  | succ m =>
    rw [Finset.sum_range_succ'
      (fun j ↦ (-1 : ℤ) ^ (m + 1 - j) * ((m + 1).choose j : ℤ) * ((j : ℕ) : ℤ) ^ d) (m + 1)]
    have hzero : (-1 : ℤ) ^ (m + 1 - 0) * ((m + 1).choose 0 : ℤ) * ((0 : ℕ) : ℤ) ^ d = 0 := by
      simp [Nat.ne_of_gt hd]
    rw [hzero, add_zero, ← Finset.sum_range_reflect
      (fun j ↦ (-1 : ℤ) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℤ) *
        ((j + 1 : ℕ) : ℤ) ^ d) (m + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : m + 1 - (m - j + 1) = j := by omega
    have hsub2 : m + 1 - j = m - j + 1 := by omega
    have hch : (m + 1).choose (m - j + 1) = (m + 1).choose j := by
      rw [← Nat.choose_symm (by omega : j ≤ m + 1), hsub2]
    rw [Nat.add_sub_cancel m 1, hsub1, hch, ← hsub2]; ring

/-- Upper bound $\genfrac{\{}{\}}{0pt}{}{d}{n} \le \frac{n^d}{n!}$. -/
theorem stirlingSecond_le_pow_div_factorial (d n : ℕ) :
    (Nat.stirlingSecond d n : ℝ) ≤ (n : ℝ) ^ d / (n ! : ℝ) := by
  rcases lt_or_ge d n with hlt | hle
  · rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero]
    exact div_nonneg (pow_nonneg (Nat.cast_nonneg n) d) (Nat.cast_nonneg (n !))
  · have hmul : Nat.stirlingSecond d n * n ! ≤ n ^ d := by
      have hle_sum := Finset.single_le_sum
        (f := fun j ↦ Nat.stirlingSecond d j * n.descFactorial j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [← Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n d, Nat.descFactorial_self] at hle_sum
      exact hle_sum
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]; exact_mod_cast hmul

/-- Undirected support graph of a cycle factor $V$, whose connected components correspond to the
maximal connected subcycles $\delta_1, \dots, \delta_{d(V)}$ of $V$. -/
@[expose] def cycleFactorGraph {m k : ℕ} (V : CycleFactor m k) : SimpleGraph V.support where
  Adj x y := x ≠ y ∧ ((x.1, y.1) ∈ V.edges ∨ (y.1, x.1) ∈ V.edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Number $d(V)$ of maximal connected subcycles decomposing $V$. -/
@[expose] noncomputable def CycleFactor.numSubcycles {m k : ℕ} (V : CycleFactor m k) : ℕ :=
  Nat.card (cycleFactorGraph V).ConnectedComponent

theorem CycleFactor.numSubcycles_le_numDistinct {m k : ℕ} (V : CycleFactor m k) :
    V.numSubcycles ≤ V.numDistinct := by
  classical
  have hsurj : Function.Surjective (cycleFactorGraph V).connectedComponentMk :=
    fun c ↦ c.induction_on fun x ↦ ⟨x, rfl⟩
  have instFin : Finite (cycleFactorGraph V).ConnectedComponent :=
    Finite.of_surjective (cycleFactorGraph V).connectedComponentMk hsurj
  let instF : Fintype (cycleFactorGraph V).ConnectedComponent := @Fintype.ofFinite _ instFin
  rw [CycleFactor.numSubcycles, @Nat.card_eq_fintype_card _ instF]
  exact (@Fintype.card_le_of_surjective V.support (cycleFactorGraph V).ConnectedComponent
    inferInstance instF (cycleFactorGraph V).connectedComponentMk hsurj).trans_eq
    (Fintype.card_coe V.support)

theorem expIndexCard_le_numSubcycles {T r k : ℕ} {V : CycleFactor (T * r) k}
    {Γ : ExpFactorData T r k} (hV : AppearsIn V Γ) :
    Γ.numDistinct ≤ V.numSubcycles := by
  classical
  obtain ⟨π, hVπ⟩ := (appearsIn_iff_exists_perm V Γ).mp hV
  obtain ⟨γ, hγ, rfl⟩ := (mem_appearingFactors_iff_validCycle Γ.index π V).mp hVπ
  have hcon := constraints_cycle π Γ hγ
  let f : (cycleFactorGraph γ.toCycleFactor).ConnectedComponent → Γ.support :=
    SimpleGraph.ConnectedComponent.lift
      (fun x ↦ ⟨permBlock π x.1, by
        obtain ⟨b, hb⟩ := (γ.toCycleFactor.mem_support_iff_exists_fst x.1).mp x.2
        exact (hcon.1 (x.1, b) hb).2⟩)
      fun {x y} p hp ↦ by
        clear hp
        induction p with
        | nil => rfl
        | cons hadj _ ih =>
          refine Eq.trans ?_ ih
          rcases hadj.2 with hxy | hyx
          · exact Subtype.ext (hcon.1 _ hxy).1
          · exact Subtype.ext (hcon.1 _ hyx).1.symm
  have hsurj : Function.Surjective f := fun ⟨t, ht⟩ ↦ by
    obtain ⟨x, hx⟩ := (hcon.2.2.1 t).mpr ht
    rw [Finset.mem_inter, mem_partitionSet_iff] at hx
    exact ⟨(cycleFactorGraph γ.toCycleFactor).connectedComponentMk ⟨x, hx.1⟩, Subtype.ext hx.2⟩
  have instFin : Finite (cycleFactorGraph γ.toCycleFactor).ConnectedComponent :=
    Finite.of_surjective (cycleFactorGraph γ.toCycleFactor).connectedComponentMk
      fun c ↦ c.induction_on fun x ↦ ⟨x, rfl⟩
  let instF : Fintype (cycleFactorGraph γ.toCycleFactor).ConnectedComponent :=
    @Fintype.ofFinite _ instFin
  rw [CycleFactor.numSubcycles, @Nat.card_eq_fintype_card _ instF]
  exact (Fintype.card_coe Γ.support).symm.trans_le
    (@Fintype.card_le_of_surjective (cycleFactorGraph γ.toCycleFactor).ConnectedComponent Γ.support
      instF inferInstance f hsurj)

/-- Multinomial coefficient $\binom{k}{\mathbf{k}(\ell)}$ of the block-index multiplicities of
$\ell \in \mathfrak{L}(k)$. -/
@[expose] def expIndexMultinomial {T k : ℕ} (ℓ : ExpIndex T k) : ℕ :=
  Nat.multinomial (expIndexSupport ℓ) (expIndexMult ℓ)

theorem prod_factorial_expIndexMult_mul_multinomial {T k : ℕ} (ℓ : ExpIndex T k) :
    (∏ t ∈ expIndexSupport ℓ, (expIndexMult ℓ t)!) * expIndexMultinomial ℓ = k ! := by
  rw [expIndexMultinomial, Nat.multinomial_spec (expIndexSupport ℓ) (expIndexMult ℓ),
    sum_expIndexMult_support]

/-- Distinct positive block-index multiplicities occurring in $\ell$. -/
@[expose] def metaMultFinset {T k : ℕ} (ℓ : ExpIndex T k) : Finset ℕ :=
  (expIndexSupport ℓ).image (expIndexMult ℓ)

/-- Meta-multiplicity $z_m(\ell)$: number of block indices $t \in N(\ell)$ having multiplicity
$m$ in $\ell$. -/
@[expose] def metaMult {T k : ℕ} (ℓ : ExpIndex T k) (m : ℕ) : ℕ :=
  ((expIndexSupport ℓ).filter fun t ↦ expIndexMult ℓ t = m).card

/-- Multinomial coefficient $\binom{n(\ell)}{\mathbf{z}(\ell)}$ of the meta-multiplicities. -/
@[expose] def metaMultinomial {T k : ℕ} (ℓ : ExpIndex T k) : ℕ :=
  Nat.multinomial (metaMultFinset ℓ) (metaMult ℓ)

theorem prod_factorial_metaMult_mul_metaMultinomial {T k : ℕ} (ℓ : ExpIndex T k) :
    (∏ m ∈ metaMultFinset ℓ, (metaMult ℓ m)!) * metaMultinomial ℓ = (expIndexCard ℓ)! := by
  rw [metaMultinomial, Nat.multinomial_spec (metaMultFinset ℓ) (metaMult ℓ)]
  have hsum : ∑ m ∈ metaMultFinset ℓ, metaMult ℓ m = expIndexCard ℓ := by
    simpa [metaMult, expIndexCard] using (Finset.card_eq_sum_card_fiberwise
      (f := expIndexMult ℓ) (s := expIndexSupport ℓ) (t := metaMultFinset ℓ)
      (fun t ht ↦ Finset.mem_image_of_mem _ ht)).symm
  rw [hsum]

/-- Uniform probability $\mathbb{P}_{\pi \sim \mathrm{Unif}(S_m)}[P(\pi)]$ on $S_m$. -/
@[expose] def permProb {m : ℕ} (P : Equiv.Perm (Fin m) → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / ((m !) : ℝ)

theorem permProb_def {m : ℕ} (P : Equiv.Perm (Fin m) → Prop) [DecidablePred P] :
    permProb P = ((Finset.univ.filter P).card : ℝ) / ((m !) : ℝ) := rfl

private lemma card_perm_comp_eq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    Fintype.card { σ : Equiv.Perm α // ∀ a, f (σ a) = f a } =
      ∏ b ∈ Finset.univ.image f, (Finset.univ.filter fun a ↦ f a = b).card ! := by
  classical
  let e : α ≃ Σ b : Finset.univ.image f, { a : α // f a = b.1 } :=
    { toFun := fun a ↦ ⟨⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩, ⟨a, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨b, hb⟩, ⟨a, ha⟩⟩; obtain rfl : b = f a := ha.symm; rfl }
  let Φ : { σ : Equiv.Perm α // ∀ a, f (σ a) = f a } ≃
      ∀ b : Finset.univ.image f, Equiv.Perm { a : α // f a = b.1 } :=
    { toFun := fun ⟨σ, hσ⟩ b ↦
        { toFun := fun ⟨a, ha⟩ ↦ ⟨σ a, ha ▸ hσ a⟩
          invFun := fun ⟨a, ha⟩ ↦ ⟨σ.symm a, by
            have h := hσ (σ.symm a); rw [Equiv.apply_symm_apply] at h; exact h.symm.trans ha⟩
          left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply σ a)
          right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply σ a) }
      invFun := fun τ ↦
        ⟨(Equiv.permCongr e.symm) (Equiv.sigmaCongrRight τ), fun a ↦ by
          change f (e.symm ((Equiv.sigmaCongrRight τ) (e a))) = f a
          have he : e a = ⟨⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩, ⟨a, rfl⟩⟩ := rfl
          rw [he, Equiv.sigmaCongrRight_apply]
          exact ((τ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩) ⟨a, rfl⟩).2⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext a; rfl
      right_inv := fun τ ↦ by
        ext b ⟨a, ha⟩
        have hb : (⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ :
            Finset.univ.image f) = b := Subtype.ext ha
        change (e.symm ((Equiv.sigmaCongrRight τ) (e a))) = (τ b ⟨a, ha⟩).1
        have he : e a = ⟨⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩, ⟨a, rfl⟩⟩ := rfl
        rw [he, Equiv.sigmaCongrRight_apply]
        obtain rfl : b = ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ := hb.symm
        rfl }
  rw [Fintype.card_congr Φ, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_subtype]
  rw [← Finset.prod_coe_sort (Finset.univ.image f)
    (fun b ↦ (Finset.univ.filter fun a ↦ f a = b).card !)]

private def resPerm {m : ℕ} (S : Finset (Fin m)) (π : Equiv.Perm (Fin m)) : S ↪ Fin m :=
  ⟨fun x ↦ π.symm x.1, fun _ _ h ↦ Subtype.ext (π.symm.injective h)⟩

@[simp]
private lemma resPerm_apply {m : ℕ} (S : Finset (Fin m)) (π : Equiv.Perm (Fin m)) (x : S) :
    resPerm S π x = π.symm x.1 := rfl

private noncomputable def extendEmbedPerm {m : ℕ} (S : Finset (Fin m)) (ι : S ↪ Fin m) :
    Equiv.Perm (Fin m) :=
  let complE := Fintype.equivOfCardEq
    (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, Finset.card_image_of_injective _ ι.injective,
      Finset.card_univ, Fintype.card_coe] :
      Fintype.card { x : Fin m // x ∉ S } =
        Fintype.card { y : Fin m // y ∉ Finset.univ.image ι })
  let g : Fin m → Fin m := fun x ↦ if hx : x ∈ S then ι ⟨x, hx⟩ else (complE ⟨x, hx⟩).1
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
    change (if hx : x₁ ∈ S then ι ⟨x₁, hx⟩ else (complE ⟨x₁, hx⟩).1) =
      (if hx : x₂ ∈ S then ι ⟨x₂, hx⟩ else (complE ⟨x₂, hx⟩).1) at h
    by_cases hx₁ : x₁ ∈ S <;> by_cases hx₂ : x₂ ∈ S
    · rw [dite_eq_left hx₁, dite_eq_left hx₂] at h; exact congrArg Subtype.val (ι.injective h)
    · rw [dite_eq_left hx₁, dite_eq_right hx₂] at h
      exact absurd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x₁, hx₁⟩ : S)))
        (complE ⟨x₂, hx₂⟩).2
    · rw [dite_eq_right hx₁, dite_eq_left hx₂] at h
      exact absurd (h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x₂, hx₂⟩ : S)))
        (complE ⟨x₁, hx₁⟩).2
    · rw [dite_eq_right hx₁, dite_eq_right hx₂] at h
      exact congrArg Subtype.val (complE.injective (Subtype.ext h))
  (Equiv.ofBijective g hbij).symm

private lemma resPerm_extendEmbedPerm {m : ℕ} (S : Finset (Fin m)) (ι : S ↪ Fin m) :
    resPerm S (extendEmbedPerm S ι) = ι := by
  ext x; simp [extendEmbedPerm]

private lemma card_fiber_resPerm_eq {m : ℕ} (S : Finset (Fin m)) (ι : S ↪ Fin m) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ resPerm S π = ι).card =
      (m - S.card)! := by
  classical
  let π₀ := extendEmbedPerm S ι
  have hπ₀ : resPerm S π₀ = ι := resPerm_extendEmbedPerm S ι
  have hfix : ∀ π : Equiv.Perm (Fin m), resPerm S π = ι → ∀ x ∈ S, (π₀.symm.trans π) x = x := by
    intro π hπ x hx
    have e1 : π.symm x = ι ⟨x, hx⟩ := by simpa using DFunLike.congr_fun hπ ⟨x, hx⟩
    have e0 : π₀.symm x = ι ⟨x, hx⟩ := by simpa using DFunLike.congr_fun hπ₀ ⟨x, hx⟩
    rw [Equiv.trans_apply, e0, ← e1, Equiv.apply_symm_apply]
  have hfix' : ∀ π : Equiv.Perm (Fin m), resPerm S π = ι → ∀ x ∈ S, (π.symm.trans π₀) x = x := by
    intro π hπ x hx
    have e1 : π.symm x = ι ⟨x, hx⟩ := by simpa using DFunLike.congr_fun hπ ⟨x, hx⟩
    have e0 : π₀.symm x = ι ⟨x, hx⟩ := by simpa using DFunLike.congr_fun hπ₀ ⟨x, hx⟩
    rw [Equiv.trans_apply, e1, ← e0, Equiv.apply_symm_apply]
  let Φ : { π : Equiv.Perm (Fin m) // resPerm S π = ι } ≃
      Equiv.Perm { x : Fin m // x ∉ S } :=
    { toFun := fun ⟨π, hπ⟩ ↦
        { toFun := fun ⟨y, hy⟩ ↦ ⟨(π₀.symm.trans π) y, fun hmem ↦
            hy ((π₀.symm.trans π).injective (hfix π hπ _ hmem) ▸ hmem)⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨(π.symm.trans π₀) y, fun hmem ↦
            hy ((π.symm.trans π₀).injective (hfix' π hπ _ hmem) ▸ hmem)⟩
          left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp [Equiv.trans_apply])
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp [Equiv.trans_apply]) }
      invFun := fun τ ↦
        let g : Fin m → Fin m := fun x ↦ if hx : x ∈ S then x else (τ ⟨x, hx⟩).1
        have hbij : Function.Bijective g := by
          refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
          change (if hx : x₁ ∈ S then x₁ else (τ ⟨x₁, hx⟩).1) =
            (if hx : x₂ ∈ S then x₂ else (τ ⟨x₂, hx⟩).1) at h
          by_cases hx₁ : x₁ ∈ S <;> by_cases hx₂ : x₂ ∈ S
          · rw [dite_eq_left hx₁, dite_eq_left hx₂] at h; exact h
          · rw [dite_eq_left hx₁, dite_eq_right hx₂] at h
            exact absurd (h ▸ hx₁) (τ ⟨x₂, hx₂⟩).2
          · rw [dite_eq_right hx₁, dite_eq_left hx₂] at h
            exact absurd (h.symm ▸ hx₂) (τ ⟨x₁, hx₁⟩).2
          · rw [dite_eq_right hx₁, dite_eq_right hx₂] at h
            exact congrArg Subtype.val (τ.injective (Subtype.ext h))
        let σ := Equiv.ofBijective g hbij
        ⟨π₀.trans σ, by
          ext ⟨x, hx⟩
          have hs : σ.symm x = x :=
            (Equiv.symm_apply_eq σ).mpr
              ((Equiv.ofBijective_apply g hbij x).trans (dite_eq_left hx)).symm
          have h0 : π₀.symm x = ι ⟨x, hx⟩ := by simpa using DFunLike.congr_fun hπ₀ ⟨x, hx⟩
          simp [hs, h0]⟩
      left_inv := fun ⟨π, hπ⟩ ↦ by
        ext z; simp only [Equiv.trans_apply, Equiv.ofBijective_apply]
        split_ifs with hz
        · have e1 : π.symm (π₀ z) = ι ⟨π₀ z, hz⟩ := by simpa using DFunLike.congr_fun hπ ⟨π₀ z, hz⟩
          have e0 : π₀.symm (π₀ z) = ι ⟨π₀ z, hz⟩ := by
            simpa using DFunLike.congr_fun hπ₀ ⟨π₀ z, hz⟩
          rw [Equiv.symm_apply_apply] at e0
          exact congrArg Fin.val ((Equiv.symm_apply_eq π).mp (e1.trans e0.symm))
        · simp
      right_inv := fun τ ↦ by
        refine Equiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext ?_
        change (if hx : π₀ (π₀.symm y) ∈ S then π₀ (π₀.symm y) else (τ ⟨π₀ (π₀.symm y), hx⟩).1) =
          (τ ⟨y, hy⟩).1
        rw [Equiv.apply_symm_apply, dite_eq_right hy] }
  rw [← Fintype.card_subtype, Fintype.card_congr Φ, Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma card_fiber_resPerm_le {m : ℕ} (S : Finset (Fin m)) (ι : S ↪ Fin m) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ resPerm S π = ι).card ≤ (m - S.card)! :=
  (card_fiber_resPerm_eq S ι).le

private def diagCycleFactor (T r k : ℕ) (π : Equiv.Perm (Fin (T * r)))
    (ℓ : ExpIndex T k) (q : Fin r) : CycleFactor (T * r) k where
  edges := Finset.univ.val.map fun j : Fin k ↦ (permVertex π (ℓ j) q, permVertex π (ℓ j) q)
  card_eq := by simp
  balanced x := by rw [Multiset.filter_map, Multiset.filter_map]; rfl

private lemma diagCycleFactor_isDiagonal (T r k : ℕ) (π : Equiv.Perm (Fin (T * r)))
    (ℓ : ExpIndex T k) (q : Fin r) : (diagCycleFactor T r k π ℓ q).isDiagonal := by
  intro e he; dsimp only [diagCycleFactor] at he
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp he; rfl

private lemma diagCycleFactor_mult_permVertex (T r k : ℕ) (π : Equiv.Perm (Fin (T * r)))
    (ℓ : ExpIndex T k) (t : Fin T) (q : Fin r) :
    (diagCycleFactor T r k π ℓ q).mult (permVertex π t q) = expIndexMult ℓ t := by
  rw [CycleFactor.mult, diagCycleFactor, Multiset.filter_map, Multiset.card_map, expIndexMult]
  change (Finset.univ.val.filter fun j : Fin k ↦ permVertex π (ℓ j) q = permVertex π t q).card =
    (Finset.univ.val.filter fun j : Fin k ↦ ℓ j = t).card
  congr 2; ext j
  exact ⟨fun h ↦ congrArg Prod.fst (@permVertex_injective T r π (ℓ j, q) (t, q) h),
    fun h ↦ congrArg (fun x ↦ permVertex π x q) h⟩

private lemma iterate_finNext_val {k : ℕ} (n : ℕ) (j : Fin k) :
    (finNext^[n] j).1 = (j.1 + n) % k := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((finNext^[n] j).1 + 1) % k = (j.1 + (n + 1)) % k
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma appearsInForPerm_iff_exists_diagCycleFactor {T r k : ℕ} (hk : 1 ≤ k)
    {V : CycleFactor (T * r) k} (hdiag : V.isDiagonal)
    (Γ : ExpFactorData T r k) (π : Equiv.Perm (Fin (T * r))) :
    AppearsInForPerm V Γ π ↔ ∃ q : Fin r, diagCycleFactor T r k π Γ.index q = V := by
  rw [AppearsInForPerm, mem_appearingFactors_iff]
  refine ⟨fun ⟨pos, hpos⟩ ↦ ⟨pos ⟨0, hk⟩, CycleFactor.ext ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨fun _ ↦ q, congrArg CycleFactor.edges hq⟩⟩
  have hconst : ∀ j : Fin k, pos j = pos ⟨0, hk⟩ := by
    have hstep : ∀ n : ℕ, pos (finNext^[n] ⟨0, hk⟩) = pos ⟨0, hk⟩ := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set j := finNext^[n] ⟨0, hk⟩
        have hedge : (permVertex π (Γ.index j) (pos j),
            permVertex π (Γ.index j) (pos (finNext j))) ∈ V.edges := by
          rw [← hpos]; exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hp : permVertex π (Γ.index j) (pos j) =
            permVertex π (Γ.index j) (pos (finNext j)) := hdiag _ hedge
        exact (congrArg Prod.snd (@permVertex_injective T r π
          (Γ.index j, pos j) (Γ.index j, pos (finNext j)) hp)).symm.trans ih
    intro j
    have hj : finNext^[j.1] ⟨0, hk⟩ = j := by
      ext; rw [iterate_finNext_val j.1 ⟨0, hk⟩, zero_add, Nat.mod_eq_of_lt j.2]
    exact hj ▸ hstep j.1
  simpa [diagCycleFactor, hconst] using hpos

private lemma appearsInForPerm_congr_resPerm {T r k : ℕ}
    {V : CycleFactor (T * r) k} {Γ : ExpFactorData T r k}
    {π₁ π₂ : Equiv.Perm (Fin (T * r))} (hres : resPerm V.support π₁ = resPerm V.support π₂) :
    AppearsInForPerm V Γ π₁ ↔ AppearsInForPerm V Γ π₂ := by
  suffices h : ∀ {π π' : Equiv.Perm (Fin (T * r))},
      resPerm V.support π = resPerm V.support π' →
      AppearsInForPerm V Γ π → AppearsInForPerm V Γ π' from ⟨h hres, h hres.symm⟩
  intro π π' hpp hπ
  rw [AppearsInForPerm, mem_appearingFactors_iff] at hπ ⊢
  obtain ⟨pos, hpos⟩ := hπ
  refine ⟨pos, hpos ▸ Multiset.map_congr rfl fun j _ ↦ ?_⟩
  have hmem : (permVertex π (Γ.index j) (pos j),
      permVertex π (Γ.index j) (pos (finNext j))) ∈ V.edges :=
    hpos ▸ Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  obtain ⟨h1, h2⟩ := V.mem_support_of_mem_edges hmem
  have hp : ∀ {x : Fin (T * r)} (hx : x ∈ V.support), π'.symm x = π.symm x := fun hx ↦
    (congrArg (fun f : V.support ↪ Fin (T * r) ↦ f ⟨_, hx⟩) hpp).symm
  have hp1 : π'.symm (π (cycleBlockEquiv T r (Γ.index j, pos j))) =
      cycleBlockEquiv T r (Γ.index j, pos j) := by simpa [permVertex] using hp h1
  have hp2 : π'.symm (π (cycleBlockEquiv T r (Γ.index j, pos (finNext j)))) =
      cycleBlockEquiv T r (Γ.index j, pos (finNext j)) := by simpa [permVertex] using hp h2
  ext1
  · exact ((Equiv.symm_apply_eq π').mp hp1).symm
  · exact ((Equiv.symm_apply_eq π').mp hp2).symm

/-- Exact permutation probability: when $k \ge 1$, $V \in B(\Gamma)$, and $n(V) = n(\Gamma)$,
$\mathbb{P}_{\pi}[V \in B(\Gamma, \pi)] =
\frac{r}{\binom{T r}{n(V)} \binom{n(\Gamma)}{\mathbf{z}(\Gamma)}}$. -/
theorem permProb_appearsInForPerm_eq {T r k : ℕ} (hk : 1 ≤ k)
    {V : CycleFactor (T * r) k} {Γ : ExpFactorData T r k}
    (hV : AppearsIn V Γ) (hcard : V.numDistinct = Γ.numDistinct) :
    permProb (AppearsInForPerm V Γ) =
      (r : ℝ) / ((Nat.choose (T * r) V.numDistinct : ℝ) * (metaMultinomial Γ.index : ℝ)) := by
  classical
  have hdiag : V.isDiagonal := (diagonal_of_appearsIn_of_numDistinct_eq.{0} hV hcard).1
  obtain ⟨π₀, hVπ₀⟩ := (appearsIn_iff_exists_perm V Γ).mp hV
  obtain ⟨q₀, hq₀⟩ := (appearsInForPerm_iff_exists_diagCycleFactor hk hdiag Γ π₀).mp hVπ₀
  have hVpos : V.support.Nonempty := Finset.card_pos.mp (V.numDistinct_pos_of_pos hk)
  let MultBij := { ψ : Γ.support ≃ V.support //
    ∀ t : Γ.support, V.mult (ψ t).1 = expIndexMult Γ.index t.1 }
  let mkBij : ∀ (π : Equiv.Perm (Fin (T * r))) (q : Fin r),
      diagCycleFactor T r k π Γ.index q = V → MultBij := fun π q hq ↦
    let f : Γ.support → V.support := fun t ↦ ⟨permVertex π t.1 q, by
      rw [CycleFactor.mem_support_iff, ← hq, diagCycleFactor_mult_permVertex]
      exact (mem_expIndexSupport_iff_pos_mult Γ.index t.1).mp t.2⟩
    ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun t₁ t₂ h ↦ Subtype.ext (congrArg Prod.fst
        ((permVertex_injective π) (congrArg Subtype.val h) : (t₁.1, q) = (t₂.1, q))),
        by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard.symm⟩),
      fun t ↦ by
        change V.mult (permVertex π t.1 q) = expIndexMult Γ.index t.1
        rw [← hq, diagCycleFactor_mult_permVertex]⟩
  let ψ₀ : MultBij := mkBij π₀ q₀ hq₀
  have hAutCard : Fintype.card MultBij =
      ∏ m ∈ metaMultFinset Γ.index, (metaMult Γ.index m)! := by
    let eAut : MultBij ≃ { σ : Equiv.Perm Γ.support //
        ∀ t : Γ.support, expIndexMult Γ.index (σ t).1 = expIndexMult Γ.index t.1 } :=
      { toFun := fun ⟨ψ, hψ⟩ ↦ ⟨ψ.trans ψ₀.1.symm, fun t ↦ by
          have h0 := ψ₀.2 ((ψ.trans ψ₀.1.symm) t)
          change V.mult (ψ₀.1 (ψ₀.1.symm (ψ t))).1 = _ at h0
          rw [ψ₀.1.apply_symm_apply] at h0; exact h0.symm.trans (hψ t)⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ.trans ψ₀.1, fun t ↦ (ψ₀.2 (σ t)).trans (hσ t)⟩
        left_inv := fun ⟨ψ, _⟩ ↦ by ext t; simp
        right_inv := fun ⟨σ, _⟩ ↦ by ext t; simp }
    rw [Fintype.card_congr eAut, card_perm_comp_eq (fun t : Γ.support ↦ expIndexMult Γ.index t.1)]
    have himg_eq : Finset.univ.image (fun t : Γ.support ↦ expIndexMult Γ.index t.1) =
        metaMultFinset Γ.index := by
      ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, metaMultFinset]
      exact ⟨fun ⟨⟨a, ha⟩, hm⟩ ↦ ⟨a, ha, hm⟩, fun ⟨a, ha, hm⟩ ↦ ⟨⟨a, ha⟩, hm⟩⟩
    rw [himg_eq]
    refine Finset.prod_congr rfl fun m _ ↦ congrArg Nat.factorial (Finset.card_nbij
      (fun t : Γ.support ↦ t.1)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨t.2, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun t ht ↦ ⟨⟨t, (Finset.mem_filter.mp ht).1⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩), rfl⟩)
  let ValidEmbed := { ι : V.support ↪ Fin (T * r) //
    ∃ π : Equiv.Perm (Fin (T * r)), resPerm V.support π = ι ∧ AppearsInForPerm V Γ π }
  let embedOfPair : Fin r × MultBij → ValidEmbed := fun ⟨q, ψ⟩ ↦
    let ι : V.support ↪ Fin (T * r) :=
      ⟨fun x ↦ cycleBlockEquiv T r ((ψ.1.symm x).1, q), fun x₁ x₂ h ↦
        ψ.1.symm.injective (Subtype.ext (congrArg Prod.fst ((cycleBlockEquiv T r).injective h)))⟩
    let π := extendEmbedPerm V.support ι
    have hres : resPerm V.support π = ι := resPerm_extendEmbedPerm V.support ι
    ⟨ι, π, hres, (appearsInForPerm_iff_exists_diagCycleFactor hk hdiag Γ π).mpr ⟨q, by
      rw [CycleFactor.eq_ofDiag_of_isDiagonal (diagCycleFactor_isDiagonal T r k π Γ.index q),
        CycleFactor.eq_ofDiag_of_isDiagonal hdiag]
      congr 1; ext x
      have hmem_iff : ∀ t : Γ.support, permVertex π t.1 q = (ψ.1 t).1 := fun t ↦ by
        have h1 := DFunLike.congr_fun hres (ψ.1 t)
        change π.symm (ψ.1 t).1 = cycleBlockEquiv T r ((ψ.1.symm (ψ.1 t)).1, q) at h1
        rw [ψ.1.symm_apply_apply] at h1; rw [permVertex, ← h1, Equiv.apply_symm_apply]
      have hsum_all : ∑ y ∈ Finset.univ.image (fun t : Γ.support ↦ (ψ.1 t).1),
          (diagCycleFactor T r k π Γ.index q).mult y =
          ∑ y : Fin (T * r), (diagCycleFactor T r k π Γ.index q).mult y := by
        rw [Finset.sum_image (fun t₁ _ t₂ _ h ↦ ψ.1.injective (Subtype.ext h)),
          CycleFactor.sum_mult]
        exact (Finset.sum_congr rfl fun t _ ↦ by
          rw [← hmem_iff t, diagCycleFactor_mult_permVertex]).trans
          ((Finset.sum_coe_sort Γ.support (expIndexMult Γ.index)).trans
            (sum_expIndexMult_support Γ.index))
      by_cases hx : x ∈ V.support
      · obtain ⟨t, ht⟩ := ψ.1.surjective ⟨x, hx⟩
        have htx : (ψ.1 t).1 = x := congrArg Subtype.val ht
        conv_lhs => rw [← htx, ← hmem_iff t, diagCycleFactor_mult_permVertex]
        rw [← ψ.2 t, htx]
      · have hx_not : x ∉ Finset.univ.image (fun t : Γ.support ↦ (ψ.1 t).1) := fun hmem ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hmem; exact hx (ψ.1 t).2
        have hle_sum : ∑ y ∈ insert x (Finset.univ.image fun t : Γ.support ↦ (ψ.1 t).1),
            (diagCycleFactor T r k π Γ.index q).mult y ≤
            ∑ y : Fin (T * r), (diagCycleFactor T r k π Γ.index q).mult y :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        rw [Finset.sum_insert hx_not, hsum_all] at hle_sum
        rw [show (diagCycleFactor T r k π Γ.index q).mult x = 0 by omega,
          V.mult_eq_zero_of_notMem_support hx]⟩⟩
  have hbijE : Function.Bijective embedOfPair := by
    refine ⟨fun ⟨q₁, ψ₁⟩ ⟨q₂, ψ₂⟩ h ↦ ?_, fun ⟨ι, π, hres, hπ⟩ ↦ ?_⟩
    · have hval := congrArg Subtype.val h
      obtain ⟨x₀, hx₀⟩ := hVpos
      have h0 := DFunLike.congr_fun hval ⟨x₀, hx₀⟩
      change cycleBlockEquiv T r ((ψ₁.1.symm ⟨x₀, hx₀⟩).1, q₁) =
        cycleBlockEquiv T r ((ψ₂.1.symm ⟨x₀, hx₀⟩).1, q₂) at h0
      have hq : q₁ = q₂ := congrArg Prod.snd ((cycleBlockEquiv T r).injective h0)
      subst hq; congr 1; ext t
      have ht := DFunLike.congr_fun hval (ψ₁.1 t)
      change cycleBlockEquiv T r ((ψ₁.1.symm (ψ₁.1 t)).1, q₁) =
        cycleBlockEquiv T r ((ψ₂.1.symm (ψ₁.1 t)).1, q₁) at ht
      rw [ψ₁.1.symm_apply_apply] at ht
      have hfst : (ψ₂.1.symm (ψ₁.1 t)).1 = t.1 :=
        (congrArg Prod.fst ((cycleBlockEquiv T r).injective ht)).symm
      exact congrArg Fin.val (congrArg (Subtype.val : V.support → Fin (T * r))
        ((ψ₂.1.apply_symm_apply (ψ₁.1 t)).symm.trans (congrArg ψ₂.1 (Subtype.ext hfst))))
    · obtain ⟨q, hq⟩ := (appearsInForPerm_iff_exists_diagCycleFactor hk hdiag Γ π).mp hπ
      let ψ : MultBij := mkBij π q hq
      refine ⟨(q, ψ), Subtype.ext (Function.Embedding.ext fun x ↦ ?_)⟩
      have hval : π (cycleBlockEquiv T r ((ψ.1.symm x).1, q)) = x.1 :=
        congrArg Subtype.val (ψ.1.apply_symm_apply x)
      rw [← DFunLike.congr_fun hres x]
      exact ((Equiv.symm_apply_eq π).mpr hval.symm).symm
  have hEmbedCard : Fintype.card ValidEmbed =
      r * ∏ m ∈ metaMultFinset Γ.index, (metaMult Γ.index m)! := by
    rw [← Fintype.card_congr (Equiv.ofBijective embedOfPair hbijE), Fintype.card_prod,
      Fintype.card_fin, hAutCard]
  have hPermCard : (Finset.univ.filter (AppearsInForPerm V Γ)).card =
      Fintype.card ValidEmbed * (T * r - V.numDistinct)! := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := resPerm V.support) (s := Finset.univ.filter (AppearsInForPerm V Γ))
      (t := Finset.univ.map ⟨(Subtype.val : ValidEmbed → V.support ↪ Fin (T * r)),
        Subtype.val_injective⟩)
      (fun π hπ ↦ Finset.mem_map.mpr ⟨⟨resPerm V.support π, π, rfl,
        (Finset.mem_filter.mp hπ).2⟩, Finset.mem_univ _, rfl⟩)
    rw [hfib, Finset.sum_map]
    simp only [Finset.filter_filter, Function.Embedding.coeFn_mk]
    have hterm : ∀ ι : ValidEmbed,
        (Finset.univ.filter fun π : Equiv.Perm (Fin (T * r)) ↦
          AppearsInForPerm V Γ π ∧ resPerm V.support π = ι.1).card =
          (T * r - V.numDistinct)! := fun ⟨ι, π₀, hres₀, hπ₀⟩ ↦ by
      change _ = (T * r - V.support.card)!
      rw [← card_fiber_resPerm_eq V.support ι]
      congr 1; ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hres ↦ (appearsInForPerm_congr_resPerm (hres.trans hres₀.symm)).mpr hπ₀
    rw [Finset.sum_congr rfl fun ι _ ↦ hterm ι, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [permProb_def, hPermCard, hEmbedCard]
  have hle_Tr : V.numDistinct ≤ T * r :=
    (Finset.card_le_univ V.support).trans_eq (Fintype.card_fin (T * r))
  have hfac_Tr : (T * r)! =
      Nat.choose (T * r) V.numDistinct * V.numDistinct ! * (T * r - V.numDistinct)! :=
    (Nat.choose_mul_factorial_mul_factorial hle_Tr).symm
  have hfac_V : V.numDistinct ! =
      (∏ m ∈ metaMultFinset Γ.index, (metaMult Γ.index m)!) * metaMultinomial Γ.index := by
    rw [hcard, ExpFactorData.numDistinct, prod_factorial_metaMult_mul_metaMultinomial]
  have hpos_prod : (0 : ℝ) < (∏ m ∈ metaMultFinset Γ.index, ((metaMult Γ.index m)! : ℝ)) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos_sub : (0 : ℝ) < ((T * r - V.numDistinct)! : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [hfac_Tr, hfac_V]; push_cast; field_simp [hpos_prod.ne', hpos_sub.ne']

/-- Upper bound: when $V \in B(\Gamma)$ and $n(V) > n(\Gamma)$,
$\mathbb{P}_{\pi}[V \in B(\Gamma, \pi)] \le
\frac{n(\Gamma)! \genfrac{\{}{\}}{0pt}{}{n(V)}{n(\Gamma)} n(V)^{2(n(\Gamma)-1)}
r^{n(V) - n(\Gamma) + 1}}{\binom{T r}{n(V)} n(V)!}$. -/
theorem permProb_appearsInForPerm_le {T r k : ℕ}
    {V : CycleFactor (T * r) k} {Γ : ExpFactorData T r k}
    (hV : AppearsIn V Γ) (hgt : Γ.numDistinct < V.numDistinct) :
    permProb (AppearsInForPerm V Γ) ≤
      ((Γ.numDistinct ! * Nat.stirlingSecond V.numDistinct Γ.numDistinct : ℕ) : ℝ) *
        (V.numDistinct : ℝ) ^ (2 * (Γ.numDistinct - 1)) *
        (r : ℝ) ^ (V.numDistinct - Γ.numDistinct + 1) /
      ((Nat.choose (T * r) V.numDistinct : ℝ) * ((V.numDistinct !) : ℝ)) := by
  classical
  let d := V.numDistinct
  let l := Γ.numDistinct
  have hdk : d ≤ k := V.numDistinct_le
  have hk : 1 ≤ k := by omega
  have hl_pos : 0 < l := expIndexCard_pos_of_pos hk Γ.index
  have hd_le_Tr : d ≤ T * r := (Finset.card_le_univ V.support).trans_eq (Fintype.card_fin (T * r))
  let ValidEmbed := { ι : V.support ↪ Fin (T * r) //
    ∃ π : Equiv.Perm (Fin (T * r)), resPerm V.support π = ι ∧ AppearsInForPerm V Γ π }
  have hPerm_le : (Finset.univ.filter (AppearsInForPerm V Γ)).card ≤
      Fintype.card ValidEmbed * (T * r - d)! := by
    have hsub : Finset.univ.filter (AppearsInForPerm V Γ) ⊆
        (Finset.univ : Finset ValidEmbed).biUnion
          fun ι ↦ Finset.univ.filter (fun π ↦ resPerm V.support π = ι.1) := fun π hπ ↦
      Finset.mem_biUnion.mpr ⟨⟨resPerm V.support π, π, rfl, (Finset.mem_filter.mp hπ).2⟩,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun ι _ ↦ card_fiber_resPerm_le V.support ι.1).trans_eq
        (by simp [d, CycleFactor.numDistinct])))
  let W_walk : SimpleGraph Γ.support :=
    { Adj := fun t₁ t₂ ↦ t₁ ≠ t₂ ∧ ∃ j : Fin k,
        (Γ.index j = t₁.1 ∧ Γ.index (finNext j) = t₂.1) ∨
        (Γ.index j = t₂.1 ∧ Γ.index (finNext j) = t₁.1)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ h' ↦ h'.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hW_conn : W_walk.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let mkG : Fin k → Γ.support := fun j ↦
      ⟨Γ.index j, (mem_expIndexSupport_iff Γ.index _).mpr ⟨j, rfl⟩⟩
    have hstep : ∀ (n : ℕ) (j : Fin k), W_walk.Reachable (mkG j) (mkG (finNext^[n] j)) := by
      intro n; induction n with
      | zero => intro j; exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro j; rw [Function.iterate_succ_apply']
        refine (ih j).trans ?_
        by_cases heq : mkG (finNext^[n] j) = mkG (finNext (finNext^[n] j))
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨heq, ⟨finNext^[n] j, Or.inl ⟨rfl, rfl⟩⟩⟩
    refine ⟨mkG ⟨0, hk⟩, fun t₂ ↦ ?_⟩
    obtain ⟨j₂, hj₂⟩ := (mem_expIndexSupport_iff Γ.index t₂.1).mp t₂.2
    have ht₂ : t₂ = mkG (finNext^[j₂.1] ⟨0, hk⟩) := Subtype.ext (by
      rw [← hj₂]; congr 1; ext
      rw [iterate_finNext_val j₂.1 ⟨0, hk⟩, zero_add, Nat.mod_eq_of_lt j₂.2])
    exact ht₂ ▸ hstep j₂.1 ⟨0, hk⟩
  obtain ⟨T_walk, hTW, hTree⟩ := hW_conn.exists_isTree_le
  have hT_card : T_walk.edgeFinset.card = l - 1 := by
    have hc := hTree.card_edgeFinset
    rw [Fintype.card_coe] at hc; change T_walk.edgeFinset.card + 1 = l at hc; omega
  let eEquiv : Fin (l - 1) ≃ T_walk.edgeFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  let SurjB := { b : V.support → Γ.support // Function.Surjective b }
  let PairTuple (b : SurjB) := { E : Fin (l - 1) → V.support × V.support //
    ∀ i : Fin (l - 1), s(b.1 (E i).1, b.1 (E i).2) = (eEquiv i).1 }
  let QAssign (b : SurjB) (E : PairTuple b) :=
    { q : V.support → Fin r // ∀ i : Fin (l - 1), q (E.1 i).1 = q (E.1 i).2 }
  have hValid_le : Fintype.card ValidEmbed ≤
      Fintype.card (Σ b : SurjB, Σ E : PairTuple b, QAssign b E) := by
    have hchoice : ∀ ι : ValidEmbed, ∃ p : Σ b : SurjB, Σ E : PairTuple b, QAssign b E,
        ∀ x : V.support, ι.1 x = cycleBlockEquiv T r ((p.1.1 x).1, p.2.2.1 x) := by
      rintro ⟨ι, π, hres, hπ⟩
      rw [AppearsInForPerm, mem_appearingFactors_iff_validCycle] at hπ
      obtain ⟨γ, hγ, hVeq⟩ := hπ
      have hcon := constraints_cycle π Γ hγ
      have hb_mem : ∀ x : V.support, permBlock π x.1 ∈ Γ.support := fun x ↦ by
        obtain ⟨y, hy⟩ := (γ.toCycleFactor.mem_support_iff_exists_fst x.1).mp (hVeq ▸ x.2)
        exact (hcon.1 (x.1, y) hy).2
      let b : SurjB := ⟨fun x ↦ ⟨permBlock π x.1, hb_mem x⟩, fun ⟨t, ht⟩ ↦ by
        obtain ⟨x, hx⟩ := (hcon.2.2.1 t).mpr ht
        rw [Finset.mem_inter, mem_partitionSet_iff] at hx
        exact ⟨⟨x, hVeq ▸ hx.1⟩, Subtype.ext hx.2⟩⟩
      have hE_prop : ∀ e : Sym2 Γ.support, e ∈ T_walk.edgeFinset → ∃ p : V.support × V.support,
          s(b.1 p.1, b.1 p.2) = e ∧ permPos π p.1.1 = permPos π p.2.1 := fun e ↦
        Sym2.inductionOn e fun t₁ t₂ he ↦ by
          rcases (hTW (SimpleGraph.mem_edgeFinset.mp he)).2 with ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
          · obtain ⟨hw, hu, hpos, _⟩ := hcon.2.2.2 j
            let wV : V.support := ⟨permVertex π (γ.block j) (γ.pos (finNext j)), hVeq ▸ hw⟩
            let uV : V.support :=
              ⟨permVertex π (γ.block (finNext j)) (γ.pos (finNext j)), hVeq ▸ hu⟩
            exact ⟨(wV, uV), by
              dsimp only
              rw [show b.1 wV = t₁ from Subtype.ext (by simp [wV, b, hγ, hj1]),
                show b.1 uV = t₂ from Subtype.ext (by simp [uV, b, hγ, hj2])], hpos⟩
          · obtain ⟨hw, hu, hpos, _⟩ := hcon.2.2.2 j
            let wV : V.support := ⟨permVertex π (γ.block j) (γ.pos (finNext j)), hVeq ▸ hw⟩
            let uV : V.support :=
              ⟨permVertex π (γ.block (finNext j)) (γ.pos (finNext j)), hVeq ▸ hu⟩
            exact ⟨(uV, wV), by
              dsimp only
              rw [show b.1 uV = t₁ from Subtype.ext (by simp [uV, b, hγ, hj2]),
                show b.1 wV = t₂ from Subtype.ext (by simp [wV, b, hγ, hj1])], hpos.symm⟩
      choose E hE1 hE2 using fun i : Fin (l - 1) ↦ hE_prop (eEquiv i).1 (eEquiv i).2
      refine ⟨⟨b, ⟨E, hE1⟩, ⟨fun x ↦ permPos π x.1, hE2⟩⟩, fun x ↦ ?_⟩
      rw [← DFunLike.congr_fun hres x]; exact ((cycleBlockEquiv T r).apply_symm_apply _).symm
    choose Φ hΦ using hchoice
    exact Fintype.card_le_of_injective Φ fun ι₁ ι₂ h ↦ by ext x; rw [hΦ ι₁ x, hΦ ι₂ x, h]
  have hB_card : Fintype.card SurjB = l ! * Nat.stirlingSecond d l := by
    obtain ⟨eV⟩ := Fintype.truncEquivFin V.support
    obtain ⟨eG⟩ := Fintype.truncEquivFin Γ.support
    let eV' : V.support ≃ Fin d := eV.trans (Fin.castOrderIso (Fintype.card_coe V.support)).toEquiv
    let eG' : Γ.support ≃ Fin l := eG.trans (Fin.castOrderIso (Fintype.card_coe Γ.support)).toEquiv
    have eSurj : SurjB ≃ { f : Fin d → Fin l // Function.Surjective f } :=
      { toFun := fun ⟨b, hb⟩ ↦
          ⟨fun i ↦ eG' (b (eV'.symm i)), eG'.surjective.comp (hb.comp eV'.symm.surjective)⟩
        invFun := fun ⟨f, hf⟩ ↦
          ⟨fun x ↦ eG'.symm (f (eV' x)), eG'.symm.surjective.comp (hf.comp eV'.surjective)⟩
        left_inv := fun ⟨b, _⟩ ↦ by ext x; simp
        right_inv := fun ⟨f, _⟩ ↦ by ext i; simp }
    rw [Fintype.card_congr eSurj, card_surjective_fin]
  have hPair_card : ∀ b : SurjB, Fintype.card (PairTuple b) ≤ d ^ (2 * (l - 1)) := fun b ↦
    (Fintype.card_subtype_le _).trans_eq (by
      simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_coe, Finset.prod_const,
        Finset.card_fin, ← sq, ← pow_mul, mul_comm 2]; rfl)
  have hQ_card : ∀ (b : SurjB) (E : PairTuple b),
      Fintype.card (QAssign b E) ≤ r ^ (d - l + 1) := by
    intro b E
    have hne_pair : ∀ i : Fin (l - 1), (E.1 i).1 ≠ (E.1 i).2 := fun i heq ↦
      T_walk.ne_of_adj (SimpleGraph.mem_edgeFinset.mp ((E.2 i).symm ▸ (eEquiv i).2))
        (congrArg b.1 heq)
    let H_E : SimpleGraph V.support :=
      { Adj := fun x y ↦ x ≠ y ∧ ∃ i : Fin (l - 1), E.1 i = (x, y) ∨ E.1 i = (y, x)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ h' ↦ h'.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hH_acyclic : H_E.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
      intro u v ⟨_, i₀, hi₀⟩
      have he₀ : s(b.1 u, b.1 v) = (eEquiv i₀).1 := by
        rcases hi₀ with h | h <;> rw [← E.2 i₀, h]; exact Sym2.eq_swap
      have hbridgeT : T_walk.IsBridge s(b.1 u, b.1 v) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic
          (SimpleGraph.mem_edgeFinset.mp (he₀ ▸ (eEquiv i₀).2))
      rw [SimpleGraph.isBridge_iff] at hbridgeT ⊢; rintro ⟨w⟩
      refine hbridgeT ⟨w.map
        { toFun := b.1
          map_rel' := by
            intro x y hxy
            rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
            obtain ⟨⟨_, i, hi⟩, hne_uv⟩ := hxy
            have he_i : s(b.1 x, b.1 y) = (eEquiv i).1 := by
              rcases hi with h | h <;> rw [← E.2 i, h]; exact Sym2.eq_swap
            refine ⟨SimpleGraph.mem_edgeFinset.mp (he_i ▸ (eEquiv i).2), fun heq_b ↦ ?_⟩
            obtain rfl : i = i₀ :=
              eEquiv.injective (Subtype.ext (he_i.symm.trans (heq_b.trans he₀)))
            have hsxy : s(x, y) = s((E.1 i).1, (E.1 i).2) := by
              rcases hi with h | h <;> rw [h]; exact Sym2.eq_swap
            have hsuv : s(u, v) = s((E.1 i).1, (E.1 i).2) := by
              rcases hi₀ with h | h <;> rw [h]; exact Sym2.eq_swap
            exact hne_uv (hsxy.trans hsuv.symm) }⟩
    have hH_edges : H_E.edgeSet.ncard = l - 1 := by
      have hsurjH : ∀ e : Sym2 V.support, e ∈ H_E.edgeSet →
          ∃ i : Fin (l - 1), s((E.1 i).1, (E.1 i).2) = e := fun e ↦
        Sym2.ind (fun x y ⟨_, i, hi⟩ ↦
          hi.elim (fun h ↦ ⟨i, by rw [h]⟩) (fun h ↦ ⟨i, by rw [h, Sym2.eq_swap]⟩)) e
      have hbijH : Function.Bijective
          (fun i : Fin (l - 1) ↦ (⟨s((E.1 i).1, (E.1 i).2),
            by rw [SimpleGraph.mem_edgeSet]; exact ⟨hne_pair i, i, Or.inl rfl⟩⟩ : H_E.edgeSet)) :=
        ⟨fun i₁ i₂ h ↦ by
          have hmap : s(b.1 (E.1 i₁).1, b.1 (E.1 i₁).2) = s(b.1 (E.1 i₂).1, b.1 (E.1 i₂).2) :=
            congrArg (Sym2.map b.1) (congrArg Subtype.val h)
          rw [E.2 i₁, E.2 i₂] at hmap; exact eEquiv.injective (Subtype.ext hmap),
        fun ⟨e, he⟩ ↦ let ⟨i, hi⟩ := hsurjH e he; ⟨i, Subtype.ext hi⟩⟩
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ hbijH), Nat.card_fin]
    have hcomp_card : Nat.card H_E.ConnectedComponent = d - l + 1 := by
      have hncard := hH_acyclic.ncard_edgeSet_add_card_connectedComponent
      rw [hH_edges, Nat.card_eq_fintype_card (α := V.support), Fintype.card_coe] at hncard
      change (l - 1) + Nat.card H_E.ConnectedComponent = d at hncard; omega
    let qLift : QAssign b E → (H_E.ConnectedComponent → Fin r) := fun ⟨q, hq⟩ ↦
      SimpleGraph.ConnectedComponent.lift q fun {x y} p hp ↦ by
        clear hp
        induction p with
        | nil => rfl
        | cons hadj _ ih =>
          refine Eq.trans ?_ ih
          rcases hadj with ⟨_, i, h₁ | h₂⟩
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₁; exact hq i
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂; exact (hq i).symm
    have hinjQ : Function.Injective qLift := fun _ _ h ↦ by
      ext x; exact congrArg Fin.val (congrFun h (H_E.connectedComponentMk x))
    have instFin : Finite H_E.ConnectedComponent :=
      Finite.of_surjective H_E.connectedComponentMk fun c ↦ c.induction_on fun x ↦ ⟨x, rfl⟩
    let instF : Fintype H_E.ConnectedComponent := @Fintype.ofFinite _ instFin
    let instDec : DecidableEq H_E.ConnectedComponent := Classical.decEq _
    let instFun : Fintype (H_E.ConnectedComponent → Fin r) :=
      @Pi.instFintype _ _ _ instF fun _ ↦ inferInstance
    have hcard_fun : @Fintype.card (H_E.ConnectedComponent → Fin r) instFun = r ^ (d - l + 1) := by
      rw [@Fintype.card_fun H_E.ConnectedComponent (Fin r) instDec instF inferInstance,
        Fintype.card_fin, ← @Nat.card_eq_fintype_card _ instF, hcomp_card]
    exact (@Fintype.card_le_of_injective _ _ _ instFun qLift hinjQ).trans_eq hcard_fun
  have hValid_bound : Fintype.card ValidEmbed ≤
      (l ! * Nat.stirlingSecond d l) * d ^ (2 * (l - 1)) * r ^ (d - l + 1) :=
    hValid_le.trans (by
      simp only [Fintype.card_sigma]
      exact (Finset.sum_le_sum fun b _ ↦ (Finset.sum_le_sum fun E _ ↦ hQ_card b E).trans
        (by simpa [Finset.sum_const] using Nat.mul_le_mul_right _ (hPair_card b))).trans_eq
        (by simp [Finset.sum_const, smul_eq_mul, hB_card, mul_assoc]))
  rw [permProb_def, (Nat.choose_mul_factorial_mul_factorial hd_le_Tr).symm]
  have hnum_le : ((Finset.univ.filter (AppearsInForPerm V Γ)).card : ℝ) ≤
      ((l ! * Nat.stirlingSecond d l : ℕ) : ℝ) * (d : ℝ) ^ (2 * (l - 1)) *
        (r : ℝ) ^ (d - l + 1) * ((T * r - d)! : ℝ) :=
    by exact_mod_cast hPerm_le.trans (Nat.mul_le_mul_right _ hValid_bound)
  have hsub_pos : (0 : ℝ) < ((T * r - d)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  push_cast
  have hdiv : ((Finset.univ.filter (AppearsInForPerm V Γ)).card : ℝ) /
      ((Nat.choose (T * r) d : ℝ) * (d ! : ℝ) * ((T * r - d)! : ℝ)) ≤
      ((l ! * Nat.stirlingSecond d l : ℕ) : ℝ) * (d : ℝ) ^ (2 * (l - 1)) *
        (r : ℝ) ^ (d - l + 1) / ((Nat.choose (T * r) d : ℝ) * (d ! : ℝ)) := by
    rw [← mul_div_mul_right
      (((l ! * Nat.stirlingSecond d l : ℕ) : ℝ) * (d : ℝ) ^ (2 * (l - 1)) * (r : ℝ) ^ (d - l + 1))
      ((Nat.choose (T * r) d : ℝ) * (d ! : ℝ)) hsub_pos.ne']
    exact div_le_div_of_nonneg_right hnum_le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsub_pos.le)
  simpa [d, l] using hdiv

end StirlingAndCycleProbabilities
end arxiv_2412_12413
end Papers
