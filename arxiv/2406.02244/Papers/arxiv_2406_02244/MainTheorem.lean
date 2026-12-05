module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipnit Biswas, Irfan Habib, R. Venkatesh,
   "On the characterization of chordal graphs using Horn hypergeometric series",
   arXiv:2406.02244v2, https://arxiv.org/abs/2406.02244, DOI:
   https://doi.org/10.1007/s40993-024-00612-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02244.Defs
public import Papers.arxiv_2406_02244.ChromaticAndGenerating
public import Papers.arxiv_2406_02244.PEOGraphs
public import Papers.arxiv_2406_02244.CycleFormula
public import Papers.arxiv_2406_02244.CycleNonHypergeometric
public import Mathlib.Data.List.TFAE
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Main Characterization Theorems, Cycle Corollary, and Infinite-Graph Separation

Combines `ChromaticAndGenerating`, `PEOGraphs`, `CycleFormula`, and `CycleNonHypergeometric`
to establish Corollary 3 (Read's cycle formula with upper summation limit $\min_i m_i$ and its
diagonal specialization at $q = 1$), the non-Horn-hypergeometricity of $I(C_n, \mathbf{x})^{-1}$
for $n \ge 4$, Theorem 1 of `arXiv:2406.02244v2` for finite simple graphs (`mainthm_finite`) and
its generalization to arbitrary chordal graphs (`mainthm_chordal`), together with the countably
infinite separation example $K_\infty - e$ showing why the PEO formulation requires finiteness.

## Main declarations

* `generalizedChromaticPoly_cycleGraph`, `coeff_mvIndepSeriesPow_cycleGraph_neg`,
  `coeff_mvIndepSeriesPow_cycleGraph_neg_one_diag`
* `cycleGraph_not_isHornHypergeometric`, `isHornHypergeometric_of_embedding`,
  `isChordal_of_isHornHypergeometric_neg_one`
* `mainthm_chordal`, `mainthm_finite`
* `kInftySubEdge_isChordal`, `kInftySubEdge_not_isPEOGraph`,
  `kInftySubEdge_isHornHypergeometricSubset`,
  `erratum_mainthm_countable_disproof`, `erratum_mainthm_countable_all_q_disproof`
* `standing_hypotheses_nonvacuous`
-/

public section

namespace Papers.arxiv_2406_02244

open scoped BigOperators
open SimpleGraph

/-! ### Cycle Chromatic Polynomial and Generating-Series Corollary (`keyresultcycle`) -/

/-- The generalized chromatic polynomial of the cycle graph $C_n$ ($n \ge 3$) equals Read's
polynomial `readCyclePoly` (Theorems 4 and 5 in `arXiv:2406.02244v2`, with the upper summation
limit repaired from $n$ to $\min_i m_i$). -/
theorem generalizedChromaticPoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) (m : Fin n →₀ ℕ) :
    generalizedChromaticPoly (cycleGraph n) m = readCyclePoly hn m := by
  symm
  refine eq_generalizedChromaticPoly_of_eventually_eval_natCast
    ⟨2 * (Finset.univ.sup fun i : Fin n => m i) + 1, fun q hq => ?_⟩
  exact (card_multiColoring_cycleGraph_eq_eval_readCyclePoly hn m q hq).symm

/-- **Corollary 3 (repaired upper summation limit in `arXiv:2406.02244v2`)**:
For $n \ge 3$, $\mathbf{m} : \mathrm{Fin}\, n \to_0 \mathbb{N}$, and $q \notin -\mathbb{Z}_+$
in a characteristic-zero field $F$, the coefficient of $\mathbf{x}^{\mathbf{m}}$ in
$I(C_n, \mathbf{x})^{-q}$ equals $\pi_{C_n}^{\mathbf{m}}(-q)$ and is given by Read's
falling-factorial formula summed up to $\min_i m_i$. -/
theorem coeff_mvIndepSeriesPow_cycleGraph_neg {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 3 ≤ n) (m : Fin n →₀ ℕ) (q : F) (hq : ∀ d : ℕ, q ≠ -(d : F)) :
    MvPowerSeries.coeff m (mvIndepSeriesPow (cycleGraph n) (-q)) =
      (∏ i : Fin n, ((m i).factorial : F))⁻¹ *
        (∏ r : Fin n, (descPochhammer F (m r + m (r + ⟨1, by omega⟩))).eval (-q)) *
        ∑ k ∈ Finset.range (minMultiplicity (by omega) m + 1),
          (-1 : F) ^ (k * n) * ((readV k).map (Rat.castHom F)).eval (-q) *
            ∏ i : Fin n,
              ((descPochhammer F k).eval (m i : F) / (descPochhammer F (m i + k)).eval (-q)) := by
  rw [coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly, generalizedChromaticPoly_cycleGraph hn,
    eval_map_readCyclePoly_neg hn m q hq]

/-- **Corollary 3 (exact diagonal formula at $q = 1$ in `arXiv:2406.02244v2`)**:
For $n \ge 3$ and any $a \in \mathbb{N}$ with $\mathbf{a} = (a, \dots, a)$,
$$I(C_n, \mathbf{x})^{-1}[\mathbf{x}^{\mathbf{a}}]
  = (-1)^{na} \sum_{|k| \le a} (-1)^{|k|} \binom{2a}{a + k}^n.$$ -/
theorem coeff_mvIndepSeriesPow_cycleGraph_neg_one_diag {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 3 ≤ n) (a : ℕ) :
    MvPowerSeries.coeff (cycleDiagMultiplicity n a) (mvIndepSeriesPow (cycleGraph n) (-1)) =
      (-1 : F) ^ (n * a) * (cycleDiagSum n a : F) := by
  rw [coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly, generalizedChromaticPoly_cycleGraph hn,
    eval_map_readCyclePoly_neg_one_diag hn a, cycleDiagSum_def]
  congr 1
  push_cast
  rfl

/-! ### Non-Horn-Hypergeometricity of $I(C_n, \mathbf{x})^{-1}$ for $n \ge 4$ -/

private noncomputable def stepMult (n a k : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin n => if j.val < k then a + 1 else a

private theorem stepMult_apply (n a k : ℕ) (j : Fin n) :
    stepMult n a k j = if j.val < k then a + 1 else a := by
  simp [stepMult]

private theorem stepMult_zero (n a : ℕ) :
    stepMult n a 0 = cycleDiagMultiplicity n a := by
  ext j
  simp [stepMult_apply, cycleDiagMultiplicity_apply]

private theorem stepMult_self (n a : ℕ) :
    stepMult n a n = cycleDiagMultiplicity n (a + 1) := by
  ext j
  simp [stepMult_apply, cycleDiagMultiplicity_apply, j.isLt]

private theorem stepMult_succ {n a k : ℕ} (hk : k < n) :
    stepMult n a (k + 1) = stepMult n a k + Finsupp.single ⟨k, hk⟩ 1 := by
  ext j
  simp only [stepMult_apply, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hjk : j.val = k
  · have hjeq : (⟨k, hk⟩ : Fin n) = j := Fin.ext hjk.symm
    have hlt1 : j.val < k + 1 := by omega
    have hlt2 : ¬ j.val < k := by omega
    simp [hjeq, hlt1, hlt2]
  · have hjne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => hjk (congrArg Fin.val h).symm
    have hiff : j.val < k + 1 ↔ j.val < k := by omega
    simp [hjne, hiff]

private theorem stepMult_support {n a k : ℕ} (ha : 1 ≤ a) :
    (stepMult n a k).support = Finset.univ := by
  ext j
  simp only [Finsupp.mem_support_iff, stepMult_apply, Finset.mem_univ, iff_true]
  split_ifs <;> omega

private noncomputable def evalStepPoly {F : Type*} [Field F] {n : ℕ}
    (k : ℕ) (P : MvPolynomial (Finset.univ : Finset (Fin n)) F) : Polynomial F :=
  MvPolynomial.aeval
    (fun j : (Finset.univ : Finset (Fin n)) =>
      if j.1.val < k then Polynomial.X + 1 else Polynomial.X) P

private theorem eval_evalStepPoly {F : Type*} [Field F] {n : ℕ}
    (k a : ℕ) (P : MvPolynomial (Finset.univ : Finset (Fin n)) F) :
    (evalStepPoly k P).eval (a : F) =
      MvPolynomial.eval (fun j : (Finset.univ : Finset (Fin n)) => (stepMult n a k j.1 : F)) P := by
  rw [evalStepPoly]
  change Polynomial.evalRingHom (a : F) _ = _
  rw [← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
  have heq : (Polynomial.evalRingHom (a : F)).comp
      (MvPolynomial.aeval (fun j : (Finset.univ : Finset (Fin n)) =>
        if j.1.val < k then (Polynomial.X : Polynomial F) + 1 else Polynomial.X)).toRingHom =
      (MvPolynomial.eval
        (fun j : (Finset.univ : Finset (Fin n)) => (stepMult n a k j.1 : F))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_X, MvPolynomial.eval_X, stepMult_apply]
      split_ifs <;> simp
  exact RingHom.congr_fun heq P

/-- For every $n \ge 4$ and any characteristic-zero field $F$, the inverse independence series
$I(C_n, \mathbf{x})^{-1}$ is not Horn hypergeometric (`arXiv:2406.02244v2`, Section 2.10). -/
theorem cycleGraph_not_isHornHypergeometric {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsHornHypergeometric (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) := by
  intro hH
  rw [isHornHypergeometric_iff] at hH
  obtain ⟨hne, hrat⟩ := hH
  have hstep : ∀ k : Fin n,
      ∃ P Q : MvPolynomial (Finset.univ : Finset (Fin n)) F,
        ∀ m : Fin n →₀ ℕ, m.support = Finset.univ →
          MvPolynomial.eval (fun j : (Finset.univ : Finset (Fin n)) => (m j.1 : F)) Q ≠ 0 ∧
            MvPowerSeries.coeff (m + Finsupp.single k 1)
              (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) /
              MvPowerSeries.coeff m (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) =
            MvPolynomial.eval (fun j : (Finset.univ : Finset (Fin n)) => (m j.1 : F)) P /
              MvPolynomial.eval (fun j : (Finset.univ : Finset (Fin n)) => (m j.1 : F)) Q :=
    fun k => hrat Finset.univ k (Finset.mem_univ k)
  choose Pmv Qmv hPQmv using hstep
  let P : Polynomial F := ∏ k : Fin n, evalStepPoly k.1 (Pmv k)
  let Q : Polynomial F := ∏ k : Fin n, evalStepPoly k.1 (Qmv k)
  apply not_exists_ratFun_cycleDiagSum (F := F) hn
  refine ⟨P, Q, fun a ha => ?_⟩
  have hterm : ∀ k : Fin n,
      (evalStepPoly k.1 (Qmv k)).eval (a : F) ≠ 0 ∧
        MvPowerSeries.coeff (stepMult n a (k.1 + 1))
          (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) /
          MvPowerSeries.coeff (stepMult n a k.1)
            (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) =
        (evalStepPoly k.1 (Pmv k)).eval (a : F) / (evalStepPoly k.1 (Qmv k)).eval (a : F) := by
    intro k
    have hk := hPQmv k (stepMult n a k.1) (stepMult_support ha)
    rw [eval_evalStepPoly, eval_evalStepPoly, stepMult_succ k.2]
    exact hk
  have hQeval : Q.eval (a : F) = ∏ k : Fin n, (evalStepPoly k.1 (Qmv k)).eval (a : F) := by
    change Polynomial.evalRingHom (a : F) (∏ k : Fin n, evalStepPoly k.1 (Qmv k)) = _
    rw [map_prod]
    rfl
  have hPeval : P.eval (a : F) = ∏ k : Fin n, (evalStepPoly k.1 (Pmv k)).eval (a : F) := by
    change Polynomial.evalRingHom (a : F) (∏ k : Fin n, evalStepPoly k.1 (Pmv k)) = _
    rw [map_prod]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hQeval]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (hterm k).1
  · rw [hPeval, hQeval, ← Finset.prod_div_distrib]
    have hprod_eq :
        ∏ k : Fin n, ((evalStepPoly k.1 (Pmv k)).eval (a : F) /
            (evalStepPoly k.1 (Qmv k)).eval (a : F)) =
          ∏ k : Fin n,
            (MvPowerSeries.coeff (stepMult n a (k.1 + 1))
                (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) /
              MvPowerSeries.coeff (stepMult n a k.1)
                (mvIndepSeriesPow (F := F) (cycleGraph n) (-1))) :=
      Finset.prod_congr rfl fun k _ => (hterm k).2.symm
    rw [hprod_eq]
    have htelescope :
        ∀ t : ℕ, t ≤ n →
          (∏ j ∈ Finset.range t,
            (MvPowerSeries.coeff (stepMult n a (j + 1))
                (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) /
              MvPowerSeries.coeff (stepMult n a j)
                (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)))) =
          MvPowerSeries.coeff (stepMult n a t)
              (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) /
            MvPowerSeries.coeff (stepMult n a 0)
              (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp [div_self (hne (stepMult n a 0))]
      | succ t ih =>
        intro ht
        rw [Finset.prod_range_succ, ih (by omega)]
        have htne := hne (stepMult n a t)
        have h0ne := hne (stepMult n a 0)
        field_simp [htne, h0ne]
    rw [Fin.prod_univ_eq_prod_range (fun j =>
      MvPowerSeries.coeff (stepMult n a (j + 1))
        (mvIndepSeriesPow (F := F) (cycleGraph n) (-1)) /
      MvPowerSeries.coeff (stepMult n a j)
        (mvIndepSeriesPow (F := F) (cycleGraph n) (-1))),
      htelescope n le_rfl, stepMult_self, stepMult_zero,
      coeff_mvIndepSeriesPow_cycleGraph_neg_one_diag (by omega) (a + 1),
      coeff_mvIndepSeriesPow_cycleGraph_neg_one_diag (by omega) a]
    have hpow : (-1 : F) ^ (n * (a + 1)) = (-1 : F) ^ (n * a) * (-1 : F) ^ n := by
      rw [mul_add, mul_one, pow_add]
    have hsgn : (-1 : F) ^ (n * a) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hpos : (cycleDiagSum n a : F) ≠ 0 := by
      have hp : 0 < cycleDiagSum n a := cycleDiagSum_pos (by omega) a
      exact Int.cast_ne_zero.mpr (ne_of_gt hp)
    rw [hpow]
    field_simp [hsgn, hpos]

/-! ### Hereditary Property and Chordality Converse -/

/-- If `I(G, x)^q` is Horn hypergeometric and `e : H ↪g G` is an induced subgraph embedding,
then `I(H, x)^q` is also Horn hypergeometric (`arXiv:2406.02244v2`, Corollary 4). -/
theorem isHornHypergeometric_of_embedding {I J : Type*} {F : Type*} [Field F] [CharZero F]
    {G : SimpleGraph I} {H : SimpleGraph J} (e : H ↪g G) (q : F)
    (hG : IsHornHypergeometric (mvIndepSeriesPow (F := F) G q)) :
    IsHornHypergeometric (mvIndepSeriesPow (F := F) H q) := by
  classical
  rw [isHornHypergeometric_iff] at hG ⊢
  obtain ⟨hne, hrat⟩ := hG
  refine ⟨fun m => ?_, fun S i hi => ?_⟩
  · rw [← coeff_mvIndepSeriesPow_mapDomain_embedding e q m]
    exact hne (m.mapDomain e)
  · let S' : Finset I := S.image e
    have hi' : e i ∈ S' := Finset.mem_image_of_mem e hi
    obtain ⟨P', Q', hPQ'⟩ := hrat S' (e i) hi'
    let g : S' → S := fun x =>
      ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
    have hg_spec : ∀ x : S', e (g x).1 = x.1 := fun x => (Finset.mem_image.mp x.2).choose_spec.2
    let P : MvPolynomial S F := MvPolynomial.rename g P'
    let Q : MvPolynomial S F := MvPolynomial.rename g Q'
    refine ⟨P, Q, fun m hm => ?_⟩
    have hsupp : (m.mapDomain e).support = S' := by
      ext x
      simp only [S', Finsupp.mem_support_iff, Finset.mem_image, ← hm]
      constructor
      · intro hx
        by_contra hnot
        have hnr : x ∉ Set.range e := fun ⟨y, hy⟩ => by
          subst hy
          rw [Finsupp.mapDomain_apply_of_injective e.injective] at hx
          exact hnot ⟨y, hx, rfl⟩
        exact hx (Finsupp.mapDomain_of_notMem_range m x hnr)
      · rintro ⟨y, hy, rfl⟩
        rwa [Finsupp.mapDomain_apply_of_injective e.injective]
    have hstep := hPQ' (m.mapDomain e) hsupp
    have heval : ∀ R : MvPolynomial S' F,
        MvPolynomial.eval (fun j : S => (m j.1 : F)) (MvPolynomial.rename g R) =
          MvPolynomial.eval (fun x : S' => ((m.mapDomain e) x.1 : F)) R := by
      intro R
      rw [MvPolynomial.eval_rename]
      congr 1
      congr 1
      funext x
      change (m (g x).1 : F) = ((m.mapDomain e) x.1 : F)
      rw [← hg_spec x, Finsupp.mapDomain_apply_of_injective e.injective]
    have hcoeff1 : MvPowerSeries.coeff (m + Finsupp.single i 1) (mvIndepSeriesPow (F := F) H q) =
        MvPowerSeries.coeff (m.mapDomain e + Finsupp.single (e i) 1)
          (mvIndepSeriesPow (F := F) G q) := by
      rw [← coeff_mvIndepSeriesPow_mapDomain_embedding e q (m + Finsupp.single i 1),
        Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    have hcoeff0 : MvPowerSeries.coeff m (mvIndepSeriesPow (F := F) H q) =
        MvPowerSeries.coeff (m.mapDomain e) (mvIndepSeriesPow (F := F) G q) :=
      (coeff_mvIndepSeriesPow_mapDomain_embedding e q m).symm
    rw [heval Q', heval P', hcoeff1, hcoeff0]
    exact hstep

/-- Converse direction (`arXiv:2406.02244v2`, Section 2.10): if $I(\mathcal{G}, \mathbf{x})^{-1}$
is Horn hypergeometric over a characteristic-zero field $F$, then $\mathcal{G}$ is chordal. -/
theorem isChordal_of_isHornHypergeometric_neg_one {I : Type*} {F : Type*} [Field F] [CharZero F]
    {G : SimpleGraph I}
    (h : IsHornHypergeometric (mvIndepSeriesPow (F := F) G (-1))) :
    G.IsChordal := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun e => ?_⟩
  exact cycleGraph_not_isHornHypergeometric hm (isHornHypergeometric_of_embedding e (-1) h)

/-! ### Main Theorems (Arbitrary Chordal Graphs & Finite PEO-Graphs) -/

/-- **Main Theorem (Generalization of Theorem 1 in `arXiv:2406.02244v2` to Arbitrary Graphs)**:
For any simple graph $\mathcal{G}$ on an arbitrary (finite or infinite) vertex set $I$
over a characteristic-zero field $F$, the following are equivalent:
1. $\mathcal{G}$ is chordal (contains no induced cycle $C_n$ with $n \ge 4$).
2. $I(\mathcal{G}, \mathbf{x})^{-q}$ is Horn hypergeometric for all $q \notin -\mathbb{Z}_+$.
3. $I(\mathcal{G}, \mathbf{x})^{-1}$ is Horn hypergeometric. -/
theorem mainthm_chordal {I : Type*} {F : Type*} [Field F] [CharZero F] (G : SimpleGraph I) :
    List.TFAE
      [ G.IsChordal,
        ∀ q : F, (∀ d : ℕ, q ≠ -(d : F)) → IsHornHypergeometric (mvIndepSeriesPow G (-q)),
        IsHornHypergeometric (mvIndepSeriesPow (F := F) G (-1)) ] := by
  tfae_have 1 → 2 := fun hG q hq => isChordal_imp_isHornHypergeometric hG q hq
  tfae_have 2 → 3 := fun h => h 1 (fun d hd => by
    have : ((d + 1 : ℕ) : F) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hd]
      ring
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d) this)
  tfae_have 3 → 1 := fun h => isChordal_of_isHornHypergeometric_neg_one h
  tfae_finish

/-- Direct equivalence: `G.IsChordal ↔ I(G, x)^(-1)` is Horn hypergeometric. -/
theorem isChordal_iff_isHornHypergeometric_neg_one {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) :
    G.IsChordal ↔ IsHornHypergeometric (mvIndepSeriesPow (F := F) G (-1)) :=
  ⟨fun hG => isChordal_imp_isHornHypergeometric hG (1 : F) (fun d hd => by
      have : ((d + 1 : ℕ) : F) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, hd]
        ring
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d) this),
    isChordal_of_isHornHypergeometric_neg_one⟩

/-- Direct equivalence: `G.IsChordal ↔ ∀ q ∉ -ℤ_+, I(G, x)^(-q)` is Horn hypergeometric. -/
theorem isChordal_iff_forall_isHornHypergeometric {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) :
    G.IsChordal ↔
      ∀ q : F, (∀ d : ℕ, q ≠ -(d : F)) → IsHornHypergeometric (mvIndepSeriesPow G (-q)) :=
  ⟨fun hG q hq => isChordal_imp_isHornHypergeometric hG q hq,
    fun h => isChordal_of_isHornHypergeometric_neg_one (h 1 (fun d hd => by
      have : ((d + 1 : ℕ) : F) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, hd]
        ring
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d) this))⟩

/-- **Main Theorem (Theorem 1 in `arXiv:2406.02244v2` — Finite Graphs / PEO Characterization)**:
For any finite simple graph $\mathcal{G}$ over a characteristic-zero field $F$, the following
are equivalent:
1. $\mathcal{G}$ is a $PEO$-graph (equivalently, chordal).
2. $I(\mathcal{G}, \mathbf{x})^{-q}$ is Horn hypergeometric for all $q \notin -\mathbb{Z}_+$.
3. $I(\mathcal{G}, \mathbf{x})^{-1}$ is Horn hypergeometric. -/
theorem mainthm_finite {I : Type*} [Finite I] {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) :
    List.TFAE
      [ IsPEOGraph G,
        ∀ q : F, (∀ d : ℕ, q ≠ -(d : F)) → IsHornHypergeometric (mvIndepSeriesPow G (-q)),
        IsHornHypergeometric (mvIndepSeriesPow (F := F) G (-1)) ] := by
  tfae_have 1 → 2 := fun hG q hq => isPEOGraph_imp_isHornHypergeometric hG q hq
  tfae_have 2 → 3 := fun h => h 1 (fun d hd => by
    have : ((d + 1 : ℕ) : F) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hd]
      ring
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d) this)
  tfae_have 3 → 1 := fun h =>
    (isChordal_iff_isPEOGraph_of_finite G).mp (isChordal_of_isHornHypergeometric_neg_one h)
  tfae_finish

/-- Direct equivalence for finite graphs: `IsPEOGraph G ↔ I(G, x)^(-1)` is Horn hypergeometric. -/
theorem isPEOGraph_iff_isHornHypergeometric_neg_one_of_finite {I : Type*} [Finite I]
    {F : Type*} [Field F] [CharZero F] (G : SimpleGraph I) :
    IsPEOGraph G ↔ IsHornHypergeometric (mvIndepSeriesPow (F := F) G (-1)) :=
  (isChordal_iff_isPEOGraph_of_finite G).symm.trans
    (isChordal_iff_isHornHypergeometric_neg_one (F := F) G)

/-! ### Countably Infinite Separation Between Chordality and PEO-Graphs -/

/-- `kInftySubEdge` ($K_\infty - e$ on $\mathbb{N}$) is chordal. -/
theorem kInftySubEdge_isChordal : kInftySubEdge.IsChordal := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun e => ?_⟩
  have hnot_adj : ∀ a b : Fin m, ¬ (cycleGraph m).Adj a b → a ≠ b →
      (e a = 0 ∧ e b = 1) ∨ (e a = 1 ∧ e b = 0) := by
    intro a b hnadj hne
    have hnotG : ¬ kInftySubEdge.Adj (e a) (e b) := fun h => hnadj (e.map_rel_iff.mp h)
    rw [kInftySubEdge_adj] at hnotG
    have hene : e a ≠ e b := e.injective.ne hne
    tauto
  have h02 : ¬ (cycleGraph m).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj']
    intro h
    rcases h with h1 | h2
    · have hval : ((⟨0, by omega⟩ - ⟨2, by omega⟩ : Fin m).val) = m - 2 := by
        simp only [Fin.sub_def]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · have hval : ((⟨2, by omega⟩ - ⟨0, by omega⟩ : Fin m).val) = 2 := by
        simp only [Fin.sub_def]
        rw [show m - 0 + 2 = m + 2 by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have h13 : ¬ (cycleGraph m).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj']
    intro h
    rcases h with h1 | h2
    · have hval : ((⟨1, by omega⟩ - ⟨3, by omega⟩ : Fin m).val) = m - 2 := by
        simp only [Fin.sub_def]
        rw [show m - 3 + 1 = m - 2 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · have hval : ((⟨3, by omega⟩ - ⟨1, by omega⟩ : Fin m).val) = 2 := by
        simp only [Fin.sub_def]
        rw [show m - 1 + 3 = m + 2 by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hp1 := hnot_adj ⟨0, by omega⟩ ⟨2, by omega⟩ h02 (by intro h; simp [Fin.ext_iff] at h)
  have hp2 := hnot_adj ⟨1, by omega⟩ ⟨3, by omega⟩ h13 (by intro h; simp [Fin.ext_iff] at h)
  rcases hp1 with ⟨h0, _⟩ | ⟨_, h2⟩
  · rcases hp2 with ⟨h1, _⟩ | ⟨_, h3⟩
    · have := e.injective (h0.trans h1.symm)
      simp [Fin.ext_iff] at this
    · have := e.injective (h0.trans h3.symm)
      simp [Fin.ext_iff] at this
  · rcases hp2 with ⟨h1, _⟩ | ⟨_, h3⟩
    · have := e.injective (h2.trans h1.symm)
      simp [Fin.ext_iff] at this
    · have := e.injective (h2.trans h3.symm)
      simp [Fin.ext_iff] at this

/-- `kInftySubEdge` ($K_\infty - e$ on $\mathbb{N}$) is NOT a $PEO$-graph (no well-ordering makes
every vertex's earlier neighborhood a finite clique). -/
theorem kInftySubEdge_not_isPEOGraph : ¬ IsPEOGraph kInftySubEdge := by
  rw [isPEOGraph_iff]
  rintro ⟨r, hr⟩
  rw [isPEOOrdering_iff] at hr
  obtain ⟨hwo, hpeo⟩ := hr
  have htrich : ∀ a b : ℕ, r a b ∨ a = b ∨ r b a := fun a b => trichotomous_of r a b
  have htrans : ∀ {a b c : ℕ}, r a b → r b c → r a c := fun hab hbc => trans_of r hab hbc
  have h01_ne : (0 : ℕ) ≠ 1 := by omega
  have h01_nadj : ¬ kInftySubEdge.Adj 0 1 := by simp [kInftySubEdge_adj]
  rcases htrich 0 1 with hr01 | h01 | hr10
  · have hsub : {k : ℕ | 2 ≤ k} ⊆ {i : ℕ | r i 1 ∧ kInftySubEdge.Adj i 1} := by
      intro k hk
      change 2 ≤ k at hk
      have hk1 : k ≠ 1 := by omega
      have hadj0 : kInftySubEdge.Adj 0 k := by simp [kInftySubEdge_adj]; omega
      have hadj1 : kInftySubEdge.Adj 1 k := by simp [kInftySubEdge_adj]; omega
      have hrk1 : r k 1 := by
        rcases htrich k 1 with h | h | h
        · exact h
        · exact (hk1 h).elim
        · have hr0k : r 0 k := htrans hr01 h
          have hcl := (hpeo k).2
          have h0m : (0 : ℕ) ∈ {i : ℕ | r i k ∧ kInftySubEdge.Adj i k} := ⟨hr0k, hadj0⟩
          have h1m : (1 : ℕ) ∈ {i : ℕ | r i k ∧ kInftySubEdge.Adj i k} := ⟨h, hadj1⟩
          exact (h01_nadj (hcl h0m h1m h01_ne)).elim
      exact ⟨hrk1, hadj1.symm⟩
    have hinf : {k : ℕ | 2 ≤ k}.Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ => n + 2)
        (fun a b (h : a + 2 = b + 2) => by omega) (fun n => by change 2 ≤ n + 2; omega)
    exact hinf ((hpeo 1).1.subset hsub)
  · exact h01_ne h01
  · have hsub : {k : ℕ | 2 ≤ k} ⊆ {i : ℕ | r i 0 ∧ kInftySubEdge.Adj i 0} := by
      intro k hk
      change 2 ≤ k at hk
      have hk0 : k ≠ 0 := by omega
      have hadj0 : kInftySubEdge.Adj 0 k := by simp [kInftySubEdge_adj]; omega
      have hadj1 : kInftySubEdge.Adj 1 k := by simp [kInftySubEdge_adj]; omega
      have hrk0 : r k 0 := by
        rcases htrich k 0 with h | h | h
        · exact h
        · exact (hk0 h).elim
        · have hr1k : r 1 k := htrans hr10 h
          have hcl := (hpeo k).2
          have h0m : (0 : ℕ) ∈ {i : ℕ | r i k ∧ kInftySubEdge.Adj i k} := ⟨h, hadj0⟩
          have h1m : (1 : ℕ) ∈ {i : ℕ | r i k ∧ kInftySubEdge.Adj i k} := ⟨hr1k, hadj1⟩
          exact (h01_nadj (hcl h0m h1m h01_ne)).elim
      exact ⟨hrk0, hadj0.symm⟩
    have hinf : {k : ℕ | 2 ≤ k}.Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ => n + 2)
        (fun a b (h : a + 2 = b + 2) => by omega) (fun n => by change 2 ≤ n + 2; omega)
    exact hinf ((hpeo 0).1.subset hsub)

/-- `I(K_∞ - e, x)^(-q)` satisfies the strong subset Horn hypergeometric property (and hence
`IsHornHypergeometric`) for all $q \notin -\mathbb{Z}_+$ over any characteristic-zero field $F$. -/
theorem kInftySubEdge_isHornHypergeometricSubset {F : Type*} [Field F] [CharZero F]
    (q : F) (hq : ∀ d : ℕ, q ≠ -(d : F)) :
    IsHornHypergeometricSubset (mvIndepSeriesPow (F := F) kInftySubEdge (-q)) :=
  isChordal_imp_isHornHypergeometricSubset kInftySubEdge_isChordal q hq

/-- The finite-graph equivalence `IsPEOGraph G ↔ IsHornHypergeometric (I(G, x)^(-1))` does not
extend verbatim to countably infinite simple graphs, as witnessed by `kInftySubEdge` ($K_\infty - e$
on $\mathbb{N}$); for infinite graphs, the sharp characterization is `mainthm_chordal`. -/
theorem erratum_mainthm_countable_disproof {F : Type*} [Field F] [CharZero F] :
    ¬ (∀ (I : Type) [Countable I] (G : SimpleGraph I),
      IsPEOGraph G ↔ IsHornHypergeometric (mvIndepSeriesPow (F := F) G (-1))) := by
  intro h
  have h1 : IsHornHypergeometric (mvIndepSeriesPow (F := F) kInftySubEdge (-1)) :=
    (kInftySubEdge_isHornHypergeometricSubset (F := F) 1 (fun d hd => by
      have : ((d + 1 : ℕ) : F) = 0 := by rw [Nat.cast_add, Nat.cast_one, hd]; ring
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d) this)).toIsHornHypergeometric
  exact kInftySubEdge_not_isPEOGraph ((h ℕ kInftySubEdge).mpr h1)

/-- Likewise, the finite-graph equivalence
`IsPEOGraph G ↔ ∀ q ∉ -ℤ_+, IsHornHypergeometric (I(G, x)^(-q))` does not extend verbatim to
countably infinite simple graphs, as witnessed by `kInftySubEdge` ($K_\infty - e$ on
$\mathbb{N}$). -/
theorem erratum_mainthm_countable_all_q_disproof {F : Type*} [Field F] [CharZero F] :
    ¬ (∀ (I : Type) [Countable I] (G : SimpleGraph I),
      IsPEOGraph G ↔
        ∀ q : F, (∀ d : ℕ, q ≠ -(d : F)) → IsHornHypergeometric (mvIndepSeriesPow G (-q))) := by
  intro h
  have h2 : ∀ q : F, (∀ d : ℕ, q ≠ -(d : F)) →
      IsHornHypergeometric (mvIndepSeriesPow kInftySubEdge (-q)) :=
    fun q hq => (kInftySubEdge_isHornHypergeometricSubset q hq).toIsHornHypergeometric
  exact kInftySubEdge_not_isPEOGraph ((h ℕ kInftySubEdge).mpr h2)

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-vacuity witness showing that the paper's standing hypotheses (countably infinite simple
graph, characteristic-zero field `ℚ`, PEO-graph, and Horn hypergeometricity of
$I(\mathcal{G}, \mathbf{x})^{-q}$ for all $q \notin -\mathbb{Z}_+$) are jointly inhabited by the
countably infinite path graph $P_\infty$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (I : Type) (_ : Countable I) (G : SimpleGraph I),
      Infinite I ∧ IsPEOGraph G ∧
        ∀ q : ℚ, (∀ d : ℕ, q ≠ -(d : ℚ)) →
          IsHornHypergeometric (mvIndepSeriesPow G (-q)) := by
  have hpeo : IsPEOGraph infPathGraph := by
    rw [isPEOGraph_iff]
    refine ⟨(· < ·), ?_⟩
    rw [isPEOOrdering_iff]
    refine ⟨inferInstance, fun k => ?_⟩
    refine ⟨(Set.finite_lt_nat k).subset (fun _ hi => hi.1), ?_⟩
    intro u hu v hv hne
    have hu1 : u < k := hu.1
    have hv1 : v < k := hv.1
    have hu' : u + 1 = k := by
      have hadj := infPathGraph_adj.mp hu.2
      omega
    have hv' : v + 1 = k := by
      have hadj := infPathGraph_adj.mp hv.2
      omega
    exact (hne (by omega)).elim
  exact ⟨ℕ, inferInstance, infPathGraph, inferInstance, hpeo,
    fun q hq => isPEOGraph_imp_isHornHypergeometric hpeo q hq⟩

end Papers.arxiv_2406_02244

end
