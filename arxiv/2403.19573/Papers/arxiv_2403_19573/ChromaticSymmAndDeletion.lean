module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2403_19573.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra

/-!
# Chromatic Symmetric Function, Deletion–Contraction, and Expansion–Addition

This module formalizes Stanley's chromatic symmetric function $X_G$ as an element of
`TauCeti.SymmetricFunction R`, its finite and stable principal evaluations recovering
$\chi_G^{\mathbf{1}}(q, n)$ and $\chi_G(n)$, the weighted deletion–contraction identity for
$\chi_G^\lambda(q, n)$, and the expansion–addition reduction expressing $\chi_G^\lambda(q, n)$
as an integer linear combination of unweighted $q$-chromatic counts $\chi_{H_i}^{\mathbf{1}}(q, n)$.

## Main declarations

- `Papers.arxiv_2403_19573.chromaticMvPoly`, `Papers.arxiv_2403_19573.chromaticSymm`,
  `Papers.arxiv_2403_19573.specialization_chromaticSymm`,
  `Papers.arxiv_2403_19573.eval_principal_chromaticSymm`,
  `Papers.arxiv_2403_19573.eval_one_chromaticSymm`,
  `Papers.arxiv_2403_19573.stablePrincipalEval`: Stanley's chromatic symmetric function and its
  finite and stable principal specializations.
- `Papers.arxiv_2403_19573.contractWeight`,
  `Papers.arxiv_2403_19573.contractWeight_pos`,
  `Papers.arxiv_2403_19573.qChromaticCount_deletion_contraction`: contracted vertex weights and
  weighted deletion–contraction over `G.deleteEdges` and `G.contractEdge` for
  $\chi_G^\lambda(q, n)$.
- `Papers.arxiv_2403_19573.expandGraph`, `Papers.arxiv_2403_19573.addGraph`,
  `Papers.arxiv_2403_19573.splitWeight`,
  `Papers.arxiv_2403_19573.qChromaticCount_expand_sub_add`,
  `Papers.arxiv_2403_19573.qChromaticCount_eq_sum_oneWeight`: expansion–addition and reduction to
  unweighted graphs.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`):
  - Section 1: chromatic symmetric function $X_G$ and principal specialization
    `\eqref{eq:symmfcteval}` (lines 187–200).
  - Section 3: deletion–contraction (`thm:deletion-contraction`, lines 576–592) and
    expansion–addition (`thm:repeated_application`, lines 594–614).
  - Section 5: stable principal evaluation $X_G(q, q^2, q^3, \dots)$ (lines 1151–1157).
-/

public section

namespace Papers.arxiv_2403_19573

section ChromaticSymmetricFunction

/-- The truncated chromatic symmetric polynomial of $G$ in $d$ variables over $R$,
$\sum_{c : V \to [d]\text{ proper}} \prod_{v \in V} x_{c(v)}$. -/
noncomputable def chromaticMvPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] (d : ℕ) : MvPolynomial (Fin d) R :=
  ∑ c : G.Coloring (Fin d), ∏ v : V, MvPolynomial.X (c v)

/-- Definitional unfolding of `chromaticMvPoly`. -/
theorem chromaticMvPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] (d : ℕ) :
    chromaticMvPoly G R d = ∑ c : G.Coloring (Fin d), ∏ v : V, MvPolynomial.X (c v) := by
  unfold chromaticMvPoly; rfl

/-- `chromaticMvPoly G R d` is symmetric and homogeneous of degree $|V|$. -/
theorem chromaticMvPoly_mem_symmetricHomogeneousSubmodule {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R : Type*) [CommRing R] (d : ℕ) :
    chromaticMvPoly G R d ∈
      TauCeti.symmetricHomogeneousSubmodule (Fin d) R (Fintype.card V) := by
  rw [TauCeti.mem_symmetricHomogeneousSubmodule, chromaticMvPoly_def]
  refine ⟨fun σ ↦ ?_, ?_⟩
  · rw [map_sum]
    simp only [map_prod, MvPolynomial.rename_X]
    let e : G.Coloring (Fin d) ≃ G.Coloring (Fin d) :=
      { toFun := fun c ↦ SimpleGraph.Coloring.mk (σ ∘ c) fun h ↦ σ.injective.ne (c.valid h)
        invFun := fun c ↦
          SimpleGraph.Coloring.mk (σ.symm ∘ c) fun h ↦ σ.symm.injective.ne (c.valid h)
        left_inv := fun c ↦ by
          apply DFunLike.coe_injective
          funext v
          exact σ.symm_apply_apply (c v)
        right_inv := fun c ↦ by
          apply DFunLike.coe_injective
          funext v
          exact σ.apply_symm_apply (c v) }
    exact Fintype.sum_equiv e _ _ fun c ↦ rfl
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ ↦ ?_
    have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset V)
      (fun v ↦ (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)) (fun _ ↦ 1)
      fun v _ ↦ MvPolynomial.isHomogeneous_X R (c v)
    simpa using h

/-- Setting the last variable to zero maps `chromaticMvPoly G R (d + 1)` to
`chromaticMvPoly G R d`. -/
theorem aeval_snoc_zero_chromaticMvPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] (d : ℕ) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0)
        (chromaticMvPoly G R (d + 1)) =
      chromaticMvPoly G R d := by
  classical
  rw [chromaticMvPoly_def, chromaticMvPoly_def, map_sum]
  simp only [map_prod, MvPolynomial.aeval_X]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : G.Coloring (Fin (d + 1)) ↦ ∀ v : V, c v ≠ Fin.last d)]
  have hzero :
      ∑ c ∈ Finset.univ.filter (fun c : G.Coloring (Fin (d + 1)) ↦
            ¬ ∀ v : V, c v ≠ Fin.last d),
          ∏ v : V, Fin.snoc (α := fun _ ↦ MvPolynomial (Fin d) R)
            (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0 (c v) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    obtain ⟨v, hv⟩ : ∃ v : V, c v = Fin.last d := by
      simpa using (Finset.mem_filter.mp hc).2
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  rw [hzero, add_zero, ← Finset.sum_coe_sort]
  let e0 : {c : G.Coloring (Fin (d + 1)) //
      c ∈ Finset.univ.filter (fun c : G.Coloring (Fin (d + 1)) ↦ ∀ v : V, c v ≠ Fin.last d)} ≃
      {c : G.Coloring (Fin (d + 1)) // ∀ v : V, c v ≠ Fin.last d} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  let e : {c : G.Coloring (Fin (d + 1)) // ∀ v : V, c v ≠ Fin.last d} ≃ G.Coloring (Fin d) :=
    { toFun := fun c ↦ SimpleGraph.Coloring.mk (fun v ↦ (c.1 v).castPred (c.2 v))
        fun {v w} hadj h ↦ by
          have hc : c.1 v = c.1 w := by
            simpa [Fin.castSucc_castPred] using congrArg Fin.castSucc h
          exact c.1.valid hadj hc
      invFun := fun c ↦
        ⟨SimpleGraph.Coloring.mk (fun v ↦ (c v).castSucc)
            fun hadj ↦ Fin.castSucc_inj.ne.mpr (c.valid hadj),
          fun v ↦ Fin.castSucc_ne_last (c v)⟩
      left_inv := fun c ↦ by
        apply Subtype.ext
        apply DFunLike.coe_injective
        funext v
        exact Fin.castSucc_castPred (c.1 v) (c.2 v)
      right_inv := fun c ↦ by
        apply DFunLike.coe_injective
        funext v
        exact Fin.castPred_castSucc (i := c v) }
  refine Fintype.sum_equiv (e0.trans e) _ _ fun c ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  have hc : c.1 v ≠ Fin.last d := (Finset.mem_filter.mp c.2).2 v
  have hcast : c.1 v = ((c.1 v).castPred hc).castSucc := (Fin.castSucc_castPred (c.1 v) hc).symm
  conv_lhs => rw [hcast]
  rw [Fin.snoc_castSucc]
  rfl

/-- Stanley's chromatic symmetric function $X_G$ as a homogeneous element of degree $|V|$ in
`TauCeti.SymmetricFunction R`. -/
noncomputable def chromaticSymm (R : Type*) [CommRing R] {V : Type*} [Fintype V]
    (G : SimpleGraph V) : TauCeti.SymmetricFunction R :=
  DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule R n) (Fintype.card V)
    ⟨fun d ↦ ⟨chromaticMvPoly G R d, chromaticMvPoly_mem_symmetricHomogeneousSubmodule G R d⟩,
      TauCeti.mem_stableSymmetricSubmodule.mpr (aeval_snoc_zero_chromaticMvPoly G R)⟩

/-- Definitional unfolding of `chromaticSymm`. -/
theorem chromaticSymm_def (R : Type*) [CommRing R] {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    chromaticSymm R G =
      DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule R n) (Fintype.card V)
        ⟨fun d ↦ ⟨chromaticMvPoly G R d, chromaticMvPoly_mem_symmetricHomogeneousSubmodule G R d⟩,
          TauCeti.mem_stableSymmetricSubmodule.mpr (aeval_snoc_zero_chromaticMvPoly G R)⟩ := by
  unfold chromaticSymm; rfl

/-- Specializing `chromaticSymm R G` to $d$ variables yields `chromaticMvPoly G R d`. -/
@[simp, grind =] theorem specialization_chromaticSymm (R : Type*) [CommRing R]
    {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    TauCeti.SymmetricFunction.specialization R d (chromaticSymm R G) =
      chromaticMvPoly G R d := by
  rw [chromaticSymm_def, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.stableSymmetricProj_mk]

/-- Principal evaluation of Stanley's chromatic symmetric function at $(q, q^2, \dots, q^n)$
recovers the unweighted $q$-chromatic counting function $\chi_G^{\mathbf{1}}(q, n)$. -/
theorem eval_principal_chromaticSymm {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    MvPolynomial.eval (fun i : Fin n ↦ q ^ ((i : ℕ) + 1))
        (TauCeti.SymmetricFunction.specialization R n (chromaticSymm R G)) =
      qChromaticOneCount G q n := by
  rw [specialization_chromaticSymm, chromaticMvPoly_def, qChromaticOneCount_def]
  simp only [map_sum, map_prod, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- Evaluating `chromaticSymm R G` at $(1, \dots, 1)$ in $n$ variables recovers the classical
chromatic polynomial count $\chi_G(n) = |G.\mathrm{Coloring}(\mathrm{Fin}\, n)|$. -/
theorem eval_one_chromaticSymm {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial.eval (fun _ : Fin n ↦ (1 : R))
        (TauCeti.SymmetricFunction.specialization R n (chromaticSymm R G)) =
      (Fintype.card (G.Coloring (Fin n)) : R) := by
  have h := eval_principal_chromaticSymm G (1 : R) n
  simp only [one_pow] at h
  rw [h, qChromaticOneCount_def]
  simp

private def coloringNatEquivColoringFin {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k n : ℕ} (hkn : k ≤ n) :
    {c : G.Coloring ℕ // ∑ v : V, (c v + 1) = k} ≃
      {c : G.Coloring (Fin n) // ∑ v : V, ((c v : ℕ) + 1) = k} where
  toFun c :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨c.1 v, by
        have hv : c.1 v + 1 ≤ ∑ w : V, (c.1 w + 1) :=
          Finset.single_le_sum (f := fun w : V ↦ c.1 w + 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        omega⟩) fun hadj h ↦ c.1.valid hadj (congrArg Fin.val h),
      c.2⟩
  invFun c :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ (c.1 v : ℕ))
        fun hadj ↦ Fin.val_injective.ne (c.1.valid hadj),
      c.2⟩
  left_inv c := by ext v; rfl
  right_inv c := by ext v; rfl

/-- The set of proper $\mathbb{N}$-colorings $c : V \to \mathbb{N}$ with weight
$\sum_{v \in V} (c(v) + 1) = k$ is finite. -/
theorem finite_coloringNatWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finite {c : G.Coloring ℕ // ∑ v : V, (c v + 1) = k} :=
  Finite.of_equiv _ (coloringNatEquivColoringFin G le_rfl).symm

/-- The stable principal evaluation power series
$X_G(q, q^2, q^3, \dots) = \sum_{k \ge 0} |\{c : V \to \mathbb{N} \text{ proper} \mid
\sum_{v \in V} (c(v) + 1) = k\}| q^k \in R[[q]]$. -/
noncomputable def stablePrincipalEval {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun k ↦
    (Fintype.card {c : G.Coloring (Fin k) // ∑ v : V, ((c v : ℕ) + 1) = k} : R)

/-- Definitional unfolding of `stablePrincipalEval`. -/
theorem stablePrincipalEval_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] :
    stablePrincipalEval G R =
      PowerSeries.mk fun k ↦
        (Fintype.card {c : G.Coloring (Fin k) // ∑ v : V, ((c v : ℕ) + 1) = k} : R) := by
  unfold stablePrincipalEval; rfl

/-- The $k$-th coefficient of `stablePrincipalEval G R` counts proper $\mathbb{N}$-colorings
with $\sum_{v \in V} (c(v) + 1) = k$. -/
theorem coeff_stablePrincipalEval {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.coeff k (stablePrincipalEval G R) =
      (Nat.card {c : G.Coloring ℕ // ∑ v : V, (c v + 1) = k} : R) := by
  rw [stablePrincipalEval_def, PowerSeries.coeff_mk,
    Nat.card_congr (coloringNatEquivColoringFin G le_rfl), Nat.card_eq_fintype_card]

/-- For every $k \le n$, the $k$-th coefficient of `stablePrincipalEval G R` agrees with the
$k$-th coefficient of the finite principal evaluation $\sum_{c : V \to [n]} X^{\sum_v (c(v)+1)}$. -/
theorem coeff_stablePrincipalEval_eq_coeff_eval_principal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R : Type*) [CommRing R] {k n : ℕ} (hkn : k ≤ n) :
    PowerSeries.coeff k (stablePrincipalEval G R) =
      PowerSeries.coeff k
        (∑ c : G.Coloring (Fin n),
          (PowerSeries.X : PowerSeries R) ^ (∑ v : V, ((c v : ℕ) + 1))) := by
  classical
  rw [coeff_stablePrincipalEval, Nat.card_congr (coloringNatEquivColoringFin G hkn),
    Nat.card_eq_fintype_card, map_sum]
  simp only [PowerSeries.coeff_X_pow]
  have hsum :
      (∑ c : G.Coloring (Fin n),
          if k = ∑ v : V, ((c v : ℕ) + 1) then (1 : R) else 0) =
        ((Finset.univ.filter fun c : G.Coloring (Fin n) ↦
            ∑ v : V, ((c v : ℕ) + 1) = k).card : R) := by
    rw [Finset.sum_boole]
    congr 2
    ext c
    simp [eq_comm]
  rw [hsum, Fintype.card_subtype]

/-- For every $k \le n$, the $k$-th coefficient of `stablePrincipalEval G R` agrees with the
$k$-th coefficient of $\chi_G^{\mathbf{1}}(X, n) \in R[[X]]$. -/
theorem coeff_stablePrincipalEval_eq_coeff_qChromaticOneCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R : Type*) [CommRing R] {k n : ℕ} (hkn : k ≤ n) :
    PowerSeries.coeff k (stablePrincipalEval G R) =
      PowerSeries.coeff k (qChromaticOneCount G (PowerSeries.X : PowerSeries R) n) := by
  rw [coeff_stablePrincipalEval_eq_coeff_eval_principal G R hkn, qChromaticOneCount_def]

end ChromaticSymmetricFunction

section DeletionContraction

/-- Contracted vertex weights along `e : Sym2 V`, summing $\lambda_v$ over the fiber of
`SimpleGraph.contractProj e`. -/
noncomputable def contractWeight {V : Type*} [Fintype V] (lam : V → ℕ) (e : Sym2 V)
    (c : Quotient (SimpleGraph.edgeSetoid e)) : ℕ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v ↦ SimpleGraph.contractProj e v = c), lam v

/-- Definitional unfolding of `contractWeight`. -/
theorem contractWeight_def {V : Type*} [Fintype V] (lam : V → ℕ) (e : Sym2 V)
    (c : Quotient (SimpleGraph.edgeSetoid e)) :
    contractWeight lam e c = by
      classical
      exact ∑ v ∈ Finset.univ.filter (fun v ↦ SimpleGraph.contractProj e v = c), lam v := by
  classical
  unfold contractWeight
  exact Finset.sum_congr (Finset.filter_congr_decidable Finset.univ _ _) fun _ _ ↦ rfl

/-- Sum-over-fiber characterization of `contractWeight` for any decidable equality on the fiber.
-/
theorem contractWeight_eq_sum_fiber {V : Type*} [Fintype V] (lam : V → ℕ) (e : Sym2 V)
    (c : Quotient (SimpleGraph.edgeSetoid e))
    [DecidablePred (fun v ↦ SimpleGraph.contractProj e v = c)] :
    contractWeight lam e c =
      ∑ v ∈ Finset.univ.filter (fun v ↦ SimpleGraph.contractProj e v = c), lam v := by
  classical
  unfold contractWeight
  exact Finset.sum_congr (Finset.filter_congr_decidable Finset.univ _ _) fun _ _ ↦ rfl

/-- Contracting an edge preserves positivity of vertex weights. -/
theorem contractWeight_pos {V : Type*} [Fintype V] {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v)
    (e : Sym2 V) (c : Quotient (SimpleGraph.edgeSetoid e)) :
    0 < contractWeight lam e c := by
  classical
  obtain ⟨v, rfl⟩ := Quotient.exists_rep c
  rw [contractWeight_eq_sum_fiber]
  exact Finset.sum_pos (fun w _ ↦ hlam w) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩

private lemma sum_contractWeight_mul {V : Type*} [Fintype V] (lam : V → ℕ) (e : Sym2 V)
    [Fintype (Quotient (SimpleGraph.edgeSetoid e))]
    (g : Quotient (SimpleGraph.edgeSetoid e) → ℕ) :
    ∑ c : Quotient (SimpleGraph.edgeSetoid e), contractWeight lam e c * g c =
      ∑ v : V, lam v * g (SimpleGraph.contractProj e v) := by
  classical
  have hfib :
      ∑ c ∈ (Finset.univ : Finset (Quotient (SimpleGraph.edgeSetoid e))),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ SimpleGraph.contractProj e v = c),
            lam v * g (SimpleGraph.contractProj e v) =
        ∑ v : V, lam v * g (SimpleGraph.contractProj e v) :=
    Finset.sum_fiberwise_of_maps_to (fun v _ ↦ Finset.mem_univ _) _
  rw [← hfib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [contractWeight_eq_sum_fiber, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [(Finset.mem_filter.mp hv).2]

private noncomputable def coloringDeleteEdgesEquivSum {V α : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).Coloring α ≃
      G.Coloring α ⊕ (G.contractEdge s(u, v)).Coloring α :=
  let _ := Classical.propDecidable
  let π := SimpleGraph.contractProj s(u, v)
  { toFun := fun C ↦
      if hne : C u ≠ C v then
        .inl (SimpleGraph.Coloring.mk C fun {x y} hxy ↦ by
          by_cases hp : s(x, y) = s(u, v)
          · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hne, hne.symm]
          · exact C.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hp⟩))
      else
        have heq : C u = C v := not_ne_iff.mp hne
        .inr (SimpleGraph.Coloring.mk
          (Quotient.lift C fun a b hab ↦ by
            rcases hab with rfl | hpair
            · rfl
            · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [heq, heq.symm])
          fun {c₁ c₂} hadj ↦ by
            obtain ⟨hcne, x, y, hxy, rfl, rfl⟩ := SimpleGraph.contractEdge_adj_iff.mp hadj
            have hp : s(x, y) ≠ s(u, v) :=
              fun h ↦ hcne (SimpleGraph.contractProj_eq_iff.mpr (.inr h))
            exact C.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hp⟩))
    invFun := Sum.elim
      (fun C ↦ SimpleGraph.Coloring.mk C fun hxy ↦
        C.valid (SimpleGraph.deleteEdges_adj.mp hxy).1)
      (fun C ↦ SimpleGraph.Coloring.mk (fun x ↦ C (π x)) fun {x y} hxy ↦ by
        obtain ⟨hxyG, hp_ne⟩ := SimpleGraph.deleteEdges_adj.mp hxy
        have hcne : π x ≠ π y :=
          fun hp ↦ hp_ne ((SimpleGraph.contractProj_eq_iff.mp hp).resolve_left hxyG.ne)
        exact C.valid (SimpleGraph.contractEdge_adj_iff.mpr ⟨hcne, x, y, hxyG, rfl, rfl⟩))
    left_inv := fun C ↦ by
      dsimp only
      split_ifs <;> exact DFunLike.ext _ _ fun _ ↦ rfl
    right_inv := by
      rintro (C | C)
      · have hne : C u ≠ C v := C.valid huv
        dsimp only [Sum.elim_inl]
        split_ifs with h
        · exact congrArg Sum.inl (DFunLike.ext _ _ fun _ ↦ rfl)
        · exact False.elim (h hne)
      · have heq : C (π u) = C (π v) :=
          congrArg C (SimpleGraph.contractProj_eq_iff.mpr (.inr rfl))
        dsimp only [Sum.elim_inr]
        split_ifs with h
        · exact False.elim (h heq)
        · refine congrArg Sum.inr (DFunLike.ext _ _ fun c ↦ ?_)
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c
          rfl }

/-- Weighted deletion–contraction identity for `qChromaticCount`: for any adjacent pair
$G.\mathrm{Adj}\, u\, v$,
$\chi_G^\lambda(q, n) = \chi_{G \setminus uv}^\lambda(q, n) -
\chi_{G / uv}^{\lambda'}(q, n)$. -/
theorem qChromaticCount_deletion_contraction {V : Type*} [Fintype V]
    (G : SimpleGraph V) (lam : V → ℕ) {u v : V} (huv : G.Adj u v)
    [Fintype (Quotient (SimpleGraph.edgeSetoid s(u, v)))]
    {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticCount G lam q n =
      qChromaticCount (G.deleteEdges {s(u, v)}) lam q n -
        qChromaticCount (G.contractEdge s(u, v)) (contractWeight lam s(u, v)) q n := by
  classical
  rw [qChromaticCount_def, qChromaticCount_def, qChromaticCount_def]
  let f : G.Coloring (Fin n) ⊕ (G.contractEdge s(u, v)).Coloring (Fin n) → R :=
    Sum.elim (fun c ↦ q ^ ∑ w : V, lam w * ((c w : ℕ) + 1))
      (fun c ↦ q ^ ∑ w : Quotient (SimpleGraph.edgeSetoid s(u, v)),
        contractWeight lam s(u, v) w * ((c w : ℕ) + 1))
  have hsum :
      (∑ c : (G.deleteEdges {s(u, v)}).Coloring (Fin n),
          q ^ ∑ w : V, lam w * ((c w : ℕ) + 1)) =
        (∑ c : G.Coloring (Fin n), q ^ ∑ w : V, lam w * ((c w : ℕ) + 1)) +
          ∑ c : (G.contractEdge s(u, v)).Coloring (Fin n),
            q ^ ∑ w : Quotient (SimpleGraph.edgeSetoid s(u, v)),
              contractWeight lam s(u, v) w * ((c w : ℕ) + 1) := by
    calc
      (∑ c : (G.deleteEdges {s(u, v)}).Coloring (Fin n),
          q ^ ∑ w : V, lam w * ((c w : ℕ) + 1))
        = ∑ x : G.Coloring (Fin n) ⊕ (G.contractEdge s(u, v)).Coloring (Fin n), f x := by
            symm
            refine Fintype.sum_equiv (coloringDeleteEdgesEquivSum huv (α := Fin n)).symm f _
              fun x ↦ ?_
            rcases x with c | c
            · rfl
            · change q ^ ∑ w : Quotient (SimpleGraph.edgeSetoid s(u, v)),
                  contractWeight lam s(u, v) w * ((c w : ℕ) + 1) =
                q ^ ∑ w : V, lam w * ((c (SimpleGraph.contractProj s(u, v) w) : ℕ) + 1)
              congr 1
              exact sum_contractWeight_mul lam s(u, v) fun qpt ↦ (c qpt : ℕ) + 1
      _ = ∑ c : G.Coloring (Fin n), f (Sum.inl c) +
            ∑ c : (G.contractEdge s(u, v)).Coloring (Fin n), f (Sum.inr c) :=
          Fintype.sum_sum_type f
      _ = _ := rfl
  rw [hsum]
  ring

end DeletionContraction

section ExpansionAddition

/-- The expansion graph $\mathrm{exp}(G, u)$ on `Option V`, obtained by duplicating $u$ into
`none` and `some u` with identical neighborhoods and no edge between them. -/
def expandGraph {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => G.Adj u b
    | some a, none => G.Adj u a
    | none, none => False
  symm := ⟨fun x y h ↦ by
    cases x with
    | none =>
      cases y with
      | none => exact h
      | some b => exact h
    | some a =>
      cases y with
      | none => exact h
      | some b => exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

/-- Adjacency between two `some` vertices in `expandGraph G u`. -/
@[simp, grind =] theorem expandGraph_adj_some_some {V : Type*} (G : SimpleGraph V) (u a b : V) :
    (expandGraph G u).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

/-- Adjacency between `none` and `some b` in `expandGraph G u`. -/
@[simp, grind =] theorem expandGraph_adj_none_some {V : Type*} (G : SimpleGraph V) (u b : V) :
    (expandGraph G u).Adj none (some b) ↔ G.Adj u b := Iff.rfl

/-- Adjacency between `some a` and `none` in `expandGraph G u`. -/
@[simp, grind =] theorem expandGraph_adj_some_none {V : Type*} (G : SimpleGraph V) (u a : V) :
    (expandGraph G u).Adj (some a) none ↔ G.Adj u a := Iff.rfl

/-- `none` is not adjacent to itself in `expandGraph G u`. -/
theorem expandGraph_adj_none_none {V : Type*} (G : SimpleGraph V) (u : V) :
    ¬ (expandGraph G u).Adj none none := id

/-- The addition graph $\mathrm{add}(G, u)$ on `Option V`, obtained by adding the edge
`s(none, some u)` to `expandGraph G u`. -/
def addGraph {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph (Option V) where
  Adj x y := (expandGraph G u).Adj x y ∨ (x = none ∧ y = some u) ∨ (x = some u ∧ y = none)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (expandGraph G u).loopless.irrefl x h
    · exact Option.some_ne_none u (h2.symm.trans h1)
    · exact Option.some_ne_none u (h1.symm.trans h2)⟩

/-- Adjacency in `addGraph G u`. -/
@[simp, grind =] theorem addGraph_adj {V : Type*} (G : SimpleGraph V) (u : V)
    (x y : Option V) :
    (addGraph G u).Adj x y ↔
      (expandGraph G u).Adj x y ∨ (x = none ∧ y = some u) ∨ (x = some u ∧ y = none) := Iff.rfl

/-- Weight vector obtained by splitting vertex $u$ into `none` (weight $1$) and `some u` (weight
$\lambda_u - 1$). -/
def splitWeight {V : Type*} [DecidableEq V] (lam : V → ℕ) (u : V) : Option V → ℕ
  | none => 1
  | some w => if w = u then lam u - 1 else lam w

/-- Value of `splitWeight` on `none`. -/
@[simp, grind =] theorem splitWeight_none {V : Type*} [DecidableEq V] (lam : V → ℕ) (u : V) :
    splitWeight lam u none = 1 := by
  unfold splitWeight; rfl

/-- Value of `splitWeight` on `some w`. -/
@[simp, grind =] theorem splitWeight_some {V : Type*} [DecidableEq V] (lam : V → ℕ) (u w : V) :
    splitWeight lam u (some w) = if w = u then lam u - 1 else lam w := by
  unfold splitWeight; rfl

private lemma deleteEdges_addGraph_eq_expandGraph {V : Type*} (G : SimpleGraph V) (u : V) :
    (addGraph G u).deleteEdges {s(some u, none)} = expandGraph G u := by
  ext x y
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, addGraph_adj]
  constructor
  · rintro ⟨h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hs⟩
    · exact h
    · exact False.elim (hs Sym2.eq_swap)
    · exact False.elim (hs rfl)
  · intro h
    refine ⟨Or.inl h, fun hs ↦ ?_⟩
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at h
    · simp at h

private def isoContractAddGraph {V : Type*} (G : SimpleGraph V) (u : V) :
    G ≃g (addGraph G u).contractEdge s(some u, none) where
  toFun v := SimpleGraph.contractProj s(some u, none) (some v)
  invFun := Quotient.lift (Option.elim · u id) fun x y hxy ↦ by
    rcases hxy with rfl | hxy
    · rfl
    · rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  left_inv v := rfl
  right_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    cases x with
    | none => exact SimpleGraph.contractProj_eq_iff.mpr (.inr rfl)
    | some v => rfl
  map_rel_iff' {a b} := by
    change ((addGraph G u).contractEdge s(some u, none)).Adj
        (SimpleGraph.contractProj s(some u, none) (some a))
        (SimpleGraph.contractProj s(some u, none) (some b)) ↔ G.Adj a b
    rw [SimpleGraph.contractEdge_adj_iff]
    constructor
    · rintro ⟨hne, x, y, hadj, hx, hy⟩
      rw [SimpleGraph.contractProj_eq_iff, Sym2.eq_iff] at hx hy
      have hx' : x = some a ∨ (x = none ∧ a = u) := by
        rcases hx with rfl | ⟨_, h2⟩ | ⟨rfl, h2⟩
        · exact Or.inl rfl
        · exact False.elim (Option.some_ne_none a h2)
        · exact Or.inr ⟨rfl, Option.some.inj h2⟩
      have hy' : y = some b ∨ (y = none ∧ b = u) := by
        rcases hy with rfl | ⟨_, h2⟩ | ⟨rfl, h2⟩
        · exact Or.inl rfl
        · exact False.elim (Option.some_ne_none b h2)
        · exact Or.inr ⟨rfl, Option.some.inj h2⟩
      rcases hx' with rfl | ⟨rfl, rfl⟩ <;> rcases hy' with rfl | ⟨rfl, rfl⟩
      · simpa using hadj
      · rcases (addGraph_adj G b _ _).mp hadj with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ((expandGraph_adj_some_none G b a).mp h).symm
        · exact False.elim (Option.some_ne_none a h1)
        · exact False.elim (hne (by rw [Option.some.inj h1]))
      · rcases (addGraph_adj G a _ _).mp hadj with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (expandGraph_adj_none_some G a b).mp h
        · exact False.elim (hne (by rw [Option.some.inj h2]))
        · exact False.elim (Option.some_ne_none _ h1.symm)
      · exact False.elim ((addGraph G _).loopless.irrefl none hadj)
    · intro hab
      refine ⟨?_, some a, some b, Or.inl hab, rfl, rfl⟩
      intro heq
      rw [SimpleGraph.contractProj_eq_iff, Sym2.eq_iff] at heq
      rcases heq with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj hab (Option.some.inj h)
      · exact Option.some_ne_none b h2
      · exact Option.some_ne_none a h1

/-- Expansion–addition identity for `qChromaticCount`: whenever $1 \le \lambda_u$,
$\chi_G^\lambda(q, n) = \chi_{\mathrm{exp}(G, u)}^{\lambda'}(q, n) -
\chi_{\mathrm{add}(G, u)}^{\lambda'}(q, n)$. -/
theorem qChromaticCount_expand_sub_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : V → ℕ) (u : V) (hu : 1 ≤ lam u)
    {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticCount G lam q n =
      qChromaticCount (expandGraph G u) (splitWeight lam u) q n -
        qChromaticCount (addGraph G u) (splitWeight lam u) q n := by
  classical
  let _ : Fintype (Quotient (SimpleGraph.edgeSetoid s(some u, none))) := Quotient.fintype _
  have hadj : (addGraph G u).Adj (some u) none := by simp
  have hdc := qChromaticCount_deletion_contraction (addGraph G u) (splitWeight lam u) hadj q n
  rw [deleteEdges_addGraph_eq_expandGraph] at hdc
  have hcongr :
      qChromaticCount G lam q n =
        qChromaticCount ((addGraph G u).contractEdge s(some u, none))
          (contractWeight (splitWeight lam u) s(some u, none)) q n := by
    refine qChromaticCount_congr (isoContractAddGraph G u) (fun v ↦ ?_) q n
    change contractWeight (splitWeight lam u) s(some u, none)
        (SimpleGraph.contractProj s(some u, none) (some v)) = lam v
    rw [contractWeight_eq_sum_fiber]
    by_cases hv : v = u
    · subst hv
      have hfilt :
          Finset.univ.filter (fun x : Option V ↦
              SimpleGraph.contractProj s(some v, none) x =
                SimpleGraph.contractProj s(some v, none) (some v)) =
            {none, some v} := by
        ext x
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _),
          SimpleGraph.contractProj_eq_iff, Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨_, h2⟩ | ⟨rfl, _⟩)
          · exact Or.inr rfl
          · exact False.elim (Option.some_ne_none v h2)
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl rfl
      rw [hfilt, Finset.sum_pair (Option.some_ne_none v).symm, splitWeight_none,
        splitWeight_some]
      simp only [↓reduceIte]
      omega
    · have hfilt :
          Finset.univ.filter (fun x : Option V ↦
              SimpleGraph.contractProj s(some u, none) x =
                SimpleGraph.contractProj s(some u, none) (some v)) =
            {some v} := by
        ext x
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _),
          SimpleGraph.contractProj_eq_iff, Sym2.eq_iff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨_, h2⟩ | ⟨_, h2⟩)
          · rfl
          · exact False.elim (Option.some_ne_none v h2)
          · exact False.elim (hv (Option.some.inj h2))
        · exact Or.inl
      rw [hfilt, Finset.sum_singleton, splitWeight_some, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
  rw [← hcongr] at hdc
  rw [hdc]
  ring

private lemma sum_splitWeight {V : Type*} [Fintype V] [DecidableEq V]
    (lam : V → ℕ) (u : V) (hu : 1 ≤ lam u) :
    ∑ w : Option V, splitWeight lam u w = ∑ v : V, lam v := by
  rw [Fintype.sum_option, splitWeight_none]
  simp only [splitWeight_some]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun v : V ↦ if v = u then lam u - 1 else lam v) (Finset.mem_univ u)
  have hsplit2 := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ u)
  have hrest :
      ∑ v ∈ Finset.univ.erase u, (if v = u then lam u - 1 else lam v) =
        ∑ v ∈ Finset.univ.erase u, lam v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [(Finset.mem_erase.mp hv).1]
  rw [← hsplit, hrest, ← hsplit2]
  simp only [↓reduceIte]
  omega

private lemma sum_splitWeight_sub_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    (lam : V → ℕ) (u : V) (hu : 2 ≤ lam u) :
    ∑ w : Option V, (splitWeight lam u w - 1) < ∑ v : V, (lam v - 1) := by
  rw [Fintype.sum_option, splitWeight_none, Nat.sub_self, zero_add]
  simp only [splitWeight_some]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun v : V ↦ (if v = u then lam u - 1 else lam v) - 1) (Finset.mem_univ u)
  have hsplit2 := Finset.add_sum_erase Finset.univ (fun v : V ↦ lam v - 1) (Finset.mem_univ u)
  have hrest :
      ∑ v ∈ Finset.univ.erase u, ((if v = u then lam u - 1 else lam v) - 1) =
        ∑ v ∈ Finset.univ.erase u, (lam v - 1) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [(Finset.mem_erase.mp hv).1]
  rw [← hsplit, hrest, ← hsplit2]
  simp only [↓reduceIte]
  omega

private lemma list_sum_map_neg {α R : Type*} [Ring R] (f : α → R) (l : List α) :
    -(l.map f).sum = (l.map fun x ↦ -f x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

private lemma exists_list_oneWeight_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ),
      (∀ v : V, 0 < lam v) →
      (∑ v : V, (lam v - 1)) = m →
      ∃ terms : List (ℤ × SimpleGraph (Fin (∑ v : V, lam v))),
        ∀ (n : ℕ),
          qChromaticCount G lam (Polynomial.X : Polynomial ℤ) n =
            (terms.map fun p ↦ (p.1 : Polynomial ℤ) *
              qChromaticOneCount p.2 (Polynomial.X : Polynomial ℤ) n).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G lam hlam hm
    classical
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hones : ∀ v : V, lam v = 1 := by
        intro v
        have hv : lam v - 1 = 0 := Finset.sum_eq_zero_iff.mp hm v (Finset.mem_univ v)
        have hpos := hlam v
        omega
      have hcard : Fintype.card V = ∑ v : V, lam v := by
        calc
          Fintype.card V = ∑ _ : V, 1 := by simp
          _ = ∑ v : V, lam v := Finset.sum_congr rfl fun v _ ↦ (hones v).symm
      let e : V ≃ Fin (∑ v : V, lam v) := Fintype.equivFinOfCardEq hcard
      let H : SimpleGraph (Fin (∑ v : V, lam v)) := G.comap e.symm
      refine ⟨[(1, H)], fun n ↦ ?_⟩
      have hiso : G ≃g H :=
        { toEquiv := e
          map_rel_iff' := fun {a b} ↦ by simp [H] }
      have hq :
          qChromaticCount G lam (Polynomial.X : Polynomial ℤ) n =
            qChromaticOneCount H (Polynomial.X : Polynomial ℤ) n := by
        have h1 :
            qChromaticOneCount H (Polynomial.X : Polynomial ℤ) n =
              qChromaticCount H (fun _ ↦ 1) (Polynomial.X : Polynomial ℤ) n := by
          rw [qChromaticOneCount_def, qChromaticCount_def]
          simp
        rw [h1]
        exact qChromaticCount_congr hiso (fun v ↦ (hones v).symm) (Polynomial.X : Polynomial ℤ) n
      simp [hq]
    · have hex : ∃ u : V, lam u - 1 ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have : ∑ v : V, (lam v - 1) = 0 := Finset.sum_eq_zero fun v _ ↦ hnone v
        omega
      obtain ⟨u, hu⟩ := hex
      have hu2 : 2 ≤ lam u := by have := hlam u; omega
      have hsplit_pos : ∀ w : Option V, 0 < splitWeight lam u w := by
        intro w
        cases w with
        | none => simp
        | some v =>
          simp only [splitWeight_some]
          split_ifs with hv
          · omega
          · exact hlam v
      have hlt : ∑ w : Option V, (splitWeight lam u w - 1) < m := by
        rw [← hm]
        exact sum_splitWeight_sub_one_lt lam u hu2
      have hsum : ∑ w : Option V, splitWeight lam u w = ∑ v : V, lam v :=
        sum_splitWeight lam u (by omega)
      obtain ⟨terms₁, hterms₁⟩ :=
        ih _ hlt (expandGraph G u) (splitWeight lam u) hsplit_pos rfl
      obtain ⟨terms₂, hterms₂⟩ :=
        ih _ hlt (addGraph G u) (splitWeight lam u) hsplit_pos rfl
      let castG : SimpleGraph (Fin (∑ w : Option V, splitWeight lam u w)) →
          SimpleGraph (Fin (∑ v : V, lam v)) :=
        fun H ↦ H.comap (Fin.cast hsum.symm)
      have hcast_one : ∀ (H : SimpleGraph (Fin (∑ w : Option V, splitWeight lam u w))) (n : ℕ),
          qChromaticOneCount (castG H) (Polynomial.X : Polynomial ℤ) n =
            qChromaticOneCount H (Polynomial.X : Polynomial ℤ) n := by
        intro H n
        refine qChromaticOneCount_congr
          { toEquiv := finCongr hsum.symm
            map_rel_iff' := fun {a b} ↦ by simp [castG] } (Polynomial.X : Polynomial ℤ) n
      refine ⟨(terms₁.map fun p ↦ (p.1, castG p.2)) ++
          (terms₂.map fun p ↦ (-p.1, castG p.2)), fun n ↦ ?_⟩
      rw [qChromaticCount_expand_sub_add G lam u (by omega) (Polynomial.X : Polynomial ℤ) n,
        hterms₁ n, hterms₂ n, List.map_append, List.sum_append, sub_eq_add_neg]
      congr 1
      · simp only [List.map_map, Function.comp_def, hcast_one]
      · rw [list_sum_map_neg]
        simp only [List.map_map, Function.comp_def, Int.cast_neg, neg_mul, hcast_one]

/-- Any weighted $q$-chromatic counting function $\chi_G^\lambda(q, n)$ with positive vertex weights
$\lambda : V \to \mathbb{Z}_{>0}$ can be written as a $\mathbb{Z}$-linear combination of
unweighted $q$-chromatic counts $\chi_{H_i}^{\mathbf{1}}(q, n)$ on graphs with
$\Lambda = \sum_{v \in V} \lambda_v$ vertices. -/
theorem qChromaticCount_eq_sum_oneWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    ∃ terms : List (ℤ × SimpleGraph (Fin (∑ v : V, lam v))),
      ∀ {R : Type*} [CommRing R] (q : R) (n : ℕ),
        qChromaticCount G lam q n =
          (terms.map fun p ↦ (p.1 : R) * qChromaticOneCount p.2 q n).sum := by
  obtain ⟨terms, hterms⟩ := exists_list_oneWeight_aux (∑ v : V, (lam v - 1)) G lam hlam rfl
  refine ⟨terms, fun {R} _ q n ↦ ?_⟩
  have heval := congrArg (Polynomial.aeval q) (hterms n)
  have hmap_lhs :
      Polynomial.aeval q (qChromaticCount G lam (Polynomial.X : Polynomial ℤ) n) =
        qChromaticCount G lam q n := by
    rw [qChromaticCount_def, qChromaticCount_def, map_sum]
    simp
  have hmap_one : ∀ (H : SimpleGraph (Fin (∑ v : V, lam v))),
      Polynomial.aeval q (qChromaticOneCount H (Polynomial.X : Polynomial ℤ) n) =
        qChromaticOneCount H q n := by
    intro H
    rw [qChromaticOneCount_def, qChromaticOneCount_def, map_sum]
    simp
  rw [hmap_lhs, map_list_sum] at heval
  simpa [List.map_map, Function.comp_def, hmap_one] using heval

end ExpansionAddition

end Papers.arxiv_2403_19573
