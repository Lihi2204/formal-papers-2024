/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Brennan, Susan Morey, "Regular
   Edges, Matchings and Hilbert Series", arXiv:2412.10335, https://arxiv.org/abs/2412.10335,
   DOI: https://doi.org/10.1007/s10801-025-01495-3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.FVector
public import Papers.arxiv_2412_10335.Defs
public import Papers.arxiv_2412_10335.RegularSequences

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import PaperLib.RingTheory.StanleyReisner.Defs
import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Papers.arxiv_2412_10335.AssociatedPrimes
import Papers.arxiv_2412_10335.RegularEdges
import Papers.arxiv_2412_10335.WellCovered
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence

/-!
# Hilbert Series and $h$-Vectors of Edge Ideals of Graphs

Formalization of Section 7 (*Application to Hilbert Series of Edge Ideals of Graphs*) of Brennan
and Morey, *Regular Edges, Matchings and Hilbert Series* (`arXiv:2412.10335`,
DOI `10.1007/s10801-025-01495-3`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

1. **Monomial basis, generating function, and Stanley's formula**:
   `LoopGraph.survivingMonomials`, `LoopGraph.edgeRingGradingEquivFinsupp`,
   `LoopGraph.finrank_edgeRingGrading_eq_ncard`, `posTupleSeries`,
   `LoopGraph.edgeRingHilbertSeries_eq_sum_indep`, `LoopGraph.hSeries_eq_sum_indep`,
   `edgeRing_hSeries_eq_sum_faceCount`, `stanley_hVector_eq_sum`,
   `edgeRingHVector_eq_lowerSet_hVector`, `edgeRingHVector_eq_zero_of_gt`, `edgeRingHVector_zero`,
   `edgeRingHilbertSeries_mul_one_sub_X_pow`, `LoopGraph.hVector_of_loops_eq_univ`,
   `LoopGraph.hSeries_of_loops_eq_compl_singleton`,
   `LoopGraph.hVector_of_loops_eq_compl_singleton_zero`,
   `LoopGraph.hVector_of_loops_eq_compl_singleton_succ`.
2. **Lemma `\label{HS equal}`**: `LoopGraph.edgeRingHilbertSeries_contractEdge`,
   `LoopGraph.edgeRingHilbertSeries_polarizeEdge`, `LoopGraph.hSeries_contractEdge`,
   `LoopGraph.hSeries_polarizeEdge`, `LoopGraph.hVector_contractEdge`,
   `LoopGraph.hVector_polarizeEdge`.
3. **Proposition `\label{HS}`**: `LoopGraph.edgeRingHilbertSeries_polarizeEdges`,
   `LoopGraph.edgeRingHilbertSeries_contractEdges`, `LoopGraph.krullDimNat_polarizeEdges`,
   `LoopGraph.krullDimNat_contractEdges`, `LoopGraph.hSeries_contractEdges`,
   `LoopGraph.hSeries_polarizeEdges`, `LoopGraph.hVector_contractEdges`,
   `LoopGraph.hVector_polarizeEdges` (and `IsPriorSeparableEdgeList` versions).
4. **Corollary `\label{CM}`, Theorem `\label{main}`, and the induced-matching degree bound**:
   `LoopGraph.polarizeEdges_base_adj_iff_of_notMem_removedVerts`,
   `notMem_removedVerts_iff_exists_fst`, `loops_contractEdges_of_perfectMatching`,
   `contractEdges_base_adj_of_perfectMatching`, `polarizeEdges_induce_fst_iso_contractEdges`,
   `edgeRingHVector_eq_faceCount_polarizeEdges`,
   `edgeRingHVector_eq_card_inducedMatchings_subset_of_isSeparable`,
   `edgeRingHVector_eq_card_inducedMatchings_subset`, `le_indMatchNum_of_hVector_ne_zero`,
   `hVector_support_nonempty`, `max_hVector_support_le_indMatchNum`.
-/

public section

namespace Papers.arxiv_2412_10335

open _root_.SimpleGraph MvPolynomial

/-! ### 1. Monomial Basis, Finite-Dimensionality, and Generating Function Formula -/

section MonomialBasisAndStanley

variable {V : Type*}

/-- Exponent vectors of degree `n` whose monomials survive in `G.EdgeRing k`. -/
def LoopGraph.survivingMonomials (G : LoopGraph V) (n : ℕ) : Set (V →₀ ℕ) :=
  {m : V →₀ ℕ | m.sum (fun _ e ↦ e) = n ∧ G.base.IsIndepSet (m.support : Set V) ∧
    ∀ v ∈ G.loops, m v ≤ 1}

/-- Definitional unfolding of `LoopGraph.survivingMonomials`. -/
theorem LoopGraph.survivingMonomials_def (G : LoopGraph V) (n : ℕ) :
    G.survivingMonomials n =
      {m : V →₀ ℕ | m.sum (fun _ e ↦ e) = n ∧ G.base.IsIndepSet (m.support : Set V) ∧
        ∀ v ∈ G.loops, m v ≤ 1} := by rfl

/-- Membership characterization for `LoopGraph.survivingMonomials`. -/
@[simp]
theorem LoopGraph.mem_survivingMonomials (G : LoopGraph V) (n : ℕ) (m : V →₀ ℕ) :
    m ∈ G.survivingMonomials n ↔
      m.sum (fun _ e ↦ e) = n ∧ G.base.IsIndepSet (m.support : Set V) ∧
        ∀ v ∈ G.loops, m v ≤ 1 := by rfl

/-- `m ∈ G.survivingMonomials n` iff `m` has degree `n` and `monomial m 1 ∉ G.edgeIdeal R`. -/
theorem LoopGraph.mem_survivingMonomials_iff_notMem_edgeIdeal (R : Type*) [CommSemiring R]
    [Nontrivial R] (G : LoopGraph V) (n : ℕ) (m : V →₀ ℕ) :
    m ∈ G.survivingMonomials n ↔
      m.sum (fun _ e ↦ e) = n ∧ monomial m (1 : R) ∉ G.edgeIdeal R := by
  rw [G.mem_survivingMonomials, G.monomial_one_mem_edgeIdeal_iff R]
  refine and_congr_right fun _ ↦ ?_
  push Not
  refine and_congr ⟨fun hind u v huv hu ↦ ?_, fun h u hu v hv _ huv ↦ ?_⟩
    (forall₂_congr fun _ _ ↦ by omega)
  · by_contra hv
    exact hind (Finsupp.mem_support_iff.mpr (by omega))
      (Finsupp.mem_support_iff.mpr (by omega)) huv.ne huv
  · have hlt := h u v huv (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu))
    have hv1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    omega

/-- For a finite vertex type `V`, `G.survivingMonomials n` is finite for every `n : ℕ`. -/
theorem LoopGraph.finite_survivingMonomials [Finite V] (G : LoopGraph V) (n : ℕ) :
    (G.survivingMonomials n).Finite := by
  let f : G.survivingMonomials n → (V → Fin (n + 1)) := fun m v ↦
    ⟨m.1 v, Nat.lt_succ_of_le <| by
      calc m.1 v ≤ m.1.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum]
            by_cases hv : v ∈ m.1.support
            · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
            · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
        _ = n := m.2.1⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f fun m₁ m₂ h ↦ Subtype.ext <|
    Finsupp.ext fun v ↦ congrArg Fin.val (congrFun h v))

private noncomputable def survivingTrunc (k : Type*) [Field k] (G : LoopGraph V) (n : ℕ) :
    MvPolynomial V k →ₗ[k] (G.survivingMonomials n →₀ k) :=
  let _ := Classical.decPred (· ∈ G.survivingMonomials n)
  { toFun := fun f ↦
      Finsupp.subtypeDomain (· ∈ G.survivingMonomials n) (AddMonoidAlgebra.coeffLinearEquiv k f)
    map_add' := fun f g ↦ by ext m; simp [Finsupp.subtypeDomain_apply]
    map_smul' := fun c f ↦ by ext m; simp [Finsupp.subtypeDomain_apply] }

private lemma survivingTrunc_apply (k : Type*) [Field k] (G : LoopGraph V) (n : ℕ)
    (f : MvPolynomial V k) (m : G.survivingMonomials n) :
    survivingTrunc k G n f m = f.coeff m.1 := rfl

private lemma edgeIdeal_le_ker_survivingTrunc (k : Type*) [Field k] (G : LoopGraph V) (n : ℕ) :
    (G.edgeIdeal k).restrictScalars k ≤ LinearMap.ker (survivingTrunc k G n) := by
  intro f hf; rw [LinearMap.mem_ker]; ext m
  rw [survivingTrunc_apply, Finsupp.zero_apply]
  by_contra hne
  exact ((G.mem_survivingMonomials_iff_notMem_edgeIdeal k n m.1).mp m.2).2
    ((G.isMonomialIdeal_edgeIdeal k).mem_iff.mp hf m.1 (mem_support_iff.mpr hne))

/-- Explicit `k`-linear equivalence between `G.edgeRingGrading k n` and
`G.survivingMonomials n →₀ k`. -/
noncomputable def LoopGraph.edgeRingGradingEquivFinsupp (k : Type*) [Field k]
    (G : LoopGraph V) (n : ℕ) :
    G.edgeRingGrading k n ≃ₗ[k] (G.survivingMonomials n →₀ k) := by
  classical
  let L : G.EdgeRing k →ₗ[k] (G.survivingMonomials n →₀ k) :=
    ((G.edgeIdeal k).restrictScalars k).liftQ (survivingTrunc k G n)
      (edgeIdeal_le_ker_survivingTrunc k G n)
  have hL_mk : ∀ f : MvPolynomial V k,
      L (Ideal.Quotient.mk (G.edgeIdeal k) f) = survivingTrunc k G n f := fun _ ↦ rfl
  let fwd : G.edgeRingGrading k n →ₗ[k] (G.survivingMonomials n →₀ k) :=
    L ∘ₗ (G.edgeRingGrading k n).subtype
  have hmem_mon : ∀ m : G.survivingMonomials n,
      G.edgeRingMk k (monomial m.1 (1 : k)) ∈ G.edgeRingGrading k n := fun m ↦ by
    rw [LoopGraph.edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
    exact ⟨monomial m.1 (1 : k), (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.isHomogeneous_monomial (1 : k) m.2.1),
      by rw [LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]⟩
  let bwd : (G.survivingMonomials n →₀ k) →ₗ[k] G.edgeRingGrading k n :=
    Finsupp.linearCombination k fun m ↦ ⟨G.edgeRingMk k (monomial m.1 (1 : k)), hmem_mon m⟩
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext m d
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, fwd, Submodule.coe_subtype,
      LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk, hL_mk, survivingTrunc_apply,
      coeff_monomial]
    by_cases hmd : m = d
    · subst hmd; simp
    · rw [ite_eq_right (fun h : m.1 = d.1 ↦ hmd (Subtype.ext h)),
        Finsupp.single_eq_of_ne (Ne.symm hmd)]
  · apply LinearMap.ext; rintro ⟨z, hz⟩; apply Subtype.ext
    have hz' := hz
    rw [LoopGraph.edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hz
    obtain ⟨f, hf, rfl⟩ := hz
    rw [MvPolynomial.mem_homogeneousSubmodule] at hf
    change (bwd (fwd ⟨Ideal.Quotient.mk (G.edgeIdeal k) f, hz'⟩) : G.EdgeRing k) =
      Ideal.Quotient.mk (G.edgeIdeal k) f
    let g : MvPolynomial V k := (survivingTrunc k G n f).sum fun m c ↦ monomial m.1 c
    have hbwd_eq : (bwd (fwd ⟨Ideal.Quotient.mk (G.edgeIdeal k) f, hz'⟩) : G.EdgeRing k) =
        Ideal.Quotient.mk (G.edgeIdeal k) g := by
      change (bwd (survivingTrunc k G n f) : G.EdgeRing k) = Ideal.Quotient.mk (G.edgeIdeal k) g
      simp only [bwd, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
        Submodule.coe_smul, g, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [LoopGraph.edgeRingMk_def, ← map_smul, smul_monomial, smul_eq_mul, mul_one,
        Ideal.Quotient.mkₐ_eq_mk]
    rw [hbwd_eq, Ideal.Quotient.eq, (G.isMonomialIdeal_edgeIdeal k).mem_iff]
    intro d hd
    have hcoeff_g : g.coeff d = if d ∈ G.survivingMonomials n then f.coeff d else 0 := by
      simp only [g, Finsupp.sum, coeff_sum, coeff_monomial]
      by_cases hd_mem : d ∈ G.survivingMonomials n
      · rw [ite_eq_left hd_mem]
        by_cases hfd : f.coeff d = 0
        · rw [hfd]; refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hmd : m.1 = d
          · have : m = ⟨d, hd_mem⟩ := Subtype.ext hmd
            subst this; rw [survivingTrunc_apply, hfd, ite_self]
          · exact ite_eq_right hmd
        · rw [Finset.sum_eq_single ⟨d, hd_mem⟩]
          · rw [ite_eq_left rfl, survivingTrunc_apply]
          · intro m _ hne; exact ite_eq_right fun (h : m.1 = d) ↦ hne (Subtype.ext h)
          · intro hnot
            exact absurd (Finsupp.mem_support_iff.mpr (by rw [survivingTrunc_apply]; exact hfd))
              hnot
      · rw [ite_eq_right hd_mem]
        exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun (h : m.1 = d) ↦ hd_mem (h ▸ m.2)
    have hcoeff_ne : g.coeff d - f.coeff d ≠ 0 := by
      simpa only [mem_support_iff, coeff_sub] using hd
    have hd_not : d ∉ G.survivingMonomials n := fun hd_mem ↦ by
      rw [hcoeff_g, ite_eq_left hd_mem, sub_self] at hcoeff_ne; exact hcoeff_ne rfl
    have hfd_ne : f.coeff d ≠ 0 := by
      rw [hcoeff_g, ite_eq_right hd_not, zero_sub, neg_ne_zero] at hcoeff_ne; exact hcoeff_ne
    have hdeg : d.sum (fun _ e ↦ e) = n :=
      (hf.degree_eq_sum_deg_support (mem_support_iff.mpr hfd_ne)).symm
    by_contra hnot_mem
    exact hd_not ((G.mem_survivingMonomials_iff_notMem_edgeIdeal k n d).mpr ⟨hdeg, hnot_mem⟩)

/-- Over a finite vertex type `V` and field `k`, each graded piece `G.edgeRingGrading k n` is
finite-dimensional over `k`. -/
instance LoopGraph.instModuleFiniteEdgeRingGrading [Finite V] (k : Type*) [Field k]
    (G : LoopGraph V) (n : ℕ) : Module.Finite k (G.edgeRingGrading k n) := by
  have : Finite (G.survivingMonomials n) := (G.finite_survivingMonomials n).to_subtype
  exact Module.Finite.equiv (G.edgeRingGradingEquivFinsupp k n).symm

/-- The `k`-dimension of `G.edgeRingGrading k n` equals `(G.survivingMonomials n).ncard`. -/
theorem LoopGraph.finrank_edgeRingGrading_eq_ncard [Finite V] (k : Type*) [Field k]
    (G : LoopGraph V) (n : ℕ) :
    Module.finrank k (G.edgeRingGrading k n) = (G.survivingMonomials n).ncard := by
  have : Finite (G.survivingMonomials n) := (G.finite_survivingMonomials n).to_subtype
  have : Fintype (G.survivingMonomials n) := Fintype.ofFinite _
  rw [(G.edgeRingGradingEquivFinsupp k n).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Generating function `∑_{n ≥ 0} |{f : Fin r → ℕ | ∑ i, (f i + 1) = n}| t^n` (`= t^r/(1-t)^r`). -/
noncomputable def posTupleSeries (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Nat.card {f : Fin r → ℕ // ∑ i, (f i + 1) = n} : ℤ)

/-- Definitional unfolding of `posTupleSeries`. -/
theorem posTupleSeries_def (r : ℕ) :
    posTupleSeries r =
      PowerSeries.mk fun n ↦ (Nat.card {f : Fin r → ℕ // ∑ i, (f i + 1) = n} : ℤ) := by rfl

/-- The `n`-th coefficient of `posTupleSeries r`. -/
@[simp]
theorem coeff_posTupleSeries (r n : ℕ) :
    PowerSeries.coeff n (posTupleSeries r) =
      (Nat.card {f : Fin r → ℕ // ∑ i, (f i + 1) = n} : ℤ) :=
  PowerSeries.coeff_mk n _

private lemma finite_posTuple (r n : ℕ) :
    Finite {f : Fin r → ℕ // ∑ i, (f i + 1) = n} := by
  let emb : {f : Fin r → ℕ // ∑ i, (f i + 1) = n} → (Fin r → Fin (n + 1)) := fun f i ↦
    ⟨f.1 i, by
      have hle := Finset.single_le_sum (f := fun j : Fin r ↦ f.1 j + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
  exact Finite.of_injective emb fun f₁ f₂ h ↦ Subtype.ext <| funext fun i ↦
    congrArg Fin.val (congrFun h i)

/-- `posTupleSeries 0 = 1`. -/
@[simp]
theorem posTupleSeries_zero : posTupleSeries 0 = 1 := by
  ext n; rw [coeff_posTupleSeries, PowerSeries.coeff_one]
  cases n with
  | zero =>
    have : Unique {f : Fin 0 → ℕ // ∑ i, (f i + 1) = 0} :=
      ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    simp
  | succ m =>
    have : IsEmpty {f : Fin 0 → ℕ // ∑ i, (f i + 1) = m + 1} := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
    simp

private noncomputable def geomSeries : PowerSeries ℤ := PowerSeries.mk fun _ ↦ 1

private lemma geomSeries_mul_one_sub_X : geomSeries * (1 - PowerSeries.X) = 1 := by
  ext n; rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero => simp [geomSeries]
  | succ m =>
    rw [mul_comm geomSeries PowerSeries.X, PowerSeries.coeff_succ_X_mul, geomSeries,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_self, ite_eq_right (by omega)]

private lemma posTupleSeries_succ (r : ℕ) :
    posTupleSeries (r + 1) = posTupleSeries r * (PowerSeries.X * geomSeries) := by
  ext n; rw [coeff_posTupleSeries, PowerSeries.coeff_mul]
  have hcoeff_rhs : ∀ p : ℕ × ℕ,
      PowerSeries.coeff p.1 (posTupleSeries r) *
          PowerSeries.coeff p.2 (PowerSeries.X * geomSeries) =
        if 1 ≤ p.2 then (Nat.card {g : Fin r → ℕ // ∑ i, (g i + 1) = p.1} : ℤ) else 0 := by
    rintro ⟨a, b⟩
    cases b with
    | zero => simp [geomSeries]
    | succ m =>
      dsimp only
      rw [PowerSeries.coeff_succ_X_mul, geomSeries, PowerSeries.coeff_mk, mul_one,
        coeff_posTupleSeries, ite_eq_left (Nat.succ_le_succ (Nat.zero_le m))]
  simp_rw [hcoeff_rhs, ← Finset.sum_filter, ← Nat.cast_sum]
  congr 1
  let S : Finset (ℕ × ℕ) := (Finset.antidiagonal n).filter fun p ↦ 1 ≤ p.2
  let toF : {f : Fin (r + 1) → ℕ // ∑ i, (f i + 1) = n} →
      Σ p : S, {g : Fin r → ℕ // ∑ i, (g i + 1) = p.1.1} := fun ⟨f, hf⟩ ↦
    ⟨⟨(∑ i : Fin r, (f i.castSucc + 1), f (Fin.last r) + 1),
      Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by rw [← hf, Fin.sum_univ_castSucc]), Nat.succ_pos _⟩⟩,
      ⟨fun i ↦ f i.castSucc, rfl⟩⟩
  let invF : (Σ p : S, {g : Fin r → ℕ // ∑ i, (g i + 1) = p.1.1}) →
      {f : Fin (r + 1) → ℕ // ∑ i, (f i + 1) = n} := fun ⟨⟨⟨a, b⟩, hp⟩, ⟨g, hg⟩⟩ ↦
    have hab := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have hb := (Finset.mem_filter.mp hp).2
    ⟨Fin.snoc (α := fun _ ↦ ℕ) g (b - 1), by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      dsimp only at hg; omega⟩
  let e : {f : Fin (r + 1) → ℕ // ∑ i, (f i + 1) = n} ≃
      Σ p : S, {g : Fin r → ℕ // ∑ i, (g i + 1) = p.1.1} :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| funext fun i ↦
        Fin.lastCases (by simp [toF, invF]) (fun j ↦ by simp [toF, invF]) i
      right_inv := fun ⟨⟨⟨a, b⟩, hp⟩, ⟨g, hg⟩⟩ ↦ by
        have hb := (Finset.mem_filter.mp hp).2
        have hinit : (fun i : Fin r ↦ Fin.snoc (α := fun _ ↦ ℕ) g (b - 1) i.castSucc) = g := by
          ext j; simp
        have hs : ∑ i : Fin r, (Fin.snoc (α := fun _ ↦ ℕ) g (b - 1) i.castSucc + 1) = a := by
          simpa [Fin.snoc_castSucc] using hg
        have hb' : Fin.snoc (α := fun _ ↦ ℕ) g (b - 1) (Fin.last r) + 1 = b := by simp; omega
        dsimp only [toF, invF]
        refine Sigma.ext (Subtype.ext (Prod.ext hs hb')) ?_
        exact (Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hs]).mpr hinit }
  have : ∀ p : S, Finite {g : Fin r → ℕ // ∑ i, (g i + 1) = p.1.1} := fun p ↦
    finite_posTuple r p.1.1
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort S]

/-- Fundamental generating-function identity: `posTupleSeries r * (1 - X)^r = X^r`. -/
theorem posTupleSeries_mul_one_sub_X_pow (r : ℕ) :
    posTupleSeries r * (1 - PowerSeries.X) ^ r = PowerSeries.X ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    calc posTupleSeries (m + 1) * (1 - PowerSeries.X) ^ (m + 1)
        = (posTupleSeries m * (PowerSeries.X * geomSeries)) *
            ((1 - PowerSeries.X) ^ m * (1 - PowerSeries.X)) := by
          rw [posTupleSeries_succ, pow_succ]
      _ = (posTupleSeries m * (1 - PowerSeries.X) ^ m) * PowerSeries.X *
            (geomSeries * (1 - PowerSeries.X)) := by ring
      _ = PowerSeries.X ^ (m + 1) := by
          rw [ih, geomSeries_mul_one_sub_X, mul_one, pow_succ]

private lemma card_survivingMonomials_with_support [Finite V] (G : LoopGraph V) (n : ℕ)
    {σ : Finset V} (hσ : G.base.IsIndepSet (σ : Set V)) :
    (Nat.card {m : V →₀ ℕ // m ∈ G.survivingMonomials n ∧ m.support = σ} : ℤ) =
      PowerSeries.coeff n
        (PowerSeries.X ^ ((σ : Set V) ∩ G.loops).ncard *
          posTupleSeries ((σ : Set V) \ G.loops).ncard) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set a := ((σ : Set V) ∩ G.loops).ncard
  set b := ((σ : Set V) \ G.loops).ncard
  let σ0 : Finset V := σ.filter fun v ↦ v ∉ G.loops
  let σL : Finset V := σ.filter fun v ↦ v ∈ G.loops
  have ha : σL.card = a := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [σL]
  have hb : σ0.card = b := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [σ0]
  have hpart : σ = σL ∪ σ0 := by
    ext v; simp only [σL, σ0, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint σL σ0 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let e0 : Fin b ≃ σ0 := (Fintype.equivFinOfCardEq (by simp [hb])).symm
  let equiv : {m : V →₀ ℕ // m ∈ G.survivingMonomials n ∧ m.support = σ} ≃
      {f : Fin b → ℕ // a + ∑ i : Fin b, (f i + 1) = n} :=
    { toFun := fun ⟨m, hm, hsupp⟩ ↦
        ⟨fun i ↦ m (e0 i).1 - 1, by
          have hL : ∑ v ∈ σL, m v = a := by
            rw [← ha, Finset.card_eq_sum_ones]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            obtain ⟨hvσ, hvl⟩ := Finset.mem_filter.mp hv
            have h1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp.symm ▸ hvσ))
            have h2 := hm.2.2 v hvl; omega
          have h0 : ∑ v ∈ σ0, m v = ∑ i : Fin b, (m (e0 i).1 - 1 + 1) := by
            rw [← Finset.sum_coe_sort σ0, ← Equiv.sum_comp e0]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1 := Nat.pos_of_ne_zero
              (Finsupp.mem_support_iff.mp (hsupp.symm ▸ (Finset.mem_filter.mp (e0 i).2).1))
            omega
          rw [← hL, ← h0, ← Finset.sum_union hdisj, ← hpart, ← hsupp]; exact hm.1⟩
      invFun := fun ⟨f, hf⟩ ↦
        let m : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦
          if hv0 : v ∈ σ0 then f (e0.symm ⟨v, hv0⟩) + 1 else if v ∈ σL then 1 else 0
        have hm_apply : ∀ v, m v =
            if hv0 : v ∈ σ0 then f (e0.symm ⟨v, hv0⟩) + 1 else if v ∈ σL then 1 else 0 :=
          fun _ ↦ rfl
        have hsupp : m.support = σ := by
          ext v; rw [Finsupp.mem_support_iff, hm_apply, hpart, Finset.mem_union]
          split_ifs with hv0 hvL <;> simp_all
        have hdeg : m.sum (fun _ e ↦ e) = n := by
          rw [Finsupp.sum, hsupp, hpart, Finset.sum_union hdisj]
          have hL : ∑ v ∈ σL, m v = a := by
            rw [← ha, Finset.card_eq_sum_ones]
            exact Finset.sum_congr rfl fun v hv ↦ by
              rw [hm_apply, dite_eq_right (Finset.disjoint_left.mp hdisj hv), ite_eq_left hv]
          have h0 : ∑ v ∈ σ0, m v = ∑ i : Fin b, (f i + 1) := by
            rw [← Finset.sum_coe_sort σ0, ← Equiv.sum_comp e0]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [hm_apply, dite_eq_left (e0 i).2, Equiv.symm_apply_apply]
          rw [hL, h0, hf]
        ⟨m, ⟨hdeg, hsupp.symm ▸ hσ, fun v hvl ↦ by
          rw [hm_apply, dite_eq_right (fun h : v ∈ σ0 ↦ (Finset.mem_filter.mp h).2 hvl)]
          split_ifs <;> omega⟩, hsupp⟩
      left_inv := fun ⟨m, hm, hsupp⟩ ↦ Subtype.ext <| Finsupp.ext fun v ↦ by
        change (if hv0 : v ∈ σ0 then m (e0 (e0.symm ⟨v, hv0⟩)).1 - 1 + 1
          else if v ∈ σL then 1 else 0) = m v
        split_ifs with hv0 hvL
        · rw [Equiv.apply_symm_apply]
          have h1 := Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp (hsupp.symm ▸ (Finset.mem_filter.mp hv0).1))
          dsimp only; omega
        · obtain ⟨hvσ, hvl⟩ := Finset.mem_filter.mp hvL
          have h1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp.symm ▸ hvσ))
          have h2 := hm.2.2 v hvl; omega
        · refine (Finsupp.notMem_support_iff.mp ?_).symm
          rw [hsupp, hpart, Finset.mem_union]; tauto
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
        change (if hv0 : (e0 i).1 ∈ σ0 then f (e0.symm ⟨(e0 i).1, hv0⟩) + 1
          else if (e0 i).1 ∈ σL then 1 else 0) - 1 = f i
        rw [dite_eq_left (e0 i).2, Equiv.symm_apply_apply, Nat.add_sub_cancel] }
  rw [Nat.card_congr equiv, PowerSeries.coeff_X_pow_mul']
  by_cases han : a ≤ n
  · rw [ite_eq_left han, coeff_posTupleSeries]; congr 1
    exact Nat.card_congr
      ⟨fun ⟨f, hf⟩ ↦ ⟨f, by omega⟩, fun ⟨f, hf⟩ ↦ ⟨f, by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [ite_eq_right han]
    have : IsEmpty {f : Fin b → ℕ // a + ∑ i : Fin b, (f i + 1) = n} := ⟨fun ⟨_, hf⟩ ↦ by omega⟩
    simp

/-- Master Hilbert series formula for any finite graph `G` potentially with loops. -/
theorem LoopGraph.edgeRingHilbertSeries_eq_sum_indep [Fintype V] (k : Type*) [Field k]
    (G : LoopGraph V) :
    G.edgeRingHilbertSeries k =
      ∑ σ ∈ G.base.indepLowerSet.ofSetLowerSet.facesFinset,
        PowerSeries.X ^ ((σ : Set V) ∩ G.loops).ncard *
          posTupleSeries ((σ : Set V) \ G.loops).ncard := by
  classical
  ext n; rw [LoopGraph.coeff_edgeRingHilbertSeries, G.finrank_edgeRingGrading_eq_ncard k n, map_sum]
  let Δ := G.base.indepLowerSet.ofSetLowerSet
  have hsum_eq :
      ∑ σ ∈ Δ.facesFinset, PowerSeries.coeff n
          (PowerSeries.X ^ ((σ : Set V) ∩ G.loops).ncard *
            posTupleSeries ((σ : Set V) \ G.loops).ncard) =
        ((∑ σ ∈ Δ.facesFinset,
          Nat.card {m : V →₀ ℕ // m ∈ G.survivingMonomials n ∧ m.support = σ} : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ (card_survivingMonomials_with_support G n ?_).symm
    simpa only [Δ, LowerSet.mem_facesFinset, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff] using hσ
  rw [hsum_eq]; congr 1
  have : Finite (G.survivingMonomials n) := (G.finite_survivingMonomials n).to_subtype
  have : ∀ σ : Δ.facesFinset,
      Finite {m : V →₀ ℕ // m ∈ G.survivingMonomials n ∧ m.support = σ.1} := fun _ ↦
    Finite.of_injective (fun m ↦ (⟨m.1, m.2.1⟩ : G.survivingMonomials n))
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  let e : G.survivingMonomials n ≃
      Σ σ : Δ.facesFinset, {m : V →₀ ℕ // m ∈ G.survivingMonomials n ∧ m.support = σ.1} :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨⟨m.support, by
        simpa only [Δ, LowerSet.mem_facesFinset, LowerSet.mem_ofSetLowerSet,
          SimpleGraph.mem_indepLowerSet_iff] using hm.2.1⟩, ⟨m, hm, rfl⟩⟩,
      fun ⟨_, ⟨m, hm, _⟩⟩ ↦ ⟨m, hm⟩, fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _, rfl⟩⟩ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort Δ.facesFinset]

private lemma ncard_sdiff_loops_le_krullDimNat [Finite V] (G : LoopGraph V) {σ : Finset V}
    (hσ : G.base.IsIndepSet (σ : Set V)) : ((σ : Set V) \ G.loops).ncard ≤ G.krullDimNat := by
  classical
  rw [LoopGraph.krullDimNat_def]
  let S : Finset (G.loopsᶜ : Set V) := (σ.filter fun v ↦ v ∉ G.loops).attach.map
    ⟨fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hScard : S.card = ((σ : Set V) \ G.loops).ncard := by
    rw [Finset.card_map, Finset.card_attach, ← Set.ncard_coe_finset]; congr 1; ext v; simp
  have hSind : (G.base.induce G.loopsᶜ).IsIndepSet (S : Set (G.loopsᶜ : Set V)) := by
    intro a ha b hb hab hadj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact hσ (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp v.2).1
      (fun h ↦ hab (Subtype.ext h)) hadj
  exact hScard ▸ hSind.card_le_indepNum

/-- Master `h`-series formula for any finite graph `G` potentially with loops. -/
theorem LoopGraph.hSeries_eq_sum_indep [Fintype V] (k : Type*) [Field k] (G : LoopGraph V) :
    G.hSeries k =
      ∑ σ ∈ G.base.indepLowerSet.ofSetLowerSet.facesFinset,
        PowerSeries.X ^ σ.card *
          (1 - PowerSeries.X) ^ (G.krullDimNat - ((σ : Set V) \ G.loops).ncard) := by
  rw [LoopGraph.hSeries_def, G.edgeRingHilbertSeries_eq_sum_indep k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hind : G.base.IsIndepSet (σ : Set V) := by
    simpa only [LowerSet.mem_facesFinset, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff] using hσ
  have hle := ncard_sdiff_loops_le_krullDimNat G hind
  have hcard : ((σ : Set V) ∩ G.loops).ncard + ((σ : Set V) \ G.loops).ncard = σ.card := by
    rw [← Set.ncard_union_eq (Set.disjoint_of_subset_left Set.inter_subset_right
      Set.disjoint_sdiff_right) (Set.toFinite _) (Set.toFinite _),
      Set.inter_union_sdiff, Set.ncard_coe_finset]
  set a := ((σ : Set V) ∩ G.loops).ncard; set b := ((σ : Set V) \ G.loops).ncard
  have hpow : (1 - PowerSeries.X : PowerSeries ℤ) ^ G.krullDimNat =
      (1 - PowerSeries.X) ^ b * (1 - PowerSeries.X) ^ (G.krullDimNat - b) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  calc PowerSeries.X ^ a * posTupleSeries b * (1 - PowerSeries.X) ^ G.krullDimNat
      = PowerSeries.X ^ a * (posTupleSeries b * (1 - PowerSeries.X) ^ b) *
          (1 - PowerSeries.X) ^ (G.krullDimNat - b) := by rw [hpow]; ring
    _ = PowerSeries.X ^ σ.card * (1 - PowerSeries.X) ^ (G.krullDimNat - b) := by
          rw [posTupleSeries_mul_one_sub_X_pow, ← pow_add, hcard]

/-! #### Theorem 7.1 (Stanley's Formula) and Loop Specializations -/

/-- For a finite simple graph `G`, the `h`-series expands in terms of the `f`-vector of the
independence complex. -/
theorem edgeRing_hSeries_eq_sum_faceCount [Fintype V] (k : Type*) [Field k]
    (G : SimpleGraph V) :
    (LoopGraph.ofSimpleGraph G).hSeries k =
      ∑ i ∈ Finset.range (G.indepNum + 1),
        (G.indepLowerSet.ofSetLowerSet.faceCount i : PowerSeries ℤ) *
          PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (G.indepNum - i) := by
  rw [(LoopGraph.ofSimpleGraph G).hSeries_eq_sum_indep k]
  simp only [LoopGraph.base_ofSimpleGraph, LoopGraph.loops_ofSimpleGraph,
    LoopGraph.krullDimNat_ofSimpleGraph, Set.sdiff_empty, Set.ncard_coe_finset]
  have hle : ∀ σ ∈ G.indepLowerSet.ofSetLowerSet, σ.card ≤ G.indepNum := fun σ hσ ↦
    (SimpleGraph.mem_indepLowerSet_iff.mp (LowerSet.mem_ofSetLowerSet.mp hσ)).card_le_indepNum
  rw [LowerSet.sum_facesFinset_eq_sum_range_of_card_le hle
    (fun i ↦ PowerSeries.X ^ i * (1 - PowerSeries.X : PowerSeries ℤ) ^ (G.indepNum - i))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul, mul_assoc]

private lemma coeff_one_sub_X_pow (m r : ℕ) :
    PowerSeries.coeff r ((1 - PowerSeries.X : PowerSeries ℤ) ^ m) =
      if r ≤ m then (-1 : ℤ) ^ r * (m.choose r : ℤ) else 0 := by
  have hpow : (1 - PowerSeries.X : PowerSeries ℤ) ^ m =
      ∑ t ∈ Finset.range (m + 1),
        PowerSeries.C ((-1 : ℤ) ^ t * (m.choose t : ℤ)) * PowerSeries.X ^ t := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one,
      map_natCast]; ring
  rw [hpow, map_sum]
  by_cases hrm : r ≤ m
  · rw [ite_eq_left hrm, Finset.sum_eq_single r]
    · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro t _ htr; rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right htr.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)) hnot
  · rw [ite_eq_right hrm, Finset.sum_eq_zero]
    intro t ht
    have htm := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- Stanley's formula: for a finite simple graph `G` and `j ≤ G.indepNum`,
`h_j = ∑_{i=0}^j (-1)^{j - i} C(d - i, j - i) f_{i - 1}` where `d = G.indepNum`. -/
theorem stanley_hVector_eq_sum [Fintype V] (k : Type*) [Field k] (G : SimpleGraph V)
    {j : ℕ} (hj : j ≤ G.indepNum) :
    edgeRingHVector k G j =
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ (j - i) * ((G.indepNum - i).choose (j - i) : ℤ) *
          (G.indepLowerSet.ofSetLowerSet.faceCount i : ℤ) := by
  rw [edgeRingHVector_def, LoopGraph.hVector_def, edgeRing_hSeries_eq_sum_faceCount, map_sum]
  have hsplit : G.indepNum + 1 = (j + 1) + (G.indepNum - j) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (G.indepNum - j), PowerSeries.coeff j
      ((G.indepLowerSet.ofSetLowerSet.faceCount (j + 1 + x) : PowerSeries ℤ) *
        PowerSeries.X ^ (j + 1 + x) * (1 - PowerSeries.X) ^ (G.indepNum - (j + 1 + x))) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [mul_assoc, ← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, ← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_left hij, coeff_one_sub_X_pow, ite_eq_left (by omega)]
  ring

/-- For `j ≤ G.indepNum`, `edgeRingHVector k G j` agrees with `LowerSet.hVector`. -/
theorem edgeRingHVector_eq_lowerSet_hVector [Fintype V] (k : Type*) [Field k]
    (G : SimpleGraph V) {j : ℕ} (hj : j ≤ G.indepNum) :
    edgeRingHVector k G j = G.indepLowerSet.ofSetLowerSet.hVector G.indepNum j := by
  rw [stanley_hVector_eq_sum k G hj, LowerSet.hVector_eq_sum_faceCount hj]

/-- Every `h`-vector entry of a simple graph edge ring vanishes strictly above `G.indepNum`. -/
theorem edgeRingHVector_eq_zero_of_gt [Finite V] (k : Type*) [Field k] (G : SimpleGraph V)
    {j : ℕ} (hj : G.indepNum < j) : edgeRingHVector k G j = 0 := by
  have : Fintype V := Fintype.ofFinite V
  rw [edgeRingHVector_def, LoopGraph.hVector_def, edgeRing_hSeries_eq_sum_faceCount, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, ← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), coeff_one_sub_X_pow,
    ite_eq_right (by omega), mul_zero]

private lemma indepLowerSet_ne_bot (G : SimpleGraph V) : G.indepLowerSet.ofSetLowerSet ≠ ⊥ := by
  rw [← LowerSet.empty_mem_finset_iff_ne_bot, LowerSet.mem_ofSetLowerSet,
    SimpleGraph.mem_indepLowerSet_iff, Finset.coe_empty]
  exact Set.pairwise_empty _

/-- The leading `h`-vector entry of every finite simple graph edge ring is `h_0 = 1`. -/
@[simp]
theorem edgeRingHVector_zero [Finite V] (k : Type*) [Field k] (G : SimpleGraph V) :
    edgeRingHVector k G 0 = 1 := by
  have : Fintype V := Fintype.ofFinite V
  rw [edgeRingHVector_eq_lowerSet_hVector k G (Nat.zero_le _)]
  exact LowerSet.hVector_zero_of_ne_bot (indepLowerSet_ne_bot G) G.indepNum

/-- Polynomial numerator identity: `HS_{R/I(G)}(t) * (1 - t)^d = ∑_{j=0}^d h_j t^j`. -/
theorem edgeRingHilbertSeries_mul_one_sub_X_pow [Finite V] (k : Type*) [Field k]
    (G : SimpleGraph V) :
    edgeRingHilbertSeries k G * (1 - PowerSeries.X) ^ G.indepNum =
      ∑ j ∈ Finset.range (G.indepNum + 1),
        PowerSeries.C (edgeRingHVector k G j) * PowerSeries.X ^ j := by
  ext n
  have hlhs : PowerSeries.coeff n (edgeRingHilbertSeries k G * (1 - PowerSeries.X) ^ G.indepNum) =
      edgeRingHVector k G n := by
    rw [edgeRingHVector_def, LoopGraph.hVector_def, LoopGraph.hSeries_def,
      loopGraph_edgeRingHilbertSeries_ofSimpleGraph, LoopGraph.krullDimNat_ofSimpleGraph]
  rw [hlhs, map_sum]
  by_cases hn : n ≤ G.indepNum
  · rw [Finset.sum_eq_single n]
    · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hjn; rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hjn.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
  · rw [edgeRingHVector_eq_zero_of_gt k G (by omega), Finset.sum_eq_zero]
    intro j hj; have hjd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- A graph with a loop at every vertex has `krullDimNat = 0`. -/
theorem LoopGraph.krullDimNat_of_loops_eq_univ {G : LoopGraph V}
    (h : G.loops = Set.univ) : G.krullDimNat = 0 := by
  rw [LoopGraph.krullDimNat_def, h, Set.compl_univ]
  have : IsEmpty (∅ : Set V) := Set.isEmpty_coe_sort.mpr rfl
  exact SimpleGraph.indepNum_of_isEmpty _

/-- All-looped graph `h`-series: when `G.loops = Set.univ`, `G.hSeries k = ∑_{σ indep} X^|σ|`. -/
theorem LoopGraph.hSeries_of_loops_eq_univ [Fintype V] (k : Type*) [Field k]
    {G : LoopGraph V} (h : G.loops = Set.univ) :
    G.hSeries k =
      ∑ σ ∈ G.base.indepLowerSet.ofSetLowerSet.facesFinset, PowerSeries.X ^ σ.card := by
  rw [G.hSeries_eq_sum_indep k, G.krullDimNat_of_loops_eq_univ h]; simp

/-- All-looped graph `h`-vector: when `G.loops = Set.univ`, the `h`-vector equals the `f`-vector
of the independence complex of `G.base`. -/
theorem LoopGraph.hVector_of_loops_eq_univ [Fintype V] (k : Type*) [Field k]
    {G : LoopGraph V} (h : G.loops = Set.univ) (j : ℕ) :
    G.hVector k j = (G.base.indepLowerSet.ofSetLowerSet.faceCount j : ℤ) := by
  classical
  rw [LoopGraph.hVector_def, G.hSeries_of_loops_eq_univ k h, map_sum]
  simp only [PowerSeries.coeff_X_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    LowerSet.faceCount_def, LowerSet.facesOfCard_def]
  congr 2; ext σ; simp only [Finset.mem_filter, eq_comm]

/-- A graph with loops at every vertex except a single vertex `w` has `krullDimNat = 1`. -/
theorem LoopGraph.krullDimNat_of_loops_eq_compl_singleton {G : LoopGraph V} {w : V}
    (h : G.loops = ({w} : Set V)ᶜ) : G.krullDimNat = 1 := by
  classical
  rw [LoopGraph.krullDimNat_def, h, compl_compl]
  have : Unique ({w} : Set V) := Set.uniqueSingleton w
  refine le_antisymm ?_ (by simp)
  obtain ⟨S, _, hScard⟩ := (G.base.induce ({w} : Set V)).exists_isNIndepSet_indepNum
  rw [← hScard]; exact (Finset.card_le_univ S).trans_eq Fintype.card_unique

/-- Single non-loop vertex `h`-series difference formula: when `G.loops = {w}ᶜ`,
`G.hSeries k = ∑_{σ ∈ Δ} X^|σ| - X * ∑_{σ ∈ Δ, w ∉ σ} X^|σ|`. -/
theorem LoopGraph.hSeries_of_loops_eq_compl_singleton [Fintype V] [DecidableEq V] (k : Type*)
    [Field k] {G : LoopGraph V} {w : V} (h : G.loops = ({w} : Set V)ᶜ) :
    let Δ := G.base.indepLowerSet.ofSetLowerSet
    G.hSeries k =
      (∑ σ ∈ Δ.facesFinset, PowerSeries.X ^ σ.card) -
        PowerSeries.X * (∑ σ ∈ Δ.facesFinset.filter (w ∉ ·), PowerSeries.X ^ σ.card) := by
  intro Δ
  rw [G.hSeries_eq_sum_indep k, G.krullDimNat_of_loops_eq_compl_singleton h, h]
  have hterm : ∀ σ : Finset V,
      PowerSeries.X ^ σ.card * (1 - PowerSeries.X : PowerSeries ℤ) ^
          (1 - ((σ : Set V) \ ({w} : Set V)ᶜ).ncard) =
        PowerSeries.X ^ σ.card -
          if w ∉ σ then PowerSeries.X * PowerSeries.X ^ σ.card else 0 := by
    intro σ; rw [Set.sdiff_eq, compl_compl]
    by_cases hw : w ∈ σ
    · have hinter : (σ : Set V) ∩ {w} = {w} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hw)
      rw [hinter, Set.ncard_singleton, Nat.sub_self, pow_zero, mul_one,
        ite_eq_right (not_not.mpr hw), sub_zero]
    · have hinter : (σ : Set V) ∩ {w} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hu, heq⟩ ↦ hw (heq ▸ hu)
      rw [hinter, Set.ncard_empty, Nat.sub_zero, pow_one, ite_eq_left hw]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.mul_sum]; rfl

/-- When `G.loops = {w}ᶜ`, `G.hVector k 0 = 1`. -/
theorem LoopGraph.hVector_of_loops_eq_compl_singleton_zero [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {w : V} (h : G.loops = ({w} : Set V)ᶜ) : G.hVector k 0 = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [LoopGraph.hVector_def, G.hSeries_of_loops_eq_compl_singleton k h, map_sub,
    PowerSeries.coeff_zero_X_mul, sub_zero, map_sum]
  simp only [PowerSeries.coeff_X_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : G.base.indepLowerSet.ofSetLowerSet.facesFinset.filter (fun σ ↦ 0 = σ.card) =
      G.base.indepLowerSet.ofSetLowerSet.facesOfCard 0 := by
    ext σ; simp only [Finset.mem_filter, LowerSet.facesOfCard_def, eq_comm]
  rw [hfilt, ← LowerSet.faceCount_def,
    LowerSet.faceCount_zero_of_ne_bot (indepLowerSet_ne_bot G.base), Nat.cast_one]

/-- When `G.loops = {w}ᶜ`, `G.hVector k (j + 1) = f_j(Δ) - |{σ ∈ Δ | |σ| = j ∧ w ∉ σ}|`. -/
theorem LoopGraph.hVector_of_loops_eq_compl_singleton_succ [Fintype V] [DecidableEq V] (k : Type*)
    [Field k] {G : LoopGraph V} {w : V} (h : G.loops = ({w} : Set V)ᶜ) (j : ℕ) :
    let Δ := G.base.indepLowerSet.ofSetLowerSet
    G.hVector k (j + 1) =
      (Δ.faceCount (j + 1) : ℤ) - (((Δ.facesOfCard j).filter (w ∉ ·)).card : ℤ) := by
  intro Δ
  rw [LoopGraph.hVector_def, G.hSeries_of_loops_eq_compl_singleton k h, map_sub,
    PowerSeries.coeff_succ_X_mul, map_sum, map_sum]
  simp only [PowerSeries.coeff_X_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  dsimp only [Δ]; congr 1
  · congr 1; rw [LowerSet.faceCount_def, LowerSet.facesOfCard_def]
    congr 1; ext σ; simp only [Finset.mem_filter, eq_comm]
  · congr 2; ext σ
    simp only [Finset.mem_filter, LowerSet.mem_facesOfCard, LowerSet.mem_facesFinset, eq_comm]
    tauto

end MonomialBasisAndStanley

/-! ### 2. Single-Edge Contraction and Partial Polarization (Lemma `\label{HS equal}`) -/

section SingleEdgeHilbertSeries

variable {V : Type*}

/-- Every edge-ring variable `G.edgeRingVar R v` lies in the degree-1 graded piece. -/
theorem LoopGraph.edgeRingVar_mem_edgeRingGrading_one (R : Type*) [CommRing R]
    (G : LoopGraph V) (v : V) :
    G.edgeRingVar R v ∈ G.edgeRingGrading R 1 := by
  rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingGrading_def,
    TauCeti.GradedAlgebra.mem_quotientPiece_iff]
  exact ⟨X v, MvPolynomial.isHomogeneous_X R v, by
    rw [LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]⟩

private lemma isWeaklyRegular_singleton {A : Type*} [CommRing A] {a : A}
    (h : IsSMulRegular A a) : RingTheory.Sequence.IsWeaklyRegular A [a] :=
  (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mpr
    ⟨h, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩

/-- First half of Lemma `\label{HS equal}`: contracting a regular edge `{x, y}` multiplies the
Hilbert series of `G.EdgeRing k` by `1 - t`. -/
theorem LoopGraph.edgeRingHilbertSeries_contractEdge [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) :
    (G.contractEdge x y).edgeRingHilbertSeries k =
      G.edgeRingHilbertSeries k * (1 - PowerSeries.X) := by
  have hadj : G.Adj x y := ((G.isRegularEdge_iff k x y).mp hreg).1
  have hxy : x ≠ y := hreg.ne
  let _ := G.instGradedAlgebraEdgeRing k
  have hlin : ∀ z ∈ ([G.edgeRingVar k x + G.edgeRingVar k y] : List (G.EdgeRing k)),
      z ∈ G.edgeRingGrading k 1 := fun z hz ↦ by
    rw [List.mem_singleton.mp hz]
    exact (G.edgeRingGrading k 1).add_mem (G.edgeRingVar_mem_edgeRingGrading_one k x)
      (G.edgeRingVar_mem_edgeRingGrading_one k y)
  have hquot := GradedAlgebra.hilbertSeries_quotient_linear_isWeaklyRegular (k := k)
    (G.edgeRingGrading k) [G.edgeRingVar k x + G.edgeRingVar k y] hlin
    (isWeaklyRegular_singleton ((G.isRegularEdge_iff_isSMulRegular_add k hadj).mp hreg))
  simp only [List.length_singleton, pow_one] at hquot
  rw [← LoopGraph.edgeRingHilbertSeries_def] at hquot
  rw [← hquot]; ext n
  rw [LoopGraph.coeff_edgeRingHilbertSeries, GradedAlgebra.coeff_hilbertSeries]; congr 1
  generalize hI_eq :
    Ideal.ofList ([G.edgeRingVar k x + G.edgeRingVar k y] : List (G.EdgeRing k)) = I
  have hI : I = Ideal.span {G.edgeRingVar k x + G.edgeRingVar k y} :=
    hI_eq.symm.trans (by simp [Ideal.ofList])
  subst hI
  rw [← G.quotientContractEdgeEquiv_map_grade k hxy hadj n,
    (G.quotientContractEdgeEquiv k hxy hadj).toLinearEquiv.finrank_map_eq]

/-- Lemma `\label{HS equal}` (first statement): partially polarizing a regular edge `{x, y}`
preserves the Hilbert series of `G.EdgeRing k`. -/
theorem LoopGraph.edgeRingHilbertSeries_polarizeEdge [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) :
    (G.polarizeEdge x y).edgeRingHilbertSeries k = G.edgeRingHilbertSeries k := by
  have hadj : G.Adj x y := ((G.isRegularEdge_iff k x y).mp hreg).1
  have hxy : x ≠ y := hreg.ne
  obtain ⟨hx_nl, hy_nl⟩ := G.not_mem_loops_of_isRegularEdge hreg
  have hreg_pol : (G.polarizeEdge x y).IsRegularEdge k x y := by
    rw [(G.polarizeEdge x y).isRegularEdge_iff_hasPropertyP k x y]
    exact LoopGraph.hasPropertyP_of_isLeaf (G.isLeaf_polarizeEdge_right hxy)
      ((G.polarizeEdge_base_adj_iff x y x y).mpr ⟨hxy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
      (fun h ↦ hx_nl ((G.mem_polarizeEdge_loops_iff x y x).mp h).1)
  have h1 := (G.polarizeEdge x y).edgeRingHilbertSeries_contractEdge k hreg_pol
  rw [G.contractEdge_polarizeEdge hxy hadj hy_nl] at h1
  have heq := h1.symm.trans (G.edgeRingHilbertSeries_contractEdge k hreg)
  have hmul := congrArg (· * geomSeries) heq
  rwa [mul_assoc, mul_assoc, mul_comm _ geomSeries,
    geomSeries_mul_one_sub_X, mul_one, mul_one] at hmul

/-- Contracting a regular edge preserves the `h`-series of `G.EdgeRing k`. -/
theorem LoopGraph.hSeries_contractEdge [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) :
    (G.contractEdge x y).hSeries k = G.hSeries k := by
  have hdim := LoopGraph.krullDimNat_contractEdge_of_hasPropertyP
    ((G.isRegularEdge_iff_hasPropertyP k x y).mp hreg)
  rw [LoopGraph.hSeries_def, LoopGraph.hSeries_def, G.edgeRingHilbertSeries_contractEdge k hreg,
    ← hdim, pow_succ']; ring

/-- Partially polarizing a regular edge preserves the `h`-series of `G.EdgeRing k`. -/
theorem LoopGraph.hSeries_polarizeEdge [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) :
    (G.polarizeEdge x y).hSeries k = G.hSeries k := by
  rw [LoopGraph.hSeries_def, LoopGraph.hSeries_def, G.edgeRingHilbertSeries_polarizeEdge k hreg,
    LoopGraph.krullDimNat_polarizeEdge_of_hasPropertyP
      ((G.isRegularEdge_iff_hasPropertyP k x y).mp hreg)]

/-- Lemma `\label{HS equal}` (contraction): `I(G_e)` and `I(G)` have the same `h`-vector. -/
theorem LoopGraph.hVector_contractEdge [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) (j : ℕ) :
    (G.contractEdge x y).hVector k j = G.hVector k j := by
  rw [LoopGraph.hVector_def, LoopGraph.hVector_def, G.hSeries_contractEdge k hreg]

/-- Lemma `\label{HS equal}` (polarization): `I(G^e)` and `I(G)` have the same `h`-vector. -/
theorem LoopGraph.hVector_polarizeEdge [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) (j : ℕ) :
    (G.polarizeEdge x y).hVector k j = G.hVector k j := by
  rw [LoopGraph.hVector_def, LoopGraph.hVector_def, G.hSeries_polarizeEdge k hreg]

end SingleEdgeHilbertSeries

/-! ### 3. Iterated Contraction and Polarization (Proposition `\label{HS}`) -/

section IteratedHilbertSeries

variable {V : Type*}

/-- Iterated partial polarization along a prior-separable list of regular edges preserves the
Hilbert series. -/
theorem LoopGraph.edgeRingHilbertSeries_polarizeEdges_of_isPriorSeparable [Finite V] (k : Type*)
    [Field k] {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsPriorSeparableEdgeList es) :
    (G.polarizeEdges es).edgeRingHilbertSeries k = G.edgeRingHilbertSeries k := by
  induction es generalizing G with
  | nil => rw [LoopGraph.polarizeEdges_nil]
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    rw [LoopGraph.polarizeEdges_cons]
    exact (ih (G.isDisjointEdgeList_tail_polarizeEdge hes)
      (fun _ he ↦ G.isRegularEdge_tail_polarizeEdge k hes hreg hsep he)
      (G.isPriorSeparableEdgeList_tail_polarizeEdge hes hsep)).trans
      (G.edgeRingHilbertSeries_polarizeEdge k (hreg (x, y) List.mem_cons_self))

/-- Proposition `\label{HS}` (Hilbert series of `G^{e_1, ..., e_t}`). -/
theorem LoopGraph.edgeRingHilbertSeries_polarizeEdges [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsSeparableEdgeList es) :
    (G.polarizeEdges es).edgeRingHilbertSeries k = G.edgeRingHilbertSeries k :=
  G.edgeRingHilbertSeries_polarizeEdges_of_isPriorSeparable k hes hreg hsep.isPriorSeparableEdgeList

private lemma exists_hPoly [Finite V] (k : Type*) [Field k] (G : LoopGraph V) :
    ∃ p : Polynomial ℤ, Polynomial.coeToPowerSeries.ringHom p = G.hSeries k ∧ 0 < p.eval 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Δ := G.base.indepLowerSet.ofSetLowerSet
  let term : Finset V → Polynomial ℤ := fun σ ↦
    Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (G.krullDimNat - ((σ : Set V) \ G.loops).ncard)
  let p : Polynomial ℤ := ∑ σ ∈ Δ.facesFinset, term σ
  refine ⟨p, ?_, ?_⟩
  · rw [G.hSeries_eq_sum_indep k]
    simp only [p, term, map_sum, map_mul, map_pow, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rfl
  · change 0 < Polynomial.evalRingHom (1 : ℤ) p
    rw [show Polynomial.evalRingHom (1 : ℤ) p = ∑ σ ∈ Δ.facesFinset, (term σ).eval 1 from
      map_sum (Polynomial.evalRingHom (1 : ℤ)) term Δ.facesFinset]
    have hnonneg : ∀ σ ∈ Δ.facesFinset, (0 : ℤ) ≤ (term σ).eval 1 := fun σ _ ↦ by
      simp only [term, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, one_pow, one_mul, sub_self]
      cases G.krullDimNat - ((σ : Set V) \ G.loops).ncard <;> simp
    obtain ⟨S, hSind, hScard⟩ := (G.base.induce G.loopsᶜ).exists_isNIndepSet_indepNum
    let σ₀ : Finset V := S.map (Function.Embedding.subtype _)
    have hσ₀_mem : σ₀ ∈ Δ.facesFinset := by
      rw [LowerSet.mem_facesFinset, LowerSet.mem_ofSetLowerSet, SimpleGraph.mem_indepLowerSet_iff]
      intro u hu v hv huv hadj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact hSind ha hb (fun h ↦ huv (congrArg Subtype.val h)) hadj
    have hσ₀_ncard : ((σ₀ : Set V) \ G.loops).ncard = G.krullDimNat := by
      rw [LoopGraph.krullDimNat_def, ← hScard, ← Finset.card_map (Function.Embedding.subtype _),
        ← Set.ncard_coe_finset]
      congr 1; ext v
      simp only [Set.mem_sdiff, Finset.mem_coe, σ₀, Finset.mem_map,
        Function.Embedding.subtype_apply, and_iff_left_iff_imp]
      rintro ⟨a, _, rfl⟩; exact a.2
    have h1 : (1 : ℤ) ≤ (term σ₀).eval 1 := by simp [term, hσ₀_ncard]
    exact lt_of_lt_of_le (by omega) (h1.trans (Finset.single_le_sum hnonneg hσ₀_mem))

private lemma krullDimNat_eq_of_hilbertSeries_mul {V W : Type*} [Finite V] [Finite W]
    (k : Type*) [Field k] {G : LoopGraph V} {H : LoopGraph W} {t : ℕ}
    (h : H.edgeRingHilbertSeries k = G.edgeRingHilbertSeries k * (1 - PowerSeries.X) ^ t) :
    H.krullDimNat + t = G.krullDimNat := by
  obtain ⟨pG, hpG, hposG⟩ := exists_hPoly k G
  obtain ⟨pH, hpH, hposH⟩ := exists_hPoly k H
  have heq_ps : Polynomial.coeToPowerSeries.ringHom (pH * (1 - Polynomial.X) ^ G.krullDimNat) =
      Polynomial.coeToPowerSeries.ringHom (pG * (1 - Polynomial.X) ^ (H.krullDimNat + t)) := by
    simp only [map_mul, map_pow, map_sub, map_one, hpH, hpG,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, LoopGraph.hSeries_def, h]
    ring
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_inj] at heq_ps
  have hne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp at this
  have hnot_lt : ∀ {a b : ℕ} {p q : Polynomial ℤ}, 0 < q.eval 1 →
      p * (1 - Polynomial.X) ^ b = q * (1 - Polynomial.X) ^ a → ¬ a < b := by
    intro a b p q hpos heq hlt
    have hd : b = (b - a) + a := by omega
    rw [hd, pow_add, ← mul_assoc] at heq
    have hev := congrArg (Polynomial.eval 1) (mul_right_cancel₀ (pow_ne_zero a hne) heq)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow (by omega : b - a ≠ 0),
      mul_zero] at hev
    omega
  exact le_antisymm (not_lt.mp (hnot_lt hposH heq_ps.symm)) (not_lt.mp (hnot_lt hposG heq_ps))

/-- Iterated partial polarization along a prior-separable list preserves `krullDimNat`. -/
theorem LoopGraph.krullDimNat_polarizeEdges_of_isPriorSeparable [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsPriorSeparableEdgeList es) :
    (G.polarizeEdges es).krullDimNat = G.krullDimNat := by
  have h := G.edgeRingHilbertSeries_polarizeEdges_of_isPriorSeparable k hes hreg hsep
  simpa using krullDimNat_eq_of_hilbertSeries_mul k (t := 0) (by simpa using h)

/-- Iterated partial polarization along a separable list preserves `krullDimNat`. -/
theorem LoopGraph.krullDimNat_polarizeEdges [Finite V] (k : Type*) [Field k] {G : LoopGraph V}
    {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsSeparableEdgeList es) :
    (G.polarizeEdges es).krullDimNat = G.krullDimNat :=
  G.krullDimNat_polarizeEdges_of_isPriorSeparable k hes hreg hsep.isPriorSeparableEdgeList

/-- Iterated contraction along a prior-separable list multiplies the Hilbert series by
`(1 - t)^{es.length}`. -/
theorem LoopGraph.edgeRingHilbertSeries_contractEdges_of_isPriorSeparable [Finite V] [DecidableEq V]
    (k : Type*) [Field k] {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsPriorSeparableEdgeList es) :
    (G.contractEdges es).edgeRingHilbertSeries k =
      G.edgeRingHilbertSeries k * (1 - PowerSeries.X) ^ es.length := by
  let _ := G.instGradedAlgebraEdgeRing k
  let xs : List (G.EdgeRing k) := es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2
  have hlin : ∀ z ∈ xs, z ∈ G.edgeRingGrading k 1 := fun z hz ↦ by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
    exact (G.edgeRingGrading k 1).add_mem (G.edgeRingVar_mem_edgeRingGrading_one k e.1)
      (G.edgeRingVar_mem_edgeRingGrading_one k e.2)
  have hquot := GradedAlgebra.hilbertSeries_quotient_linear_isWeaklyRegular (k := k)
    (G.edgeRingGrading k) xs hlin
    (G.isRegular_edgeSums_of_isPriorSeparableEdgeList k es hes hreg hsep).toIsWeaklyRegular
  simp only [xs, List.length_map] at hquot
  rw [← LoopGraph.edgeRingHilbertSeries_def] at hquot
  rw [← hquot]; ext n
  rw [LoopGraph.coeff_edgeRingHilbertSeries, GradedAlgebra.coeff_hilbertSeries]
  exact congrArg Nat.cast (G.quotientContractEdgesGradeEquiv k hes n).symm.finrank_eq

/-- Iterated contraction along a separable list multiplies the Hilbert series by
`(1 - t)^{es.length}`. -/
theorem LoopGraph.edgeRingHilbertSeries_contractEdges [Finite V] [DecidableEq V] (k : Type*)
    [Field k] {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsSeparableEdgeList es) :
    (G.contractEdges es).edgeRingHilbertSeries k =
      G.edgeRingHilbertSeries k * (1 - PowerSeries.X) ^ es.length :=
  G.edgeRingHilbertSeries_contractEdges_of_isPriorSeparable k hes hreg hsep.isPriorSeparableEdgeList

/-- Iterated contraction along a prior-separable list drops `krullDimNat` by `es.length`. -/
theorem LoopGraph.krullDimNat_contractEdges_of_isPriorSeparable [Finite V] [DecidableEq V]
    (k : Type*) [Field k] {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsPriorSeparableEdgeList es) :
    (G.contractEdges es).krullDimNat + es.length = G.krullDimNat :=
  krullDimNat_eq_of_hilbertSeries_mul k
    (G.edgeRingHilbertSeries_contractEdges_of_isPriorSeparable k hes hreg hsep)

/-- Iterated contraction along a separable list drops `krullDimNat` by `es.length`. -/
theorem LoopGraph.krullDimNat_contractEdges [Finite V] [DecidableEq V] (k : Type*) [Field k]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsSeparableEdgeList es) :
    (G.contractEdges es).krullDimNat + es.length = G.krullDimNat :=
  G.krullDimNat_contractEdges_of_isPriorSeparable k hes hreg hsep.isPriorSeparableEdgeList

/-- Iterated contraction along a prior-separable list preserves `hSeries`. -/
theorem LoopGraph.hSeries_contractEdges_of_isPriorSeparable [Finite V] [DecidableEq V] (k : Type*)
    [Field k] {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsPriorSeparableEdgeList es) :
    (G.contractEdges es).hSeries k = G.hSeries k := by
  have hdim := G.krullDimNat_contractEdges_of_isPriorSeparable k hes hreg hsep
  rw [LoopGraph.hSeries_def, LoopGraph.hSeries_def,
    G.edgeRingHilbertSeries_contractEdges_of_isPriorSeparable k hes hreg hsep, mul_assoc,
    ← pow_add, add_comm, hdim]

/-- Proposition `\label{HS}` (`h`-series of `G_{e_1, ..., e_t}`). -/
theorem LoopGraph.hSeries_contractEdges [Finite V] [DecidableEq V] (k : Type*) [Field k]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsSeparableEdgeList es) :
    (G.contractEdges es).hSeries k = G.hSeries k :=
  G.hSeries_contractEdges_of_isPriorSeparable k hes hreg hsep.isPriorSeparableEdgeList

/-- Iterated partial polarization along a prior-separable list preserves `hSeries`. -/
theorem LoopGraph.hSeries_polarizeEdges_of_isPriorSeparable [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsPriorSeparableEdgeList es) :
    (G.polarizeEdges es).hSeries k = G.hSeries k := by
  rw [LoopGraph.hSeries_def, LoopGraph.hSeries_def,
    G.edgeRingHilbertSeries_polarizeEdges_of_isPriorSeparable k hes hreg hsep,
    G.krullDimNat_polarizeEdges_of_isPriorSeparable k hes hreg hsep]

/-- Proposition `\label{HS}` (`h`-series of `G^{e_1, ..., e_t}`). -/
theorem LoopGraph.hSeries_polarizeEdges [Finite V] (k : Type*) [Field k] {G : LoopGraph V}
    {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsSeparableEdgeList es) :
    (G.polarizeEdges es).hSeries k = G.hSeries k :=
  G.hSeries_polarizeEdges_of_isPriorSeparable k hes hreg hsep.isPriorSeparableEdgeList

/-- Iterated contraction along a prior-separable list preserves `hVector`. -/
theorem LoopGraph.hVector_contractEdges_of_isPriorSeparable [Finite V] [DecidableEq V] (k : Type*)
    [Field k] {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsPriorSeparableEdgeList es) (j : ℕ) :
    (G.contractEdges es).hVector k j = G.hVector k j := by
  rw [LoopGraph.hVector_def, LoopGraph.hVector_def,
    G.hSeries_contractEdges_of_isPriorSeparable k hes hreg hsep]

/-- Proposition `\label{HS}` (`h`-vector of `G_{e_1, ..., e_t}`). -/
theorem LoopGraph.hVector_contractEdges [Finite V] [DecidableEq V] (k : Type*) [Field k]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsSeparableEdgeList es) (j : ℕ) :
    (G.contractEdges es).hVector k j = G.hVector k j :=
  G.hVector_contractEdges_of_isPriorSeparable k hes hreg hsep.isPriorSeparableEdgeList j

/-- Iterated partial polarization along a prior-separable list preserves `hVector`. -/
theorem LoopGraph.hVector_polarizeEdges_of_isPriorSeparable [Finite V] (k : Type*) [Field k]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsPriorSeparableEdgeList es) (j : ℕ) :
    (G.polarizeEdges es).hVector k j = G.hVector k j := by
  rw [LoopGraph.hVector_def, LoopGraph.hVector_def,
    G.hSeries_polarizeEdges_of_isPriorSeparable k hes hreg hsep]

/-- Proposition `\label{HS}` (`h`-vector of `G^{e_1, ..., e_t}`). -/
theorem LoopGraph.hVector_polarizeEdges [Finite V] (k : Type*) [Field k] {G : LoopGraph V}
    {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2) (hsep : G.IsSeparableEdgeList es) (j : ℕ) :
    (G.polarizeEdges es).hVector k j = G.hVector k j :=
  G.hVector_polarizeEdges_of_isPriorSeparable k hes hreg hsep.isPriorSeparableEdgeList j

end IteratedHilbertSeries

/-! ### 4. Perfect Matchings, Induced Matchings, and Degree Bound -/

section PerfectMatchingAndMain

variable {V : Type*}

/-- Exact adjacency of `(G.polarizeEdges es).base` outside `removedVerts es`. -/
theorem LoopGraph.polarizeEdges_base_adj_iff_of_notMem_removedVerts [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    {a b : V} (ha : a ∉ LoopGraph.removedVerts es) (hb : b ∉ LoopGraph.removedVerts es) :
    (G.polarizeEdges es).base.Adj a b ↔
      a ≠ b ∧ ∃ u v : V, G.base.Adj u v ∧
        LoopGraph.collapseMap es u = a ∧ LoopGraph.collapseMap es v = b := by
  induction es generalizing G with
  | nil =>
    simp only [LoopGraph.polarizeEdges_nil, LoopGraph.collapseMap_nil]
    exact ⟨fun h ↦ ⟨h.ne, a, b, h, rfl, rfl⟩, fun ⟨_, u, v, huv, hu, hv⟩ ↦ hu ▸ hv ▸ huv⟩
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨_, hxy, _, hy, _⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
    have hnot : ∀ {w : V}, w ∉ LoopGraph.removedVerts ((x, y) :: rest) →
        w ≠ y ∧ w ∉ LoopGraph.removedVerts rest := fun {w} hw ↦
      ⟨fun h ↦ hw ((LoopGraph.mem_removedVerts_iff _ _).mpr ⟨(x, y), List.mem_cons_self, h⟩),
        fun h ↦ by
          obtain ⟨e, he, rfl⟩ := (LoopGraph.mem_removedVerts_iff rest w).mp h
          exact hw ((LoopGraph.mem_removedVerts_iff _ _).mpr ⟨e, List.mem_cons_of_mem _ he, rfl⟩)⟩
    obtain ⟨hay, ha_rest⟩ := hnot ha; obtain ⟨hby, hb_rest⟩ := hnot hb
    have hcy : LoopGraph.collapseMap rest y = y :=
      LoopGraph.collapseMap_eq_self_of_notMem_removedVerts <| by
        rw [LoopGraph.mem_removedVerts_iff]; rintro ⟨e, he, heq⟩; exact (hy e he).2 heq
    rw [LoopGraph.polarizeEdges_cons,
      ih (G.polarizeEdge x y) (G.isDisjointEdgeList_tail_polarizeEdge hes) ha_rest hb_rest]
    refine and_congr_right fun hab ↦ ⟨?_, ?_⟩
    · rintro ⟨u, v, huv, hu, hv⟩
      have huy : u ≠ y := fun h ↦ hay (hu.symm.trans (h ▸ hcy))
      have hvy : v ≠ y := fun h ↦ hby (hv.symm.trans (h ▸ hcy))
      rw [G.polarizeEdge_base_adj_iff] at huv
      rcases huv.2 with ⟨_, _, h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩⟩ | ⟨_, h4⟩ | ⟨h5, _⟩
      exacts [⟨u, v, h1, by rw [LoopGraph.collapseMap_cons, ite_eq_right huy, hu],
          by rw [LoopGraph.collapseMap_cons, ite_eq_right hvy, hv]⟩,
        ⟨y, v, h2.symm, by rw [LoopGraph.collapseMap_cons, ite_eq_left rfl, hu],
          by rw [LoopGraph.collapseMap_cons, ite_eq_right hvy, hv]⟩,
        ⟨u, y, h3, by rw [LoopGraph.collapseMap_cons, ite_eq_right huy, hu],
          by rw [LoopGraph.collapseMap_cons, ite_eq_left rfl, hv]⟩,
        absurd h4 hvy, absurd h5 huy]
    · rintro ⟨u₀, v₀, huv₀, hu₀, hv₀⟩
      rw [LoopGraph.collapseMap_cons] at hu₀ hv₀
      set u := if u₀ = y then x else u₀; set v := if v₀ = y then x else v₀
      have huy : u ≠ y := by dsimp only [u]; split_ifs with h; exacts [hxy, h]
      have hvy : v ≠ y := by dsimp only [v]; split_ifs with h; exacts [hxy, h]
      refine ⟨u, v, (G.polarizeEdge_base_adj_iff x y u v).mpr
        ⟨fun h ↦ hab (hu₀.symm.trans (h ▸ hv₀)), Or.inl ⟨huy, hvy, ?_⟩⟩, hu₀, hv₀⟩
      by_cases hu0y : u₀ = y <;> by_cases hv0y : v₀ = y
      · exact absurd (hu0y.trans hv0y.symm) huv₀.ne
      · exact Or.inr (Or.inl ⟨by simp [u, hu0y], by simpa [v, hv0y, hu0y] using huv₀.symm⟩)
      · exact Or.inr (Or.inr ⟨by simp [v, hv0y], by simpa [u, hu0y, hv0y] using huv₀⟩)
      · exact Or.inl (by simpa [u, v, hu0y, hv0y] using huv₀)

/-- For a perfect matching `es`, the unremoved vertices are precisely `{e.1 | e ∈ es}`. -/
theorem notMem_removedVerts_iff_exists_fst {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2) (v : V) :
    v ∉ LoopGraph.removedVerts es ↔ ∃ e ∈ es, v = e.1 := by
  refine ⟨fun hv ↦ ?_, fun ⟨e, he, h⟩ ↦ h ▸ hes.fst_notMem_removedVerts he⟩
  obtain ⟨e, he, hve | hve⟩ := hperf v
  exacts [⟨e, he, hve⟩, absurd ((LoopGraph.mem_removedVerts_iff es v).mpr ⟨e, he, hve⟩) hv]

/-- Contracting every edge of a perfect matching produces a loop at every remaining vertex. -/
theorem loops_contractEdges_of_perfectMatching [DecidableEq V] {G : SimpleGraph V}
    {es : List (V × V)} (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2) :
    ((LoopGraph.ofSimpleGraph G).contractEdges es).loops = Set.univ := by
  ext a; simp only [LoopGraph.mem_contractEdges_loops_iff, Set.mem_univ, iff_true]
  obtain ⟨e, he, hae⟩ := (notMem_removedVerts_iff_exists_fst hes hperf a.1).mp a.2
  exact ⟨e.1, e.2, (((LoopGraph.ofSimpleGraph G).isDisjointEdgeList_iff es).mp hes).1 e he,
    by rw [LoopGraph.collapseMap_eq_self_of_notMem_removedVerts (hes.fst_notMem_removedVerts he),
      hae], by rw [hes.collapseMap_snd he, hae]⟩

private lemma disjointEdgeList_eq_of_fst_eq {G : LoopGraph V} {es : List (V × V)}
    (hes : G.IsDisjointEdgeList es) {e₁ e₂ : V × V} (he₁ : e₁ ∈ es) (he₂ : e₂ ∈ es)
    (h : e₁.1 = e₂.1) : e₁ = e₂ := by
  induction es with
  | nil => cases he₁
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨_, _, hx, _, hrest⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
    rcases List.mem_cons.mp he₁ with rfl | h1 <;> rcases List.mem_cons.mp he₂ with rfl | h2
    exacts [rfl, absurd h (hx e₂ h2).1, absurd h.symm (hx e₁ h1).1, ih hrest h1 h2]

private lemma collapseMap_eq_fst_iff [DecidableEq V] {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    {e : V × V} (he : e ∈ es) (u : V) :
    LoopGraph.collapseMap es u = e.1 ↔ u = e.1 ∨ u = e.2 := by
  refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e', he', rfl | rfl⟩ := hperf u
    · rw [LoopGraph.collapseMap_eq_self_of_notMem_removedVerts
        (hes.fst_notMem_removedVerts he')] at hu
      exact Or.inl (congrArg Prod.fst (disjointEdgeList_eq_of_fst_eq hes he' he hu))
    · rw [hes.collapseMap_snd he'] at hu
      exact Or.inr (congrArg Prod.snd (disjointEdgeList_eq_of_fst_eq hes he' he hu))
  · rcases h with rfl | rfl
    exacts [LoopGraph.collapseMap_eq_self_of_notMem_removedVerts (hes.fst_notMem_removedVerts he),
      hes.collapseMap_snd he]

/-- Adjacency in `((ofSimpleGraph G).contractEdges es).base` for a perfect matching `es`: two
distinct matching edges are adjacent iff `G` has a cross-edge between their endpoints. -/
theorem contractEdges_base_adj_of_perfectMatching [DecidableEq V] {G : SimpleGraph V}
    {es : List (V × V)} (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    {e₁ e₂ : V × V} (he₁ : e₁ ∈ es) (he₂ : e₂ ∈ es) (hne : e₁.1 ≠ e₂.1) :
    ((LoopGraph.ofSimpleGraph G).contractEdges es).base.Adj
        ⟨e₁.1, hes.fst_notMem_removedVerts he₁⟩ ⟨e₂.1, hes.fst_notMem_removedVerts he₂⟩ ↔
      G.Adj e₁.1 e₂.1 ∨ G.Adj e₁.1 e₂.2 ∨ G.Adj e₁.2 e₂.1 ∨ G.Adj e₁.2 e₂.2 := by
  rw [LoopGraph.contractEdges_base_adj_iff]
  simp only [hne, ne_eq, not_false_eq_true, true_and, LoopGraph.adj_ofSimpleGraph_iff]
  have hc1 := collapseMap_eq_fst_iff hes hperf he₁
  have hc2 := collapseMap_eq_fst_iff hes hperf he₂
  constructor
  · rintro ⟨u, v, huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · rcases (hc1 u).mp hu with rfl | rfl <;> rcases (hc2 v).mp hv with rfl | rfl <;> tauto
    · rcases (hc2 u).mp hu with rfl | rfl <;> rcases (hc1 v).mp hv with rfl | rfl
      exacts [Or.inl huv.symm, Or.inr (Or.inr (Or.inl huv.symm)),
        Or.inr (Or.inl huv.symm), Or.inr (Or.inr (Or.inr huv.symm))]
  · rintro (h | h | h | h)
    exacts [⟨e₁.1, e₂.1, h, Or.inl ⟨(hc1 _).mpr (Or.inl rfl), (hc2 _).mpr (Or.inl rfl)⟩⟩,
      ⟨e₁.1, e₂.2, h, Or.inl ⟨(hc1 _).mpr (Or.inl rfl), (hc2 _).mpr (Or.inr rfl)⟩⟩,
      ⟨e₁.2, e₂.1, h, Or.inl ⟨(hc1 _).mpr (Or.inr rfl), (hc2 _).mpr (Or.inl rfl)⟩⟩,
      ⟨e₁.2, e₂.2, h, Or.inl ⟨(hc1 _).mpr (Or.inr rfl), (hc2 _).mpr (Or.inr rfl)⟩⟩]

/-- For a perfect matching `es` of a simple graph `G`, the induced subgraph of
`((ofSimpleGraph G).polarizeEdges es).base` on `{e.1 | e ∈ es}` is graph-isomorphic to
`((ofSimpleGraph G).contractEdges es).base`. -/
noncomputable def polarizeEdges_induce_fst_iso_contractEdges [DecidableEq V]
    {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2) :
    ((LoopGraph.ofSimpleGraph G).polarizeEdges es).base.induce {v : V | ∃ e ∈ es, v = e.1} ≃g
      ((LoopGraph.ofSimpleGraph G).contractEdges es).base where
  toFun a := ⟨a.1, (notMem_removedVerts_iff_exists_fst hes hperf a.1).mpr a.2⟩
  invFun b := ⟨b.1, (notMem_removedVerts_iff_exists_fst hes hperf b.1).mp b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {a b} ↦ by
    have ha := (notMem_removedVerts_iff_exists_fst hes hperf a.1).mpr a.2
    have hb := (notMem_removedVerts_iff_exists_fst hes hperf b.1).mpr b.2
    change ((LoopGraph.ofSimpleGraph G).contractEdges es).base.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ ↔
      ((LoopGraph.ofSimpleGraph G).polarizeEdges es).base.Adj a.1 b.1
    rw [LoopGraph.contractEdges_base_adj_iff,
      (LoopGraph.ofSimpleGraph G).polarizeEdges_base_adj_iff_of_notMem_removedVerts hes ha hb]
    simp only [LoopGraph.base_ofSimpleGraph, LoopGraph.adj_ofSimpleGraph_iff]
    refine and_congr_right fun _ ↦ ⟨?_, fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨u, v, huv, Or.inl ⟨hu, hv⟩⟩⟩
    rintro ⟨u, v, huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    exacts [⟨u, v, huv, hu, hv⟩, ⟨v, u, huv.symm, hv, hu⟩]

private lemma isIndepSet_map_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : H₁ ≃g H₂) {σ : Finset W₁} (hσ : H₁.IsIndepSet (σ : Set W₁)) :
    H₂.IsIndepSet ((σ.map f.toEquiv.toEmbedding : Finset W₂) : Set W₂) := by
  intro x hx y hy hne hadj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
  exact hσ ha hb (fun h ↦ hne (congrArg f h)) (f.map_rel_iff.mp hadj)

private lemma faceCount_indepLowerSet_eq_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (j : ℕ) :
    H₁.indepLowerSet.ofSetLowerSet.faceCount j =
      H₂.indepLowerSet.ofSetLowerSet.faceCount j := by
  classical
  rw [LowerSet.faceCount_def, LowerSet.faceCount_def]
  refine Finset.card_bij (fun σ _ ↦ σ.map e.toEquiv.toEmbedding)
    (fun σ hσ ↦ by
      rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
        SimpleGraph.mem_indepLowerSet_iff] at hσ ⊢
      exact ⟨isIndepSet_map_iso e hσ.1, by rw [Finset.card_map, hσ.2]⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h)
    (fun τ hτ ↦ by
      rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
        SimpleGraph.mem_indepLowerSet_iff] at hτ
      refine ⟨τ.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
      · rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet, SimpleGraph.mem_indepLowerSet_iff]
        exact ⟨isIndepSet_map_iso e.symm hτ.1, by rw [Finset.card_map, hτ.2]⟩
      · ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [e.apply_symm_apply] at hy; exact hy ▸ hz,
          fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩)

/-- Corollary `\label{CM}` (generalized without the redundant Cohen–Macaulay hypothesis): if `es`
is a disjoint separable perfect matching of regular edges of `G`, then the `h`-vector of
`G.EdgeRing k` equals the `f`-vector of the independence complex of
`((ofSimpleGraph G).polarizeEdges es).base` induced on `{e.1 | e ∈ es}`. -/
theorem edgeRingHVector_eq_faceCount_polarizeEdges [Fintype V] [DecidableEq V] (k : Type*)
    [Field k] {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hreg : ∀ e ∈ es, IsRegularEdge k G e.1 e.2)
    (hsep : (LoopGraph.ofSimpleGraph G).IsSeparableEdgeList es) (j : ℕ) :
    let H_ind :=
      ((LoopGraph.ofSimpleGraph G).polarizeEdges es).base.induce {v : V | ∃ e ∈ es, v = e.1}
    edgeRingHVector k G j = (H_ind.indepLowerSet.ofSetLowerSet.faceCount j : ℤ) := by
  classical
  intro H_ind
  let LG := LoopGraph.ofSimpleGraph G
  have hreg' : ∀ e ∈ es, LG.IsRegularEdge k e.1 e.2 := fun e he ↦
    (loopGraph_isRegularEdge_ofSimpleGraph_iff k G e.1 e.2).mpr (hreg e he)
  rw [edgeRingHVector_def, ← LG.hVector_contractEdges k hes hreg' hsep j,
    (LG.contractEdges es).hVector_of_loops_eq_univ k
      (loops_contractEdges_of_perfectMatching hes hperf) j]
  have hiso := faceCount_indepLowerSet_eq_of_iso
    (polarizeEdges_induce_fst_iso_contractEdges hes hperf) j
  exact congrArg Nat.cast hiso.symm

/-- Theorem `\label{main}` (separable form): for a perfect matching `es` of edges with Property
`P` satisfying `IsSeparableEdgeList`, `edgeRingHVector k G i` equals the number of `i`-element
subsets of `M = {s(e.1, e.2) | e ∈ es}` forming an induced matching of `G`. -/
theorem edgeRingHVector_eq_card_inducedMatchings_subset_of_isSeparable [Finite V] [DecidableEq V]
    (k : Type*) [Field k] {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hP : ∀ e ∈ es, HasPropertyP G e.1 e.2)
    (hsep : (LoopGraph.ofSimpleGraph G).IsSeparableEdgeList es) (i : ℕ) :
    let M : Finset (Sym2 V) := (es.map fun e ↦ s(e.1, e.2)).toFinset
    let _ := Classical.decPred fun N : Finset (Sym2 V) ↦ G.IsInducedMatching (N : Set (Sym2 V))
    edgeRingHVector k G i =
      (((M.powersetCard i).filter
        (fun N : Finset (Sym2 V) ↦ G.IsInducedMatching (N : Set (Sym2 V)))).card : ℤ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro M _
  let LG := LoopGraph.ofSimpleGraph G
  have hreg : ∀ e ∈ es, LG.IsRegularEdge k e.1 e.2 := fun e he ↦
    (loopGraph_isRegularEdge_ofSimpleGraph_iff k G e.1 e.2).mpr
      ((isRegularEdge_iff_hasPropertyP k G e.1 e.2).mpr (hP e he))
  rw [edgeRingHVector_def, ← LG.hVector_contractEdges k hes hreg hsep i,
    (LG.contractEdges es).hVector_of_loops_eq_univ k
      (loops_contractEdges_of_perfectMatching hes hperf) i, LowerSet.faceCount_def]
  congr 1
  let W := {v : V // v ∉ LoopGraph.removedVerts es}
  choose edgeOf hedgeOf_mem hedgeOf_fst using fun a : W ↦
    (notMem_removedVerts_iff_exists_fst hes hperf a.1).mp a.2
  have hdisj_verts : ∀ {e₁ e₂ : V × V}, e₁ ∈ es → e₂ ∈ es → e₁ ≠ e₂ →
      ∀ u ∈ s(e₁.1, e₁.2), ∀ v ∈ s(e₂.1, e₂.2), u ≠ v := by
    intro e₁ e₂ he₁ he₂ hne u hu v hv huv; subst huv
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with h | h
    · exact hne (disjointEdgeList_eq_of_fst_eq hes he₁ he₂ h)
    · exact hes.fst_notMem_removedVerts he₁ ((LoopGraph.mem_removedVerts_iff es _).mpr ⟨e₂, he₂, h⟩)
    · exact hes.fst_notMem_removedVerts he₂
        ((LoopGraph.mem_removedVerts_iff es _).mpr ⟨e₁, he₁, h.symm⟩)
    · exact hne (disjointEdgeList_eq_of_fst_eq hes he₁ he₂
        ((hes.collapseMap_snd he₁).symm.trans (h ▸ hes.collapseMap_snd he₂)))
  let toEdge : W ↪ Sym2 V :=
    ⟨fun a ↦ s((edgeOf a).1, (edgeOf a).2), fun a b hab ↦ by
      dsimp only at hab
      have ha_mem : (edgeOf a).1 ∈ s((edgeOf b).1, (edgeOf b).2) := hab ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp ha_mem with h | h
      · exact Subtype.ext ((hedgeOf_fst a).trans (h.trans (hedgeOf_fst b).symm))
      · exact absurd ((LoopGraph.mem_removedVerts_iff es _).mpr ⟨edgeOf b, hedgeOf_mem b, h⟩)
          (hes.fst_notMem_removedVerts (hedgeOf_mem a))⟩
  have hadj_c_iff : ∀ {a b : W}, a ≠ b →
      ((LG.contractEdges es).base.Adj a b ↔
        G.Adj (edgeOf a).1 (edgeOf b).1 ∨ G.Adj (edgeOf a).1 (edgeOf b).2 ∨
          G.Adj (edgeOf a).2 (edgeOf b).1 ∨ G.Adj (edgeOf a).2 (edgeOf b).2) := by
    intro a b hab
    have hfst_ne : (edgeOf a).1 ≠ (edgeOf b).1 := fun h ↦
      hab (Subtype.ext ((hedgeOf_fst a).trans (h.trans (hedgeOf_fst b).symm)))
    have ha_eq : a = ⟨(edgeOf a).1, hes.fst_notMem_removedVerts (hedgeOf_mem a)⟩ :=
      Subtype.ext (hedgeOf_fst a)
    have hb_eq : b = ⟨(edgeOf b).1, hes.fst_notMem_removedVerts (hedgeOf_mem b)⟩ :=
      Subtype.ext (hedgeOf_fst b)
    have h := contractEdges_base_adj_of_perfectMatching hes hperf
      (hedgeOf_mem a) (hedgeOf_mem b) hfst_ne
    rwa [← ha_eq, ← hb_eq] at h
  have hind_iff : ∀ S : Finset W,
      (LG.contractEdges es).base.IsIndepSet (S : Set W) ↔
        G.IsInducedMatching ((S.map toEdge : Finset (Sym2 V)) : Set (Sym2 V)) := by
    intro S; rw [SimpleGraph.isInducedMatching_iff]
    refine ⟨fun hS ↦ ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩,
      fun ⟨_, hIM⟩ a ha b hb hab hadj_c ↦ ?_⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
      exact ((hasPropertyP_iff G _ _).mp (hP _ (hedgeOf_mem a))).1
    · obtain ⟨a, haS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
      obtain ⟨b, hbS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
      have hab : a ≠ b := fun h ↦ hne (congrArg toEdge h)
      have he_ne : edgeOf a ≠ edgeOf b := fun h ↦
        hab (Subtype.ext ((hedgeOf_fst a).trans
          ((congrArg Prod.fst h).trans (hedgeOf_fst b).symm)))
      refine ⟨hdisj_verts (hedgeOf_mem a) (hedgeOf_mem b) he_ne u hu v hv, fun hadj ↦ ?_⟩
      exact hS haS hbS hab ((hadj_c_iff hab).mpr <| by
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
          tauto)
    · have h1 := Finset.mem_coe.mpr (Finset.mem_map_of_mem toEdge ha)
      have h2 := Finset.mem_coe.mpr (Finset.mem_map_of_mem toEdge hb)
      have hne_e : toEdge a ≠ toEdge b := toEdge.injective.ne hab
      rcases (hadj_c_iff hab).mp hadj_c with h | h | h | h
      exacts [(hIM h1 h2 hne_e (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).2 h,
        (hIM h1 h2 hne_e (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)).2 h,
        (hIM h1 h2 hne_e (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)).2 h,
        (hIM h1 h2 hne_e (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)).2 h]
  refine Finset.card_bij (fun (S : Finset W) _ ↦ S.map toEdge) (fun S hS ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective toEdge h) (fun N hN ↦ ?_)
  · rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff] at hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun e he ↦ ?_,
      by rw [Finset.card_map, hS.2]⟩, (hind_iff S).mp hS.1⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨edgeOf a, hedgeOf_mem a, rfl⟩)
  · obtain ⟨hNp, hNIM⟩ := Finset.mem_filter.mp hN
    obtain ⟨hNM, hNcard⟩ := Finset.mem_powersetCard.mp hNp
    let S : Finset W := Finset.univ.filter fun a ↦ toEdge a ∈ N
    have hmap : S.map toEdge = N := by
      ext e; simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun heN ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hNM heN))
      let a : W := ⟨p.1, hes.fst_notMem_removedVerts hp⟩
      have hto : toEdge a = s(p.1, p.2) := by
        change s((edgeOf a).1, (edgeOf a).2) = s(p.1, p.2)
        rw [disjointEdgeList_eq_of_fst_eq hes (hedgeOf_mem a) hp (hedgeOf_fst a).symm]
      exact ⟨a, hto.symm ▸ heN, hto⟩
    refine ⟨S, ?_, hmap⟩
    rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet, SimpleGraph.mem_indepLowerSet_iff]
    exact ⟨(hind_iff S).mpr (hmap.symm ▸ hNIM), by rw [← Finset.card_map toEdge, hmap, hNcard]⟩

/-- Theorem `\label{main}`: if `G` is a finite simple graph and `es` is a left-separable perfect
matching with Property `P`, then `h_i` is the number of `i`-element subsets of the matching
forming an induced matching of `G`. -/
theorem edgeRingHVector_eq_card_inducedMatchings_subset [Finite V] [DecidableEq V] (k : Type*)
    [Field k] {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hP : ∀ e ∈ es, HasPropertyP G e.1 e.2)
    (hsep : (LoopGraph.ofSimpleGraph G).IsLeftSeparableEdgeList es) (i : ℕ) :
    let M : Finset (Sym2 V) := (es.map fun e ↦ s(e.1, e.2)).toFinset
    let _ := Classical.decPred fun N : Finset (Sym2 V) ↦ G.IsInducedMatching (N : Set (Sym2 V))
    edgeRingHVector k G i =
      (((M.powersetCard i).filter
        (fun N : Finset (Sym2 V) ↦ G.IsInducedMatching (N : Set (Sym2 V)))).card : ℤ) :=
  edgeRingHVector_eq_card_inducedMatchings_subset_of_isSeparable k hes hperf hP
    hsep.isSeparableEdgeList i

/-- Pointwise degree bound for the `h`-vector: under the hypotheses of Corollary `\label{CM}`,
every index `i` with `edgeRingHVector k G i ≠ 0` satisfies `i ≤ indMatchNum G`. -/
theorem le_indMatchNum_of_hVector_ne_zero [Finite V] (k : Type*) [Field k]
    {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hreg : ∀ e ∈ es, IsRegularEdge k G e.1 e.2)
    (hsep : (LoopGraph.ofSimpleGraph G).IsSeparableEdgeList es)
    {i : ℕ} (hi : edgeRingHVector k G i ≠ 0) :
    i ≤ indMatchNum G := by
  classical
  have hP : ∀ e ∈ es, HasPropertyP G e.1 e.2 := fun e he ↦
    (isRegularEdge_iff_hasPropertyP k G e.1 e.2).mp (hreg e he)
  have heq := edgeRingHVector_eq_card_inducedMatchings_subset_of_isSeparable k hes hperf hP hsep i
  dsimp only at heq
  rw [heq, Nat.cast_ne_zero, Finset.card_ne_zero] at hi
  obtain ⟨N, hN⟩ := hi
  obtain ⟨hNp, hNIM⟩ := Finset.mem_filter.mp hN
  rw [← (Finset.mem_powersetCard.mp hNp).2]
  exact card_le_indMatchNum hNIM

/-- The support of the `h`-vector inside `Finset.range (G.indepNum + 1)` is nonempty (`h_0 = 1`). -/
theorem hVector_support_nonempty [Finite V] (k : Type*) [Field k] (G : SimpleGraph V) :
    ((Finset.range (G.indepNum + 1)).filter (fun i ↦ edgeRingHVector k G i ≠ 0)).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

/-- Maximum support degree bound for the `h`-vector: under the hypotheses of Corollary `\label{CM}`
(without needing the redundant Cohen–Macaulay hypothesis), `max {i | h_i ≠ 0} ≤ ind(G)`. -/
theorem max_hVector_support_le_indMatchNum [Finite V] (k : Type*) [Field k]
    {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hreg : ∀ e ∈ es, IsRegularEdge k G e.1 e.2)
    (hsep : (LoopGraph.ofSimpleGraph G).IsSeparableEdgeList es) :
    ((Finset.range (G.indepNum + 1)).filter (fun i ↦ edgeRingHVector k G i ≠ 0)).max'
        (hVector_support_nonempty k G) ≤
      indMatchNum G :=
  Finset.max'_le _ _ _ fun _ hi ↦
    le_indMatchNum_of_hVector_ne_zero k hes hperf hreg hsep (Finset.mem_filter.mp hi).2

end PerfectMatchingAndMain

end Papers.arxiv_2412_10335
