module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v1, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Deza
public import PaperLib.Combinatorics.SimpleGraph.SubspaceGraph.StronglyRegular
public import PaperLib.LinearAlgebra.Projectivization.Spread

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General Theory of $q$-Analogs of Deza Graphs

Section 3 (`\label{sec:deza}`–`\label{prop:extendthroughspread}`) of Crnković, De Boeck, Pavese,
and Švob, *$q$-Analogs of divisible design graphs and Deza graphs* (`arXiv:2405.13230`), under
standard Lean axioms (`{propext, Classical.choice, Quot.sound}`): `IsQDeza`, repaired
`\label{th:dezastandardequation}` and counterexamples, repaired `\label{th:q-Deza->Deza}` and
counterexample, and
`\label{prop:extendthroughspread}`.
-/

public section
namespace Papers.arxiv_2405_13230
open PaperLib.SubspaceGraph

section DezaDefs
/-- A $k$-regular subspace graph $\mathcal{E}$ over $\mathbb{F}_q$ is a *$q$-ary Deza graph*
with parameters $(v, k, b, a; q)$ if $a \le b$ and distinct vertices $X \ne Y$ share $a$ or $b$
common neighbors in $\Gamma(\mathcal{E})$. -/
def IsQDeza {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (E : Set (Submodule K W)) (k b a : ℕ) : Prop :=
  IsRegular E k ∧ a ≤ b ∧ ∀ ⦃X Y : Vertex K W⦄, X ≠ Y →
    ((simpleGraph E).commonNeighbors X Y).ncard = a ∨
      ((simpleGraph E).commonNeighbors X Y).ncard = b

section
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
/-- Definitional unfolding of `IsQDeza`. -/
theorem isQDeza_def (E : Set (Submodule K W)) (k b a : ℕ) :
    IsQDeza E k b a = (IsRegular E k ∧ a ≤ b ∧ ∀ ⦃X Y : Vertex K W⦄, X ≠ Y →
      ((simpleGraph E).commonNeighbors X Y).ncard = a ∨
        ((simpleGraph E).commonNeighbors X Y).ncard = b) := by unfold IsQDeza; rfl
@[simp, grind =]
theorem isQDeza_iff {E : Set (Submodule K W)} {k b a : ℕ} :
    IsQDeza E k b a ↔ IsRegular E k ∧ a ≤ b ∧ ∀ ⦃X Y : Vertex K W⦄, X ≠ Y →
      ((simpleGraph E).commonNeighbors X Y).ncard = a ∨
        ((simpleGraph E).commonNeighbors X Y).ncard = b := by unfold IsQDeza; rfl
/-- Every $q$-Deza graph is a $k$-regular subspace graph. -/
theorem IsQDeza.isRegular {E : Set (Submodule K W)} {k b a : ℕ} (hE : IsQDeza E k b a) :
    IsRegular E k := hE.1
/-- Every $q$-Deza graph is a subspace graph. -/
theorem IsQDeza.isSubspaceGraph {E : Set (Submodule K W)} {k b a : ℕ} (hE : IsQDeza E k b a) :
    IsSubspaceGraph E := hE.1.isSubspaceGraph
/-- The common-neighbor parameters of a $q$-Deza graph satisfy $a \le b$. -/
theorem IsQDeza.le {E : Set (Submodule K W)} {k b a : ℕ} (hE : IsQDeza E k b a) : a ≤ b := hE.2.1
/-- Any two distinct vertices in a $q$-Deza graph have $a$ or $b$ common neighbors. -/
theorem IsQDeza.commonNeighbors_eq {E : Set (Submodule K W)} {k b a : ℕ}
    (hE : IsQDeza E k b a) {X Y : Vertex K W} (hne : X ≠ Y) :
    ((simpleGraph E).commonNeighbors X Y).ncard = a ∨
      ((simpleGraph E).commonNeighbors X Y).ncard = b := hE.2.2 hne
/-- Every strongly regular $q$-ary graph is a $q$-Deza graph with parameters
$(\max(\ell, \mu), \min(\ell, \mu))$. -/
theorem IsSRG.isQDeza {E : Set (Submodule K W)} {k ℓ μ : ℕ} (hE : IsSRG E k ℓ μ) :
    IsQDeza E k (max ℓ μ) (min ℓ μ) := by
  refine ⟨hE.isRegular, min_le_max, fun X Y hne ↦ ?_⟩
  rcases le_total ℓ μ with h | h <;> by_cases hadj : Adj E X Y <;>
    simp [hE.ncard_commonNeighbors_of_adj, hE.ncard_commonNeighbors_of_not_adj, hne, hadj, h]
end

section
variable {K W₁ W₂ : Type*} [DivisionRing K]
  [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
/-- Transport of the $q$-Deza property along a $K$-linear equivalence. -/
theorem IsQDeza.map {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)} {k b a : ℕ}
    (hE₁ : IsQDeza E₁ k b a) (e : W₁ ≃ₗ[K] W₂)
    (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) : IsQDeza E₂ k b a := by
  let φ := simpleGraphIsoOfLinearEquiv e he
  refine ⟨hE₁.isRegular.map e he, hE₁.le, fun X Y hne ↦ ?_⟩
  have hnc : ((simpleGraph E₂).commonNeighbors X Y).ncard =
      ((simpleGraph E₁).commonNeighbors (φ.symm X) (φ.symm Y)).ncard := by
    simp_rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun z ↦ ⟨φ.symm z.1, by simpa using φ.symm.map_rel_iff.mpr z.2.1,
      by simpa using φ.symm.map_rel_iff.mpr z.2.2⟩, fun z ↦ ⟨φ z.1,
      by simpa using φ.map_rel_iff.mpr z.2.1, by simpa using φ.map_rel_iff.mpr z.2.2⟩,
      fun z ↦ Subtype.ext (φ.apply_symm_apply z.1), fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)⟩
  exact hnc ▸ hE₁.commonNeighbors_eq fun h ↦ hne (by simpa using congrArg φ h)
/-- Projective equivalence preserves the $q$-Deza property. -/
theorem ProjEquiv.isQDeza_iff {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    {k b a : ℕ} (h : ProjEquiv E₁ E₂) : IsQDeza E₁ k b a ↔ IsQDeza E₂ k b a :=
  ⟨fun hE ↦ by obtain ⟨e, he⟩ := projEquiv_iff.mp h; exact hE.map e he,
    fun hE ↦ by obtain ⟨e, he⟩ := projEquiv_iff.mp h.symm; exact hE.map e he⟩
end
end DezaDefs

section StandardEquation
section
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
/-- Number of vertices $Y \ne X$ sharing $\lambda$ common neighbors with $X$ in
$\Gamma(\mathcal{E})$, corresponding to $n_{\mathcal{E}}(\lambda)$ with $Y \ne X$ and
$\setminus \{X, Y\}$ restored. -/
noncomputable def qDezaCommonNeighborCount (E : Set (Submodule K W)) (X : Vertex K W) (lam : ℕ) :
    ℕ := ({Y : Vertex K W | Y ≠ X ∧ ((simpleGraph E).commonNeighbors X Y).ncard = lam}).ncard
/-- Definitional unfolding of `qDezaCommonNeighborCount`. -/
theorem qDezaCommonNeighborCount_def (E : Set (Submodule K W)) (X : Vertex K W) (lam : ℕ) :
    qDezaCommonNeighborCount E X lam =
      ({Y : Vertex K W | Y ≠ X ∧ ((simpleGraph E).commonNeighbors X Y).ncard = lam}).ncard := by
  unfold qDezaCommonNeighborCount; rfl
/-- `qDezaCommonNeighborCount` coincides with `SimpleGraph.commonNeighborMultiplicity`. -/
@[simp, grind =]
theorem qDezaCommonNeighborCount_eq_commonNeighborMultiplicity (E : Set (Submodule K W))
    (X : Vertex K W) (lam : ℕ) :
    qDezaCommonNeighborCount E X lam =
      PaperLib.SimpleGraph.commonNeighborMultiplicity (simpleGraph E) X lam := by
  rw [PaperLib.SimpleGraph.commonNeighborMultiplicity_def]; unfold qDezaCommonNeighborCount; rfl
private lemma IsQDeza.erase_partition [Fintype (Vertex K W)] [DecidableEq (Vertex K W)]
    {E : Set (Submodule K W)} {k b a : ℕ} (hE : IsQDeza E k b a) (hab : a < b) (X : Vertex K W) :
    let f := fun c ↦ (Finset.univ.erase X).filter fun Y ↦
      ((simpleGraph E).commonNeighbors X Y).ncard = c
    Disjoint (f a) (f b) ∧ f a ∪ f b = Finset.univ.erase X := by
  refine ⟨Finset.disjoint_left.mpr fun Y h₁ h₂ ↦ by
    have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega, ?_⟩
  ext Y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
    and_true]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun h ↦ (hE.commonNeighbors_eq h.symm).imp (And.intro h) (And.intro h)⟩
end

section
variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
private lemma qBinom_one_mul_sub_one_int (q n : ℕ) (hq : 1 ≤ q) :
    ((qBinom q n 1 : ℕ) : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ n - 1 := by
  simpa [Nat.cast_sub hq, Nat.cast_sub (Nat.one_le_pow n q hq)] using
    congrArg (Nat.cast : ℕ → ℤ) (qBinom_one_right_mul_sub_one q n)
private lemma qBinom_succ_sub_one_int (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ((qBinom q n 1 - 1 : ℕ) : ℤ) * ((q : ℤ) - 1) = (q : ℤ) * ((q : ℤ) ^ (n - 1) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [qBinom_succ_one_sub_one q m, Nat.cast_mul, mul_assoc,
    qBinom_one_mul_sub_one_int q m (by omega), Nat.succ_sub_one]

/-- Equation `\eqref{eq:Deza1}`: in a $q$-Deza graph with $a < b$, the counts of vertices
$Y \ne X$ sharing $a$ and $b$ common neighbors with $X$ sum to $[v]_q - 1$. -/
theorem IsQDeza.qDezaCommonNeighborCount_add {E : Set (Submodule K W)}
    {k b a : ℕ} (hE : IsQDeza E k b a) (hab : a < b) (X : Vertex K W) :
    qDezaCommonNeighborCount E X a + qDezaCommonNeighborCount E X b =
      qBinom (Fintype.card K) (Module.finrank K W) 1 - 1 := by
  classical
  have : Finite W := Module.finite_of_finite K; have : Fintype (Vertex K W) := Fintype.ofFinite _
  obtain ⟨hdisj, hunion⟩ := hE.erase_partition hab X
  simp only [qDezaCommonNeighborCount_eq_commonNeighborMultiplicity,
    PaperLib.SimpleGraph.commonNeighborMultiplicity_eq_card_erase_filter]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ X),
    Finset.card_univ, card_vertex]

/-- **Repaired Theorem `\ref{th:dezastandardequation}` (integer form)**: for any $q$-Deza graph
with parameters $(v, k, b, a; q)$ and $\{\lambda_1, \lambda_2\} = \{a, b\}$, the multiplicity
`qDezaCommonNeighborCount E X lam₁` satisfies the two-path identity over $\mathbb{Z}$. -/
theorem IsQDeza.qDezaCommonNeighborCount_eq_mul {E : Set (Submodule K W)}
    {k b a : ℕ} (hE : IsQDeza E k b a) (hab : a < b) (X : Vertex K W) {lam₁ lam₂ : ℕ}
    (hpair : (lam₁ = b ∧ lam₂ = a) ∨ (lam₁ = a ∧ lam₂ = b)) :
    ((lam₁ : ℤ) - lam₂) * ((Fintype.card K : ℤ) - 1) ^ 2 *
        (qDezaCommonNeighborCount E X lam₁ : ℤ) =
      (Fintype.card K : ℤ) *
        ((((Fintype.card K : ℤ) ^ (k + 1) - 2 * Fintype.card K + 1) *
          ((Fintype.card K : ℤ) ^ k - 1)) -
        (lam₂ : ℤ) * ((Fintype.card K : ℤ) ^ (Module.finrank K W - 1) - 1) *
          ((Fintype.card K : ℤ) - 1)) := by
  classical
  have : Finite W := Module.finite_of_finite K; have : Fintype (Vertex K W) := Fintype.ofFinite _
  set q := Fintype.card K; set v := Module.finrank K W; have hq : 2 ≤ q := Fintype.one_lt_card
  have hv : 1 ≤ v := by_contra fun hv0 ↦
    absurd X.2 (by have := (Submodule.finrank_le X.1).trans (by omega : v ≤ 0); omega)
  have htwo : a * qDezaCommonNeighborCount E X a + b * qDezaCommonNeighborCount E X b =
      (qBinom q (k + 1) 1 - 1) * (qBinom q (k + 1) 1 - 2) := by
    obtain ⟨hdisj, hunion⟩ := hE.erase_partition hab X
    have hsum (c : ℕ) : ∑ Y ∈ (Finset.univ.erase X).filter (fun Y : Vertex K W ↦
        ((simpleGraph E).commonNeighbors X Y).ncard = c),
          ((simpleGraph E).commonNeighbors X Y).ncard = c * qDezaCommonNeighborCount E X c := by
      rw [Finset.sum_congr rfl fun Y hY ↦ (Finset.mem_filter.mp hY).2, Finset.sum_const,
        smul_eq_mul, mul_comm, qDezaCommonNeighborCount_eq_commonNeighborMultiplicity,
        PaperLib.SimpleGraph.commonNeighborMultiplicity_eq_card_erase_filter]
    rw [← hsum a, ← hsum b, ← Finset.sum_union hdisj, hunion]; set d := qBinom q (k + 1) 1 - 1
    have htot : ∑ Y : Vertex K W, ((simpleGraph E).commonNeighbors X Y).ncard = d * d := by
      have hstep (Y : Vertex K W) : ((simpleGraph E).commonNeighbors X Y).ncard =
          ∑ Z ∈ (simpleGraph E).neighborFinset X, if (simpleGraph E).Adj Z Y then 1 else 0 := by
        rw [Set.ncard_eq_toFinset_card', Finset.sum_boole, Nat.cast_id]; congr 1; ext Z
        simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.adj_comm]
      have hdeg (Z : Vertex K W) : (Finset.univ.filter fun Y : Vertex K W ↦
          (simpleGraph E).Adj Z Y).card = d := by
        rw [show (Finset.univ.filter fun Y : Vertex K W ↦ (simpleGraph E).Adj Z Y) =
            (simpleGraph E).neighborFinset Z from by ext; simp [SimpleGraph.mem_neighborFinset],
          SimpleGraph.card_neighborFinset_eq_degree, hE.isRegular.isRegularOfDegree Z]
      simp_rw [hstep]; rw [Finset.sum_comm]
      simp only [Finset.sum_boole, Nat.cast_id, hdeg, Finset.sum_const, smul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree, hE.isRegular.isRegularOfDegree X]; rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ X),
      show ((simpleGraph E).commonNeighbors X X).ncard = d from by
        rw [show (simpleGraph E).commonNeighbors X X = (simpleGraph E).neighborSet X from by
          ext Z; simp [SimpleGraph.commonNeighbors], hE.isRegular.ncard_neighborSet_eq X]] at htot
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0, zero_add, zero_mul] at htot; rw [htot, hd0, zero_mul]
    · have : d + d * (d - 1) = d * d := by zify [hdpos]; ring
      rw [show qBinom q (k + 1) 1 - 2 = d - 1 by dsimp [d]; omega]; omega
  have hmul_q : ((lam₁ : ℤ) - lam₂) * (qDezaCommonNeighborCount E X lam₁ : ℤ) =
      ((qBinom q (k + 1) 1 - 1 : ℕ) : ℤ) * ((qBinom q (k + 1) 1 - 2 : ℕ) : ℤ) -
        (lam₂ : ℤ) * ((qBinom q v 1 - 1 : ℕ) : ℤ) := by
    have hadd : (qDezaCommonNeighborCount E X a : ℤ) + qDezaCommonNeighborCount E X b =
        ((qBinom q v 1 - 1 : ℕ) : ℤ) := by exact_mod_cast hE.qDezaCommonNeighborCount_add hab X
    have htwoz : (a : ℤ) * qDezaCommonNeighborCount E X a + b * qDezaCommonNeighborCount E X b =
        ((qBinom q (k + 1) 1 - 1 : ℕ) : ℤ) * ((qBinom q (k + 1) 1 - 2 : ℕ) : ℤ) :=
      by exact_mod_cast htwo
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← htwoz, ← hadd] <;> ring
  have hdeg : ((qBinom q (k + 1) 1 - 1 : ℕ) : ℤ) * ((qBinom q (k + 1) 1 - 2 : ℕ) : ℤ) *
      ((q : ℤ) - 1) ^ 2 = (q : ℤ) * (((q : ℤ) ^ (k + 1) - 2 * q + 1) * ((q : ℤ) ^ k - 1)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
    have hq2 := qBinom_one_ge_three hq (by omega : 2 ≤ k + 1)
    have h1 := qBinom_succ_sub_one_int q (k + 1) hq (by omega); rw [Nat.add_sub_cancel] at h1
    have hmul : ((qBinom q (k + 1) 1 - 2 : ℕ) : ℤ) * ((q : ℤ) - 1) =
        (q : ℤ) ^ (k + 1) - 2 * q + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat, sub_mul,
        qBinom_one_mul_sub_one_int q (k + 1) (by omega)]; ring
    rw [show ((qBinom q (k + 1) 1 - 1 : ℕ) : ℤ) * ((qBinom q (k + 1) 1 - 2 : ℕ) : ℤ) *
        ((q : ℤ) - 1) ^ 2 = (((qBinom q (k + 1) 1 - 1 : ℕ) : ℤ) * ((q : ℤ) - 1)) *
        (((qBinom q (k + 1) 1 - 2 : ℕ) : ℤ) * ((q : ℤ) - 1)) by ring, h1, hmul]; ring
  rw [mul_assoc ((lam₁ : ℤ) - lam₂), mul_comm (((q : ℤ) - 1) ^ 2), ← mul_assoc, hmul_q, sub_mul,
    hdeg, mul_assoc (lam₂ : ℤ), sq, ← mul_assoc _ ((q : ℤ) - 1),
    qBinom_succ_sub_one_int q v hq hv]; ring

private lemma deg_cast (q k : ℕ) (hq : 2 ≤ q) :
    ((q : ℤ) ^ (k + 1) - 2 * q + 1) * ((q : ℤ) ^ k - 1) =
      (((q ^ (k + 1) + 1 - 2 * q) * (q ^ k - 1) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  have hq2 : q ^ 2 ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2q : 2 * q ≤ q ^ (k + 1) + 1 := by nlinarith [hq, hq2, show q ^ 2 = q * q by ring]
  rw [Nat.cast_mul, Nat.cast_sub h2q, Nat.cast_sub (Nat.one_le_pow k q (by omega))]
  push_cast; ring

private lemma nat_div_sub {n d c A B : ℕ} (hd : 0 < d) (hc : 0 < c)
    (hz : (d : ℤ) * n = (c : ℤ) * (A - B)) : n = c * (A - B) / d := by
  have hle : B ≤ A := Int.ofNat_le.mp (sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (hz ▸ mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg n)) (by exact_mod_cast hc)))
  rw [show c * (A - B) = d * n from Nat.cast_injective (R := ℤ)
    (by rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul]; exact hz.symm),
    Nat.mul_div_cancel_left _ hd]

/-- **Repaired Theorem `\ref{th:dezastandardequation}` ($\mathbb{N}$ division form for $b$)**:
when $a < b$, `qDezaCommonNeighborCount E X b` equals the exact quotient in $\mathbb{N}$. -/
theorem IsQDeza.qDezaCommonNeighborCount_hi_eq {E : Set (Submodule K W)}
    {k b a : ℕ} (hE : IsQDeza E k b a) (hab : a < b) (X : Vertex K W) :
    qDezaCommonNeighborCount E X b =
      (Fintype.card K *
        ((Fintype.card K ^ (k + 1) + 1 - 2 * Fintype.card K) * (Fintype.card K ^ k - 1) -
          a * (Fintype.card K ^ (Module.finrank K W - 1) - 1) * (Fintype.card K - 1))) /
        ((b - a) * (Fintype.card K - 1) ^ 2) := by
  set q := Fintype.card K; set v := Module.finrank K W; have hq : 2 ≤ q := Fintype.one_lt_card
  refine nat_div_sub (Nat.mul_pos (Nat.sub_pos_of_lt hab) (pow_pos (by omega) 2)) (by omega) ?_
  rw [← deg_cast q k hq]
  simpa [Nat.cast_sub (Nat.one_le_pow (v - 1) q (by omega)), Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_sub hab.le] using hE.qDezaCommonNeighborCount_eq_mul hab X (Or.inl ⟨rfl, rfl⟩)

/-- **Repaired Theorem `\ref{th:dezastandardequation}` ($\mathbb{N}$ division form for $a$)**:
when $a < b$, `qDezaCommonNeighborCount E X a` equals the exact quotient in $\mathbb{N}$. -/
theorem IsQDeza.qDezaCommonNeighborCount_lo_eq {E : Set (Submodule K W)}
    {k b a : ℕ} (hE : IsQDeza E k b a) (hab : a < b) (X : Vertex K W) :
    qDezaCommonNeighborCount E X a =
      (Fintype.card K *
        (b * (Fintype.card K ^ (Module.finrank K W - 1) - 1) * (Fintype.card K - 1) -
          (Fintype.card K ^ (k + 1) + 1 - 2 * Fintype.card K) * (Fintype.card K ^ k - 1))) /
        ((b - a) * (Fintype.card K - 1) ^ 2) := by
  set q := Fintype.card K; set v := Module.finrank K W; have hq : 2 ≤ q := Fintype.one_lt_card
  have hz := hE.qDezaCommonNeighborCount_eq_mul hab X (Or.inr ⟨rfl, rfl⟩)
  refine nat_div_sub (Nat.mul_pos (Nat.sub_pos_of_lt hab) (pow_pos (by omega) 2)) (by omega) ?_
  rw [← deg_cast q k hq]
  simp only [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow (v - 1) q (by omega)),
    Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub hab.le, Nat.cast_pow, Nat.cast_one] at hz ⊢
  linarith only [hz]
end

/-- Vertex independence of `qDezaCommonNeighborCount E X lam` for `lam ∈ {a, b}` when `a < b`. -/
theorem IsQDeza.qDezaCommonNeighborCount_eq_of_vert {K W : Type*} [Field K] [Finite K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {E : Set (Submodule K W)} {k b a : ℕ}
    (hE : IsQDeza E k b a) (hab : a < b) (X Y : Vertex K W) {lam : ℕ}
    (hlam : lam = a ∨ lam = b) :
    qDezaCommonNeighborCount E X lam = qDezaCommonNeighborCount E Y lam := by
  have := Fintype.ofFinite K; rcases hlam with rfl | rfl
  · rw [hE.qDezaCommonNeighborCount_lo_eq hab X, hE.qDezaCommonNeighborCount_lo_eq hab Y]
  · rw [hE.qDezaCommonNeighborCount_hi_eq hab X, hE.qDezaCommonNeighborCount_hi_eq hab Y]

/-- **Erratum 1 counterexample (closed-neighborhood omission of `\setminus \{X, Y\}`)**:
on $\mathbb{F}_2^4$, `spreadCompleteUnion` of a $2$-spread is `(4, 1, 1, 0; 2)` $q$-Deza, yet
`{Y | |N_E(X) ∩ N_E(Y)| = 1}` has size `0` while the literal RHS evaluates to `2`. -/
theorem counterexample_dezastandardequation_closedNhd :
    ∃ (E : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) (X : Vertex (ZMod 2) (Fin 4 → ZMod 2)),
      IsQDeza E 1 1 0 ∧
        ({Y : Vertex (ZMod 2) (Fin 4 → ZMod 2) |
          (closedNhd E X ∩ closedNhd E Y).ncard = 1}).ncard = 0 ∧
        (2 * ((2 ^ (1 + 1) + 1 - 2 * 2) * (2 ^ 1 - 1) - 0 * (2 ^ (4 - 1) - 1) * (2 - 1))) /
          ((1 - 0) * (2 - 1) ^ 2) = 2 := by
  obtain ⟨S, hS⟩ := Projectivization.exists_isSpread_of_dvd (F := ZMod 2)
    (V := Fin 4 → ZMod 2) (by decide : 1 ≤ 2) (by rw [Module.finrank_fin_fun]; decide)
  let X : Vertex (ZMod 2) (Fin 4 → ZMod 2) :=
    lineVertex (ZMod 2) (by decide : (![(1 : ZMod 2), 0, 0, 0] : Fin 4 → ZMod 2) ≠ 0)
  have hsrg := isSRG_spreadCompleteUnion (by decide : 2 ≤ 2) hS
  rw [ZMod.card, qBinom_two_one_nat] at hsrg
  refine ⟨spreadCompleteUnion S, X, IsSRG.isQDeza hsrg, ?_, by decide⟩
  have hcl (Z : Vertex (ZMod 2) (Fin 4 → ZMod 2)) : ∃ U ∈ S,
      closedNhd (spreadCompleteUnion S) Z = {W | W.1 ≤ U} := by
    obtain ⟨U, ⟨hUS, hZU⟩, huniq⟩ := exists_unique_mem_spread_of_vertex hS Z
    exact ⟨U, hUS, Set.ext fun W ↦ by
      rw [mem_closedNhd_iff, adj_spreadCompleteUnion_iff, Set.mem_ofPred_eq]
      exact ⟨by rintro (rfl | ⟨_, U', hU'S, hZU', hWU'⟩) <;>
          [exact hZU; exact huniq U' ⟨hU'S, hZU'⟩ ▸ hWU'],
        fun hWU ↦ (eq_or_ne W Z).imp id fun hne ↦ ⟨hne.symm, U, hUS, hZU, hWU⟩⟩⟩
  rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]; intro Y hY
  obtain ⟨U₁, hU₁S, hcl₁⟩ := hcl X; obtain ⟨U₂, hU₂S, hcl₂⟩ := hcl Y
  rw [Set.mem_ofPred_eq, hcl₁, hcl₂] at hY; by_cases hU : U₁ = U₂
  · subst hU
    rw [Set.inter_self, ncard_vertex_le, hS.1.1 U₁ hU₁S, ZMod.card, qBinom_two_one_nat] at hY; omega
  · rw [show {W : Vertex (ZMod 2) (Fin 4 → ZMod 2) | W.1 ≤ U₁} ∩ {W | W.1 ≤ U₂} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun W h ↦
        vertex_ne_bot W (le_bot_iff.mp (hS.1.2 hU₁S hU₂S hU h.1 h.2)), Set.ncard_empty] at hY
    omega

/-- **Erratum 1 counterexample (omission of `Y ≠ X`)**: on $\mathbb{F}_2^2$, `completeGraph`
is `(2, 1, 2, 1; 2)` $q$-Deza with $1 < 2 \le [1+1]_2 - 1 < [2]_2$, yet including $Y = X$ yields
`1` whereas the literal RHS evaluates to `0`. -/
theorem counterexample_dezastandardequation_self :
    ∃ (E : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2))) (X : Vertex (ZMod 2) (Fin 2 → ZMod 2)),
      IsQDeza E 1 2 1 ∧
        ({Y : Vertex (ZMod 2) (Fin 2 → ZMod 2) |
          ((closedNhd E X ∩ closedNhd E Y) \ {X, Y}).ncard = 2}).ncard = 1 ∧
        (2 * ((2 ^ (1 + 1) + 1 - 2 * 2) * (2 ^ 1 - 1) - 1 * (2 ^ (2 - 1) - 1) * (2 - 1))) /
          ((2 - 1) * (2 - 1) ^ 2) = 0 := by
  have hsrg : IsSRG (completeGraph (ZMod 2) (Fin 2 → ZMod 2)) 1 1 0 := by
    simpa [ZMod.card, Module.finrank_fin_fun, qBinom_two_one_nat] using isSRG_completeGraph
      (K := ZMod 2) (W := Fin 2 → ZMod 2) (by rw [Module.finrank_fin_fun]; decide) 0
  have hcn_ne : ∀ ⦃U V : Vertex (ZMod 2) (Fin 2 → ZMod 2)⦄, U ≠ V →
      ((simpleGraph (completeGraph (ZMod 2) (Fin 2 → ZMod 2))).commonNeighbors U V).ncard = 1 :=
    fun U V hne ↦ hsrg.ncard_commonNeighbors_of_adj (adj_completeGraph_iff.mpr hne)
  let X : Vertex (ZMod 2) (Fin 2 → ZMod 2) :=
    lineVertex (ZMod 2) (by decide : (![(1 : ZMod 2), 0] : Fin 2 → ZMod 2) ≠ 0)
  refine ⟨completeGraph (ZMod 2) (Fin 2 → ZMod 2), X,
    ⟨hsrg.isRegular, by decide, fun _ _ hne ↦ Or.inl (hcn_ne hne)⟩, ?_, by decide⟩
  rw [show {Y : Vertex (ZMod 2) (Fin 2 → ZMod 2) |
      ((closedNhd (completeGraph (ZMod 2) (Fin 2 → ZMod 2)) X ∩
        closedNhd (completeGraph (ZMod 2) (Fin 2 → ZMod 2)) Y) \ {X, Y}).ncard = 2} = {X} from by
    ext Y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hc ↦ by_contra fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← commonNeighbors_simpleGraph_eq _ (Ne.symm h), hcn_ne (Ne.symm h)] at hc; omega
    · subst h; rw [Set.inter_self, Set.pair_eq_singleton, ← neighborSet_simpleGraph_eq,
        hsrg.isRegular.ncard_neighborSet_eq X, ZMod.card, qBinom_two_one_nat], Set.ncard_singleton]
end StandardEquation

section DezaBridge
/-- **Erratum 2 counterexample**: `emptyGraph` on $\mathbb{F}_2^3$ is `(3, 0, 1, 0; 2)` $q$-Deza,
yet no simple graph can be a classical Deza graph with parameters `([3]_2, [1]_2 - 1, 1, 0)`. -/
theorem counterexample_qDeza_to_deza :
    IsQDeza (emptyGraph (ZMod 2) (Fin 3 → ZMod 2)) 0 1 0 ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        ¬ PaperLib.SimpleGraph.IsDezaGraph G (qBinom 2 3 1) (qBinom 2 (0 + 1) 1 - 1) 1 0 := by
  refine ⟨⟨isRegular_emptyGraph, by decide, fun X Y _ ↦ ?_⟩, fun V _ G hG ↦ ?_⟩
  · rw [show (simpleGraph (emptyGraph (ZMod 2) (Fin 3 → ZMod 2))).commonNeighbors X Y = ∅ from by
      ext Z; simp [SimpleGraph.commonNeighbors, adj_emptyGraph_iff], Set.ncard_empty]
    exact Or.inl rfl
  · have hle := hG.le_degree; rw [qBinom_one_right, Finset.sum_range_one, pow_zero] at hle; omega

/-- **Repaired Theorem `\ref{th:q-Deza->Deza}`**: assuming $1 \le \dim_K W$, $a < b$, and
$b \le [k + 1]_q - 1$, $\Gamma(\mathcal{E})$ is a classical `SimpleGraph.IsDezaGraph` with
parameters $([v]_q, [k + 1]_q - 1, b, a)$. -/
theorem IsQDeza.isDezaGraph_simpleGraph {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {E : Set (Submodule K W)} {k b a : ℕ}
    (hE : IsQDeza E k b a) (hv : 1 ≤ Module.finrank K W) (hab : a < b)
    (hb : b ≤ qBinom (Fintype.card K) (k + 1) 1 - 1) [Fintype (Vertex K W)] :
    PaperLib.SimpleGraph.IsDezaGraph (simpleGraph E)
      (qBinom (Fintype.card K) (Module.finrank K W) 1)
      (qBinom (Fintype.card K) (k + 1) 1 - 1) b a where
  lt_param := hab; le_degree := hb
  degree_lt_card := by
    have hle := (qBinom_one_strictMono (Fintype.card_pos (α := K))).monotone
      (hE.isRegular.le_finrank hv)
    have hpos : 1 ≤ qBinom (Fintype.card K) (k + 1) 1 := Nat.qBinom_pos _ (by omega); omega
  card_verts := card_vertex; regular := fun X ↦ hE.isRegular.ncard_neighborSet_eq X
  commonNeighbors_eq := fun _ _ hne ↦ hE.commonNeighbors_eq hne
end DezaBridge

section ParamTrichotomy
/-- Common-neighbor trichotomy for any $k$-regular subspace graph over $\mathbb{F}_q$. -/
theorem isRegular_commonNeighbors_trichotomy {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (lam : ℕ) :
    (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ((simpleGraph E).commonNeighbors X Y).ncard = lam →
        Adj E X Y) ∨
      (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ((simpleGraph E).commonNeighbors X Y).ncard = lam →
        ¬ Adj E X Y) ∨ (lam = 1 ∧ Fintype.card K = 2) := by
  by_cases h1 : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y →
      ((simpleGraph E).commonNeighbors X Y).ncard = lam → Adj E X Y; · exact Or.inl h1
  by_cases h2 : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y →
      ((simpleGraph E).commonNeighbors X Y).ncard = lam → ¬ Adj E X Y; · exact Or.inr (Or.inl h2)
  right; right; push Not at h1 h2
  obtain ⟨X₁, Y₁, hne₁, hcn₁, hnadj₁⟩ := h1; obtain ⟨X₂, Y₂, -, hcn₂, hadj₂⟩ := h2
  set q := Fintype.card K; have hq : 2 ≤ q := Fintype.one_lt_card
  set b := Module.finrank K ↥(hreg.nhdSubspace X₁ ⊓ hreg.nhdSubspace Y₁)
  set a := Module.finrank K ↥(hreg.nhdSubspace X₂ ⊓ hreg.nhdSubspace Y₂)
  have hb_eq : qBinom q b 1 = lam :=
    hcn₁ ▸ (hreg.ncard_commonNeighbors_of_not_adj hne₁ hnadj₁).symm
  have ha_eq : qBinom q a 1 = lam + 2 :=
    hcn₂ ▸ (hreg.ncard_commonNeighbors_add_two_of_adj hadj₂).symm
  have hba : b < a := by_contra fun hle ↦ by
    have := (qBinom_one_strictMono (by omega : 1 ≤ q)).monotone (Nat.le_of_not_lt hle); omega
  obtain ⟨d, hdpos, had⟩ : ∃ d, 1 ≤ d ∧ a = b + d := ⟨a - b, by omega, by omega⟩
  rw [had] at ha_eq
  have hfac : q ^ b * (q ^ d - 1) = 2 * (q - 1) := Nat.cast_injective (R := ℤ) (by
    have hpow_z : ((q : ℤ) ^ (b + d) - 1) - 2 * ((q : ℤ) - 1) = (q : ℤ) ^ b - 1 := by
      rw [← qBinom_one_mul_sub_one_int q (b + d) (by omega),
        ← qBinom_one_mul_sub_one_int q b (by omega), ha_eq, hb_eq, Nat.cast_add]; ring
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow d q (by omega)), Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rw [mul_sub, mul_one, ← pow_add]; linarith)
  have hqb : q ^ b * qBinom q d 1 = 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1)
    (by rw [mul_assoc, qBinom_one_right_mul_sub_one, hfac])
  have hd1 : d = 1 := by_contra fun hdne ↦ by
    have := qBinom_one_ge_three hq (by omega : 2 ≤ d); have := Nat.one_le_pow b q (by omega)
    nlinarith only [hqb, this, ‹3 ≤ qBinom q d 1›]
  rw [hd1, qBinom_one_right, Finset.sum_range_one, pow_zero, mul_one] at hqb
  have hb1 : b = 1 := by_contra fun hbne ↦ by
    rcases (by omega : b = 0 ∨ 2 ≤ b) with hb0 | hb2
    · norm_num [hb0] at hqb
    · have := (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) hb2); omega
  rw [hb1, pow_one] at hqb
  exact ⟨by rw [← hb_eq, hb1, hqb, qBinom_one_right, Finset.sum_range_one, pow_zero], hqb⟩

/-- **Lemma `\ref{lem:dezanumbers}`**: for a $q$-Deza graph with parameters $(v, k, b, a; q)$ and
$\lambda \in \{a, b\}$, either every distinct pair with $\lambda$ common neighbors is adjacent, or
every such pair is non-adjacent, or $\lambda = 1$ and $q = 2$. -/
theorem IsQDeza.param_trichotomy {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {E : Set (Submodule K W)} {k b a : ℕ} (hE : IsQDeza E k b a)
    {lam : ℕ} (hlam : lam = a ∨ lam = b) :
    (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ((simpleGraph E).commonNeighbors X Y).ncard = lam →
        Adj E X Y) ∨
      (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ((simpleGraph E).commonNeighbors X Y).ncard = lam →
        ¬ Adj E X Y) ∨ (lam = 1 ∧ Fintype.card K = 2) := by
  rcases hlam with rfl | rfl <;> exact isRegular_commonNeighbors_trichotomy hE.isRegular _
end ParamTrichotomy

section Classification
private lemma qBinom_two_right (c : ℕ) : qBinom 2 c 1 = 2 ^ c - 1 := by
  simpa using qBinom_one_right_mul_sub_one 2 c

private lemma pow_two_int_add {a b c : ℕ} (h : a = b + c) :
    (2 : ℤ) ^ a = (2 : ℤ) ^ c * (2 : ℤ) ^ b := by subst h; rw [add_comm, pow_add]

private lemma pow_two_int_two_add {a b c : ℕ} (h : a = 2 * b + c) :
    (2 : ℤ) ^ a = (2 : ℤ) ^ c * ((2 : ℤ) ^ b) ^ 2 := by
  subst h; rw [add_comm, pow_add, mul_comm 2 b, pow_mul]

private lemma pow_two_sub_one_dvd_cases {k d : ℕ} (hd : 1 ≤ d)
    (hdvd : (2 ^ d - 1) ∣ (2 ^ k - 1) * (2 ^ (k - 2) - 1)) : d ∣ k ∨ d ∣ k - 2 := by
  by_contra hnot; push Not at hnot; set t := Nat.gcd k d; set u := Nat.gcd (k - 2) d
  have hhalf {x : ℕ} (hxd : x ∣ d) (hx : x ≠ d) : 2 * x ≤ d := by
    obtain ⟨q, rfl⟩ := hxd; rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | _ <;>
      [omega; exact absurd (mul_one x).symm hx; nlinarith]
  have htu : t + u ≤ d := by
    have := hhalf (Nat.gcd_dvd_right k d) fun h ↦ hnot.1 (h ▸ Nat.gcd_dvd_left k d)
    have := hhalf (Nat.gcd_dvd_right (k - 2) d) fun h ↦ hnot.2 (h ▸ Nat.gcd_dvd_left (k - 2) d)
    omega
  have hdvd_tu : (2 ^ d - 1) ∣ (2 ^ t - 1) * (2 ^ u - 1) := by
    set D := 2 ^ d - 1; set A := 2 ^ k - 1; set B := 2 ^ (k - 2) - 1; set g := Nat.gcd A D
    have hg : 0 < g :=
      Nat.gcd_pos_of_pos_right A (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega)))
    have h1 : D / g ∣ (A / g) * B := Nat.dvd_of_mul_dvd_mul_left hg (by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right A D), ← mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_left A D)]; exact hdvd)
    have hs : D ∣ g * Nat.gcd B D := calc D = g * (D / g) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right A D)).symm
      _ ∣ g * Nat.gcd B D := mul_dvd_mul_left g (Nat.dvd_gcd
          ((Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left h1)
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right A D)))
    simpa [g, A, B, D, Nat.pow_sub_one_gcd_pow_sub_one] using hs
  have ht1 := Nat.gcd_pos_of_pos_right k hd; have hu1 := Nat.gcd_pos_of_pos_right (k - 2) hd
  have hle : (2 : ℤ) ^ d - 1 ≤ ((2 : ℤ) ^ t - 1) * ((2 : ℤ) ^ u - 1) := by
    have h1 := Int.ofNat_le.mpr (Nat.le_of_dvd (Nat.mul_pos
      (Nat.sub_pos_of_lt (Nat.one_lt_two_pow ht1.ne'))
      (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hu1.ne'))) hdvd_tu)
    rwa [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow d 2 (by decide)),
      Nat.cast_sub (Nat.one_le_pow t 2 (by decide)),
      Nat.cast_sub (Nat.one_le_pow u 2 (by decide))] at h1
  have hp1 : (2 : ℤ) ≤ 2 ^ t :=
    by exact_mod_cast (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) ht1)
  have hp2 : (2 : ℤ) ≤ 2 ^ u :=
    by exact_mod_cast (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hu1)
  have hpowz : (2 : ℤ) ^ t * 2 ^ u ≤ 2 ^ d :=
    by exact_mod_cast (pow_add 2 t u ▸ Nat.pow_le_pow_right (by decide) htu)
  nlinarith only [hle, hpowz, hp1, hp2]

section ClassHelpers
section
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
private lemma isSRG_of_no_adj {E : Set (Submodule K W)} {k : ℕ} (hreg : IsRegular E k)
    (hno : ∀ ⦃X Y : Vertex K W⦄, ¬ Adj E X Y) : IsSRG E k 0 0 :=
  isSRG_iff.mpr ⟨hreg, fun _ _ h ↦ (hno h).elim, fun X Y _ _ ↦ by
    rw [show (simpleGraph E).commonNeighbors X Y = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ hZ ↦ hno (simpleGraph_adj.mp hZ.1),
      Set.ncard_empty]⟩
end

private lemma isSRG_of_all_adj {K W : Type*} [Field K] [Finite K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {E : Set (Submodule K W)} {k : ℕ} (hreg : IsRegular E k)
    (hall : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → Adj E X Y) : ∃ lam mu, IsSRG E k lam mu := by
  have := Fintype.ofFinite K
  have htop (X : Vertex K W) : hreg.nhdSubspace X = ⊤ := (hreg.nhdSubspace_unique fun Z ↦ by
    rw [mem_closedNhd_iff]
    exact ⟨fun _ ↦ le_top, fun _ ↦ (eq_or_ne Z X).imp id fun h ↦ hall h.symm⟩).symm
  exact ⟨qBinom (Fintype.card K) (Module.finrank K W) 1 - 2, 0,
    isSRG_iff.mpr ⟨hreg, fun X Y hadj ↦ by
      rw [hreg.ncard_commonNeighbors_of_adj hadj, htop X, htop Y, inf_idem, finrank_top],
      fun _ _ hne hnadj ↦ (hnadj (hall hne)).elim⟩⟩

variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
private lemma card_two_qDeza_identity {E : Set (Submodule K W)} {k b a : ℕ} (hE : IsQDeza E k b a)
    (hab : a < b) (hq : Fintype.card K = 2) (hk : 1 ≤ k) (hv : 2 ≤ Module.finrank K W)
    (X : Vertex K W) {lam₁ lam₂ : ℕ} (hpair : (lam₁ = b ∧ lam₂ = a) ∨ (lam₁ = a ∧ lam₂ = b))
    (hlam₂ : lam₂ = 1) : ((lam₁ : ℤ) - 1) * (qDezaCommonNeighborCount E X lam₁ : ℤ) =
      4 * (((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k - 1) - 1) -
        ((2 : ℤ) ^ (Module.finrank K W - 2) - 1)) := by
  have hz := hE.qDezaCommonNeighborCount_eq_mul hab X hpair; rw [hq, hlam₂] at hz
  simp only [Nat.cast_one, Nat.cast_ofNat] at hz
  rw [show ((lam₁ : ℤ) - 1) * (qDezaCommonNeighborCount E X lam₁ : ℤ) =
      ((lam₁ : ℤ) - 1) * (2 - 1) ^ 2 * (qDezaCommonNeighborCount E X lam₁ : ℤ) by ring, hz,
    pow_two_int_add (by omega : k = (k - 1) + 1),
    pow_two_int_add (by omega : k + 1 = (k - 1) + 2),
    pow_two_int_add (by omega : Module.finrank K W - 1 = (Module.finrank K W - 2) + 1)]; ring

private lemma card_two_qDeza_finrank_eq {E : Set (Submodule K W)} {k b : ℕ} (hE : IsQDeza E k b 1)
    (hb : 1 < b) (hq : Fintype.card K = 2) (hk2 : 2 ≤ k) (X₁ X₀ Y₀ : Vertex K W) (hne₀ : X₀ ≠ Y₀)
    (hnadj₀ : ¬ Adj E X₀ Y₀) (hcn₀ : ((simpleGraph E).commonNeighbors X₀ Y₀).ncard = 1) :
    Module.finrank K W = 2 * k + 1 ∧ ((b : ℤ) - 1) * (qDezaCommonNeighborCount E X₁ b : ℤ) =
        8 * ((2 : ℤ) ^ k - 1) * ((2 : ℤ) ^ (k - 2) - 1) := by
  have hreg := hE.isRegular
  have hinf : Module.finrank K ↥(hreg.nhdSubspace X₀ ⊓ hreg.nhdSubspace Y₀) = 1 :=
    qBinom_one_injective (by decide : 1 ≤ 2) (by
      dsimp only; rw [← hq, ← hreg.ncard_commonNeighbors_of_not_adj hne₀ hnadj₀, hcn₀]; simp)
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (hreg.nhdSubspace X₀) (hreg.nhdSubspace Y₀)
  have hle := Submodule.finrank_le (hreg.nhdSubspace X₀ ⊔ hreg.nhdSubspace Y₀)
  rw [hreg.finrank_nhdSubspace X₀, hreg.finrank_nhdSubspace Y₀, hinf] at hsup
  have hid := card_two_qDeza_identity hE hb hq (by omega) (by omega) X₁ (Or.inl ⟨rfl, rfl⟩) rfl
  have hnn : 0 ≤ ((b : ℤ) - 1) * (qDezaCommonNeighborCount E X₁ b : ℤ) :=
    mul_nonneg (by omega) (Int.natCast_nonneg _)
  have h4 : (2 : ℤ) ≤ 2 ^ (k - 1) :=
    by exact_mod_cast (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt : 2 ^ (Module.finrank K W - 2) < 2 ^ (2 * k) := by
    exact_mod_cast show (2 : ℤ) ^ (Module.finrank K W - 2) < (2 : ℤ) ^ (2 * k) by
      have hle' : (2 : ℤ) ^ (Module.finrank K W - 2) - 1 ≤
          ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k - 1) - 1) := by linarith only [hid, hnn]
      rw [pow_two_int_add (by omega : k + 1 = (k - 1) + 2)] at hle'
      rw [pow_two_int_two_add (by omega : 2 * k = 2 * (k - 1) + 2)]; norm_num at hle' ⊢
      nlinarith only [hle', h4]
  have hv_eq : Module.finrank K W = 2 * k + 1 :=
    by have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt; omega
  refine ⟨hv_eq, ?_⟩
  rw [hv_eq, pow_two_int_add (by omega : k - 1 = (k - 2) + 1),
    pow_two_int_add (by omega : k + 1 = (k - 2) + 3),
    pow_two_int_two_add (by omega : 2 * k + 1 - 2 = 2 * (k - 2) + 3)] at hid
  rw [hid, pow_two_int_add (by omega : k = (k - 2) + 2)]; norm_num; ring

private lemma mul_count_eq_of_b_sub {n b c m k : ℕ} (hm : m ≤ 3)
    (hb : (b : ℤ) - 1 = (2 : ℤ) ^ m * ((2 : ℤ) ^ (c - m) - 1))
    (hid : ((b : ℤ) - 1) * n = 8 * ((2 : ℤ) ^ k - 1) * ((2 : ℤ) ^ (k - 2) - 1)) :
    (2 ^ (c - m) - 1) * n = 2 ^ (3 - m) * (2 ^ k - 1) * (2 ^ (k - 2) - 1) := by
  rw [hb, show (8 : ℤ) = 2 ^ m * 2 ^ (3 - m) by
    rw [← pow_add, show m + (3 - m) = 3 by omega]; norm_num] at hid
  exact Nat.cast_injective (R := ℤ) (by
    zify [Nat.one_le_pow (c - m) 2 (by decide), Nat.one_le_pow k 2 (by decide),
      Nat.one_le_pow (k - 2) 2 (by decide)]
    simpa [mul_assoc] using mul_left_cancel₀ (by positivity : (2 : ℤ) ^ m ≠ 0)
      (by rw [← mul_assoc, hid]; ring))

private lemma classification_adj_b_absurd {E : Set (Submodule K W)} {k b : ℕ}
    (hE : IsQDeza E k b 1) (hb : 1 < b) (hq : Fintype.card K = 2) (hk2 : 2 ≤ k)
    (hsrg : ¬ ∃ lam mu, IsSRG E k lam mu)
    (hb_adj : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ((simpleGraph E).commonNeighbors X Y).ncard = b →
      Adj E X Y)
    (hex_b : ∃ X Y : Vertex K W, X ≠ Y ∧ ((simpleGraph E).commonNeighbors X Y).ncard = b) :
    False := by
  have hreg := hE.isRegular; have : Finite W := Module.finite_of_finite K
  have hnadj1 : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ Adj E X Y →
      ((simpleGraph E).commonNeighbors X Y).ncard = 1 := fun X Y hne hn ↦
    (hE.commonNeighbors_eq hne).resolve_right fun h ↦ hn (hb_adj hne h)
  obtain ⟨X₀, Y₀, hne₀, hn₀⟩ : ∃ X Y : Vertex K W, X ≠ Y ∧ ¬ Adj E X Y := by_contra fun h ↦ by
    push Not at h; exact hsrg (isSRG_of_all_adj hreg fun _ _ hne ↦ h _ _ hne)
  obtain ⟨X₁, Y₁, hne₁, hcn₁⟩ := hex_b; have hadj₁ := hb_adj hne₁ hcn₁
  set c := Module.finrank K ↥(hreg.nhdSubspace X₁ ⊓ hreg.nhdSubspace Y₁)
  have hck : c ≤ k + 1 := by
    have hm := Submodule.finrank_mono
      (inf_le_left : hreg.nhdSubspace X₁ ⊓ hreg.nhdSubspace Y₁ ≤ hreg.nhdSubspace X₁)
    rwa [hreg.finrank_nhdSubspace X₁] at hm
  have hb_pow : b + 2 = 2 ^ c - 1 := by
    have hqb := hreg.ncard_commonNeighbors_add_two_of_adj hadj₁
    rwa [hcn₁, hq, qBinom_two_right] at hqb
  have hc3 : 3 ≤ c := by_contra fun hlt ↦ by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with h | h | h <;> rw [h] at hb_pow <;> omega
  obtain ⟨-, hid⟩ := card_two_qDeza_finrank_eq hE hb hq hk2 X₁ X₀ Y₀ hne₀ hn₀ (hnadj1 hne₀ hn₀)
  have hb_sub : (b : ℤ) - 1 = (2 : ℤ) ^ 2 * ((2 : ℤ) ^ (c - 2) - 1) := by
    have hcp := pow_two_int_add (by omega : c = (c - 2) + 2)
    zify [Nat.one_le_pow c 2 (by decide)] at hb_pow; norm_num at hcp ⊢; linarith
  have hnb_nat := mul_count_eq_of_b_sub (by omega) hb_sub hid
  simp only [Nat.reduceSub, pow_one] at hnb_nat
  have hnb_le (X : Vertex K W) : qDezaCommonNeighborCount E X b ≤ 2 * (2 ^ k - 1) := by
    have hle := Set.ncard_le_ncard (show {Y : Vertex K W |
        Y ≠ X ∧ ((simpleGraph E).commonNeighbors X Y).ncard = b} ⊆ (simpleGraph E).neighborSet X
      from fun Y ⟨hne, hcn⟩ ↦ simpleGraph_adj.mpr (hb_adj hne.symm hcn)) (Set.toFinite _)
    rwa [hreg.ncard_neighborSet_eq_mul, hq, qBinom_two_right,
      ← qDezaCommonNeighborCount_def] at hle
  have hle_c : k ≤ c := by
    have h2k : 4 ≤ 2 ^ k := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk2)
    have hle_mul := hnb_nat ▸ Nat.mul_le_mul_left (2 ^ (c - 2) - 1) (hnb_le X₁)
    have hle_eq : (2 ^ (k - 2) - 1) * (2 * (2 ^ k - 1)) ≤ (2 ^ (c - 2) - 1) * (2 * (2 ^ k - 1)) :=
      (show (2 ^ (k - 2) - 1) * (2 * (2 ^ k - 1)) = 2 * (2 ^ k - 1) * (2 ^ (k - 2) - 1)
        by ring).trans_le hle_mul
    have hsub := Nat.le_of_mul_le_mul_right hle_eq (by omega)
    have := Nat.one_le_pow (c - 2) 2 (by decide); have := Nat.one_le_pow (k - 2) 2 (by decide)
    have :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ (k - 2) ≤ 2 ^ (c - 2))
    omega
  rcases (show c = k ∨ c = k + 1 by omega) with hc_eq | hc_eq
  · rw [hc_eq] at hnb_nat hc3
    have hnb_eq (X : Vertex K W) : qDezaCommonNeighborCount E X b = 2 * (2 ^ k - 1) := by
      rw [hE.qDezaCommonNeighborCount_eq_of_vert hb X X₁ (Or.inr rfl)]
      exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt
        (one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by omega : k - 2 ≠ 0))) (by rw [hnb_nat]; ring)
    refine hsrg ⟨b, 1, isSRG_iff.mpr ⟨hreg, fun X Y hadj ↦ ?_, fun X Y hne hn ↦ hnadj1 hne hn⟩⟩
    have heq := Set.eq_of_subset_of_ncard_le (show {Z : Vertex K W |
        Z ≠ X ∧ ((simpleGraph E).commonNeighbors X Z).ncard = b} ⊆ (simpleGraph E).neighborSet X
      from fun Z ⟨hne, hcn⟩ ↦ simpleGraph_adj.mpr (hb_adj hne.symm hcn)) (by
      rw [← qDezaCommonNeighborCount_def, hnb_eq X, hreg.ncard_neighborSet_eq_mul, hq,
        qBinom_two_right]) (Set.toFinite _)
    have hmem : Y ∈ (simpleGraph E).neighborSet X := simpleGraph_adj.mpr hadj
    rw [← heq] at hmem; exact hmem.2
  · rw [hc_eq, show k + 1 - 2 = k - 1 by omega] at hnb_nat
    rcases eq_or_ne k 2 with rfl | hkne2
    · simp only [Nat.sub_self, pow_zero, mul_zero] at hnb_nat
      have : 0 < qDezaCommonNeighborCount E X₁ b := by
        rw [qDezaCommonNeighborCount_def, Set.ncard_pos (Set.toFinite _)]
        exact ⟨Y₁, hne₁.symm, hcn₁⟩
      rcases Nat.mul_eq_zero.mp hnb_nat with h | h <;> [norm_num at h; omega]
    · have hk3 : 3 ≤ k := by omega
      have hrem_z : ((2 : ℤ) ^ (k - 1) - 1) * ((2 : ℤ) ^ k - 3) =
          2 * ((2 : ℤ) ^ k - 1) * ((2 : ℤ) ^ (k - 2) - 1) + 1 := by
        rw [pow_two_int_add (by omega : k = (k - 2) + 2),
          pow_two_int_add (by omega : k - 1 = (k - 2) + 1)]; norm_num; ring
      have hnb_z : ((2 : ℤ) ^ (k - 1) - 1) * (qDezaCommonNeighborCount E X₁ b : ℤ) =
          2 * ((2 : ℤ) ^ k - 1) * ((2 : ℤ) ^ (k - 2) - 1) := by
        zify [Nat.one_le_pow (k - 1) 2 (by decide), Nat.one_le_pow k 2 (by decide),
          Nat.one_le_pow (k - 2) 2 (by decide)] at hnb_nat; exact hnb_nat
      have h4 : (4 : ℤ) ≤ 2 ^ (k - 1) := by
        exact_mod_cast (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have := Int.le_of_dvd zero_lt_one
        ((dvd_add_right ⟨_, hnb_z.symm⟩).mp (hrem_z ▸ dvd_mul_right _ _))
      linarith only [h4, this]

private lemma classification_nadj_b_case {E : Set (Submodule K W)} {k b : ℕ}
    (hE : IsQDeza E k b 1) (hb : 1 < b) (hq : Fintype.card K = 2) (hk2 : 2 ≤ k)
    (hsrg : ¬ ∃ lam mu, IsSRG E k lam mu)
    (hb_nadj : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ((simpleGraph E).commonNeighbors X Y).ncard = b →
      ¬ Adj E X Y)
    (hex_b : ∃ X Y : Vertex K W, X ≠ Y ∧ ((simpleGraph E).commonNeighbors X Y).ncard = b) :
    Even k ∧ Module.finrank K W = 2 * k + 1 ∧ Fintype.card K = 2 ∧
      (∃ c : ℕ, 2 ≤ c ∧ c ≤ k - 1 ∧ ((c - 1) ∣ k ∨ (c - 1) ∣ (k - 2)) ∧
        b = 2 ^ c - 1 ∧ 1 = 1) ∧
      (∀ ⦃X Y : Vertex K W⦄, Adj E X Y → ((simpleGraph E).commonNeighbors X Y).ncard = 1) := by
  have hreg := hE.isRegular; have : Finite W := Module.finite_of_finite K
  have hadj1 : ∀ ⦃X Y : Vertex K W⦄, Adj E X Y →
      ((simpleGraph E).commonNeighbors X Y).ncard = 1 := fun X Y hadj ↦
    (hE.commonNeighbors_eq hadj.ne).resolve_right fun h ↦ hb_nadj hadj.ne h hadj
  obtain ⟨X₀, Y₀, hne₀, hn₀, hcn₀⟩ : ∃ X Y : Vertex K W, X ≠ Y ∧ ¬ Adj E X Y ∧
      ((simpleGraph E).commonNeighbors X Y).ncard = 1 := by_contra fun hno ↦ by
    push Not at hno
    exact hsrg ⟨1, b, isSRG_iff.mpr ⟨hreg, fun _ _ h ↦ hadj1 h, fun X Y hne hn ↦
      (hE.commonNeighbors_eq hne).resolve_left fun h ↦ hno X Y hne hn h⟩⟩
  obtain ⟨X₁, Y₁, hne₁, hcn₁⟩ := hex_b
  have hn₁ : ¬ Adj E X₁ Y₁ := fun hadj ↦ by have := hadj1 hadj; omega
  set c := Module.finrank K ↥(hreg.nhdSubspace X₁ ⊓ hreg.nhdSubspace Y₁)
  have hb_pow : b = 2 ^ c - 1 := by
    have hqb := hreg.ncard_commonNeighbors_of_not_adj hne₁ hn₁
    rwa [hcn₁, hq, qBinom_two_right] at hqb
  have hc2 : 2 ≤ c := by_contra fun hlt ↦ by
    rcases (by omega : c = 0 ∨ c = 1) with hc0 | hc1 <;>
      [rw [hc0] at hb_pow; rw [hc1] at hb_pow] <;> omega
  have hck : c ≤ k := by_contra fun hlt ↦ by
    have hle := Submodule.finrank_mono
      (inf_le_left : hreg.nhdSubspace X₁ ⊓ hreg.nhdSubspace Y₁ ≤ hreg.nhdSubspace X₁)
    rw [hreg.finrank_nhdSubspace X₁] at hle
    have hsub := Submodule.eq_of_le_of_finrank_eq inf_le_left
      (by rw [hreg.finrank_nhdSubspace X₁]; exact show c = k + 1 by omega)
    exact hn₁ (hreg.adj_iff_ne_and_le_nhdSubspace.mpr ⟨hne₁,
      hreg.le_nhdSubspace_comm.mp ((hreg.le_nhdSubspace_self X₁).trans (hsub ▸ inf_le_right))⟩)
  obtain ⟨hv_eq, hid⟩ := card_two_qDeza_finrank_eq hE hb hq hk2 X₁ X₀ Y₀ hne₀ hn₀ hcn₀
  have heven_k : Even k := by
    have hev := hreg.even_finrank_mul_of_card_two hq
    rw [hv_eq, Nat.even_mul] at hev; exact hev.resolve_left fun ⟨m, hm⟩ ↦ by omega
  have hb_sub : (b : ℤ) - 1 = (2 : ℤ) ^ 1 * ((2 : ℤ) ^ (c - 1) - 1) := by
    have hcp := pow_two_int_add (by omega : c = (c - 1) + 1)
    zify [Nat.one_le_pow c 2 (by decide)] at hb_pow; norm_num at hcp ⊢; linarith
  have hnb_nat := mul_count_eq_of_b_sub (by omega) hb_sub hid
  simp only [Nat.reduceSub] at hnb_nat
  have hk_ne2 : k ≠ 2 := fun hk_two ↦ by
    rw [hk_two] at hnb_nat; simp only [Nat.sub_self, pow_zero, mul_zero] at hnb_nat
    have := Nat.one_lt_two_pow (by omega : c - 1 ≠ 0)
    have : 0 < qDezaCommonNeighborCount E X₁ b := by
      rw [qDezaCommonNeighborCount_def, Set.ncard_pos (Set.toFinite _)]
      exact ⟨Y₁, hne₁.symm, hcn₁⟩
    rcases Nat.mul_eq_zero.mp hnb_nat with h | h <;> omega
  have hk4 : 4 ≤ k := by obtain ⟨m, hm⟩ := heven_k; omega
  have hcop : Nat.Coprime 4 (2 ^ (c - 1) - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c - 1 ≠ 0)
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [hm]; exact (show (4 : ℕ) = 2 ^ 2 by decide) ▸
      (Nat.coprime_two_left.mpr (by rw [pow_succ', Nat.odd_iff]; omega)).pow_left 2
  have hdvd_c : (c - 1) ∣ k ∨ (c - 1) ∣ (k - 2) :=
    pow_two_sub_one_dvd_cases (by omega : 1 ≤ c - 1) (hcop.symm.dvd_of_dvd_mul_left
      ⟨_, by rw [← mul_assoc]; simpa [show (2 : ℕ) ^ 2 = 4 by decide] using hnb_nat.symm⟩)
  have hc_lt_k : c ≤ k - 1 := by_contra fun hc_not ↦ by
    rw [show c = k by omega] at hdvd_c; rcases hdvd_c with h | h
    · have h1 := (Nat.dvd_add_right (dvd_refl (k - 1))).mp (by rwa [show k - 1 + 1 = k by omega])
      exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  exact ⟨heven_k, hv_eq, hq, ⟨c, hc2, hc_lt_k, hdvd_c, hb_pow, rfl⟩, hadj1⟩
end ClassHelpers

/-- **Theorem `\ref{th:dezaclassification}`**: every $q$-Deza graph $\mathcal{E}$ with parameters
$(v, k, b, a; q)$ on a space $W$ of dimension $v \ge 1$ satisfies one of:
1. $\mathcal{E}$ is strongly regular,
2. $q = 2$, $k$ is even, $v = 2k + 1$, $a = 1$, $b = 2^c - 1$ for some $2 \le c \le k - 1$ with
   $(c - 1) \mid k$ or $(c - 1) \mid (k - 2)$, and adjacent pairs have $1$ common neighbor, or
3. $q = 2$, $vk$ is even, $b = 1$, $a = 0$, $v \ge 2k + 2$, $k \ge 2$, and adjacent pairs have
   $1$ common neighbor. -/
theorem IsQDeza.classification {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (hv : 1 ≤ Module.finrank K W) {E : Set (Submodule K W)}
    {k b a : ℕ} (hE : IsQDeza E k b a) :
    (∃ lam mu, IsSRG E k lam mu) ∨
      (Even k ∧ Module.finrank K W = 2 * k + 1 ∧ Fintype.card K = 2 ∧
        (∃ c : ℕ, 2 ≤ c ∧ c ≤ k - 1 ∧ ((c - 1) ∣ k ∨ (c - 1) ∣ (k - 2)) ∧
          b = 2 ^ c - 1 ∧ a = 1) ∧
        (∀ ⦃X Y : Vertex K W⦄, Adj E X Y → ((simpleGraph E).commonNeighbors X Y).ncard = 1)) ∨
      (Even (Module.finrank K W * k) ∧ b = 1 ∧ a = 0 ∧ Fintype.card K = 2 ∧
        2 * k + 2 ≤ Module.finrank K W ∧ 2 ≤ k ∧
        (∀ ⦃X Y : Vertex K W⦄, Adj E X Y → ((simpleGraph E).commonNeighbors X Y).ncard = 1)) := by
  by_cases hsrg : ∃ lam mu, IsSRG E k lam mu; · exact Or.inl hsrg
  have hreg := hE.isRegular
  have hab : a < b := by_contra fun hle ↦ by
    have heq : a = b := le_antisymm hE.le (Nat.le_of_not_lt hle)
    exact hsrg ⟨a, a, isSRG_iff.mpr ⟨hreg,
      fun _ _ h ↦ (hE.commonNeighbors_eq h.ne).elim id (fun c ↦ heq ▸ c),
      fun _ _ h _ ↦ (hE.commonNeighbors_eq h).elim id (fun c ↦ heq ▸ c)⟩⟩
  have hk2 : 2 ≤ k := by_contra fun hklt ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine hsrg ⟨0, 0, isSRG_of_no_adj hreg fun X Y hadj ↦ hadj.ne (Subtype.ext ?_)⟩
      exact (Submodule.eq_of_le_of_finrank_eq (hreg.le_nhdSubspace_self X)
        (X.2.trans (hreg.finrank_nhdSubspace X).symm)).trans (Submodule.eq_of_le_of_finrank_eq
        (hreg.adj_iff_ne_and_le_nhdSubspace.mp hadj).2 (Y.2.trans
        (hreg.finrank_nhdSubspace X).symm)).symm
    · have hnhd (X Y : Vertex K W) (hYX : Y.1 ≤ hreg.nhdSubspace X) :
          hreg.nhdSubspace X = hreg.nhdSubspace Y := by
        by_cases hXY : X = Y; · rw [hXY]
        exact (Submodule.eq_of_le_of_finrank_eq (sup_le (hreg.le_nhdSubspace_self X) hYX)
          ((finrank_sup_vertex hXY).trans (hreg.finrank_nhdSubspace X).symm)).symm.trans
          (Submodule.eq_of_le_of_finrank_eq (sup_le (hreg.le_nhdSubspace_comm.mp hYX)
            (hreg.le_nhdSubspace_self Y)) ((finrank_sup_vertex hXY).trans
            (hreg.finrank_nhdSubspace Y).symm))
      refine hsrg ⟨Fintype.card K - 1, 0,
        isSRG_iff.mpr ⟨hreg, fun X Y hadj ↦ ?_, fun X Y hne hnadj ↦ ?_⟩⟩
      · rw [hreg.ncard_commonNeighbors_of_adj hadj,
          hnhd X Y (hreg.adj_iff_ne_and_le_nhdSubspace.mp hadj).2, inf_idem,
          hreg.finrank_nhdSubspace Y, qBinom_two_one_nat]; omega
      · have hbot : hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y = ⊥ := by_contra fun hne_bot ↦ by
          obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          have hXY := (hnhd X (lineVertex K hz0) (coe_lineVertex (K := K) hz0 ▸
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz.1))).trans
            (hnhd Y (lineVertex K hz0) (coe_lineVertex (K := K) hz0 ▸
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz.2))).symm
          exact hnadj
            (hreg.adj_iff_ne_and_le_nhdSubspace.mpr ⟨hne, hXY ▸ hreg.le_nhdSubspace_self Y⟩)
        rw [hreg.ncard_commonNeighbors_of_not_adj hne hnadj, hbot, finrank_bot,
          qBinom_zero_left_succ]
  have hex : ∀ p q : ℕ, (∀ ⦃X Y : Vertex K W⦄, X ≠ Y →
      ((simpleGraph E).commonNeighbors X Y).ncard = p ∨
        ((simpleGraph E).commonNeighbors X Y).ncard = q) →
      ∃ X Y : Vertex K W, X ≠ Y ∧ ((simpleGraph E).commonNeighbors X Y).ncard = q :=
    fun p q hpq ↦ by_contra fun hno ↦ by
      push Not at hno; exact hsrg ⟨p, p, isSRG_iff.mpr ⟨hreg,
        fun X Y h ↦ (hpq h.ne).resolve_right (hno X Y h.ne),
        fun X Y h _ ↦ (hpq h).resolve_right (hno X Y h)⟩⟩
  have hex_b := hex a b fun _ _ h ↦ hE.commonNeighbors_eq h
  have hex_a := hex b a fun _ _ h ↦ (hE.commonNeighbors_eq h).symm
  rcases hE.param_trichotomy (Or.inr rfl) with hb_adj | hb_nadj | ⟨hb1, hq⟩
  · rcases hE.param_trichotomy (Or.inl rfl) with ha_adj | ha_nadj | ⟨ha1, hq⟩
    · exact (hsrg (isSRG_of_all_adj hreg fun _ _ hne ↦
        (hE.commonNeighbors_eq hne).elim (ha_adj hne) (hb_adj hne))).elim
    · exact (hsrg ⟨b, a, isSRG_iff.mpr ⟨hreg,
        fun _ _ h ↦ (hE.commonNeighbors_eq h.ne).resolve_left fun c ↦ ha_nadj h.ne c h,
        fun _ _ h hn ↦ (hE.commonNeighbors_eq h).resolve_right fun c ↦ hn (hb_adj h c)⟩⟩).elim
    · exact (classification_adj_b_absurd (ha1 ▸ hE) (ha1 ▸ hab) hq hk2 hsrg hb_adj hex_b).elim
  · rcases hE.param_trichotomy (Or.inl rfl) with ha_adj | ha_nadj | ⟨ha1, hq⟩
    · exact (hsrg ⟨a, b, isSRG_iff.mpr ⟨hreg,
        fun _ _ h ↦ (hE.commonNeighbors_eq h.ne).resolve_right fun c ↦ hb_nadj h.ne c h,
        fun _ _ h hn ↦ (hE.commonNeighbors_eq h).resolve_left fun c ↦ hn (ha_adj h c)⟩⟩).elim
    · exact (hsrg ⟨0, 0, isSRG_of_no_adj hreg fun X Y h ↦
        (hE.commonNeighbors_eq h.ne).elim (fun hc ↦ ha_nadj h.ne hc h)
          (fun hc ↦ hb_nadj h.ne hc h)⟩).elim
    · obtain ⟨hk, hv_eq, hq', ⟨c, hc2, hc_lt, hdvd, hbp, _⟩, hadj1⟩ :=
        classification_nadj_b_case (ha1 ▸ hE) (ha1 ▸ hab) hq hk2 hsrg hb_nadj hex_b
      exact Or.inr (Or.inl ⟨hk, hv_eq, hq', ⟨c, hc2, hc_lt, hdvd, hbp, ha1⟩, hadj1⟩)
  · have ha0 : a = 0 := by omega
    have hadj_cn1 : ∀ ⦃X Y : Vertex K W⦄, Adj E X Y →
        ((simpleGraph E).commonNeighbors X Y).ncard = 1 := fun X Y hadj ↦ by
      have := qBinom_one_ge_three (Fintype.one_lt_card (α := K))
        (hreg.two_le_finrank_nhdSubspace_inf_of_adj hadj)
      have hcn := hreg.ncard_commonNeighbors_add_two_of_adj hadj
      rcases hE.commonNeighbors_eq hadj.ne with h | h <;> [omega; exact h.trans hb1]
    obtain ⟨X₂, Y₂, hne₂, hcn₂⟩ := hex_a; have hle_v := hreg.le_finrank hv
    have hid := card_two_qDeza_identity (ha0 ▸ hb1 ▸ hE) (ha0 ▸ hb1 ▸ hab) hq (by omega)
      (by omega) X₂ (Or.inr ⟨rfl, rfl⟩) rfl
    simp only [Nat.cast_zero, zero_sub, neg_one_mul] at hid
    have : Finite W := Module.finite_of_finite K
    have hpos_n : 0 < qDezaCommonNeighborCount E X₂ a := by
      rw [qDezaCommonNeighborCount_def, Set.ncard_pos (Set.toFinite _)]
      exact ⟨Y₂, hne₂.symm, hcn₂⟩
    rw [ha0] at hpos_n
    have hgt : ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k - 1) - 1) <
        (2 : ℤ) ^ (Module.finrank K W - 2) - 1 := by linarith only [hid, hpos_n]
    have h2 : (2 : ℤ) ≤ 2 ^ (k - 1) :=
      by exact_mod_cast (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt : 2 ^ (2 * k - 1) < 2 ^ (Module.finrank K W - 2) := by
      exact_mod_cast show (2 : ℤ) ^ (2 * k - 1) < 2 ^ (Module.finrank K W - 2) by
        rw [pow_two_int_add (by omega : k + 1 = (k - 1) + 2)] at hgt
        rw [pow_two_int_two_add (by omega : 2 * k - 1 = 2 * (k - 1) + 1)]
        norm_num at hgt ⊢; nlinarith only [hgt, h2]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    exact Or.inr (Or.inr ⟨hreg.even_finrank_mul_of_card_two hq, hb1, ha0, hq, by omega, hk2,
      hadj_cn1⟩)
end Classification

section SpreadExtension
section SpreadHelpers
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
private def comapVertex (U : Submodule K W) {X : Vertex K W} (hXU : X.1 ≤ U) : Vertex K U :=
  ⟨X.1.comap U.subtype, (Submodule.comapSubtypeEquivOfLe hXU).finrank_eq.trans X.2⟩
private lemma map_comapVertex (U : Submodule K W) {X : Vertex K W} (hXU : X.1 ≤ U) :
    (comapVertex U hXU).1.map U.subtype = X.1 := by
  rw [comapVertex, Submodule.map_comap_subtype, inf_eq_right.mpr hXU]
private lemma comapVertex_ne (U : Submodule K W) {X Y : Vertex K W} (hXU : X.1 ≤ U)
    (hYU : Y.1 ≤ U) (hne : X ≠ Y) : comapVertex U hXU ≠ comapVertex U hYU := fun h ↦
  hne (Subtype.ext (by rw [← map_comapVertex U hXU, ← map_comapVertex U hYU, h]))
private lemma mem_spreadUnion_of_le {n : ℕ} {S : Set (Submodule K W)}
    {F : ∀ U : Submodule K W, Set (Submodule K U)} (hS : Projectivization.IsSpread n S)
    {U : Submodule K W} (hUS : U ∈ S) {X Y : Vertex K W} (hXU : X.1 ≤ U)
    (hadj : Adj (spreadUnion S F) X Y) : Y.1 ≤ U := by
  obtain ⟨U', hU'S, e', -, hmap⟩ := mem_spreadUnion_iff.mp hadj.sup_mem
  have hUeq := (exists_unique_mem_spread_of_vertex hS X).unique
    ⟨hU'S, le_sup_left.trans (hmap.symm ▸ Submodule.map_subtype_le U' e')⟩ ⟨hUS, hXU⟩
  exact hUeq ▸ le_sup_right.trans (hmap.symm ▸ Submodule.map_subtype_le U' e')
private lemma adj_spreadUnion_iff_of_le {n : ℕ} {S : Set (Submodule K W)}
    {F : ∀ U : Submodule K W, Set (Submodule K U)} (hS : Projectivization.IsSpread n S)
    {U : Submodule K W} (hUS : U ∈ S) {X Y : Vertex K W} (hXU : X.1 ≤ U) (hYU : Y.1 ≤ U) :
    Adj (spreadUnion S F) X Y ↔ Adj (F U) (comapVertex U hXU) (comapVertex U hYU) := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ adj_iff.mpr ⟨fun heq ↦ h.ne (Subtype.ext (congrArg
    (fun Z : Vertex K W ↦ Z.1.comap U.subtype) heq)), mem_spreadUnion_iff.mpr ⟨U, hUS, _,
    h.sup_mem, by rw [Submodule.map_sup, map_comapVertex, map_comapVertex]⟩⟩⟩
  obtain ⟨U', hU'S, e', he'F, hmap⟩ := mem_spreadUnion_iff.mp hadj.sup_mem
  have hUeq := (exists_unique_mem_spread_of_vertex hS X).unique
    ⟨hU'S, le_sup_left.trans (hmap.symm ▸ Submodule.map_subtype_le U' e')⟩ ⟨hUS, hXU⟩; subst U'
  have hcom := congrArg (Submodule.comap U.subtype) (by
    rw [Submodule.map_sup, map_comapVertex, map_comapVertex, hmap] :
      ((comapVertex U hXU).1 ⊔ (comapVertex U hYU).1).map U.subtype = e'.map U.subtype)
  simp only [Submodule.comap_map_eq_of_injective U.injective_subtype] at hcom
  exact adj_iff.mpr ⟨comapVertex_ne U hXU hYU hadj.ne, hcom ▸ he'F⟩
end SpreadHelpers

private lemma commonNeighbors_spreadUnion_ncard {K W : Type*} [Field K] [Finite K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n k : ℕ} {S : Set (Submodule K W)}
    {F : ∀ U : Submodule K W, Set (Submodule K U)} (hS : Projectivization.IsSpread n S)
    (hF : ∀ U ∈ S, IsRegular (F U) k) {U : Submodule K W} (hUS : U ∈ S) {X Y : Vertex K W}
    (hXU : X.1 ≤ U) (hYU : Y.1 ≤ U) (hXY : X ≠ Y) :
    ((simpleGraph (spreadUnion S F)).commonNeighbors X Y).ncard =
      ((simpleGraph (F U)).commonNeighbors (comapVertex U hXU) (comapVertex U hYU)).ncard := by
  have := Fintype.ofFinite K; have hreg := isRegular_spreadUnion hS hF
  have hinf : Module.finrank K ↥(hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y) =
      Module.finrank K ↥((hF U hUS).nhdSubspace (comapVertex U hXU) ⊓
        (hF U hUS).nhdSubspace (comapVertex U hYU)) := by
    rw [nhdSubspace_spreadUnion hS hF hUS hXU, nhdSubspace_spreadUnion hS hF hUS hYU,
      ← Submodule.map_inf _ U.injective_subtype]
    exact (Submodule.equivMapOfInjective U.subtype U.injective_subtype _).symm.finrank_eq
  by_cases hadj : Adj (spreadUnion S F) X Y
  · rw [hreg.ncard_commonNeighbors_of_adj hadj, (hF U hUS).ncard_commonNeighbors_of_adj
      ((adj_spreadUnion_iff_of_le hS hUS hXU hYU).mp hadj), hinf]
  · rw [hreg.ncard_commonNeighbors_of_not_adj hXY hadj,
      (hF U hUS).ncard_commonNeighbors_of_not_adj (comapVertex_ne U hXU hYU hXY)
        (fun h ↦ hadj ((adj_spreadUnion_iff_of_le hS hUS hXU hYU).mpr h)), hinf]

/-- **Proposition `\ref{prop:extendthroughspread}`**: given a $q$-Deza graph $\mathcal{E}$ with
parameters $(v, k, 1, 0; q)$ on $W$ ($v \ge 1$) and an ambient space $W'$ of dimension $v t$
($t \ge 2$), embedding copies of $\mathcal{E}$ on a $v$-spread of $W'$ yields a disconnected
$q$-Deza graph $\mathcal{E}'$ on $W'$ with parameters $(v t, k, 1, 0; q)$, which is also
non-strongly regular whenever $\mathcal{E}$ is non-strongly regular. -/
theorem exists_isQDeza_mul_of_isQDeza {K W W' : Type*} [Field K] [Finite K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] [AddCommGroup W'] [Module K W']
    [FiniteDimensional K W'] {E : Set (Submodule K W)} {k : ℕ}
    (hE : IsQDeza E k 1 0) (hv : 1 ≤ Module.finrank K W) {t : ℕ} (ht : 2 ≤ t)
    (hW' : Module.finrank K W' = Module.finrank K W * t) :
    ∃ E' : Set (Submodule K W'),
      IsQDeza E' k 1 0 ∧ ¬ IsConnected E' ∧
        ((∀ lam mu, ¬ IsSRG E k lam mu) → ∀ lam mu, ¬ IsSRG E' k lam mu) := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨S, hS⟩ := Projectivization.exists_isSpread_of_dvd hv ⟨t, hW'⟩
  let eU : ∀ U : Submodule K W', U ∈ S → (W ≃ₗ[K] U) :=
    fun U hU ↦ LinearEquiv.ofFinrankEq W U (hS.1.1 U hU).symm
  let F : ∀ U : Submodule K W', Set (Submodule K U) := fun U ↦
    if hU : U ∈ S then (Submodule.map (eU U hU).toLinearMap) '' E else ∅
  have hF_deza (U : Submodule K W') (hU : U ∈ S) : IsQDeza (F U) k 1 0 := by
    dsimp [F]; rw [dite_eq_left hU]; exact hE.map (eU U hU) rfl
  have hF_reg : ∀ U ∈ S, IsRegular (F U) k := fun U hU ↦ (hF_deza U hU).isRegular
  let E' := spreadUnion S F; have hreg' : IsRegular E' k := isRegular_spreadUnion hS hF_reg
  refine ⟨E', ⟨hreg', by decide, fun X Y hne ↦ ?_⟩,
    not_isConnected_spreadUnion F hS (by rw [hW']; nlinarith only [hv, ht]), ?_⟩
  · obtain ⟨U₁, ⟨hU₁S, hXU₁⟩, -⟩ := exists_unique_mem_spread_of_vertex hS X
    obtain ⟨U₂, ⟨hU₂S, hYU₂⟩, -⟩ := exists_unique_mem_spread_of_vertex hS Y
    by_cases hU : U₁ = U₂
    · subst U₁; rw [commonNeighbors_spreadUnion_ncard hS hF_reg hU₁S hXU₁ hYU₂ hne]
      exact (hF_deza U₂ hU₁S).commonNeighbors_eq (comapVertex_ne U₂ hXU₁ hYU₂ hne)
    · have hnadj : ¬ Adj E' X Y := fun hadj ↦ hU ((exists_unique_mem_spread_of_vertex hS Y).unique
        ⟨hU₁S, mem_spreadUnion_of_le hS hU₁S hXU₁ hadj⟩ ⟨hU₂S, hYU₂⟩)
      have hbot : hreg'.nhdSubspace X ⊓ hreg'.nhdSubspace Y = ⊥ := by
        rw [nhdSubspace_spreadUnion hS hF_reg hU₁S hXU₁,
          nhdSubspace_spreadUnion hS hF_reg hU₂S hYU₂]
        exact (hS.1.2 hU₁S hU₂S hU).mono (Submodule.map_subtype_le _ _)
          (Submodule.map_subtype_le _ _) |>.eq_bot
      rw [hreg'.ncard_commonNeighbors_of_not_adj hne hnadj, hbot, finrank_bot,
        qBinom_zero_left_succ]; exact Or.inl rfl
  · intro hnot lam mu hsrg'
    have : Nontrivial W' :=
      Module.nontrivial_of_finrank_pos (by rw [hW']; nlinarith only [hv, ht])
    obtain ⟨w, hw0⟩ := exists_ne (0 : W'); obtain ⟨U, hUS, _⟩ := hS.2 w hw0
    have hpe : ProjEquiv E (F U) :=
      projEquiv_iff.mpr ⟨eU U hUS, by dsimp [F]; rw [dite_eq_left hUS]⟩
    let liftV : Vertex K U → Vertex K W' := fun Z ↦ ⟨Z.1.map U.subtype,
      (Submodule.equivMapOfInjective U.subtype U.injective_subtype _).symm.finrank_eq.trans Z.2⟩
    have hle (Z : Vertex K U) : (liftV Z).1 ≤ U := Submodule.map_subtype_le U Z.1
    have hcom (Z : Vertex K U) : comapVertex U (hle Z) = Z :=
      Subtype.ext (Submodule.comap_map_eq_of_injective U.injective_subtype Z.1)
    have hne' {X_U Y_U : Vertex K U} (h : X_U ≠ Y_U) : liftV X_U ≠ liftV Y_U := fun heq ↦ by
      have h1 := congrArg (fun Z : Vertex K W' ↦ Z.1.comap U.subtype) heq
      simp only [liftV, Submodule.comap_map_eq_of_injective U.injective_subtype] at h1
      exact h (Subtype.ext h1)
    have hcn {X_U Y_U : Vertex K U} (h : X_U ≠ Y_U) :
        ((simpleGraph (F U)).commonNeighbors X_U Y_U).ncard =
          ((simpleGraph E').commonNeighbors (liftV X_U) (liftV Y_U)).ncard := by
      have h' := commonNeighbors_spreadUnion_ncard hS hF_reg hUS (hle X_U) (hle Y_U) (hne' h)
      rw [hcom, hcom] at h'; exact h'.symm
    refine hnot lam mu (hpe.isSRG_iff.mpr (isSRG_iff.mpr ⟨hF_reg U hUS, fun X_U Y_U hadjU ↦ ?_,
      fun X_U Y_U hneU hnadjU ↦ ?_⟩))
    · rw [hcn hadjU.ne, hsrg'.ncard_commonNeighbors_of_adj
        ((adj_spreadUnion_iff_of_le hS hUS (hle X_U) (hle Y_U)).mpr (by rwa [hcom, hcom]))]
    · have hnadj' : ¬ Adj E' (liftV X_U) (liftV Y_U) := fun hadj' ↦ hnadjU (by
        have h1 := (adj_spreadUnion_iff_of_le hS hUS (hle X_U) (hle Y_U)).mp hadj'
        rwa [hcom, hcom] at h1)
      rw [hcn hneU, hsrg'.ncard_commonNeighbors_of_not_adj (hne' hneU) hnadj']
end SpreadExtension

end Papers.arxiv_2405_13230
