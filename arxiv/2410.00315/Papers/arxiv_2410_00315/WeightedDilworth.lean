module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ghrist, Julian Gould, Miguel Lopez,
   "Lattice-Valued Bottleneck Duality", arXiv:2410.00315, https://arxiv.org/abs/2410.00315.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.RingOfSets
public import PaperLib.Order.PartialOrder.SeriesParallel.Recognition
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_00315.BottleneckDuality

import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Lattice-Weighted Bottleneck Dilworth's Theorem

Formalization of Section 4.1 of *Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315` by Robert
Ghrist, Julian Gould, and Miguel Lopez), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.maxChainsFinset`, `Papers.arxiv_2410_00315.maxAntichainsFinset`,
  `Papers.arxiv_2410_00315.maxChainMinWeight`, `Papers.arxiv_2410_00315.minAntichainMaxWeight`:
  maximal chains, maximal antichains, and the two sides of weighted bottleneck Dilworth duality.
* `Papers.arxiv_2410_00315.IsMaxChainTransversal`,
  `Papers.arxiv_2410_00315.minChainTransversalsFinset`,
  `Papers.arxiv_2410_00315.minTransversalMaxWeight`:
  maximal-chain transversals ("necessary sets") and their minimax weight `⋀_{B ∈ 𝒯} ⋁_{x ∈ B} c(x)`.
* `Papers.arxiv_2410_00315.counterexample_weighted_dilworth_nPoset_bool`,
  `Papers.arxiv_2410_00315.counterexample_weighted_dilworth_nPoset_real`:
  counterexamples on `Order.NPoset` refuting unconditional antichain bottleneck duality.
* `Papers.arxiv_2410_00315.DilworthVert`, `Papers.arxiv_2410_00315.dilworthDigraph`,
  `Papers.arxiv_2410_00315.dilworthFlowNetwork`, `Papers.arxiv_2410_00315.dilworthCap`,
  `Papers.arxiv_2410_00315.dilworth_paths_bottleneck_eq_maxChainMinWeight`,
  `Papers.arxiv_2410_00315.weighted_dilworth_transversal_duality`,
  `Papers.arxiv_2410_00315.nPoset_correspondence2_not_antichain`:
  the auxiliary Hasse flow network, path-chain correspondence, unconditional transversal duality
  via `lattice_bottleneck_duality`, and the `Order.NPoset` cut-antichain counterexample.
* `Papers.arxiv_2410_00315.lattice_weighted_dilworth_of_isNFree`,
  `Papers.arxiv_2410_00315.lattice_weighted_dilworth_of_isSeriesParallel`,
  `Papers.arxiv_2410_00315.lattice_weighted_dilworth_bool_iff_isNFree`,
  `Papers.arxiv_2410_00315.lattice_weighted_dilworth_forall_iff_isNFree`:
  lattice-weighted bottleneck Dilworth's theorem and its exact `IsNFree` characterization.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315`):
* Section 4.1: `maxChainsFinset`, `maxAntichainsFinset`,
  `maxChainMinWeight`, `minAntichainMaxWeight`, `DilworthVert`, `dilworthDigraph`,
  `dilworthFlowNetwork`, `dilworthCap`, `isMaxChain_pathNodeSet`, `exists_stPath_pathNodeSet_eq`,
  `dilworth_paths_bottleneck_eq_maxChainMinWeight`, `weighted_dilworth_transversal_duality`,
  `lattice_weighted_dilworth_of_isNFree`, `lattice_weighted_dilworth_of_isSeriesParallel`,
  `lattice_weighted_dilworth_bool_iff_isNFree`, `lattice_weighted_dilworth_forall_iff_isNFree`,
  `counterexample_weighted_dilworth_nPoset_bool`, `counterexample_weighted_dilworth_nPoset_real`,
  and `nPoset_correspondence2_not_antichain`.

## Formalization Notes

* `\label{thm:LVD}` (`main.tex:505-515`) states `\label{eq:LVD}` for arbitrary finite posets `X`,
  relying on a claimed bijection between maximal antichains and minimal $E_X$-cuts in
  Correspondence 2 (`main.tex:545-554`). `counterexample_weighted_dilworth_nPoset_bool` and
  `counterexample_weighted_dilworth_nPoset_real` refute unconditional `\label{eq:LVD}` on
  `Order.NPoset`, and `nPoset_correspondence2_not_antichain` exhibits the failure of
  Correspondence 2. `weighted_dilworth_transversal_duality` gives the unconditional repair via
  minimal maximal-chain transversals, while `lattice_weighted_dilworth_of_isNFree` and
  `lattice_weighted_dilworth_forall_iff_isNFree` establish that `Order.IsNFree X` (equivalently
  `Order.IsSeriesParallel X`) is the exact necessary and sufficient condition for `\label{eq:LVD}`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_00315

open PaperLib PaperLib.Order Order Relation Set TauCeti

/-! ### 1. Maximal Chains, Maximal Antichains, and Chain Transversals -/

section PosetExtremals

/-- The finset `𝒳` of all inclusion-maximal chains (as finsets) of a finite poset `X`. -/
noncomputable def maxChainsFinset (X : Type*) [PartialOrder X] [Finite X] : Finset (Finset X) := by
  classical let _ := Fintype.ofFinite X
  exact (Set.toFinite {κ : Finset X | IsMaxChain (· ≤ ·) (κ : Set X)}).toFinset

lemma maxChainsFinset_def (X : Type*) [PartialOrder X] [Finite X] :
    maxChainsFinset X = (by
      classical let _ := Fintype.ofFinite X
      exact (Set.toFinite {κ : Finset X | IsMaxChain (· ≤ ·) (κ : Set X)}).toFinset) := by rfl

@[simp] theorem mem_maxChainsFinset_iff {X : Type*} [PartialOrder X] [Finite X] {κ : Finset X} :
    κ ∈ maxChainsFinset X ↔ IsMaxChain (· ≤ ·) (κ : Set X) := by
  classical dsimp [maxChainsFinset]; exact Set.Finite.mem_toFinset _

/-- Every finite poset has at least one maximal chain (possibly `∅` if `X` is empty). -/
theorem maxChainsFinset_nonempty (X : Type*) [PartialOrder X] [Finite X] :
    (maxChainsFinset X).Nonempty := by
  obtain ⟨c, hc, -⟩ := (IsChain.empty (r := (· ≤ · : X → X → Prop))).exists_maxChain
  exact ⟨(Set.toFinite c).toFinset, mem_maxChainsFinset_iff.mpr (by simpa using hc)⟩

/-- Every maximal chain of a nonempty finite poset is nonempty. -/
theorem nonempty_of_mem_maxChainsFinset {X : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    {κ : Finset X} (hκ : κ ∈ maxChainsFinset X) : κ.Nonempty :=
  Finset.coe_nonempty.mp ((mem_maxChainsFinset_iff.mp hκ).nonempty_iff.mp inferInstance)

/-- The finset `𝒜` of all inclusion-maximal antichains (as finsets) of a finite poset `X`. -/
noncomputable def maxAntichainsFinset (X : Type*) [PartialOrder X] [Finite X] :
    Finset (Finset X) := by
  classical let _ := Fintype.ofFinite X
  exact (Set.toFinite {A : Finset X | IsMaxAntichain (· ≤ ·) (A : Set X)}).toFinset

lemma maxAntichainsFinset_def (X : Type*) [PartialOrder X] [Finite X] :
    maxAntichainsFinset X = (by
      classical let _ := Fintype.ofFinite X
      exact (Set.toFinite {A : Finset X | IsMaxAntichain (· ≤ ·) (A : Set X)}).toFinset) := by rfl

@[simp] theorem mem_maxAntichainsFinset_iff {X : Type*} [PartialOrder X] [Finite X] {A : Finset X} :
    A ∈ maxAntichainsFinset X ↔ IsMaxAntichain (· ≤ ·) (A : Set X) := by
  classical dsimp [maxAntichainsFinset]; exact Set.Finite.mem_toFinset _

/-- Every finite poset has at least one maximal antichain (possibly `∅` if `X` is empty). -/
theorem maxAntichainsFinset_nonempty (X : Type*) [PartialOrder X] [Finite X] :
    (maxAntichainsFinset X).Nonempty := by
  obtain ⟨A, -, hA⟩ :=
    (IsAntichain.empty (r := (· ≤ · : X → X → Prop))).exists_subset_isMaxAntichain
  exact ⟨(Set.toFinite A).toFinset, mem_maxAntichainsFinset_iff.mpr (by simpa using hA)⟩

/-- Every maximal antichain of a nonempty finite poset is nonempty. -/
theorem nonempty_of_mem_maxAntichainsFinset {X : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    {A : Finset X} (hA : A ∈ maxAntichainsFinset X) : A.Nonempty :=
  Finset.coe_nonempty.mp ((mem_maxAntichainsFinset_iff.mp hA).nonempty_iff.mp inferInstance)

/-- The max-chain min-weight `⋁_{κ ∈ 𝒳} ⋀_{x ∈ κ} c(x)` over all maximal chains of `X`. -/
noncomputable def maxChainMinWeight {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [Lattice L] (c : X → L) : L :=
  (maxChainsFinset X).attach.sup' (maxChainsFinset_nonempty X).attach fun κ ↦
    κ.1.inf' (nonempty_of_mem_maxChainsFinset κ.2) c

lemma maxChainMinWeight_def {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X] [Lattice L]
    (c : X → L) : maxChainMinWeight c =
      (maxChainsFinset X).attach.sup' (maxChainsFinset_nonempty X).attach fun κ ↦
        κ.1.inf' (nonempty_of_mem_maxChainsFinset κ.2) c := by rfl

@[simp] theorem maxChainMinWeight_le_iff {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [Lattice L] {c : X → L} {z : L} :
    maxChainMinWeight c ≤ z ↔ ∀ (κ : Finset X) (hκ : κ ∈ maxChainsFinset X),
      κ.inf' (nonempty_of_mem_maxChainsFinset hκ) c ≤ z := by
  rw [maxChainMinWeight_def, Finset.sup'_le_iff]
  exact ⟨fun h κ hκ ↦ h ⟨κ, hκ⟩ (Finset.mem_attach _ _), fun h κ _ ↦ h κ.1 κ.2⟩

/-- Every maximal chain's bottleneck weight is bounded above by `maxChainMinWeight c`. -/
theorem le_maxChainMinWeight {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X] [Lattice L]
    (c : X → L) {κ : Finset X} (hκ : κ ∈ maxChainsFinset X) :
    κ.inf' (nonempty_of_mem_maxChainsFinset hκ) c ≤ maxChainMinWeight c :=
  Finset.le_sup' (f := fun κ' : {κ' // κ' ∈ maxChainsFinset X} ↦
    κ'.1.inf' (nonempty_of_mem_maxChainsFinset κ'.2) c) (Finset.mem_attach _ ⟨κ, hκ⟩)

/-- The min-antichain max-weight `⋀_{A ∈ 𝒜} ⋁_{x ∈ A} c(x)` over all maximal antichains of `X`. -/
noncomputable def minAntichainMaxWeight {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [Lattice L] (c : X → L) : L :=
  (maxAntichainsFinset X).attach.inf' (maxAntichainsFinset_nonempty X).attach fun A ↦
    A.1.sup' (nonempty_of_mem_maxAntichainsFinset A.2) c

lemma minAntichainMaxWeight_def {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X] [Lattice L]
    (c : X → L) : minAntichainMaxWeight c =
      (maxAntichainsFinset X).attach.inf' (maxAntichainsFinset_nonempty X).attach fun A ↦
        A.1.sup' (nonempty_of_mem_maxAntichainsFinset A.2) c := by rfl

@[simp] theorem le_minAntichainMaxWeight_iff {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [Lattice L] {c : X → L} {z : L} :
    z ≤ minAntichainMaxWeight c ↔ ∀ (A : Finset X) (hA : A ∈ maxAntichainsFinset X),
      z ≤ A.sup' (nonempty_of_mem_maxAntichainsFinset hA) c := by
  rw [minAntichainMaxWeight_def, Finset.le_inf'_iff]
  exact ⟨fun h A hA ↦ h ⟨A, hA⟩ (Finset.mem_attach _ _), fun h A _ ↦ h A.1 A.2⟩

/-- `minAntichainMaxWeight c` is bounded above by the join over any maximal antichain `A`. -/
theorem minAntichainMaxWeight_le {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X] [Lattice L]
    (c : X → L) {A : Finset X} (hA : A ∈ maxAntichainsFinset X) :
    minAntichainMaxWeight c ≤ A.sup' (nonempty_of_mem_maxAntichainsFinset hA) c :=
  Finset.inf'_le (f := fun A' : {A' // A' ∈ maxAntichainsFinset X} ↦
    A'.1.sup' (nonempty_of_mem_maxAntichainsFinset A'.2) c) (Finset.mem_attach _ ⟨A, hA⟩)

/-- A subset `B ⊆ X` is a *maximal-chain transversal* ("necessary set") if it meets every
inclusion-maximal chain of `X`. -/
def IsMaxChainTransversal {X : Type*} [PartialOrder X] (B : Set X) : Prop :=
  ∀ c : Set X, IsMaxChain (· ≤ ·) c → (c ∩ B).Nonempty

lemma isMaxChainTransversal_def {X : Type*} [PartialOrder X] (B : Set X) :
    IsMaxChainTransversal B = ∀ c : Set X, IsMaxChain (· ≤ ·) c → (c ∩ B).Nonempty := by rfl

@[simp] theorem isMaxChainTransversal_iff {X : Type*} [PartialOrder X] {B : Set X} :
    IsMaxChainTransversal B ↔ ∀ c : Set X, IsMaxChain (· ≤ ·) c → (c ∩ B).Nonempty := by rfl

/-- The finset `𝒯` of inclusion-minimal maximal-chain transversals of a finite poset `X`. -/
noncomputable def minChainTransversalsFinset (X : Type*) [PartialOrder X] [Finite X] :
    Finset (Finset X) := by
  classical let _ := Fintype.ofFinite X
  exact (Set.toFinite {B : Finset X | Minimal (fun S : Finset X ↦
    IsMaxChainTransversal (S : Set X)) B}).toFinset

lemma minChainTransversalsFinset_def (X : Type*) [PartialOrder X] [Finite X] :
    minChainTransversalsFinset X = (by
      classical let _ := Fintype.ofFinite X
      exact (Set.toFinite {B : Finset X | Minimal (fun S : Finset X ↦
        IsMaxChainTransversal (S : Set X)) B}).toFinset) := by rfl

@[simp] theorem mem_minChainTransversalsFinset_iff {X : Type*} [PartialOrder X] [Finite X]
    {B : Finset X} : B ∈ minChainTransversalsFinset X ↔
      Minimal (fun S : Finset X ↦ IsMaxChainTransversal (S : Set X)) B := by
  classical dsimp [minChainTransversalsFinset]; exact Set.Finite.mem_toFinset _

/-- Every maximal-chain transversal `T` of a finite poset contains an inclusion-minimal
maximal-chain transversal `B ⊆ T`. -/
theorem exists_mem_minChainTransversalsFinset_subset {X : Type*} [PartialOrder X] [Finite X]
    {T : Set X} (hT : IsMaxChainTransversal T) :
    ∃ B ∈ minChainTransversalsFinset X, (B : Set X) ⊆ T := by
  classical let _ := Fintype.ofFinite X
  obtain ⟨B, hBT, hBmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun S : Finset X ↦ IsMaxChainTransversal (S : Set X)) (Set.toFinite T).toFinset (by simpa)
  exact ⟨B, mem_minChainTransversalsFinset_iff.mpr hBmin,
    (Finset.coe_subset.mpr hBT).trans (by simp)⟩

/-- Every nonempty finite poset admits at least one minimal maximal-chain transversal. -/
theorem minChainTransversalsFinset_nonempty (X : Type*) [PartialOrder X] [Finite X] [Nonempty X] :
    (minChainTransversalsFinset X).Nonempty := by
  obtain ⟨B, hB, -⟩ := exists_mem_minChainTransversalsFinset_subset (T := (Set.univ : Set X))
    fun c hc ↦ let ⟨x, hx⟩ := hc.nonempty_iff.mp inferInstance; ⟨x, hx, trivial⟩
  exact ⟨B, hB⟩

/-- Every minimal maximal-chain transversal in `minChainTransversalsFinset X` is nonempty. -/
theorem nonempty_of_mem_minChainTransversalsFinset {X : Type*} [PartialOrder X] [Finite X]
    {B : Finset X} (hB : B ∈ minChainTransversalsFinset X) : B.Nonempty := by
  obtain ⟨κ, hκ⟩ := maxChainsFinset_nonempty X
  obtain ⟨x, _, hxB⟩ := (mem_minChainTransversalsFinset_iff.mp hB).prop (κ : Set X)
    (mem_maxChainsFinset_iff.mp hκ)
  exact ⟨x, hxB⟩

/-- The minimax transversal weight `⋀_{B ∈ 𝒯} ⋁_{x ∈ B} c(x)` over minimal chain transversals. -/
noncomputable def minTransversalMaxWeight {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [Lattice L] (c : X → L) : L :=
  (minChainTransversalsFinset X).attach.inf' (minChainTransversalsFinset_nonempty X).attach
    fun B ↦ B.1.sup' (nonempty_of_mem_minChainTransversalsFinset B.2) c

lemma minTransversalMaxWeight_def {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [Lattice L] (c : X → L) : minTransversalMaxWeight c =
      (minChainTransversalsFinset X).attach.inf' (minChainTransversalsFinset_nonempty X).attach
        fun B ↦ B.1.sup' (nonempty_of_mem_minChainTransversalsFinset B.2) c := by rfl

@[simp] theorem le_minTransversalMaxWeight_iff {X L : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] [Lattice L] {c : X → L} {z : L} :
    z ≤ minTransversalMaxWeight c ↔ ∀ (B : Finset X) (hB : B ∈ minChainTransversalsFinset X),
      z ≤ B.sup' (nonempty_of_mem_minChainTransversalsFinset hB) c := by
  rw [minTransversalMaxWeight_def, Finset.le_inf'_iff]
  exact ⟨fun h B hB ↦ h ⟨B, hB⟩ (Finset.mem_attach _ _), fun h B _ ↦ h B.1 B.2⟩

/-- `minTransversalMaxWeight c` is bounded above by the join over any minimal chain transversal `B`.
-/
theorem minTransversalMaxWeight_le {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [Lattice L] (c : X → L) {B : Finset X} (hB : B ∈ minChainTransversalsFinset X) :
    minTransversalMaxWeight c ≤ B.sup' (nonempty_of_mem_minChainTransversalsFinset hB) c :=
  Finset.inf'_le (f := fun B' : {B' // B' ∈ minChainTransversalsFinset X} ↦
    B'.1.sup' (nonempty_of_mem_minChainTransversalsFinset B'.2) c) (Finset.mem_attach _ ⟨B, hB⟩)

end PosetExtremals

/-! ### 2. Counterexamples to Unconditional Antichain Duality on `Order.NPoset` -/

section NPosetCounterexamples

private lemma isMaxChain_nPoset_one_two :
    IsMaxChain (· ≤ ·) (({NPoset.of 1, NPoset.of 2} : Finset NPoset) : Set NPoset) := by
  refine ⟨by rw [Finset.coe_insert, Finset.coe_singleton]; exact IsChain.pair NPoset.of_one_le_two,
    fun t ht hsub ↦ hsub.antisymm fun ⟨i⟩ hxt ↦ ?_⟩
  have h1 : NPoset.of 1 ∈ t := hsub (by simp)
  have h2 : NPoset.of 2 ∈ t := hsub (by simp)
  fin_cases i
  · exact (ht hxt h1 (by decide)).elim (absurd · NPoset.not_of_zero_le_one)
      (absurd · NPoset.not_of_one_le_zero)
  · simp
  · simp
  · exact (ht h2 hxt (by decide)).elim (absurd · (by decide)) (absurd · (by decide))

private lemma isMaxAntichain_nPoset_zero_three :
    IsMaxAntichain (· ≤ ·) (({NPoset.of 0, NPoset.of 3} : Finset NPoset) : Set NPoset) := by
  refine ⟨?_, fun t ht hsub ↦ hsub.antisymm fun ⟨i⟩ hxt ↦ ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]
    rintro u (rfl | rfl) v (rfl | rfl) hne hle <;>
      first | exact hne rfl | exact absurd hle (by decide)
  · have h0 : NPoset.of 0 ∈ t := hsub (by simp)
    have h3 : NPoset.of 3 ∈ t := hsub (by simp)
    fin_cases i
    · simp
    · exact (ht hxt h3 (by decide) NPoset.of_one_le_three).elim
    · exact (ht h0 hxt (by decide) NPoset.of_zero_le_two).elim
    · simp

/-- Boolean weight function on `Order.NPoset` assigning `true` to `{.of 1, .of 2}` and `false` to
`{.of 0, .of 3}`. -/
def nPosetBoolWeight (x : NPoset) : Bool := x.val == 1 || x.val == 2

lemma nPosetBoolWeight_def :
    nPosetBoolWeight = fun x : NPoset ↦ (x.val == 1 || x.val == 2) := by rfl

@[simp] theorem nPosetBoolWeight_apply (x : NPoset) :
    nPosetBoolWeight x = (x.val == 1 || x.val == 2) := by rfl

/-- **Boolean Counterexample on `Order.NPoset`**: for `nPosetBoolWeight : NPoset → Bool`,
`maxChainMinWeight = true` whereas `minAntichainMaxWeight = false`. -/
theorem counterexample_weighted_dilworth_nPoset_bool :
    maxChainMinWeight nPosetBoolWeight = true ∧
      minAntichainMaxWeight nPosetBoolWeight = false ∧
      maxChainMinWeight nPosetBoolWeight ≠ minAntichainMaxWeight nPosetBoolWeight := by
  have hmax : maxChainMinWeight nPosetBoolWeight = true := le_antisymm le_top <| by
    have hκ : ({NPoset.of 1, NPoset.of 2} : Finset NPoset) ∈ maxChainsFinset NPoset :=
      mem_maxChainsFinset_iff.mpr isMaxChain_nPoset_one_two
    refine le_trans ((Finset.le_inf'_iff _ _).mpr fun x hx ↦ ?_) (le_maxChainMinWeight _ hκ)
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · decide
    · rw [Finset.mem_singleton.mp hx']; decide
  have hmin : minAntichainMaxWeight nPosetBoolWeight = false := le_antisymm (by
    have hA : ({NPoset.of 0, NPoset.of 3} : Finset NPoset) ∈ maxAntichainsFinset NPoset :=
      mem_maxAntichainsFinset_iff.mpr isMaxAntichain_nPoset_zero_three
    refine (minAntichainMaxWeight_le _ hA).trans ((Finset.sup'_le_iff _ _).mpr fun x hx ↦ ?_)
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · decide
    · rw [Finset.mem_singleton.mp hx']; decide)
    bot_le
  exact ⟨hmax, hmin, by rw [hmax, hmin]; decide⟩

/-- Strictly positive real weight function on `Order.NPoset` assigning `2` to `{.of 1, .of 2}` and
`1` to `{.of 0, .of 3}`. -/
def nPosetRealWeight (x : NPoset) : ℝ := if x.val = 1 ∨ x.val = 2 then 2 else 1

lemma nPosetRealWeight_def :
    nPosetRealWeight = fun x : NPoset ↦ if x.val = 1 ∨ x.val = 2 then (2 : ℝ) else 1 := by rfl

@[simp] theorem nPosetRealWeight_apply (x : NPoset) :
    nPosetRealWeight x = if x.val = 1 ∨ x.val = 2 then 2 else 1 := by rfl

/-- **Strictly Positive Real Counterexample on `Order.NPoset`**: `nPosetRealWeight : NPoset → ℝ`
takes strictly positive values in `ℝ`, yet `maxChainMinWeight = 2` while
`minAntichainMaxWeight = 1`. -/
theorem counterexample_weighted_dilworth_nPoset_real :
    (∀ x : NPoset, 0 < nPosetRealWeight x) ∧
      maxChainMinWeight nPosetRealWeight = 2 ∧
      minAntichainMaxWeight nPosetRealWeight = 1 ∧
      maxChainMinWeight nPosetRealWeight ≠ minAntichainMaxWeight nPosetRealWeight := by
  have hpos (x) : 0 < nPosetRealWeight x := by rw [nPosetRealWeight_apply]; split_ifs <;> norm_num
  have hle2 (x) : nPosetRealWeight x ≤ 2 := by rw [nPosetRealWeight_apply]; split_ifs <;> norm_num
  have h1le (x) : 1 ≤ nPosetRealWeight x := by rw [nPosetRealWeight_apply]; split_ifs <;> norm_num
  have hmax : maxChainMinWeight nPosetRealWeight = 2 := le_antisymm
    (maxChainMinWeight_le_iff.mpr fun κ hκ ↦
      let ⟨x, hx⟩ := nonempty_of_mem_maxChainsFinset hκ; (Finset.inf'_le _ hx).trans (hle2 x))
    (by
      have hκ : ({NPoset.of 1, NPoset.of 2} : Finset NPoset) ∈ maxChainsFinset NPoset :=
        mem_maxChainsFinset_iff.mpr isMaxChain_nPoset_one_two
      refine le_trans ((Finset.le_inf'_iff _ _).mpr fun x hx ↦ ?_) (le_maxChainMinWeight _ hκ)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num)
  have hmin : minAntichainMaxWeight nPosetRealWeight = 1 := le_antisymm
    (by
      have hA : ({NPoset.of 0, NPoset.of 3} : Finset NPoset) ∈ maxAntichainsFinset NPoset :=
        mem_maxAntichainsFinset_iff.mpr isMaxAntichain_nPoset_zero_three
      refine (minAntichainMaxWeight_le _ hA).trans ((Finset.sup'_le_iff _ _).mpr fun x hx ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (le_minAntichainMaxWeight_iff.mpr fun A hA ↦
      let ⟨x, hx⟩ := nonempty_of_mem_maxAntichainsFinset hA; (h1le x).trans (Finset.le_sup' _ hx))
  exact ⟨hpos, hmax, hmin, by rw [hmax, hmin]; norm_num⟩

end NPosetCounterexamples

/-! ### 3. Auxiliary Flow Network Construction & Proofs -/

section AuxiliaryFlowNetwork

/-- Vertex set `V = {s, t} ∪ X` of the auxiliary Hasse flow network on `X`. -/
inductive DilworthVert (X : Type*) : Type _
  | source : DilworthVert X
  | sink : DilworthVert X
  | node : X → DilworthVert X
  deriving DecidableEq

namespace DilworthVert

/-- Canonical equivalence `DilworthVert X ≃ Bool ⊕ X`. -/
def equivSum (X : Type*) : DilworthVert X ≃ Bool ⊕ X where
  toFun | .source => .inl false | .sink => .inl true | .node x => .inr x
  invFun | .inl false => .source | .inl true => .sink | .inr x => .node x
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with (_ | _) | x <;> rfl

instance instFintype {X : Type*} [Fintype X] : Fintype (DilworthVert X) :=
  Fintype.ofEquiv (Bool ⊕ X) (equivSum X).symm

instance instFinite {X : Type*} [Finite X] : Finite (DilworthVert X) :=
  Finite.of_equiv (Bool ⊕ X) (equivSum X).symm

end DilworthVert

/-- The auxiliary directed Hasse graph `G = (V, E_s ∪ E_M ∪ E_t)` of a poset `X`, linking `source`
to minimal elements, cover pairs `x ⋖ y`, and maximal elements to `sink`. -/
def dilworthDigraph (X : Type*) [PartialOrder X] : Digraph (DilworthVert X) where
  Adj u v := match u, v with
    | .source, .node x => Minimal (fun _ : X ↦ True) x
    | .node x, .node y => x ⋖ y
    | .node x, .sink => Maximal (fun _ : X ↦ True) x
    | _, _ => False

lemma dilworthDigraph_adj_def {X : Type*} [PartialOrder X] (u v : DilworthVert X) :
    (dilworthDigraph X).Adj u v = match u, v with
      | .source, .node x => Minimal (fun _ : X ↦ True) x
      | .node x, .node y => x ⋖ y
      | .node x, .sink => Maximal (fun _ : X ↦ True) x
      | _, _ => False := by rfl

@[simp] theorem dilworthDigraph_adj_source_node {X : Type*} [PartialOrder X] {x : X} :
    (dilworthDigraph X).Adj .source (.node x) ↔ Minimal (fun _ : X ↦ True) x := by rfl

@[simp] theorem dilworthDigraph_adj_node_node {X : Type*} [PartialOrder X] {x y : X} :
    (dilworthDigraph X).Adj (.node x) (.node y) ↔ x ⋖ y := by rfl

@[simp] theorem dilworthDigraph_adj_node_sink {X : Type*} [PartialOrder X] {x : X} :
    (dilworthDigraph X).Adj (.node x) .sink ↔ Maximal (fun _ : X ↦ True) x := by rfl

@[simp] theorem dilworthDigraph_not_adj_sink {X : Type*} [PartialOrder X] (v : DilworthVert X) :
    ¬ (dilworthDigraph X).Adj .sink v := by cases v <;> simp [dilworthDigraph]

@[simp] theorem dilworthDigraph_not_adj_to_source {X : Type*} [PartialOrder X]
    (u : DilworthVert X) : ¬ (dilworthDigraph X).Adj u .source := by
  cases u <;> simp [dilworthDigraph]

@[simp] theorem dilworthDigraph_not_adj_source_sink {X : Type*} [PartialOrder X] :
    ¬ (dilworthDigraph X).Adj .source .sink := by simp [dilworthDigraph]

private lemma reflTransGen_dilworthDigraph_of_covBy_seq {X : Type*} [PartialOrder X]
    (a : ℕ → X) : ∀ n : ℕ, (∀ i < n, a i ⋖ a (i + 1)) →
      ReflTransGen (dilworthDigraph X).Adj (.node (a 0)) (.node (a n))
  | 0, _ => ReflTransGen.refl
  | n + 1, hcov =>
    (reflTransGen_dilworthDigraph_of_covBy_seq a n fun i hi ↦ hcov i (Nat.lt_succ_of_lt hi)).tail
      (dilworthDigraph_adj_node_node.mpr (hcov n (Nat.lt_succ_self n)))

private lemma reflTransGen_dilworthDigraph_of_le {X : Type*} [PartialOrder X] [Finite X]
    {x y : X} (hxy : x ≤ y) : ReflTransGen (dilworthDigraph X).Adj (.node x) (.node y) := by
  obtain ⟨a, ha0, n, han, hcov⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le hxy
  simpa [ha0, han] using reflTransGen_dilworthDigraph_of_covBy_seq a n hcov

/-- Every directed graph `dilworthDigraph X` is acyclic. -/
theorem isAcyclic_dilworthDigraph (X : Type*) [PartialOrder X] :
    (dilworthDigraph X).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have haux : ∀ {u w : DilworthVert X}, TransGen (dilworthDigraph X).Adj u w →
      w ≠ .source ∧ u ≠ .sink ∧ (∀ x y, u = .node x → w = .node y → x < y) := by
    intro u w huw; induction huw with
    | @single w' hadj =>
      refine ⟨fun h ↦ dilworthDigraph_not_adj_to_source u (h ▸ hadj),
        fun h ↦ dilworthDigraph_not_adj_sink w' (h ▸ hadj), ?_⟩
      rintro x y rfl rfl; exact (dilworthDigraph_adj_node_node.mp hadj).lt
    | @tail b c _ hadj ih =>
      refine ⟨fun h ↦ dilworthDigraph_not_adj_to_source b (h ▸ hadj), ih.2.1, ?_⟩
      rintro x y rfl rfl
      cases b with
      | source => exact (ih.1 rfl).elim
      | sink => exact (dilworthDigraph_not_adj_sink _ hadj).elim
      | node z => exact (ih.2.2 x z rfl rfl).trans (dilworthDigraph_adj_node_node.mp hadj).lt
  intro v hv; rcases v with _ | _ | x
  · exact (haux hv).1 rfl
  · exact (haux hv).2.1 rfl
  · exact ((haux hv).2.2 x x rfl rfl).false

/-- The auxiliary Hasse flow network `(dilworthDigraph X, .source, .sink)` of a finite poset `X`. -/
@[expose] def dilworthFlowNetwork (X : Type*) [PartialOrder X] [Finite X] :
    FlowNetwork (DilworthVert X) where
  digraph := dilworthDigraph X
  source := DilworthVert.source
  sink := DilworthVert.sink
  isLoopless := (isAcyclic_dilworthDigraph X).isLoopless
  isAcyclic := isAcyclic_dilworthDigraph X
  source_ne_sink := by rintro ⟨⟩
  isSource_source := dilworthDigraph_not_adj_to_source
  isSink_sink := dilworthDigraph_not_adj_sink
  forall_other_reachable v hvs hvt := by
    rcases v with _ | _ | x
    · exact (hvs rfl).elim
    · exact (hvt rfl).elim
    · obtain ⟨m, hmx, hmMin⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : X ↦ True) x trivial
      obtain ⟨M, hxM, hMMax⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ : X ↦ True) x trivial
      exact ⟨(ReflTransGen.single (b := .node m) (dilworthDigraph_adj_source_node.mpr hmMin)).trans
        (reflTransGen_dilworthDigraph_of_le hmx),
        (reflTransGen_dilworthDigraph_of_le hxM).tail (dilworthDigraph_adj_node_sink.mpr hMMax)⟩

@[simp] theorem dilworthFlowNetwork_digraph (X : Type*) [PartialOrder X] [Finite X] :
    (dilworthFlowNetwork X).digraph = dilworthDigraph X := by rfl

@[simp] theorem dilworthFlowNetwork_source (X : Type*) [PartialOrder X] [Finite X] :
    (dilworthFlowNetwork X).source = DilworthVert.source := by rfl

@[simp] theorem dilworthFlowNetwork_sink (X : Type*) [PartialOrder X] [Finite X] :
    (dilworthFlowNetwork X).sink = DilworthVert.sink := by rfl

/-- For any nonempty finite poset `X`, `dilworthFlowNetwork X` has at least one $s$-$t$ path. -/
theorem dilworthFlowNetwork_paths_nonempty (X : Type*) [PartialOrder X] [Finite X] [Nonempty X] :
    (dilworthFlowNetwork X).paths.Nonempty := by
  rw [FlowNetwork.paths_def, stPathsFinset_nonempty_iff]
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := (dilworthFlowNetwork X).forall_other_reachable (.node x)
    (fun h ↦ by cases h) (fun h ↦ by cases h)
  exact h.1.trans h.2

/-- The maximal weight `l̄ = ⋁_{x ∈ X} c(x)` induced by a weight function `c : X → L`. -/
noncomputable def univSupWeight {X L : Type*} [Finite X] [Nonempty X] [SemilatticeSup L]
    (c : X → L) : L :=
  (Set.toFinite (Set.univ : Set X)).toFinset.sup'
    (let ⟨x⟩ := ‹Nonempty X›; ⟨x, (Set.Finite.mem_toFinset _).mpr trivial⟩) c

lemma univSupWeight_def {X L : Type*} [Finite X] [Nonempty X] [SemilatticeSup L] (c : X → L) :
    univSupWeight c = (Set.toFinite (Set.univ : Set X)).toFinset.sup'
      (let ⟨x⟩ := ‹Nonempty X›; ⟨x, (Set.Finite.mem_toFinset _).mpr trivial⟩) c := by rfl

@[simp] theorem univSupWeight_le_iff {X L : Type*} [Finite X] [Nonempty X] [SemilatticeSup L]
    {c : X → L} {z : L} : univSupWeight c ≤ z ↔ ∀ x : X, c x ≤ z := by
  rw [univSupWeight_def, Finset.sup'_le_iff]; simp

/-- Every weight `c x` is bounded above by `univSupWeight c`. -/
theorem le_univSupWeight {X L : Type*} [Finite X] [Nonempty X] [SemilatticeSup L]
    (c : X → L) (x : X) : c x ≤ univSupWeight c :=
  Finset.le_sup' c ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ x))

/-- The auxiliary arc capacity `c' : E → L` on `dilworthFlowNetwork X`, sending `E_s` arcs to
`univSupWeight c` and `(node x, _)` arcs in `E_X = E_M ∪ E_t` to `c x`. -/
noncomputable def dilworthCap {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [SemilatticeSup L] (c : X → L) (e : Arc (dilworthFlowNetwork X).digraph) : L :=
  match e.1.1 with | .source => univSupWeight c | .node x => c x | .sink => univSupWeight c

lemma dilworthCap_def {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [SemilatticeSup L] (c : X → L) (e : Arc (dilworthFlowNetwork X).digraph) :
    dilworthCap c e = match e.1.1 with
      | .source => univSupWeight c | .node x => c x | .sink => univSupWeight c := by rfl

@[simp] theorem dilworthCap_source {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [SemilatticeSup L] (c : X → L) {v : DilworthVert X}
    (h : (dilworthFlowNetwork X).digraph.Adj .source v) :
    dilworthCap c ⟨(.source, v), h⟩ = univSupWeight c := by rfl

@[simp] theorem dilworthCap_node {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [SemilatticeSup L] (c : X → L) {x : X} {v : DilworthVert X}
    (h : (dilworthFlowNetwork X).digraph.Adj (.node x) v) :
    dilworthCap c ⟨(.node x, v), h⟩ = c x := by rfl

/-- The set `κ_P = {x ∈ X | node x ∈ P.vertices}` of poset elements visited by an $s$-$t$ path `P`
in `dilworthFlowNetwork X`. -/
def pathNodeSet {X : Type*} [PartialOrder X] (P : STPath (dilworthDigraph X) .source .sink) :
    Set X := {x : X | DilworthVert.node x ∈ P.1.vertices}

lemma pathNodeSet_def {X : Type*} [PartialOrder X] (P : STPath (dilworthDigraph X) .source .sink) :
    pathNodeSet P = {x : X | DilworthVert.node x ∈ P.1.vertices} := by rfl

@[simp] theorem mem_pathNodeSet_iff {X : Type*} [PartialOrder X]
    {P : STPath (dilworthDigraph X) .source .sink} {x : X} :
    x ∈ pathNodeSet P ↔ DilworthVert.node x ∈ P.1.vertices := by rfl

private lemma mem_vertices_cons_iff {V : Type*} {Q : V → V → Type*} {a b c : V}
    (p : ArrowWalk Q a b) (e : Q b c) (w : V) :
    w ∈ ArrowWalk.vertices (Q := Q) (@Quiver.Path.cons V ⟨Q⟩ a b c p e) ↔
      w ∈ ArrowWalk.vertices (Q := Q) p ∨ w = c := by
  rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]

/-- Every $s$-$t$ path in `dilworthDigraph X` visits at least one poset element. -/
theorem pathNodeSet_nonempty {X : Type*} [PartialOrder X]
    (P : STPath (dilworthDigraph X) .source .sink) : (pathNodeSet P).Nonempty := by
  obtain ⟨v, hv, hvs, hvt⟩ := P.1.exists_mem_vertices_ne_ne (fun h ↦ by cases h)
    ⟨fun ⟨h⟩ ↦ dilworthDigraph_not_adj_source_sink h⟩
  rcases v with _ | _ | x <;> [exact (hvs rfl).elim; exact (hvt rfl).elim; exact ⟨x, hv⟩]

private lemma exists_out_arc_of_mem_pathNodeSet {X : Type*} [PartialOrder X]
    (P : STPath (dilworthDigraph X) .source .sink) {x : X} (hx : x ∈ pathNodeSet P) :
    ∃ v : DilworthVert X, ∃ h : (dilworthDigraph X).Adj (.node x) v,
      (⟨(.node x, v), h⟩ : Arc (dilworthDigraph X)) ∈ P.arcSet := by
  have haux : ∀ {u w : DilworthVert X} (p : ArrowWalk (dilworthDigraph X).AdjHom u w),
      .node x ∈ ArrowWalk.vertices (Q := (dilworthDigraph X).AdjHom) p → w ≠ .node x →
      ∃ v : DilworthVert X, ∃ h : (dilworthDigraph X).Adj (.node x) v,
        (⟨.node x, v, ⟨h⟩⟩ : Σ a b, (dilworthDigraph X).AdjHom a b) ∈
          ArrowWalk.arrows (Q := (dilworthDigraph X).AdjHom) p := by
    intro u w p; induction p with
    | nil =>
      intro hmem hwne; rw [ArrowWalk.vertices_nil, List.mem_singleton] at hmem
      exact (hwne hmem.symm).elim
    | @cons b c p' e ih =>
      intro hmem hcne; rcases (mem_vertices_cons_iff p' e (.node x)).mp hmem with hp' | hxc
      · by_cases hbx : b = .node x
        · subst hbx; rcases e with ⟨he⟩
          exact ⟨c, he, by rw [ArrowWalk.arrows_cons]; exact List.mem_append_right _ (by simp)⟩
        · obtain ⟨v, h, harr⟩ := ih hp' hbx
          exact ⟨v, h, by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ harr⟩
      · exact (hcne hxc.symm).elim
  obtain ⟨v, h, harr⟩ := haux P.1 hx (fun h ↦ by cases h)
  exact ⟨v, h, STPath.mem_arcSet_iff.mpr harr⟩

/-- Every $s$-$t$ path `P` in `dilworthDigraph X` visits an inclusion-maximal chain `pathNodeSet P`
of `X`. -/
theorem isMaxChain_pathNodeSet {X : Type*} [PartialOrder X]
    (P : STPath (dilworthDigraph X) .source .sink) : IsMaxChain (· ≤ ·) (pathNodeSet P) := by
  classical
  let Q := (dilworthDigraph X).AdjHom
  have hwalk : ∀ {w : DilworthVert X} (p : ArrowWalk Q .source w),
      (w = .source → {x : X | .node x ∈ ArrowWalk.vertices (Q := Q) p} = ∅) ∧
      (∀ y : X, w = .node y →
        IsChain (· ≤ ·) {x : X | .node x ∈ ArrowWalk.vertices (Q := Q) p} ∧
        (∀ x : X, .node x ∈ ArrowWalk.vertices (Q := Q) p → x ≤ y) ∧
        (∀ z : X, (∀ x : X, .node x ∈ ArrowWalk.vertices (Q := Q) p → x ≤ z ∨ z ≤ x) →
          .node z ∉ ArrowWalk.vertices (Q := Q) p → y < z)) := by
    intro w p; induction p with
    | nil =>
      refine ⟨fun _ ↦ Set.eq_empty_of_forall_notMem fun x hx ↦ ?_, fun _ hy ↦ by cases hy⟩
      rw [Set.mem_ofPred_eq, ArrowWalk.vertices_nil, List.mem_singleton] at hx; cases hx
    | @cons b c p' e ih =>
      have hadj : (dilworthDigraph X).Adj b c := e.1
      have hverts (x : X) := mem_vertices_cons_iff p' e (.node x)
      refine ⟨fun hc ↦ (dilworthDigraph_not_adj_to_source b (hc ▸ hadj)).elim, fun y hcy ↦ ?_⟩
      subst hcy; cases b with
      | source =>
        have hempty := ih.1 rfl
        have hset : {x : X | .node x ∈ ArrowWalk.vertices (Q := Q)
            (@Quiver.Path.cons _ ⟨Q⟩ _ .source (.node y) p' e)} = {y} := by
          ext x
          simp only [Set.mem_ofPred_eq, hverts, DilworthVert.node.injEq, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun hx ↦ False.elim <| by
            have hx' : x ∈ ({u : X | .node u ∈ ArrowWalk.vertices (Q := Q) p'} : Set X) := hx
            rwa [hempty] at hx') id, Or.inr⟩
        have hmem_y (x : X) : .node x ∈ ArrowWalk.vertices (Q := Q)
            (@Quiver.Path.cons _ ⟨Q⟩ _ .source (.node y) p' e) ↔ x = y := by
          change x ∈ {u : X | .node u ∈ ArrowWalk.vertices (Q := Q)
            (@Quiver.Path.cons _ ⟨Q⟩ _ .source (.node y) p' e)} ↔ x = y
          rw [hset, Set.mem_singleton_iff]
        refine ⟨hset ▸ IsChain.singleton, fun x hx ↦ ((hmem_y x).mp hx).le, fun z hz hnz ↦ ?_⟩
        have hzy_ne : z ≠ y := fun h ↦ hnz ((hmem_y z).mpr h)
        exact (hz y ((hmem_y y).mpr rfl)).elim (lt_of_le_of_ne · hzy_ne.symm) fun hzy ↦
          (hzy_ne (le_antisymm hzy ((dilworthDigraph_adj_source_node.mp hadj).2 trivial hzy))).elim
      | sink => exact (dilworthDigraph_not_adj_sink _ hadj).elim
      | node b₀ =>
        obtain ⟨hch', hle_b₀, hgt_b₀⟩ := ih.2 b₀ rfl
        have hcov := dilworthDigraph_adj_node_node.mp hadj
        have hset : {x : X | .node x ∈ ArrowWalk.vertices (Q := Q)
            (@Quiver.Path.cons _ ⟨Q⟩ _ (.node b₀) (.node y) p' e)} =
            insert y {x : X | .node x ∈ ArrowWalk.vertices (Q := Q) p'} := by
          ext x
          simp only [Set.mem_ofPred_eq, hverts, DilworthVert.node.injEq, Set.mem_insert_iff,
            Or.comm]
        refine ⟨hset ▸ hch'.insert fun x hx _ ↦ Or.inr ((hle_b₀ x hx).trans hcov.le),
          fun x hx ↦ ((hverts x).mp hx).elim (fun hx' ↦ (hle_b₀ x hx').trans hcov.le)
            (fun hxy ↦ (DilworthVert.node.inj hxy).le),
          fun z hz hnz ↦ ?_⟩
        have hb₀z : b₀ < z := hgt_b₀ z (fun x hx ↦ hz x ((hverts x).mpr (Or.inl hx)))
          fun h ↦ hnz ((hverts z).mpr (Or.inl h))
        have hzy_ne : z ≠ y := fun h ↦ hnz ((hverts z).mpr (Or.inr (congrArg _ h)))
        exact (hz y ((hverts y).mpr (Or.inr rfl))).elim (lt_of_le_of_ne · hzy_ne.symm) fun hzy ↦
          (hcov.2 hb₀z (lt_of_le_of_ne hzy hzy_ne)).elim
  rcases P with ⟨p, hp⟩; cases p with
  | @cons b _ p' e =>
    have hadj : (dilworthDigraph X).Adj b .sink := e.1
    cases b with
    | source => exact (dilworthDigraph_not_adj_source_sink hadj).elim
    | sink => exact (dilworthDigraph_not_adj_sink _ hadj).elim
    | node M =>
      have hset_eq : pathNodeSet ⟨@Quiver.Path.cons _ ⟨Q⟩ _ (.node M) .sink p' e, hp⟩ =
          {x : X | .node x ∈ ArrowWalk.vertices (Q := Q) p'} := by
        ext x; rw [mem_pathNodeSet_iff, mem_vertices_cons_iff]; simp
      rw [hset_eq]
      obtain ⟨hch, _, hgt_M⟩ := (hwalk p').2 M rfl
      refine ⟨hch, fun t ht hsub ↦ hsub.antisymm fun z hzt ↦ by_contra fun hnz ↦ ?_⟩
      have hMz : M < z := hgt_M z (fun x hx ↦
        if hxz : x = z then Or.inl hxz.le else ht (hsub hx) hzt hxz) hnz
      exact hMz.ne (le_antisymm hMz.le ((dilworthDigraph_adj_node_sink.mp hadj).2 trivial hMz.le))

/-- Conversely, every inclusion-maximal chain `c` of a nonempty finite poset `X` is realized as
`pathNodeSet P` for some simple $s$-$t$ path `P` in `dilworthFlowNetwork X`. -/
theorem exists_stPath_pathNodeSet_eq {X : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    {c : Set X} (hc : IsMaxChain (· ≤ ·) c) :
    ∃ P : STPath (dilworthDigraph X) .source .sink, pathNodeSet P = c := by
  classical
  let _ := Fintype.ofFinite X
  let Q := (dilworthDigraph X).AdjHom
  let κ : Finset X := (Set.toFinite c).toFinset
  have hmem_κ {x : X} : x ∈ κ ↔ x ∈ c := Set.Finite.mem_toFinset _
  have hκ_ne : κ.Nonempty :=
    let ⟨x, hx⟩ := hc.nonempty_iff.mp inferInstance; ⟨x, hmem_κ.mpr hx⟩
  have htot (x) (hx : x ∈ c) (y) (hy : y ∈ c) : x ≤ y ∨ y ≤ x :=
    if hxy : x = y then Or.inl hxy.le else hc.isChain hx hy hxy
  obtain ⟨m, hmκ, hm_le⟩ := κ.exists_minimalFor id hκ_ne
  have hm_all (x) (hx : x ∈ c) : m ≤ x :=
    (htot m (hmem_κ.mp hmκ) x hx).elim id fun hxm ↦ hm_le (hmem_κ.mpr hx) hxm
  have hm_min : Minimal (fun _ : X ↦ True) m := ⟨trivial, fun z _ hzm ↦ hm_all z <| by
    have hins := hc.isChain.insert fun x hx _ ↦ Or.inl (hzm.trans (hm_all x hx))
    exact hc.2 hins (Set.subset_insert z c) ▸ Set.mem_insert z c⟩
  obtain ⟨M, hMκ, hM_ge⟩ := κ.exists_maximalFor id hκ_ne
  have hM_all (x) (hx : x ∈ c) : x ≤ M :=
    (htot x hx M (hmem_κ.mp hMκ)).elim id fun hMx ↦ hM_ge (hmem_κ.mpr hx) hMx
  have hM_max : Maximal (fun _ : X ↦ True) M := ⟨trivial, fun z _ hMz ↦ hM_all z <| by
    have hins := hc.isChain.insert fun x hx _ ↦ Or.inr ((hM_all x hx).trans hMz)
    exact hc.2 hins (Set.subset_insert z c) ▸ Set.mem_insert z c⟩
  have hwalk_c : ∀ (n : ℕ) (x : X), x ∈ c → (κ.filter (· ≤ x)).card = n →
      ∃ p : ArrowWalk Q .source (.node x),
        {y : X | .node y ∈ ArrowWalk.vertices (Q := Q) p} = {y ∈ c | y ≤ x} := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxc hcard
      by_cases hxm : x = m
      · subst hxm
        let e₀ : Q .source (.node x) := ⟨dilworthDigraph_adj_source_node.mpr hm_min⟩
        let p : ArrowWalk Q .source (.node x) := (ArrowWalk.nil (Q := Q) .source).cons e₀
        refine ⟨p, Set.ext fun y ↦ ?_⟩
        simp only [Set.mem_ofPred_eq]
        rw [show ArrowWalk.vertices (Q := Q) p = [.source, .node x] by
          rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; rfl]
        simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, DilworthVert.node.injEq,
          or_false, false_or]
        exact ⟨fun hy ↦ ⟨hy ▸ hxc, hy.le⟩, fun ⟨hyc, hym⟩ ↦ le_antisymm hym (hm_all y hyc)⟩
      · let S : Finset X := κ.filter (· < x)
        obtain ⟨x', hx'S, hx'_max⟩ := S.exists_maximalFor id
          ⟨m, Finset.mem_filter.mpr ⟨hmκ, lt_of_le_of_ne (hm_all x hxc) (Ne.symm hxm)⟩⟩
        obtain ⟨hx'κ, hx'lt⟩ := Finset.mem_filter.mp hx'S
        have hx'c : x' ∈ c := hmem_κ.mp hx'κ
        have hcov : x' ⋖ x := ⟨hx'lt, fun z hx'z hzx ↦ by
          have hzc : z ∈ c := by
            have hins := hc.isChain.insert fun w hwc _ ↦
              (htot w hwc x hxc).elim (fun hwx ↦
                if hwx_eq : w = x then Or.inl (hwx_eq ▸ hzx.le)
                else Or.inr (((htot w hwc x' hx'c).elim id
                  (hx'_max (Finset.mem_filter.mpr
                    ⟨hmem_κ.mpr hwc, lt_of_le_of_ne hwx hwx_eq⟩))).trans
                  hx'z.le))
                fun hxw ↦ Or.inl (hzx.le.trans hxw)
            exact hc.2 hins (Set.subset_insert z c) ▸ Set.mem_insert z c
          exact hx'z.not_ge (hx'_max (Finset.mem_filter.mpr ⟨hmem_κ.mpr hzc, hzx⟩) hx'z.le)⟩
        have hssub : κ.filter (· ≤ x') ⊂ κ.filter (· ≤ x) :=
          ⟨fun y hy ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hx'lt.le⟩,
           fun hsub ↦ hx'lt.not_ge
            (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hmem_κ.mpr hxc, le_rfl⟩))).2⟩
        obtain ⟨p', hp'⟩ := ih _ (hcard ▸ Finset.card_lt_card hssub) x' hx'c rfl
        let e₁ : Q (.node x') (.node x) := ⟨dilworthDigraph_adj_node_node.mpr hcov⟩
        let p : ArrowWalk Q .source (.node x) := p'.cons e₁
        refine ⟨p, Set.ext fun y ↦ ?_⟩
        have hmem_p : .node y ∈ ArrowWalk.vertices (Q := Q) p ↔
            .node y ∈ ArrowWalk.vertices (Q := Q) p' ∨ y = x := by
          rw [mem_vertices_cons_iff p' e₁ (.node y), DilworthVert.node.injEq]
        simp only [Set.mem_ofPred_eq, hmem_p]
        change y ∈ {w : X | .node w ∈ ArrowWalk.vertices (Q := Q) p'} ∨ y = x ↔ y ∈ c ∧ y ≤ x
        rw [hp']
        exact ⟨fun h ↦ h.elim (fun ⟨hyc, hyx'⟩ ↦ ⟨hyc, hyx'.trans hx'lt.le⟩)
            fun hyx ↦ ⟨hyx ▸ hxc, hyx.le⟩,
          fun ⟨hyc, hyx⟩ ↦ if hyx_eq : y = x then Or.inr hyx_eq else
            Or.inl ⟨hyc, (htot y hyc x' hx'c).elim id
              (hx'_max (Finset.mem_filter.mpr ⟨hmem_κ.mpr hyc, lt_of_le_of_ne hyx hyx_eq⟩))⟩⟩
  obtain ⟨pM, hpM⟩ := hwalk_c _ M (hmem_κ.mp hMκ) rfl
  let eM : Q (.node M) .sink := ⟨dilworthDigraph_adj_node_sink.mpr hM_max⟩
  let p : ArrowWalk Q .source .sink := pM.cons eM
  refine ⟨⟨p, (isAcyclic_dilworthDigraph X).isPath_arrowWalk p⟩, Set.ext fun y ↦ ?_⟩
  rw [mem_pathNodeSet_iff, show ArrowWalk.vertices (Q := Q) p =
      (ArrowWalk.vertices (Q := Q) pM).concat .sink from ArrowWalk.vertices_cons _ _,
    List.concat_eq_append, List.mem_append, List.mem_singleton]
  simp only [reduceCtorEq, or_false]
  change y ∈ {w : X | .node w ∈ ArrowWalk.vertices (Q := Q) pM} ↔ y ∈ c
  rw [hpM]; exact ⟨fun h ↦ h.1, fun hyc ↦ ⟨hyc, hM_all y hyc⟩⟩

/-- For every $s$-$t$ path `P` in `dilworthFlowNetwork X`, the path bottleneck capacity
`⋀_{e ∈ P} c'(e)` equals the chain infimum `⋀_{x ∈ κ_P} c(x)`. -/
theorem pathBottleneck_dilworthCap_eq {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [Lattice L] (c : X → L)
    (P : STPath (dilworthFlowNetwork X).digraph
      (dilworthFlowNetwork X).source (dilworthFlowNetwork X).sink) :
    let P₀ : STPath (dilworthDigraph X) .source .sink := P
    let κ : Finset X := (Set.toFinite (pathNodeSet P₀)).toFinset
    have hκ : κ.Nonempty := (Set.Finite.toFinset_nonempty _).mpr (pathNodeSet_nonempty P₀)
    pathBottleneck (dilworthCap c) (dilworthFlowNetwork X).source_ne_sink P = κ.inf' hκ c := by
  intro P₀ κ hκ
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun x hxκ ↦ ?_) (le_pathBottleneck_iff.mpr ?_)
  · obtain ⟨v, hadj₀, heP₀⟩ := exists_out_arc_of_mem_pathNodeSet P₀
      ((Set.Finite.mem_toFinset _).mp hxκ)
    have hadj : (dilworthFlowNetwork X).digraph.Adj (.node x) v := hadj₀
    have heP : (⟨(.node x, v), hadj⟩ : Arc (dilworthFlowNetwork X).digraph) ∈ P.arcSet := heP₀
    have hle := pathBottleneck_le (dilworthCap c) (dilworthFlowNetwork X).source_ne_sink P heP
    rwa [dilworthCap_node] at hle
  · rintro ⟨⟨u, v⟩, huv⟩ heP
    cases u with
    | source =>
      obtain ⟨x₀, hx₀⟩ := hκ
      exact (Finset.inf'_le c hx₀).trans (le_univSupWeight c x₀)
    | sink => exact (dilworthDigraph_not_adj_sink v huv).elim
    | node x =>
      have hxκ : x ∈ κ := (Set.Finite.mem_toFinset _).mpr
        (P₀.1.source_mem_vertices_of_mem_arrows (STPath.mem_arcSet_iff.mp heP))
      rw [dilworthCap_node]; exact Finset.inf'_le c hxκ

/-- **Path-Chain Bottleneck Correspondence**: in any nonempty finite poset `X` and lattice `L`,
the maximum path bottleneck of `dilworthFlowNetwork X` under `dilworthCap c` equals
`maxChainMinWeight c`. -/
theorem dilworth_paths_bottleneck_eq_maxChainMinWeight {X L : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] [Lattice L] (c : X → L) :
    maxPathBottleneck (dilworthFlowNetwork X) (dilworthFlowNetwork_paths_nonempty X)
      (dilworthCap c) = maxChainMinWeight c := by
  refine le_antisymm (maxPathBottleneck_le_iff.mpr fun P ↦ ?_)
    (maxChainMinWeight_le_iff.mpr fun κ hκ ↦ ?_)
  · rw [pathBottleneck_dilworthCap_eq c P]
    exact le_maxChainMinWeight c
      (mem_maxChainsFinset_iff.mpr (by simpa using isMaxChain_pathNodeSet P))
  · obtain ⟨P₀, hP_eq⟩ := exists_stPath_pathNodeSet_eq (mem_maxChainsFinset_iff.mp hκ)
    let P : STPath (dilworthFlowNetwork X).digraph
        (dilworthFlowNetwork X).source (dilworthFlowNetwork X).sink := P₀
    have hκ_eq : (Set.toFinite (pathNodeSet P₀)).toFinset = κ := by ext x; simp [hP_eq]
    have hle := pathBottleneck_le_maxPathBottleneck (dilworthFlowNetwork X)
      (dilworthFlowNetwork_paths_nonempty X) (dilworthCap c) P
    rw [pathBottleneck_dilworthCap_eq c P] at hle
    exact ((Finset.le_inf'_iff _ _).mpr fun x hx ↦ Finset.inf'_le c (hκ_eq ▸ hx)).trans hle

private lemma exists_stCut_dilworthCap_le_of_isMaxChainTransversal {X L : Type*} [PartialOrder X]
    [Finite X] [Nonempty X] [Lattice L] (c : X → L) {B : Finset X}
    (hB : IsMaxChainTransversal (B : Set X)) (hBne : B.Nonempty) :
    ∃ C : STCut (dilworthFlowNetwork X).digraph
        (dilworthFlowNetwork X).source (dilworthFlowNetwork X).sink,
      cutBottleneckCap (dilworthCap c) C
        ((dilworthFlowNetwork X).cut_arcs_nonempty (dilworthFlowNetwork_paths_nonempty X) C) ≤
        B.sup' hBne c := by
  let S : Set (DilworthVert X) :=
    {v | ∃ p : ArrowWalk (dilworthDigraph X).AdjHom .source v,
      ∀ a ∈ ArrowWalk.arrows (Q := (dilworthDigraph X).AdjHom) p,
        ∀ x : X, a.1 = .node x → x ∉ B}
  have hsS : (dilworthFlowNetwork X).source ∈ S := by
    change DilworthVert.source ∈ S
    exact ⟨ArrowWalk.nil (Q := (dilworthDigraph X).AdjHom) .source,
      fun _ ha ↦ by rw [ArrowWalk.arrows_nil] at ha; cases ha⟩
  have htS : (dilworthFlowNetwork X).sink ∉ S := by
    change DilworthVert.sink ∉ S
    rintro ⟨p, hp⟩
    let P : STPath (dilworthDigraph X) .source .sink :=
      ⟨p, (isAcyclic_dilworthDigraph X).isPath_arrowWalk p⟩
    obtain ⟨x, hxP, hxB⟩ := hB (pathNodeSet P) (isMaxChain_pathNodeSet P)
    obtain ⟨v, hadj, heP⟩ := exists_out_arc_of_mem_pathNodeSet P hxP
    exact hp ⟨.node x, v, ⟨hadj⟩⟩ (STPath.mem_arcSet_iff.mp heP) x rfl hxB
  let C := STCut.ofLeft (dilworthFlowNetwork X).digraph S hsS htS
  refine ⟨C, cutBottleneckCap_le_iff.mpr ?_⟩
  rintro ⟨⟨u, v⟩, huv⟩ heC
  obtain ⟨huL, hvR⟩ := STCut.mem_arcSet_iff.mp heC
  have hv_notS : v ∉ S := by
    have h := C.mem_right_iff_notMem_left.mp hvR
    rwa [STCut.ofLeft_left] at h
  obtain ⟨p, hp⟩ : u ∈ S := by rwa [STCut.ofLeft_left] at huL
  cases u with
  | source =>
    refine (hv_notS ⟨p.cons ⟨huv⟩, fun a ha x hx ↦ ?_⟩).elim
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    exact ha.elim (fun ha' ↦ hp a ha' x hx) fun h ↦ by subst h; cases hx
  | sink => exact (dilworthDigraph_not_adj_sink v huv).elim
  | node x =>
    rw [dilworthCap_node]
    refine Finset.le_sup' c (by_contra fun hnxB ↦ hv_notS ⟨p.cons ⟨huv⟩, fun a ha y hy ↦ ?_⟩)
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    exact ha.elim (fun ha' ↦ hp a ha' y hy) fun h ↦ by
      subst h; injection hy with hy'; exact hy' ▸ hnxB

/-- **Unconditional Transversal Bottleneck Duality**: for every nonempty finite poset `X`
(without assuming $N$-freeness) and every distributive lattice `L`, applying
`lattice_bottleneck_duality` to `dilworthFlowNetwork X` yields
`maxChainMinWeight c = minTransversalMaxWeight c`. -/
theorem weighted_dilworth_transversal_duality {X L : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] [DistribLattice L] (c : X → L) :
    maxChainMinWeight c = minTransversalMaxWeight c := by
  rw [← dilworth_paths_bottleneck_eq_maxChainMinWeight c,
    lattice_bottleneck_duality (dilworthFlowNetwork X) (dilworthFlowNetwork_paths_nonempty X)
      (dilworthCap c)]
  refine le_antisymm (le_minTransversalMaxWeight_iff.mpr fun B hB ↦ ?_)
    (le_minCutBottleneckCap_iff.mpr fun C ↦ ?_)
  · obtain ⟨C, hC⟩ := exists_stCut_dilworthCap_le_of_isMaxChainTransversal c
      (mem_minChainTransversalsFinset_iff.mp hB).prop
      (nonempty_of_mem_minChainTransversalsFinset hB)
    exact (minCutBottleneckCap_le_cutBottleneckCap (dilworthFlowNetwork X)
      (dilworthFlowNetwork_paths_nonempty X) (dilworthCap c) C).trans hC
  · by_cases hEs : ∃ e ∈ C.arcSet, e.1.1 = .source
    · obtain ⟨⟨⟨u, v⟩, huv⟩, heC, hu⟩ := hEs
      dsimp at hu; subst hu
      obtain ⟨B, hB⟩ := minChainTransversalsFinset_nonempty X
      have hle := le_cutBottleneckCap (dilworthCap c) C
        ((dilworthFlowNetwork X).cut_arcs_nonempty (dilworthFlowNetwork_paths_nonempty X) C) heC
      rw [dilworthCap_source] at hle
      exact (minTransversalMaxWeight_le c hB).trans
        (((Finset.sup'_le_iff _ _).mpr fun x _ ↦ le_univSupWeight c x).trans hle)
    · push Not at hEs
      let T : Set X := {x : X | ∃ e ∈ C.arcSet, e.1.1 = .node x}
      have hT_trans : IsMaxChainTransversal T := fun κ hκ ↦ by
        obtain ⟨P₀, hP_eq⟩ := exists_stPath_pathNodeSet_eq hκ
        let P : STPath (dilworthFlowNetwork X).digraph
            (dilworthFlowNetwork X).source (dilworthFlowNetwork X).sink := P₀
        obtain ⟨⟨⟨u, v⟩, huv⟩, heP, heC⟩ := P.inter_cut_nonempty C
        cases u with
        | source => exact (hEs ⟨(.source, v), huv⟩ heC rfl).elim
        | sink => exact (dilworthDigraph_not_adj_sink v huv).elim
        | node x =>
          exact ⟨x, hP_eq ▸ P₀.1.source_mem_vertices_of_mem_arrows (STPath.mem_arcSet_iff.mp heP),
            ⟨(.node x, v), huv⟩, heC, rfl⟩
      obtain ⟨B, hBmem, hBT⟩ := exists_mem_minChainTransversalsFinset_subset hT_trans
      refine (minTransversalMaxWeight_le c hBmem).trans
        ((Finset.sup'_le_iff _ _).mpr fun x hxB ↦ ?_)
      obtain ⟨⟨⟨u, v⟩, huv⟩, heC, hu⟩ := hBT hxB
      dsimp at hu; subst hu
      have hle := le_cutBottleneckCap (dilworthCap c) C
        ((dilworthFlowNetwork X).cut_arcs_nonempty (dilworthFlowNetwork_paths_nonempty X) C) heC
      rwa [dilworthCap_node] at hle

/-- The $s$-$t$ cut `C_A = (S_A, V \ S_A)` associated to a subset `A ⊆ X`, with source side
`S_A = {source} ∪ {node x | ∃ a ∈ A, x ≤ a}`. -/
def antichainCut {X : Type*} [PartialOrder X] (A : Set X) :
    STCut (dilworthDigraph X) .source .sink :=
  STCut.ofLeft (dilworthDigraph X) ({.source} ∪ {v | ∃ x : X, v = .node x ∧ ∃ a ∈ A, x ≤ a})
    (Or.inl rfl) (by simp)

lemma antichainCut_def {X : Type*} [PartialOrder X] (A : Set X) :
    antichainCut A = STCut.ofLeft (dilworthDigraph X)
      ({.source} ∪ {v | ∃ x : X, v = .node x ∧ ∃ a ∈ A, x ≤ a}) (Or.inl rfl) (by simp) := by rfl

@[simp] theorem source_mem_antichainCut_left {X : Type*} [PartialOrder X] (A : Set X) :
    .source ∈ (antichainCut A).left := (antichainCut A).source_mem

@[simp] theorem node_mem_antichainCut_left_iff {X : Type*} [PartialOrder X] {A : Set X} {x : X} :
    .node x ∈ (antichainCut A).left ↔ ∃ a ∈ A, x ≤ a := by simp [antichainCut]

/-- **Cut-Antichain Correspondence Failure on `Order.NPoset`**: for the maximal antichain
`A = {.of 0, .of 3}` of `Order.NPoset`, the cut `antichainCut A` is minimal and uses only arcs in
`E_X` (`e.1.1 ≠ .source`), yet its crossing-arc tail-set `{.of 0, .of 1, .of 3}` is not an
antichain because `.of 1 < .of 3`. -/
theorem nPoset_correspondence2_not_antichain :
    let A : Set NPoset := {NPoset.of 0, NPoset.of 3}
    let C_A := antichainCut A
    let tailSet : Set NPoset := {x : NPoset | ∃ e ∈ C_A.arcs, e.1.1 = .node x}
    IsMaxAntichain (· ≤ ·) A ∧
      C_A.IsMinimal ∧
      (∀ e ∈ C_A.arcs, e.1.1 ≠ .source) ∧
      tailSet = {NPoset.of 0, NPoset.of 1, NPoset.of 3} ∧
      ¬ IsAntichain (· ≤ ·) tailSet := by
  intro A C_A tailSet
  have hmaxA : IsMaxAntichain (· ≤ ·) A := by simpa [A] using isMaxAntichain_nPoset_zero_three
  have hmin_0 : Minimal (fun _ : NPoset ↦ True) (NPoset.of 0) :=
    ⟨trivial, fun ⟨i⟩ _ hi0 ↦ by fin_cases i <;> revert hi0 <;> decide⟩
  have hmin_1 : Minimal (fun _ : NPoset ↦ True) (NPoset.of 1) :=
    ⟨trivial, fun ⟨i⟩ _ hi1 ↦ by fin_cases i <;> revert hi1 <;> decide⟩
  have hcov_02 : NPoset.of 0 ⋖ NPoset.of 2 := ⟨lt_of_le_of_ne NPoset.of_zero_le_two (by decide),
    fun ⟨i⟩ h0z hz2 ↦ by
      have h1 := h0z.le; have h1n := h0z.ne; have h2 := hz2.le; have h2n := hz2.ne
      fin_cases i <;> revert h1 h1n h2 h2n <;> decide⟩
  have hcov_12 : NPoset.of 1 ⋖ NPoset.of 2 := ⟨lt_of_le_of_ne NPoset.of_one_le_two (by decide),
    fun ⟨i⟩ h1z hz2 ↦ by
      have h1 := h1z.le; have h1n := h1z.ne; have h2 := hz2.le; have h2n := hz2.ne
      fin_cases i <;> revert h1 h1n h2 h2n <;> decide⟩
  have hcov_13 : NPoset.of 1 ⋖ NPoset.of 3 := ⟨lt_of_le_of_ne NPoset.of_one_le_three (by decide),
    fun ⟨i⟩ h1z hz3 ↦ by
      have h1 := h1z.le; have h1n := h1z.ne; have h2 := hz3.le; have h2n := hz3.ne
      fin_cases i <;> revert h1 h1n h2 h2n <;> decide⟩
  have hmax_2 : Maximal (fun _ : NPoset ↦ True) (NPoset.of 2) :=
    ⟨trivial, fun ⟨i⟩ _ h2z ↦ by fin_cases i <;> revert h2z <;> decide⟩
  have hmax_3 : Maximal (fun _ : NPoset ↦ True) (NPoset.of 3) :=
    ⟨trivial, fun ⟨i⟩ _ h3z ↦ by fin_cases i <;> revert h3z <;> decide⟩
  have hnot2 : .node (NPoset.of 2) ∉ C_A.left := by
    rw [node_mem_antichainCut_left_iff]; rintro ⟨a, rfl | rfl, h2a⟩ <;> revert h2a <;> decide
  have hno_src : ∀ e ∈ C_A.arcs, e.1.1 ≠ .source := by
    rintro ⟨⟨u, v⟩, huv⟩ heC hu
    dsimp at hu; subst hu
    rcases v with _ | _ | x
    · exact dilworthDigraph_not_adj_to_source .source huv
    · exact dilworthDigraph_not_adj_source_sink huv
    · have hvR := (STCut.mem_arcSet_iff.mp (STCut.mem_arcs_iff.mp heC)).2
      rw [C_A.mem_right_iff_notMem_left, node_mem_antichainCut_left_iff] at hvR
      fin_cases x
      · exact hvR ⟨NPoset.of 0, Or.inl rfl, le_rfl⟩
      · exact hvR ⟨NPoset.of 3, Or.inr rfl, NPoset.of_one_le_three⟩
      · exact absurd ((dilworthDigraph_adj_source_node.mp huv).2 trivial NPoset.of_zero_le_two)
          (by decide)
      · exact hvR ⟨NPoset.of 3, Or.inr rfl, le_rfl⟩
  have htail : tailSet = {NPoset.of 0, NPoset.of 1, NPoset.of 3} := by
    ext ⟨i⟩; fin_cases i
    · refine iff_of_true ⟨⟨(.node (NPoset.of 0), .node (NPoset.of 2)),
        dilworthDigraph_adj_node_node.mpr hcov_02⟩, ?_, rfl⟩ (by simp)
      rw [STCut.mem_arcs_iff, STCut.mem_arcSet_iff, C_A.mem_right_iff_notMem_left]
      exact ⟨node_mem_antichainCut_left_iff.mpr ⟨NPoset.of 0, Or.inl rfl, le_rfl⟩, hnot2⟩
    · refine iff_of_true ⟨⟨(.node (NPoset.of 1), .node (NPoset.of 2)),
        dilworthDigraph_adj_node_node.mpr hcov_12⟩, ?_, rfl⟩ (by simp)
      rw [STCut.mem_arcs_iff, STCut.mem_arcSet_iff, C_A.mem_right_iff_notMem_left]
      exact ⟨node_mem_antichainCut_left_iff.mpr ⟨NPoset.of 3, Or.inr rfl, NPoset.of_one_le_three⟩,
        hnot2⟩
    · refine iff_of_false (fun ⟨⟨⟨u, _⟩, _⟩, heC, hu⟩ ↦ ?_) (by decide)
      dsimp at hu; subst hu
      exact hnot2 (STCut.mem_arcSet_iff.mp (STCut.mem_arcs_iff.mp heC)).1
    · refine iff_of_true ⟨⟨(.node (NPoset.of 3), .sink),
        dilworthDigraph_adj_node_sink.mpr hmax_3⟩, ?_, rfl⟩ (by simp)
      rw [STCut.mem_arcs_iff, STCut.mem_arcSet_iff]
      exact ⟨node_mem_antichainCut_left_iff.mpr ⟨NPoset.of 3, Or.inr rfl, le_rfl⟩, C_A.sink_mem⟩
  have hmin_cut : C_A.IsMinimal := by
    rw [STCut.isMinimal_iff]
    rintro ⟨C', hssub⟩
    have hC'sub : C'.arcSet ⊆ C_A.arcSet := hssub.subset
    obtain ⟨e, heC, heC'⟩ := Set.exists_of_ssubset hssub
    let e02 : Arc (dilworthDigraph NPoset) :=
      ⟨(.node (NPoset.of 0), .node (NPoset.of 2)), dilworthDigraph_adj_node_node.mpr hcov_02⟩
    let e12 : Arc (dilworthDigraph NPoset) :=
      ⟨(.node (NPoset.of 1), .node (NPoset.of 2)), dilworthDigraph_adj_node_node.mpr hcov_12⟩
    let e3t : Arc (dilworthDigraph NPoset) :=
      ⟨(.node (NPoset.of 3), .sink), dilworthDigraph_adj_node_sink.mpr hmax_3⟩
    have he_cases : e = e02 ∨ e = e12 ∨ e = e3t := by
      rcases e with ⟨⟨u, v⟩, huv⟩
      cases u with
      | source => exact (hno_src _ (STCut.mem_arcs_iff.mpr heC) rfl).elim
      | sink => exact (dilworthDigraph_not_adj_sink v huv).elim
      | node x =>
        rcases x with ⟨i⟩; fin_cases i
        · cases v with
          | source => exact (dilworthDigraph_not_adj_to_source _ huv).elim
          | sink => exact absurd ((dilworthDigraph_adj_node_sink.mp huv).2 trivial
              NPoset.of_zero_le_two) (by decide)
          | node y =>
            rcases y with ⟨j⟩; fin_cases j
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.ne (by decide)
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.le (by decide)
            · exact Or.inl (Subtype.ext rfl)
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.le (by decide)
        · cases v with
          | source => exact (dilworthDigraph_not_adj_to_source _ huv).elim
          | sink => exact absurd ((dilworthDigraph_adj_node_sink.mp huv).2 trivial
              NPoset.of_one_le_two) (by decide)
          | node y =>
            rcases y with ⟨j⟩; fin_cases j
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.le (by decide)
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.ne (by decide)
            · exact Or.inr (Or.inl (Subtype.ext rfl))
            · exact False.elim
                ((C_A.mem_right_iff_notMem_left.mp (STCut.mem_arcSet_iff.mp heC).2)
                  (node_mem_antichainCut_left_iff.mpr ⟨NPoset.of 3, Or.inr rfl, le_rfl⟩))
        · exact (hnot2 (STCut.mem_arcSet_iff.mp heC).1).elim
        · cases v with
          | source => exact (dilworthDigraph_not_adj_to_source _ huv).elim
          | sink => exact Or.inr (Or.inr (Subtype.ext rfl))
          | node y =>
            rcases y with ⟨j⟩; fin_cases j
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.le (by decide)
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.le (by decide)
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.le (by decide)
            · exact absurd (dilworthDigraph_adj_node_node.mp huv).lt.ne (by decide)
    let Q := (dilworthDigraph NPoset).AdjHom
    rcases he_cases with rfl | rfl | rfl
    · let P : STPath (dilworthDigraph NPoset) .source .sink :=
        ⟨((((ArrowWalk.nil (DilworthVert.source : DilworthVert NPoset) :
            ArrowWalk Q .source .source).cons
            ⟨dilworthDigraph_adj_source_node.mpr hmin_0⟩).cons
            ⟨dilworthDigraph_adj_node_node.mpr hcov_02⟩).cons
            ⟨dilworthDigraph_adj_node_sink.mpr hmax_2⟩),
          (isAcyclic_dilworthDigraph NPoset).isPath_arrowWalk _⟩
      obtain ⟨⟨⟨u', v'⟩, hu'v'⟩, he'P, he'C'⟩ := P.inter_cut_nonempty C'
      have he'C := hC'sub he'C'
      rw [STPath.mem_arcSet_iff, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons,
        ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] at he'P
      simp only [List.nil_append, List.cons_append, List.mem_cons, Sigma.mk.injEq,
        List.not_mem_nil, or_false] at he'P
      rcases he'P with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hno_src _ (STCut.mem_arcs_iff.mpr he'C) rfl
      · cases h; exact heC' (by convert he'C')
      · cases h; exact hnot2 (STCut.mem_arcSet_iff.mp he'C).1
    · let P : STPath (dilworthDigraph NPoset) .source .sink :=
        ⟨((((ArrowWalk.nil (DilworthVert.source : DilworthVert NPoset) :
            ArrowWalk Q .source .source).cons
            ⟨dilworthDigraph_adj_source_node.mpr hmin_1⟩).cons
            ⟨dilworthDigraph_adj_node_node.mpr hcov_12⟩).cons
            ⟨dilworthDigraph_adj_node_sink.mpr hmax_2⟩),
          (isAcyclic_dilworthDigraph NPoset).isPath_arrowWalk _⟩
      obtain ⟨⟨⟨u', v'⟩, hu'v'⟩, he'P, he'C'⟩ := P.inter_cut_nonempty C'
      have he'C := hC'sub he'C'
      rw [STPath.mem_arcSet_iff, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons,
        ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] at he'P
      simp only [List.nil_append, List.cons_append, List.mem_cons, Sigma.mk.injEq,
        List.not_mem_nil, or_false] at he'P
      rcases he'P with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hno_src _ (STCut.mem_arcs_iff.mpr he'C) rfl
      · cases h; exact heC' (by convert he'C')
      · cases h; exact hnot2 (STCut.mem_arcSet_iff.mp he'C).1
    · let P : STPath (dilworthDigraph NPoset) .source .sink :=
        ⟨((((ArrowWalk.nil (DilworthVert.source : DilworthVert NPoset) :
            ArrowWalk Q .source .source).cons
            ⟨dilworthDigraph_adj_source_node.mpr hmin_1⟩).cons
            ⟨dilworthDigraph_adj_node_node.mpr hcov_13⟩).cons
            ⟨dilworthDigraph_adj_node_sink.mpr hmax_3⟩),
          (isAcyclic_dilworthDigraph NPoset).isPath_arrowWalk _⟩
      obtain ⟨⟨⟨u', v'⟩, hu'v'⟩, he'P, he'C'⟩ := P.inter_cut_nonempty C'
      have he'C := hC'sub he'C'
      rw [STPath.mem_arcSet_iff, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons,
        ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] at he'P
      simp only [List.nil_append, List.cons_append, List.mem_cons, Sigma.mk.injEq,
        List.not_mem_nil, or_false] at he'P
      rcases he'P with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hno_src _ (STCut.mem_arcs_iff.mpr he'C) rfl
      · cases h
        exact (C_A.mem_right_iff_notMem_left.mp (STCut.mem_arcSet_iff.mp he'C).2)
          (node_mem_antichainCut_left_iff.mpr ⟨NPoset.of 3, Or.inr rfl, le_rfl⟩)
      · cases h; exact heC' (by convert he'C')
  exact ⟨hmaxA, hmin_cut, hno_src, htail, fun hanti ↦ by
    rw [htail] at hanti
    exact hanti (by simp) (by simp) (by decide) NPoset.of_one_le_three⟩

end AuxiliaryFlowNetwork

/-! ### 4. Lattice-Weighted Bottleneck Dilworth and Exact `IsNFree` Characterization -/

section WeightedDilworth

/-- On a nonempty finite $N$-free poset `X`, the minimal maximal-chain transversals are precisely
the maximal antichains of `X`. -/
theorem minChainTransversalsFinset_eq_maxAntichainsFinset_of_isNFree
    {X : Type*} [PartialOrder X] [Finite X] [Nonempty X] (hX : IsNFree X) :
    minChainTransversalsFinset X = maxAntichainsFinset X := by
  ext A
  rw [mem_minChainTransversalsFinset_iff, mem_maxAntichainsFinset_iff]
  refine ⟨fun hmin ↦ ?_, fun hAmax ↦ ⟨fun c hc ↦
    hX.inter_nonempty_of_isMaxChain_of_isMaxAntichain hc hAmax, fun B hBtrans hBA ↦ ?_⟩⟩
  · obtain ⟨B, hBmax, hBA⟩ := hX.exists_isMaxAntichain_subset_of_forall_isMaxChain_inter hmin.prop
    let BF : Finset X := (Set.toFinite B).toFinset
    have hBF_coe : (BF : Set X) = B := Set.Finite.coe_toFinset _
    have hBF_sub : BF ≤ A := Finset.coe_subset.mp (hBF_coe.trans_subset hBA)
    have hA_eq : A = BF := le_antisymm (hmin.2 (fun c hc ↦ by
      rw [hBF_coe]; exact hX.inter_nonempty_of_isMaxChain_of_isMaxAntichain hc hBmax) hBF_sub)
      hBF_sub
    rwa [hA_eq, hBF_coe]
  · obtain ⟨C, hCmax, hCB⟩ := hX.exists_isMaxAntichain_subset_of_forall_isMaxChain_inter hBtrans
    have hC_eq_A : C = (A : Set X) :=
      hCmax.2 hAmax.isAntichain (hCB.trans (Finset.coe_subset.mpr hBA))
    exact Finset.coe_subset.mp (hC_eq_A ▸ hCB)

/-- **Lattice-Weighted Bottleneck Dilworth for Finite $N$-Free Posets**: for every nonempty finite
$N$-free partially ordered set `X`, distributive lattice `L`, and weight function `c : X → L`,
`⋁_{κ ∈ 𝒳} ⋀_{x ∈ κ} c(x) = ⋀_{A ∈ 𝒜} ⋁_{x ∈ A} c(x)`. -/
theorem lattice_weighted_dilworth_of_isNFree {X L : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    [DistribLattice L] (hX : IsNFree X) (c : X → L) :
    maxChainMinWeight c = minAntichainMaxWeight c := by
  rw [weighted_dilworth_transversal_duality c, minTransversalMaxWeight_def,
    minAntichainMaxWeight_def]
  have heq := minChainTransversalsFinset_eq_maxAntichainsFinset_of_isNFree hX
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun A _ ↦
    Finset.inf'_le (f := fun B : {B // B ∈ minChainTransversalsFinset X} ↦
      B.1.sup' (nonempty_of_mem_minChainTransversalsFinset B.2) c)
      (Finset.mem_attach _ ⟨A.1, heq.symm ▸ A.2⟩))
    ((Finset.le_inf'_iff _ _).mpr fun B _ ↦
    Finset.inf'_le (f := fun A : {A // A ∈ maxAntichainsFinset X} ↦
      A.1.sup' (nonempty_of_mem_maxAntichainsFinset A.2) c)
      (Finset.mem_attach _ ⟨B.1, heq ▸ B.2⟩))

/-- **Lattice-Weighted Bottleneck Dilworth for Finite Series–Parallel Posets**: series–parallel
formulation of `lattice_weighted_dilworth_of_isNFree`. -/
theorem lattice_weighted_dilworth_of_isSeriesParallel {X L : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] [DistribLattice L] (hX : IsSeriesParallel X) (c : X → L) :
    maxChainMinWeight c = minAntichainMaxWeight c :=
  lattice_weighted_dilworth_of_isNFree hX.isNFree c

/-- **Boolean Characterization of Lattice-Weighted Bottleneck Dilworth**: a nonempty finite poset
`X` is $N$-free if and only if `maxChainMinWeight c = minAntichainMaxWeight c` holds for all
`Bool`-valued weights `c : X → Bool`. -/
theorem lattice_weighted_dilworth_bool_iff_isNFree {X : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] :
    IsNFree X ↔ ∀ c : X → Bool, maxChainMinWeight c = minAntichainMaxWeight c := by
  refine ⟨fun hX c ↦ lattice_weighted_dilworth_of_isNFree hX c, fun hbool ↦ ?_⟩
  classical
  rw [isNFree_iff_maxChain_maxAntichain_blocker]
  refine ⟨fun κ A hκ hA ↦ by_contra fun hdisj ↦ ?_, fun t ht ↦ by_contra fun hno ↦ ?_⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hdisj
    let c : X → Bool := fun x ↦ decide (x ∉ A)
    have hlhs : maxChainMinWeight c = true := le_antisymm le_top <| by
      have hκF : (Set.toFinite κ).toFinset ∈ maxChainsFinset X :=
        mem_maxChainsFinset_iff.mpr (by simpa using hκ)
      refine le_trans ((Finset.le_inf'_iff _ _).mpr fun x hx ↦ ?_) (le_maxChainMinWeight c hκF)
      have hxnA : x ∉ A := fun hxA ↦ by
        have hmem : x ∈ κ ∩ A := ⟨(Set.Finite.mem_toFinset _).mp hx, hxA⟩
        rwa [hdisj] at hmem
      simp [c, hxnA]
    have hrhs : minAntichainMaxWeight c = false := le_antisymm (by
      have hAF : (Set.toFinite A).toFinset ∈ maxAntichainsFinset X :=
        mem_maxAntichainsFinset_iff.mpr (by simpa using hA)
      refine (minAntichainMaxWeight_le c hAF).trans ((Finset.sup'_le_iff _ _).mpr fun x hx ↦ ?_)
      simp [c, (Set.Finite.mem_toFinset _).mp hx]) bot_le
    exact absurd (hlhs.symm.trans ((hbool c).trans hrhs)) (by decide)
  · push Not at hno
    let c : X → Bool := fun x ↦ decide (x ∉ t)
    have hlhs : maxChainMinWeight c = false := le_antisymm (maxChainMinWeight_le_iff.mpr
      fun κ hκ ↦ by
        obtain ⟨x, hxκ, hxt⟩ := ht (κ : Set X) (mem_maxChainsFinset_iff.mp hκ)
        exact (decide_eq_false (not_not.mpr hxt) : c x = false) ▸ Finset.inf'_le c hxκ) bot_le
    have hrhs_true : true ≤ minAntichainMaxWeight c :=
      le_minAntichainMaxWeight_iff.mpr fun A hA ↦ by
        obtain ⟨x, hxA, hxnt⟩ :=
          Set.not_subset.mp (hno (A : Set X) (mem_maxAntichainsFinset_iff.mp hA))
        exact (decide_eq_true hxnt : c x = true) ▸ Finset.le_sup' c hxA
    rw [(hbool c).symm.trans hlhs] at hrhs_true
    exact absurd hrhs_true (by decide)

/-- **Exact Characterization of Universal Lattice-Weighted Bottleneck Dilworth**: a nonempty finite
partially ordered set `X` satisfies `maxChainMinWeight c = minAntichainMaxWeight c` for every
distributive lattice `L` and weight function `c : X → L` if and only if `X` is $N$-free. -/
theorem lattice_weighted_dilworth_forall_iff_isNFree.{u, v} {X : Type u} [PartialOrder X]
    [Finite X] [Nonempty X] :
    IsNFree X ↔
      ∀ ⦃L : Type v⦄ [DistribLattice L] (c : X → L),
        maxChainMinWeight c = minAntichainMaxWeight c := by
  refine ⟨fun hX _ _ c ↦ lattice_weighted_dilworth_of_isNFree hX c, fun hall ↦ ?_⟩
  refine lattice_weighted_dilworth_bool_iff_isNFree.mpr fun c ↦ ?_
  let φ : Bool → Set (ULift.{v, 0} PUnit) := fun b ↦ if b then Set.univ else ∅
  have hφ_sup : ∀ a b : Bool, φ (a ⊔ b) = φ a ⊔ φ b := by
    intro a b; cases a <;> cases b <;> simp [φ]
  have hφ_inf : ∀ a b : Bool, φ (a ⊓ b) = φ a ⊓ φ b := by
    intro a b; cases a <;> cases b <;> simp [φ]
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · have hmem : ULift.up PUnit.unit ∈ (Set.univ : Set (ULift.{v, 0} PUnit)) := trivial
      simp only [φ, Bool.false_eq_true, ↓reduceIte] at hab
      rw [← hab] at hmem
      exact hmem.elim
    · have hmem : ULift.up PUnit.unit ∈ (Set.univ : Set (ULift.{v, 0} PUnit)) := trivial
      simp only [φ, Bool.false_eq_true, ↓reduceIte] at hab
      rw [hab] at hmem
      exact hmem.elim
    · rfl
  have hlhs : maxChainMinWeight (φ ∘ c) = φ (maxChainMinWeight c) := by
    rw [maxChainMinWeight_def, maxChainMinWeight_def,
      Finset.apply_sup'_eq_sup'_comp (maxChainsFinset_nonempty X).attach φ hφ_sup]
    refine Finset.sup'_congr (maxChainsFinset_nonempty X).attach rfl fun κ _ ↦ ?_
    exact (Finset.apply_inf'_eq_inf'_comp (nonempty_of_mem_maxChainsFinset κ.2) φ hφ_inf).symm
  have hrhs : minAntichainMaxWeight (φ ∘ c) = φ (minAntichainMaxWeight c) := by
    rw [minAntichainMaxWeight_def, minAntichainMaxWeight_def,
      Finset.apply_inf'_eq_inf'_comp (maxAntichainsFinset_nonempty X).attach φ hφ_inf]
    refine Finset.inf'_congr (maxAntichainsFinset_nonempty X).attach rfl fun A _ ↦ ?_
    exact (Finset.apply_sup'_eq_sup'_comp (nonempty_of_mem_maxAntichainsFinset A.2) φ hφ_sup).symm
  exact hφ_inj (hlhs.symm.trans ((hall (φ ∘ c)).trans hrhs))

end WeightedDilworth

end Papers.arxiv_2410_00315
end
