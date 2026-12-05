module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.Pseudoexpectation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Sink-of-Line`, `PPADS^{dt}`, and `ℤ`-Sherali–Adams Equivalence & Duality

This module formalizes the proof-complexity backbone of Section 6.1 of
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604):

## Main definitions

* `sinkOfLineRel`, `sinkOfLineFamily`, `PPADSdt`: the `Sink-of-Line` (`SoL`) total search problem
  and the query complexity class `PPADS^{dt}`.
* `RealSAProof`, `ZSheraliAdamsProof`, `HasPolyLogZSA`: real and integer (`ℤ`-Sherali–Adams)
  proofs of totality for a query search problem `R`.

## Main results

* `isTotal_sinkOfLineRel`: totality of `Sink-of-Line` for every `N ≥ 1`.
* `card_conjunction_deg_le`: at most `(2 * n + 1) ^ d` conjunctions over `Fin n` have degree `≤ d`.
* `mem_PPADSdt_iff_hasPolyLogZSA`: **Theorem `thm:sa-theorem`** (`main.tex:1418`, Göös et al.
  2022), `R ∈ PPADS^{dt}` if and only if `R` admits `poly(log n)`-degree, `2^{poly(log n)}`-weight
  `ℤ`-Sherali–Adams proofs of totality.
* `exists_epsNonwitnessing_of_no_realSA`, `zSA_of_realSA`, `exists_epsNonwitnessing_of_no_zSA`:
  **Theorem `thm:HKT24`** (`main.tex:1426`, Hubáček–Khaniki–Thapen 2024), proved unconditionally
  elementary multilinear rounding.
* `exists_epsNonwitnessing_of_not_mem_PPADSdt`: asymptotic corollary supplying arbitrarily high
  polylog-degree, `2^{-polylog}`-nonwitnessing pseudoexpectations for any `R ∉ PPADS^{dt}`.
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString


/-! ### `Fintype` and Cardinality Bound for Low-Degree Conjunctions -/

/-- `Fintype` instance for `Conjunction ι` on any finite decidable variable set `ι`. -/
noncomputable instance Conjunction.instFintype {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Fintype (Conjunction ι) := by
  classical
  exact Fintype.ofEquiv { p : Finset ι × Finset ι // Disjoint p.1 p.2 }
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun C => ⟨(C.pos, C.neg), C.disj⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Encoding a degree-`≤ d` conjunction over `Fin n` into `Fin d → Option (Fin n × Bool)` by
sorting its variables and recording each variable's sign. -/
private def encodeConj {n d : ℕ} (C : { C : Conjunction (Fin n) // C.deg ≤ d }) :
    Fin d → Option (Fin n × Bool) :=
  let L := C.1.vars.sort (· ≤ ·)
  fun k =>
    if hk : k.val < L.length then
      some (L[k.val], decide (L[k.val] ∈ C.1.pos))
    else none

private theorem encodeConj_injective {n d : ℕ} :
    Function.Injective (encodeConj (n := n) (d := d)) := by
  intro C₁ C₂ heq
  have hmem_pos : ∀ (C : { C : Conjunction (Fin n) // C.deg ≤ d }) (i : Fin n),
      i ∈ C.1.pos ↔ ∃ k : Fin d, encodeConj C k = some (i, true) := by
    intro C i
    let L := C.1.vars.sort (· ≤ ·)
    have hlen : L.length ≤ d := by
      dsimp only [L]; rw [Finset.length_sort, C.1.card_vars]; exact C.2
    constructor
    · intro hi
      have hiv : i ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_union_left _ hi)
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hiv
      refine ⟨⟨k, lt_of_lt_of_le hk hlen⟩, ?_⟩
      change (if h : k < L.length then some (L[k], decide (L[k] ∈ C.1.pos)) else none) =
        some (i, true)
      simp only [hk, ↓reduceDIte, hget, hi, decide_true]
    · rintro ⟨k, hk⟩
      unfold encodeConj at hk
      split_ifs at hk with hlt
      · simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hk
        rw [← hk.1]; exact hk.2
  have hmem_neg : ∀ (C : { C : Conjunction (Fin n) // C.deg ≤ d }) (i : Fin n),
      i ∈ C.1.neg ↔ ∃ k : Fin d, encodeConj C k = some (i, false) := by
    intro C i
    let L := C.1.vars.sort (· ≤ ·)
    have hlen : L.length ≤ d := by
      dsimp only [L]; rw [Finset.length_sort, C.1.card_vars]; exact C.2
    constructor
    · intro hi
      have hiv : i ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_union_right _ hi)
      have hnp : i ∉ C.1.pos := Finset.disjoint_right.mp C.1.disj hi
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hiv
      refine ⟨⟨k, lt_of_lt_of_le hk hlen⟩, ?_⟩
      change (if h : k < L.length then some (L[k], decide (L[k] ∈ C.1.pos)) else none) =
        some (i, false)
      simp only [hk, ↓reduceDIte, hget, hnp, decide_false]
    · rintro ⟨k, hk⟩
      unfold encodeConj at hk
      split_ifs at hk with hlt
      · simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_false_iff_not] at hk
        have hv : L[k.val] ∈ C.1.vars :=
          (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hlt)
        rw [← hk.1]
        rcases Finset.mem_union.mp hv with hp | hn
        · exact False.elim (hk.2 hp)
        · exact hn
  apply Subtype.ext
  apply Conjunction.ext
  · ext i; rw [hmem_pos C₁, hmem_pos C₂, heq]
  · ext i; rw [hmem_neg C₁, hmem_neg C₂, heq]

/-- At most `(2 * n + 1) ^ d` conjunctions over `Fin n` have degree at most `d`. -/
theorem card_conjunction_deg_le (n d : ℕ) :
    Fintype.card { C : Conjunction (Fin n) // C.deg ≤ d } ≤ (2 * n + 1) ^ d := by
  classical
  have h := Fintype.card_le_of_injective (encodeConj (n := n) (d := d)) encodeConj_injective
  have hcard : Fintype.card (Fin d → Option (Fin n × Bool)) = (2 * n + 1) ^ d := by
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    congr 1; ring
  exact h.trans_eq hcard

/-! ### Monomial Basis Expansion of Conjunctions -/

/-- Multilinear monomial expansion of a conjunction `C`:
`C.toPoly = ∑ A ∈ C.neg.powerset, (-1) ^ |A| • monomial ℝ (C.pos ∪ A)`. -/
theorem conjunction_toPoly_eq_sum_monomial {ι : Type*} [DecidableEq ι] (C : Conjunction ι) :
    C.toPoly = ∑ A ∈ C.neg.powerset, ((-1 : ℝ) ^ A.card) • monomial ℝ (C.pos ∪ A) := by
  funext x
  rw [Conjunction.toPoly_apply, Finset.sum_apply]
  have hneg : ∏ j ∈ C.neg, (1 - bitVal ℝ (x j)) =
      ∑ A ∈ C.neg.powerset, (-1 : ℝ) ^ A.card * ∏ j ∈ A, bitVal ℝ (x j) := by
    have h1 := Finset.prod_one_add (f := fun j => - bitVal ℝ (x j)) C.neg
    have h2 : (∏ j ∈ C.neg, (1 - bitVal ℝ (x j))) = ∏ j ∈ C.neg, (1 + (- bitVal ℝ (x j))) :=
      Finset.prod_congr rfl fun _ _ => sub_eq_add_neg _ _
    rw [h2, h1]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_neg]
  rw [hneg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hdisj : Disjoint C.pos A := Disjoint.mono_right (Finset.mem_powerset.mp hA) C.disj
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [monomial, Finset.prod_union hdisj]
  ring

/-- Monomial basis `{monomial ℝ S | S.card ≤ d}` of `lowDegree ℝ ι d` with an exposed evaluation
lemma `monomialBasis_apply`. -/
noncomputable def monomialBasis {ι : Type*} (d : ℕ) :
    Module.Basis { S : Finset ι // S.card ≤ d } ℝ (lowDegree ℝ ι d) :=
  Module.Basis.mk
    (v := fun S : { S : Finset ι // S.card ≤ d } =>
      ⟨monomial ℝ S.1, monomial_mem_lowDegree S.2⟩)
    (LinearIndependent.of_comp (lowDegree ℝ ι d).subtype (linearIndependent_monomial (ι := ι) d))
    (by
      intro ⟨f, hf⟩ _
      have hspan : Submodule.span ℝ (Set.range fun S : { S : Finset ι // S.card ≤ d } =>
          (⟨monomial ℝ S.1, monomial_mem_lowDegree S.2⟩ : lowDegree ℝ ι d)) = ⊤ := by
        rw [eq_top_iff]
        intro ⟨p, hp⟩ _
        unfold lowDegree at hp
        refine Submodule.span_induction (p := fun q hq =>
          (⟨q, hq⟩ : lowDegree ℝ ι d) ∈ Submodule.span ℝ (Set.range fun S :
            { S : Finset ι // S.card ≤ d } =>
            (⟨monomial ℝ S.1, monomial_mem_lowDegree S.2⟩ : lowDegree ℝ ι d))) ?_ ?_ ?_ ?_ hp
        · rintro q ⟨S, hSd, rfl⟩
          exact Submodule.subset_span ⟨⟨S, hSd⟩, rfl⟩
        · exact Submodule.zero_mem _
        · intro x y hx hy ihx ihy
          exact Submodule.add_mem _ ihx ihy
        · intro a x hx ihx
          exact Submodule.smul_mem _ a ihx
      rw [hspan]; trivial)

theorem monomialBasis_apply {ι : Type*} (d : ℕ)
    (S : { S : Finset ι // S.card ≤ d }) :
    (monomialBasis d S).1 = monomial ℝ S.1 := by
  classical
  simp [monomialBasis]

theorem finsupp_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hcs ih => rw [Finset.sum_insert hcs, Finset.sum_insert hcs, Finsupp.add_apply, ih]

/-- Explicit coordinate of a degree-`≤ d` conjunction `C` in `monomialBasis d`. -/
theorem lowDegreeBasis_repr_conjunction {ι : Type*} [DecidableEq ι] {d : ℕ}
    (C : Conjunction ι) (hC : C.deg ≤ d) (S : { S : Finset ι // S.card ≤ d }) :
    (monomialBasis d).repr ⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩ S =
      if C.pos ⊆ S.1 ∧ S.1 ⊆ C.vars then (-1 : ℝ) ^ (S.1 \ C.pos).card else 0 := by
  classical
  have hsub_deg : ∀ A ∈ C.neg.powerset, (C.pos ∪ A).card ≤ d := fun A hA => by
    calc (C.pos ∪ A).card ≤ C.pos.card + A.card := Finset.card_union_le _ _
      _ ≤ C.pos.card + C.neg.card :=
          Nat.add_le_add_left (Finset.card_le_card (Finset.mem_powerset.mp hA)) _
      _ ≤ d := hC
  have hvec : (⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩ : lowDegree ℝ ι d) =
      ∑ A ∈ C.neg.powerset.attach,
        ((-1 : ℝ) ^ A.1.card) • monomialBasis d ⟨C.pos ∪ A.1, hsub_deg A.1 A.2⟩ := by
    ext x
    change C.toPoly x = _
    rw [Submodule.coe_sum, Finset.sum_apply, conjunction_toPoly_eq_sum_monomial, Finset.sum_apply]
    symm
    rw [← Finset.sum_attach (s := C.neg.powerset)]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [monomialBasis_apply]
  rw [hvec, map_sum, finsupp_sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases hcond : C.pos ⊆ S.1 ∧ S.1 ⊆ C.vars
  · simp only [hcond, and_self, ↓reduceIte]
    let A₀ : Finset ι := S.1 \ C.pos
    have hA₀_sub : A₀ ⊆ C.neg := by
      intro i hi
      obtain ⟨hiS, hip⟩ := Finset.mem_sdiff.mp hi
      rcases Finset.mem_union.mp (hcond.2 hiS) with h | h
      · exact False.elim (hip h)
      · exact h
    have hA₀_mem : A₀ ∈ C.neg.powerset := Finset.mem_powerset.mpr hA₀_sub
    have hA₀_eq : C.pos ∪ A₀ = S.1 := Finset.union_sdiff_of_subset hcond.1
    rw [Finset.sum_eq_single ⟨A₀, hA₀_mem⟩]
    · have hsub : (⟨C.pos ∪ A₀, hsub_deg A₀ hA₀_mem⟩ : { T : Finset ι // T.card ≤ d }) = S :=
        Subtype.ext hA₀_eq
      simp only [hsub, ↓reduceIte, mul_one, A₀]
    · intro ⟨A, hA⟩ _ hne
      have hne' : (⟨C.pos ∪ A, hsub_deg A hA⟩ : { T : Finset ι // T.card ≤ d }) ≠ S := by
        intro heq
        apply hne
        apply Subtype.ext
        have hu : C.pos ∪ A = S.1 := congrArg Subtype.val heq
        have hdisj : Disjoint C.pos A := Disjoint.mono_right (Finset.mem_powerset.mp hA) C.disj
        calc A = (C.pos ∪ A) \ C.pos := (Finset.union_sdiff_cancel_left hdisj).symm
          _ = A₀ := by rw [hu]
      simp only [hne', ↓reduceIte, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨A, hA⟩ _ => ?_
    have hne : (⟨C.pos ∪ A, hsub_deg A hA⟩ : { T : Finset ι // T.card ≤ d }) ≠ S := by
      intro heq
      have hu : C.pos ∪ A = S.1 := congrArg Subtype.val heq
      apply hcond
      refine ⟨hu ▸ Finset.subset_union_left, ?_⟩
      rw [← hu]
      exact Finset.union_subset_union_right (Finset.mem_powerset.mp hA)
    simp only [hne, ↓reduceIte, mul_zero]

/-- Exact multilinear identity for `1 - monomial ℝ S`:
`1 = monomial ℝ S + ∑_{α ≠ 1^S} C_{S, α}`. -/
theorem one_eq_monomial_add_sum_conj {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (1 : (ι → Bool) → ℝ) = monomial ℝ S +
      ∑ P ∈ S.powerset.erase S,
        (⟨P, S \ P, Finset.disjoint_sdiff⟩ : Conjunction ι).toPoly := by
  funext x
  simp only [Pi.one_apply, Pi.add_apply, Finset.sum_apply, monomial_apply]
  have hpart : ∀ P ∈ S.powerset,
      (⟨P, S \ P, Finset.disjoint_sdiff⟩ : Conjunction ι).toPoly x =
        if P = S.filter (fun i => x i = true) then (1 : ℝ) else 0 := by
    intro P hP
    rw [Conjunction.toPoly_eq_ite]
    have hsat : (⟨P, S \ P, Finset.disjoint_sdiff⟩ : Conjunction ι).Satisfies x ↔
        P = S.filter (fun i => x i = true) := by
      have hPS : P ⊆ S := Finset.mem_powerset.mp hP
      constructor
      · rintro ⟨hp, hn⟩
        ext i
        simp only [Finset.mem_filter]
        constructor
        · intro hi; exact ⟨hPS hi, hp i hi⟩
        · rintro ⟨hiS, hxi⟩
          by_contra hip
          have := hn i (Finset.mem_sdiff.mpr ⟨hiS, hip⟩)
          rw [hxi] at this; cases this
      · intro heq
        subst heq
        refine ⟨fun i hi => (Finset.mem_filter.mp hi).2, fun j hj => ?_⟩
        obtain ⟨hjS, hjn⟩ := Finset.mem_sdiff.mp hj
        simp only [Finset.mem_filter, hjS, true_and] at hjn
        cases h : x j <;> simp_all
    by_cases h : P = S.filter (fun i => x i = true)
    · have h1 := hsat.mpr h
      simp only [h1, ↓reduceIte]
      simp only [h, ↓reduceIte]
    · have h1 := mt hsat.mp h
      simp only [h1, ↓reduceIte]
      simp only [h, ↓reduceIte]
  have hfilt_mem : S.filter (fun i => x i = true) ∈ S.powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hsum_all : ∑ P ∈ S.powerset,
      (⟨P, S \ P, Finset.disjoint_sdiff⟩ : Conjunction ι).toPoly x = 1 := by
    rw [Finset.sum_congr rfl hpart, Finset.sum_ite_eq' S.powerset]
    simp [hfilt_mem]
  have hS_term : (⟨S, S \ S, Finset.disjoint_sdiff⟩ : Conjunction ι).toPoly x =
      if ∀ i ∈ S, x i = true then (1 : ℝ) else 0 := by
    rw [Conjunction.toPoly_eq_ite]
    simp [Conjunction.satisfies_iff]
  rw [← hS_term,
    Finset.add_sum_erase S.powerset
      (fun P => (⟨P, S \ P, Finset.disjoint_sdiff⟩ : Conjunction ι).toPoly x)
      (Finset.mem_powerset_self S)]
  exact hsum_all.symm

/-! ### `Sink-of-Line` (`SoL`) and `PPADS^{dt}` -/

/-- Decode the successor pointer of node `u : Fin N` in a `Sink-of-Line` instance. -/
@[expose] def decodeSolSucc {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Fin N :=
  decodeFin N hN fun b => x (finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b)))

theorem decodeSolSucc_apply {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) :
    decodeSolSucc hN x u =
      decodeFin N hN fun b => x (finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) := rfl

/-- Decode the predecessor pointer of node `u : Fin N` in a `Sink-of-Line` instance. -/
@[expose] def decodeSolPred {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Fin N :=
  decodeFin N hN fun b => x (finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b)))

theorem decodeSolPred_apply {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) :
    decodeSolPred hN x u =
      decodeFin N hN fun b => x (finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))) := rfl

/-- Directed edge `u → v` in `Sink-of-Line`: distinct nodes with matching successor and
predecessor pointers (`succ u = v` and `pred v = u`). -/
@[expose] def solHasEdge {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u v : Fin N) : Prop :=
  u ≠ v ∧ decodeSolSucc hN x u = v ∧ decodeSolPred hN x v = u

/-- Node `u` has an outgoing edge in `Sink-of-Line`. -/
@[expose] def solHasOut {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Prop :=
  solHasEdge hN x u (decodeSolSucc hN x u)

/-- Node `u` has an incoming edge in `Sink-of-Line`. -/
@[expose] def solHasIn {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Prop :=
  solHasEdge hN x (decodeSolPred hN x u) u

/-- Node `u` is a source in `Sink-of-Line` (`in-deg = 0`, `out-deg = 1`). -/
@[expose] def solIsSource {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Prop :=
  ¬ solHasIn hN x u ∧ solHasOut hN x u

/-- Node `u` is a sink in `Sink-of-Line` (`in-deg = 1`, `out-deg = 0`). -/
@[expose] def solIsSink {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Prop :=
  solHasIn hN x u ∧ ¬ solHasOut hN x u

/-- The `Sink-of-Line` (`SoL_N`) query total search problem: find either the distinguished node
`0` if it is not a source, or a proper sink `u ≠ 0`. -/
@[expose] def sinkOfLineRel (N : ℕ) (hN : 0 < N) :
    QueryRel (Fin (N * (2 * bitWidth N))) (Fin N) :=
  fun x u => (u = ⟨0, hN⟩ ∧ ¬ solIsSource hN x ⟨0, hN⟩) ∨ (u ≠ ⟨0, hN⟩ ∧ solIsSink hN x u)

/-- Handshaking / flow conservation for `Sink-of-Line`: the number of nodes with an outgoing edge
equals the number of nodes with an incoming edge. -/
theorem card_solHasOut_eq_card_solHasIn {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) :
    Nat.card { u : Fin N // solHasOut hN x u } = Nat.card { v : Fin N // solHasIn hN x v } := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  refine Finset.card_bij (fun u _ => decodeSolSucc hN x u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hne, _, hpred⟩ := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, rfl⟩
    · rw [hpred]; exact hne
    · rw [hpred]
  · intro u₁ hu₁ u₂ hu₂ heq
    have hp1 := (Finset.mem_filter.mp hu₁).2.2.2
    have hp2 := (Finset.mem_filter.mp hu₂).2.2.2
    rw [heq] at hp1
    exact hp1.symm.trans hp2
  · intro v hv
    obtain ⟨hne, hsucc, hpred⟩ := (Finset.mem_filter.mp hv).2
    refine ⟨decodeSolPred hN x v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, rfl, ?_⟩, hsucc⟩
    · rw [hsucc]; exact hne
    · rw [hsucc]

/-- Totality of `Sink-of-Line` for every `N ≥ 1`. -/
theorem isTotal_sinkOfLineRel {N : ℕ} (hN : 0 < N) : IsTotal (sinkOfLineRel N hN) := by
  classical
  intro x
  by_cases hsrc : solIsSource hN x ⟨0, hN⟩
  · by_contra hno
    push Not at hno
    have hno_sink : ∀ u : Fin N, u ≠ ⟨0, hN⟩ → ¬ solIsSink hN x u := fun u hu h =>
      hno u (Or.inr ⟨hu, h⟩)
    let Sout := Finset.univ.filter fun u : Fin N => solHasOut hN x u
    let Sin := Finset.univ.filter fun u : Fin N => solHasIn hN x u
    have hsub : Sin ⊆ Sout.erase ⟨0, hN⟩ := by
      intro u hu
      have hin : solHasIn hN x u := (Finset.mem_filter.mp hu).2
      have hu0 : u ≠ ⟨0, hN⟩ := fun heq => hsrc.1 (heq ▸ hin)
      have hout : solHasOut hN x u := by
        by_contra hnot
        exact hno_sink u hu0 ⟨hin, hnot⟩
      exact Finset.mem_erase.mpr ⟨hu0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩⟩
    have h0out : ⟨0, hN⟩ ∈ Sout := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc.2⟩
    have hlt : Sin.card < Sout.card := by
      calc Sin.card ≤ (Sout.erase ⟨0, hN⟩).card := Finset.card_le_card hsub
        _ < Sout.card := Finset.card_erase_lt_of_mem h0out
    have heq : Sout.card = Sin.card := by
      have h := card_solHasOut_eq_card_solHasIn hN x
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype] at h
    omega
  · exact ⟨⟨0, hN⟩, Or.inl ⟨rfl, hsrc⟩⟩

/-- The `Sink-of-Line` query total search family on `2 ^ n` vertices. -/
@[expose] def sinkOfLineFamily : SearchFamily where
  inputLen n := 2 ^ n * (2 * bitWidth (2 ^ n))
  Out n := Fin (2 ^ n)
  rel n := sinkOfLineRel (2 ^ n) (Nat.two_pow_pos n)
  total n := isTotal_sinkOfLineRel (Nat.two_pow_pos n)

theorem sinkOfLineFamily_inputLen (n : ℕ) :
    sinkOfLineFamily.inputLen n = 2 ^ n * (2 * bitWidth (2 ^ n)) := rfl

theorem sinkOfLineFamily_rel (n : ℕ) :
    sinkOfLineFamily.rel n = sinkOfLineRel (2 ^ n) (Nat.two_pow_pos n) := rfl

/-- Complexity class `PPADS^{dt}`: query total search problems `poly(log n)`-reducible to
`Sink-of-Line`. -/
@[expose] def PPADSdt : Set SearchFamily :=
  { R | PolyLogRed R sinkOfLineFamily }

/-! ### Real and Integer (`ℤ`) Sherali–Adams Proofs of Totality -/

/-- A degree-`d` real Sherali–Adams proof of totality for `R` with witnessing `ℓ₁`-weight `≤ W`:
`1 + ∑_D μ_D D = ∑_{C wit} λ_C C` with `μ_D ≥ 0`, `λ_C ≥ 0`, and `∑ λ_C ≤ W`. -/
structure RealSAProof {ι O : Type*} [Fintype ι] [DecidableEq ι]
    (R : QueryRel ι O) (d : ℕ) (W : ℝ) where
  /-- Nonnegative weights on degree-`≤ d` conjunctions (`J`). -/
  junta : { C : Conjunction ι // C.deg ≤ d } → ℝ
  /-- Nonnegative weights on degree-`≤ d` witnessing conjunctions (`J_ℓ C_ℓ`). -/
  wit : { C : Conjunction ι // C.deg ≤ d } → ℝ
  junta_nonneg : ∀ D, 0 ≤ junta D
  wit_nonneg : ∀ C, 0 ≤ wit C
  wit_support : ∀ C, wit C ≠ 0 → C.1.Witnesses R
  weight_le : ∑ C, wit C ≤ W
  identity : ∀ x : ι → Bool,
    1 + ∑ D, junta D * D.1.toPoly x = ∑ C, wit C * C.1.toPoly x

/-- A degree-`d`, magnitude-`W` `ℤ`-Sherali–Adams proof of totality for `R` (`main.tex:1407`):
`1 + ∑_D μ_D D = ∑_{C wit} λ_C C` with `μ_D, λ_C ∈ ℕ` and `μ_D, λ_C ≤ W`. -/
structure ZSheraliAdamsProof {ι O : Type*} [Fintype ι] [DecidableEq ι]
    (R : QueryRel ι O) (d W : ℕ) where
  /-- Nonnegative integer coefficients on degree-`≤ d` conjunctions (`J`). -/
  junta : { C : Conjunction ι // C.deg ≤ d } → ℕ
  /-- Nonnegative integer coefficients on degree-`≤ d` witnessing conjunctions. -/
  wit : { C : Conjunction ι // C.deg ≤ d } → ℕ
  wit_support : ∀ C, wit C ≠ 0 → C.1.Witnesses R
  junta_le : ∀ D, junta D ≤ W
  wit_le : ∀ C, wit C ≤ W
  identity : ∀ x : ι → Bool,
    (1 : ℝ) + ∑ D, (junta D : ℝ) * D.1.toPoly x = ∑ C, (wit C : ℝ) * C.1.toPoly x

/-- A search family `R` admits `poly(log n)`-degree, `2^{poly(log n)}`-magnitude
`ℤ`-Sherali–Adams proofs of totality (`main.tex:1421`). -/
@[expose] def HasPolyLogZSA (R : SearchFamily) : Prop :=
  ∃ C c : ℕ, ∀ n,
    let L := logSize (R.inputLen n)
    Nonempty (ZSheraliAdamsProof (R.rel n) (C * L ^ c + C) (2 ^ (C * L ^ c + C)))

/-! ### Theorem `thm:sa-theorem` Direction 1: `PPADS^{dt} → ℤ-SA` -/

/-- Querying the successor pointer of node `u` in `Sink-of-Line`. -/
private def querySolSuccTree {N : ℕ} (hN : 0 < N) (u : Fin N) :
    DecisionTree (Fin (N * (2 * bitWidth N))) (Fin N) :=
  dtQueryList
    (fun a => decodeFin N hN fun b => a (finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))))
    ((List.finRange (bitWidth N)).map fun b =>
      finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b)))
    (fun _ => false)

/-- Querying the predecessor pointer of node `u` in `Sink-of-Line`. -/
private def querySolPredTree {N : ℕ} (hN : 0 < N) (u : Fin N) :
    DecisionTree (Fin (N * (2 * bitWidth N))) (Fin N) :=
  dtQueryList
    (fun a => decodeFin N hN fun b => a (finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))))
    ((List.finRange (bitWidth N)).map fun b =>
      finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b)))
    (fun _ => false)

private theorem eval_querySolSuccTree {N : ℕ} (hN : 0 < N) (u : Fin N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) :
    (querySolSuccTree hN u).eval x = decodeSolSucc hN x u := by
  unfold querySolSuccTree decodeSolSucc
  rw [eval_dtQueryList]
  congr 1; funext b
  have hmem : finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b)) ∈
      (List.finRange (bitWidth N)).map fun b' =>
        finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b')) :=
    List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
  simp [hmem]

private theorem eval_querySolPredTree {N : ℕ} (hN : 0 < N) (u : Fin N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) :
    (querySolPredTree hN u).eval x = decodeSolPred hN x u := by
  unfold querySolPredTree decodeSolPred
  rw [eval_dtQueryList]
  congr 1; funext b
  have hmem : finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b)) ∈
      (List.finRange (bitWidth N)).map fun b' =>
        finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b')) :=
    List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
  simp [hmem]

private theorem depth_querySolSuccTree {N : ℕ} (hN : 0 < N) (u : Fin N) :
    (querySolSuccTree hN u).depth = bitWidth N := by
  unfold querySolSuccTree
  rw [depth_dtQueryList, List.length_map, List.length_finRange]

private theorem depth_querySolPredTree {N : ℕ} (hN : 0 < N) (u : Fin N) :
    (querySolPredTree hN u).depth = bitWidth N := by
  unfold querySolPredTree
  rw [depth_dtQueryList, List.length_map, List.length_finRange]

/-- Sequential composition of two decision trees: run `T₁`, then pass its output to `T₂`. -/
private def dtSeq {ι α β : Type*} :
    DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, f => f a
  | .node i t₀ t₁, f => .node i (dtSeq t₀ f) (dtSeq t₁ f)

private theorem eval_dtSeq {ι α β : Type*} (T : DecisionTree ι α) (f : α → DecisionTree ι β)
    (x : ι → Bool) : (dtSeq T f).eval x = (f (T.eval x)).eval x := by
  induction T with
  | leaf a => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    dsimp only [dtSeq, DecisionTree.eval]
    cases x i <;> [exact ih₀; exact ih₁]

private theorem depth_dtSeq_le {ι α β : Type*} (T : DecisionTree ι α) (f : α → DecisionTree ι β)
    (B : ℕ) (hB : ∀ a, (f a).depth ≤ B) : (dtSeq T f).depth ≤ T.depth + B := by
  induction T with
  | leaf a => simpa [dtSeq] using hB a
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtSeq, DecisionTree.depth]
    omega

/-- Pointwise partition of unity for `treeLeavesAux`: for every `x`,
`∑_{p ∈ treeLeavesAux C T} p.1.toPoly x = C.toPoly x`. -/
private theorem sum_treeLeavesAux_toPoly {ι β : Type*} [DecidableEq ι]
    (C : Conjunction ι) (T : DecisionTree ι β) (x : ι → Bool) :
    ((treeLeavesAux C T).map fun p => p.1.toPoly x).sum = C.toPoly x := by
  induction T generalizing C with
  | leaf b => simp [treeLeavesAux_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [treeLeavesAux_node]
    split_ifs with hip hin
    · exact ih₁ C
    · exact ih₀ C
    · rw [List.map_append, List.sum_append, ih₀, ih₁]
      exact congrFun (C.toPoly_extend_add i _) x

/-- Pointwise indicator of `(T.eval x = b)` via leaf conjunctions of `treeLeaves T`. -/
private theorem sum_treeLeaves_filter_toPoly {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (T : DecisionTree ι β) (b : β) (x : ι → Bool) :
    (((treeLeaves T).filter fun p => decide (p.2 = b)).map fun p => p.1.toPoly x).sum =
      if T.eval x = b then (1 : ℝ) else 0 := by
  have h1 : (((treeLeaves T).filter fun p => decide (p.2 = b)).map fun p => p.1.toPoly x).sum =
      ((treeLeaves T).map fun p => if p.2 = b then p.1.toPoly x else 0).sum := by
    induction (treeLeaves T) with
    | nil => simp
    | cons p ps ih =>
      by_cases hpb : p.2 = b
      · simp [hpb, ih]
      · simp [hpb, ih]
  rw [h1]
  have h2 : ∀ p ∈ treeLeaves T,
      (if p.2 = b then p.1.toPoly x else 0) =
        (if T.eval x = b then p.1.toPoly x else 0) := by
    intro p hp
    rw [Conjunction.toPoly_eq_ite]
    by_cases hsat : p.1.Satisfies x
    · have hev := treeLeaves_eval T p hp x hsat
      simp [hsat, hev]
    · simp [hsat]
  have hmap : ((treeLeaves T).map fun p => if p.2 = b then p.1.toPoly x else 0) =
      (treeLeaves T).map fun p => if T.eval x = b then p.1.toPoly x else 0 :=
    List.map_congr_left h2
  rw [hmap]
  by_cases hev : T.eval x = b
  · simp only [hev, ↓reduceIte]
    have hsum := sum_treeLeavesAux_toPoly Conjunction.one T x
    simpa [treeLeaves_eq_aux, Conjunction.toPoly_one] using hsum
  · simp only [hev, ↓reduceIte]
    have : ∀ (L : List (Conjunction ι × β)), (L.map fun _ => (0 : ℝ)).sum = 0 := by
      intro L; induction L with | nil => simp | cons _ _ _ => simp
    exact this _

/-- Finite `PPADS → ℤ-SA` conversion: any depth-`d` reduction from `R` to `Sink-of-Line` on `N`
nodes yields a `ℤ`-Sherali–Adams proof of degree `4 * d * bitWidth N + d` and max coefficient
`≤ 2 * N`. -/
theorem zSA_of_sinkOfLine_reduction {ι O : Type*} [Fintype ι] [DecidableEq ι]
    {R : QueryRel ι O} {N d : ℕ} (hN : 0 < N)
    (red : DTReduction R (sinkOfLineRel N hN)) (hd : red.IsDepthBounded d) :
    Nonempty (ZSheraliAdamsProof R (4 * d * bitWidth N + d) (2 * N * 2 ^ (4 * d * bitWidth N +
      d))) := by
  classical
  let Ddeg := 4 * d * bitWidth N + d
  let Tsucc (u : Fin N) : DecisionTree ι (Fin N) := dtBind red.f (querySolSuccTree hN u)
  let Tpred (u : Fin N) : DecisionTree ι (Fin N) := dtBind red.f (querySolPredTree hN u)
  have hTsucc_d : ∀ u, (Tsucc u).depth ≤ d * bitWidth N := fun u => by
    simpa [depth_querySolSuccTree] using depth_dtBind_le red.f hd.1 (querySolSuccTree hN u)
  have hTpred_d : ∀ u, (Tpred u).depth ≤ d * bitWidth N := fun u => by
    simpa [depth_querySolPredTree] using depth_dtBind_le red.f hd.1 (querySolPredTree hN u)
  have hTsucc_e : ∀ u x, (Tsucc u).eval x =
      decodeSolSucc hN (fun j => (red.f j).eval x) u := fun u x => by
    simp [Tsucc, eval_dtBind, eval_querySolSuccTree]
  have hTpred_e : ∀ u x, (Tpred u).eval x =
      decodeSolPred hN (fun j => (red.f j).eval x) u := fun u x => by
    simp [Tpred, eval_dtBind, eval_querySolPredTree]
  -- Combined decision tree computing `(hasIn u, hasOut u, red.g u)` for node `u`.
  let Tnode (u : Fin N) : DecisionTree ι (Bool × Bool × O) :=
    dtSeq (Tsucc u) fun v =>
      dtSeq (Tpred v) fun pv =>
        dtSeq (Tpred u) fun w =>
          dtSeq (Tsucc w) fun sw =>
            dtSeq (red.g u) fun o =>
              .leaf (decide (w ≠ u ∧ sw = u), decide (u ≠ v ∧ pv = u), o)
  have hTnode_d : ∀ u, (Tnode u).depth ≤ Ddeg := fun u => by
    dsimp only [Tnode, Ddeg]
    refine (depth_dtSeq_le (Tsucc u) _ (3 * d * bitWidth N + d) fun v => ?_).trans ?_
    · refine (depth_dtSeq_le (Tpred v) _ (2 * d * bitWidth N + d) fun pv => ?_).trans ?_
      · refine (depth_dtSeq_le (Tpred u) _ (d * bitWidth N + d) fun w => ?_).trans ?_
        · refine (depth_dtSeq_le (Tsucc w) _ d fun sw => ?_).trans ?_
          · refine (depth_dtSeq_le (red.g u) _ 0 fun o => by simp).trans ?_
            have hg := hd.2 u; omega
          · have hsw := hTsucc_d w; omega
        · have hpu := hTpred_d u
          have : d * bitWidth N + (d * bitWidth N + d) = 2 * d * bitWidth N + d := by ring
          omega
      · have hpv := hTpred_d v
        have : d * bitWidth N + (2 * d * bitWidth N + d) = 3 * d * bitWidth N + d := by ring
        omega
    · have hsu := hTsucc_d u
      have : d * bitWidth N + (3 * d * bitWidth N + d) = 4 * d * bitWidth N + d := by ring
      omega
  have hTnode_e : ∀ u x,
      let y := fun j => (red.f j).eval x
      (Tnode u).eval x =
        (decide (solHasIn hN y u), decide (solHasOut hN y u), (red.g u).eval x) := by
    intro u x
    simp only [Tnode, eval_dtSeq, DecisionTree.eval_leaf, hTsucc_e, hTpred_e, solHasIn, solHasOut,
      solHasEdge, true_and, and_true]
  -- Collect leaf conjunctions by node and `(bIn, bOut)` category.
  let leavesDeg (u : Fin N) (pred : Bool × Bool → Bool) :
      List { C : Conjunction ι // C.deg ≤ Ddeg } :=
    ((treeLeaves (Tnode u)).filter fun p => pred (p.2.1, p.2.2.1)).attach.map fun ⟨p, hp⟩ =>
      ⟨p.1, (treeLeaves_deg_le (Tnode u) p (List.mem_of_mem_filter hp)).trans (hTnode_d u)⟩
  have hleaves_len : ∀ u pred, (leavesDeg u pred).length ≤ 2 ^ Ddeg := by
    intro u pred
    have hlen_aux : ∀ (C : Conjunction ι) (T : DecisionTree ι (Bool × Bool × O)),
        (treeLeavesAux C T).length ≤ 2 ^ T.depth := by
      intro C T
      induction T generalizing C with
      | leaf _ => simp [treeLeavesAux_leaf]
      | node i t₀ t₁ ih₀ ih₁ =>
        rw [treeLeavesAux_node]
        split_ifs
        · exact (ih₁ C).trans (Nat.pow_le_pow_right (by omega)
            (by simp [DecisionTree.depth]; omega))
        · exact (ih₀ C).trans (Nat.pow_le_pow_right (by omega)
            (by simp [DecisionTree.depth]; omega))
        · rw [List.length_append]
          refine (Nat.add_le_add (ih₀ _) (ih₁ _)).trans ?_
          have h0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
            Nat.pow_le_pow_right (by omega) (le_max_left t₀.depth t₁.depth)
          have h1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
            Nat.pow_le_pow_right (by omega) (le_max_right t₀.depth t₁.depth)
          simp only [DecisionTree.depth, pow_succ']
          omega
    calc (leavesDeg u pred).length
        = ((treeLeaves (Tnode u)).filter fun p => pred (p.2.1, p.2.2.1)).length := by
            simp [leavesDeg]
      _ ≤ (treeLeaves (Tnode u)).length := List.length_filter_le _ _
      _ ≤ 2 ^ (Tnode u).depth := hlen_aux Conjunction.one (Tnode u)
      _ ≤ 2 ^ Ddeg := Nat.pow_le_pow_right (by omega) (hTnode_d u)
  -- Helper: pointwise sum of `count C L * C.toPoly x` equals `(L.map toPoly).sum`.
  have hsum_count : ∀ (L : List { C : Conjunction ι // C.deg ≤ Ddeg }) (x : ι → Bool),
      ∑ C : { C : Conjunction ι // C.deg ≤ Ddeg }, (L.count C : ℝ) * C.1.toPoly x =
        (L.map fun C => C.1.toPoly x).sum := by
    intro L x
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.count_cons, List.map_cons, List.sum_cons]
      have hsplit : ∑ C : { C : Conjunction ι // C.deg ≤ Ddeg },
          (((as.count C + if a == C then 1 else 0) : ℕ) : ℝ) * C.1.toPoly x =
          (∑ C : { C : Conjunction ι // C.deg ≤ Ddeg }, (as.count C : ℝ) * C.1.toPoly x) +
          (∑ C : { C : Conjunction ι // C.deg ≤ Ddeg },
            (if C = a then (1 : ℝ) else 0) * C.1.toPoly x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun C _ => ?_
        by_cases hCa : C = a
        · subst hCa; simp; ring
        · have hba : (a == C) = false := beq_false_of_ne (Ne.symm hCa)
          simp [hCa, hba]
      rw [hsplit, ih]
      have hite : (∑ C : { C : Conjunction ι // C.deg ≤ Ddeg },
          (if C = a then (1 : ℝ) else 0) * C.1.toPoly x) = a.1.toPoly x := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro C _ hCa; simp [hCa]
        · intro h; exact False.elim (h (Finset.mem_univ a))
      rw [hite]; ring
  -- Evaluate `(leavesDeg u pred).map toPoly` pointwise!
  have hleaves_eval : ∀ (u : Fin N) (pred : Bool × Bool → Bool) (x : ι → Bool),
      ((leavesDeg u pred).map fun C => C.1.toPoly x).sum =
        let y := fun j => (red.f j).eval x
        if pred (decide (solHasIn hN y u), decide (solHasOut hN y u)) then (1 : ℝ) else 0 := by
    intro u pred x
    have hmap_eq : ((leavesDeg u pred).map fun C => C.1.toPoly x) =
        (((treeLeaves (Tnode u)).filter fun p => pred (p.2.1, p.2.2.1)).map
          fun p => p.1.toPoly x) := by
      dsimp only [leavesDeg]
      rw [List.map_map]
      have hgen : ∀ (L : List (Conjunction ι × (Bool × Bool × O)))
          (hL : ∀ p ∈ L, p.1.deg ≤ Ddeg),
          (L.attach.map fun q => ((⟨q.1.1, hL q.1 q.2⟩ : { C : Conjunction ι // C.deg ≤
            Ddeg }).1.toPoly x)) =
          L.map fun p => p.1.toPoly x := by
        intro L hL
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map]
          congr 1
          exact ih fun q hq => hL q (List.mem_cons_of_mem p hq)
      exact hgen _ fun p hp =>
        (treeLeaves_deg_le (Tnode u) p (List.mem_of_mem_filter hp)).trans (hTnode_d u)
    rw [hmap_eq]
    have h1 : (((treeLeaves (Tnode u)).filter fun p => pred (p.2.1, p.2.2.1)).map
        fun p => p.1.toPoly x).sum =
        ((treeLeaves (Tnode u)).map fun p =>
          if pred (p.2.1, p.2.2.1) then p.1.toPoly x else 0).sum := by
      induction (treeLeaves (Tnode u)) with
      | nil => simp
      | cons p ps ih =>
        cases hp : pred (p.2.1, p.2.2.1) <;> simp [hp, ih]
    rw [h1]
    let y := fun j => (red.f j).eval x
    have h2 : ∀ p ∈ treeLeaves (Tnode u),
        (if pred (p.2.1, p.2.2.1) then p.1.toPoly x else 0) =
          (if pred (decide (solHasIn hN y u), decide (solHasOut hN y u)) then
            p.1.toPoly x else 0) := by
      intro p hp
      rw [Conjunction.toPoly_eq_ite]
      by_cases hsat : p.1.Satisfies x
      · have hev := treeLeaves_eval (Tnode u) p hp x hsat
        rw [hTnode_e u x] at hev
        have h1' : p.2.1 = decide (solHasIn hN y u) := (Prod.mk.inj hev).1.symm
        have h2' : p.2.2.1 = decide (solHasOut hN y u) := (Prod.mk.inj (Prod.mk.inj hev).2).1.symm
        simp [hsat, h1', h2']
      · simp [hsat]
    rw [List.map_congr_left h2]
    dsimp only [y]
    by_cases hp : pred (decide (solHasIn hN (fun j => (red.f j).eval x) u),
        decide (solHasOut hN (fun j => (red.f j).eval x) u)) = true
    · simp only [hp, ↓reduceIte]
      have hsum := sum_treeLeavesAux_toPoly Conjunction.one (Tnode u) x
      simpa [treeLeaves_eq_aux, Conjunction.toPoly_one] using hsum
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have : ∀ (L : List (Conjunction ι × (Bool × Bool × O))), (L.map fun _ => (0 : ℝ)).sum =
        0 := by
        intro L; induction L with | nil => simp | cons _ _ _ => simp
      exact this _
  -- Define `junta` and `wit`!
  -- `junta D := ∑_{u ≠ 0} count D (leavesDeg u (fun (bIn, bOut) => !bIn && bOut))`
  -- `wit C := count C (leavesDeg 0 (fun (bIn, bOut) => !bIn && !bOut))
  --         + 2 * count C (leavesDeg 0 (fun (bIn, bOut) => bIn && !bOut))
  --         + count C (leavesDeg 0 (fun (bIn, bOut) => bIn && bOut))
  --         + ∑_{u ≠ 0} count C (leavesDeg u (fun (bIn, bOut) => bIn && !bOut))`
  let u0 : Fin N := ⟨0, hN⟩
  let p01 : Bool × Bool → Bool := fun p => !p.1 && p.2
  let p10 : Bool × Bool → Bool := fun p => p.1 && !p.2
  let p00 : Bool × Bool → Bool := fun p => !p.1 && !p.2
  let p11 : Bool × Bool → Bool := fun p => p.1 && p.2
  let juntaFn (D : { C : Conjunction ι // C.deg ≤ Ddeg }) : ℕ :=
    ∑ u ∈ Finset.univ.erase u0, (leavesDeg u p01).count D
  let witFn (C : { C : Conjunction ι // C.deg ≤ Ddeg }) : ℕ :=
    (leavesDeg u0 p00).count C + 2 * (leavesDeg u0 p10).count C + (leavesDeg u0 p11).count C +
      ∑ u ∈ Finset.univ.erase u0, (leavesDeg u p10).count C
  refine ⟨⟨juntaFn, witFn, ?_, ?_, ?_, ?_⟩⟩
  · -- Support of `witFn` is witnessing for `R`!
    intro C hne
    have hmem_wit : ∀ (u : Fin N) (pred : Bool × Bool → Bool),
        (∀ bIn bOut, pred (bIn, bOut) = true →
          ∀ y, decide (solHasIn hN y u) = bIn → decide (solHasOut hN y u) = bOut →
            sinkOfLineRel N hN y u) →
        C ∈ leavesDeg u pred → C.1.Witnesses R := by
      intro u pred hok hC
      dsimp only [leavesDeg] at hC
      obtain ⟨⟨p, hp⟩, _, hpeq⟩ := List.mem_map.mp hC
      have hCeq : C.1 = p.1 := (congrArg Subtype.val hpeq).symm
      obtain ⟨hpLeaf, hpred⟩ := List.mem_filter.mp hp
      refine ⟨p.2.2.2, fun x hsat => ?_⟩
      rw [hCeq] at hsat
      have hev := treeLeaves_eval (Tnode u) p hpLeaf x hsat
      rw [hTnode_e u x] at hev
      have h1 := (Prod.mk.inj hev).1
      have h2 := (Prod.mk.inj (Prod.mk.inj hev).2).1
      have h3 := (Prod.mk.inj (Prod.mk.inj hev).2).2
      rw [← h3]
      exact red.correct x u (hok p.2.1 p.2.2.1 hpred _ h1 h2)
    have hpos : 0 < witFn C := Nat.pos_of_ne_zero hne
    by_cases h00 : 0 < (leavesDeg u0 p00).count C
    · exact hmem_wit u0 p00 (fun bIn bOut hp y h1 h2 => Or.inl ⟨rfl, fun hsrc => by
        have h2' : bOut = false := by cases bIn <;> cases bOut <;> simp [p00] at hp; rfl
        rw [h2'] at h2; exact (decide_eq_false_iff_not.mp h2) hsrc.2⟩)
        (List.count_pos_iff.mp h00)
    · by_cases h10 : 0 < (leavesDeg u0 p10).count C
      · exact hmem_wit u0 p10 (fun bIn bOut hp y h1 h2 => Or.inl ⟨rfl, fun hsrc => by
          have h1' : bIn = true := by cases bIn <;> cases bOut <;> simp [p10] at hp; rfl
          rw [h1'] at h1; exact hsrc.1 (of_decide_eq_true h1)⟩)
          (List.count_pos_iff.mp h10)
      · by_cases h11 : 0 < (leavesDeg u0 p11).count C
        · exact hmem_wit u0 p11 (fun bIn bOut hp y h1 h2 => Or.inl ⟨rfl, fun hsrc => by
            have h1' : bIn = true := by cases bIn <;> cases bOut <;> simp [p11] at hp; rfl
            rw [h1'] at h1; exact hsrc.1 (of_decide_eq_true h1)⟩)
            (List.count_pos_iff.mp h11)
        · have hsum_pos : 0 < ∑ u ∈ Finset.univ.erase u0, (leavesDeg u p10).count C := by
            dsimp only [witFn] at hpos; omega
          obtain ⟨u, hu, hu_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
          exact hmem_wit u p10 (fun bIn bOut hp y h1 h2 => Or.inr ⟨(Finset.mem_erase.mp hu).1, by
            have h1' : bIn = true := by cases bIn <;> cases bOut <;> simp [p10] at hp; rfl
            have h2' : bOut = false := by cases bIn <;> cases bOut <;> simp [p10] at hp; rfl
            rw [h1'] at h1; rw [h2'] at h2
            exact ⟨of_decide_eq_true h1, decide_eq_false_iff_not.mp h2⟩⟩)
            (List.count_pos_iff.mp (Nat.pos_of_ne_zero hu_pos))
  · -- Bound `juntaFn D ≤ 2 * N * 2 ^ Ddeg`!
    intro D
    calc juntaFn D
        ≤ ∑ _u ∈ Finset.univ.erase u0, 2 ^ Ddeg := Finset.sum_le_sum fun u _ =>
            (List.count_le_length).trans (hleaves_len u p01)
      _ = (Finset.univ.erase u0).card * 2 ^ Ddeg := by simp
      _ ≤ N * 2 ^ Ddeg := Nat.mul_le_mul_right _
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
      _ ≤ 2 * N * 2 ^ Ddeg := Nat.mul_le_mul_right _ (by omega)
  · -- Bound `witFn C ≤ 2 * N * 2 ^ Ddeg`!
    intro C
    have hsum_le : ∑ u ∈ Finset.univ.erase u0, (leavesDeg u p10).count C ≤ (N - 1) * 2 ^ Ddeg := by
      calc ∑ u ∈ Finset.univ.erase u0, (leavesDeg u p10).count C
          ≤ ∑ _u ∈ Finset.univ.erase u0, 2 ^ Ddeg := Finset.sum_le_sum fun u _ =>
              (List.count_le_length).trans (hleaves_len u p10)
        _ = (Finset.univ.erase u0).card * 2 ^ Ddeg := by simp
        _ = (N - 1) * 2 ^ Ddeg := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
    have h00 := (List.count_le_length (a := C) (l := leavesDeg u0 p00)).trans (hleaves_len u0 p00)
    have h10 := (List.count_le_length (a := C) (l := leavesDeg u0 p10)).trans (hleaves_len u0 p10)
    have h11 := (List.count_le_length (a := C) (l := leavesDeg u0 p11)).trans (hleaves_len u0 p11)
    -- Wait: `(N - 1) + 4 ≤ 2 * N`? Careful when `N = 1` or `N = 2`!
    -- Even better: `leavesDeg u0 p00`, `p10`, `p11` are DISJOINT filters of `treeLeaves (Tnode
    -- u0)`!
    -- So `count p00 + count p10 + count p11 ≤ length (treeLeaves (Tnode u0)) ≤ 2 ^ Ddeg`!
    have h0_sum : (leavesDeg u0 p00).count C + (leavesDeg u0 p10).count C +
        (leavesDeg u0 p11).count C ≤ 2 ^ Ddeg := by
      have hsub_len : ∀ (L : List (Conjunction ι × (Bool × Bool × O))),
          (L.filter fun p => p00 (p.2.1, p.2.2.1)).length +
          (L.filter fun p => p10 (p.2.1, p.2.2.1)).length +
          (L.filter fun p => p11 (p.2.1, p.2.2.1)).length ≤ L.length := by
        intro L
        induction L with
        | nil => simp
        | cons p ps ih =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons, List.length_cons]
          have h00 : p00 (p.2.1, p.2.2.1) = (!p.2.1 && !p.2.2.1) := rfl
          have h10 : p10 (p.2.1, p.2.2.1) = (p.2.1 && !p.2.2.1) := rfl
          have h11 : p11 (p.2.1, p.2.2.1) = (p.2.1 && p.2.2.1) := rfl
          rw [h00, h10, h11]
          cases p.2.1 <;> cases p.2.2.1 <;>
            simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
              ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
            omega
      have hlen_all : (treeLeaves (Tnode u0)).length ≤ 2 ^ Ddeg := by
        have h := hleaves_len u0 (fun _ => true)
        simpa [leavesDeg] using h
      have h1' : (leavesDeg u0 p00).count C ≤
          ((treeLeaves (Tnode u0)).filter fun p => p00 (p.2.1, p.2.2.1)).length := by
        simpa [leavesDeg] using List.count_le_length (a := C) (l := leavesDeg u0 p00)
      have h2' : (leavesDeg u0 p10).count C ≤
          ((treeLeaves (Tnode u0)).filter fun p => p10 (p.2.1, p.2.2.1)).length := by
        simpa [leavesDeg] using List.count_le_length (a := C) (l := leavesDeg u0 p10)
      have h3' : (leavesDeg u0 p11).count C ≤
          ((treeLeaves (Tnode u0)).filter fun p => p11 (p.2.1, p.2.2.1)).length := by
        simpa [leavesDeg] using List.count_le_length (a := C) (l := leavesDeg u0 p11)
      have h4' := hsub_len (treeLeaves (Tnode u0))
      omega
    have hmul_sub : (N - 1) * 2 ^ Ddeg + 2 * 2 ^ Ddeg = (N + 1) * 2 ^ Ddeg := by
      have : (N - 1) + 2 = N + 1 := by omega
      rw [← Nat.add_mul, this]
    have hle2N : (N + 1) * 2 ^ Ddeg ≤ 2 * N * 2 ^ Ddeg := Nat.mul_le_mul_right _ (by omega)
    dsimp only [witFn]
    change _ ≤ 2 * N * 2 ^ Ddeg
    omega
  · -- Polynomial identity: `1 + ∑ D, juntaFn D * D(x) = ∑ C, witFn C * C(x)`!
    intro x
    let y := fun j => (red.f j).eval x
    have hjunta_eval :
        ∑ D : { C : Conjunction ι // C.deg ≤ Ddeg }, (juntaFn D : ℝ) * D.1.toPoly x =
          ∑ u ∈ Finset.univ.erase u0,
            if p01 (decide (solHasIn hN y u), decide (solHasOut hN y u)) then (1 : ℝ) else 0 := by
      dsimp only [juntaFn]
      simp only [Nat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hsum_count, hleaves_eval]
    have hwit_eval :
        ∑ C : { C : Conjunction ι // C.deg ≤ Ddeg }, (witFn C : ℝ) * C.1.toPoly x =
          (if p00 (decide (solHasIn hN y u0), decide (solHasOut hN y u0)) then (1 : ℝ) else 0) +
          2 * (if p10 (decide (solHasIn hN y u0), decide (solHasOut hN y u0)) then (1 : ℝ) else 0) +
          (if p11 (decide (solHasIn hN y u0), decide (solHasOut hN y u0)) then (1 : ℝ) else 0) +
          ∑ u ∈ Finset.univ.erase u0,
            if p10 (decide (solHasIn hN y u), decide (solHasOut hN y u)) then (1 : ℝ) else 0 := by
      dsimp only [witFn]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
      rw [hsum_count, hsum_count, hsum_count, hleaves_eval, hleaves_eval, hleaves_eval]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hsum_count, hleaves_eval]
    rw [hjunta_eval, hwit_eval]
    -- Flow conservation: `∑ u, (out(u) - in(u)) = 0`!
    have hflow : ∑ u : Fin N,
        ((if p01 (decide (solHasIn hN y u), decide (solHasOut hN y u)) then (1 : ℝ) else 0) -
         (if p10 (decide (solHasIn hN y u), decide (solHasOut hN y u)) then (1 : ℝ) else 0)) =
           0 := by
      have hterm : ∀ u : Fin N,
          (if p01 (decide (solHasIn hN y u), decide (solHasOut hN y u)) then (1 : ℝ) else 0) -
          (if p10 (decide (solHasIn hN y u), decide (solHasOut hN y u)) then (1 : ℝ) else 0) =
          (if solHasOut hN y u then (1 : ℝ) else 0) - (if solHasIn hN y u then (1 : ℝ) else 0) := by
        intro u
        by_cases hi : solHasIn hN y u <;> by_cases ho : solHasOut hN y u <;>
          simp [hi, ho, p01, p10]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]
      have hcard : (Finset.univ.filter fun u : Fin N => solHasOut hN y u).card =
          (Finset.univ.filter fun u : Fin N => solHasIn hN y u).card := by
        have h := card_solHasOut_eq_card_solHasIn hN y
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
          Fintype.card_subtype] at h
      have hcast : ((Finset.univ.filter fun u : Fin N => solHasOut hN y u).card : ℝ) =
          ((Finset.univ.filter fun u : Fin N => solHasIn hN y u).card : ℝ) := by
        exact_mod_cast hcard
      linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0), Finset.sum_sub_distrib] at hflow
    have hu0_cases :
        (1 : ℝ) -
          (if p01 (decide (solHasIn hN y u0), decide (solHasOut hN y u0)) then (1 : ℝ) else 0) +
          (if p10 (decide (solHasIn hN y u0), decide (solHasOut hN y u0)) then (1 : ℝ) else 0) =
        (if p00 (decide (solHasIn hN y u0), decide (solHasOut hN y u0)) then (1 : ℝ) else 0) +
        2 * (if p10 (decide (solHasIn hN y u0), decide (solHasOut hN y u0)) then (1 : ℝ) else 0) +
        (if p11 (decide (solHasIn hN y u0), decide (solHasOut hN y u0)) then (1 : ℝ) else 0) := by
      by_cases hi : solHasIn hN y u0 <;> by_cases ho : solHasOut hN y u0 <;>
        simp [hi, ho, p00, p01, p10, p11]; norm_num
    linarith


end Papers.arxiv_2401_12604
