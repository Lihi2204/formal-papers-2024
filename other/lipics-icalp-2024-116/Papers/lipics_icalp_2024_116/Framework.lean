module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Podolskii and Dmitrii Sluch,
   "One-Way Communication Complexity of Partial XOR Functions", lipics-icalp-2024-116, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.116. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.lipics_icalp_2024_116.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Linear-Algebraic Framework for One-Way XOR Communication and NADT^⊕

This module formalizes Section 2.3 (Lemma 4), Remark 27, and Section 3 (Lemma 14, Theorem 16,
Theorem 17, Corollary 18) of `lipics-icalp-2024-116`:
* **Lemma 4** (`oneWayComplexity_le_nadtComplexity`): `D_cc^→(F) ≤ NADT^⊕(f)`.
* **Remark 27** (`twoWayComplexity_le_oneWayComplexity`,
  `cslibTwoWayComplexity_le_oneWayComplexity_add_one`): `D_cc(F) ≤ D_cc^→(F)` in the standard
  Bob-output model, and `D_cc^{pub}(F) ≤ D_cc^→(F) + 1` in the public-output `Cslib` protocol
  model (together with the tight 1-bit witness `coord0_oneWay_eq_one_cslibTwoWay_eq_two`).
* **Lemma 14** (`eq_of_isGoodShift`): `f` is invariant under good shifts on `Dom(f)`.
* **Theorem 16** (`exists_bob_iff_const_on_components`): `h` extends to a valid one-way protocol
  `(h, φ)` for `F` iff `f` is constant on each connected component of the partial `h`-induced
  graph.
* **Theorem 17** (`exists_nadtProtocol_iff_exists_subspace`): `f` has a `p`-bit `NADT^⊕`
  protocol iff there exists an `(n - p)`-dimensional subspace `L ≤ {0, 1}^n` such that `f` is
  constant on each coset of `L` restricted to `Dom(f)`.
* **Corollary 18** (`nadtComplexity_le_of_connected_cosets`): if every coset of an
  `(n - t)`-dimensional subspace induces a preconnected subgraph of the partial `h`-induced
  graph, then `NADT^⊕(f) ≤ t`.
-/

public section

namespace Papers.lipics_icalp_2024_116

open Cslib Cslib.BitString Module

/-! ### 1. Lemma 4 and Remark 27 -/

/-- **Lemma 4**: Any `p`-query `NADT^⊕` protocol for `f` yields a `p`-bit one-way communication
protocol for `F(x, y) = f(x ⊕ y)`. -/
theorem oneWayProtocol_of_nadt {n p : ℕ} {f : PartialBoolFun n} (P : NADTProtocol n p)
    (hP : P.Computes f) :
    (OneWayProtocol.mk
      (fun x i => dotProduct (P.queries i) x)
      (fun a y => P.combine (fun i => a i + dotProduct (P.queries i) y))).Computes f := by
  intro x y b hxy
  have hdot : (fun i => dotProduct (P.queries i) x + dotProduct (P.queries i) y) =
      (fun i => dotProduct (P.queries i) (x + y)) := by
    ext i
    rw [dotProduct_add]
  dsimp only
  rw [hdot]
  exact hP (x + y) b hxy

/-- **Lemma 4**: `D_cc^→(F) ≤ NADT^⊕(f)` for every partial Boolean function `f`. -/
theorem oneWayComplexity_le_nadtComplexity {n : ℕ} (f : PartialBoolFun n) :
    oneWayComplexity f ≤ nadtComplexity f := by
  obtain ⟨P, hP⟩ := exists_nadtProtocol_of_nadtComplexity f
  exact oneWayComplexity_le _ (oneWayProtocol_of_nadt P hP)

/-- **Remark 27**: `D_cc(F) ≤ D_cc^→(F)` (every one-way protocol is a two-way protocol of the
same communication cost in the Bob-output model). -/
theorem twoWayComplexity_le_oneWayComplexity {n : ℕ} (f : PartialBoolFun n) :
    twoWayComplexity f ≤ oneWayComplexity f := by
  obtain ⟨P, hP⟩ := exists_oneWayProtocol_of_oneWayComplexity f
  refine (twoWayComplexity_le (TwoWayProtocol.ofAliceBits P.alice P.bob) ?_).trans_eq
    (TwoWayProtocol.depth_ofAliceBits P.alice P.bob)
  intro x y b hxy
  rw [TwoWayProtocol.run_ofAliceBits]
  exact hP x y b hxy

/-- **Remark 27 (Public-output `Cslib.Communication.Protocol` bridge)**: in the public-output
two-way model, Bob spends 1 extra bit announcing the answer, so
`cslibTwoWayComplexity f ≤ oneWayComplexity f + 1`. -/
theorem cslibTwoWayComplexity_le_oneWayComplexity_add_one {n : ℕ} (f : PartialBoolFun n) :
    cslibTwoWayComplexity f ≤ oneWayComplexity f + 1 := by
  obtain ⟨P, hP⟩ := exists_oneWayProtocol_of_oneWayComplexity f
  let Q := TwoWayProtocol.ofAliceBits P.alice P.bob
  refine Nat.sInf_le ⟨Q.toCslib, ?_, ?_⟩
  · intro x y b hxy
    rw [TwoWayProtocol.run_toCslib, TwoWayProtocol.run_ofAliceBits]
    exact hP x y b hxy
  · rw [TwoWayProtocol.depth_toCslib, TwoWayProtocol.depth_ofAliceBits]

/-- Compiling witness for the 1-bit gap between Bob-output `oneWayComplexity` (`= 1`) and
public-output `cslibTwoWayComplexity` (`= 2`) on the 1-bit identity `f(x) = x 0`. -/
theorem coord0_oneWay_eq_one_cslibTwoWay_eq_two :
    let f : PartialBoolFun 1 := fun x => some (x 0)
    oneWayComplexity f = 1 ∧ cslibTwoWayComplexity f = 2 := by
  intro f
  have h1_le : oneWayComplexity f ≤ 1 := by
    refine oneWayComplexity_le ⟨fun x => x, fun a y => a 0 + y 0⟩ ?_
    intro x y b hxy
    simp only [xorFun_apply, f, Option.some.injEq] at hxy
    simpa [Pi.add_apply] using hxy
  have h1_ge : 1 ≤ oneWayComplexity f := by
    by_contra hlt
    have h0 : oneWayComplexity f = 0 := by omega
    obtain ⟨P, hP⟩ := exists_oneWayProtocol_of_oneWayComplexity f
    have hconst : P.alice (fun _ => false) = P.alice (fun _ => true) := by
      ext i
      exact absurd i.2 (by omega)
    have hf := hP (fun _ => false) (fun _ => false) false (by decide)
    have ht := hP (fun _ => true) (fun _ => false) true (by decide)
    rw [hconst] at hf
    rw [hf] at ht
    exact Bool.false_ne_true ht
  have h1 : oneWayComplexity f = 1 := le_antisymm h1_le h1_ge
  have h2_le : cslibTwoWayComplexity f ≤ 2 := by
    calc cslibTwoWayComplexity f ≤ oneWayComplexity f + 1 :=
          cslibTwoWayComplexity_le_oneWayComplexity_add_one f
      _ = 2 := by omega
  have h2_ge : 2 ≤ cslibTwoWayComplexity f := by
    by_contra hlt
    have hne : {d : ℕ | ∃ p : Cslib.Communication.Protocol (BitString 1) (BitString 1) Bool,
        CslibProtocolComputes p f ∧ p.depth ≤ d}.Nonempty := by
      obtain ⟨P, hP⟩ := exists_oneWayProtocol_of_oneWayComplexity f
      let Q := TwoWayProtocol.ofAliceBits P.alice P.bob
      refine ⟨Q.toCslib.depth, Q.toCslib, ?_, le_rfl⟩
      intro x y b hxy
      rw [TwoWayProtocol.run_toCslib, TwoWayProtocol.run_ofAliceBits]
      exact hP x y b hxy
    obtain ⟨p, hp, hdp⟩ := Nat.sInf_mem hne
    change p.depth ≤ cslibTwoWayComplexity f at hdp
    have hdp1 : p.depth ≤ 1 := by omega
    cases p with
    | output c =>
      have hf := hp (fun _ => false) (fun _ => false) false (by decide)
      have ht := hp (fun _ => true) (fun _ => false) true (by decide)
      simp only [Cslib.Communication.Protocol.run] at hf ht
      rw [hf] at ht
      exact Bool.false_ne_true ht
    | alice g p₀ p₁ =>
      have h0 : p₀.depth = 0 := by
        simp only [Cslib.Communication.Protocol.depth_alice] at hdp1
        omega
      have h1' : p₁.depth = 0 := by
        simp only [Cslib.Communication.Protocol.depth_alice] at hdp1
        omega
      -- Fix `x = 0`; the branch depends only on `g 0`, so `p.run 0 y` is constant in `y`!
      have hconst_y : ∀ y₁ y₂ : BitString 1,
          (Cslib.Communication.Protocol.alice g p₀ p₁).run (fun _ => false) y₁ =
          (Cslib.Communication.Protocol.alice g p₀ p₁).run (fun _ => false) y₂ := by
        intro y₁ y₂
        cases hg : g (fun _ => false)
        · cases p₀ with
          | output c => simp [Cslib.Communication.Protocol.run, hg]
          | alice _ _ _ => simp at h0
          | bob _ _ _ => simp at h0
        · cases p₁ with
          | output c => simp [Cslib.Communication.Protocol.run, hg]
          | alice _ _ _ => simp at h1'
          | bob _ _ _ => simp at h1'
      have hf := hp (fun _ => false) (fun _ => false) false (by decide)
      have ht := hp (fun _ => false) (fun _ => true) true (by decide)
      rw [hconst_y (fun _ => false) (fun _ => true)] at hf
      rw [hf] at ht
      exact Bool.false_ne_true ht
    | bob g p₀ p₁ =>
      have h0 : p₀.depth = 0 := by
        simp only [Cslib.Communication.Protocol.depth_bob] at hdp1
        omega
      have h1' : p₁.depth = 0 := by
        simp only [Cslib.Communication.Protocol.depth_bob] at hdp1
        omega
      have hconst_x : ∀ x₁ x₂ : BitString 1,
          (Cslib.Communication.Protocol.bob g p₀ p₁).run x₁ (fun _ => false) =
          (Cslib.Communication.Protocol.bob g p₀ p₁).run x₂ (fun _ => false) := by
        intro x₁ x₂
        cases hg : g (fun _ => false)
        · cases p₀ with
          | output c => simp [Cslib.Communication.Protocol.run, hg]
          | alice _ _ _ => simp at h0
          | bob _ _ _ => simp at h0
        · cases p₁ with
          | output c => simp [Cslib.Communication.Protocol.run, hg]
          | alice _ _ _ => simp at h1'
          | bob _ _ _ => simp at h1'
      have hf := hp (fun _ => false) (fun _ => false) false (by decide)
      have ht := hp (fun _ => true) (fun _ => false) true (by decide)
      rw [hconst_x (fun _ => false) (fun _ => true)] at hf
      rw [hf] at ht
      exact Bool.false_ne_true ht
  exact ⟨h1, le_antisymm h2_le h2_ge⟩

/-! ### 2. Lemma 14 and Theorem 16 (Good Shifts and Partial `h`-Induced Graph) -/

theorem bitString_add_self {n : ℕ} (x : BitString n) : x + x = 0 := by
  ext i
  change x i + x i = false
  cases x i <;> rfl

/-- **Lemma 14**: If `(h, φ)` computes `F(x, y) = f(x ⊕ y)` and `Δ = v ⊕ u` is a good shift for
`h`, then `f(v) = f(u)` whenever `v, u ∈ Dom(f)`. -/
theorem eq_of_isGoodShift {n t : ℕ} {f : PartialBoolFun n} {P : OneWayProtocol n t}
    (hP : P.Computes f) {v u : BitString n} (hgs : IsGoodShift P.alice (v + u))
    {b₁ b₂ : Bool} (hv : f v = some b₁) (hu : f u = some b₂) : b₁ = b₂ := by
  obtain ⟨x, y, hxy, hh⟩ := hgs
  have hv' : xorFun f x (x + v) = some b₁ := by
    rw [xorFun_apply]
    have hxx : x + (x + v) = v := by rw [← add_assoc, bitString_add_self, zero_add]
    rwa [hxx]
  have hu' : xorFun f y (x + v) = some b₂ := by
    rw [xorFun_apply]
    have hyxv : y + (x + v) = u := by
      calc y + (x + v) = (x + y) + v := by rw [← add_assoc, add_comm y x]
        _ = (v + u) + v := by rw [hxy]
        _ = (v + v) + u := by rw [add_right_comm]
        _ = u := by rw [bitString_add_self, zero_add]
    rwa [hyxv]
  have hb₁ := hP x (x + v) b₁ hv'
  have hb₂ := hP y (x + v) b₂ hu'
  rw [hh] at hb₁
  exact hb₁.symm.trans hb₂

/-- Value invariance of `f` along a single edge of the partial `h`-induced graph. -/
theorem eq_of_partialInducedGraph_adj {n t : ℕ} {f : PartialBoolFun n} {P : OneWayProtocol n t}
    (hP : P.Computes f) {u v : Dom f} (hadj : (partialInducedGraph f P.alice).Adj u v) :
    f u.1 = f v.1 := by
  obtain ⟨b₁, hb₁⟩ := mem_dom_iff.mp u.2
  obtain ⟨b₂, hb₂⟩ := mem_dom_iff.mp v.2
  rw [hb₁, hb₂]
  congr 1
  exact eq_of_isGoodShift hP hadj.2 hb₁ hb₂

/-- **Theorem 16**: Given `h : BitString n → BitString t`, there exists Bob's function `φ` such
that `(h, φ)` computes `F(x, y) = f(x ⊕ y)` iff `f` is constant on every connected component of
the partial `h`-induced graph. -/
theorem exists_bob_iff_const_on_components {n t : ℕ} (f : PartialBoolFun n)
    (h : BitString n → BitString t) :
    (∃ φ : BitString t → BitString n → Bool, (OneWayProtocol.mk h φ).Computes f) ↔
      ∀ u v : Dom f, (partialInducedGraph f h).Reachable u v → f u.1 = f v.1 := by
  constructor
  · rintro ⟨φ, hP⟩ u v hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (eq_of_partialInducedGraph_adj hP hadj).trans ih
  · intro hconst
    classical
    let φ : BitString t → BitString n → Bool := fun a y =>
      if hex : ∃ x' : BitString n, h x' = a ∧ x' + y ∈ Dom f then
        (f (Classical.choose hex + y)).getD false
      else
        false
    refine ⟨φ, ?_⟩
    intro x y b hxy
    have hdom : x + y ∈ Dom f := mem_dom_iff.mpr ⟨b, hxy⟩
    have hex : ∃ x' : BitString n, h x' = h x ∧ x' + y ∈ Dom f := ⟨x, rfl, hdom⟩
    dsimp only [φ]
    simp only [hex, ↓reduceDIte]
    set x' := Classical.choose hex
    have hx' : h x' = h x ∧ x' + y ∈ Dom f := Classical.choose_spec hex
    have hreach : (partialInducedGraph f h).Reachable ⟨x' + y, hx'.2⟩ ⟨x + y, hdom⟩ := by
      by_cases heq : x' + y = x + y
      · have hsub : (⟨x' + y, hx'.2⟩ : Dom f) = ⟨x + y, hdom⟩ := Subtype.ext heq
        rw [hsub]
      · refine SimpleGraph.Adj.reachable ?_
        refine ⟨heq, x', x, ?_, hx'.1⟩
        calc x' + x = x' + x + (y + y) := by rw [bitString_add_self, add_zero]
          _ = (x' + y) + (x + y) := by
            rw [add_assoc x' x, add_left_comm x y, ← add_assoc, add_assoc x' y]
    have hfeq := hconst ⟨x' + y, hx'.2⟩ ⟨x + y, hdom⟩ hreach
    rw [xorFun_apply] at hxy
    rw [hfeq, hxy, Option.getD_some]

/-! ### 3. Theorem 17 and Corollary 18 (Coset Characterization of `NADT^⊕`) -/

/-- Convenience predicate: `f` is constant on every coset of `L` restricted to `Dom(f)`. -/
@[expose] def ConstOnCosets {n : ℕ} (f : PartialBoolFun n)
    (L : Submodule Bool (BitString n)) : Prop :=
  ∀ x y : BitString n, x + y ∈ L → ∀ b₁ b₂ : Bool, f x = some b₁ → f y = some b₂ → b₁ = b₂

/-- Helper: in `BitString n`, `s ⬝ᵥ x = s ⬝ᵥ y` iff `s ⬝ᵥ (x + y) = false`. -/
theorem dotProduct_eq_iff_add_eq_zero {n : ℕ} (s x y : BitString n) :
    dotProduct s x = dotProduct s y ↔ dotProduct s (x + y) = 0 := by
  rw [dotProduct_add]
  cases dotProduct s x <;> cases dotProduct s y <;> decide

/-- **Theorem 17**: There exists a `p`-bit `NADT^⊕` protocol for `f` iff there exists an
`(n - p)`-dimensional subspace `L ≤ {0, 1}^n` such that `f` is constant on every coset of `L`
restricted to `Dom(f)`. -/
theorem exists_nadtProtocol_iff_exists_subspace {n p : ℕ} (f : PartialBoolFun n) :
    (∃ P : NADTProtocol n p, P.Computes f) ↔
      ∃ L : Submodule Bool (BitString n),
        Module.finrank Bool L = n - p ∧ ConstOnCosets f L := by
  constructor
  · rintro ⟨P, hP⟩
    let S : Submodule Bool (BitString n) := Submodule.span Bool (Set.range P.queries)
    let SZ : Submodule (ZMod 2) (Fin n → ZMod 2) := submoduleZModIso (Fin n) S
    have hSZ_le : SZ ≤ Submodule.span (ZMod 2)
        (Set.range fun i : Fin p => toZModSpace (Fin n) (P.queries i)) := by
      rw [← (submoduleZModIso (Fin n)).le_symm_apply]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change P.queries i ∈ (submoduleZModIso (Fin n)).symm _
      rw [← toZModSpace_mem_submoduleZModIso, (submoduleZModIso (Fin n)).apply_symm_apply]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hfinS : Module.finrank Bool S ≤ p := by
      rw [← finrank_submoduleZModIso (ι := Fin n) S]
      change Module.finrank (ZMod 2) SZ ≤ p
      classical
      calc Module.finrank (ZMod 2) SZ
          ≤ Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2)
                (Set.range fun i : Fin p => toZModSpace (Fin n) (P.queries i))) :=
            Submodule.finrank_mono hSZ_le
        _ ≤ (Set.range fun i : Fin p => toZModSpace (Fin n) (P.queries i)).toFinset.card :=
            finrank_span_le_card _
        _ ≤ (Finset.univ : Finset (Fin p)).card := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = p := by simp
    let K : Submodule Bool (BitString n) := orthogonal S
    have hfinK : Module.finrank Bool K + Module.finrank Bool S = n := by
      simpa using finrank_orthogonal_add_finrank_bool S
    have hle : n - p ≤ Module.finrank Bool K := by omega
    obtain ⟨L, hLK, hfinL⟩ := exists_submodule_finrank_eq_bool K (n - p) hle
    refine ⟨L, hfinL, ?_⟩
    intro x y hxy b₁ b₂ hfx hfy
    have hKmem : x + y ∈ K := hLK hxy
    have hqeq : (fun i : Fin p => dotProduct (P.queries i) x) =
        (fun i : Fin p => dotProduct (P.queries i) y) := by
      ext i
      rw [dotProduct_eq_iff_add_eq_zero]
      exact (mem_orthogonal.mp hKmem) (P.queries i) (Submodule.subset_span ⟨i, rfl⟩)
    have h1 := hP x b₁ hfx
    have h2 := hP y b₂ hfy
    simp only [NADTProtocol.eval_apply, hqeq] at h1
    exact h1.symm.trans h2
  · rintro ⟨L, hfinL, hconst⟩
    classical
    let K : Submodule Bool (BitString n) := orthogonal L
    have hfinK : Module.finrank Bool K + Module.finrank Bool L = n := by
      simpa using finrank_orthogonal_add_finrank_bool L
    have hK_le : Module.finrank Bool K ≤ p := by omega
    let KZ : Submodule (ZMod 2) (Fin n → ZMod 2) := submoduleZModIso (Fin n) K
    have hKZ_dim : Module.finrank (ZMod 2) KZ = Module.finrank Bool K :=
      finrank_submoduleZModIso (ι := Fin n) K
    let B := Module.finBasis (ZMod 2) KZ
    let r := Module.finrank (ZMod 2) KZ
    have hr_le : r ≤ p := by omega
    let queries : Fin p → BitString n := fun i =>
      if hi : i.1 < r then (toZModSpace (Fin n)).symm (B ⟨i.1, hi⟩).1 else 0
    have hker : ∀ x y : BitString n,
        (fun i => dotProduct (queries i) x) = (fun i => dotProduct (queries i) y) →
        x + y ∈ L := by
      intro x y hqeq
      rw [← orthogonal_orthogonal_bool L, mem_orthogonal]
      intro w hw
      have hwZ : toZModSpace (Fin n) w ∈ KZ := toZModSpace_mem_submoduleZModIso.mpr hw
      have hrepr : toZModSpace (Fin n) w =
          ∑ j : Fin r, B.repr ⟨toZModSpace (Fin n) w, hwZ⟩ j • (B j).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (B.sum_repr ⟨toZModSpace (Fin n) w, hwZ⟩).symm
      apply bitEquiv.symm.injective
      rw [← toZModSpace_dotProduct, map_zero, hrepr, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_dotProduct]
      have hj_lt : j.1 < p := lt_of_lt_of_le j.2 hr_le
      have hq_j := congrFun hqeq ⟨j.1, hj_lt⟩
      dsimp only [queries] at hq_j
      simp only [j.2, ↓reduceDIte] at hq_j
      have hzero : dotProduct ((toZModSpace (Fin n)).symm (B j).1) (x + y) = 0 :=
        (dotProduct_eq_iff_add_eq_zero _ x y).mp hq_j
      have hdotZ : (B j).1 ⬝ᵥ toZModSpace (Fin n) (x + y) = 0 := by
        have h := congrArg bitEquiv.symm hzero
        rw [← toZModSpace_dotProduct, (toZModSpace (Fin n)).apply_symm_apply, map_zero] at h
        exact h
      rw [hdotZ, smul_zero]
    let combine : BitString p → Bool := fun a =>
      if hex : ∃ x' : BitString n, (fun i => dotProduct (queries i) x') = a ∧ x' ∈ Dom f then
        (f (Classical.choose hex)).getD false
      else
        false
    refine ⟨⟨queries, combine⟩, ?_⟩
    intro x b hfx
    have hdom : x ∈ Dom f := mem_dom_iff.mpr ⟨b, hfx⟩
    have hex : ∃ x' : BitString n,
        (fun i => dotProduct (queries i) x') = (fun i => dotProduct (queries i) x) ∧
        x' ∈ Dom f := ⟨x, rfl, hdom⟩
    rw [NADTProtocol.eval_apply]; dsimp only [combine]
    simp only [hex, ↓reduceDIte]
    set x' := Classical.choose hex
    have hx' : (fun i => dotProduct (queries i) x') = (fun i => dotProduct (queries i) x) ∧
        x' ∈ Dom f := Classical.choose_spec hex
    obtain ⟨b', hb'⟩ := mem_dom_iff.mp hx'.2
    have hmemL : x' + x ∈ L := hker x' x hx'.1
    have hbeq : b' = b := hconst x' x hmemL b' b hb' hfx
    rw [hb', hbeq, Option.getD_some]

/-- Corollary of Theorem 17: if `f` is constant on cosets of an `(n - p)`-dimensional subspace `L`,
then `NADT^⊕(f) ≤ p`. -/
theorem nadtComplexity_le_of_constOnCosets {n p : ℕ} {f : PartialBoolFun n}
    (L : Submodule Bool (BitString n)) (hdim : Module.finrank Bool L = n - p)
    (hconst : ConstOnCosets f L) : nadtComplexity f ≤ p := by
  obtain ⟨P, hP⟩ := (exists_nadtProtocol_iff_exists_subspace f).mpr ⟨L, hdim, hconst⟩
  exact nadtComplexity_le P hP

/-- **Corollary 18**: If `P = (h, φ)` is a `t`-bit one-way protocol for `F`, `L` is an
`(n - t)`-dimensional subspace of `{0, 1}^n`, and for every coset `v + L` the induced subgraph of
the partial `h`-induced graph on `Dom(f) ∩ (v + L)` is preconnected, then `NADT^⊕(f) ≤ t`. -/
theorem nadtComplexity_le_of_connected_cosets {n t : ℕ} {f : PartialBoolFun n}
    (P : OneWayProtocol n t) (hP : P.Computes f)
    (L : Submodule Bool (BitString n)) (hdim : Module.finrank Bool L = n - t)
    (hconn : ∀ v : BitString n,
      ((partialInducedGraph f P.alice).induce {x : Dom f | x.1 + v ∈ L}).Preconnected) :
    nadtComplexity f ≤ t := by
  refine nadtComplexity_le_of_constOnCosets L hdim ?_
  intro x y hxy b₁ b₂ hfx hfy
  have hx : x ∈ Dom f := mem_dom_iff.mpr ⟨b₁, hfx⟩
  have hy : y ∈ Dom f := mem_dom_iff.mpr ⟨b₂, hfy⟩
  have hx_mem : (⟨x, hx⟩ : Dom f) ∈ {z : Dom f | z.1 + y ∈ L} := hxy
  have hy_mem : (⟨y, hy⟩ : Dom f) ∈ {z : Dom f | z.1 + y ∈ L} := by
    change y + y ∈ L
    rw [bitString_add_self]
    exact L.zero_mem
  have hreach_sub := hconn y ⟨⟨x, hx⟩, hx_mem⟩ ⟨⟨y, hy⟩, hy_mem⟩
  have hreach : (partialInducedGraph f P.alice).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    obtain ⟨w⟩ := hreach_sub
    exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
  have hconst := (exists_bob_iff_const_on_components f P.alice).mp ⟨P.bob, hP⟩
  have hfeq := hconst ⟨x, hx⟩ ⟨y, hy⟩ hreach
  rw [hfx, hfy] at hfeq
  exact Option.some.inj hfeq

end Papers.lipics_icalp_2024_116
