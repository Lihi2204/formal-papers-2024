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

public import Papers.lipics_icalp_2024_116.Framework
public import Papers.lipics_icalp_2024_116.Isoperimetry

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Equality Between `D_cc^→(F)` and `NADT^⊕(f)` for Few Undefined Inputs (Section 4)

This module formalizes Section 4 of `lipics-icalp-2024-116`:
* **Lemma 20** (`lemma20_nadt_le_of_coset_partition`): if the `h`-induced partition corresponds to
  the cosets of an `(n - t)`-dimensional subspace `L`, then `NADT^⊕(f) ≤ t`.
* **Lemma 21** (`lemma21_goodShifts_rank_gt`): if the `h`-induced partition does not correspond to
  the cosets of any `(n - t)`-dimensional subspace, then `dim(span(goodShifts h)) ≥ n - t + 1`.
* **Lemma 22** (`lemma22_totalInducedGraph_components`, `lemma22_hypercube_embedding`): the
  connected components of the total `h`-induced graph are the cosets of `span(goodShifts h)`, and
  each coset admits a bijective graph homomorphism from the `k`-dimensional hypercube `Q_k`.
* **Lemma 23** (`lemma23_degree_lower`): every vertex of the total `h`-induced graph has degree
  at least `2 ^ n / 2 ^ t - 1`.
* **Theorem 19** (`theorem19_nadt_eq_oneWay`): if `D_cc^→(F) = t` and
  `undefCount f < C(n - t + 1, ⌊(n - t) / 2⌋ - 1)`, then `NADT^⊕(f) = t`.
-/

public section

namespace Papers.lipics_icalp_2024_116

open Cslib Cslib.BitString Module Finset

/-! ### 1. Coset Cardinality and Subspace Helpers -/

/-- The cardinality of a `Bool`-submodule `L ≤ BitString n` as a `Finset` is
`2 ^ finrank Bool L`. -/
theorem card_filter_mem_submodule {n : ℕ} (L : Submodule Bool (BitString n))
    [DecidablePred (· ∈ L)] :
    (Finset.univ.filter fun x : BitString n => x ∈ L).card = 2 ^ Module.finrank Bool L := by
  have h1 : (Finset.univ.filter fun x : BitString n => x ∈ L).card = Fintype.card L := by
    rw [Fintype.card_subtype]
  have h2 : Fintype.card L = Nat.card L := (Nat.card_eq_fintype_card).symm
  rw [h1, h2, natCard_submodule_bool]

/-- Every coset `v + L = {x | x + v ∈ L}` has cardinality `2 ^ finrank Bool L`. -/
theorem card_coset {n : ℕ} (L : Submodule Bool (BitString n)) (v : BitString n)
    [DecidablePred (· ∈ L)] :
    (Finset.univ.filter fun x : BitString n => x + v ∈ L).card = 2 ^ Module.finrank Bool L := by
  rw [← card_filter_mem_submodule L]
  refine Finset.card_bij (fun x _ => x + v) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    calc x₁ = (x₁ + v) + v := by rw [add_assoc, bitString_add_self, add_zero]
      _ = (x₂ + v) + v := by rw [h]
      _ = x₂ := by rw [add_assoc, bitString_add_self, add_zero]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y + v, ?_, by rw [add_assoc, bitString_add_self, add_zero]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [add_assoc, bitString_add_self, add_zero]

/-! ### 2. Lemma 20 and Lemma 21 -/

/-- Predicate expressing that the fibers of `h : BitString n → BitString t` coincide with the
cosets of a subspace `L ≤ BitString n`. -/
@[expose] def IsCosetPartition {n t : ℕ} (h : BitString n → BitString t)
    (L : Submodule Bool (BitString n)) : Prop :=
  ∀ x y : BitString n, h x = h y ↔ x + y ∈ L

/-- **Lemma 20**: If `P = (h, φ)` is a `t`-bit one-way protocol for `F` whose `h`-induced
partition corresponds to the cosets of an `(n - t)`-dimensional subspace `L`, then
`NADT^⊕(f) ≤ t`. -/
theorem lemma20_nadt_le_of_coset_partition {n t : ℕ} {f : PartialBoolFun n}
    (P : OneWayProtocol n t) (hP : P.Computes f)
    (L : Submodule Bool (BitString n)) (hdim : Module.finrank Bool L = n - t)
    (hpart : IsCosetPartition P.alice L) :
    nadtComplexity f ≤ t := by
  refine nadtComplexity_le_of_connected_cosets P hP L hdim fun v x y => ?_
  by_cases hxy : x = y
  · rw [hxy]
  · refine SimpleGraph.Adj.reachable ?_
    refine ⟨fun h => hxy (Subtype.ext (Subtype.ext h)), ?_⟩
    have hmem : x.1.1 + y.1.1 ∈ L := by
      have h1 : x.1.1 + v ∈ L := x.2
      have h2 : y.1.1 + v ∈ L := y.2
      have hsum : (x.1.1 + v) + (y.1.1 + v) = x.1.1 + y.1.1 := by
        calc (x.1.1 + v) + (y.1.1 + v) = (x.1.1 + y.1.1) + (v + v) := by
              rw [add_assoc, add_left_comm v y.1.1 v, ← add_assoc, add_assoc x.1.1 y.1.1]
          _ = x.1.1 + y.1.1 := by rw [bitString_add_self, add_zero]
      rw [← hsum]
      exact L.add_mem h1 h2
    exact ⟨x.1.1, y.1.1, rfl, (hpart x.1.1 y.1.1).mpr hmem⟩

/-- **Lemma 21**: If the `h`-induced partition does not correspond to the cosets of any
`(n - t)`-dimensional subspace of `{0, 1}^n`, then `span(goodShifts h)` has dimension at least
`n - t + 1` (i.e., `goodShifts h` contains at least `n - t + 1` linearly independent vectors). -/
theorem lemma21_goodShifts_rank_gt {n t : ℕ} (h : BitString n → BitString t)
    (hno : ¬ ∃ L : Submodule Bool (BitString n),
      Module.finrank Bool L = n - t ∧ IsCosetPartition h L) :
    n - t + 1 ≤ Module.finrank Bool (Submodule.span Bool (goodShifts h)) := by
  classical
  by_contra hlt
  set S := Submodule.span Bool (goodShifts h)
  have hS_le : Module.finrank Bool S ≤ n - t := by omega
  obtain ⟨C, hSC⟩ := exists_isCompl_bool S
  have hdim_SC : Module.finrank Bool S + Module.finrank Bool C = n := by
    have hmod := finrank_sup_add_finrank_inf_bool S C
    rw [hSC.sup_eq_top, hSC.inf_eq_bot, finrank_bot, add_zero] at hmod
    have htop : Module.finrank Bool (⊤ : Submodule Bool (BitString n)) = n := by
      rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fin_fun]
    linarith
  have hC_ge : (n - t) - Module.finrank Bool S ≤ Module.finrank Bool C := by omega
  obtain ⟨C', hC'C, hdimC'⟩ := exists_submodule_finrank_eq_bool C ((n - t) - Module.finrank Bool S)
    hC_ge
  let L := S ⊔ C'
  have hSL : S ≤ L := le_sup_left
  have hdisj : S ⊓ C' = ⊥ := by
    rw [eq_bot_iff]
    exact (inf_le_inf_left S hC'C).trans hSC.inf_eq_bot.le
  have hdimL : Module.finrank Bool L = n - t := by
    have hmod := finrank_sup_add_finrank_inf_bool S C'
    rw [hdisj, finrank_bot, add_zero, hdimC'] at hmod
    exact hmod.trans (Nat.add_sub_of_le hS_le)
  apply hno
  refine ⟨L, hdimL, ?_⟩
  -- Every good shift lies in `S ≤ L`, so `h x = h y → x + y ∈ L`.
  have hfwd : ∀ x y : BitString n, h x = h y → x + y ∈ L := fun x y hxy =>
    hSL (Submodule.subset_span ⟨x, y, rfl, hxy⟩)
  -- Show the converse `x + y ∈ L → h x = h y` by counting fibers!
  by_cases htn : n ≤ t
  · -- `n - t = 0`, so `L = ⊥` and `x + y ∈ L → x = y`.
    have hLbot : L = ⊥ := by
      have h0 : Module.finrank Bool L = 0 := by omega
      have hcard := card_filter_mem_submodule L
      rw [h0, pow_zero] at hcard
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx
        by_contra hne
        have hsub : ({0, x} : Finset (BitString n)) ⊆
            Finset.univ.filter (fun z : BitString n => z ∈ L) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | rfl
          · exact L.zero_mem
          · exact hx
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hne), hcard] at hle
        omega
      · rintro rfl; exact L.zero_mem
    intro x y
    refine ⟨hfwd x y, fun hmem => ?_⟩
    rw [hLbot, Submodule.mem_bot] at hmem
    have hxy : x = y := by
      calc x = (x + y) + y := by rw [add_assoc, bitString_add_self, add_zero]
        _ = 0 + y := by rw [hmem]
        _ = y := zero_add y
    rw [hxy]
  · -- `t < n`: each fiber `h⁻¹(a)` lies in a single coset of `L`, so `|h⁻¹(a)| ≤ 2^{n-t}`.
    -- Summing over `2^t` values of `a` gives `2^n = ∑ |h⁻¹(a)| ≤ 2^t * 2^{n-t} = 2^n`,
    -- forcing EVERY fiber to be an entire coset of `L`!
    have hfiber_le : ∀ a : BitString t,
        (Finset.univ.filter fun x : BitString n => h x = a).card ≤ 2 ^ (n - t) := by
      intro a
      by_cases hne : (Finset.univ.filter fun x : BitString n => h x = a).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
        have hsub : (Finset.univ.filter fun x : BitString n => h x = a) ⊆
            Finset.univ.filter fun x : BitString n => x + x₀ ∈ L := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hfwd x x₀ (hx.trans hx₀.symm)
        calc (Finset.univ.filter fun x : BitString n => h x = a).card
            ≤ (Finset.univ.filter fun x : BitString n => x + x₀ ∈ L).card :=
              Finset.card_le_card hsub
          _ = 2 ^ Module.finrank Bool L := card_coset L x₀
          _ = 2 ^ (n - t) := by rw [hdimL]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hsum_eq : ∑ a : BitString t,
        (Finset.univ.filter fun x : BitString n => h x = a).card = 2 ^ n := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := h) (s := (Finset.univ : Finset (BitString n)))
        (t := (Finset.univ : Finset (BitString t))) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
      exact hcard.symm
    have hsum_top : ∑ _a : BitString t, 2 ^ (n - t) = 2 ^ n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        smul_eq_mul, ← pow_add, show t + (n - t) = n by omega]
    have hfiber_eq : ∀ a : BitString t,
        (Finset.univ.filter fun x : BitString n => h x = a).card = 2 ^ (n - t) := by
      intro a
      by_contra hne
      have hlt_a : (Finset.univ.filter fun x : BitString n => h x = a).card < 2 ^ (n - t) :=
        lt_of_le_of_ne (hfiber_le a) hne
      have hlt_sum := Finset.sum_lt_sum (fun b _ => hfiber_le b) ⟨a, Finset.mem_univ a, hlt_a⟩
      omega
    intro x y
    refine ⟨hfwd x y, fun hxy => ?_⟩
    set F := Finset.univ.filter fun z : BitString n => h z = h y
    set C_y := Finset.univ.filter fun z : BitString n => z + y ∈ L
    have hsub : F ⊆ C_y := by
      intro z hz
      simp only [F, C_y, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hfwd z y hz
    have hcard_eq : F.card = C_y.card := by
      rw [hfiber_eq (h y), card_coset L y, hdimL]
    have hFeq : F = C_y := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hx_mem : x ∈ C_y := by simp [C_y, hxy]
    rw [← hFeq] at hx_mem
    simpa [F] using hx_mem

/-! ### 3. Lemma 22 (Connected Components and Hypercube Embedding) -/

/-- Every `Bool`-submodule spanned by a set `D ⊆ BitString n` admits a basis of `k = finrank`
elements drawn from `D`. -/
theorem exists_basis_subset {n : ℕ} (D : Set (BitString n)) :
    ∃ e : Fin (Module.finrank Bool (Submodule.span Bool D)) → BitString n,
      (∀ i, e i ∈ D) ∧
      LinearIndependent (ZMod 2) (fun i => toZModSpace (Fin n) (e i)) ∧
      Submodule.span Bool (Set.range e) = Submodule.span Bool D := by
  classical
  set S := Submodule.span Bool D
  set SZ := submoduleZModIso (Fin n) S
  set DZ : Set (Fin n → ZMod 2) := toZModSpace (Fin n) '' D
  have hSZ_eq : SZ = Submodule.span (ZMod 2) DZ := by
    refine le_antisymm ?_ ?_
    · rw [← (submoduleZModIso (Fin n)).le_symm_apply]
      refine Submodule.span_le.mpr fun x hx => ?_
      change x ∈ (submoduleZModIso (Fin n)).symm (Submodule.span (ZMod 2) DZ)
      rw [← toZModSpace_mem_submoduleZModIso, (submoduleZModIso (Fin n)).apply_symm_apply]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact toZModSpace_mem_submoduleZModIso.mpr (Submodule.subset_span hx)
  -- Pull `DZ` into `SZ` and extract a basis of `SZ` from it.
  let DZ_sub : Set SZ := {z | z.1 ∈ DZ}
  have hspan_top : Submodule.span (ZMod 2) DZ_sub = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z.1 ∈ Submodule.span (ZMod 2) DZ := hSZ_eq ▸ z.2
    have hmap : Submodule.map SZ.subtype (Submodule.span (ZMod 2) DZ_sub) =
        Submodule.span (ZMod 2) DZ := by
      rw [Submodule.map_span]
      congr 1
      ext w
      simp only [Set.mem_image, Submodule.coe_subtype, Subtype.exists, DZ_sub, Set.mem_ofPred_eq,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨hSZ_eq.symm ▸ Submodule.subset_span hw, hw⟩⟩
    rw [← hmap, Submodule.mem_map] at hz
    obtain ⟨w, hw, hweq⟩ := hz
    exact Subtype.ext hweq ▸ hw
  obtain ⟨I, hIsub, hIspan, hIli⟩ := exists_linearIndependent (ZMod 2) DZ_sub
  have hIspan_top : Submodule.span (ZMod 2) I = ⊤ := by
    rw [hIspan, hspan_top]
  let bI : Basis I (ZMod 2) SZ :=
    Basis.mk hIli (by rw [Subtype.range_coe_subtype]; exact hIspan_top.ge)
  have hIcard : Nat.card I = Module.finrank Bool S := by
    rw [← finrank_submoduleZModIso (ι := Fin n) S]
    exact (Module.finrank_eq_nat_card_basis bI).symm
  have hIfin : Finite I := Module.Finite.finite_basis bI
  let eqv : Fin (Module.finrank Bool S) ≃ I :=
    (Finite.equivFinOfCardEq hIcard).symm
  let e : Fin (Module.finrank Bool S) → BitString n :=
    fun i => (toZModSpace (Fin n)).symm (eqv i).1.1
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i
    have hmem : (eqv i).1 ∈ DZ_sub := hIsub (eqv i).2
    obtain ⟨x, hxD, hxeq⟩ := hmem
    have : e i = x := by
      dsimp only [e]
      rw [← hxeq, (toZModSpace (Fin n)).symm_apply_apply]
    exact this ▸ hxD
  · have hli1 :
        LinearIndependent (ZMod 2) (fun i : Fin (Module.finrank Bool S) => (eqv i).1.1) := by
      have h1 : LinearIndependent (ZMod 2) (fun x : I => x.1) := hIli
      have h2 := h1.comp eqv eqv.injective
      exact h2.map' SZ.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hfun : (fun i => toZModSpace (Fin n) (e i)) = (fun i => (eqv i).1.1) := by
      ext i j
      exact congrFun ((toZModSpace (Fin n)).apply_symm_apply (eqv i).1.1) j
    rwa [hfun]
  · refine (submoduleZModIso (Fin n)).injective ?_
    change submoduleZModIso (Fin n) (Submodule.span Bool (Set.range e)) = SZ
    refine le_antisymm ?_ ?_
    · rw [← (submoduleZModIso (Fin n)).le_symm_apply]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change e i ∈ (submoduleZModIso (Fin n)).symm SZ
      rw [(submoduleZModIso (Fin n)).symm_apply_apply]
      have hmem : (eqv i).1 ∈ DZ_sub := hIsub (eqv i).2
      obtain ⟨x, hxD, hxeq⟩ := hmem
      have : e i = x := by
        dsimp only [e]
        rw [← hxeq, (toZModSpace (Fin n)).symm_apply_apply]
      exact this ▸ Submodule.subset_span hxD
    · intro z hz
      have hmem_top : (⟨z, hz⟩ : SZ) ∈ Submodule.span (ZMod 2) I := hIspan_top ▸ Submodule.mem_top
      have hsub_map : Submodule.map SZ.subtype (Submodule.span (ZMod 2) I) ≤
          submoduleZModIso (Fin n) (Submodule.span Bool (Set.range e)) := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨w, hwI, rfl⟩
        set i := eqv.symm ⟨w, hwI⟩
        have heq : toZModSpace (Fin n) (e i) = w.1 := by
          dsimp only [e, i]
          rw [Equiv.apply_symm_apply]
          exact (toZModSpace (Fin n)).apply_symm_apply w.1
        change w.1 ∈ submoduleZModIso (Fin n) (Submodule.span Bool (Set.range e))
        rw [← heq]
        exact toZModSpace_mem_submoduleZModIso.mpr (Submodule.subset_span ⟨i, rfl⟩)
      exact hsub_map (Submodule.mem_map.mpr ⟨⟨z, hz⟩, hmem_top, rfl⟩)

/-- **Lemma 22 (Part 1)**: The connected components of `totalInducedGraph h` are the cosets of
`S = span(goodShifts h)`: two vertices `x, y` are reachable iff `x + y ∈ S`. -/
theorem lemma22_totalInducedGraph_components {n t : ℕ} (h : BitString n → BitString t)
    (x y : BitString n) :
    (totalInducedGraph h).Reachable x y ↔ x + y ∈ Submodule.span Bool (goodShifts h) := by
  set S := Submodule.span Bool (goodShifts h)
  constructor
  · intro hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil =>
      rw [bitString_add_self]
      exact S.zero_mem
    | @cons u v z hadj _ ih =>
      have h1 : u + v ∈ S := Submodule.subset_span hadj.2
      have hsum : (u + v) + (v + z) = u + z := by
        calc (u + v) + (v + z) = u + ((v + v) + z) := by rw [add_assoc, ← add_assoc v v z]
          _ = u + z := by rw [bitString_add_self, zero_add]
      rw [← hsum]
      exact S.add_mem h1 ih
  · intro hmem
    -- Induct on `x + y ∈ Submodule.span Bool (goodShifts h)`.
    have hstep : ∀ d : BitString n, d ∈ S → ∀ a : BitString n,
        (totalInducedGraph h).Reachable a (a + d) := by
      intro d hd
      refine Submodule.span_induction (s := goodShifts h)
        (p := fun d _ => ∀ a : BitString n, (totalInducedGraph h).Reachable a (a + d))
        ?_ ?_ ?_ ?_ hd
      · intro g hg a
        by_cases hg0 : g = 0
        · rw [hg0, add_zero]
        · refine SimpleGraph.Adj.reachable ⟨fun heq => hg0 ?_, ?_⟩
          · calc g = a + (a + g) := by rw [← add_assoc, bitString_add_self, zero_add]
              _ = a + a := by rw [← heq]
              _ = 0 := bitString_add_self a
          · rwa [← add_assoc, bitString_add_self, zero_add]
      · intro a; rw [add_zero]
      · intro d₁ d₂ _ _ ih₁ ih₂ a
        have h1 := ih₁ a
        have h2 := ih₂ (a + d₁)
        rw [add_assoc] at h2
        exact h1.trans h2
      · intro c d' _ ih a
        cases c
        · change (totalInducedGraph h).Reachable a (a + 0)
          rw [add_zero]
        · change (totalInducedGraph h).Reachable a (a + d')
          exact ih a
    have hxy := hstep (x + y) hmem x
    rwa [← add_assoc, bitString_add_self, zero_add] at hxy

/-- **Lemma 22 (Part 2)**: For `k = finrank Bool (span (goodShifts h))` and any coset
`v + span(goodShifts h)`, there is a map `q : BitString k → BitString n` which is a bijection onto
the coset `{x | x + v ∈ span(goodShifts h)}` and a graph homomorphism from `hypercubeGraph k` into
`totalInducedGraph h`. -/
theorem lemma22_hypercube_embedding {n t : ℕ} (h : BitString n → BitString t) (v : BitString n) :
    ∃ q : BitString (Module.finrank Bool (Submodule.span Bool (goodShifts h))) → BitString n,
      Function.Injective q ∧
      (∀ w, q w + v ∈ Submodule.span Bool (goodShifts h)) ∧
      (∀ x, x + v ∈ Submodule.span Bool (goodShifts h) → ∃ w, q w = x) ∧
      (∀ w₁ w₂, (hypercubeGraph _).Adj w₁ w₂ → (totalInducedGraph h).Adj (q w₁) (q w₂)) := by
  classical
  set S := Submodule.span Bool (goodShifts h)
  set k := Module.finrank Bool S
  obtain ⟨e, heD, heli, hespan⟩ := exists_basis_subset (goodShifts h)
  let q : BitString k → BitString n := fun w => v + ∑ i : Fin k, w i • e i
  have hsum_mem : ∀ w : BitString k, (∑ i : Fin k, w i • e i) ∈ S := fun w =>
    Submodule.sum_mem S fun i _ => S.smul_mem (w i) (Submodule.subset_span (heD i))
  have hinj : Function.Injective q := by
    intro w₁ w₂ hq
    have hdiff : ∑ i : Fin k, (w₁ i + w₂ i) • e i = 0 := by
      have h1 : v + ∑ i : Fin k, w₁ i • e i = v + ∑ i : Fin k, w₂ i • e i := hq
      have h2 : ∑ i : Fin k, w₁ i • e i = ∑ i : Fin k, w₂ i • e i := add_left_cancel h1
      calc ∑ i : Fin k, (w₁ i + w₂ i) • e i
          = (∑ i : Fin k, w₁ i • e i) + (∑ i : Fin k, w₂ i • e i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => add_smul _ _ _
        _ = (∑ i : Fin k, w₂ i • e i) + (∑ i : Fin k, w₂ i • e i) := by rw [h2]
        _ = 0 := bitString_add_self _
    have hdiffZ : ∑ i : Fin k, bitEquiv.symm (w₁ i + w₂ i) • toZModSpace (Fin n) (e i) = 0 := by
      have h := congrArg (toZModSpace (Fin n)) hdiff
      rw [map_sum, map_zero] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => ?_
      ext j
      simp only [Pi.smul_apply, toZModSpace_apply, smul_eq_mul, ← map_mul]
    have hzero := Fintype.linearIndependent_iff.mp heli _ hdiffZ
    ext i
    have hi : w₁ i + w₂ i = false := bitEquiv.symm.injective (by rw [hzero i]; rfl)
    cases hw1 : w₁ i <;> cases hw2 : w₂ i
    · rfl
    · rw [hw1, hw2] at hi; exact absurd hi (by decide)
    · rw [hw1, hw2] at hi; exact absurd hi (by decide)
    · rfl
  refine ⟨q, hinj, ?_, ?_, ?_⟩
  · intro w
    have hqv : q w + v = ∑ i : Fin k, w i • e i := by
      dsimp only [q]
      rw [add_comm v, add_assoc, bitString_add_self, add_zero]
    rw [hqv]
    exact hsum_mem w
  · intro x hx
    have hx' : x + v ∈ Submodule.span Bool (Set.range e) := by rwa [hespan]
    have hex_comb : ∀ u ∈ Submodule.span Bool (Set.range e),
        ∃ w : BitString k, ∑ i : Fin k, w i • e i = u := by
      intro u hu
      refine Submodule.span_induction (s := Set.range e)
        (p := fun u _ => ∃ w : BitString k, ∑ i : Fin k, w i • e i = u) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩
        refine ⟨fun i => decide (i = j), ?_⟩
        rw [Finset.sum_eq_single j]
        · simp only [decide_true]
          exact one_smul Bool (e j)
        · intro i _ hij
          simp only [hij, decide_false]
          exact zero_smul Bool (e i)
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · refine ⟨0, by simp⟩
      · rintro u₁ u₂ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
        refine ⟨w₁ + w₂, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => add_smul _ _ _
      · rintro c u _ ⟨w, rfl⟩
        cases c
        · refine ⟨0, ?_⟩
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
          exact (zero_smul Bool _).symm
        · refine ⟨w, (one_smul Bool _).symm⟩
    obtain ⟨w, hw⟩ := hex_comb (x + v) hx'
    refine ⟨w, ?_⟩
    dsimp only [q]
    rw [hw, add_comm x v, ← add_assoc, bitString_add_self, zero_add]
  · intro w₁ w₂ hadj
    obtain ⟨j, hw2⟩ := hammingDist_eq_one_iff_exists_flipBit.mp hadj
    have hne : q w₁ ≠ q w₂ := fun heq => by
      have hw := hinj heq
      rw [hw] at hadj
      simp at hadj
    have hsum_q : q w₁ + q w₂ = e j := by
      have h1 : q w₁ + q w₂ = ∑ i : Fin k, (w₁ i + w₂ i) • e i := by
        dsimp only [q]
        calc (v + ∑ i, w₁ i • e i) + (v + ∑ i, w₂ i • e i)
            = (v + v) + ((∑ i, w₁ i • e i) + (∑ i, w₂ i • e i)) := by
                rw [add_assoc v, add_left_comm (∑ i, w₁ i • e i) v, ← add_assoc v v]
          _ = (∑ i, w₁ i • e i) + (∑ i, w₂ i • e i) := by rw [bitString_add_self, zero_add]
          _ = ∑ i, (w₁ i + w₂ i) • e i := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
      rw [h1, Finset.sum_eq_single j]
      · rw [hw2, flipBit_apply_same]
        cases hbj : w₁ j
        · change (false + true) • e j = e j
          exact one_smul Bool (e j)
        · change (true + false) • e j = e j
          exact one_smul Bool (e j)
      · intro i _ hij
        rw [hw2, flipBit_apply_ne w₁ hij]
        cases hbi : w₁ i
        · change (false + false) • e i = 0
          exact zero_smul Bool (e i)
        · change (true + true) • e i = 0
          exact zero_smul Bool (e i)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact ⟨hne, hsum_q ▸ heD j⟩

/-! ### 4. Lemma 23 (Minimum Degree of the Total `h`-Induced Graph) -/

instance instDecidableIsGoodShift {n t : ℕ} (h : BitString n → BitString t) :
    DecidablePred (IsGoodShift h) := fun Δ => by
  rw [isGoodShift_iff]
  infer_instance

instance instDecidableTotalInducedGraphAdj {n t : ℕ} (h : BitString n → BitString t) :
    DecidableRel (totalInducedGraph h).Adj := fun x y => by
  change Decidable (x ≠ y ∧ IsGoodShift h (x + y))
  infer_instance

/-- **Lemma 23**: Every vertex `v` in `totalInducedGraph h` (for `h : BitString n → BitString t`)
has degree at least `2 ^ n / 2 ^ t - 1`. -/
theorem lemma23_degree_lower {n t : ℕ} (h : BitString n → BitString t) (v : BitString n) :
    2 ^ n / 2 ^ t - 1 ≤
      (Finset.univ.filter fun u : BitString n => (totalInducedGraph h).Adj v u).card := by
  classical
  have hsum : ∑ a : BitString t,
      (Finset.univ.filter fun x : BitString n => h x = a).card = 2 ^ n := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := h) (s := (Finset.univ : Finset (BitString n)))
      (t := (Finset.univ : Finset (BitString t))) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact hcard.symm
  have hex : ∃ a : BitString t,
      2 ^ n / 2 ^ t ≤ (Finset.univ.filter fun x : BitString n => h x = a).card := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ a : BitString t,
        (Finset.univ.filter fun x : BitString n => h x = a).card ≤ 2 ^ n / 2 ^ t - 1 := by
      intro a; have := hall a; omega
    have hle_sum : 2 ^ n ≤ 2 ^ t * (2 ^ n / 2 ^ t - 1) := by
      calc 2 ^ n = ∑ a : BitString t,
            (Finset.univ.filter fun x : BitString n => h x = a).card := hsum.symm
        _ ≤ ∑ _a : BitString t, (2 ^ n / 2 ^ t - 1) := Finset.sum_le_sum fun a _ => hlt_all a
        _ = 2 ^ t * (2 ^ n / 2 ^ t - 1) := by simp
    have hpos_t : 0 < 2 ^ t := by positivity
    by_cases hq0 : 2 ^ n / 2 ^ t = 0
    · have h0 : 2 ^ n / 2 ^ t - 1 = 0 := by omega
      rw [h0, mul_zero] at hle_sum
      have : 0 < 2 ^ n := by positivity
      omega
    · have hq_pos : 0 < 2 ^ n / 2 ^ t := Nat.pos_of_ne_zero hq0
      have hmul_le : 2 ^ t * (2 ^ n / 2 ^ t) ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) (2 ^ t)
      have hmul_lt : 2 ^ t * (2 ^ n / 2 ^ t - 1) < 2 ^ t * (2 ^ n / 2 ^ t) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos_t
      omega
  obtain ⟨a, ha⟩ := hex
  set F := Finset.univ.filter fun x : BitString n => h x = a
  by_cases hF0 : F.card = 0
  · omega
  · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hF0)
    have hx₀_eq : h x₀ = a := (Finset.mem_filter.mp hx₀).2
    have hcard_er : (F.erase x₀).card = F.card - 1 := by
      have := Finset.card_erase_add_one hx₀; omega
    have hinj : (F.erase x₀).card ≤
        (Finset.univ.filter fun u : BitString n => (totalInducedGraph h).Adj v u).card := by
      refine Finset.card_le_card_of_injOn (fun x => v + (x₀ + x)) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_erase, F, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx ⊢
        refine ⟨?_, x₀, x, ?_, hx₀_eq.trans hx.2.symm⟩
        · intro heq
          have h0 : x₀ + x = 0 := by
            have h' := congrArg (v + ·) heq
            simpa only [← add_assoc, bitString_add_self, zero_add] using h'.symm
          have hxx : x = x₀ := by
            calc x = x₀ + (x₀ + x) := by rw [← add_assoc, bitString_add_self, zero_add]
              _ = x₀ + 0 := by rw [h0]
              _ = x₀ := add_zero x₀
          exact hx.1 hxx
        · rw [← add_assoc, bitString_add_self, zero_add]
      · intro x₁ _ x₂ _ heq
        have h1 : x₀ + x₁ = x₀ + x₂ := add_left_cancel heq
        exact add_left_cancel h1
    omega

/-! ### 5. Theorem 19 (Main Equality Theorem) -/

/-- **Theorem 19**: If `D_cc^→(F) = t` and `f` is undefined on fewer than
`C(n - t + 1, ⌊(n - t) / 2⌋ - 1)` inputs, then `NADT^⊕(f) = t`. -/
theorem theorem19_nadt_eq_oneWay {n t : ℕ} {f : PartialBoolFun n}
    (hcc : oneWayComplexity f = t)
    (hundef : undefCount f < Nat.choose (n - t + 1) ((n - t) / 2 - 1)) :
    nadtComplexity f = t := by
  classical
  subst hcc
  have hge : oneWayComplexity f ≤ nadtComplexity f := oneWayComplexity_le_nadtComplexity f
  refine le_antisymm ?_ hge
  set t := oneWayComplexity f
  have htn : t ≤ n := oneWayComplexity_le_self f
  obtain ⟨P, hP⟩ := exists_oneWayProtocol_of_oneWayComplexity f
  -- Case 1: `P.alice`-partition corresponds to cosets of an `(n - t)`-dim subspace → Lemma 20.
  by_cases hcos : ∃ L : Submodule Bool (BitString n),
      Module.finrank Bool L = n - t ∧ IsCosetPartition P.alice L
  · obtain ⟨L, hdim, hpart⟩ := hcos
    exact lemma20_nadt_le_of_coset_partition P hP L hdim hpart
  · -- Case 2: `S := span(goodShifts P.alice)` has dimension `k ≥ n - t + 1`.
    -- We show every coset of `S` stays preconnected in `partialInducedGraph f P.alice`, yielding
    -- `nadtComplexity f ≤ n - k < t`, contradicting `hge`!
    exfalso
    set S := Submodule.span Bool (goodShifts P.alice)
    set k := Module.finrank Bool S
    have hk_ge : n - t + 1 ≤ k := lemma21_goodShifts_rank_gt P.alice hcos
    have hk_le : k ≤ n := by
      dsimp only [k]
      rw [← finrank_submoduleZModIso (ι := Fin n) S]
      have h := Submodule.finrank_le (submoduleZModIso (Fin n) S)
      simpa [Module.finrank_fin_fun] using h
    set m := n - t + 1
    have hm1 : 1 ≤ m := by omega
    have hmk : m ≤ k := hk_ge
    have hmid_eq : (m - 1) / 2 = (n - t) / 2 := by simp [m]
    -- Show every coset of `S` induces a preconnected subgraph of `partialInducedGraph f P.alice`.
    have hconn : ∀ v : BitString n,
        ((partialInducedGraph f P.alice).induce {x : Dom f | x.1 + v ∈ S}).Preconnected := by
      intro v
      by_contra hnot_conn
      unfold SimpleGraph.Preconnected at hnot_conn
      push Not at hnot_conn
      obtain ⟨u₁, u₂, hnot_reach⟩ := hnot_conn
      set Gv := (partialInducedGraph f P.alice).induce {x : Dom f | x.1 + v ∈ S}
      -- Let `C₁` be the connected component of `u₁` in `Gv`, and `C₂` its complement in `Gv`.
      let C₁ : Finset (BitString n) :=
        Finset.univ.filter fun x => ∃ hx : x ∈ Dom f, ∃ hxv : x + v ∈ S,
          Gv.Reachable u₁ ⟨⟨x, hx⟩, hxv⟩
      let C₂ : Finset (BitString n) :=
        Finset.univ.filter fun x => ∃ hx : x ∈ Dom f, ∃ hxv : x + v ∈ S,
          ¬ Gv.Reachable u₁ ⟨⟨x, hx⟩, hxv⟩
      have hu₁_mem : u₁.1.1 ∈ C₁ := by
        simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u₁.1.2, u₁.2, SimpleGraph.Reachable.refl u₁⟩
      have hu₂_mem : u₂.1.1 ∈ C₂ := by
        simp only [C₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u₂.1.2, u₂.2, hnot_reach⟩
      have hC₁_pos : 0 < C₁.card := Finset.card_pos.mpr ⟨u₁.1.1, hu₁_mem⟩
      have hC₂_pos : 0 < C₂.card := Finset.card_pos.mpr ⟨u₂.1.1, hu₂_mem⟩
      have hdisj : Disjoint C₁ C₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        obtain ⟨hx, hxv, hr⟩ := hx1
        obtain ⟨_, _, hnr⟩ := hx2
        exact hnr hr
      have hsub_coset : C₁ ∪ C₂ ⊆ Finset.univ.filter fun x : BitString n => x + v ∈ S := by
        intro x hx
        simp only [Finset.mem_union, C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨_, hxv, _⟩ | ⟨_, hxv, _⟩ <;> exact hxv
      have hsum_le : C₁.card + C₂.card ≤ 2 ^ k := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card hsub_coset).trans_eq (card_coset S v)
      -- Choose `A` to be the smaller of `C₁` and `C₂`.
      have hA_exists : ∃ A : Finset (BitString n),
          0 < A.card ∧ A.card ≤ 2 ^ (k - 1) ∧
          (∀ x ∈ A, x + v ∈ S) ∧
          (∀ a ∈ A, ∀ z : BitString n, (totalInducedGraph P.alice).Adj a z →
            z ∉ A → z ∈ undefSet f) := by
        have hno_edge : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ (totalInducedGraph P.alice).Adj a b := by
          intro a ha b hb hadj
          simp only [C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          obtain ⟨haD, hav, hra⟩ := ha
          obtain ⟨hbD, hbv, hnrb⟩ := hb
          exact hnrb (hra.trans (SimpleGraph.Adj.reachable hadj))
        have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rcases le_total C₁.card C₂.card with h12 | h21
        · refine ⟨C₁, hC₁_pos, by omega,
            fun x hx => by simpa [C₁] using (Finset.mem_filter.mp hx).2.choose_spec.choose,
            fun a ha z hadj hzA => ?_⟩
          rw [mem_undefSet_iff]
          by_contra hne_none
          have hzD : z ∈ Dom f := by
            rw [mem_dom_iff]
            cases hfz : f z
            · exact absurd hfz hne_none
            · exact ⟨_, rfl⟩
          have hav : a + v ∈ S := (Finset.mem_filter.mp ha).2.choose_spec.choose
          have hzv : z + v ∈ S := by
            have haz : a + z ∈ S := Submodule.subset_span hadj.2
            have hsum : (a + z) + (a + v) = z + v := by
              calc (a + z) + (a + v) = (a + a) + (z + v) := by
                    rw [add_assoc a z, add_left_comm z a v, ← add_assoc a a]
                _ = z + v := by rw [bitString_add_self, zero_add]
            rw [← hsum]
            exact S.add_mem haz hav
          have hzC₂ : z ∈ C₂ := by
            simp only [C₂, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hzD, hzv, fun hreach => hzA ?_⟩
            simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hzD, hzv, hreach⟩
          exact hno_edge a ha z hzC₂ hadj
        · refine ⟨C₂, hC₂_pos, by omega,
            fun x hx => by simpa [C₂] using (Finset.mem_filter.mp hx).2.choose_spec.choose,
            fun a ha z hadj hzA => ?_⟩
          rw [mem_undefSet_iff]
          by_contra hne_none
          have hzD : z ∈ Dom f := by
            rw [mem_dom_iff]
            cases hfz : f z
            · exact absurd hfz hne_none
            · exact ⟨_, rfl⟩
          have hav : a + v ∈ S := (Finset.mem_filter.mp ha).2.choose_spec.choose
          have hzv : z + v ∈ S := by
            have haz : a + z ∈ S := Submodule.subset_span hadj.2
            have hsum : (a + z) + (a + v) = z + v := by
              calc (a + z) + (a + v) = (a + a) + (z + v) := by
                    rw [add_assoc a z, add_left_comm z a v, ← add_assoc a a]
                _ = z + v := by rw [bitString_add_self, zero_add]
            rw [← hsum]
            exact S.add_mem haz hav
          have hzC₁ : z ∈ C₁ := by
            simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hzD, hzv, ?_⟩
            by_contra hnr
            apply hzA
            simp only [C₂, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hzD, hzv, hnr⟩
          exact hno_edge z hzC₁ a ha hadj.symm
      obtain ⟨A, hA_pos, hA_hi, hA_coset, hA_bd⟩ := hA_exists
      -- Split on whether `|A| < V(m, (m - 1) / 2 - 2)` or `≥`.
      by_cases hsmall : A.card < hammingBallVol m ((m - 1) / 2 - 2)
      · -- Small `|A|` case: use Lemma 23 (high degree `≥ 2^{n-t} - 1`).
        obtain ⟨a, haA⟩ := Finset.card_pos.mp hA_pos
        set N := Finset.univ.filter fun z : BitString n => (totalInducedGraph P.alice).Adj a z
        have hN_ge : 2 ^ (n - t) - 1 ≤ N.card := by
          have hdeg := lemma23_degree_lower P.alice a
          have hdiv : 2 ^ n / 2 ^ t = 2 ^ (n - t) := by
            rw [show 2 ^ n = 2 ^ (n - t) * 2 ^ t by rw [← pow_add, Nat.sub_add_cancel htn],
              Nat.mul_div_cancel _ (by positivity)]
          rwa [hdiv] at hdeg
        have hsub_u : N \ A ⊆ undefSet f := fun z hz => by
          rw [Finset.mem_sdiff] at hz
          exact hA_bd a haA z (Finset.mem_filter.mp hz.1).2 hz.2
        have ha_not_N : a ∉ N := by
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (totalInducedGraph P.alice).loopless.irrefl a
        have hNA_inter : (N ∩ A).card ≤ A.card - 1 := by
          have hsub : N ∩ A ⊆ A.erase a := by
            intro z hz
            rw [Finset.mem_inter] at hz
            exact Finset.mem_erase.mpr ⟨fun h => ha_not_N (h ▸ hz.1), hz.2⟩
          calc (N ∩ A).card ≤ (A.erase a).card := Finset.card_le_card hsub
            _ = A.card - 1 := by have := Finset.card_erase_add_one haA; omega
        have hcard_sdiff : N.card - (A.card - 1) ≤ (N \ A).card := by
          have h := Finset.card_sdiff_add_card_inter N A
          omega
        have hundef_ge : 2 ^ (m - 1) - A.card ≤ undefCount f := by
          have hm_sub : m - 1 = n - t := by omega
          have h1 : (N \ A).card ≤ undefCount f := Finset.card_le_card hsub_u
          rw [hm_sub]
          omega
        -- Notice `m ≥ 5` (since for `m ≤ 4`, `V(m, 0) = 1 ≤ A.card`, contradicting `hsmall`).
        have hm5 : 5 ≤ m := by
          by_contra hm4
          have h0 : (m - 1) / 2 - 2 = 0 := by omega
          rw [h0, hammingBallVol_zero] at hsmall
          omega
        have hvol_gap : Nat.choose m ((m - 1) / 2 - 1) ≤
            2 ^ (m - 1) - hammingBallVol m ((m - 1) / 2 - 2) := by
          have hhalf := hammingBallVol_half_le hm1
          set r₀ := (m - 1) / 2 - 2
          have hr1 : r₀ + 1 = (m - 1) / 2 - 1 := by omega
          have hr2 : r₀ + 2 = (m - 1) / 2 := by omega
          rw [← hr1]
          have hstep1 : hammingBallVol m (r₀ + 1) =
              hammingBallVol m r₀ + Nat.choose m (r₀ + 1) := hammingBallVol_succ m r₀
          have hstep2 : hammingBallVol m (r₀ + 1) ≤ hammingBallVol m ((m - 1) / 2) :=
            hammingBallVol_mono (by omega)
          omega
        rw [hmid_eq] at hvol_gap hsmall
        omega
      · -- Large `|A|` case: pull `A` back along Lemma 22's hypercube embedding and apply Lemma 24!
        push Not at hsmall
        obtain ⟨q, hq_inj, hq_mem, hq_surj, hq_hom⟩ := lemma22_hypercube_embedding P.alice v
        let A' : Finset (BitString k) := Finset.univ.filter fun w => q w ∈ A
        have hA'_card : A'.card = A.card := by
          refine Finset.card_bij (fun w _ => q w) ?_ ?_ ?_
          · intro w hw; exact (Finset.mem_filter.mp hw).2
          · intro w₁ _ w₂ _ h; exact hq_inj h
          · intro x hx
            obtain ⟨w, rfl⟩ := hq_surj x (hA_coset x hx)
            exact ⟨w, by simp [A', hx], rfl⟩
        have hbd_le : (vertexBoundary A').card ≤ undefCount f := by
          refine Finset.card_le_card_of_injOn q ?_ (fun _ _ _ _ h => hq_inj h)
          intro w hw
          simp only [Finset.mem_coe] at hw ⊢
          rw [mem_vertexBoundary_iff] at hw
          obtain ⟨hwA', u, huA', hduw⟩ := hw
          have huA : q u ∈ A := (Finset.mem_filter.mp huA').2
          have hqwA : q w ∉ A := fun h => hwA' (by simp [A', h])
          have hadj : (totalInducedGraph P.alice).Adj (q u) (q w) := hq_hom u w hduw
          exact hA_bd (q u) huA (q w) hadj hqwA
        have hlem24 := lemma24_boundary_lower hm1 hmk (hA'_card.symm ▸ hsmall)
          (hA'_card.symm ▸ hA_hi)
        rw [hmid_eq] at hlem24
        omega
    -- Every coset of `S` is preconnected in `partialInducedGraph f P.alice`!
    -- Apply Corollary 18 with `t' = n - k` (so `n - t' = k = finrank Bool S`).
    have hnadt_le : nadtComplexity f ≤ n - k := by
      refine nadtComplexity_le_of_constOnCosets S (by omega) ?_
      intro x y hxy b₁ b₂ hfx hfy
      have hx : x ∈ Dom f := mem_dom_iff.mpr ⟨b₁, hfx⟩
      have hy : y ∈ Dom f := mem_dom_iff.mpr ⟨b₂, hfy⟩
      have hx_mem : (⟨x, hx⟩ : Dom f) ∈ {z : Dom f | z.1 + y ∈ S} := hxy
      have hy_mem : (⟨y, hy⟩ : Dom f) ∈ {z : Dom f | z.1 + y ∈ S} := by
        change y + y ∈ S; rw [bitString_add_self]; exact S.zero_mem
      have hreach_sub := hconn y ⟨⟨x, hx⟩, hx_mem⟩ ⟨⟨y, hy⟩, hy_mem⟩
      have hreach : (partialInducedGraph f P.alice).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        obtain ⟨w⟩ := hreach_sub
        exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
      have hconst := (exists_bob_iff_const_on_components f P.alice).mp ⟨P.bob, hP⟩
      have hfeq := hconst ⟨x, hx⟩ ⟨y, hy⟩ hreach
      rw [hfx, hfy] at hfeq
      exact Option.some.inj hfeq
    omega

end Papers.lipics_icalp_2024_116
