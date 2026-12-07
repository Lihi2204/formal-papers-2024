module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Márton Marits, "Cover numbers by certain graph families", arXiv:2412.08980v2 (2024-12-12),
   https://arxiv.org/abs/2412.08980v2. Original paper copyright (c) 2024 Márton Marits, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.EdgeCover
public import PaperLib.Combinatorics.StructuralDecomposition.Unipolar

import Mathlib.Data.Fin.VecNotation

/-!
# Covering Numbers by $\chi$-Bounded Graph Families

Formalization of Section 1 (`ll. 80–143`) and the proof of Theorem `thm:chibound` (`ll. 180–199`)
from Márton Marits, *Cover numbers by certain graph families* (`arXiv:2412.08980v2`,
`main.tex`). All logarithms are base `2` (`Real.logb 2`, matching
`main.tex`, line 74).

## Main declarations

- `Papers.arxiv_2412_08980.coverNumber_domination_iff`: sharp polymorphic characterization of
  pointwise covering-number dominance `cov_Q ≤ cov_P` via implication on graphs with at least one
  edge (`H ≠ ⊥`).
- `Papers.arxiv_2412_08980.erratum_thm_triv_counterexample`: compiled counterexample separating
  pointwise dominance from unconditional class inclusion `P ⊆ Q` at
  `⊥ : SimpleGraph (ULift (Fin 2))`.
- `Papers.arxiv_2412_08980.harary_edgeCoveringNumber_le_chromatic`: Harary–Hsu–Miller
  bounded-chromatic covering formula `cov_{χ ≤ k}(G) = ⌈log₂ χ(G) / log₂ k⌉` for `k ≥ 2` on
  nonempty finite graphs (plus total `Nat.clog` form
  `harary_edgeCoveringNumber_le_chromatic_eq_clog`).
- `Papers.arxiv_2412_08980.IsChiBindingFn`, `Papers.arxiv_2412_08980.IsChiBoundedClass`:
  monotone majorizing $\chi$-binding functions and universe-polymorphic $\chi$-bounded graph
  classes.
- `Papers.arxiv_2412_08980.edgeCoveringNumber_chiBounded`: exact formula
  `cov_{χ ≤ f(ω)}(G) = ⌈log₂ χ(G) / log₂ f(ω(G))⌉` for any $\chi$-binding function `f` and
  nonempty-edge finite graph `G ≠ ⊥` (plus total `Nat.clog` form
  `edgeCoveringNumber_chiBounded_eq_clog`).
- `Papers.arxiv_2412_08980.edgeCoveringNumber_chromaticNumber_eq_cliqueNum`: specialization to
  `f = id`, giving `cov_{χ = ω}(G) = ⌈log₂ χ(G) / log₂ ω(G)⌉` for `G ≠ ⊥` (plus total
  `Nat.clog` form `edgeCoveringNumber_chromaticNumber_eq_cliqueNum_eq_clog`).
- `Papers.arxiv_2412_08980.isChiBoundedClass_iff_forall_ceil_le_edgeCoveringNumber`:
  characterization of $\chi$-boundedness by the covering-number lower bound
  `⌈log₂ χ(G) / log₂ f(ω(G))⌉ ≤ cov_P(G)` on graphs `G ≠ ⊥`.
- `Papers.arxiv_2412_08980.edgeCoveringNumber_chain`: full chain of inequalities from
  `⌈log₂ χ / log₂ ω⌉` through `χ = ω`, perfect graphs, generalized split graphs, co-unipolar
  graphs, and bipartite graphs to `⌈log₂ χ⌉` for `G ≠ ⊥` (plus `edgeCoveringNumber_class_chain`).
- Concrete non-vacuity checks on `cycleGraph 5`, `⊤ : SimpleGraph (Fin 4)`, and `IsPerfect`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.08980v2`):
- `\label{thm:triv}`: `Papers.arxiv_2412_08980.coverNumber_domination_iff`,
  `Papers.arxiv_2412_08980.erratum_thm_triv_counterexample`.
- `\label{thm:harary}`: `Papers.arxiv_2412_08980.harary_edgeCoveringNumber_le_chromatic`,
  `Papers.arxiv_2412_08980.harary_edgeCoveringNumber_le_chromatic_eq_clog`.
- Section 1 (`l. 101`): `Papers.arxiv_2412_08980.IsChiBindingFn`,
  `Papers.arxiv_2412_08980.isChiBindingFn_def`, `Papers.arxiv_2412_08980.isChiBindingFn_iff`,
  `Papers.arxiv_2412_08980.isChiBindingFn_id`, `Papers.arxiv_2412_08980.IsChiBoundedClass`,
  `Papers.arxiv_2412_08980.isChiBoundedClass_def`,
  `Papers.arxiv_2412_08980.isChiBoundedClass_iff`.
- `\label{thm:chibound}` (`ll. 180–199`): `Papers.arxiv_2412_08980.edgeCoveringNumber_chiBounded`,
  `Papers.arxiv_2412_08980.edgeCoveringNumber_chiBounded_eq_clog`.
- `\label{thm:chiomega}`:
  `Papers.arxiv_2412_08980.edgeCoveringNumber_chromaticNumber_eq_cliqueNum`,
  `Papers.arxiv_2412_08980.edgeCoveringNumber_chromaticNumber_eq_cliqueNum_eq_clog`.
- Unnumbered Corollary (`ll. 127–131`):
  `Papers.arxiv_2412_08980.isChiBoundedClass_iff_forall_ceil_le_edgeCoveringNumber`.
- `\label{thm:chain}`: `Papers.arxiv_2412_08980.edgeCoveringNumber_chain`,
  `Papers.arxiv_2412_08980.edgeCoveringNumber_class_chain`.

## Formalization Notes

In `main.tex` (`ll. 80–88`), Theorem `thm:triv` asserts that
`P ⊆ Q` holds if and only if `c_P(G) ≥ c_Q(G)` for all graphs `G`, arguing that `P ∈ P` implies
`c_P(P) = 1` and hence `c_Q(P) = 1`. Because the edgeless graph `⊥` always has covering number `0`
(`c_Q(⊥) = 0`), `c_Q(⊥) ≤ c_P(⊥)` holds automatically even if `⊥ ∈ P` and `⊥ ∉ Q`. The sharp
equivalence requires `P H → Q H` only for graphs `H ≠ ⊥`
(`Papers.arxiv_2412_08980.coverNumber_domination_iff`), as witnessed by
`Papers.arxiv_2412_08980.erratum_thm_triv_counterexample`.
-/

public section

namespace Papers.arxiv_2412_08980

open Finset SimpleGraph

universe u

/-! ### 1. Dominance Equivalence, Edgeless Erratum Witness, and Harary–Hsu–Miller -/

section DominationAndHarary

/-- **Theorem (`thm:triv`, sharp form)**: pointwise dominance `cov_Q(G) ≤ cov_P(G)` for all
graphs `G` holds if and only if every graph `H ≠ ⊥` in `P` lies in `Q`. -/
theorem coverNumber_domination_iff (P Q : ∀ {V : Type u}, SimpleGraph V → Prop) :
    (∀ {V : Type u} (H : SimpleGraph V), H ≠ ⊥ → P H → Q H) ↔
      ∀ {V : Type u} (G : SimpleGraph V), G.edgeCoveringNumber Q ≤ G.edgeCoveringNumber P :=
  ⟨fun h _ G ↦ edgeCoveringNumber_mono_pred (fun H ↦ h H) G,
    fun h _ H hH hP ↦ (forall_edgeCoveringNumber_le_iff P Q).mpr (fun G ↦ h G) H hH hP⟩

/-- **Compiled erratum witness for `thm:triv`**: taking `Q` to be the isomorphism-invariant class
of single-edge graphs and `P` to be `H = ⊥ ∨ Q H`, pointwise dominance `cov_Q(G) ≤ cov_P(G)` holds
for every graph `G`, yet `(⊥ : SimpleGraph (ULift (Fin 2)))` belongs to `P` and not to `Q`. -/
theorem erratum_thm_triv_counterexample :
    let Q : ∀ {V : Type u}, SimpleGraph V → Prop :=
      fun {V} H ↦ ∃ e : Sym2 V, ¬ e.IsDiag ∧ H = SimpleGraph.fromEdgeSet {e}
    let P : ∀ {V : Type u}, SimpleGraph V → Prop := fun {V} (H : SimpleGraph V) ↦ H = ⊥ ∨ Q H
    (∀ {V : Type u} (G : SimpleGraph V), G.edgeCoveringNumber Q ≤ G.edgeCoveringNumber P) ∧
      ∃ (V : Type u) (H : SimpleGraph V), P H ∧ ¬ Q H := by
  dsimp only
  let Q : ∀ {V : Type u}, SimpleGraph V → Prop :=
    fun {V} H ↦ ∃ e : Sym2 V, ¬ e.IsDiag ∧ H = SimpleGraph.fromEdgeSet {e}
  let P : ∀ {V : Type u}, SimpleGraph V → Prop := fun {V} (H : SimpleGraph V) ↦ H = ⊥ ∨ Q H
  refine ⟨(coverNumber_domination_iff P Q).mp ?_, ULift.{u} (Fin 2),
    (⊥ : SimpleGraph (ULift.{u} (Fin 2))), Or.inl rfl, ?_⟩
  · rintro V H hH (rfl | hQ)
    · exact absurd rfl hH
    · exact hQ
  · rintro ⟨e, he, hbot⟩
    induction e using Sym2.ind with | _ v₁ v₂ =>
    have hv : v₁ ≠ v₂ := by simpa using he
    have hadj : (⊥ : SimpleGraph (ULift.{u} (Fin 2))).Adj v₁ v₂ := by
      rw [hbot, SimpleGraph.fromEdgeSet_adj]
      exact ⟨by simp, hv⟩
    simp at hadj

private lemma ceil_logb_div_logb_eq_clog {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    Nat.ceil (Real.logb 2 a / Real.logb 2 b) = Nat.clog b a := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [← Real.log_div_log, ← Real.log_div_log, div_div_div_cancel_right₀ hlog2, Real.log_div_log]
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · simp [Real.logb_one, Nat.clog_one_right]
  · have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hm_pos : 0 < Nat.clog b a := Nat.clog_pos (by omega) ha_gt
    have hlt_pow : b ^ (Nat.clog b a - 1) < a := by
      by_contra! hle
      have hclog := (Nat.clog_le_iff_le_pow (by omega)).mpr hle
      omega
    have hle_pow : a ≤ b ^ Nat.clog b a := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
    have hlt_logb : ((Nat.clog b a - 1 : ℕ) : ℝ) < Real.logb b a := by
      rw [Real.lt_logb_iff_rpow_lt hb1 ha0, Real.rpow_natCast]
      exact_mod_cast hlt_pow
    have hle_logb : Real.logb b a ≤ (Nat.clog b a : ℝ) := by
      rw [Real.logb_le_iff_le_rpow hb1 ha0, Real.rpow_natCast]
      exact_mod_cast hle_pow
    refine (Nat.ceil_eq_iff hm_pos.ne').mpr ⟨?_, hle_logb⟩
    simpa [Nat.cast_sub hm_pos] using hlt_logb

private lemma ceil_logb_two_eq_clog {a : ℕ} (ha : 1 ≤ a) :
    Nat.ceil (Real.logb 2 a) = Nat.clog 2 a := by
  have h := ceil_logb_div_logb_eq_clog ha (by decide : 2 ≤ 2)
  rwa [Nat.cast_two, Real.logb_self_eq_one one_lt_two, div_one] at h

private lemma chromaticNumber_ne_top_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  have _ : Fintype V := Fintype.ofFinite V
  exact (G.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne

private lemma one_le_chromaticNumber_toNat {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.chromaticNumber.toNat := by
  have _ : Fintype V := Fintype.ofFinite V
  have hpos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
  rw [← ENat.natCast_toNat (chromaticNumber_ne_top_of_finite G), Nat.cast_pos] at hpos
  exact hpos

/-- **Harary–Hsu–Miller bounded-chromatic covering formula (`thm:harary`, `Nat.clog` form)**:
for `k ≥ 2` and any finite graph `G`, `cov_{χ ≤ k}(G) = Nat.clog k χ(G)`. -/
theorem harary_edgeCoveringNumber_le_chromatic_eq_clog {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    G.edgeCoveringNumber (fun H ↦ H.chromaticNumber ≤ k) =
      (Nat.clog k G.chromaticNumber.toNat : ℕ∞) := by
  have hpred : (fun H : SimpleGraph V ↦ H.chromaticNumber ≤ k) = fun H ↦ H.Colorable k := by
    ext H
    exact chromaticNumber_le_iff_colorable
  rw [hpred]
  exact edgeCoveringNumber_colorable_eq_clog G hk

/-- **Harary–Hsu–Miller bounded-chromatic covering formula (`thm:harary`)**: for `k ≥ 2` and any
finite graph `G` on a nonempty vertex type, `cov_{χ ≤ k}(G) = ⌈log₂ χ(G) / log₂ k⌉`. -/
theorem harary_edgeCoveringNumber_le_chromatic {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    G.edgeCoveringNumber (fun H ↦ H.chromaticNumber ≤ k) =
      (Nat.ceil (Real.logb 2 G.chromaticNumber.toNat / Real.logb 2 k) : ℕ∞) := by
  rw [harary_edgeCoveringNumber_le_chromatic_eq_clog G hk,
    ceil_logb_div_logb_eq_clog (one_le_chromaticNumber_toNat G) hk]

end DominationAndHarary

/-! ### 2. Chi-Binding Functions and Chi-Bounded Classes -/

section ChiBoundedDefs

/-- A function `f : ℕ → ℕ` is a **$\chi$-binding function** if it is monotone (`non-decreasing`)
and majorizes the identity (`∀ n, n ≤ f n`). -/
def IsChiBindingFn (f : ℕ → ℕ) : Prop :=
  Monotone f ∧ ∀ n, n ≤ f n

/-- Definitional expansion of `IsChiBindingFn`. -/
lemma isChiBindingFn_def (f : ℕ → ℕ) :
    IsChiBindingFn f = (Monotone f ∧ ∀ n, n ≤ f n) := by
  rfl

/-- Logical characterization of `IsChiBindingFn`. -/
@[simp, grind =]
theorem isChiBindingFn_iff (f : ℕ → ℕ) :
    IsChiBindingFn f ↔ Monotone f ∧ ∀ n, n ≤ f n :=
  Iff.rfl

/-- The identity function `id : ℕ → ℕ` is a $\chi$-binding function. -/
theorem isChiBindingFn_id : IsChiBindingFn id :=
  ⟨monotone_id, fun _ ↦ le_rfl⟩

/-- A polymorphic graph class `P` is **$\chi$-bounded** with $\chi$-binding function `f` if `f`
is monotone and majorizes `id`, and every finite graph `G` in `P` satisfies
`G.chromaticNumber ≤ f G.cliqueNum`. -/
def IsChiBoundedClass (P : ∀ {V : Type u}, SimpleGraph V → Prop) (f : ℕ → ℕ) : Prop :=
  IsChiBindingFn f ∧
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V), P G → G.chromaticNumber ≤ f G.cliqueNum

/-- Definitional expansion of `IsChiBoundedClass`. -/
lemma isChiBoundedClass_def (P : ∀ {V : Type u}, SimpleGraph V → Prop) (f : ℕ → ℕ) :
    IsChiBoundedClass P f =
      (IsChiBindingFn f ∧
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
          P G → G.chromaticNumber ≤ f G.cliqueNum) := by
  rfl

/-- Logical characterization of `IsChiBoundedClass`. -/
@[simp, grind =]
theorem isChiBoundedClass_iff (P : ∀ {V : Type u}, SimpleGraph V → Prop) (f : ℕ → ℕ) :
    IsChiBoundedClass P f ↔
      IsChiBindingFn f ∧
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
          P G → G.chromaticNumber ≤ f G.cliqueNum :=
  Iff.rfl

end ChiBoundedDefs

/-! ### 3. Main Theorem (`thm:chibound`), Identity Corollary (`thm:chiomega`), and Equivalence -/

section ChiBoundedCover

private lemma two_le_cliqueNum_of_ne_bot {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) : 2 ≤ G.cliqueNum := by
  classical
  obtain ⟨v₁, v₂, hv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
  have hcl : G.IsClique (({v₁, v₂} : Finset V) : Set V) := by
    rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
    intro _
    exact hv
  simpa [Finset.card_pair hv.ne] using hcl.card_le_cliqueNum

private lemma cliqueNum_le_of_le {V : Type*} [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) :
    H.cliqueNum ≤ G.cliqueNum := by
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  exact hs.card_eq ▸ (hs.isClique.mono hle).card_le_cliqueNum

private lemma two_le_chromaticNumber_toNat_of_ne_bot {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) : 2 ≤ G.chromaticNumber.toNat := by
  have h2 : (2 : ℕ∞) ≤ G.chromaticNumber := two_le_chromaticNumber_iff_ne_bot.mpr hG
  rw [← ENat.natCast_toNat (chromaticNumber_ne_top_of_finite G)] at h2
  exact Nat.cast_le.mp h2

private lemma exists_perm_const_on_finset {m K ω : ℕ} (hm : 0 < m) (hωK : ω ≤ K)
    (A : Finset (Fin m → Fin K)) (hA : A.card = ω) :
    ∃ σ : Equiv.Perm (Fin m → Fin K), ∀ x ∈ A, ∀ i j : Fin m, σ x i = σ x j := by
  classical
  let constFn : Fin ω → (Fin m → Fin K) := fun j _ ↦ ⟨j.1, j.2.trans_le hωK⟩
  have hconst_inj : Function.Injective constFn := by
    intro j₁ j₂ h
    exact Fin.ext (Fin.mk.inj (congrFun h ⟨0, hm⟩))
  let B : Finset (Fin m → Fin K) := Finset.univ.image constFn
  have hB : B.card = ω := by
    rw [Finset.card_image_of_injective _ hconst_inj, Finset.card_univ, Fintype.card_fin]
  have hcardAB : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ B} := by
    simp [Fintype.card_coe, hA, hB]
  have hcardC : Fintype.card {x // ¬ x ∈ A} = Fintype.card {x // ¬ x ∈ B} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin m → Fin K ↦ x ∈ A)
    have h2 := Fintype.card_subtype_compl (fun x : Fin m → Fin K ↦ x ∈ B)
    simp only [Fintype.card_coe] at h1 h2
    omega
  let eAB : {x // x ∈ A} ≃ {x // x ∈ B} := Fintype.equivOfCardEq hcardAB
  let eC : {x // ¬ x ∈ A} ≃ {x // ¬ x ∈ B} := Fintype.equivOfCardEq hcardC
  let σ : Equiv.Perm (Fin m → Fin K) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr eAB eC).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨σ, fun x hx i j ↦ ?_⟩
  have hsymm : (Equiv.sumCompl (· ∈ A)).symm x = Sum.inl ⟨x, hx⟩ := by
    apply (Equiv.sumCompl (· ∈ A)).injective
    simp
  have hσx : σ x ∈ B := by
    change (Equiv.sumCompl (· ∈ B))
      (Equiv.sumCongr eAB eC ((Equiv.sumCompl (· ∈ A)).symm x)) ∈ B
    rw [hsymm]
    exact (eAB ⟨x, hx⟩).2
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hσx
  rw [← hk]

private lemma isEdgeCovering_chiBounded_upper {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) {f : ℕ → ℕ} (hf : IsChiBindingFn f) :
    G.IsEdgeCovering (fun H ↦ H.chromaticNumber ≤ (f H.cliqueNum : ℕ∞))
      (Nat.clog (f G.cliqueNum) G.chromaticNumber.toNat) := by
  classical
  let K := f G.cliqueNum
  let χ := G.chromaticNumber.toNat
  let m := Nat.clog K χ
  have hω : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_ne_bot hG
  have hωK : G.cliqueNum ≤ K := hf.2 G.cliqueNum
  have hK : 2 ≤ K := hω.trans hωK
  have hχ : 2 ≤ χ := two_le_chromaticNumber_toNat_of_ne_bot hG
  have hm_pos : 0 < m := Nat.clog_pos (by omega) (by omega)
  have hχ_pow : χ ≤ K ^ m := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
  have hG_col : G.Colorable (K ^ m) := by
    refine (chromaticNumber_le_iff_colorable.mp ?_).mono hχ_pow
    rw [ENat.natCast_toNat (chromaticNumber_ne_top_of_finite G)]
  have hcard : Fintype.card (Fin m → Fin K) = K ^ m := by simp [Fintype.card_fin]
  let c : G.Coloring (Fin m → Fin K) := hG_col.toColoring hcard.ge
  obtain ⟨Ω, hΩ⟩ := G.exists_isNClique_cliqueNum
  have hcΩ_inj : Set.InjOn c (Ω : Set V) := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    exact c.valid (hΩ.isClique hx₁ hx₂ hne) heq
  let A : Finset (Fin m → Fin K) := Ω.image c
  have hA_card : A.card = G.cliqueNum := by
    rw [Finset.card_image_of_injOn hcΩ_inj, hΩ.card_eq]
  obtain ⟨σ, hσ⟩ := exists_perm_const_on_finset hm_pos hωK A hA_card
  let φ : G.Coloring (Fin m → Fin K) := G.recolorOfEquiv σ c
  have hφ_const : ∀ x ∈ Ω, ∀ i j : Fin m, φ x i = φ x j :=
    fun x hx i j ↦ hσ (c x) (Finset.mem_image_of_mem c hx) i j
  let H : Fin m → SimpleGraph V := fun i ↦
    { Adj := fun x y ↦ G.Adj x y ∧ φ x i ≠ φ y i
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  refine (isEdgeCovering_iff _ _ _).mpr ⟨H, fun i ↦ ?_, ?_⟩
  · have hHi_le : H i ≤ G := fun _ _ h ↦ h.1
    have hHi_col : (H i).Colorable K :=
      ⟨Coloring.mk (fun v ↦ φ v i) (fun huv ↦ huv.2)⟩
    have hΩ_clique : (H i).IsClique (Ω : Set V) := by
      intro x₁ hx₁ x₂ hx₂ hne
      have hadj : G.Adj x₁ x₂ := hΩ.isClique hx₁ hx₂ hne
      refine ⟨hadj, fun heq ↦ ?_⟩
      apply φ.valid hadj
      funext j
      calc
        φ x₁ j = φ x₁ i := hφ_const x₁ hx₁ j i
        _ = φ x₂ i := heq
        _ = φ x₂ j := hφ_const x₂ hx₂ i j
    have hω_eq : (H i).cliqueNum = G.cliqueNum :=
      le_antisymm (cliqueNum_le_of_le hHi_le) (hΩ.card_eq ▸ hΩ_clique.card_le_cliqueNum)
    rw [hω_eq]
    exact hHi_col.chromaticNumber_le
  · ext x y
    simp only [iSup_adj, H]
    refine ⟨fun ⟨_, hadj, _⟩ ↦ hadj, fun hadj ↦ ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (φ.valid hadj)
    exact ⟨i, hadj, hi⟩

/-- **Main theorem (`thm:chibound`, `Nat.clog` form)**: for any $\chi$-binding function `f` and
any finite graph `G`, `cov_{χ ≤ f(ω)}(G) = Nat.clog (f ω(G)) χ(G)`. -/
theorem edgeCoveringNumber_chiBounded_eq_clog {V : Type*} [Finite V] (G : SimpleGraph V)
    {f : ℕ → ℕ} (hf : IsChiBindingFn f) :
    G.edgeCoveringNumber (fun H ↦ H.chromaticNumber ≤ (f H.cliqueNum : ℕ∞)) =
      (Nat.clog (f G.cliqueNum) G.chromaticNumber.toNat : ℕ∞) := by
  by_cases hbot : G = ⊥
  · subst hbot
    rw [edgeCoveringNumber_bot]
    by_cases hV : IsEmpty V
    · simp [chromaticNumber_eq_zero_of_isEmpty, Nat.clog_zero_right]
    · have hne : Nonempty V := not_isEmpty_iff.mp hV
      simp [chromaticNumber_bot, Nat.clog_one_right]
  · let K := f G.cliqueNum
    let χ := G.chromaticNumber.toNat
    have hω : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_ne_bot hbot
    have hK : 2 ≤ K := hω.trans (hf.2 G.cliqueNum)
    have hle_upper : G.edgeCoveringNumber (fun H ↦ H.chromaticNumber ≤ (f H.cliqueNum : ℕ∞)) ≤
        (Nat.clog K χ : ℕ∞) :=
      (isEdgeCovering_chiBounded_upper hbot hf).edgeCoveringNumber_le
    have hle_lower : (Nat.clog K χ : ℕ∞) ≤
        G.edgeCoveringNumber (fun H ↦ H.chromaticNumber ≤ (f H.cliqueNum : ℕ∞)) := by
      rw [edgeCoveringNumber_def]
      refine le_iInf₂ fun t ht ↦ ?_
      have ht_col : G.IsEdgeCovering (fun H ↦ H.Colorable K) t := by
        obtain ⟨H, hP, rfl⟩ := (isEdgeCovering_iff _ _ _).mp ht
        refine (isEdgeCovering_iff _ _ _).mpr ⟨H, fun i ↦ ?_, rfl⟩
        have hi_le : H i ≤ ⨆ j, H j := le_iSup H i
        have hω_le : (H i).cliqueNum ≤ (⨆ j, H j).cliqueNum := cliqueNum_le_of_le hi_le
        have hcol_le : (H i).chromaticNumber ≤ (K : ℕ∞) :=
          (hP i).trans (Nat.cast_le.mpr (hf.1 hω_le))
        exact chromaticNumber_le_iff_colorable.mp hcol_le
      have hG_pow : G.Colorable (K ^ t) :=
        (isEdgeCovering_colorable_iff_colorable_pow G K t).mp ht_col
      have hχ_le : G.chromaticNumber ≤ (K ^ t : ℕ) := hG_pow.chromaticNumber_le
      rw [← ENat.natCast_toNat (chromaticNumber_ne_top_of_finite G), Nat.cast_le] at hχ_le
      exact Nat.cast_le.mpr ((Nat.clog_le_iff_le_pow (by omega)).mpr hχ_le)
    exact le_antisymm hle_upper hle_lower

/-- **Main theorem (`thm:chibound`)**: for any $\chi$-binding function `f` and any finite graph
`G ≠ ⊥`, the covering number of `G` by graphs satisfying `χ(H) ≤ f(ω(H))` equals
`⌈log₂ χ(G) / log₂ f(ω(G))⌉`. -/
theorem edgeCoveringNumber_chiBounded {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥)
    {f : ℕ → ℕ} (hf : IsChiBindingFn f) :
    G.edgeCoveringNumber (fun H ↦ H.chromaticNumber ≤ (f H.cliqueNum : ℕ∞)) =
      (Nat.ceil (Real.logb 2 G.chromaticNumber.toNat / Real.logb 2 (f G.cliqueNum)) : ℕ∞) := by
  have hχ : 2 ≤ G.chromaticNumber.toNat := two_le_chromaticNumber_toNat_of_ne_bot hG
  have hK : 2 ≤ f G.cliqueNum := (two_le_cliqueNum_of_ne_bot hG).trans (hf.2 G.cliqueNum)
  rw [edgeCoveringNumber_chiBounded_eq_clog G hf,
    ceil_logb_div_logb_eq_clog (by omega : 1 ≤ G.chromaticNumber.toNat) hK]

/-- **Corollary (`thm:chiomega`, `Nat.clog` form)**: for any finite simple graph `G`,
`cov_{χ = ω}(G) = Nat.clog ω(G) χ(G)`. -/
theorem edgeCoveringNumber_chromaticNumber_eq_cliqueNum_eq_clog {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) =
      (Nat.clog G.cliqueNum G.chromaticNumber.toNat : ℕ∞) := by
  have hpred : (fun H : SimpleGraph V ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) =
      (fun H ↦ H.chromaticNumber ≤ (id H.cliqueNum : ℕ∞)) := by
    ext H
    exact ⟨fun h ↦ le_of_eq h, fun h ↦ le_antisymm h H.cliqueNum_le_chromaticNumber⟩
  rw [hpred]
  exact edgeCoveringNumber_chiBounded_eq_clog G isChiBindingFn_id

/-- **Corollary (`thm:chiomega`)**: for any finite simple graph `G ≠ ⊥`, the covering number of `G`
by graphs satisfying `χ(H) = ω(H)` equals `⌈log₂ χ(G) / log₂ ω(G)⌉`. -/
theorem edgeCoveringNumber_chromaticNumber_eq_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) :
    G.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) =
      (Nat.ceil (Real.logb 2 G.chromaticNumber.toNat / Real.logb 2 G.cliqueNum) : ℕ∞) := by
  have hχ : 2 ≤ G.chromaticNumber.toNat := two_le_chromaticNumber_toNat_of_ne_bot hG
  have hω : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_ne_bot hG
  rw [edgeCoveringNumber_chromaticNumber_eq_cliqueNum_eq_clog G,
    ceil_logb_div_logb_eq_clog (by omega : 1 ≤ G.chromaticNumber.toNat) hω]

/-- **Unnumbered Corollary (`ll. 127–131`)**: for a $\chi$-binding function `f`, a graph class
`P` is $\chi$-bounded with $\chi$-binding function `f` if and only if
`⌈log₂ χ(G) / log₂ f(ω(G))⌉ ≤ cov_P(G)` for every finite graph `G ≠ ⊥`. -/
theorem isChiBoundedClass_iff_forall_ceil_le_edgeCoveringNumber {f : ℕ → ℕ} (hf : IsChiBindingFn f)
    (P : ∀ {V : Type u}, SimpleGraph V → Prop) :
    IsChiBoundedClass P f ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V), G ≠ ⊥ →
        (Nat.ceil (Real.logb 2 G.chromaticNumber.toNat / Real.logb 2 (f G.cliqueNum)) : ℕ∞) ≤
          G.edgeCoveringNumber P := by
  refine ⟨fun hP V _ G hG ↦ ?_, fun hcov ↦ ⟨hf, fun {V} _ G hPG ↦ ?_⟩⟩
  · rw [← edgeCoveringNumber_chiBounded hG hf]
    exact edgeCoveringNumber_mono_pred (fun H _ hPH ↦ hP.2 H hPH) G
  · by_cases hbot : G = ⊥
    · subst hbot
      by_cases hV : IsEmpty V
      · simp [chromaticNumber_eq_zero_of_isEmpty]
      · have hne : Nonempty V := not_isEmpty_iff.mp hV
        rw [chromaticNumber_bot, cliqueNum_bot]
        exact_mod_cast hf.2 1
    · have hχ : 2 ≤ G.chromaticNumber.toNat := two_le_chromaticNumber_toNat_of_ne_bot hbot
      have hK : 2 ≤ f G.cliqueNum := (two_le_cliqueNum_of_ne_bot hbot).trans (hf.2 G.cliqueNum)
      have h1 : (Nat.ceil (Real.logb 2 G.chromaticNumber.toNat /
          Real.logb 2 (f G.cliqueNum)) : ℕ∞) ≤ (1 : ℕ) := by
        calc
          (Nat.ceil (Real.logb 2 G.chromaticNumber.toNat /
              Real.logb 2 (f G.cliqueNum)) : ℕ∞) ≤ G.edgeCoveringNumber P := hcov G hbot
          _ = 1 := edgeCoveringNumber_eq_one_of_ne_bot hbot hPG
      rw [ceil_logb_div_logb_eq_clog (by omega : 1 ≤ G.chromaticNumber.toNat) hK, Nat.cast_le] at h1
      have hχ_le : G.chromaticNumber.toNat ≤ f G.cliqueNum := by
        simpa using (Nat.clog_le_iff_le_pow (by omega)).mp h1
      rw [← ENat.natCast_toNat (chromaticNumber_ne_top_of_finite G)]
      exact Nat.cast_le.mpr hχ_le

end ChiBoundedCover

/-! ### 4. Chain of Covering-Number Inequalities (`thm:chain`) and Concrete Checks -/

section ChainAndWitnesses

/-- **Theorem (`thm:chain`, total class-inequality form)**: for every finite simple graph `G`,
`Nat.clog ω(G) χ(G) = cov_{χ = ω}(G) ≤ cov_PERF(G) ≤ cov_GSP(G) ≤ cov_coUNIP(G) ≤ cov_BIP(G)
= Nat.clog 2 χ(G)`. -/
theorem edgeCoveringNumber_class_chain {V : Type*} [Finite V] (G : SimpleGraph V) :
    (Nat.clog G.cliqueNum G.chromaticNumber.toNat : ℕ∞) =
        G.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) ∧
      G.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) ≤
        G.edgeCoveringNumber SimpleGraph.IsPerfect ∧
      G.edgeCoveringNumber SimpleGraph.IsPerfect ≤
        G.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit ∧
      G.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit ≤
        G.edgeCoveringNumber SimpleGraph.IsCoUnipolar ∧
      G.edgeCoveringNumber SimpleGraph.IsCoUnipolar ≤
        G.edgeCoveringNumber SimpleGraph.IsBipartite ∧
      G.edgeCoveringNumber SimpleGraph.IsBipartite =
        (Nat.clog 2 G.chromaticNumber.toNat : ℕ∞) := by
  refine ⟨(edgeCoveringNumber_chromaticNumber_eq_cliqueNum_eq_clog G).symm, ?_, ?_, ?_, ?_, ?_⟩
  · refine edgeCoveringNumber_mono_pred (fun H _ hH ↦ ?_) G
    have hS := hH (Set.toFinite Set.univ)
    rwa [chromaticNumber_congr (induceUnivIso H), cliqueNum_congr (induceUnivIso H)] at hS
  · exact edgeCoveringNumber_mono_pred (fun _ _ hH ↦ hH.isPerfect) G
  · exact edgeCoveringNumber_mono_pred (fun _ _ hH ↦ hH.isGeneralizedSplit) G
  · exact edgeCoveringNumber_mono_pred (fun _ _ hH ↦ hH.isCoUnipolar) G
  · exact edgeCoveringNumber_isBipartite_eq_clog G

/-- **Theorem (`thm:chain`)**: for every finite simple graph `G ≠ ⊥`, the covering numbers satisfy
`⌈log₂ χ(G) / log₂ ω(G)⌉ = cov_{χ = ω}(G) ≤ cov_PERF(G) ≤ cov_GSP(G) ≤ cov_coUNIP(G) ≤ cov_BIP(G)
= ⌈log₂ χ(G)⌉`. -/
theorem edgeCoveringNumber_chain {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (Nat.ceil (Real.logb 2 G.chromaticNumber.toNat / Real.logb 2 G.cliqueNum) : ℕ∞) =
        G.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) ∧
      G.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) ≤
        G.edgeCoveringNumber SimpleGraph.IsPerfect ∧
      G.edgeCoveringNumber SimpleGraph.IsPerfect ≤
        G.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit ∧
      G.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit ≤
        G.edgeCoveringNumber SimpleGraph.IsCoUnipolar ∧
      G.edgeCoveringNumber SimpleGraph.IsCoUnipolar ≤
        G.edgeCoveringNumber SimpleGraph.IsBipartite ∧
      G.edgeCoveringNumber SimpleGraph.IsBipartite =
        (Nat.ceil (Real.logb 2 G.chromaticNumber.toNat) : ℕ∞) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := edgeCoveringNumber_class_chain G
  have hχ : 2 ≤ G.chromaticNumber.toNat := two_le_chromaticNumber_toNat_of_ne_bot hG
  refine ⟨(edgeCoveringNumber_chromaticNumber_eq_cliqueNum hG).symm, h1, h2, h3, h4, ?_⟩
  rw [h5, ceil_logb_two_eq_clog (by omega : 1 ≤ G.chromaticNumber.toNat)]

/-- Concrete check of `edgeCoveringNumber_chiBounded` for `f n := n + 1` on `cycleGraph 5`
(`χ = 3`, `ω = 2`, `f(ω) = 3`, so `cov_{χ ≤ ω + 1}(C₅) = 1`). -/
theorem edgeCoveringNumber_chiBounded_add_one_cycleGraph_five :
    (cycleGraph 5).edgeCoveringNumber (fun H ↦ H.chromaticNumber ≤ ((H.cliqueNum + 1 : ℕ) : ℕ∞)) =
      1 := by
  have hf : IsChiBindingFn (fun n ↦ n + 1) :=
    ⟨fun _ _ h ↦ Nat.add_le_add_right h 1, fun n ↦ Nat.le_succ n⟩
  have h := edgeCoveringNumber_chiBounded_eq_clog (cycleGraph 5) hf
  rw [h, chromaticNumber_cycleGraph_five, cliqueNum_cycleGraph_five]
  decide

/-- Concrete check of `edgeCoveringNumber_chromaticNumber_eq_cliqueNum` and
`edgeCoveringNumber_chain` on `K₄` (`⊤ : SimpleGraph (Fin 4)`): `cov_{χ = ω}(K₄) = 1` and
`cov_BIP(K₄) = 2`. -/
theorem edgeCoveringNumber_chain_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).edgeCoveringNumber
        (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 1 ∧
      (⊤ : SimpleGraph (Fin 4)).edgeCoveringNumber SimpleGraph.IsBipartite = 2 := by
  have hne : (⊤ : SimpleGraph (Fin 4)) ≠ ⊥ := by
    intro hbot
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  have hchain := edgeCoveringNumber_chain hne
  have h1 : (Nat.ceil (Real.logb 2 (⊤ : SimpleGraph (Fin 4)).chromaticNumber.toNat /
      Real.logb 2 (⊤ : SimpleGraph (Fin 4)).cliqueNum) : ℕ∞) = 1 := by
    rw [ceil_logb_div_logb_eq_clog (one_le_chromaticNumber_toNat _) (by simp [cliqueNum_top]),
      chromaticNumber_top, cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have h2 : (Nat.ceil (Real.logb 2 (⊤ : SimpleGraph (Fin 4)).chromaticNumber.toNat) : ℕ∞) = 2 := by
    rw [ceil_logb_two_eq_clog (one_le_chromaticNumber_toNat _), chromaticNumber_top,
      Fintype.card_fin]
    decide
  exact ⟨hchain.1.symm.trans h1, hchain.2.2.2.2.2.trans h2⟩

/-- Concrete check of `IsChiBoundedClass`: the class of perfect graphs is $\chi$-bounded with
identity $\chi$-binding function `id`. -/
theorem isChiBoundedClass_isPerfect :
    IsChiBoundedClass (fun {V : Type u} (H : SimpleGraph V) ↦ H.IsPerfect) id := by
  refine ⟨isChiBindingFn_id, fun {V} _ G hG ↦ ?_⟩
  have hS := hG (Set.toFinite Set.univ)
  rw [chromaticNumber_congr (induceUnivIso G), cliqueNum_congr (induceUnivIso G)] at hS
  exact le_of_eq hS

end ChainAndWitnesses

end Papers.arxiv_2412_08980
