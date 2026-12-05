module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Venkatesan Guruswami,
   "Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles",
   arXiv:2404.05864, https://arxiv.org/abs/2404.05864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Papers.arxiv_2404_05864.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential Lower Bound for Linear 2-Query Locally Decodable Codes

Formalization of Appendix A of *Near-Tight Bounds for 3-Query
Locally Correctable Binary Linear Codes via Rainbow Cycles*
(`3-lcc.tex`, lines 514–613):

1. **Weight contraction lemma (`Matrix.IsLocallyDecodable.exists_hammingNorm_add_le`)**:
   a pure-combinatorial path-coupling proof via involutive step permutations on `Fˣ × ι` showing
   that for any `(2, δ)`-locally decodable matrix `M : Matrix ι ρ F` and message `x : ρ → F`,
   two unit-scaled rows reduce the Hamming weight by a factor `1 - 2 * δ / |F|`.
2. **Automatic rate constraint and compression theorem**:
   every nonempty `(2, δ)`-LDC with `0 < δ` satisfies `2 * δ ≤ 1`
   (`Matrix.IsLocallyDecodable.two_mul_le_one`), and iterating weight contraction compresses any
   `x : ρ → F` to zero using `O(|F| * δ⁻¹ * log |ρ|)` rows (with a `max 1 (Real.log |ρ|)` variant
   valid at `|ρ| = 1`) or to Hamming distance `≤ |ρ| / 4` using `O(|F| * δ⁻¹)` rows
   (`Matrix.exists_compression_two_ldc`).
3. **Literal `log k` boundary erratum counterexample**:
   `Matrix.exists_counterexample_compression_two_ldc_card_one` refutes the literal `k = 1`
   statement (`Real.log 1 = 0`) for every `c : ℝ`.
4. **Exponential lower bound / logarithmic dimension bound**:
   combining constant-radius row-span compression with the Hamming-ball $q$-ary entropy volume
   bound yields `(1 - Real.qaryEntropyBase |F| (1 / 4)) * |ρ| ≤`
   `c * |F| * δ⁻¹ * log_{|F|}(|F| * |ι|)` (`Matrix.exists_two_ldc_qaryEntropy_bound`), the
   `O_{q, δ}(log n)` message-length bound (`Matrix.exists_two_ldc_dim_le_log`,
   `TauCeti.LinearCode.exists_two_ldc_finrank_le_log`), and a `[Nontrivial]` instantiation on the
   `[4, 3]` `(2, 1 / 4)`-LDC witness from `Defs.lean`.

## Main declarations

* `Matrix.IsLocallyDecodable.exists_hammingNorm_add_le`
* `Matrix.IsLocallyDecodable.two_mul_le_one`
* `Matrix.exists_counterexample_compression_two_ldc_card_one`
* `Matrix.exists_compression_two_ldc`
* `Matrix.exists_two_ldc_qaryEntropy_bound`
* `Matrix.exists_two_ldc_dim_le_log`
* `TauCeti.LinearCode.exists_two_ldc_finrank_le_log`
* `TauCeti.LinearCode.exists_finrank_le_log_of_witness`

## Source correspondence

Anchored to `3-lcc.tex` (`\label{sec:new-2-ldc-proof}`, lines
514–613):
* `\label{lem:contraction-2-ldc}` (lines 530–579):
  `Matrix.IsLocallyDecodable.exists_hammingNorm_add_le`.
* `\label{thm:compression-2-ldc}` (lines 584–591): `Matrix.exists_compression_two_ldc` and
  `Matrix.exists_counterexample_compression_two_ldc_card_one`.
* `\label{thm:2-ldc-exp-lb}` (lines 595–612): `Matrix.exists_two_ldc_qaryEntropy_bound`,
  `Matrix.exists_two_ldc_dim_le_log`, and `TauCeti.LinearCode.exists_two_ldc_finrank_le_log`.

## Formalization Notes

* `\label{thm:compression-2-ldc}` (line 588): Bullet 1 literally states
  `|I| ≤ c q δ⁻¹ log k` without excluding `k = 1` (where `log 1 = 0`, forcing `I = ∅` while a
  nonzero `x ∈ F^1` requires a nonempty span). `Matrix.exists_compression_two_ldc` therefore
  states the sharp `log k` bound under `2 ≤ Fintype.card ρ` alongside an unconditional
  `max 1 (Real.log (Fintype.card ρ))` bound valid for all `ρ`, and
  `Matrix.exists_counterexample_compression_two_ldc_card_one` exhibits a concrete `1`-dimensional
  `(2, 1 / 2)`-LDC refuting the unguarded `k = 1` literal statement for all `c : ℝ`.
-/

@[expose] public section

open Finset Function Matrix
open scoped BigOperators

/-! ### 1. Weight Contraction Lemma -/

namespace Matrix

section ContractionHelpers

private lemma edge_eq_pair_of_mem {ι : Type*} [DecidableEq ι]
    {H : TauCeti.UniformHypergraph 2 ι} {E : Finset ι} (hE : E ∈ H.edges) {a : ι} (ha : a ∈ E) :
    ∃ b : ι, b ≠ a ∧ E = {a, b} := by
  have hcard : E.card = 2 := H.edge_card E hE
  have herase : (E.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp herase
  have hba : b ≠ a := by
    intro heq
    have hmem : a ∈ E.erase a := by rw [hb, heq]; exact Finset.mem_singleton_self a
    exact (Finset.mem_erase.mp hmem).1 rfl
  refine ⟨b, hba, ?_⟩
  have hsub : insert a (E.erase a) = E := Finset.insert_erase ha
  rw [← hsub, hb, Finset.insert_eq]

private lemma edge_unique_of_mem {ι : Type*}
    {H : TauCeti.UniformHypergraph 2 ι} (hm : H.IsEdgeMatching)
    {E₁ E₂ : Finset ι} (h₁ : E₁ ∈ H.edges) (h₂ : E₂ ∈ H.edges) {a : ι}
    (ha₁ : a ∈ E₁) (ha₂ : a ∈ E₂) : E₁ = E₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp
    ((TauCeti.UniformHypergraph.isEdgeMatching_iff.mp hm) h₁ h₂ hne) ha₁ ha₂

private noncomputable def pairEdge {ι : Type*}
    (H : TauCeti.UniformHypergraph 2 ι) (a : ι) : Option (Finset ι) := by
  classical exact if h : ∃ E ∈ H.edges, a ∈ E then some (Classical.choose h) else none

private lemma pairEdge_eq_some_iff {ι : Type*}
    {H : TauCeti.UniformHypergraph 2 ι} (hm : H.IsEdgeMatching) {a : ι} {E : Finset ι} :
    pairEdge H a = some E ↔ E ∈ H.edges ∧ a ∈ E := by
  classical
  dsimp [pairEdge]
  split_ifs with h
  · constructor
    · intro hsome
      have heq := Option.some.inj hsome
      rw [← heq]
      exact Classical.choose_spec h
    · rintro ⟨hE, ha⟩
      congr 1
      have hspec := Classical.choose_spec h
      exact edge_unique_of_mem hm hspec.1 hE hspec.2 ha
  · constructor
    · intro hnone; cases hnone
    · rintro ⟨hE, ha⟩; exact False.elim (h ⟨E, hE, ha⟩)

private noncomputable def partnerOf {ι : Type*} [DecidableEq ι]
    (H : TauCeti.UniformHypergraph 2 ι) (E : Finset ι) (a : ι) : ι :=
  if ha : E ∈ H.edges ∧ a ∈ E then Classical.choose (edge_eq_pair_of_mem ha.1 ha.2) else a

private lemma partnerOf_spec {ι : Type*} [DecidableEq ι]
    {H : TauCeti.UniformHypergraph 2 ι} {E : Finset ι} (hE : E ∈ H.edges) {a : ι} (ha : a ∈ E) :
    partnerOf H E a ≠ a ∧ E = {a, partnerOf H E a} := by
  dsimp [partnerOf]
  rw [dite_eq_iff.mpr (Or.inl ⟨⟨hE, ha⟩, rfl⟩)]
  exact Classical.choose_spec (edge_eq_pair_of_mem hE ha)

private lemma partnerOf_mem {ι : Type*} [DecidableEq ι]
    {H : TauCeti.UniformHypergraph 2 ι} {E : Finset ι} (hE : E ∈ H.edges) {a : ι} (ha : a ∈ E) :
    partnerOf H E a ∈ E := by
  have heq : E = {a, partnerOf H E a} := (partnerOf_spec hE ha).2
  let b := partnerOf H E a
  change b ∈ E
  rw [show E = {a, b} from heq]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)

private lemma partnerOf_involutive {ι : Type*} [DecidableEq ι]
    {H : TauCeti.UniformHypergraph 2 ι} {E : Finset ι} (hE : E ∈ H.edges) {a : ι} (ha : a ∈ E) :
    partnerOf H E (partnerOf H E a) = a := by
  have hb_mem : partnerOf H E a ∈ E := partnerOf_mem hE ha
  have hspec_a := partnerOf_spec hE ha
  have hspec_b := partnerOf_spec hE hb_mem
  have hc_mem : partnerOf H E (partnerOf H E a) ∈ ({a, partnerOf H E a} : Finset ι) :=
    hspec_a.2 ▸ partnerOf_mem hE hb_mem
  rcases Finset.mem_insert.mp hc_mem with hca | hcb
  · exact hca
  · exact False.elim (hspec_b.1 (Finset.mem_singleton.mp hcb))

private lemma sum_edge_pair {F ι ρ : Type*} [Field F] [DecidableEq ι]
    {H : TauCeti.UniformHypergraph 2 ι} {E : Finset ι} (hE : E ∈ H.edges) {a : ι} (ha : a ∈ E)
    (f : ι → ρ → F) :
    ∑ x ∈ E, f x = f a + f (partnerOf H E a) := by
  have hspec := partnerOf_spec hE ha
  conv_lhs => rw [hspec.2]
  exact Finset.sum_pair hspec.1.symm

private noncomputable def ldcStep {F ι ρ : Type*} [Field F] [DecidableEq ι]
    (H : ρ → TauCeti.UniformHypergraph 2 ι)
    (α : (i : ρ) → (E : Finset ι) → ι → Fˣ) (i : ρ) : Fˣ × ι → Fˣ × ι :=
  fun p ↦
    match pairEdge (H i) p.2 with
    | some E =>
      let b := partnerOf (H i) E p.2
      (-p.1 * (α i E p.2)⁻¹ * α i E b, b)
    | none => p

private lemma ldcStep_involutive {F ι ρ : Type*} [Field F] [DecidableEq ι]
    {H : ρ → TauCeti.UniformHypergraph 2 ι} (hm : ∀ i, (H i).IsEdgeMatching)
    (α : (i : ρ) → (E : Finset ι) → ι → Fˣ) (i : ρ) :
    Function.Involutive (ldcStep H α i) := by
  rintro ⟨γ, a⟩
  dsimp [ldcStep]
  cases hpe : pairEdge (H i) a with
  | none => simp [hpe]
  | some E =>
    obtain ⟨hE, ha⟩ := (pairEdge_eq_some_iff (hm i)).mp hpe
    set b := partnerOf (H i) E a
    have hb_mem : b ∈ E := partnerOf_mem hE ha
    have hpe_b : pairEdge (H i) b = some E := (pairEdge_eq_some_iff (hm i)).mpr ⟨hE, hb_mem⟩
    have hba : partnerOf (H i) E b = a := partnerOf_involutive hE ha
    change ldcStep H α i (-γ * (α i E a)⁻¹ * α i E b, b) = (γ, a)
    dsimp [ldcStep]
    rw [hpe_b]
    dsimp
    rw [hba]
    ext
    · push_cast
      have hinv_a : ((α i E a : Fˣ) : F) * ((α i E a : Fˣ) : F)⁻¹ = 1 :=
        mul_inv_cancel₀ (Units.ne_zero _)
      have hinv_b : ((α i E b : Fˣ) : F) * ((α i E b : Fˣ) : F)⁻¹ = 1 :=
        mul_inv_cancel₀ (Units.ne_zero _)
      calc -(-(γ : F) * ((α i E a : Fˣ) : F)⁻¹ * (α i E b : F)) *
              ((α i E b : Fˣ) : F)⁻¹ * (α i E a : F)
          = (γ : F) * (((α i E a : Fˣ) : F) * ((α i E a : Fˣ) : F)⁻¹) *
              (((α i E b : Fˣ) : F) * ((α i E b : Fˣ) : F)⁻¹) := by ring
        _ = (γ : F) := by rw [hinv_a, hinv_b, mul_one, mul_one]
    · rfl

private lemma ldcStep_bijective {F ι ρ : Type*} [Field F] [DecidableEq ι]
    {H : ρ → TauCeti.UniformHypergraph 2 ι} (hm : ∀ i, (H i).IsEdgeMatching)
    (α : (i : ρ) → (E : Finset ι) → ι → Fˣ) (i : ρ) :
    Function.Bijective (ldcStep H α i) :=
  (ldcStep_involutive hm α i).bijective

private lemma foldl_ldcStep_bijective {F ι ρ : Type*} [Field F] [DecidableEq ι]
    {H : ρ → TauCeti.UniformHypergraph 2 ι} (hm : ∀ i, (H i).IsEdgeMatching)
    (α : (i : ρ) → (E : Finset ι) → ι → Fˣ) (L : List ρ) :
    Function.Bijective (fun p : Fˣ × ι ↦ L.foldl (fun q i ↦ ldcStep H α i q) p) := by
  induction L with
  | nil => exact Function.bijective_id
  | cons i L ih =>
    change Function.Bijective
      ((fun p ↦ L.foldl (fun q i ↦ ldcStep H α i q) p) ∘ ldcStep H α i)
    exact ih.comp (ldcStep_bijective hm α i)

private noncomputable def ldcCoeff {F ι ρ : Type*} [Field F]
    (H : ρ → TauCeti.UniformHypergraph 2 ι)
    (α : (i : ρ) → (E : Finset ι) → ι → Fˣ) (i : ρ) (β : F) : Fˣ × ι → F :=
  fun p ↦
    match pairEdge (H i) p.2 with
    | some E => β + (p.1 : F) * (((α i E p.2)⁻¹ : Fˣ) : F)
    | none => β

private lemma ldc_one_swap {F ι ρ : Type*} [Field F] [DecidableEq ι] [DecidableEq ρ]
    {M : Matrix ι ρ F}
    {H : ρ → TauCeti.UniformHypergraph 2 ι} (hm : ∀ i, (H i).IsEdgeMatching)
    {α : (i : ρ) → (E : Finset ι) → ι → Fˣ}
    (hsum : ∀ i, ∀ E ∈ (H i).edges, Pi.single i (1 : F) = ∑ a ∈ E, (α i E a : F) • M a)
    (i : ρ) (β : F) (p : Fˣ × ι) :
    (p.1 : F) • M p.2 + β • (Pi.single i (1 : F) : ρ → F) =
      ldcCoeff H α i β p • (Pi.single i (1 : F) : ρ → F) +
        ((ldcStep H α i p).1 : F) • M (ldcStep H α i p).2 := by
  rcases p with ⟨γ, a⟩
  dsimp [ldcCoeff, ldcStep]
  cases hpe : pairEdge (H i) a with
  | none =>
    rw [add_comm]
  | some E =>
    obtain ⟨hE, ha⟩ := (pairEdge_eq_some_iff (hm i)).mp hpe
    set b := partnerOf (H i) E a
    have hbasis : Pi.single i (1 : F) = (α i E a : F) • M a + (α i E b : F) • M b :=
      (hsum i E hE).trans (sum_edge_pair hE ha fun x ↦ (α i E x : F) • M x)
    have hinv_a : ((α i E a : Fˣ) : F) * (((α i E a)⁻¹ : Fˣ) : F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext j
    have hj := congrFun hbasis j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.val_mul, Units.val_neg] at hj ⊢
    calc (γ : F) * M a j + β * (Pi.single i (1 : F) : ρ → F) j
        = (γ : F) * M a j * (((α i E a : Fˣ) : F) * (((α i E a)⁻¹ : Fˣ) : F)) +
            β * (Pi.single i (1 : F) : ρ → F) j := by rw [hinv_a, mul_one]
      _ = β * (Pi.single i (1 : F) : ρ → F) j +
            (γ : F) * (((α i E a)⁻¹ : Fˣ) : F) * ((α i E a : F) * M a j) := by ring
      _ = β * (Pi.single i (1 : F) : ρ → F) j +
            (γ : F) * (((α i E a)⁻¹ : Fˣ) : F) *
              ((Pi.single i (1 : F) : ρ → F) j - (α i E b : F) * M b j) := by
          rw [hj]; ring
      _ = (β + (γ : F) * (((α i E a)⁻¹ : Fˣ) : F)) * (Pi.single i (1 : F) : ρ → F) j +
            (-(γ : F) * (((α i E a)⁻¹ : Fˣ) : F) * (α i E b : F)) * M b j := by ring

private lemma ldc_fold_identity {F ι ρ : Type*} [Field F] [DecidableEq ι] [DecidableEq ρ]
    {M : Matrix ι ρ F}
    {H : ρ → TauCeti.UniformHypergraph 2 ι} (hm : ∀ i, (H i).IsEdgeMatching)
    {α : (i : ρ) → (E : Finset ι) → ι → Fˣ}
    (hsum : ∀ i, ∀ E ∈ (H i).edges, Pi.single i (1 : F) = ∑ a ∈ E, (α i E a : F) • M a)
    (x : ρ → F) :
    ∀ (L : List ρ) (p₀ : Fˣ × ι),
      (p₀.1 : F) • M p₀.2 + (L.map fun i ↦ x i • (Pi.single i (1 : F) : ρ → F)).sum =
        (∑ k : Fin L.length,
          ldcCoeff H α (L.get k) (x (L.get k))
            ((L.take k.1).foldl (fun p i ↦ ldcStep H α i p) p₀) •
              (Pi.single (L.get k) (1 : F) : ρ → F)) +
          ((L.foldl (fun p i ↦ ldcStep H α i p) p₀).1 : F) •
            M (L.foldl (fun p i ↦ ldcStep H α i p) p₀).2 := by
  intro L
  induction L with
  | nil =>
    intro p₀
    simp
  | cons i₀ L ih =>
    intro p₀
    let p₁ := ldcStep H α i₀ p₀
    have hswap : (p₀.1 : F) • M p₀.2 + x i₀ • (Pi.single i₀ (1 : F) : ρ → F) =
        ldcCoeff H α i₀ (x i₀) p₀ • (Pi.single i₀ (1 : F) : ρ → F) +
          (p₁.1 : F) • M p₁.2 := ldc_one_swap hm hsum i₀ (x i₀) p₀
    have hih := ih p₁
    rw [List.map_cons, List.sum_cons, List.foldl_cons]
    let f : Fin (i₀ :: L).length → ρ → F := fun k ↦
      ldcCoeff H α ((i₀ :: L).get k) (x ((i₀ :: L).get k))
        (((i₀ :: L).take k.1).foldl (fun p i ↦ ldcStep H α i p) p₀) •
          (Pi.single ((i₀ :: L).get k) (1 : F) : ρ → F)
    have hsplit : ∑ k : Fin (i₀ :: L).length, f k = f 0 + ∑ k : Fin L.length, f k.succ :=
      Fin.sum_univ_succ f
    change _ = ∑ k : Fin (i₀ :: L).length, f k +
      ((L.foldl (fun p i ↦ ldcStep H α i p) p₁).1 : F) •
        M (L.foldl (fun p i ↦ ldcStep H α i p) p₁).2
    rw [hsplit]
    have hf0 : f 0 = ldcCoeff H α i₀ (x i₀) p₀ • (Pi.single i₀ (1 : F) : ρ → F) := by
      simp [f]
    have hfk : (∑ k : Fin L.length, f k.succ) =
        ∑ k : Fin L.length,
          ldcCoeff H α (L.get k) (x (L.get k))
            ((L.take k.1).foldl (fun p i ↦ ldcStep H α i p) p₁) •
              (Pi.single (L.get k) (1 : F) : ρ → F) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [f, p₁]
    rw [hf0, hfk]
    calc (p₀.1 : F) • M p₀.2 + (x i₀ • (Pi.single i₀ (1 : F) : ρ → F) +
            (L.map fun i ↦ x i • (Pi.single i (1 : F) : ρ → F)).sum)
        = ((p₀.1 : F) • M p₀.2 + x i₀ • (Pi.single i₀ (1 : F) : ρ → F)) +
            (L.map fun i ↦ x i • (Pi.single i (1 : F) : ρ → F)).sum := by abel
      _ = ldcCoeff H α i₀ (x i₀) p₀ • (Pi.single i₀ (1 : F) : ρ → F) +
            ((p₁.1 : F) • M p₁.2 +
              (L.map fun i ↦ x i • (Pi.single i (1 : F) : ρ → F)).sum) := by
          rw [hswap]; abel
      _ = ldcCoeff H α i₀ (x i₀) p₀ • (Pi.single i₀ (1 : F) : ρ → F) +
            ((∑ k : Fin L.length,
              ldcCoeff H α (L.get k) (x (L.get k))
                ((L.take k.1).foldl (fun p i ↦ ldcStep H α i p) p₁) •
                  (Pi.single (L.get k) (1 : F) : ρ → F)) +
              ((L.foldl (fun p i ↦ ldcStep H α i p) p₁).1 : F) •
                M (L.foldl (fun p i ↦ ldcStep H α i p) p₁).2) := by rw [hih]
      _ = _ := by abel

private lemma card_biUnion_edges_eq {ι : Type*} [DecidableEq ι]
    {H : TauCeti.UniformHypergraph 2 ι} (hm : H.IsEdgeMatching) :
    (H.edges.biUnion id).card = 2 * H.edges.card := by
  rw [Finset.card_biUnion]
  · simp_rw [id_eq]
    have hconst : ∑ E ∈ H.edges, E.card = ∑ _ ∈ H.edges, 2 :=
      Finset.sum_congr rfl fun E hE ↦ H.edge_card E hE
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro E₁ hE₁ E₂ hE₂ hne
    exact (TauCeti.UniformHypergraph.isEdgeMatching_iff.mp hm) hE₁ hE₂ hne

private lemma card_filter_ldcCoeff_eq_zero {F ι ρ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι]
    {H : ρ → TauCeti.UniformHypergraph 2 ι} (hm : ∀ i, (H i).IsEdgeMatching)
    (α : (i : ρ) → (E : Finset ι) → ι → Fˣ) (i : ρ) {β : F} (hβ : β ≠ 0) :
    2 * (H i).edges.card ≤
      (Finset.univ.filter fun p : Fˣ × ι ↦ ldcCoeff H α i β p = 0).card := by
  classical
  let S : Finset ι := (H i).edges.biUnion id
  let g : S → Fˣ × ι := fun a ↦
    let E := Classical.choose (Finset.mem_biUnion.mp a.2)
    (Units.mk0 (-β * (α i E a.1 : F)) (mul_ne_zero (neg_ne_zero.mpr hβ) (Units.ne_zero _)), a.1)
  have hinj : Function.Injective g := fun a₁ a₂ h ↦ by
    ext1
    exact (Prod.ext_iff.mp h).2
  have hsub : ∀ a : S,
      g a ∈ Finset.univ.filter fun p : Fˣ × ι ↦ ldcCoeff H α i β p = 0 := by
    intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let E := Classical.choose (Finset.mem_biUnion.mp a.2)
    have hE : E ∈ (H i).edges ∧ a.1 ∈ E := Classical.choose_spec (Finset.mem_biUnion.mp a.2)
    have hpe : pairEdge (H i) a.1 = some E := (pairEdge_eq_some_iff (hm i)).mpr hE
    change ldcCoeff H α i β (g a) = 0
    dsimp [ldcCoeff, g]
    rw [hpe]
    change β + (-β * (α i E a.1 : F)) * (((α i E a.1)⁻¹ : Fˣ) : F) = 0
    have hinv : ((α i E a.1 : Fˣ) : F) * (((α i E a.1)⁻¹ : Fˣ) : F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc β + (-β * (α i E a.1 : F)) * (((α i E a.1)⁻¹ : Fˣ) : F)
        = β - β * (((α i E a.1 : Fˣ) : F) * (((α i E a.1)⁻¹ : Fˣ) : F)) := by ring
      _ = 0 := by rw [hinv]; ring
  calc 2 * (H i).edges.card = S.card := (card_biUnion_edges_eq (hm i)).symm
    _ = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ (Finset.univ.filter fun p : Fˣ × ι ↦ ldcCoeff H α i β p = 0).card :=
        Finset.card_le_card_of_injOn g (fun a _ ↦ hsub a) (fun a₁ _ a₂ _ h ↦ hinj h)

private lemma hammingNorm_sum_pi_single_le {F ρ : Type*} [Field F] [DecidableEq F]
    [Fintype ρ] [DecidableEq ρ]
    {L : List ρ} (c : Fin L.length → F) :
    hammingNorm (∑ k : Fin L.length, c k • (Pi.single (L.get k) (1 : F) : ρ → F)) ≤
      L.length - (Finset.univ.filter fun k : Fin L.length ↦ c k = 0).card := by
  let v : ρ → F := ∑ k : Fin L.length, c k • (Pi.single (L.get k) (1 : F) : ρ → F)
  let nz := Finset.univ.filter fun k : Fin L.length ↦ c k ≠ 0
  have hsub : Finset.univ.filter (fun j : ρ ↦ v j ≠ 0) ⊆
      nz.image (fun k : Fin L.length ↦ L.get k) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj' : (∑ k : Fin L.length, if j = L.get k then c k else 0) ≠ 0 := by
      simpa [v, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] using hj
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
    rw [Finset.mem_image]
    refine ⟨k, ?_, ?_⟩
    · simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hck
      simp [hck] at hk
    · by_contra hne
      have hget : L.get k ≠ j := hne
      simp only [List.get_eq_getElem] at hget
      have hne' : j ≠ L[k.1] := hget.symm
      simp [hne'] at hk
  have hcard1 : hammingNorm v ≤ nz.card := by
    change (Finset.univ.filter (fun j : ρ ↦ v j ≠ 0)).card ≤ nz.card
    calc (Finset.univ.filter (fun j : ρ ↦ v j ≠ 0)).card
        ≤ (nz.image fun k : Fin L.length ↦ L.get k).card := Finset.card_le_card hsub
      _ ≤ nz.card := Finset.card_image_le
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L.length)))
    (p := fun k ↦ c k = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  have hnz : nz = Finset.univ.filter fun k : Fin L.length ↦ ¬ (c k = 0) := rfl
  rw [← hnz] at hpart
  change hammingNorm v ≤ _
  omega

private lemma exists_ldcStep_zero_count_ge
    {F ι ρ : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {H : ρ → TauCeti.UniformHypergraph 2 ι}
    (hm : ∀ i, (H i).IsEdgeMatching)
    {δ : ℝ} (hδ : 0 < δ)
    (hcard : ∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ))
    (α : (i : ρ) → Finset ι → ι → Fˣ)
    (x : ρ → F) (L : List ρ) (hx_ne : ∀ k : Fin L.length, x (L.get k) ≠ 0) :
    ∃ p₀ : Fˣ × ι,
      (2 * δ / (Fintype.card F : ℝ)) * (L.length : ℝ) ≤
        ((Finset.univ.filter fun k : Fin L.length ↦
          ldcCoeff H α (L.get k) (x (L.get k))
            ((L.take k.1).foldl (fun p i ↦ ldcStep H α i p) p₀) = 0).card : ℝ) := by
  classical
  let p_step : ℕ → Fˣ × ι → Fˣ × ι := fun t p₀ ↦
    (L.take t).foldl (fun p i ↦ ldcStep H α i p) p₀
  let β' : Fin L.length → Fˣ × ι → F := fun k p₀ ↦
    ldcCoeff H α (L.get k) (x (L.get k)) (p_step k.1 p₀)
  let Z : Fˣ × ι → ℕ := fun p₀ ↦
    (Finset.univ.filter fun k : Fin L.length ↦ β' k p₀ = 0).card
  have hZ_sum : (∑ p₀ : Fˣ × ι, (Z p₀ : ℝ)) =
      ∑ k : Fin L.length, ((Finset.univ.filter fun p₀ : Fˣ × ι ↦ β' k p₀ = 0).card : ℝ) := by
    norm_cast
    simp only [Z, Finset.card_filter]
    exact Finset.sum_comm
  have hk_lb : ∀ k : Fin L.length,
      2 * δ * (Fintype.card ι : ℝ) ≤
        ((Finset.univ.filter fun p₀ : Fˣ × ι ↦ β' k p₀ = 0).card : ℝ) := by
    intro k
    let e := Equiv.ofBijective (p_step k.1) (foldl_ldcStep_bijective hm α (L.take k.1))
    have hcard_eq : (Finset.univ.filter fun p₀ : Fˣ × ι ↦ β' k p₀ = 0).card =
        (Finset.univ.filter fun p : Fˣ × ι ↦ ldcCoeff H α (L.get k) (x (L.get k)) p = 0).card := by
      refine Finset.card_bij (fun p₀ _ ↦ e p₀) ?_ ?_ ?_
      · intro p₀ hp₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₀ ⊢
        exact hp₀
      · intro p₁ _ p₂ _ h
        exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        change ldcCoeff H α (L.get k) (x (L.get k)) (e (e.symm p)) = 0
        rw [e.apply_symm_apply]
        exact hp
    rw [hcard_eq]
    have h1 := Nat.cast_le (α := ℝ).mpr (card_filter_ldcCoeff_eq_zero hm α (L.get k) (hx_ne k))
    have h2 := hcard (L.get k)
    push_cast at h1
    linarith
  have hcard_univ :
      (Fintype.card (Fˣ × ι) : ℝ) = ((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_units]
    have hq2 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_mul, Nat.cast_sub hq2, Nat.cast_one]
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have huniv_pos : (0 : ℝ) < (Fintype.card (Fˣ × ι) : ℝ) := by
    rw [hcard_univ]; exact mul_pos hq1_pos hn_pos
  have hsum_lb :
      (2 * δ / (Fintype.card F : ℝ)) * (L.length : ℝ) * (Fintype.card (Fˣ × ι) : ℝ) ≤
        ∑ p₀ : Fˣ × ι, (Z p₀ : ℝ) := by
    have hsum_k :
        (L.length : ℝ) * (2 * δ * (Fintype.card ι : ℝ)) ≤ ∑ p₀ : Fˣ × ι, (Z p₀ : ℝ) := by
      rw [hZ_sum]
      calc (L.length : ℝ) * (2 * δ * (Fintype.card ι : ℝ))
          = ∑ _ : Fin L.length, (2 * δ * (Fintype.card ι : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k : Fin L.length,
              ((Finset.univ.filter fun p₀ : Fˣ × ι ↦ β' k p₀ = 0).card : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hk_lb k
    have hmul_le :
        (2 * δ / (Fintype.card F : ℝ)) * ((Fintype.card F : ℝ) - 1) ≤ 2 * δ := by
      have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
      nlinarith
    calc (2 * δ / (Fintype.card F : ℝ)) * (L.length : ℝ) * (Fintype.card (Fˣ × ι) : ℝ)
        = (L.length : ℝ) * ((2 * δ / (Fintype.card F : ℝ)) * ((Fintype.card F : ℝ) - 1) *
            (Fintype.card ι : ℝ)) := by rw [hcard_univ]; ring
      _ ≤ (L.length : ℝ) * (2 * δ * (Fintype.card ι : ℝ)) := by gcongr
      _ ≤ ∑ p₀ : Fˣ × ι, (Z p₀ : ℝ) := hsum_k
  obtain ⟨p₀, -, hp₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun p ↦ (Z p : ℝ)) Finset.univ_nonempty
  refine ⟨p₀, ?_⟩
  have hle_sum : ∑ p : Fˣ × ι, (Z p : ℝ) ≤ (Fintype.card (Fˣ × ι) : ℝ) * (Z p₀ : ℝ) := by
    calc ∑ p : Fˣ × ι, (Z p : ℝ) ≤ ∑ _ : Fˣ × ι, (Z p₀ : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ hp₀_max p (Finset.mem_univ p)
      _ = (Fintype.card (Fˣ × ι) : ℝ) * (Z p₀ : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmul : (2 * δ / (Fintype.card F : ℝ)) * (L.length : ℝ) * (Fintype.card (Fˣ × ι) : ℝ) ≤
      (Z p₀ : ℝ) * (Fintype.card (Fˣ × ι) : ℝ) := by linarith
  exact le_of_mul_le_mul_right hmul huniv_pos

end ContractionHelpers

/-- **Weight contraction lemma for linear `2`-LDCs**:
if `M : Matrix ι ρ F` forms a `(2, δ)`-locally decodable code on a nonempty row type `ι`, then
for every message vector `x : ρ → F`, there exist two row indices `a₁, a₂ : ι` and nonzero scalars
`γ₁, γ₂ : Fˣ` such that
`hammingNorm (x + (γ₁ : F) • M a₁ + (γ₂ : F) • M a₂) ≤ (1 - 2 * δ / |F|) * hammingNorm x`. -/
theorem IsLocallyDecodable.exists_hammingNorm_add_le
    {F ι ρ : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Nonempty ι]
    [Fintype ρ] [DecidableEq ρ] {M : Matrix ι ρ F} {δ : ℝ}
    (hM : M.IsLocallyDecodable 2 δ) (x : ρ → F) :
    ∃ (a₁ a₂ : ι) (γ₁ γ₂ : Fˣ),
      (hammingNorm (x + (γ₁ : F) • M a₁ + (γ₂ : F) • M a₂) : ℝ) ≤
        (1 - 2 * δ / (Fintype.card F : ℝ)) * (hammingNorm x : ℝ) := by
  classical
  rcases le_or_gt δ 0 with hδ | hδ
  · let a₀ : ι := Classical.arbitrary ι
    refine ⟨a₀, a₀, 1, -1, ?_⟩
    have hvec : x + ((1 : Fˣ) : F) • M a₀ + ((-1 : Fˣ) : F) • M a₀ = x := by
      simp [add_assoc, neg_smul]
    rw [hvec]
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hfac : (1 : ℝ) ≤ 1 - 2 * δ / (Fintype.card F : ℝ) := by
      have hnonpos : 2 * δ / (Fintype.card F : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hq_pos.le
      linarith
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hfac
  obtain ⟨H, hm, hcard, hsum⟩ := isLocallyDecodable_iff.mp hM
  let α : (i : ρ) → (E : Finset ι) → ι → Fˣ := fun i E ↦
    if h : E ∈ (H i).edges then Classical.choose (hsum i E h) else fun _ ↦ 1
  have hα : ∀ i, ∀ E ∈ (H i).edges, Pi.single i (1 : F) = ∑ a ∈ E, (α i E a : F) • M a := by
    intro i E hE
    dsimp [α]
    rw [dite_eq_iff.mpr (Or.inl ⟨hE, rfl⟩)]
    exact Classical.choose_spec (hsum i E hE)
  let S : Finset ρ := Finset.univ.filter fun i ↦ x i ≠ 0
  let L : List ρ := S.toList
  have hL_len : L.length = hammingNorm x := by simp [L, S, hammingNorm, Finset.length_toList]
  have hx_sum : (L.map fun i ↦ x i • (Pi.single i (1 : F) : ρ → F)).sum = x := by
    have hsum_finset : (L.map fun i ↦ x i • (Pi.single i (1 : F) : ρ → F)).sum =
        ∑ i ∈ S, x i • (Pi.single i (1 : F) : ρ → F) := by simp [L]
    rw [hsum_finset]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, S]
    have hite : ∀ i : ρ, x i * (if j = i then (1 : F) else 0) = if i = j then x i else 0 :=
      fun i ↦ by split_ifs with h1 h2 <;> simp_all
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hj
    · rfl
    · push Not at hj; exact hj.symm
  let p_step : ℕ → Fˣ × ι → Fˣ × ι := fun t p₀ ↦
    (L.take t).foldl (fun p i ↦ ldcStep H α i p) p₀
  let β' : Fin L.length → Fˣ × ι → F := fun k p₀ ↦
    ldcCoeff H α (L.get k) (x (L.get k)) (p_step k.1 p₀)
  let Z : Fˣ × ι → ℕ := fun p₀ ↦
    (Finset.univ.filter fun k : Fin L.length ↦ β' k p₀ = 0).card
  have hid : ∀ p₀ : Fˣ × ι,
      x + (p₀.1 : F) • M p₀.2 + ((- (p_step L.length p₀).1 : Fˣ) : F) • M (p_step L.length p₀).2 =
        ∑ k : Fin L.length, β' k p₀ • (Pi.single (L.get k) (1 : F) : ρ → F) := by
    intro p₀
    have hfold := ldc_fold_identity hm hα x L p₀
    rw [hx_sum] at hfold
    have hstep_full : L.foldl (fun p i ↦ ldcStep H α i p) p₀ = p_step L.length p₀ := by
      simp [p_step]
    rw [hstep_full] at hfold
    have hneg : ((- (p_step L.length p₀).1 : Fˣ) : F) • M (p_step L.length p₀).2 =
        - (((p_step L.length p₀).1 : F) • M (p_step L.length p₀).2) := by
      simp [Units.val_neg, neg_smul]
    rw [hneg]
    calc x + (p₀.1 : F) • M p₀.2 + -(((p_step L.length p₀).1 : F) • M (p_step L.length p₀).2)
        = ((p₀.1 : F) • M p₀.2 + x) - ((p_step L.length p₀).1 : F) • M (p_step L.length p₀).2 := by
          abel
      _ = ∑ k : Fin L.length, β' k p₀ • (Pi.single (L.get k) (1 : F) : ρ → F) := by
          rw [hfold]; abel
  have hx_ne : ∀ k : Fin L.length, x (L.get k) ≠ 0 := fun k ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem L k))).2
  obtain ⟨p₀, hp₀_lb'⟩ := exists_ldcStep_zero_count_ge hm hδ hcard α x L hx_ne
  have hp₀_lb : (2 * δ / (Fintype.card F : ℝ)) * (hammingNorm x : ℝ) ≤ (Z p₀ : ℝ) := by
    have hL_cast : (L.length : ℝ) = (hammingNorm x : ℝ) := by exact_mod_cast hL_len
    exact hL_cast ▸ hp₀_lb'
  refine ⟨p₀.2, (p_step L.length p₀).2, p₀.1, -(p_step L.length p₀).1, ?_⟩
  rw [hid p₀]
  have hnorm_nat := hammingNorm_sum_pi_single_le (fun k ↦ β' k p₀)
  have hZ_le_len : Z p₀ ≤ L.length := by
    simpa [Z, Fintype.card_fin] using Finset.card_filter_le
      (Finset.univ : Finset (Fin L.length)) (fun k ↦ β' k p₀ = 0)
  have hnorm_real :
      (hammingNorm (∑ k : Fin L.length, β' k p₀ • (Pi.single (L.get k) (1 : F) : ρ → F)) : ℝ) ≤
        (hammingNorm x : ℝ) - (Z p₀ : ℝ) := by
    have hcast : (hammingNorm (∑ k : Fin L.length,
        β' k p₀ • (Pi.single (L.get k) (1 : F) : ρ → F)) : ℝ) ≤
        ((L.length - Z p₀ : ℕ) : ℝ) := Nat.cast_le (α := ℝ).mpr hnorm_nat
    rw [Nat.cast_sub hZ_le_len] at hcast
    have hL_cast : (L.length : ℝ) = (hammingNorm x : ℝ) := by exact_mod_cast hL_len
    linarith
  linarith

/-! ### 2. Compression Theorem and `k = 1` Boundary Erratum -/

/-- Whenever a matrix `M : Matrix ι ρ F` on nonempty coordinate types `ι` and `ρ` forms a
`(2, δ)`-locally decodable code, the query matching density satisfies `2 * δ ≤ 1` (since each
matching `H i` uses `2 * (H i).edges.card` disjoint rows inside `ι`). -/
theorem IsLocallyDecodable.two_mul_le_one
    {F ι ρ : Type*} [Field F] [Fintype ι] [Nonempty ι] [Nonempty ρ] [DecidableEq ρ]
    {M : Matrix ι ρ F} {δ : ℝ} (hM : M.IsLocallyDecodable 2 δ) : 2 * δ ≤ 1 := by
  classical
  obtain ⟨H, hm, hcard, -⟩ := isLocallyDecodable_iff.mp hM
  let i₀ : ρ := Classical.arbitrary ρ
  have hbi : 2 * (H i₀).edges.card ≤ Fintype.card ι := by
    rw [← card_biUnion_edges_eq (hm i₀)]
    exact Finset.card_le_univ _
  have hreal : (2 : ℝ) * ((H i₀).edges.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hbi
  have hcard_i₀ := hcard i₀
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : 2 * δ * (Fintype.card ι : ℝ) ≤ 1 * (Fintype.card ι : ℝ) := by linarith
  exact le_of_mul_le_mul_right hmul hn_pos

/-- **Erratum counterexample (single-column boundary for logarithmic row-span compression)**:
the literal bound `I.card ≤ c * q * δ⁻¹ * Real.log (Fintype.card ρ)` fails at `Fintype.card ρ = 1`
for every `c : ℝ`, since `Real.log 1 = 0` forces `I = ∅` while any nonzero `x : Fin 1 → ZMod 2`
lies outside `Submodule.span (ZMod 2) ∅`. -/
theorem exists_counterexample_compression_two_ldc_card_one :
    ∃ (C : TauCeti.LinearCode (ZMod 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 1) (ZMod 2)),
      C.IsColumnGeneratorMatrix M ∧
      M.IsLocallyDecodable 2 (1 / 2) ∧
      ∀ c : ℝ, ∃ x : Fin 1 → ZMod 2,
        ¬ ∃ I : Finset (Fin 2),
          (I.card : ℝ) ≤ c * (Fintype.card (ZMod 2) : ℝ) * (1 / 2 : ℝ)⁻¹ *
            Real.log (Fintype.card (Fin 1) : ℝ) ∧
          x ∈ Submodule.span (ZMod 2) (M '' (I : Set (Fin 2))) := by
  let M : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let C : TauCeti.LinearCode (ZMod 2) (Fin 2) := M.transpose.generatedBy
  have hli : LinearIndependent (ZMod 2) M.col := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    fin_cases j
    have h0 := congrFun ha 0
    simpa [M] using h0
  have hgen : C.IsColumnGeneratorMatrix M :=
    ⟨Matrix.isGeneratorMatrix_generatedBy M.transpose, hli⟩
  have hldc : M.IsLocallyDecodable 2 (1 / 2) := by
    rw [isLocallyDecodable_zmod_two_iff]
    let E : Finset (Fin 2) := {0, 1}
    let H : Fin 1 → TauCeti.UniformHypergraph 2 (Fin 2) := fun _ ↦
      ⟨{E}, fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide⟩
    refine ⟨H, fun i ↦ ?_, fun i ↦ ?_, fun i e he ↦ ?_⟩
    · rw [TauCeti.UniformHypergraph.isEdgeMatching_iff]
      intro e₁ he₁ e₂ he₂ hne
      exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne
    · simp only [H, Finset.card_singleton, Fintype.card_fin]
      norm_num
    · rw [Finset.mem_singleton.mp he]
      fin_cases i
      ext j
      fin_cases j
      dsimp only [Fin.zero_eta]
      change (Pi.single (0 : Fin 1) (1 : ZMod 2) : Fin 1 → ZMod 2) 0 = (∑ a ∈ E, M a) 0
      rw [Finset.sum_apply 0 E (fun a ↦ M a), Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp [M]
  refine ⟨C, M, hgen, hldc, fun c ↦ ⟨fun _ ↦ 1, ?_⟩⟩
  rintro ⟨I, hI_card, hx_mem⟩
  simp only [Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero] at hI_card
  have hI_zero : I.card = 0 := by
    have hcast : (I.card : ℝ) = 0 := le_antisymm hI_card (Nat.cast_nonneg _)
    exact_mod_cast hcast
  rw [Finset.card_eq_zero] at hI_zero
  subst hI_zero
  have himg : (M '' (∅ : Set (Fin 2))) = ∅ := Set.image_empty (fun i ↦ M i)
  rw [Finset.coe_empty, himg, Submodule.span_empty, Submodule.mem_bot] at hx_mem
  have h1 : (1 : ZMod 2) = 0 := congrFun hx_mem 0
  revert h1
  decide

section CompressionHelpers

private lemma exists_compressed_step_le
    {F ι ρ : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Nonempty ι]
    [Fintype ρ] [DecidableEq ρ] {M : Matrix ι ρ F} {δ : ℝ}
    (hM : M.IsLocallyDecodable 2 δ) (hδ_le : 2 * δ ≤ (Fintype.card F : ℝ)) (x : ρ → F) :
    ∀ t : ℕ, ∃ (I : Finset ι) (y : ρ → F),
      I.card ≤ 2 * t ∧
      x - y ∈ Submodule.span F (M '' (I : Set ι)) ∧
      (hammingNorm y : ℝ) ≤ (1 - 2 * δ / (Fintype.card F : ℝ)) ^ t * (hammingNorm x : ℝ) := by
  classical
  intro t
  have hfac_nn : 0 ≤ 1 - 2 * δ / (Fintype.card F : ℝ) := by
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : 2 * δ / (Fintype.card F : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hδ_le
    linarith
  induction t with
  | zero =>
    refine ⟨∅, x, by simp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨I, y, hI_card, hy_sub, hy_norm⟩ := ih
    obtain ⟨a₁, a₂, γ₁, γ₂, hstep⟩ := hM.exists_hammingNorm_add_le y
    let y' := y + (γ₁ : F) • M a₁ + (γ₂ : F) • M a₂
    let I' := insert a₁ (insert a₂ I)
    refine ⟨I', y', ?_, ?_, ?_⟩
    · calc I'.card ≤ (insert a₂ I).card + 1 := Finset.card_insert_le _ _
        _ ≤ (I.card + 1) + 1 := by grw [Finset.card_insert_le]
        _ ≤ 2 * (t + 1) := by omega
    · have hsub : I ⊆ I' := fun a ha ↦
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
      have hy_sub' : x - y ∈ Submodule.span F (M '' (I' : Set ι)) :=
        Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) hy_sub
      have ha₁_mem : M a₁ ∈ Submodule.span F (M '' (I' : Set ι)) :=
        Submodule.subset_span
          ⟨a₁, Finset.mem_coe.mpr (Finset.mem_insert_self a₁ (insert a₂ I)), rfl⟩
      have ha₂_mem : M a₂ ∈ Submodule.span F (M '' (I' : Set ι)) :=
        Submodule.subset_span
          ⟨a₂, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self a₂ I)), rfl⟩
      have ha₁_smul : (γ₁ : F) • M a₁ ∈ Submodule.span F (M '' (I' : Set ι)) :=
        Submodule.smul_mem _ (γ₁ : F) ha₁_mem
      have ha₂_smul : (γ₂ : F) • M a₂ ∈ Submodule.span F (M '' (I' : Set ι)) :=
        Submodule.smul_mem _ (γ₂ : F) ha₂_mem
      have hsub1 : (x - y) - (γ₁ : F) • M a₁ ∈ Submodule.span F (M '' (I' : Set ι)) :=
        (Submodule.span F (M '' (I' : Set ι))).sub_mem hy_sub' ha₁_smul
      have hdiff : x - y' = ((x - y) - (γ₁ : F) • M a₁) - (γ₂ : F) • M a₂ := by
        dsimp [y']; abel
      rw [hdiff]
      exact (Submodule.span F (M '' (I' : Set ι))).sub_mem hsub1 ha₂_smul
    · calc (hammingNorm y' : ℝ)
          ≤ (1 - 2 * δ / (Fintype.card F : ℝ)) * (hammingNorm y : ℝ) := hstep
        _ ≤ (1 - 2 * δ / (Fintype.card F : ℝ)) *
              ((1 - 2 * δ / (Fintype.card F : ℝ)) ^ t * (hammingNorm x : ℝ)) :=
            mul_le_mul_of_nonneg_left hy_norm hfac_nn
        _ = (1 - 2 * δ / (Fintype.card F : ℝ)) ^ (t + 1) * (hammingNorm x : ℝ) := by
            rw [pow_succ']; ring

private lemma two_mul_le_card_field
    {F ι ρ : Type*} [Field F] [Fintype F] [Fintype ι] [Nonempty ι] [Fintype ρ] [DecidableEq ρ]
    {M : Matrix ι ρ F} {δ : ℝ} (hM : M.IsLocallyDecodable 2 δ)
    (hne : (Finset.univ : Finset ρ).Nonempty) :
    2 * δ ≤ (Fintype.card F : ℝ) := by
  have : Nonempty ρ := ⟨hne.choose⟩
  have h2δ : 2 * δ ≤ 1 := hM.two_mul_le_one
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  linarith

private lemma one_sub_pow_mul_lt_one_of_pos
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - u) ^ (Nat.ceil (Real.log (2 * (k : ℝ)) / u)) * (k : ℝ) < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k_gt1 : 1 < 2 * (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos h2k_gt1
  set t : ℕ := Nat.ceil (Real.log (2 * (k : ℝ)) / u)
  have ht_ge : Real.log (2 * (k : ℝ)) / u ≤ (t : ℝ) := Nat.le_ceil _
  have htu : Real.log (2 * (k : ℝ)) ≤ (t : ℝ) * u := (div_le_iff₀ hu0).mp ht_ge
  have h1mu : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h1mu_nn : 0 ≤ 1 - u := by linarith
  have hpow_le : (1 - u) ^ t ≤ Real.exp (-((t : ℝ) * u)) := by
    calc (1 - u) ^ t ≤ (Real.exp (-u)) ^ t := pow_le_pow_left₀ h1mu_nn h1mu t
      _ = Real.exp ((t : ℝ) * (-u)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((t : ℝ) * u)) := by ring_nf
  have hexp_le : Real.exp (-((t : ℝ) * u)) ≤ (2 * (k : ℝ))⁻¹ := by
    calc Real.exp (-((t : ℝ) * u)) ≤ Real.exp (-Real.log (2 * (k : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg htu)
      _ = (2 * (k : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  calc (1 - u) ^ t * (k : ℝ)
      ≤ Real.exp (-((t : ℝ) * u)) * (k : ℝ) := mul_le_mul_of_nonneg_right hpow_le hk_pos.le
    _ ≤ (2 * (k : ℝ))⁻¹ * (k : ℝ) := mul_le_mul_of_nonneg_right hexp_le hk_pos.le
    _ = 1 / 2 := by field_simp [hk_pos.ne']
    _ < 1 := by norm_num

private lemma one_sub_pow_le_quarter
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (1 - u) ^ (Nat.ceil (Real.log 4 / u)) ≤ 1 / 4 := by
  have h4_pos : (0 : ℝ) < 4 := by norm_num
  set t : ℕ := Nat.ceil (Real.log 4 / u)
  have ht_ge : Real.log 4 / u ≤ (t : ℝ) := Nat.le_ceil _
  have htu : Real.log 4 ≤ (t : ℝ) * u := (div_le_iff₀ hu0).mp ht_ge
  have h1mu : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h1mu_nn : 0 ≤ 1 - u := by linarith
  calc (1 - u) ^ t ≤ (Real.exp (-u)) ^ t := pow_le_pow_left₀ h1mu_nn h1mu t
    _ = Real.exp ((t : ℝ) * (-u)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-((t : ℝ) * u)) := by ring_nf
    _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (neg_le_neg htu)
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log h4_pos, one_div]

private lemma exists_span_compression_of_log_bound
    {F ι ρ : Type*} [Field F] [Fintype F] [Fintype ι] [Nonempty ι] [Fintype ρ] [DecidableEq ρ]
    {M : Matrix ι ρ F} {δ L : ℝ} (hδ : 0 < δ) (hM : M.IsLocallyDecodable 2 δ)
    (hk : 1 ≤ Fintype.card ρ) (hL_half : 1 ≤ 2 * L)
    (hlog2k : Real.log (2 * (Fintype.card ρ : ℝ)) ≤ 2 * L) (x : ρ → F) :
    ∃ I : Finset ι,
      (I.card : ℝ) ≤ 4 * (Fintype.card F : ℝ) * δ⁻¹ * L ∧
      x ∈ Submodule.span F (M '' (I : Set ι)) := by
  classical
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hρ_ne : (Finset.univ : Finset ρ).Nonempty := Finset.card_pos.mp hk
  have hρ_nonempty : Nonempty ρ := ⟨hρ_ne.choose⟩
  have h2δ : 2 * δ ≤ (Fintype.card F : ℝ) := two_mul_le_card_field hM hρ_ne
  have h2δ1 : 2 * δ ≤ 1 := hM.two_mul_le_one
  set u : ℝ := 2 * δ / (Fintype.card F : ℝ)
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hq_pos).mpr h2δ
  have hu_le_half : u ≤ 1 / 2 := by
    dsimp [u]; rw [div_le_iff₀ hq_pos]; nlinarith
  have hu_inv : u⁻¹ = (Fintype.card F : ℝ) * δ⁻¹ / 2 := by
    dsimp [u]; field_simp [hq_pos.ne', hδ.ne']
  have hu_inv_ge_two : 2 ≤ u⁻¹ := by
    have h := inv_anti₀ hu0 hu_le_half
    norm_num at h
    exact h
  set t : ℕ := Nat.ceil (Real.log (2 * (Fintype.card ρ : ℝ)) / u)
  obtain ⟨I, y, hI_card, hy_sub, hy_norm⟩ := exists_compressed_step_le hM h2δ x t
  have hy_lt : (hammingNorm y : ℝ) < 1 := by
    have hle : (hammingNorm y : ℝ) ≤ (1 - u) ^ t * (Fintype.card ρ : ℝ) := by
      have hnorm_le : (hammingNorm x : ℝ) ≤ (Fintype.card ρ : ℝ) := by
        exact_mod_cast hammingNorm_le_card_fintype (x := x)
      exact hy_norm.trans (mul_le_mul_of_nonneg_left hnorm_le (pow_nonneg (by linarith) t))
    exact hle.trans_lt (one_sub_pow_mul_lt_one_of_pos hu0 hu1 hk)
  have hy0 : y = 0 := by
    rw [← hammingNorm_eq_zero]
    have hy_nat : hammingNorm y < 1 := by exact_mod_cast hy_lt
    omega
  have hx_mem : x ∈ Submodule.span F (M '' (I : Set ι)) := by simpa [hy0] using hy_sub
  have h2k_gt1 : 1 ≤ 2 * (Fintype.card ρ : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast hk
    linarith
  have ht_lt : (t : ℝ) < Real.log (2 * (Fintype.card ρ : ℝ)) / u + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h2k_gt1) hu0.le)
  have hL_nn : 0 ≤ L := by linarith
  have hI_le : (I.card : ℝ) ≤ 4 * (Fintype.card F : ℝ) * δ⁻¹ * L := by
    have hI_cast : (I.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hI_card
    calc (I.card : ℝ) ≤ 2 * (t : ℝ) := hI_cast
      _ ≤ 2 * (Real.log (2 * (Fintype.card ρ : ℝ)) / u + 1) := by linarith
      _ = 2 * Real.log (2 * (Fintype.card ρ : ℝ)) * u⁻¹ + 2 := by ring
      _ ≤ 2 * (2 * L) * u⁻¹ + 4 * L := by
          have h1 : 2 * Real.log (2 * (Fintype.card ρ : ℝ)) * u⁻¹ ≤ 2 * (2 * L) * u⁻¹ := by gcongr
          linarith
      _ ≤ 4 * L * u⁻¹ + 2 * u⁻¹ * L := by nlinarith
      _ = 6 * u⁻¹ * L := by ring
      _ = 3 * (Fintype.card F : ℝ) * δ⁻¹ * L := by rw [hu_inv]; ring
      _ ≤ 4 * (Fintype.card F : ℝ) * δ⁻¹ * L := by
          have hnn : 0 ≤ (Fintype.card F : ℝ) * δ⁻¹ * L := by positivity
          linarith
  exact ⟨I, hI_le, hx_mem⟩

private lemma exists_approx_span_compression_two_ldc
    {F ι ρ : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Nonempty ι]
    [Fintype ρ] [DecidableEq ρ] {M : Matrix ι ρ F} {δ : ℝ}
    (hδ : 0 < δ) (hM : M.IsLocallyDecodable 2 δ) (hk : 1 ≤ Fintype.card ρ) (x : ρ → F) :
    ∃ (J : Finset ι) (y : ρ → F),
      (J.card : ℝ) ≤ 4 * (Fintype.card F : ℝ) * δ⁻¹ ∧
      y ∈ Submodule.span F (M '' (J : Set ι)) ∧
      (hammingDist x y : ℝ) ≤ (Fintype.card ρ : ℝ) / 4 := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hρ_ne : (Finset.univ : Finset ρ).Nonempty := Finset.card_pos.mp hk
  have hρ_nonempty : Nonempty ρ := ⟨hρ_ne.choose⟩
  have h2δ : 2 * δ ≤ (Fintype.card F : ℝ) := two_mul_le_card_field hM hρ_ne
  have h2δ1 : 2 * δ ≤ 1 := hM.two_mul_le_one
  set u : ℝ := 2 * δ / (Fintype.card F : ℝ)
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hq_pos).mpr h2δ
  have hu_le_half : u ≤ 1 / 2 := by
    dsimp [u]; rw [div_le_iff₀ hq_pos]; nlinarith
  have hu_inv : u⁻¹ = (Fintype.card F : ℝ) * δ⁻¹ / 2 := by
    dsimp [u]; field_simp [hq_pos.ne', hδ.ne']
  have hu_inv_ge_two : 2 ≤ u⁻¹ := by
    have h := inv_anti₀ hu0 hu_le_half
    norm_num at h
    exact h
  set t : ℕ := Nat.ceil (Real.log 4 / u)
  obtain ⟨J, z, hJ_card, hz_sub, hz_norm⟩ := exists_compressed_step_le hM h2δ x t
  refine ⟨J, x - z, ?_, hz_sub, ?_⟩
  · have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have ht_lt : (t : ℝ) < Real.log 4 / u + 1 := Nat.ceil_lt_add_one (div_nonneg hlog4_nn hu0.le)
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have h2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      push_cast
      linarith
    have hJ_cast : (J.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hJ_card
    calc (J.card : ℝ) ≤ 2 * (t : ℝ) := hJ_cast
      _ ≤ 2 * (Real.log 4 / u + 1) := by linarith
      _ = 2 * Real.log 4 * u⁻¹ + 2 := by ring
      _ ≤ 2 * 2 * u⁻¹ + u⁻¹ := by
          have h1 : 2 * Real.log 4 * u⁻¹ ≤ 2 * 2 * u⁻¹ := by gcongr
          linarith [hu_inv_ge_two]
      _ = 5 * u⁻¹ := by ring
      _ = (5 / 2) * (Fintype.card F : ℝ) * δ⁻¹ := by rw [hu_inv]; ring
      _ ≤ 4 * (Fintype.card F : ℝ) * δ⁻¹ := by
          have hnn : 0 ≤ (Fintype.card F : ℝ) * δ⁻¹ := by positivity
          linarith
  · have hdist : hammingDist x (x - z) = hammingNorm z := by
      rw [hammingDist_eq_hammingNorm]
      have hsub : -x + (x - z) = -z := by abel
      rw [hsub]
      simp only [hammingNorm, Pi.neg_apply, ne_eq, neg_eq_zero]
    rw [hdist]
    have hpow : (1 - u) ^ t ≤ 1 / 4 := one_sub_pow_le_quarter hu0 hu1
    have hnorm_le : (hammingNorm x : ℝ) ≤ (Fintype.card ρ : ℝ) := by
      exact_mod_cast hammingNorm_le_card_fintype (x := x)
    have hz_nn : (0 : ℝ) ≤ (hammingNorm x : ℝ) := Nat.cast_nonneg _
    calc (hammingNorm z : ℝ) ≤ (1 - u) ^ t * (hammingNorm x : ℝ) := hz_norm
      _ ≤ (1 / 4) * (hammingNorm x : ℝ) := mul_le_mul_of_nonneg_right hpow hz_nn
      _ ≤ (1 / 4) * (Fintype.card ρ : ℝ) := by linarith
      _ = (Fintype.card ρ : ℝ) / 4 := by ring

end CompressionHelpers

/-- **Compression theorem for linear `2`-LDCs**:
there exists an absolute constant `c > 0` such that for any finite field `F`, nonempty `ι`,
finite `ρ`, and `(2, δ)`-locally decodable matrix `M : Matrix ι ρ F` with `0 < δ`, every
message vector `x : ρ → F` admits:
1. under `2 ≤ Fintype.card ρ`, a subset `I : Finset ι` with
   `I.card ≤ c * |F| * δ⁻¹ * Real.log |ρ|` and `x ∈ Submodule.span F (M '' I)`;
2. unconditionally for all `ρ`, a subset `I : Finset ι` with
   `I.card ≤ c * |F| * δ⁻¹ * max 1 (Real.log |ρ|)` and `x ∈ Submodule.span F (M '' I)`;
3. unconditionally for all `ρ`, a subset `J : Finset ι` with
   `J.card ≤ c * |F| * δ⁻¹` and a vector `y ∈ Submodule.span F (M '' J)` within Hamming
   distance `|ρ| / 4` of `x`. -/
theorem exists_compression_two_ldc :
    ∃ c : ℝ, 0 < c ∧
      ∀ {F ι ρ : Type*} [Field F] [Fintype F] [DecidableEq F]
        [Fintype ι] [Nonempty ι] [Fintype ρ] [DecidableEq ρ]
        {M : Matrix ι ρ F} {δ : ℝ},
        0 < δ → M.IsLocallyDecodable 2 δ → ∀ x : ρ → F,
          ((2 ≤ Fintype.card ρ →
              ∃ I : Finset ι,
                (I.card : ℝ) ≤ c * (Fintype.card F : ℝ) * δ⁻¹ * Real.log (Fintype.card ρ : ℝ) ∧
                x ∈ Submodule.span F (M '' (I : Set ι))) ∧
            (∃ I : Finset ι,
              (I.card : ℝ) ≤
                c * (Fintype.card F : ℝ) * δ⁻¹ * max 1 (Real.log (Fintype.card ρ : ℝ)) ∧
              x ∈ Submodule.span F (M '' (I : Set ι))) ∧
            (∃ (J : Finset ι) (y : ρ → F),
              (J.card : ℝ) ≤ c * (Fintype.card F : ℝ) * δ⁻¹ ∧
              y ∈ Submodule.span F (M '' (J : Set ι)) ∧
              (hammingDist x y : ℝ) ≤ (Fintype.card ρ : ℝ) / 4)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro F ι ρ _ _ _ _ _ _ _ M δ hδ hM x
  by_cases hρ : Fintype.card ρ = 0
  · have : IsEmpty ρ := Fintype.card_eq_zero_iff.mp hρ
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hrhs1 : 0 ≤ 4 * (Fintype.card F : ℝ) * δ⁻¹ * max 1 (Real.log (Fintype.card ρ : ℝ)) := by
      positivity
    have hrhs2 : 0 ≤ 4 * (Fintype.card F : ℝ) * δ⁻¹ := by positivity
    refine ⟨fun hk2 ↦ by omega,
      ⟨∅, by simpa using hrhs1, by rw [hx0]; exact Submodule.zero_mem _⟩,
      ⟨∅, 0, by simpa using hrhs2, Submodule.zero_mem _, by simp [hx0]⟩⟩
  have hk_pos_nat : 1 ≤ Fintype.card ρ := Nat.one_le_iff_ne_zero.mpr hρ
  have hk_pos : (0 : ℝ) < (Fintype.card ρ : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  refine ⟨fun hk2 ↦ ?_, ?_, exists_approx_span_compression_two_ldc hδ hM hk_pos_nat x⟩
  · have hlog2 : Real.log 2 ≤ Real.log (Fintype.card ρ : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
    have hhalf : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    refine exists_span_compression_of_log_bound hδ hM hk_pos_nat (by linarith) ?_ x
    rw [Real.log_mul (by norm_num) hk_pos.ne']
    linarith
  · set L : ℝ := max 1 (Real.log (Fintype.card ρ : ℝ))
    have hL1 : 1 ≤ L := le_max_left _ _
    refine exists_span_compression_of_log_bound hδ hM hk_pos_nat (by linarith) ?_ x
    rw [Real.log_mul (by norm_num) hk_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hlogk : Real.log (Fintype.card ρ : ℝ) ≤ L := le_max_right _ _
    linarith

/-! ### 3. Exponential Lower Bound for Linear `2`-LDCs -/

section ExpLBHelpers

private lemma mem_span_finset_image_eq_sum_fin
    {F ι ρ : Type*} [Field F] [Nonempty ι] {M : Matrix ι ρ F}
    {J : Finset ι} {B : ℕ} (hJB : J.card ≤ B) {y : ρ → F}
    (hy : y ∈ Submodule.span F (M '' (J : Set ι))) :
    ∃ f : Fin B → F × ι, y = ∑ s : Fin B, (f s).1 • M (f s).2 := by
  classical
  have hy' : y ∈ Submodule.span F ((fun a : ι ↦ (M a : ρ → F)) '' (J : Set ι)) := hy
  rw [Submodule.mem_span_image_iff_exists_fun] at hy'
  rcases hy' with ⟨J', hJ'J, c, hcy⟩
  have hJ'B : J'.card ≤ B := (Finset.card_le_card hJ'J).trans hJB
  let c' : ι → F := fun a ↦ if ha : a ∈ J' then c ⟨a, ha⟩ else 0
  have hsum_J' : ∑ a : J', c a • M a.1 = ∑ a ∈ J', c' a • M a := by
    rw [← Finset.sum_coe_sort J' (fun a ↦ c' a • M a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [c', a.2]
  let L : List ι := J'.toList
  have hL_len : L.length = J'.card := Finset.length_toList J'
  let a₀ : ι := Classical.arbitrary ι
  let f : Fin B → F × ι := fun s ↦
    if h : s.1 < L.length then (c' (L.get ⟨s.1, h⟩), L.get ⟨s.1, h⟩) else (0, a₀)
  refine ⟨f, ?_⟩
  rw [← hcy]
  have hsum_L : ∑ a : J', c a • M a.1 = ∑ s : Fin L.length, c' (L.get s) • M (L.get s) := by
    rw [hsum_J']
    have h1 : ∑ a ∈ J', c' a • M a = (L.map fun a ↦ c' a • M a).sum := by
      simp [L]
    have hofFn : L.map (fun a ↦ c' a • M a) =
        List.ofFn (fun s : Fin L.length ↦ c' (L.get s) • M (L.get s)) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [h1, hofFn, List.sum_ofFn]
  have hL_le_B : L.length ≤ B := hL_len ▸ hJ'B
  let g : ℕ → ρ → F := fun s ↦
    if h : s < L.length then c' (L.get ⟨s, h⟩) • M (L.get ⟨s, h⟩) else 0
  have hLHS :
      ∑ s : Fin L.length, c' (L.get s) • M (L.get s) = ∑ s ∈ Finset.range L.length, g s := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp [g]
    rw [dite_eq_iff.mpr (Or.inl ⟨s.isLt, rfl⟩)]
  have hRHS : ∑ s : Fin B, (f s).1 • M (f s).2 = ∑ s ∈ Finset.range B, g s := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp [f, g]
    split_ifs with h
    · rfl
    · simp
  rw [hsum_L, hLHS, hRHS]
  refine Finset.sum_subset (Finset.range_mono hL_le_B) fun s _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot
  dsimp [g]
  rw [dite_eq_iff.mpr (Or.inr ⟨hnot, rfl⟩)]

end ExpLBHelpers

/-- **Explicit non-asymptotic `2`-LDC `q`-ary entropy bound**:
there exists an absolute constant `c > 0` such that for any finite field `F`, nonempty `ι`,
finite `ρ`, and `(2, δ)`-locally decodable matrix `M : Matrix ι ρ F` with `0 < δ`,
`(1 - Real.qaryEntropyBase |F| (1 / 4)) * |ρ| ≤ c * |F| * δ⁻¹ * log_{|F|} (|F| * |ι|)`. -/
theorem exists_two_ldc_qaryEntropy_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {F ι ρ : Type*} [Field F] [Fintype F]
        [Fintype ι] [Nonempty ι] [Fintype ρ] [DecidableEq ρ]
        {M : Matrix ι ρ F} {δ : ℝ},
        0 < δ → M.IsLocallyDecodable 2 δ →
        (1 - Real.qaryEntropyBase (Fintype.card F) (1 / 4)) * (Fintype.card ρ : ℝ) ≤
          c * (Fintype.card F : ℝ) * δ⁻¹ *
            Real.logb (Fintype.card F) ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_compression_two_ldc
  refine ⟨c, hc_pos, ?_⟩
  intro F ι ρ _ _ _ _ _ _ M δ hδ hM
  classical
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_nat
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have hn_nat : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hn_nat
  have hqn_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) * (Fintype.card ι : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn_nat
    nlinarith
  have hlogb_nn :
      0 ≤ Real.logb (Fintype.card F) ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) :=
    div_nonneg (Real.log_nonneg hqn_ge1) hlogq_pos.le
  have h1_sub_H_pos : 0 < 1 - Real.qaryEntropyBase (Fintype.card F) (1 / 4) := by
    have hmem0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have hmem1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
    have hne : (1 / 4 : ℝ) ≠ 1 - 1 / (Fintype.card F : ℝ) := by
      have hinv : 1 / (Fintype.card F : ℝ) ≤ 1 / 2 := by
        rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hq2
      linarith
    linarith [Real.qaryEntropyBase_lt_one hq_nat hmem0 hmem1 hne]
  by_cases hk0 : Fintype.card ρ = 0
  · rw [hk0, Nat.cast_zero, mul_zero]
    positivity
  have hk_pos : 1 ≤ Fintype.card ρ := Nat.one_le_iff_ne_zero.mpr hk0
  have hk_real_pos : (0 : ℝ) < (Fintype.card ρ : ℝ) := by exact_mod_cast hk_pos
  let B : ℕ := Nat.floor (c * (Fintype.card F : ℝ) * δ⁻¹)
  let W : Finset (ρ → F) :=
    (Finset.univ : Finset (Fin B → F × ι)).image fun f ↦ ∑ s : Fin B, (f s).1 • M (f s).2
  have hW_card : W.card ≤ (Fintype.card F * Fintype.card ι) ^ B := by
    calc W.card ≤ (Finset.univ : Finset (Fin B → F × ι)).card := Finset.card_image_le
      _ = Fintype.card (Fin B → F × ι) := Finset.card_univ
      _ = (Fintype.card F * Fintype.card ι) ^ B := by
          rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  let r : ℕ := Nat.floor ((1 / 4 : ℝ) * (Fintype.card ρ : ℝ))
  have hcover : (Finset.univ : Finset (ρ → F)) ⊆ W.biUnion (fun y ↦ TauCeti.hammingBall y r) := by
    intro x _
    obtain ⟨J, y, hJ_card, hy_span, hdist⟩ := (hc hδ hM x).2.2
    have hJB : J.card ≤ B := by
      rw [Nat.le_floor_iff (by positivity)]
      exact hJ_card
    obtain ⟨f, rfl⟩ := mem_span_finset_image_eq_sum_fin hJB hy_span
    rw [Finset.mem_biUnion]
    refine ⟨∑ s : Fin B, (f s).1 • M (f s).2, Finset.mem_image_of_mem _ (Finset.mem_univ f), ?_⟩
    rw [TauCeti.mem_hammingBall, Nat.le_floor_iff (by positivity), hammingDist_comm]
    have hmul : (hammingDist x (∑ s : Fin B, (f s).1 • M (f s).2) : ℝ) ≤
        (1 / 4 : ℝ) * (Fintype.card ρ : ℝ) := by linarith
    exact hmul
  have hvol_le :
      (Fintype.card F : ℝ) ^ (Fintype.card ρ) ≤
        ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) ^ B *
          (Fintype.card F : ℝ) ^
            ((Fintype.card ρ : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 4)) := by
    have hcard_univ : (Fintype.card F) ^ (Fintype.card ρ) ≤
        W.card * TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ρ) r := by
      have h1 : (Finset.univ : Finset (ρ → F)).card ≤
          (W.biUnion (fun y ↦ TauCeti.hammingBall y r)).card := Finset.card_le_card hcover
      have h2 : (W.biUnion (fun y ↦ TauCeti.hammingBall y r)).card ≤
          ∑ y ∈ W, (TauCeti.hammingBall y r).card := Finset.card_biUnion_le
      have h3 : ∑ y ∈ W, (TauCeti.hammingBall y r).card =
          W.card * TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ρ) r := by
        simp_rw [TauCeti.card_hammingBall]
        rw [Finset.sum_const, smul_eq_mul]
      have h4 : (Finset.univ : Finset (ρ → F)).card = (Fintype.card F) ^ (Fintype.card ρ) := by
        rw [Finset.card_univ, Fintype.card_fun]
      omega
    have hcard_real : ((Fintype.card F : ℝ) ^ (Fintype.card ρ)) ≤
        (W.card : ℝ) * (TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ρ) r : ℝ) := by
      exact_mod_cast hcard_univ
    have hW_real : (W.card : ℝ) ≤ ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) ^ B := by
      exact_mod_cast hW_card
    have hball_real :
        (TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ρ) r : ℝ) ≤
          (Fintype.card F : ℝ) ^
            ((Fintype.card ρ : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 4)) := by
      refine TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase hq_nat hk_pos ⟨by norm_num, ?_⟩
      have hinv : 1 / (Fintype.card F : ℝ) ≤ 1 / 2 := by
        rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hq2
      linarith
    calc (Fintype.card F : ℝ) ^ (Fintype.card ρ)
        ≤ (W.card : ℝ) * (TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ρ) r : ℝ) :=
          hcard_real
      _ ≤ ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) ^ B *
            (Fintype.card F : ℝ) ^
              ((Fintype.card ρ : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 4)) := by
          gcongr
  have hlog_le :
      (Fintype.card ρ : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (B : ℝ) * Real.log ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) +
          (Fintype.card ρ : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 4) *
            Real.log (Fintype.card F : ℝ) := by
    have hlhs_pos : 0 < (Fintype.card F : ℝ) ^ (Fintype.card ρ) := by positivity
    have hrhs_pos : 0 < ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) ^ B *
        (Fintype.card F : ℝ) ^
          ((Fintype.card ρ : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 4)) := by positivity
    have hlog := Real.log_le_log hlhs_pos hvol_le
    rw [Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow,
      Real.log_rpow hq_pos] at hlog
    linarith
  have hB_le : (B : ℝ) ≤ c * (Fintype.card F : ℝ) * δ⁻¹ := Nat.floor_le (by positivity)
  have hlog_qn_nn : 0 ≤ Real.log ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) :=
    Real.log_nonneg hqn_ge1
  have hlog_final :
      (1 - Real.qaryEntropyBase (Fintype.card F) (1 / 4)) * (Fintype.card ρ : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        c * (Fintype.card F : ℝ) * δ⁻¹ *
          Real.log ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) := by
    have h1 : (B : ℝ) * Real.log ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) ≤
        c * (Fintype.card F : ℝ) * δ⁻¹ * Real.log ((Fintype.card F : ℝ) * (Fintype.card ι : ℝ)) :=
      mul_le_mul_of_nonneg_right hB_le hlog_qn_nn
    linarith
  rw [Real.logb, mul_div_assoc']
  exact (le_div_iff₀ hlogq_pos).mpr hlog_final

/-- **Asymptotic `O_{q, δ}(log n)` dimension bound for linear `2`-LDCs**:
for every finite field `F` and query density `δ > 0`, there exists a constant `C > 0` (depending
only on `F` and `δ`) such that every `(2, δ)`-locally decodable matrix `M : Matrix ι ρ F` with
nonempty row type `ι` satisfies `(Fintype.card ρ : ℝ) ≤ C * Real.log (Fintype.card ι : ℝ)`. -/
theorem exists_two_ldc_dim_le_log
    (F : Type*) [Field F] [Finite F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι ρ : Type*} [Fintype ι] [Nonempty ι] [Fintype ρ] [DecidableEq ρ]
        (M : Matrix ι ρ F),
        M.IsLocallyDecodable 2 δ →
        (Fintype.card ρ : ℝ) ≤ C * Real.log (Fintype.card ι : ℝ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨c, hc_pos, hc⟩ := exists_two_ldc_qaryEntropy_bound
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_nat
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have h1_sub_H_pos : 0 < 1 - Real.qaryEntropyBase (Fintype.card F) (1 / 4) := by
    have hmem0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have hmem1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
    have hne : (1 / 4 : ℝ) ≠ 1 - 1 / (Fintype.card F : ℝ) := by
      have hinv : 1 / (Fintype.card F : ℝ) ≤ 1 / 2 := by
        rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hq2
      linarith
    linarith [Real.qaryEntropyBase_lt_one hq_nat hmem0 hmem1 hne]
  let K : ℝ := c * (Fintype.card F : ℝ) * δ⁻¹ /
    ((1 - Real.qaryEntropyBase (Fintype.card F) (1 / 4)) * Real.log (Fintype.card F : ℝ))
  have hK_pos : 0 < K := by positivity
  let C : ℝ := K * (Real.log (Fintype.card F : ℝ) / Real.log 2 + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro ι ρ _ _ _ _ M hM
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hlogn_nn : 0 ≤ Real.log (Fintype.card ι : ℝ) := Real.log_nonneg hn1
  by_cases hk0 : Fintype.card ρ = 0
  · rw [hk0, Nat.cast_zero]
    positivity
  have hk_pos : 1 ≤ Fintype.card ρ := Nat.one_le_iff_ne_zero.mpr hk0
  have hρ_ne : (Finset.univ : Finset ρ).Nonempty := Finset.card_pos.mp hk_pos
  have hρ_nonempty : Nonempty ρ := ⟨hρ_ne.choose⟩
  have hn2_nat : 2 ≤ Fintype.card ι := hM.le_card hδ
  have hn2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn2_nat
  have hlogn_ge_log2 : Real.log 2 ≤ Real.log (Fintype.card ι : ℝ) :=
    Real.log_le_log (by norm_num) hn2
  have hbound := hc (M := M) hδ hM
  rw [Real.logb, Real.log_mul hq_pos.ne' (by positivity)] at hbound
  have hdiv : (Fintype.card ρ : ℝ) ≤
      K * (Real.log (Fintype.card F : ℝ) + Real.log (Fintype.card ι : ℝ)) := by
    have hmul : (1 - Real.qaryEntropyBase (Fintype.card F) (1 / 4)) * (Fintype.card ρ : ℝ) ≤
        (c * (Fintype.card F : ℝ) * δ⁻¹ / Real.log (Fintype.card F : ℝ)) *
          (Real.log (Fintype.card F : ℝ) + Real.log (Fintype.card ι : ℝ)) := by
      calc (1 - Real.qaryEntropyBase (Fintype.card F) (1 / 4)) * (Fintype.card ρ : ℝ)
          ≤ c * (Fintype.card F : ℝ) * δ⁻¹ *
              ((Real.log (Fintype.card F : ℝ) + Real.log (Fintype.card ι : ℝ)) /
                Real.log (Fintype.card F : ℝ)) := hbound
        _ = (c * (Fintype.card F : ℝ) * δ⁻¹ / Real.log (Fintype.card F : ℝ)) *
              (Real.log (Fintype.card F : ℝ) + Real.log (Fintype.card ι : ℝ)) := by ring
    calc (Fintype.card ρ : ℝ)
        ≤ ((c * (Fintype.card F : ℝ) * δ⁻¹ / Real.log (Fintype.card F : ℝ)) *
            (Real.log (Fintype.card F : ℝ) + Real.log (Fintype.card ι : ℝ))) /
            (1 - Real.qaryEntropyBase (Fintype.card F) (1 / 4)) :=
          (le_div_iff₀ h1_sub_H_pos).mpr (by linarith)
      _ = K * (Real.log (Fintype.card F : ℝ) + Real.log (Fintype.card ι : ℝ)) := by
          dsimp [K]
          field_simp [hlogq_pos.ne', h1_sub_H_pos.ne']
  have hlog_qn_le :
      Real.log (Fintype.card F : ℝ) + Real.log (Fintype.card ι : ℝ) ≤
        (Real.log (Fintype.card F : ℝ) / Real.log 2 + 1) * Real.log (Fintype.card ι : ℝ) := by
    have hq_le : Real.log (Fintype.card F : ℝ) ≤
        (Real.log (Fintype.card F : ℝ) / Real.log 2) * Real.log (Fintype.card ι : ℝ) := by
      calc Real.log (Fintype.card F : ℝ)
          = (Real.log (Fintype.card F : ℝ) / Real.log 2) * Real.log 2 := by
            field_simp [hlog2_pos.ne']
        _ ≤ (Real.log (Fintype.card F : ℝ) / Real.log 2) * Real.log (Fintype.card ι : ℝ) := by
            gcongr
    linarith
  calc (Fintype.card ρ : ℝ)
      ≤ K * (Real.log (Fintype.card F : ℝ) + Real.log (Fintype.card ι : ℝ)) := hdiv
    _ ≤ K * ((Real.log (Fintype.card F : ℝ) / Real.log 2 + 1) * Real.log (Fintype.card ι : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_qn_le hK_pos.le
    _ = C * Real.log (Fintype.card ι : ℝ) := by dsimp [C]; ring

end Matrix

namespace TauCeti
namespace LinearCode

/-- **Linear-code dimension bound for linear `2`-LDCs**:
for every finite field `F` and query density `δ > 0`, there exists `C > 0` such that any linear
code `C_code : LinearCode F ι` with nonempty ambient block coordinate type `ι` admitting a
`(2, δ)`-locally decodable column generator matrix `M : Matrix ι ρ F` satisfies
`(Module.finrank F C_code : ℝ) ≤ C * Real.log (Fintype.card ι : ℝ)`. -/
theorem exists_two_ldc_finrank_le_log
    (F : Type*) [Field F] [Finite F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι ρ : Type*} [Fintype ι] [Nonempty ι] [Fintype ρ] [DecidableEq ρ]
        {C_code : LinearCode F ι} {M : Matrix ι ρ F},
        C_code.IsColumnGeneratorMatrix M →
        M.IsLocallyDecodable 2 δ →
        (Module.finrank F C_code : ℝ) ≤ C * Real.log (Fintype.card ι : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := Matrix.exists_two_ldc_dim_le_log F hδ
  refine ⟨C, hC_pos, fun hgen hldc ↦ ?_⟩
  rw [hgen.finrank_eq_card]
  exact hC _ hldc

/-- Concrete `[Nontrivial]` non-vacuity witness applying `exists_two_ldc_finrank_le_log` to the
`[4, 3]` `(2, 1 / 4)`-locally decodable binary linear code constructed in
`Matrix.exists_same_code_isLocallyDecodable_and_not_isLocallyDecodable`. -/
theorem exists_finrank_le_log_of_witness :
    ∃ (C : ℝ) (C_code : LinearCode (ZMod 2) (Fin 4)) (M : Matrix (Fin 4) (Fin 3) (ZMod 2)),
      0 < C ∧ Nontrivial C_code ∧ C_code.IsColumnGeneratorMatrix M ∧
      M.IsLocallyDecodable 2 (1 / 4) ∧
      (Module.finrank (ZMod 2) C_code : ℝ) ≤ C * Real.log (Fintype.card (Fin 4) : ℝ) := by
  obtain ⟨C_code, M, _, hgen, -, hldc, -⟩ :=
    Matrix.exists_same_code_isLocallyDecodable_and_not_isLocallyDecodable
  obtain ⟨C, hC_pos, hC⟩ := exists_two_ldc_finrank_le_log (ZMod 2) (by norm_num : (0 : ℝ) < 1 / 4)
  have hfin : Module.finrank (ZMod 2) C_code = 3 := by
    rw [hgen.finrank_eq_card, Fintype.card_fin]
  have hnt : Nontrivial C_code := by
    rw [← Module.finrank_pos_iff (R := ZMod 2), hfin]
    omega
  exact ⟨C, C_code, M, hC_pos, hnt, hgen, hldc, hC hgen hldc⟩

end LinearCode
end TauCeti

