/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Maclaurin
public import Papers.arxiv_2403_12919.Defs

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Extremal Weighted Graphs: Restricted Densities, Attainment, and Properties `(A1)` and `(A2)`

Formalizes Section 3 (introduction, Section 3.1, and Section 3.2) of Gao–Jiang–Liu–Sankar,
*Generalized Ramsey–Turán density for cliques*: restricted weighted clique densities
$d_{K_s}(R, S)$, $d_{K_s}(R[S])$, and $d_{K_s}(R - S)$; compactness, weight-$0$ contraction,
minimum-order extremal existence, property `(A1)`, and property `(A2)` with $a + b = t - 1$.

## Main declarations

- Restricted densities: `RamseyTuran.WeightedGraph.cliqueTupleWeight`, `edgeProdOn`,
  `cliqueDensityContaining`, `cliqueDensitySub`, `cliqueDensityAvoid`,
  `cliqueDensitySub_eq_factorial_mul_sum_powersetCard`,
  `cliqueDensity_eq_avoid_add_containing_singleton`, `cliqueDensity_eq_decompose_pair`,
  `cliqueDensitySub_union_eq_sum_choose`, `cliqueDensity_eq_sum_choose_mul_sub_avoid`,
  `cliqueDensitySub_eq_pow_mul_of_vWeight_eq_mul`, `cliqueDensitySub_eq_pow_mul_cliqueDensity`.
- Section 3.1: `RamseyTuran.weightedTuranDensity_pos`, `exists_max_weightedGraph_of_card`,
  `exists_card_sub_one_ge_of_eWeight_eq_zero`, `exists_eWeight_eq_zero_of_card_ge`,
  `IsMinOrderExtremal`, `exists_minOrder_extremal_weightedGraph`, `card_ge_of_extremal`,
  `IsMinOrderExtremal.vWeight_pos`, `IsMinOrderExtremal.eWeight_pos`,
  `satisfiesA1_of_extremal_pos`, `IsMinOrderExtremal.satisfiesA1`.
- Section 3.2: `RamseyTuran.vWeight_pos_of_extremal_satisfiesA1`,
  `exists_hasBlockPartition_of_satisfiesA1`, `IsMinOrderExtremal.exists_hasBlockPartition`.

## Source correspondence

`main.tex`:
- Section 3 intro (lines 930–939): restricted densities and join/scaling identities.
- Lemma `\label{maclaurin}` (lines 943–947): imported from `PaperLib.Analysis.Convex.Maclaurin`
  (`Finset.esymmSum_le_choose_mul_avg_pow_of_pos`, `Finset.esymmSum_eq_choose_mul_avg_pow_iff`,
  `Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_one_le`,
  `Finset.esymmSum_fin2_k1_sharpness_witness`).
- Section 3.1 (lines 951–968), Eq. `\eqref{eq:symm1}`, `\ref{sup1}`: attainment and `(A1)`.
- Section 3.2 (lines 970–1016), `\ref{sup2}`: block-partition property `(A2)` with $a + b = t - 1$.

## Formalization Notes

See `README.md#formalization-notes` (Discrepancy 2) regarding the $k = 1$ equality case of
Lemma `\label{maclaurin}` (`main.tex:943–947`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Restricted Weighted Clique Densities -/

private lemma notMem_of_subset_sdiff_pair {V : Type*} [Fintype V] [DecidableEq V]
    {v₁ v₂ : V} {T : Finset V} (h : T ⊆ univ \ ({v₁, v₂} : Finset V)) : v₁ ∉ T ∧ v₂ ∉ T :=
  ⟨fun hm ↦ (mem_sdiff.mp (h hm)).2 (by simp), fun hm ↦ (mem_sdiff.mp (h hm)).2 (by simp)⟩
private lemma sum_eq_of_pair {V : Type*} [Fintype V] {f g : V → ℝ}
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) (h : ∀ x, x ≠ v₁ → x ≠ v₂ → f x = g x)
    (hp : f v₁ + f v₂ = g v₁ + g v₂) : ∑ x, f x = ∑ x, g x := by
  classical
  have hv₂ : v₂ ∈ univ.erase v₁ := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  rw [← add_sum_erase _ f (mem_univ v₁), ← add_sum_erase _ f hv₂,
    ← add_sum_erase _ g (mem_univ v₁), ← add_sum_erase _ g hv₂,
    sum_congr rfl fun x hx ↦ h x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
  linarith
private lemma eWeight_pos_of_A1 {V : Type*} [Fintype V] {R : WeightedGraph V}
    (hA1 : R.SatisfiesA1) {a b : V} (hab : a ≠ b) : 0 < R.eWeight a b := by
  rcases hA1 a b hab with h | h <;> linarith

namespace WeightedGraph

section RestrictedDensities

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Weight contribution of a vertex tuple $\sigma : \mathrm{Fin}\,s \to V$ to $d_{K_s}(R)$. -/
def cliqueTupleWeight (R : WeightedGraph V) {s : ℕ} (σ : Fin s → V) : ℝ :=
  (∏ i : Fin s, R.vWeight (σ i)) *
    ∏ i : Fin s, ∏ j ∈ univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j)

lemma cliqueTupleWeight_def (R : WeightedGraph V) {s : ℕ} (σ : Fin s → V) :
    R.cliqueTupleWeight σ = (∏ i : Fin s, R.vWeight (σ i)) *
      ∏ i : Fin s, ∏ j ∈ univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j) := rfl
lemma cliqueDensity_eq_sum_cliqueTupleWeight (R : WeightedGraph V) (s : ℕ) :
    R.cliqueDensity s = ∑ σ : Fin s → V, R.cliqueTupleWeight σ := by rw [R.cliqueDensity_def]; rfl
lemma cliqueTupleWeight_nonneg (R : WeightedGraph V) {s : ℕ} (σ : Fin s → V) :
    0 ≤ R.cliqueTupleWeight σ :=
  mul_nonneg (prod_nonneg fun _ _ ↦ R.vWeight_nonneg _)
    (prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ R.eWeight_nonneg _ _)
lemma cliqueTupleWeight_eq_zero_of_not_injective (R : WeightedGraph V) {s : ℕ} {σ : Fin s → V}
    (hni : ¬ Function.Injective σ) : R.cliqueTupleWeight σ = 0 := by
  rw [cliqueTupleWeight_def]; simp only [Function.Injective, not_forall] at hni
  rcases hni with ⟨i, j, hσij, hne⟩
  have hmk : ∀ a b : Fin s, a < b → σ a = σ b →
      (∏ x : Fin s, ∏ y ∈ univ.filter (fun y ↦ x < y), R.eWeight (σ x) (σ y)) = 0 :=
    fun a b hab heq ↦ prod_eq_zero (mem_univ a)
      (prod_eq_zero (mem_filter.mpr ⟨mem_univ b, hab⟩) (by rw [heq, R.eWeight_self]))
  rcases lt_or_gt_of_ne hne with h | h <;> simp [hmk _ _ h (by simp [hσij])]

/-- Product of edge weights over all unordered pairs of distinct vertices in $A \subseteq V$. -/
def edgeProdOn [DecidableEq V] (R : WeightedGraph V) (A : Finset V) : ℝ :=
  ∏ e ∈ A.offDiag.image (fun p ↦ s(p.1, p.2)), Sym2.lift ⟨R.eWeight, R.eWeight_symm⟩ e

lemma edgeProdOn_def [DecidableEq V] (R : WeightedGraph V) (A : Finset V) :
    R.edgeProdOn A = ∏ e ∈ A.offDiag.image (fun p ↦ s(p.1, p.2)),
      Sym2.lift ⟨R.eWeight, R.eWeight_symm⟩ e := rfl
lemma edgeProdOn_nonneg [DecidableEq V] (R : WeightedGraph V) (A : Finset V) :
    0 ≤ R.edgeProdOn A := prod_nonneg fun e _ ↦ by
  induction e using Sym2.ind with | _ u v => exact R.eWeight_nonneg u v
lemma edgeProdOn_pos [DecidableEq V] (R : WeightedGraph V) (A : Finset V)
    (hpos : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 0 < R.eWeight u v) : 0 < R.edgeProdOn A :=
  prod_pos fun e he ↦ by
    rcases mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    rw [mem_offDiag] at huv; exact hpos u huv.1 v huv.2.1 huv.2.2
@[simp] lemma edgeProdOn_empty [DecidableEq V] (R : WeightedGraph V) : R.edgeProdOn ∅ = 1 := by
  simp [edgeProdOn_def]
@[simp] lemma edgeProdOn_singleton [DecidableEq V] (R : WeightedGraph V) (v : V) :
    R.edgeProdOn {v} = 1 := by simp [edgeProdOn_def]

/-- Multiplicative decomposition of `edgeProdOn` across a disjoint union $A \cup B$. -/
theorem edgeProdOn_union [DecidableEq V] (R : WeightedGraph V) {A B : Finset V}
    (hdisj : Disjoint A B) :
    R.edgeProdOn (A ∪ B) =
      R.edgeProdOn A * R.edgeProdOn B * ∏ u ∈ A, ∏ v ∈ B, R.eWeight u v := by
  simp only [edgeProdOn_def]
  set f : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  set E₁ := A.offDiag.image f; set E₂ := B.offDiag.image f; set E₃ := (A ×ˢ B).image f
  have hmem : ∀ {X : Finset V} {e : Sym2 V}, e ∈ X.offDiag.image f → ∀ v ∈ e, v ∈ X := by
    rintro X e he v hv; rcases mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩; rw [mem_offDiag] at hab
    exact (Sym2.mem_iff.mp hv).elim (· ▸ hab.1) (· ▸ hab.2.1)
  have hunion : (A ∪ B).offDiag.image f = (E₁ ∪ E₂) ∪ E₃ := by
    ext e; simp only [E₁, E₂, E₃, mem_union, mem_image, mem_offDiag, mem_product, Prod.exists, f]
    constructor
    · rintro ⟨a, b, ⟨ha | ha, hb | hb, hab⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩)
      · exact Or.inr ⟨a, b, ⟨ha, hb⟩, rfl⟩
      · exact Or.inr ⟨b, a, ⟨hb, ha⟩, Sym2.eq_swap⟩
      · exact Or.inl (Or.inr ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩)
    · rintro ((⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ | ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩) | ⟨a, b, ⟨ha, hb⟩, rfl⟩)
      exacts [⟨a, b, ⟨Or.inl ha, Or.inl hb, hab⟩, rfl⟩, ⟨a, b, ⟨Or.inr ha, Or.inr hb, hab⟩, rfl⟩,
        ⟨a, b, ⟨Or.inl ha, Or.inr hb, fun h ↦ disjoint_left.mp hdisj ha (h ▸ hb)⟩, rfl⟩]
  have hd12 : Disjoint E₁ E₂ := disjoint_left.mpr fun e h1 h2 ↦ by
    rcases mem_image.mp h1 with ⟨⟨a, b⟩, hab, rfl⟩
    exact disjoint_left.mp hdisj (mem_offDiag.mp hab).1 (hmem h2 a (Sym2.mem_mk_left a b))
  have hd123 : Disjoint (E₁ ∪ E₂) E₃ := disjoint_left.mpr fun e h12 h3 ↦ by
    rcases mem_image.mp h3 with ⟨⟨x, y⟩, hxy, rfl⟩; rw [mem_product] at hxy
    exact (mem_union.mp h12).elim
      (fun h1 ↦ disjoint_left.mp hdisj (hmem h1 y (Sym2.mem_mk_right x y)) hxy.2)
      (fun h2 ↦ disjoint_left.mp hdisj hxy.1 (hmem h2 x (Sym2.mem_mk_left x y)))
  rw [hunion, prod_union hd123, prod_union hd12]; congr 1
  rw [prod_image fun ⟨a, b⟩ hab ⟨c, d⟩ hcd heq ↦ by
      rw [mem_coe, mem_product] at hab hcd
      exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
        (fun ⟨h1, _⟩ ↦ (disjoint_left.mp hdisj hab.1 (h1 ▸ hcd.2)).elim), prod_product]; rfl

lemma edgeProdOn_insert [DecidableEq V] (R : WeightedGraph V) {v : V} {A : Finset V} (hv : v ∉ A) :
    R.edgeProdOn (insert v A) = R.edgeProdOn A * ∏ u ∈ A, R.eWeight v u := by
  rw [← singleton_union, R.edgeProdOn_union (disjoint_singleton_left.mpr hv),
    R.edgeProdOn_singleton, one_mul, prod_singleton]
lemma edgeProdOn_eq_prod_of_inj [DecidableEq V] (R : WeightedGraph V) {s : ℕ} {σ : Fin s → V}
    (hinj : Function.Injective σ) :
    R.edgeProdOn (univ.image σ) =
      ∏ i : Fin s, ∏ j ∈ univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j) := by
  rw [edgeProdOn_def, prod_sigma' univ (fun i : Fin s ↦ univ.filter (fun j ↦ i < j))
    (fun i j ↦ R.eWeight (σ i) (σ j))]; symm
  refine prod_bij (fun q _ ↦ s(σ q.1, σ q.2))
    (fun q hq ↦ mem_image.mpr ⟨(σ q.1, σ q.2), mem_offDiag.mpr ⟨mem_image_of_mem σ (mem_univ _),
      mem_image_of_mem σ (mem_univ _),
      hinj.ne (ne_of_lt (mem_filter.mp (mem_sigma.mp hq).2).2)⟩, rfl⟩)
    (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ (Sym2.eq_iff.mp heq).elim
      (fun ⟨ha, hb⟩ ↦ Sigma.ext (hinj ha) (heq_of_eq (hinj hb)))
      (fun ⟨ha, hb⟩ ↦ (lt_asymm (mem_filter.mp (mem_sigma.mp h₁).2).2
        ((hinj hb).symm ▸ (hinj ha).symm ▸ (mem_filter.mp (mem_sigma.mp h₂).2).2)).elim))
    (fun e he ↦ by
      rcases mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩; rw [mem_offDiag] at huv
      rcases mem_image.mp huv.1 with ⟨i, _, rfl⟩; rcases mem_image.mp huv.2.1 with ⟨j, _, rfl⟩
      rcases lt_or_gt_of_ne (fun h ↦ huv.2.2 (congrArg σ h)) with h | h
      · exact ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩, rfl⟩
      · exact ⟨⟨j, i⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩, Sym2.eq_swap⟩)
    (fun _ _ ↦ rfl)

/-- For any injective tuple $\sigma$, `cliqueTupleWeight` depends only on $\mathrm{im}(\sigma)$. -/
theorem cliqueTupleWeight_eq_of_injective [DecidableEq V] (R : WeightedGraph V) {s : ℕ}
    {σ : Fin s → V} (hinj : Function.Injective σ) :
    R.cliqueTupleWeight σ = (∏ v ∈ univ.image σ, R.vWeight v) * R.edgeProdOn (univ.image σ) := by
  rw [cliqueTupleWeight_def, R.edgeProdOn_eq_prod_of_inj hinj,
    prod_image (fun _ _ _ _ h ↦ hinj h)]

/-- The density $d_{K_s}(R, S)$ of copies of $K_s$ in $R$ whose image contains $S$. -/
def cliqueDensityContaining [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : Fin s → V ↦ ∀ v ∈ S, ∃ i : Fin s, σ i = v), R.cliqueTupleWeight σ
lemma cliqueDensityContaining_def [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) :
    R.cliqueDensityContaining s S =
      ∑ σ ∈ univ.filter (fun σ : Fin s → V ↦ ∀ v ∈ S, ∃ i : Fin s, σ i = v),
        R.cliqueTupleWeight σ := rfl
/-- The density $d_{K_s}(R[S])$ of copies of $K_s$ in $R$ supported inside $S$. -/
def cliqueDensitySub [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : Fin s → V ↦ ∀ i : Fin s, σ i ∈ S), R.cliqueTupleWeight σ
lemma cliqueDensitySub_def [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) :
    R.cliqueDensitySub s S =
      ∑ σ ∈ univ.filter (fun σ : Fin s → V ↦ ∀ i : Fin s, σ i ∈ S), R.cliqueTupleWeight σ := rfl
/-- The density $d_{K_s}(R - S)$ of copies of $K_s$ in $R$ avoiding $S$. -/
def cliqueDensityAvoid [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) : ℝ :=
  R.cliqueDensitySub s (univ \ S)
lemma cliqueDensityAvoid_def [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) :
    R.cliqueDensityAvoid s S = R.cliqueDensitySub s (univ \ S) := rfl

lemma cliqueDensityContaining_nonneg [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) :
    0 ≤ R.cliqueDensityContaining s S := sum_nonneg fun _ _ ↦ R.cliqueTupleWeight_nonneg _
lemma cliqueDensitySub_nonneg [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) :
    0 ≤ R.cliqueDensitySub s S := sum_nonneg fun _ _ ↦ R.cliqueTupleWeight_nonneg _
lemma cliqueDensityAvoid_nonneg [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (S : Finset V) :
    0 ≤ R.cliqueDensityAvoid s S := R.cliqueDensitySub_nonneg s _
@[simp] lemma cliqueDensitySub_zero [DecidableEq V] (R : WeightedGraph V) (S : Finset V) :
    R.cliqueDensitySub 0 S = 1 := by simp [cliqueDensitySub_def, cliqueTupleWeight_def]
@[simp] lemma cliqueDensityAvoid_zero [DecidableEq V] (R : WeightedGraph V) (S : Finset V) :
    R.cliqueDensityAvoid 0 S = 1 := R.cliqueDensitySub_zero _
@[simp] lemma cliqueDensitySub_univ [DecidableEq V] (R : WeightedGraph V) (s : ℕ) :
    R.cliqueDensitySub s univ = R.cliqueDensity s := by
  rw [cliqueDensitySub_def, R.cliqueDensity_eq_sum_cliqueTupleWeight]; simp
@[simp] lemma cliqueDensitySub_one [DecidableEq V] (R : WeightedGraph V) (S : Finset V) :
    R.cliqueDensitySub 1 S = ∑ v ∈ S, R.vWeight v := by
  rw [cliqueDensitySub_def]
  exact sum_bij (fun σ _ ↦ σ 0) (fun σ hσ ↦ (mem_filter.mp hσ).2 0)
    (fun _ _ _ _ h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
    (fun v hv ↦ ⟨fun _ ↦ v, mem_filter.mpr ⟨mem_univ _, fun _ ↦ hv⟩, rfl⟩)
    (fun _ _ ↦ by simp [cliqueTupleWeight_def, filter_singleton])

private lemma card_inj_with_image_eq [DecidableEq V] (s : ℕ) (A : Finset V) (hA : A.card = s) :
    (univ.filter (fun σ : Fin s → V ↦ Function.Injective σ ∧ univ.image σ = A)).card =
      s.factorial := by
  have hbij : (univ.filter (fun σ : Fin s → V ↦ Function.Injective σ ∧ univ.image σ = A)).card =
      Fintype.card (Fin s ↪ A) := by
    rw [← card_univ]
    refine card_bij
      (fun σ hσ ↦ ⟨fun i ↦ ⟨σ i, (mem_filter.mp hσ).2.2 ▸ mem_image_of_mem σ (mem_univ i)⟩,
        fun _ _ h ↦ (mem_filter.mp hσ).2.1 (congrArg Subtype.val h)⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ funext fun i ↦ congrArg Subtype.val (DFunLike.congr_fun h i))
      (fun e _ ↦ ⟨Subtype.val ∘ e, mem_filter.mpr
        ⟨mem_univ _, Subtype.val_injective.comp e.injective, eq_of_subset_of_card_le
          (fun v hv ↦ by rcases mem_image.mp hv with ⟨i, _, rfl⟩; exact (e i).property)
          (by rw [card_image_of_injective _ (Subtype.val_injective.comp e.injective), card_univ,
            Fintype.card_fin, hA])⟩, by ext i; rfl⟩)
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, hA, Fintype.card_fin,
    Nat.descFactorial_self]
private lemma sum_cliqueTupleWeight_filter_image [DecidableEq V] (R : WeightedGraph V) (s : ℕ)
    (P : Finset V → Prop) [DecidablePred P] :
    ∑ σ ∈ univ.filter (fun σ : Fin s → V ↦ P (univ.image σ)), R.cliqueTupleWeight σ =
      (s.factorial : ℝ) * ∑ A ∈ (univ.powersetCard s).filter P,
        (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A := by
  set T := univ.filter (fun σ : Fin s → V ↦ Function.Injective σ ∧ P (univ.image σ))
  rw [show ∑ σ ∈ univ.filter (fun σ : Fin s → V ↦ P (univ.image σ)), R.cliqueTupleWeight σ =
      ∑ σ ∈ T, R.cliqueTupleWeight σ from
      (sum_subset (fun σ hσ ↦ by rw [mem_filter] at hσ ⊢; exact ⟨hσ.1, hσ.2.2⟩) fun σ hσ hnot ↦ by
        rw [mem_filter] at hσ hnot
        exact R.cliqueTupleWeight_eq_zero_of_not_injective fun h ↦ hnot ⟨mem_univ _, h, hσ.2⟩).symm,
    ← sum_fiberwise_of_maps_to (g := fun σ ↦ univ.image σ) (t := (univ.powersetCard s).filter P)
      (fun σ hσ ↦ by
        rw [mem_filter] at hσ ⊢
        exact ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rw [card_image_of_injective _ hσ.2.1, card_univ, Fintype.card_fin]⟩, hσ.2.2⟩), mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [show T.filter (fun σ ↦ univ.image σ = A) =
        univ.filter (fun σ : Fin s → V ↦ Function.Injective σ ∧ univ.image σ = A) by
      ext σ; simp only [T, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ (mem_filter.mp hA).2⟩, h.2⟩⟩,
    sum_congr rfl fun σ hσ ↦ by
      have ⟨hi, hm⟩ := (mem_filter.mp hσ).2; rw [R.cliqueTupleWeight_eq_of_injective hi, hm],
    sum_const, card_inj_with_image_eq s A (mem_powersetCard.mp (mem_filter.mp hA).1).2,
    nsmul_eq_mul]

/-- Unordered $s$-subset formula for $d_{K_s}(R[S])$. -/
theorem cliqueDensitySub_eq_factorial_mul_sum_powersetCard [DecidableEq V]
    (R : WeightedGraph V) (s : ℕ) (S : Finset V) :
    R.cliqueDensitySub s S =
      (s.factorial : ℝ) * ∑ A ∈ S.powersetCard s, (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A := by
  rw [cliqueDensitySub_def,
    show univ.filter (fun σ : Fin s → V ↦ ∀ i : Fin s, σ i ∈ S) =
      univ.filter (fun σ : Fin s → V ↦ univ.image σ ⊆ S) by ext σ; simp [image_subset_iff],
    R.sum_cliqueTupleWeight_filter_image s (fun A ↦ A ⊆ S)]
  congr 1; refine sum_congr ?_ fun _ _ ↦ rfl; ext A; simp [mem_powersetCard, and_comm]

/-- Unordered $s$-subset formula for $d_{K_s}(R)$. -/
theorem cliqueDensity_eq_factorial_mul_sum_powersetCard [DecidableEq V]
    (R : WeightedGraph V) (s : ℕ) :
    R.cliqueDensity s = (s.factorial : ℝ) *
      ∑ A ∈ (univ : Finset V).powersetCard s, (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A := by
  rw [← R.cliqueDensitySub_univ s, R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard]

/-- Unordered $s$-subset formula for $d_{K_s}(R, S)$. -/
theorem cliqueDensityContaining_eq_factorial_mul_sum_powersetCard [DecidableEq V]
    (R : WeightedGraph V) (s : ℕ) (S : Finset V) :
    R.cliqueDensityContaining s S =
      (s.factorial : ℝ) * ∑ A ∈ ((univ : Finset V).powersetCard s).filter (S ⊆ ·),
        (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A := by
  rw [cliqueDensityContaining_def,
    show univ.filter (fun σ : Fin s → V ↦ ∀ v ∈ S, ∃ i : Fin s, σ i = v) =
      univ.filter (fun σ : Fin s → V ↦ S ⊆ univ.image σ) by ext σ; simp [subset_iff],
    R.sum_cliqueTupleWeight_filter_image s (fun A ↦ S ⊆ A)]

/-- Exact product formula for $d_{K_s}(R, S)$ when $|S| = s$. -/
theorem cliqueDensityContaining_eq_factorial_mul_of_card_eq [DecidableEq V]
    (R : WeightedGraph V) {s : ℕ} {S : Finset V} (hS : S.card = s) :
    R.cliqueDensityContaining s S =
      (s.factorial : ℝ) * (∏ v ∈ S, R.vWeight v) * R.edgeProdOn S := by
  rw [R.cliqueDensityContaining_eq_factorial_mul_sum_powersetCard,
    show ((univ : Finset V).powersetCard s).filter (S ⊆ ·) = {S} by
      ext A; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hc, hs⟩ ↦ (eq_of_subset_of_card_le hs (by omega)).symm,
        fun h ↦ by subst h; exact ⟨hS, Subset.rfl⟩⟩, sum_singleton, mul_assoc]

/-- Inclusion-exclusion decomposition relative to vertices $v_1, v_2$. -/
theorem cliqueDensity_eq_decompose_pair [DecidableEq V] (R : WeightedGraph V) (s : ℕ)
    (v₁ v₂ : V) :
    R.cliqueDensity s = R.cliqueDensityAvoid s {v₁, v₂} +
      (R.cliqueDensityAvoid s {v₂} - R.cliqueDensityAvoid s {v₁, v₂}) +
      (R.cliqueDensityAvoid s {v₁} - R.cliqueDensityAvoid s {v₁, v₂}) +
      R.cliqueDensityContaining s {v₁, v₂} := by
  simp only [R.cliqueDensity_eq_factorial_mul_sum_powersetCard, cliqueDensityAvoid_def,
    R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard,
    R.cliqueDensityContaining_eq_factorial_mul_sum_powersetCard]
  set U := (univ : Finset V).powersetCard s
  have h1 : ∀ v : V, (univ \ ({v} : Finset V)).powersetCard s = U.filter (fun A ↦ v ∉ A) :=
    fun v ↦ by ext A; simp [U, mem_powersetCard, subset_sdiff, and_comm]
  rw [h1 v₁, h1 v₂,
    show (univ \ ({v₁, v₂} : Finset V)).powersetCard s = U.filter (fun A ↦ v₁ ∉ A ∧ v₂ ∉ A) by
      ext A; simp [U, mem_powersetCard, subset_sdiff, disjoint_insert_right, and_comm],
    show U.filter ({v₁, v₂} ⊆ ·) = U.filter (fun A ↦ v₁ ∈ A ∧ v₂ ∈ A) by
      ext A; simp [U, insert_subset_iff]]
  simp only [sum_filter, ← mul_sub, ← mul_add]; congr 1
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun A _ ↦ by by_cases h1 : v₁ ∈ A <;> by_cases h2 : v₂ ∈ A <;> simp [h1, h2]

/-- Inclusion-exclusion decomposition: $d_{K_s}(R) = d_{K_s}(R - v) + d_{K_s}(R, v)$. -/
theorem cliqueDensity_eq_avoid_add_containing_singleton [DecidableEq V]
    (R : WeightedGraph V) (s : ℕ) (v : V) :
    R.cliqueDensity s = R.cliqueDensityAvoid s {v} + R.cliqueDensityContaining s {v} := by
  have h := R.cliqueDensity_eq_decompose_pair s v v; rw [pair_eq_singleton] at h; linarith

private def singleVertexCoeff [DecidableEq V] (R : WeightedGraph V) (s : ℕ) (v₁ v₂ : V) : ℝ :=
  if s = 0 then 0
  else (s.factorial : ℝ) * ∑ T ∈ (univ \ ({v₁, v₂} : Finset V)).powersetCard (s - 1),
    (∏ u ∈ T, R.vWeight u) * R.edgeProdOn T * (∏ u ∈ T, R.eWeight v₁ u)
private lemma avoid_sub_avoid_pair_eq_mul_coeff [DecidableEq V] (R : WeightedGraph V) (s : ℕ)
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    R.cliqueDensityAvoid s {v₂} - R.cliqueDensityAvoid s {v₁, v₂} =
      R.vWeight v₁ * R.singleVertexCoeff s v₁ v₂ := by
  cases s with | zero => simp [singleVertexCoeff] | succ k =>
    simp only [cliqueDensityAvoid_def, R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard,
      ← mul_sub, singleVertexCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set U := (univ \ ({v₂} : Finset V)).powersetCard (k + 1)
    rw [show (univ \ ({v₁, v₂} : Finset V)).powersetCard (k + 1) = U.filter (fun A ↦ v₁ ∉ A) by
        ext A; simp [U, mem_powersetCard, subset_sdiff, disjoint_insert_right, and_comm, and_assoc],
      show ∑ A ∈ U, (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A -
          ∑ A ∈ U.filter (fun A ↦ v₁ ∉ A), (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A =
          ∑ A ∈ U.filter (fun A ↦ v₁ ∈ A), (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A by
        linarith [sum_filter_add_sum_filter_not U (fun A ↦ v₁ ∈ A)
          (fun A ↦ (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A)],
      ← mul_assoc, mul_comm (R.vWeight v₁), mul_assoc]; congr 1; rw [mul_sum]; symm
    refine sum_bij (fun T _ ↦ insert v₁ T) (fun T hT ↦ ?_) (fun T₁ h₁ T₂ h₂ heq ↦ ?_)
      (fun A hA ↦ ?_) (fun T hT ↦ ?_)
    · obtain ⟨hv₁T, hv₂T⟩ := notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _,
          (mem_insert.mp hx).elim (fun h ↦ by simp [h, hne])
            (fun hxT ↦ by simp [show x ≠ v₂ from fun h ↦ hv₂T (h ▸ hxT)])⟩,
        by rw [card_insert_of_notMem hv₁T, (mem_powersetCard.mp hT).2]⟩, mem_insert_self _ _⟩
    · simpa [erase_insert (notMem_of_subset_sdiff_pair (mem_powersetCard.mp h₁).1).1,
        erase_insert (notMem_of_subset_sdiff_pair (mem_powersetCard.mp h₂).1).1] using
        congrArg (fun S ↦ S.erase v₁) heq
    · rw [mem_filter, mem_powersetCard] at hA
      exact ⟨A.erase v₁, mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, by
        have ⟨hx1, hxA⟩ := mem_erase.mp hx
        simp [hx1, show x ≠ v₂ by simpa using (mem_sdiff.mp (hA.1.1 hxA)).2]⟩,
        by rw [card_erase_of_mem hA.2, hA.1.2]; omega⟩, insert_erase hA.2⟩
    · have hv₁T := (notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1).1
      rw [prod_insert hv₁T, R.edgeProdOn_insert hv₁T]; ring
private lemma cliqueDensity_eq_pair_decomp_coeff [DecidableEq V] (R : WeightedGraph V) (s : ℕ)
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    R.cliqueDensity s = R.cliqueDensityAvoid s {v₁, v₂} +
      R.vWeight v₁ * R.singleVertexCoeff s v₁ v₂ +
      R.vWeight v₂ * R.singleVertexCoeff s v₂ v₁ + R.cliqueDensityContaining s {v₁, v₂} := by
  have h := R.cliqueDensity_eq_decompose_pair s v₁ v₂
  rw [R.avoid_sub_avoid_pair_eq_mul_coeff s hne,
    show R.cliqueDensityAvoid s {v₁} - R.cliqueDensityAvoid s {v₁, v₂} =
      R.cliqueDensityAvoid s {v₁} - R.cliqueDensityAvoid s {v₂, v₁} by rw [pair_comm],
    R.avoid_sub_avoid_pair_eq_mul_coeff s hne.symm] at h; exact h
private lemma edgeProdOn_congr [DecidableEq V] {M R : WeightedGraph V} {T : Finset V}
    (he : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → M.eWeight x y = R.eWeight x y) :
    M.edgeProdOn T = R.edgeProdOn T :=
  prod_congr rfl fun e h ↦ by
    rcases mem_image.mp h with ⟨⟨x, y⟩, hxy, rfl⟩; rw [mem_offDiag] at hxy
    exact he x hxy.1 y hxy.2.1 hxy.2.2
private lemma cliqueDensityAvoid_pair_congr [DecidableEq V] {M R : WeightedGraph V} {s : ℕ}
    {v₁ v₂ : V} (hv : ∀ x, x ≠ v₁ → x ≠ v₂ → M.vWeight x = R.vWeight x)
    (he : ∀ x y, x ≠ v₁ → x ≠ v₂ → y ≠ v₁ → y ≠ v₂ → x ≠ y → M.eWeight x y = R.eWeight x y) :
    M.cliqueDensityAvoid s {v₁, v₂} = R.cliqueDensityAvoid s {v₁, v₂} := by
  simp only [cliqueDensityAvoid_def, cliqueDensitySub_eq_factorial_mul_sum_powersetCard]; congr 1
  refine sum_congr rfl fun T hT ↦ ?_
  obtain ⟨h1, h2⟩ := notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1
  rw [prod_congr rfl fun x hx ↦ hv x (fun h ↦ h1 (h ▸ hx)) (fun h ↦ h2 (h ▸ hx)),
    edgeProdOn_congr fun x hx y hy hxy ↦ he x y (fun h ↦ h1 (h ▸ hx)) (fun h ↦ h2 (h ▸ hx))
      (fun h ↦ h1 (h ▸ hy)) (fun h ↦ h2 (h ▸ hy)) hxy]
private lemma singleVertexCoeff_congr [DecidableEq V] {M R : WeightedGraph V} {s : ℕ}
    {v₁ v₂ a c : V} (hpair : ({a, c} : Finset V) = {v₁, v₂})
    (hv : ∀ x, x ≠ v₁ → x ≠ v₂ → M.vWeight x = R.vWeight x)
    (he : ∀ x y, x ≠ v₁ → x ≠ v₂ → y ≠ v₁ → y ≠ v₂ → x ≠ y → M.eWeight x y = R.eWeight x y)
    (ha : ∀ x, x ≠ v₁ → x ≠ v₂ → M.eWeight a x = R.eWeight v₁ x) :
    M.singleVertexCoeff s a c = R.singleVertexCoeff s v₁ v₂ := by
  cases s with | zero => simp [singleVertexCoeff] | succ k =>
    simp only [singleVertexCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hpair]; congr 1
    refine sum_congr rfl fun T hT ↦ ?_
    obtain ⟨h1, h2⟩ := notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1
    rw [prod_congr rfl fun x hx ↦ hv x (fun h ↦ h1 (h ▸ hx)) (fun h ↦ h2 (h ▸ hx)),
      edgeProdOn_congr fun x hx y hy hxy ↦ he x y (fun h ↦ h1 (h ▸ hx)) (fun h ↦ h2 (h ▸ hx))
        (fun h ↦ h1 (h ▸ hy)) (fun h ↦ h2 (h ▸ hy)) hxy,
      prod_congr rfl fun x hx ↦ ha x (fun h ↦ h1 (h ▸ hx)) (fun h ↦ h2 (h ▸ hx))]

/-- **Complete-join binomial expansion on disjoint subsets**: if $S$ and $T$ are disjoint and every
cross-edge between $S$ and $T$ has weight $1$, then
$d_{K_s}(R[S \cup T]) = \sum_{m=0}^s \binom{s}{m} d_{K_m}(R[S]) d_{K_{s-m}}(R[T])$. -/
theorem cliqueDensitySub_union_eq_sum_choose [DecidableEq V] (R : WeightedGraph V) (s : ℕ)
    {S T : Finset V} (hdisj : Disjoint S T) (hedge : ∀ u ∈ S, ∀ v ∈ T, R.eWeight u v = 1) :
    R.cliqueDensitySub s (S ∪ T) = ∑ m ∈ range (s + 1),
      (Nat.choose s m : ℝ) * R.cliqueDensitySub m S * R.cliqueDensitySub (s - m) T := by
  rw [R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard,
    ← sum_fiberwise_of_maps_to (g := fun C ↦ (C ∩ S).card) (t := range (s + 1)) (fun C hC ↦
      mem_range.mpr (Nat.lt_succ_iff.mpr
        ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hC).2))), mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard m S,
    R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard (s - m) T,
    show (s.factorial : ℝ) = (Nat.choose s m : ℝ) * (m.factorial : ℝ) * ((s - m).factorial : ℝ) by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hm_le).symm]
  have hinter : ∀ {A B : Finset V}, A ⊆ S → B ⊆ T → (A ∪ B) ∩ S = A ∧ (A ∪ B) ∩ T = B := fun hA hB ↦
    ⟨by rw [union_inter_distrib_right, inter_eq_left.mpr hA,
          disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hB), union_empty],
     by rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hA),
          inter_eq_left.mpr hB, empty_union]⟩
  have hprod_sum : (∑ A ∈ S.powersetCard m, (∏ v ∈ A, R.vWeight v) * R.edgeProdOn A) *
      (∑ B ∈ T.powersetCard (s - m), (∏ v ∈ B, R.vWeight v) * R.edgeProdOn B) =
      ∑ C ∈ ((S ∪ T).powersetCard s).filter (fun C ↦ (C ∩ S).card = m),
        (∏ v ∈ C, R.vWeight v) * R.edgeProdOn C := by
    rw [sum_mul_sum, ← sum_product']
    refine sum_bij (fun p _ ↦ p.1 ∪ p.2) (fun ⟨A, B⟩ hp ↦ ?_)
      (fun ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq ↦ ?_) (fun C hC ↦ ?_) (fun ⟨A, B⟩ hp ↦ ?_)
    · rw [mem_product, mem_powersetCard, mem_powersetCard] at hp
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset_union hp.1.1 hp.2.1,
        by rw [card_union_of_disjoint (hdisj.mono hp.1.1 hp.2.1), hp.1.2, hp.2.2]; omega⟩,
        by rw [(hinter hp.1.1 hp.2.1).1, hp.1.2]⟩
    · rw [mem_product, mem_powersetCard, mem_powersetCard] at h₁ h₂
      have ⟨a1, b1⟩ := hinter h₁.1.1 h₁.2.1; have ⟨a2, b2⟩ := hinter h₂.1.1 h₂.2.1
      exact Prod.ext (by rw [← a1, heq, a2]) (by rw [← b1, heq, b2])
    · rw [mem_filter, mem_powersetCard] at hC
      have hpart : (C ∩ S) ∪ (C ∩ T) = C := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr hC.1.1]
      have hcs : (C ∩ S).card + (C ∩ T).card = s := by
        rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right), hpart,
          hC.1.2]
      exact ⟨(C ∩ S, C ∩ T), mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hC.2⟩,
        mem_powersetCard.mpr ⟨inter_subset_right, by dsimp only; have := hC.2; omega⟩⟩, hpart⟩
    · rw [mem_product, mem_powersetCard, mem_powersetCard] at hp
      have hdAB := hdisj.mono hp.1.1 hp.2.1
      rw [prod_union hdAB, R.edgeProdOn_union hdAB, prod_eq_one fun u hu ↦
        prod_eq_one fun v hv ↦ hedge u (hp.1.1 hu) v (hp.2.1 hv), mul_one]; ring
  rw [← hprod_sum]; ring

/-- **Complete-join binomial expansion across a cut $S \sqcup (V \setminus S)$**. -/
theorem cliqueDensity_eq_sum_choose_mul_sub_avoid [DecidableEq V] (R : WeightedGraph V) (s : ℕ)
    (S : Finset V) (hedge : ∀ u ∈ S, ∀ v ∈ univ \ S, R.eWeight u v = 1) :
    R.cliqueDensity s = ∑ m ∈ range (s + 1),
      (Nat.choose s m : ℝ) * R.cliqueDensitySub m S * R.cliqueDensityAvoid (s - m) S := by
  have hu : S ∪ (univ \ S) = univ := union_sdiff_of_subset (subset_univ S)
  rw [← R.cliqueDensitySub_univ s, ← hu,
    R.cliqueDensitySub_union_eq_sum_choose s disjoint_sdiff hedge]; rfl

/-- Scaling identity on the same vertex carrier. -/
theorem cliqueDensitySub_eq_pow_mul_of_vWeight_eq_mul [DecidableEq V]
    {R R₀ : WeightedGraph V} {S : Finset V} {α : ℝ}
    (hv : ∀ v ∈ S, R.vWeight v = α * R₀.vWeight v)
    (he : ∀ u ∈ S, ∀ v ∈ S, R.eWeight u v = R₀.eWeight u v) (m : ℕ) :
    R.cliqueDensitySub m S = α ^ m * R₀.cliqueDensitySub m S := by
  rw [cliqueDensitySub_def, cliqueDensitySub_def, mul_sum]
  refine sum_congr rfl fun σ hσ ↦ ?_
  have hmem := (mem_filter.mp hσ).2; simp only [cliqueTupleWeight_def]
  rw [prod_congr rfl (fun i _ ↦ hv (σ i) (hmem i)), prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦
      he (σ i) (hmem i) (σ j) (hmem j), mul_assoc]

/-- Scaling identity across a bijection $e : W \simeq S$. -/
theorem cliqueDensitySub_eq_pow_mul_cliqueDensity [DecidableEq V]
    (R : WeightedGraph V) {S : Finset V} (R₀ : WeightedGraph W) (e : W ≃ S) {α : ℝ}
    (hv : ∀ w : W, R.vWeight (e w).val = α * R₀.vWeight w)
    (he : ∀ u v : W, R.eWeight (e u).val (e v).val = R₀.eWeight u v) (m : ℕ) :
    R.cliqueDensitySub m S = α ^ m * R₀.cliqueDensity m := by
  rw [cliqueDensitySub_def, R₀.cliqueDensity_eq_sum_cliqueTupleWeight, mul_sum]; symm
  refine sum_bij (fun τ _ i ↦ (e (τ i)).val)
    (fun τ _ ↦ mem_filter.mpr ⟨mem_univ _, fun i ↦ (e (τ i)).property⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ e.injective (Subtype.ext (congrFun h i)))
    (fun σ hσ ↦ ⟨fun i ↦ e.symm ⟨σ i, (mem_filter.mp hσ).2 i⟩, mem_univ _,
      funext fun i ↦ by simp⟩) (fun τ _ ↦ ?_)
  simp only [cliqueTupleWeight_def]
  rw [prod_congr rfl (fun i _ ↦ hv (τ i)), prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ he (τ i) (τ j), mul_assoc]

end RestrictedDensities
end WeightedGraph

/-! ### 2. Compactness, Weight-0 Contraction, Attainment, and Proof of `(A1)` -/

section Section31

private lemma sum_inv_card {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k) (hc : Fintype.card V = k) :
    ∑ _ : V, (1 / (k : ℝ)) = 1 := by
  simp only [sum_const, card_univ, hc, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- For $1 \le s$ and $s + 2 \le t$, $\pi_s(\mathcal{K}_t) > 0$. -/
theorem weightedTuranDensity_pos {s t : ℕ} (hs : 1 ≤ s) (hst : s + 2 ≤ t) :
    0 < weightedTuranDensity s t := by
  let R₀ : WeightedGraph (Fin s) :=
    { vWeight := fun _ ↦ 1 / (s : ℝ), eWeight := fun u v ↦ if u = v then 0 else 1 / 2
      vWeight_nonneg := fun _ ↦ by positivity, sum_vWeight := sum_inv_card hs (Fintype.card_fin s)
      eWeight_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
      eWeight_le_one := fun _ _ ↦ by split_ifs <;> norm_num
      eWeight_symm := fun u v ↦ by by_cases h : u = v <;> simp [h, Ne.symm]
      eWeight_self := fun _ ↦ by simp }
  have hfree : R₀.IsWeightedCliqueFree t := fun S₁ S₂ hwc ↦ by
    have hS₁ : S₁.card ≤ s := by simpa using card_le_univ S₁
    have hS₂ : S₂.card ≤ 1 := card_le_one.mpr fun u hu v hv ↦ by
      by_contra huv; have hgt := (hwc.2.2.2.2.2 hu hv huv).2; simp [R₀, huv] at hgt
    have := hwc.2.2.2.1; omega
  have hpos : 0 < R₀.cliqueDensity s := by
    rw [R₀.cliqueDensity_eq_factorial_mul_sum_powersetCard s,
      show (univ : Finset (Fin s)).powersetCard s = {univ} by
        ext A; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
        exact ⟨fun h ↦ eq_univ_of_card A (by simpa using h), fun h ↦ h ▸ by simp⟩, sum_singleton]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos s))
      (mul_pos (prod_pos fun _ _ ↦ by dsimp only [R₀]; positivity)
        (R₀.edgeProdOn_pos univ fun u _ v _ huv ↦ by simp [R₀, huv]))
  exact lt_of_lt_of_le hpos (cliqueDensity_le_weightedTuranDensity R₀ hfree)

private noncomputable def halfVal : Fin 3 → ℝ | 0 => 0 | 1 => 1 / 2 | 2 => 1
private lemma halfVal_nonneg (k : Fin 3) : 0 ≤ halfVal k := by fin_cases k <;> norm_num [halfVal]
private lemma halfVal_le_one (k : Fin 3) : halfVal k ≤ 1 := by fin_cases k <;> norm_num [halfVal]
private lemma halfVal_pos_iff (k : Fin 3) : 0 < halfVal k ↔ k ≠ 0 := by
  fin_cases k <;> simp [halfVal]
private lemma half_lt_halfVal_iff (k : Fin 3) : (1 / 2 : ℝ) < halfVal k ↔ k = 2 := by
  fin_cases k <;> norm_num [halfVal]
private def IsAdmissiblePattern (n t : ℕ) (p : Fin n → Fin n → Fin 3) : Prop :=
  (∀ u v, p u v = p v u) ∧ (∀ v, p v v = 0) ∧
    ∀ S₁ S₂ : Finset (Fin n),
      S₂ ⊆ S₁ → 1 ≤ S₁.card → 1 ≤ S₂.card → S₁.card + S₂.card = t →
      (∀ u ∈ S₁, ∀ v ∈ S₁, u ≠ v → p u v ≠ 0) →
      (∀ u ∈ S₂, ∀ v ∈ S₂, u ≠ v → p u v = 2) → False
private lemma isCompact_probSimplex (n : ℕ) :
    IsCompact {w : Fin n → ℝ | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1} :=
  (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ((show IsClosed {w : Fin n → ℝ | ∀ v, 0 ≤ w v} by
        rw [show {w : Fin n → ℝ | ∀ v, 0 ≤ w v} = ⋂ v, {w : Fin n → ℝ | 0 ≤ w v} by ext; simp]
        exact isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq (continuous_finsetSum univ fun v _ ↦ continuous_apply v) continuous_const))
    fun w hw v _ ↦ ⟨hw.1 v, (single_le_sum (fun u _ ↦ hw.1 u) (mem_univ v)).trans_eq hw.2⟩

/-- Compactness and attainment for fixed vertex count $n \ge 1$ and $t \ge 3$. (No weighted graph
is $\mathcal{K}_2$-free since $(\{v\}, \{v\})$ is always a weighted $2$-clique.) -/
theorem exists_max_weightedGraph_of_card (n s t : ℕ) (hn : 1 ≤ n) (ht : 3 ≤ t) :
    ∃ R : WeightedGraph (Fin n), R.IsWeightedCliqueFree t ∧
      ∀ R' : WeightedGraph (Fin n), R'.IsWeightedCliqueFree t →
        R'.cliqueDensity s ≤ R.cliqueDensity s := by
  classical
  let Δ : Set (Fin n → ℝ) := {w : Fin n → ℝ | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1}
  have hΔ_ne : Δ.Nonempty := ⟨fun _ ↦ 1 / (n : ℝ), fun _ ↦ by positivity,
    sum_inv_card hn (Fintype.card_fin n)⟩
  let densFn (p : Fin n → Fin n → Fin 3) (w : Fin n → ℝ) : ℝ :=
    ∑ σ : Fin s → Fin n, (∏ i : Fin s, w (σ i)) *
      ∏ i : Fin s, ∏ j ∈ univ.filter (fun j ↦ i < j), halfVal (p (σ i) (σ j))
  have hmax_each : ∀ p, ∃ w ∈ Δ, ∀ w' ∈ Δ, densFn p w' ≤ densFn p w := fun p ↦ by
    have hcont : Continuous (densFn p) := continuous_finsetSum univ fun σ _ ↦
      (continuous_finsetProd univ fun i _ ↦ continuous_apply (σ i)).mul continuous_const
    obtain ⟨w, hw, hmax⟩ := (isCompact_probSimplex n).exists_isMaxOn hΔ_ne hcont.continuousOn
    exact ⟨w, hw, fun w' hw' ↦ hmax hw'⟩
  choose wOpt hwOpt_mem hwOpt_max using hmax_each
  let P := univ.filter (fun p : Fin n → Fin n → Fin 3 ↦ IsAdmissiblePattern n t p)
  have hP_ne : P.Nonempty := ⟨fun _ _ ↦ 0, mem_filter.mpr ⟨mem_univ _, fun _ _ ↦ rfl, fun _ ↦ rfl,
    fun S₁ S₂ hsub _ _ hsum hcl₁ _ ↦ by
      have := card_le_card hsub
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < S₁.card)
      exact hcl₁ u hu v hv huv rfl⟩⟩
  obtain ⟨p₀, hp₀P, hp₀_max⟩ := exists_max_image P (fun p ↦ densFn p (wOpt p)) hP_ne
  have hp₀_adm := (mem_filter.mp hp₀P).2
  let R₀ : WeightedGraph (Fin n) :=
    { vWeight := wOpt p₀, eWeight := fun u v ↦ halfVal (p₀ u v)
      vWeight_nonneg := (hwOpt_mem p₀).1, sum_vWeight := (hwOpt_mem p₀).2
      eWeight_nonneg := fun _ _ ↦ halfVal_nonneg _, eWeight_le_one := fun _ _ ↦ halfVal_le_one _
      eWeight_symm := fun u v ↦ by rw [hp₀_adm.1 u v]
      eWeight_self := fun v ↦ by rw [hp₀_adm.2.1 v]; rfl }
  refine ⟨R₀, fun S₁ S₂ hwc ↦ hp₀_adm.2.2 S₁ S₂ hwc.1 hwc.2.1 hwc.2.2.1 hwc.2.2.2.1
      (fun u hu v hv huv ↦ (halfVal_pos_iff _).mp (hwc.2.2.2.2.1 hu hv huv).2)
      (fun u hu v hv huv ↦ (half_lt_halfVal_iff _).mp (hwc.2.2.2.2.2 hu hv huv).2),
    fun R' hfree' ↦ ?_⟩
  let p' : Fin n → Fin n → Fin 3 := fun u v ↦
    if R'.eWeight u v = 0 then 0 else if R'.eWeight u v ≤ 1 / 2 then 1 else 2
  have hp'_val : ∀ u v, halfVal (p' u v) = (R'.roundHalf).eWeight u v := fun u v ↦ by
    rw [R'.roundHalf_eWeight]; dsimp only [p']; split_ifs <;> rfl
  have hp'_adm : IsAdmissiblePattern n t p' :=
    ⟨fun u v ↦ by simp [p', R'.eWeight_symm u v], fun v ↦ by simp [p', R'.eWeight_self v],
      fun S₁ S₂ hsub h1 h2 hsum hcl1 hcl2 ↦ (R'.isWeightedCliqueFree_round_half t).mpr hfree' S₁ S₂
        ⟨hsub, h1, h2, hsum,
          fun u hu v hv huv ↦ ⟨huv, hp'_val u v ▸ (halfVal_pos_iff _).mpr (hcl1 u hu v hv huv)⟩,
          fun u hu v hv huv ↦
            ⟨huv, hp'_val u v ▸ (half_lt_halfVal_iff _).mpr (hcl2 u hu v hv huv)⟩⟩⟩
  calc R'.cliqueDensity s ≤ (R'.roundHalf).cliqueDensity s := R'.cliqueDensity_le_roundHalf s
    _ = densFn p' R'.vWeight := by
      rw [(R'.roundHalf).cliqueDensity_def]
      exact sum_congr rfl fun σ _ ↦ by simp only [WeightedGraph.roundHalf_vWeight, hp'_val]
    _ ≤ densFn p' (wOpt p') := hwOpt_max p' R'.vWeight ⟨R'.vWeight_nonneg, R'.sum_vWeight⟩
    _ ≤ densFn p₀ (wOpt p₀) := hp₀_max p' (mem_filter.mpr ⟨mem_univ _, hp'_adm⟩)
    _ = R₀.cliqueDensity s := (R₀.cliqueDensity_def s).symm

/-- Delete a weight-$0$ vertex $v_0$ without changing $\mathcal{K}_t$-freeness or $d_{K_s}$. -/
private def deleteZeroVertex {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (v₀ : V) (hv₀ : R.vWeight v₀ = 0) :
    WeightedGraph {v : V // v ≠ v₀} where
  vWeight x := R.vWeight x.val
  eWeight x y := R.eWeight x.val y.val
  vWeight_nonneg x := R.vWeight_nonneg x.val
  sum_vWeight := by
    rw [show ∑ x : {v : V // v ≠ v₀}, R.vWeight x.val = ∑ v ∈ univ.erase v₀, R.vWeight v from
      sum_bij (fun x _ ↦ x.val) (fun x _ ↦ mem_erase.mpr ⟨x.property, mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (mem_erase.mp hv).1⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]
    have hsum := R.sum_vWeight; rwa [← add_sum_erase _ _ (mem_univ v₀), hv₀, zero_add] at hsum
  eWeight_nonneg _ _ := R.eWeight_nonneg _ _; eWeight_le_one _ _ := R.eWeight_le_one _ _
  eWeight_symm _ _ := R.eWeight_symm _ _; eWeight_self _ := R.eWeight_self _
private lemma deleteZeroVertex_isWeightedCliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (v₀ : V) (hv₀ : R.vWeight v₀ = 0) {t : ℕ}
    (hfree : R.IsWeightedCliqueFree t) : (deleteZeroVertex R v₀ hv₀).IsWeightedCliqueFree t := by
  intro S₁ S₂ hwc
  let emb : {v : V // v ≠ v₀} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hcl : ∀ {α : ℝ} {S : Finset {v : V // v ≠ v₀}},
      ((deleteZeroVertex R v₀ hv₀).thresholdGraph α).IsClique (S : Set {v : V // v ≠ v₀}) →
      (R.thresholdGraph α).IsClique ((S.map emb : Finset V) : Set V) := fun hS u hu v hv huv ↦ by
    rcases mem_map.mp (mem_coe.mp hu) with ⟨a, ha, rfl⟩
    rcases mem_map.mp (mem_coe.mp hv) with ⟨b, hb, rfl⟩
    exact ⟨huv, (hS ha hb fun h ↦ huv (congrArg Subtype.val h)).2⟩
  exact hfree (S₁.map emb) (S₂.map emb) ⟨map_subset_map.mpr hwc.1, by simpa using hwc.2.1,
    by simpa using hwc.2.2.1, by simpa using hwc.2.2.2.1, hcl hwc.2.2.2.2.1, hcl hwc.2.2.2.2.2⟩
private lemma deleteZeroVertex_cliqueDensity {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (v₀ : V) (hv₀ : R.vWeight v₀ = 0) (s : ℕ) :
    (deleteZeroVertex R v₀ hv₀).cliqueDensity s = R.cliqueDensity s := by
  rw [(deleteZeroVertex R v₀ hv₀).cliqueDensity_eq_sum_cliqueTupleWeight,
    R.cliqueDensity_eq_sum_cliqueTupleWeight,
    show ∑ σ : Fin s → V, R.cliqueTupleWeight σ =
      ∑ σ ∈ univ.filter (fun σ : Fin s → V ↦ ∀ i, σ i ≠ v₀), R.cliqueTupleWeight σ from
      (sum_subset (filter_subset _ _) fun σ _ hnot ↦ by
        rw [mem_filter] at hnot; push Not at hnot; obtain ⟨i, hi⟩ := hnot (mem_univ _)
        rw [WeightedGraph.cliqueTupleWeight_def,
          prod_eq_zero (mem_univ i) (by rw [hi, hv₀]), zero_mul]).symm]
  exact sum_bij (fun τ _ i ↦ (τ i).val) (fun τ _ ↦ mem_filter.mpr ⟨mem_univ _, fun i ↦ (τ i).2⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))
    (fun σ hσ ↦ ⟨fun i ↦ ⟨σ i, (mem_filter.mp hσ).2 i⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
private lemma exists_deleteZeroVertex_fin {n s t : ℕ} (M : WeightedGraph (Fin n)) (u : Fin n)
    (hfree : M.IsWeightedCliqueFree t) (hu : M.vWeight u = 0) :
    ∃ R' : WeightedGraph (Fin (n - 1)), R'.IsWeightedCliqueFree t ∧
      R'.cliqueDensity s = M.cliqueDensity s := by
  let D := deleteZeroVertex M u hu
  let e := Fintype.equivFinOfCardEq (show Fintype.card {v : Fin n // v ≠ u} = n - 1 by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])
  exact ⟨D.reindex e, (D.isWeightedCliqueFree_reindex e t).mpr
    (deleteZeroVertex_isWeightedCliqueFree M u hu hfree),
    by rw [D.cliqueDensity_reindex, deleteZeroVertex_cliqueDensity]⟩

/-- Transfer all vertex weight of $v_2$ onto $v_1$ on the same vertex carrier. -/
private def transferWeight {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (v₁ v₂ : V) (hne : v₁ ≠ v₂) : WeightedGraph V := { R with
  vWeight := fun x ↦ if x = v₁ then R.vWeight v₁ + R.vWeight v₂
    else if x = v₂ then 0 else R.vWeight x
  vWeight_nonneg := fun x ↦ by
    split_ifs <;> first | exact add_nonneg (R.vWeight_nonneg _) (R.vWeight_nonneg _)
                        | exact le_rfl | exact R.vWeight_nonneg x
  sum_vWeight := (sum_eq_of_pair (g := R.vWeight) hne
    (fun _ h1 h2 ↦ by simp [h1, h2]) (by simp [hne.symm])).trans R.sum_vWeight }
private lemma cliqueDensity_transferWeight {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {v₁ v₂ : V} (hne : v₁ ≠ v₂) (s : ℕ) :
    (transferWeight R v₁ v₂ hne).cliqueDensity s =
      R.cliqueDensityAvoid s {v₁, v₂} +
        (R.vWeight v₁ + R.vWeight v₂) * R.singleVertexCoeff s v₁ v₂ := by
  set M := transferWeight R v₁ v₂ hne
  have hv₂0 : M.vWeight v₂ = 0 := by simp [M, transferWeight, hne.symm]
  have hv : ∀ x, x ≠ v₁ → x ≠ v₂ → M.vWeight x = R.vWeight x := fun _ h1 h2 ↦ by
    simp [M, transferWeight, h1, h2]
  have hcont0 : M.cliqueDensityContaining s {v₁, v₂} = 0 := by
    rw [M.cliqueDensityContaining_eq_factorial_mul_sum_powersetCard,
      sum_eq_zero fun A hA ↦ by
        rw [prod_eq_zero ((mem_filter.mp hA).2 (by simp)) hv₂0, zero_mul], mul_zero]
  rw [M.cliqueDensity_eq_pair_decomp_coeff s hne,
    WeightedGraph.cliqueDensityAvoid_pair_congr hv (fun _ _ _ _ _ _ _ ↦ rfl),
    WeightedGraph.singleVertexCoeff_congr rfl hv (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl),
    hv₂0, hcont0, show M.vWeight v₁ = R.vWeight v₁ + R.vWeight v₂ by simp [M, transferWeight]]; ring

/-- Weight-$0$ edge contraction: if a $\mathcal{K}_t$-free weighted graph $R$ on
$\mathrm{Fin}\,(n+1)$ has distinct vertices $v_1 \neq v_2$ with $w(v_1, v_2) = 0$, then there
exists a $\mathcal{K}_t$-free weighted graph $R'$ on $\mathrm{Fin}\,n$ with
$d_{K_s}(R) \le d_{K_s}(R')$. -/
theorem exists_card_sub_one_ge_of_eWeight_eq_zero {n s t : ℕ}
    (R : WeightedGraph (Fin (n + 1))) (hfree : R.IsWeightedCliqueFree t)
    {v₁ v₂ : Fin (n + 1)} (hne : v₁ ≠ v₂) (h0 : R.eWeight v₁ v₂ = 0) :
    ∃ R' : WeightedGraph (Fin n), R'.IsWeightedCliqueFree t ∧
      R.cliqueDensity s ≤ R'.cliqueDensity s := by
  have hcont0 : R.cliqueDensityContaining s {v₁, v₂} = 0 := by
    rw [R.cliqueDensityContaining_eq_factorial_mul_sum_powersetCard, sum_eq_zero fun A hA ↦ by
        have hsub : ({v₁, v₂} : Finset (Fin (n + 1))) ⊆ A := (mem_filter.mp hA).2
        rw [show R.edgeProdOn A = 0 from prod_eq_zero (i := s(v₁, v₂))
          (mem_image.mpr ⟨(v₁, v₂), mem_offDiag.mpr ⟨hsub (by simp), hsub (by simp), hne⟩, rfl⟩)
          h0, mul_zero], mul_zero]
  have hdecomp := R.cliqueDensity_eq_pair_decomp_coeff s hne; rw [hcont0, add_zero] at hdecomp
  let M₁ := transferWeight R v₁ v₂ hne; let M₂ := transferWeight R v₂ v₁ hne.symm
  have hd₁ := cliqueDensity_transferWeight R hne s
  have hd₂ := cliqueDensity_transferWeight R hne.symm s
  rw [pair_comm, add_comm (R.vWeight v₂)] at hd₂
  have hfin : ∀ (M : WeightedGraph (Fin (n + 1))) (u : Fin (n + 1)), M.IsWeightedCliqueFree t →
      M.vWeight u = 0 → R.cliqueDensity s ≤ M.cliqueDensity s →
      ∃ R' : WeightedGraph (Fin n), R'.IsWeightedCliqueFree t ∧
        R.cliqueDensity s ≤ R'.cliqueDensity s := fun M u hf hu hle ↦
    let ⟨R', hfr, hd⟩ := exists_deleteZeroVertex_fin (s := s) M u hf hu; ⟨R', hfr, hd ▸ hle⟩
  have hz₁ : M₁.vWeight v₂ = 0 := by simp [M₁, transferWeight, hne.symm]
  have hz₂ : M₂.vWeight v₁ = 0 := by simp [M₂, transferWeight, hne]
  by_cases hsum0 : R.vWeight v₁ + R.vWeight v₂ = 0
  · have h1 : R.vWeight v₁ = 0 := by linarith [R.vWeight_nonneg v₁, R.vWeight_nonneg v₂]
    have h2 : R.vWeight v₂ = 0 := by linarith [R.vWeight_nonneg v₁, R.vWeight_nonneg v₂]
    exact hfin M₁ v₂ hfree hz₁ (by rw [hd₁, hdecomp, h1, h2]; simp)
  · have hpos : 0 < R.vWeight v₁ + R.vWeight v₂ :=
      lt_of_le_of_ne (add_nonneg (R.vWeight_nonneg _) (R.vWeight_nonneg _)) (Ne.symm hsum0)
    have havg : R.vWeight v₁ * M₁.cliqueDensity s + R.vWeight v₂ * M₂.cliqueDensity s =
        (R.vWeight v₁ + R.vWeight v₂) * R.cliqueDensity s := by rw [hd₁, hd₂, hdecomp]; ring
    by_cases hle : M₂.cliqueDensity s ≤ M₁.cliqueDensity s
    · exact hfin M₁ v₂ hfree hz₁ (le_of_mul_le_mul_left
        (by linarith only [havg, mul_le_mul_of_nonneg_left hle (R.vWeight_nonneg v₂)]) hpos)
    · have hle' := mul_le_mul_of_nonneg_left (le_of_not_ge hle) (R.vWeight_nonneg v₁)
      exact hfin M₂ v₁ hfree hz₂ (le_of_mul_le_mul_left (by linarith only [havg, hle']) hpos)

/-- Every $\mathcal{K}_t$-free weighted graph ($t \ge 2$) on at least $t - 1$ vertices must
contain an edge of weight $0$. -/
theorem exists_eWeight_eq_zero_of_card_ge {V : Type*} [Fintype V] (R : WeightedGraph V)
    {t : ℕ} (ht : 2 ≤ t) (hfree : R.IsWeightedCliqueFree t) (hcard : t - 1 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ R.eWeight u v = 0 := by
  by_contra hall; push Not at hall
  obtain ⟨v₀⟩ := R.nonempty_of_weightedGraph
  have hlt := (R.isWeightedCliqueFree_iff_card_add_card_lt ht).mp hfree univ {v₀} (subset_univ _)
    (by simp)
    (fun u _ v _ huv ↦ ⟨huv, lt_of_le_of_ne (R.eWeight_nonneg u v) (Ne.symm (hall u v huv))⟩)
    (by simp)
  rw [card_univ, card_singleton] at hlt; omega

private lemma exists_card_le_t_sub_two_ge {s t : ℕ} (ht : 3 ≤ t) :
    ∀ (k : ℕ) (R : WeightedGraph (Fin (t - 2 + k))), R.IsWeightedCliqueFree t →
      ∃ R' : WeightedGraph (Fin (t - 2)), R'.IsWeightedCliqueFree t ∧
        R.cliqueDensity s ≤ R'.cliqueDensity s
  | 0, R, hfree => ⟨R, hfree, le_rfl⟩
  | k + 1, R, hfree => by
    obtain ⟨v₁, v₂, hne, h0⟩ := exists_eWeight_eq_zero_of_card_ge R (by omega) hfree
      (by rw [Fintype.card_fin]; omega)
    let e := finCongr (show t - 2 + (k + 1) = (t - 2 + k) + 1 by omega)
    obtain ⟨R₁, hfree₁, hle₁⟩ := exists_card_sub_one_ge_of_eWeight_eq_zero (s := s)
      (R.reindex e) ((R.isWeightedCliqueFree_reindex e t).mpr hfree) (e.injective.ne hne)
      (by rw [WeightedGraph.reindex_eWeight, e.symm_apply_apply, e.symm_apply_apply]; exact h0)
    rw [R.cliqueDensity_reindex] at hle₁
    obtain ⟨R', hfree', hle'⟩ := exists_card_le_t_sub_two_ge ht k R₁ hfree₁
    exact ⟨R', hfree', hle₁.trans hle'⟩

/-- A weighted graph $R$ on $\mathrm{Fin}\,b$ is a minimum-order extremal $\mathcal{K}_t$-free
weighted graph for $K_s$ if it is $\mathcal{K}_t$-free, attains $d_{K_s}(R) = \pi_s(\mathcal{K}_t)$,
and no $\mathcal{K}_t$-free weighted graph on fewer than $b$ vertices attains
$\pi_s(\mathcal{K}_t)$. -/
def IsMinOrderExtremal {b : ℕ} (R : WeightedGraph (Fin b)) (s t : ℕ) : Prop :=
  R.IsWeightedCliqueFree t ∧ R.cliqueDensity s = weightedTuranDensity s t ∧
  ∀ (m : ℕ) (R' : WeightedGraph (Fin m)),
    R'.IsWeightedCliqueFree t → R'.cliqueDensity s = weightedTuranDensity s t → b ≤ m
lemma isMinOrderExtremal_iff {b : ℕ} (R : WeightedGraph (Fin b)) (s t : ℕ) :
    IsMinOrderExtremal R s t ↔
      R.IsWeightedCliqueFree t ∧ R.cliqueDensity s = weightedTuranDensity s t ∧
      ∀ (m : ℕ) (R' : WeightedGraph (Fin m)),
        R'.IsWeightedCliqueFree t → R'.cliqueDensity s = weightedTuranDensity s t → b ≤ m := Iff.rfl

/-- Attainment of $\pi_s(\mathcal{K}_t)$ and existence of a minimum-order extremal
$\mathcal{K}_t$-free weighted graph on $1 \le b \le t - 2$ vertices (for $t \ge 3$). -/
theorem exists_minOrder_extremal_weightedGraph (s t : ℕ) (ht : 3 ≤ t) :
    ∃ (b : ℕ) (R : WeightedGraph (Fin b)),
      1 ≤ b ∧ b ≤ t - 2 ∧ IsMinOrderExtremal R s t := by
  classical
  let best (m : ℕ) (hm : m ∈ Icc 1 (t - 2)) :=
    exists_max_weightedGraph_of_card m s t (mem_Icc.mp hm).1 ht
  let val (m : ℕ) : ℝ := if hm : m ∈ Icc 1 (t - 2) then (best m hm).choose.cliqueDensity s else 0
  obtain ⟨m₀, hm₀, hm₀_max⟩ := exists_max_image (Icc 1 (t - 2)) val (nonempty_Icc.mpr (by omega))
  let R₀ := (best m₀ hm₀).choose; have hR₀_spec := (best m₀ hm₀).choose_spec
  have hR₀_ext : R₀.cliqueDensity s = weightedTuranDensity s t := by
    refine le_antisymm (cliqueDensity_le_weightedTuranDensity R₀ hR₀_spec.1) ?_
    rw [weightedTuranDensity_def]
    refine csSup_le ⟨R₀.cliqueDensity s, m₀, R₀, hR₀_spec.1, rfl⟩ ?_
    rintro d ⟨n, R, hfree, rfl⟩
    have hn_pos : 1 ≤ n := let ⟨v⟩ := R.nonempty_of_weightedGraph; Fin.pos v
    have hle_Icc : ∀ {m : ℕ} (hm : m ∈ Icc 1 (t - 2)) (Q : WeightedGraph (Fin m)),
        Q.IsWeightedCliqueFree t → Q.cliqueDensity s ≤ R₀.cliqueDensity s := fun hm Q hQ ↦ by
      have h2 := hm₀_max _ hm; simp only [val, hm, hm₀, ↓reduceDIte] at h2
      exact ((best _ hm).choose_spec.2 Q hQ).trans h2
    by_cases hle : n ≤ t - 2
    · exact hle_Icc (mem_Icc.mpr ⟨hn_pos, hle⟩) R hfree
    · obtain ⟨R', hfree', hle'⟩ := exists_card_le_t_sub_two_ge (s := s) ht (n - (t - 2))
        (R.reindex (finCongr (by omega))) ((R.isWeightedCliqueFree_reindex _ t).mpr hfree)
      rw [R.cliqueDensity_reindex] at hle'
      exact hle'.trans (hle_Icc (mem_Icc.mpr ⟨by omega, le_rfl⟩) R' hfree')
  have hex : ∃ b : ℕ, ∃ R : WeightedGraph (Fin b),
      R.IsWeightedCliqueFree t ∧ R.cliqueDensity s = weightedTuranDensity s t :=
    ⟨m₀, R₀, hR₀_spec.1, hR₀_ext⟩
  obtain ⟨R, hfree, hext⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, R, let ⟨v⟩ := R.nonempty_of_weightedGraph; Fin.pos v,
    (Nat.find_min' hex ⟨R₀, hR₀_spec.1, hR₀_ext⟩).trans (mem_Icc.mp hm₀).2, hfree, hext,
    fun _ R' hf he ↦ Nat.find_min' hex ⟨R', hf, he⟩⟩

/-- Any extremal $\mathcal{K}_t$-free weighted graph for $K_s$ ($1 \le s$, $s + 2 \le t$) has at
least $s$ vertices. -/
theorem card_ge_of_extremal {V : Type*} [Fintype V] {R : WeightedGraph V} {s t : ℕ}
    (hs : 1 ≤ s) (hst : s + 2 ≤ t) (hext : R.cliqueDensity s = weightedTuranDensity s t) :
    s ≤ Fintype.card V := by
  by_contra hlt; push Not at hlt
  linarith [R.cliqueDensity_eq_zero_of_card_lt hlt, weightedTuranDensity_pos hs hst]
lemma IsMinOrderExtremal.card_ge {b s t : ℕ} {R : WeightedGraph (Fin b)}
    (hmin : IsMinOrderExtremal R s t) (hs : 1 ≤ s) (hst : s + 2 ≤ t) : s ≤ b := by
  simpa using card_ge_of_extremal hs hst hmin.2.1

/-- Every vertex of a minimum-order extremal weighted graph has strictly positive weight. -/
theorem IsMinOrderExtremal.vWeight_pos {b s t : ℕ} {R : WeightedGraph (Fin b)}
    (hmin : IsMinOrderExtremal R s t) (v : Fin b) : 0 < R.vWeight v := by
  by_contra hle; push Not at hle
  obtain ⟨R', hfr, hd⟩ :=
    exists_deleteZeroVertex_fin (s := s) R v hmin.1 (le_antisymm hle (R.vWeight_nonneg v))
  have hge := hmin.2.2 (b - 1) R' hfr (hd.trans hmin.2.1); have := Fin.pos v; omega

/-- Every off-diagonal edge of a minimum-order extremal weighted graph has strictly positive
weight. -/
theorem IsMinOrderExtremal.eWeight_pos {b s t : ℕ} {R : WeightedGraph (Fin b)}
    (hmin : IsMinOrderExtremal R s t) {u v : Fin b} (huv : u ≠ v) : 0 < R.eWeight u v := by
  by_contra hle; push Not at hle
  have h0 : R.eWeight u v = 0 := le_antisymm hle (R.eWeight_nonneg u v)
  have hb2 : 2 ≤ b := by
    have := u.isLt; have := v.isLt; by_contra hlt; exact huv (Fin.ext (by omega))
  let e := finCongr (show b = (b - 1) + 1 by omega)
  obtain ⟨R', hfree', hle'⟩ := exists_card_sub_one_ge_of_eWeight_eq_zero (s := s)
    (R.reindex e) ((R.isWeightedCliqueFree_reindex e t).mpr hmin.1) (e.injective.ne huv)
    (by rw [WeightedGraph.reindex_eWeight, e.symm_apply_apply, e.symm_apply_apply]; exact h0)
  rw [R.cliqueDensity_reindex] at hle'
  have hge := hmin.2.2 (b - 1) R' hfree'
    (le_antisymm (cliqueDensity_le_weightedTuranDensity R' hfree') (hmin.2.1.symm.trans_le hle'))
  omega

/-- Property `(A1)` for extremal weighted graphs with strictly positive vertex and off-diagonal
edge weights ($2 \le s \le |V|$). -/
theorem satisfiesA1_of_extremal_pos {V : Type*} [Fintype V] {R : WeightedGraph V} {s t : ℕ}
    (hs : 2 ≤ s) (hcard : s ≤ Fintype.card V)
    (hfree : R.IsWeightedCliqueFree t) (hext : R.cliqueDensity s = weightedTuranDensity s t)
    (hvpos : ∀ v, 0 < R.vWeight v) (hepos : ∀ u v, u ≠ v → 0 < R.eWeight u v) :
    R.SatisfiesA1 := by
  classical
  intro u v huv; by_contra hnot; push Not at hnot
  have hlt_uv : R.eWeight u v < (R.roundHalf).eWeight u v := by
    rw [R.roundHalf_eWeight]; have := hepos u v huv; have := R.eWeight_le_one u v
    split_ifs with h0 hhalf
    exacts [by linarith, lt_of_le_of_ne hhalf hnot.1, lt_of_le_of_ne ‹_› hnot.2]
  have hple : ∀ E' : Finset (Sym2 V), ∏ e ∈ E', Sym2.lift ⟨R.eWeight, R.eWeight_symm⟩ e ≤
      ∏ e ∈ E', Sym2.lift ⟨R.roundHalf.eWeight, R.roundHalf.eWeight_symm⟩ e := fun E' ↦
    prod_le_prod₀
      (fun e _ ↦ by induction e using Sym2.ind with | _ a b => exact R.eWeight_nonneg a b)
      (fun e _ ↦ by induction e using Sym2.ind with | _ a b => exact R.eWeight_le_roundHalf a b)
  have hdens_lt : R.cliqueDensity s < (R.roundHalf).cliqueDensity s := by
    rw [R.cliqueDensity_eq_factorial_mul_sum_powersetCard s,
      (R.roundHalf).cliqueDensity_eq_factorial_mul_sum_powersetCard s]
    refine mul_lt_mul_of_pos_left (sum_lt_sum (fun A _ ↦ mul_le_mul_of_nonneg_left (hple _)
      (prod_nonneg fun _ _ ↦ R.vWeight_nonneg _)) ?_) (Nat.cast_pos.mpr (Nat.factorial_pos s))
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq
      (show s - 2 ≤ (univ \ ({u, v} : Finset V)).card by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair huv]; omega)
    obtain ⟨huT, hvT⟩ := notMem_of_subset_sdiff_pair hTsub
    let A : Finset V := insert u (insert v T)
    refine ⟨A, mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_insert_of_notMem (by simp [huv, huT]), card_insert_of_notMem hvT, hTcard]; omega⟩,
      mul_lt_mul_of_pos_left ?_ (prod_pos fun x _ ↦ hvpos x)⟩
    simp only [WeightedGraph.edgeProdOn_def]; set E := A.offDiag.image (fun p ↦ s(p.1, p.2))
    have huvE : s(u, v) ∈ E :=
      mem_image.mpr ⟨(u, v), mem_offDiag.mpr ⟨by simp [A], by simp [A], huv⟩, rfl⟩
    rw [← mul_prod_erase E _ huvE, ← mul_prod_erase E _ huvE]
    exact (mul_lt_mul_of_pos_right hlt_uv (prod_pos fun e he ↦ by
        rcases mem_image.mp (mem_of_mem_erase he) with ⟨⟨a, b⟩, hab, rfl⟩
        exact hepos a b (mem_offDiag.mp hab).2.2)).trans_le
      (mul_le_mul_of_nonneg_left (hple _) ((hepos u v huv).trans hlt_uv).le)
  linarith [cliqueDensity_le_weightedTuranDensity (s := s) R.roundHalf
    ((R.isWeightedCliqueFree_round_half t).mpr hfree)]

/-- **Property `(A1)`**: for $2 \le s$ and $s + 2 \le t$, every minimum-order extremal
$\mathcal{K}_t$-free weighted graph has all off-diagonal edge weights in $\{1/2, 1\}$. -/
theorem IsMinOrderExtremal.satisfiesA1 {b s t : ℕ} {R : WeightedGraph (Fin b)}
    (hmin : IsMinOrderExtremal R s t) (hs : 2 ≤ s) (hst : s + 2 ≤ t) : R.SatisfiesA1 :=
  satisfiesA1_of_extremal_pos hs (by simpa using hmin.card_ge (by omega) hst)
    hmin.1 hmin.2.1 hmin.vWeight_pos (fun _ _ huv ↦ hmin.eWeight_pos huv)

end Section31

/-! ### 3. Proof of Property `(A2)` -/

section Section32

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetrize $v_1$ and $v_2$ by copying $v_1$'s external edge weights onto $v_2$, setting
$w(v_1, v_2) = 1/2$, and equalizing both vertex weights to $(w(v_1) + w(v_2)) / 2$. -/
private noncomputable def copyVertex (R : WeightedGraph V) (v₁ v₂ : V) (hne : v₁ ≠ v₂) :
    WeightedGraph V where
  vWeight x := if x = v₁ ∨ x = v₂ then (R.vWeight v₁ + R.vWeight v₂) / 2 else R.vWeight x
  eWeight x y :=
    if x = y then 0
    else if (x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁) then 1 / 2
    else R.eWeight (if x = v₂ then v₁ else x) (if y = v₂ then v₁ else y)
  vWeight_nonneg x := by
    split_ifs <;> linarith [R.vWeight_nonneg v₁, R.vWeight_nonneg v₂, R.vWeight_nonneg x]
  sum_vWeight := (sum_eq_of_pair (g := R.vWeight) hne
    (fun _ h1 h2 ↦ by simp [h1, h2]) (by simp)).trans R.sum_vWeight
  eWeight_nonneg _ _ := by split_ifs <;> first | exact R.eWeight_nonneg _ _ | norm_num
  eWeight_le_one _ _ := by split_ifs <;> first | exact R.eWeight_le_one _ _ | norm_num
  eWeight_symm x y := by
    by_cases hxy : x = y; · subst hxy; simp
    have hsym : ((x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁)) ↔
        ((y = v₁ ∧ x = v₂) ∨ (y = v₂ ∧ x = v₁)) := by tauto
    by_cases hp : (x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁)
    · simp [hxy, Ne.symm hxy, hp, hsym.mp hp]
    · simp [hxy, Ne.symm hxy, hp, mt hsym.mpr hp, R.eWeight_symm]
  eWeight_self _ := by simp
private lemma copyVertex_isWeightedCliqueFree (R : WeightedGraph V) {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    {t : ℕ} (hfree : R.IsWeightedCliqueFree t) (hA1 : R.SatisfiesA1) :
    (R.copyVertex v₁ v₂ hne).IsWeightedCliqueFree t := by
  intro S₁ S₂ hwc
  have hcl₁ : ∀ S : Finset V, (R.thresholdGraph 0).IsClique (S : Set V) := fun _ _ _ _ _ hab ↦
    ⟨hab, eWeight_pos_of_A1 hA1 hab⟩
  by_cases hv₂ : v₂ ∈ S₂
  · have hv₁ : v₁ ∉ S₂ := fun h1 ↦ by
      have hgt := (hwc.2.2.2.2.2 h1 hv₂ hne).2; simp [copyVertex, hne] at hgt
    let σ := Equiv.swap v₁ v₂
    refine hfree (S₁.map σ.toEmbedding) (S₂.map σ.toEmbedding) ⟨map_subset_map.mpr hwc.1,
      by simpa using hwc.2.1, by simpa using hwc.2.2.1, by simpa using hwc.2.2.2.1, hcl₁ _,
      fun u hu v hv huv ↦ ?_⟩
    rcases mem_map.mp (mem_coe.mp hu) with ⟨a, ha, rfl⟩
    rcases mem_map.mp (mem_coe.mp hv) with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ huv (congrArg σ h)
    have ha1 : a ≠ v₁ := fun h ↦ hv₁ (h ▸ ha); have hb1 : b ≠ v₁ := fun h ↦ hv₁ (h ▸ hb)
    have hf : ∀ x, x ≠ v₁ → (if x = v₂ then v₁ else x) = σ x := fun x hx1 ↦ by
      by_cases h : x = v₂ <;> simp [σ, h, hx1, Equiv.swap_apply_of_ne_of_ne]
    have hgt := (hwc.2.2.2.2.2 ha hb hab).2
    simp only [copyVertex, hab, ha1, hb1, false_and, and_false, or_self, ↓reduceIte,
      hf a ha1, hf b hb1] at hgt; exact ⟨huv, hgt⟩
  · refine hfree S₁ S₂ ⟨hwc.1, hwc.2.1, hwc.2.2.1, hwc.2.2.2.1, hcl₁ _, fun a ha b hb hab ↦ ?_⟩
    have hgt := (hwc.2.2.2.2.2 ha hb hab).2
    simp only [copyVertex, hab, show a ≠ v₂ from fun h ↦ hv₂ (h ▸ ha),
      show b ≠ v₂ from fun h ↦ hv₂ (h ▸ hb), false_and, and_false, or_self, ↓reduceIte] at hgt
    exact ⟨hab, hgt⟩
private lemma copyVertex_sub_containing (R : WeightedGraph V) {v₁ v₂ : V} (hne : v₁ ≠ v₂) (s : ℕ) :
    (R.copyVertex v₁ v₂ hne).cliqueDensity s -
        (R.copyVertex v₁ v₂ hne).cliqueDensityContaining s {v₁, v₂} =
      R.cliqueDensityAvoid s {v₁, v₂} +
        (R.vWeight v₁ + R.vWeight v₂) * R.singleVertexCoeff s v₁ v₂ := by
  set R₁ := R.copyVertex v₁ v₂ hne
  have hv : ∀ x, x ≠ v₁ → x ≠ v₂ → R₁.vWeight x = R.vWeight x := fun _ h1 h2 ↦ by
    simp [R₁, copyVertex, h1, h2]
  have he : ∀ x y, x ≠ v₁ → x ≠ v₂ → y ≠ v₁ → y ≠ v₂ → x ≠ y → R₁.eWeight x y = R.eWeight x y :=
    fun _ _ h1 h2 h3 h4 hxy ↦ by simp [R₁, copyVertex, h1, h2, h3, h4, hxy]
  have hdecomp := R₁.cliqueDensity_eq_pair_decomp_coeff s hne
  rw [cliqueDensityAvoid_pair_congr hv he,
    singleVertexCoeff_congr rfl hv he (fun _ h1 h2 ↦ by simp [R₁, copyVertex, hne, h1.symm, h2]),
    singleVertexCoeff_congr (pair_comm v₂ v₁) hv he
      (fun _ h1 h2 ↦ by simp [R₁, copyVertex, hne.symm, h1, h2, h2.symm]),
    show R₁.vWeight v₁ = (R.vWeight v₁ + R.vWeight v₂) / 2 by simp [R₁, copyVertex],
    show R₁.vWeight v₂ = (R.vWeight v₁ + R.vWeight v₂) / 2 by simp [R₁, copyVertex]] at hdecomp
  linarith
private lemma cliqueDensityContaining_pair_eq_sum (R : WeightedGraph V) {s : ℕ} (hs : 2 ≤ s)
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    R.cliqueDensityContaining s {v₁, v₂} =
      (s.factorial : ℝ) * (R.vWeight v₁ * R.vWeight v₂ * R.eWeight v₁ v₂) *
        ∑ T ∈ (univ \ ({v₁, v₂} : Finset V)).powersetCard (s - 2),
          ((∏ u ∈ T, R.vWeight u) * R.edgeProdOn T) *
            ((∏ u ∈ T, R.eWeight v₁ u) * (∏ u ∈ T, R.eWeight v₂ u)) := by
  rw [R.cliqueDensityContaining_eq_factorial_mul_sum_powersetCard, mul_assoc]; congr 1
  rw [mul_sum]; symm
  refine sum_bij (fun T _ ↦ insert v₁ (insert v₂ T)) (fun T hT ↦ ?_)
    (fun T₁ h₁ T₂ h₂ heq ↦ ?_) (fun A hA ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨hv₁, hv₂⟩ := notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem (by simp [hne, hv₁]), card_insert_of_notMem hv₂,
        (mem_powersetCard.mp hT).2]; omega⟩, by simp [insert_subset_iff]⟩
  · obtain ⟨h11, h21⟩ := notMem_of_subset_sdiff_pair (mem_powersetCard.mp h₁).1
    obtain ⟨h12, h22⟩ := notMem_of_subset_sdiff_pair (mem_powersetCard.mp h₂).1
    simpa [erase_insert (show v₁ ∉ insert v₂ T₁ by simp [hne, h11]),
      erase_insert (show v₁ ∉ insert v₂ T₂ by simp [hne, h12]),
      erase_insert h21, erase_insert h22] using congrArg (fun S ↦ (S.erase v₁).erase v₂) heq
  · rw [mem_filter, mem_powersetCard] at hA
    have hv₁A : v₁ ∈ A := hA.2 (by simp)
    have hv₂er : v₂ ∈ A.erase v₁ := mem_erase.mpr ⟨hne.symm, hA.2 (by simp)⟩
    exact ⟨(A.erase v₁).erase v₂, mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr
      ⟨mem_univ _, by simp [(mem_erase.mp (mem_erase.mp hx).2).1, (mem_erase.mp hx).1]⟩,
      by rw [card_erase_of_mem hv₂er, card_erase_of_mem hv₁A, hA.1.2]; omega⟩,
      by rw [insert_erase hv₂er, insert_erase hv₁A]⟩
  · obtain ⟨hv₁, hv₂⟩ := notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1
    have hv₁i : v₁ ∉ insert v₂ T := by simp [hne, hv₁]
    rw [prod_insert hv₁i, prod_insert hv₂, R.edgeProdOn_insert hv₁i, R.edgeProdOn_insert hv₂,
      prod_insert hv₂]; ring
private lemma copyVertex_cliqueDensityContaining_pair (R : WeightedGraph V) {s : ℕ} (hs : 2 ≤ s)
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    (R.copyVertex v₁ v₂ hne).cliqueDensityContaining s {v₁, v₂} =
      (s.factorial : ℝ) * (((R.vWeight v₁ + R.vWeight v₂) / 2) ^ 2 * (1 / 2)) *
        ∑ T ∈ (univ \ ({v₁, v₂} : Finset V)).powersetCard (s - 2),
          ((∏ u ∈ T, R.vWeight u) * R.edgeProdOn T) * (∏ u ∈ T, R.eWeight v₁ u) ^ 2 := by
  set R₁ := R.copyVertex v₁ v₂ hne
  rw [R₁.cliqueDensityContaining_pair_eq_sum hs hne,
    show R₁.vWeight v₁ = (R.vWeight v₁ + R.vWeight v₂) / 2 by simp [R₁, copyVertex],
    show R₁.vWeight v₂ = (R.vWeight v₁ + R.vWeight v₂) / 2 by simp [R₁, copyVertex],
    show R₁.eWeight v₁ v₂ = 1 / 2 by simp [R₁, copyVertex, hne], sq]; congr 1
  refine sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hv₁, hv₂⟩ := notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1
  have h1 : ∀ u ∈ T, u ≠ v₁ := fun u hu h ↦ hv₁ (h ▸ hu)
  have h2 : ∀ u ∈ T, u ≠ v₂ := fun u hu h ↦ hv₂ (h ▸ hu)
  rw [prod_congr rfl fun u hu ↦ show R₁.vWeight u = R.vWeight u by
        simp [R₁, copyVertex, h1 u hu, h2 u hu],
    edgeProdOn_congr fun a ha b hb hab ↦ show R₁.eWeight a b = R.eWeight a b by
        simp [R₁, copyVertex, h1 a ha, h2 a ha, h1 b hb, h2 b hb, hab],
    prod_congr rfl fun u hu ↦ show R₁.eWeight v₁ u = R.eWeight v₁ u by
        simp [R₁, copyVertex, hne, (h1 u hu).symm, h2 u hu],
    prod_congr rfl fun u hu ↦ show R₁.eWeight v₂ u = R.eWeight v₁ u by
        simp [R₁, copyVertex, hne.symm, h1 u hu, h2 u hu, (h2 u hu).symm], sq]
private lemma copyVertex_gt_of_vWeight_zero (R : WeightedGraph V) {s : ℕ} (hs : 3 ≤ s)
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) (hv₁ : 0 < R.vWeight v₁) (hv₂ : R.vWeight v₂ = 0)
    (hepos : ∀ a b : V, a ≠ b → 0 < R.eWeight a b)
    (hsupp : s ≤ (univ.filter (fun x : V ↦ 0 < R.vWeight x)).card) :
    R.cliqueDensity s < (R.copyVertex v₁ v₂ hne).cliqueDensity s := by
  set R₁ := R.copyVertex v₁ v₂ hne
  have hdecompR := R.cliqueDensity_eq_pair_decomp_coeff s hne
  rw [show R.cliqueDensityContaining s {v₁, v₂} = 0 by
    rw [R.cliqueDensityContaining_pair_eq_sum (by omega) hne, hv₂]; ring, hv₂, zero_mul] at hdecompR
  have hsub₁ := R.copyVertex_sub_containing hne s
  set P := univ.filter (fun x : V ↦ 0 < R.vWeight x)
  have hv₁P : v₁ ∈ P := mem_filter.mpr ⟨mem_univ _, hv₁⟩
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq
    (show s - 2 ≤ (P.erase v₁).card by rw [card_erase_of_mem hv₁P]; omega)
  have hTmem : T ∈ (univ \ ({v₁, v₂} : Finset V)).powersetCard (s - 2) :=
    mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, by
      have hxP := hTsub hx
      simp [(mem_erase.mp hxP).1, show x ≠ v₂ from fun h ↦ by
        have := (mem_filter.mp (mem_erase.mp hxP).2).2; subst h; linarith]⟩, hTcard⟩
  have hcont₁_pos : 0 < R₁.cliqueDensityContaining s {v₁, v₂} := by
    rw [R.copyVertex_cliqueDensityContaining_pair (by omega) hne, hv₂, add_zero]
    refine mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos s)) (by positivity))
      (sum_pos' (fun A _ ↦ mul_nonneg (mul_nonneg
        (prod_nonneg fun _ _ ↦ R.vWeight_nonneg _) (R.edgeProdOn_nonneg A)) (sq_nonneg _))
        ⟨T, hTmem, mul_pos (mul_pos
          (prod_pos fun x hx ↦ (mem_filter.mp (mem_erase.mp (hTsub hx)).2).2)
          (R.edgeProdOn_pos T fun a _ b _ hab ↦ hepos a b hab))
          (pow_pos (prod_pos fun x hx ↦ hepos v₁ x (mem_erase.mp (hTsub hx)).1.symm) 2)⟩)
  rw [hv₂, add_zero] at hsub₁; linarith

end WeightedGraph

/-- Every extremal $\mathcal{K}_t$-free weighted graph satisfying `(A1)` ($3 \le s$, $s + 2 \le t$)
has strictly positive vertex weights. -/
theorem vWeight_pos_of_extremal_satisfiesA1 {V : Type*} [Fintype V] {R : WeightedGraph V}
    {s t : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t) (hfree : R.IsWeightedCliqueFree t)
    (hext : R.cliqueDensity s = weightedTuranDensity s t) (hA1 : R.SatisfiesA1) (v : V) :
    0 < R.vWeight v := by
  classical
  by_contra hle; push Not at hle
  have hv0 : R.vWeight v = 0 := le_antisymm hle (R.vWeight_nonneg v)
  let P : Finset V := univ.filter (fun x ↦ 0 < R.vWeight x)
  have hP_card : s ≤ P.card := by
    by_contra hlt; push Not at hlt
    have hd0 : R.cliqueDensity s = 0 := by
      rw [R.cliqueDensity_eq_factorial_mul_sum_powersetCard, sum_eq_zero fun A hA ↦ by
          have hnsub : ¬ A ⊆ P := fun hsub ↦ by
            have := card_le_card hsub; rw [(mem_powersetCard.mp hA).2] at this; omega
          rcases not_subset.mp hnsub with ⟨x, hxA, hxP⟩
          simp only [P, mem_filter, mem_univ, true_and, not_lt] at hxP
          rw [prod_eq_zero hxA (le_antisymm hxP (R.vWeight_nonneg x)), zero_mul], mul_zero]
    linarith [weightedTuranDensity_pos (by omega : 1 ≤ s) hst]
  obtain ⟨u, huP⟩ := card_pos.mp (by omega : 0 < P.card)
  have hu_pos : 0 < R.vWeight u := (mem_filter.mp huP).2
  have huv : u ≠ v := fun h ↦ by subst h; linarith
  linarith [R.copyVertex_gt_of_vWeight_zero hs huv hu_pos hv0
      (fun _ _ hab ↦ eWeight_pos_of_A1 hA1 hab) hP_card,
    cliqueDensity_le_weightedTuranDensity (s := s) (R.copyVertex u v huv)
      (R.copyVertex_isWeightedCliqueFree huv hfree hA1)]

/-- Case $b = s$: uniform vertex weights and transitivity of weight-$1/2$ edges. -/
private lemma equiv_props_of_card_eq_s {V : Type*} [Fintype V]
    {R : WeightedGraph V} {s t : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t)
    (hfree : R.IsWeightedCliqueFree t) (hext : R.cliqueDensity s = weightedTuranDensity s t)
    (hA1 : R.SatisfiesA1) (hvpos : ∀ v, 0 < R.vWeight v) (hcards : Fintype.card V = s) :
    (∀ u v : V, u ≠ v → R.eWeight u v = 1 / 2 → R.vWeight u = R.vWeight v) ∧
    (∀ u v w : V, u ≠ v → v ≠ w → u ≠ w →
      R.eWeight u v = 1 / 2 → R.eWeight v w = 1 / 2 → R.eWeight u w = 1 / 2) := by
  classical
  have hpow : (univ : Finset V).powersetCard s = {univ} := by
    ext A; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ eq_univ_of_card A (h.trans hcards.symm), fun h ↦ h ▸ by simp [hcards]⟩
  have hdens_eq : ∀ R' : WeightedGraph V, R'.cliqueDensity s =
      (s.factorial : ℝ) * (∏ v : V, R'.vWeight v) * R'.edgeProdOn univ := fun R' ↦ by
    rw [R'.cliqueDensity_eq_factorial_mul_sum_powersetCard, hpow, sum_singleton, mul_assoc]
  have hunif_v : ∀ u v : V, R.vWeight u = R.vWeight v := by
    let R_u : WeightedGraph V := { R with
      vWeight := fun _ ↦ 1 / (s : ℝ), vWeight_nonneg := fun _ ↦ by positivity
      sum_vWeight := sum_inv_card (by omega) hcards }
    have hle_u : R_u.cliqueDensity s ≤ R.cliqueDensity s :=
      hext ▸ cliqueDensity_le_weightedTuranDensity R_u hfree
    rw [hdens_eq R_u, hdens_eq R] at hle_u
    have hprod_ge : (1 / (s : ℝ)) ^ s ≤ ∏ v : V, R.vWeight v :=
      le_of_mul_le_mul_left (le_of_mul_le_mul_right (by
          simpa only [show R_u.edgeProdOn univ = R.edgeProdOn univ from rfl, R_u,
            prod_const, card_univ, hcards] using hle_u)
          (R.edgeProdOn_pos univ fun _ _ _ _ hab ↦ eWeight_pos_of_A1 hA1 hab))
        (Nat.cast_pos.mpr (Nat.factorial_pos s))
    have hcu : (univ : Finset V).card = s := by rw [card_univ, hcards]
    have hes : (univ : Finset V).esymmSum s R.vWeight = ∏ v : V, R.vWeight v := by
      rw [← hcu, esymmSum_card]
    have hmac := esymmSum_le_choose_mul_avg_pow (univ : Finset V) (k := s)
      (by omega) (by rw [hcu]) (fun v _ ↦ R.vWeight_nonneg v)
    rw [hes, hcu, Nat.choose_self, R.sum_vWeight] at hmac
    exact fun u v ↦ (esymmSum_eq_choose_mul_avg_pow_iff (univ : Finset V) (k := s)
      (by omega) (by rw [hcu]) (fun v _ ↦ hvpos v)).mp (by
        rw [hes, hcu, Nat.choose_self, R.sum_vWeight]
        simp only [Nat.cast_one, one_mul, one_div] at hmac hprod_ge ⊢
        exact le_antisymm hmac hprod_ge) u (mem_univ _) v (mem_univ _)
  set G := R.thresholdGraph (1 / 2)
  set E := (univ : Finset V).offDiag.image (fun p ↦ s(p.1, p.2))
  have hpow_form : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (R'' : WeightedGraph V),
      (∀ a b, a ≠ b → R''.eWeight a b = if H.Adj a b then 1 else 1 / 2) →
      R''.edgeProdOn univ = (1 / 2 : ℝ) ^ E.card * (2 : ℝ) ^ H.edgeFinset.card :=
    fun H _ R'' hR'' ↦ by
    have hsubE : H.edgeFinset ⊆ E := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
        exact mem_image.mpr ⟨(a, b), mem_offDiag.mpr
          ⟨mem_univ _, mem_univ _, H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)⟩, rfl⟩
    rw [WeightedGraph.edgeProdOn_def, show ∏ e ∈ E, Sym2.lift ⟨R''.eWeight, R''.eWeight_symm⟩ e =
        ∏ e ∈ E, ((1 / 2 : ℝ) * if e ∈ H.edgeFinset then 2 else 1) from
        prod_congr rfl fun e he ↦ by
          rcases mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
          change R''.eWeight a b = (1 / 2 : ℝ) * if s(a, b) ∈ H.edgeFinset then 2 else 1
          rw [hR'' a b (mem_offDiag.mp hab).2.2]
          by_cases h : H.Adj a b <;> simp [h, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet],
      prod_mul_distrib, prod_const, prod_ite, prod_const, prod_const_one, mul_one,
      filter_mem_eq_inter, inter_eq_right.mpr hsubE]
  have hTm : G.IsTuranMaximal (t - s - 1) := by
    refine ⟨fun S hS ↦ hfree univ S ⟨subset_univ _, by rw [card_univ, hcards]; omega,
        by rw [hS.2]; omega, by rw [card_univ, hcards, hS.2]; omega,
        fun _ _ _ _ hab ↦ ⟨hab, eWeight_pos_of_A1 hA1 hab⟩, hS.1⟩, fun G' _ hcf' ↦ ?_⟩
    let R' : WeightedGraph V := { R with
      eWeight := fun a b ↦ if a = b then 0 else if G'.Adj a b then 1 else 1 / 2
      eWeight_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
      eWeight_le_one := fun _ _ ↦ by split_ifs <;> norm_num
      eWeight_symm := fun a b ↦ by by_cases h : a = b <;> simp [h, Ne.symm, G'.adj_comm]
      eWeight_self := fun _ ↦ by simp }
    have hfree' : R'.IsWeightedCliqueFree t := fun S₁ S₂ hwc ↦ by
      have hS₁ : S₁.card ≤ s := hcards ▸ card_le_univ S₁
      obtain ⟨S₂', hsub', hcard'⟩ := exists_subset_card_eq
        (show t - s - 1 + 1 ≤ S₂.card by have := hwc.2.2.2.1; omega)
      refine hcf' S₂' ⟨fun a ha b hb hab ↦ ?_, hcard'⟩
      have hgt := (hwc.2.2.2.2.2 (hsub' ha) (hsub' hb) hab).2
      dsimp only [R'] at hgt; simp only [hab, ↓reduceIte] at hgt
      by_contra hn; simp only [hn, ↓reduceIte] at hgt; linarith
    have hle' : R'.cliqueDensity s ≤ R.cliqueDensity s :=
      hext ▸ cliqueDensity_le_weightedTuranDensity R' hfree'
    rw [hdens_eq R', hdens_eq R] at hle'
    have hep_le := le_of_mul_le_mul_left hle'
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos s)) (prod_pos fun v _ ↦ hvpos v))
    rw [hpow_form G' R' (fun a b hab ↦ by simp [R', hab]),
      hpow_form G R (fun a b hab ↦ by
        rcases hA1 a b hab with h | h
        · simp [show ¬ G.Adj a b from fun ha ↦ by linarith [ha.2], h]
        · simp [show G.Adj a b from ⟨hab, by linarith⟩, h])] at hep_le
    by_contra hlt; push Not at hlt
    exact (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt).not_ge
      (le_of_mul_le_mul_left hep_le (by positivity))
  refine ⟨fun u v _ _ ↦ hunif_v u v, fun u v w _ _ huw h1 h2 ↦ ?_⟩
  have hn3 : ¬ G.Adj u w :=
    hTm.not_adj_trans (s := v) (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.2])
  exact (hA1 u w huw).resolve_right fun h ↦ hn3 ⟨huw, by linarith⟩

/-- Case $b \ge s + 1$: weight-$1/2$ edges connect identical twin vertices. -/
private lemma twin_of_eWeight_half_of_card_gt {V : Type*} [Fintype V]
    {R : WeightedGraph V} {s t : ℕ} (hs : 3 ≤ s) (hfree : R.IsWeightedCliqueFree t)
    (hext : R.cliqueDensity s = weightedTuranDensity s t) (hA1 : R.SatisfiesA1)
    (hvpos : ∀ v, 0 < R.vWeight v) (hcard : s + 1 ≤ Fintype.card V)
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) (hhalf : R.eWeight v₁ v₂ = 1 / 2) :
    R.vWeight v₁ = R.vWeight v₂ ∧ ∀ u : V, u ≠ v₁ → u ≠ v₂ → R.eWeight v₁ u = R.eWeight v₂ u := by
  classical
  let R₁ := R.copyVertex v₁ v₂ hne; let R₂ := R.copyVertex v₂ v₁ hne.symm
  have hle₁ : R₁.cliqueDensity s ≤ R.cliqueDensity s := hext ▸
    cliqueDensity_le_weightedTuranDensity R₁ (R.copyVertex_isWeightedCliqueFree hne hfree hA1)
  have hle₂ : R₂.cliqueDensity s ≤ R.cliqueDensity s := hext ▸
    cliqueDensity_le_weightedTuranDensity R₂ (R.copyVertex_isWeightedCliqueFree hne.symm hfree hA1)
  set w₁ := R.vWeight v₁; set w₂ := R.vWeight v₂
  have hw₁ : 0 < w₁ := hvpos v₁; have hw₂ : 0 < w₂ := hvpos v₂
  set Srem := univ \ ({v₁, v₂} : Finset V); set U := Srem.powersetCard (s - 2)
  set W₁ : Finset V → ℝ := fun T ↦ ∏ u ∈ T, R.eWeight v₁ u
  set W₂ : Finset V → ℝ := fun T ↦ ∏ u ∈ T, R.eWeight v₂ u
  set W₃ : Finset V → ℝ := fun T ↦ (∏ u ∈ T, R.vWeight u) * R.edgeProdOn T
  set Q : Finset V → ℝ := fun T ↦
    W₃ T * ((w₁ * W₁ T - w₂ * W₂ T) ^ 2 + w₁ * w₂ * (W₁ T - W₂ T) ^ 2)
  have hdiff : w₁ * R₁.cliqueDensity s + w₂ * R₂.cliqueDensity s - (w₁ + w₂) * R.cliqueDensity s =
      ((s.factorial : ℝ) * (w₁ + w₂) / 8) * ∑ T ∈ U, Q T := by
    have hsub₂ := R.copyVertex_sub_containing hne.symm s
    rw [pair_comm v₂ v₁, add_comm w₂ w₁] at hsub₂
    have hlin : w₁ * (R₁.cliqueDensity s - R₁.cliqueDensityContaining s {v₁, v₂}) +
        w₂ * (R₂.cliqueDensity s - R₂.cliqueDensityContaining s {v₁, v₂}) =
        (w₁ + w₂) * (R.cliqueDensity s - R.cliqueDensityContaining s {v₁, v₂}) := by
      rw [R.copyVertex_sub_containing hne s, hsub₂, R.cliqueDensity_eq_pair_decomp_coeff s hne]
      ring
    have hcont₂ := R.copyVertex_cliqueDensityContaining_pair (by omega : 2 ≤ s) hne.symm
    rw [pair_comm v₂ v₁, add_comm w₂ w₁] at hcont₂
    have hquad : w₁ * R₁.cliqueDensityContaining s {v₁, v₂} +
        w₂ * R₂.cliqueDensityContaining s {v₁, v₂} -
        (w₁ + w₂) * R.cliqueDensityContaining s {v₁, v₂} =
        ((s.factorial : ℝ) * (w₁ + w₂) / 8) * ∑ T ∈ U, Q T := by
      rw [R.copyVertex_cliqueDensityContaining_pair (by omega) hne, hcont₂,
        R.cliqueDensityContaining_pair_eq_sum (by omega) hne, hhalf, ← mul_assoc w₁,
        ← mul_assoc w₂, ← mul_assoc (w₁ + w₂), mul_sum, mul_sum, mul_sum, mul_sum,
        ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun T _ ↦ by dsimp only [Q]; ring
    linarith only [hlin, hquad]
  have hW₃_pos : ∀ T ∈ U, 0 < W₃ T := fun T _ ↦ mul_pos (prod_pos fun x _ ↦ hvpos x)
    (R.edgeProdOn_pos T fun _ _ _ _ hab ↦ eWeight_pos_of_A1 hA1 hab)
  have hterm_nn : ∀ T ∈ U, 0 ≤ Q T := fun T hT ↦ mul_nonneg (hW₃_pos T hT).le (by positivity)
  have hsum_le : ∑ T ∈ U, Q T ≤ 0 :=
    nonpos_of_mul_nonpos_right (a := (s.factorial : ℝ) * (w₁ + w₂) / 8)
      (by linarith only [hdiff, mul_le_mul_of_nonneg_left hle₁ hw₁.le,
        mul_le_mul_of_nonneg_left hle₂ hw₂.le])
      (by have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos s); positivity)
  have hzero := (sum_eq_zero_iff_of_nonneg hterm_nn).mp (le_antisymm hsum_le (sum_nonneg hterm_nn))
  have heqT : ∀ T ∈ U, w₁ = w₂ ∧ W₁ T = W₂ T := fun T hT ↦ by
    have ⟨hs1, hs2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg (mul_pos hw₁ hw₂).le (sq_nonneg _))).mp
      ((mul_eq_zero.mp (hzero T hT)).resolve_left (hW₃_pos T hT).ne')
    have hW12 : W₁ T = W₂ T :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hs2).resolve_left (mul_pos hw₁ hw₂).ne'))
    have hv₁T := (notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1).1
    have hW1_pos : 0 < W₁ T :=
      prod_pos fun x hx ↦ eWeight_pos_of_A1 hA1 (show v₁ ≠ x from fun h ↦ hv₁T (h ▸ hx))
    have hww : w₁ * W₁ T = w₂ * W₂ T := sub_eq_zero.mp (sq_eq_zero_iff.mp hs1)
    rw [hW12] at hww; exact ⟨mul_right_cancel₀ (hW12 ▸ hW1_pos).ne' hww, hW12⟩
  have hSrem_card : s - 1 ≤ Srem.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hne]; omega
  obtain ⟨T_any, hT_any⟩ := powersetCard_nonempty.mpr (by omega : s - 2 ≤ Srem.card)
  refine ⟨(heqT T_any hT_any).1, fun x hx1 hx2 ↦ ?_⟩
  let c : V → ℝ := fun u ↦ R.eWeight v₁ u / R.eWeight v₂ u
  have hc_pos : ∀ u ∈ Srem, 0 < c u := fun u hu ↦ div_pos
    (eWeight_pos_of_A1 hA1 (show v₁ ≠ u from fun h ↦ (mem_sdiff.mp hu).2 (h ▸ by simp)))
    (eWeight_pos_of_A1 hA1 (show v₂ ≠ u from fun h ↦ (mem_sdiff.mp hu).2 (h ▸ by simp)))
  have hc_prod : ∀ T ∈ U, ∏ u ∈ T, c u = 1 := fun T hT ↦ by
    rw [prod_div_distrib]; change W₁ T / W₂ T = 1; rw [(heqT T hT).2]
    have hv₂T := (notMem_of_subset_sdiff_pair (mem_powersetCard.mp hT).1).2
    exact div_self (prod_pos fun u hu ↦
      eWeight_pos_of_A1 hA1 (show v₂ ≠ u from fun h ↦ hv₂T (h ▸ hu))).ne'
  have hxS : x ∈ Srem := mem_sdiff.mpr ⟨mem_univ _, by simp [hx1, hx2]⟩
  have hc_const : ∀ y ∈ Srem, c y = c x := fun y hy ↦ by
    by_cases hxy : y = x; · rw [hxy]
    have hy_er : y ∈ Srem.erase x := mem_erase.mpr ⟨hxy, hy⟩
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq
      (show s - 3 ≤ ((Srem.erase x).erase y).card by
        rw [card_erase_of_mem hy_er, card_erase_of_mem hxS]; omega)
    have hxT₀ : x ∉ T₀ := fun h ↦ (mem_erase.mp (mem_erase.mp (hT₀_sub h)).2).1 rfl
    have hyT₀ : y ∉ T₀ := fun h ↦ (mem_erase.mp (hT₀_sub h)).1 rfl
    have hT₀_S : T₀ ⊆ Srem := hT₀_sub.trans ((erase_subset _ _).trans (erase_subset _ _))
    have hpx := hc_prod (insert x T₀) (mem_powersetCard.mpr
      ⟨insert_subset hxS hT₀_S, by rw [card_insert_of_notMem hxT₀, hT₀_card]; omega⟩)
    have hpy := hc_prod (insert y T₀) (mem_powersetCard.mpr
      ⟨insert_subset hy hT₀_S, by rw [card_insert_of_notMem hyT₀, hT₀_card]; omega⟩)
    rw [prod_insert hxT₀] at hpx; rw [prod_insert hyT₀] at hpy
    exact mul_right_cancel₀ (prod_pos fun u hu ↦ hc_pos u (hT₀_S hu)).ne' (hpy.trans hpx.symm)
  have hpow1 : c x ^ (s - 2) = 1 := by
    have hp := hc_prod T_any hT_any
    rwa [prod_congr rfl fun y hy ↦ hc_const y ((mem_powersetCard.mp hT_any).1 hy),
      prod_const, (mem_powersetCard.mp hT_any).2] at hp
  have hcx1 : c x = 1 := (lt_trichotomy (c x) 1).elim
    (fun h ↦ absurd hpow1 (pow_lt_one₀ (hc_pos x hxS).le h (by omega)).ne)
    (fun h ↦ h.elim id fun h ↦ absurd hpow1 (one_lt_pow₀ h (by omega)).ne')
  exact (div_eq_one_iff_eq (eWeight_pos_of_A1 hA1 hx2.symm).ne').mp hcx1
private noncomputable def addZeroTwin {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (v₀ : V) : WeightedGraph (Option V) where
  vWeight | none => 0 | some v => R.vWeight v
  eWeight x y :=
    if x = y then 0 else if x.getD v₀ = y.getD v₀ then 1 / 2 else R.eWeight (x.getD v₀) (y.getD v₀)
  vWeight_nonneg | none => le_rfl | some v => R.vWeight_nonneg v
  sum_vWeight := by rw [Fintype.sum_option, zero_add, R.sum_vWeight]
  eWeight_nonneg _ _ := by split_ifs <;> first | exact R.eWeight_nonneg _ _ | norm_num
  eWeight_le_one _ _ := by split_ifs <;> first | exact R.eWeight_le_one _ _ | norm_num
  eWeight_symm x y := by
    by_cases h : x = y <;> by_cases h' : x.getD v₀ = y.getD v₀
    all_goals simp [h, Ne.symm, h', R.eWeight_symm]
  eWeight_self _ := by simp
private lemma addZeroTwin_cliqueDensity {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (v₀ : V) (s : ℕ) :
    (addZeroTwin R v₀).cliqueDensity s = R.cliqueDensity s := by
  let D := deleteZeroVertex (addZeroTwin R v₀) none rfl
  let e : {x : Option V // x ≠ none} ≃ V :=
    ⟨fun x ↦ x.val.get (Option.isSome_iff_ne_none.mpr x.property),
     fun v ↦ ⟨some v, Option.some_ne_none v⟩,
     fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some v => rfl, fun _ ↦ rfl⟩
  have hre : D.reindex e = R := by
    ext u v; · rfl
    · by_cases h : u = v <;> simp [D, e, deleteZeroVertex, addZeroTwin, h, R.eWeight_self]
  rw [← deleteZeroVertex_cliqueDensity (addZeroTwin R v₀) none rfl s,
    ← D.cliqueDensity_reindex e s, hre]
private lemma card_add_parts_eq_sub_one {V : Type*} [Fintype V]
    {R : WeightedGraph V} {a s t : ℕ} {B : Fin a → Finset V}
    (hs : 3 ≤ s) (hst : s + 2 ≤ t) (hfree : R.IsWeightedCliqueFree t)
    (hext : R.cliqueDensity s = weightedTuranDensity s t) (hA1 : R.SatisfiesA1)
    (hvpos : ∀ v, 0 < R.vWeight v) (hcard_ge : s ≤ Fintype.card V)
    (hB : R.HasBlockPartition a B) (ha_pos : 1 ≤ a) :
    a + Fintype.card V = t - 1 := by
  classical
  have hab_lt : a + Fintype.card V < t := by
    choose rep hrep using fun i : Fin a ↦ hB.1 i
    have hinj : Function.Injective rep := fun i j hij ↦ by
      by_contra hne; exact disjoint_left.mp (hB.2.1 i j hne) (hrep i) (hij ▸ hrep j)
    have hlt := (R.isWeightedCliqueFree_iff_card_add_card_lt (by omega)).mp hfree univ
      (univ.image rep) (subset_univ _)
      (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]; omega)
      (fun _ _ _ _ huv ↦ ⟨huv, eWeight_pos_of_A1 hA1 huv⟩) (fun u hu v hv huv ↦ by
        rcases mem_image.mp (mem_coe.mp hu) with ⟨i, _, rfl⟩
        rcases mem_image.mp (mem_coe.mp hv) with ⟨j, _, rfl⟩
        exact ⟨huv, by
          rw [hB.2.2.2.2.2 i j (fun h ↦ huv (congrArg rep h)) _ (hrep i) _ (hrep j)]; norm_num⟩)
    rw [card_univ, card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hlt; omega
  have hab_ge : t - 1 ≤ a + Fintype.card V := by
    by_contra hlt; push Not at hlt
    obtain ⟨v₀⟩ := R.nonempty_of_weightedGraph
    let R₀ := addZeroTwin R v₀; let R' := R₀.copyVertex (some v₀) none (Option.some_ne_none v₀)
    have hR'_ew : ∀ x y : Option V, x ≠ y → R'.eWeight x y = R₀.eWeight x y := fun x y hxy ↦ by
      have hget : ∀ z : Option V, (if z = none then some v₀ else z).getD v₀ = z.getD v₀ := by
        rintro (_ | _) <;> rfl
      dsimp only [R', WeightedGraph.copyVertex]; simp only [hxy, ↓reduceIte]
      by_cases hp : (x = some v₀ ∧ y = none) ∨ (x = none ∧ y = some v₀)
      · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [R₀, addZeroTwin]
      · simp only [hp, ↓reduceIte, R₀, addZeroTwin, hget]
        have hne' : (if x = none then some v₀ else x) ≠ (if y = none then some v₀ else y) := by
          split_ifs with hx hy <;> simp_all [ne_comm]
        simp [hne', hxy]
    have hfree' : R'.IsWeightedCliqueFree t := fun S₁ S₂ hwc ↦ by
      have hS₁ : S₁.card ≤ Fintype.card V + 1 := by
        simpa [Fintype.card_option] using card_le_univ S₁
      choose part hpart using fun v : V ↦ hB.2.2.1 v
      have hinj : Function.Injective (fun x : S₂ ↦ part (x.val.getD v₀)) := fun x y hxy ↦ by
        dsimp only at hxy; by_contra hne
        have hne' : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
        have hgt := (hwc.2.2.2.2.2 x.property y.property hne').2
        rw [hR'_ew x.val y.val hne'] at hgt
        dsimp only [R₀, addZeroTwin] at hgt; simp only [hne', ↓reduceIte] at hgt
        by_cases hgd : x.val.getD v₀ = y.val.getD v₀
        · simp only [hgd, ↓reduceIte] at hgt; linarith
        · simp only [hgd, ↓reduceIte] at hgt
          rw [hB.2.2.2.2.1 _ _ (hpart _) _ (hxy.symm ▸ hpart _) hgd] at hgt; linarith
      have hS₂ : S₂.card ≤ a := by
        simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
      have := hwc.2.2.2.1; omega
    have hsupp : s ≤ (univ.filter (fun x : Option V ↦ 0 < R₀.vWeight x)).card :=
      hcard_ge.trans ((by simp : Fintype.card V =
          ((univ : Finset V).map ⟨some, Option.some_injective V⟩).card).trans_le
        (card_le_card fun x hx ↦ by
          rcases mem_map.mp hx with ⟨v, _, rfl⟩; exact mem_filter.mpr ⟨mem_univ _, hvpos v⟩))
    have hepos₀ : ∀ x y : Option V, x ≠ y → 0 < R₀.eWeight x y := fun x y hxy ↦ by
      dsimp only [R₀, addZeroTwin]; simp only [hxy, ↓reduceIte]
      split_ifs with hgd
      · norm_num
      · exact eWeight_pos_of_A1 hA1 hgd
    have hlt_d : R.cliqueDensity s < R'.cliqueDensity s := addZeroTwin_cliqueDensity R v₀ s ▸
      R₀.copyVertex_gt_of_vWeight_zero hs (Option.some_ne_none v₀) (hvpos v₀) rfl hepos₀ hsupp
    linarith [cliqueDensity_le_weightedTuranDensity (s := s) R' hfree']
  omega

/-- **Property `(A2)`**: for $3 \le s$ and $s + 2 \le t$, every extremal $\mathcal{K}_t$-free
weighted graph $R$ satisfying `(A1)` admits a block partition $V = B_1 \sqcup \cdots \sqcup B_a$
with $1 \le a$, $s \le |V|$, and $a + |V| = t - 1$. -/
theorem exists_hasBlockPartition_of_satisfiesA1 {V : Type*} [Fintype V] {R : WeightedGraph V}
    {s t : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t) (hfree : R.IsWeightedCliqueFree t)
    (hext : R.cliqueDensity s = weightedTuranDensity s t) (hA1 : R.SatisfiesA1) :
    ∃ (a : ℕ) (B : Fin a → Finset V),
      R.HasBlockPartition a B ∧ 1 ≤ a ∧ s ≤ Fintype.card V ∧ a + Fintype.card V = t - 1 := by
  classical
  have hcard_ge : s ≤ Fintype.card V := card_ge_of_extremal (by omega) hst hext
  have hvpos : ∀ v : V, 0 < R.vWeight v := vWeight_pos_of_extremal_satisfiesA1 hs hst hfree hext hA1
  have hequiv_props :
      (∀ u v : V, u ≠ v → R.eWeight u v = 1 / 2 → R.vWeight u = R.vWeight v) ∧
      (∀ u v w : V, u ≠ v → v ≠ w → u ≠ w →
        R.eWeight u v = 1 / 2 → R.eWeight v w = 1 / 2 → R.eWeight u w = 1 / 2) := by
    by_cases hcards : Fintype.card V = s
    · exact equiv_props_of_card_eq_s hs hst hfree hext hA1 hvpos hcards
    · exact ⟨fun u v huv h ↦
          (twin_of_eWeight_half_of_card_gt hs hfree hext hA1 hvpos (by omega) huv h).1,
        fun u v w huv hvw huw h1 h2 ↦ by
          rw [(twin_of_eWeight_half_of_card_gt hs hfree hext hA1 hvpos (by omega) huv h1).2
            w huw.symm hvw.symm, h2]⟩
  let equiv : Setoid V :=
    ⟨fun u v ↦ u = v ∨ R.eWeight u v = 1 / 2,
     ⟨fun _ ↦ Or.inl rfl,
      fun {u v} h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun e ↦ Or.inr (R.eWeight_symm u v ▸ e)),
      fun {u v w} h1 h2 ↦ by
        rcases h1 with rfl | h1; · exact h2
        rcases h2 with rfl | h2; · exact Or.inr h1
        by_cases huw : u = w; · exact Or.inl huw
        exact Or.inr (hequiv_props.2 u v w
          (fun h ↦ by subst h; rw [R.eWeight_self] at h1; norm_num at h1)
          (fun h ↦ by subst h; rw [R.eWeight_self] at h2; norm_num at h2) huw h1 h2)⟩⟩
  let a := Fintype.card (Quotient equiv)
  let e : Fin a ≃ Quotient equiv := (Fintype.equivFin (Quotient equiv)).symm
  let B : Fin a → Finset V := fun i ↦ univ.filter (fun v ↦ Quotient.mk equiv v = e i)
  have hB : R.HasBlockPartition a B :=
    ⟨fun i ↦ let ⟨v, hv⟩ := Quotient.exists_rep (e i); ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩,
     fun i j hij ↦ disjoint_left.mpr fun v hvi hvj ↦
       hij (e.injective ((mem_filter.mp hvi).2.symm.trans (mem_filter.mp hvj).2)),
     fun v ↦ ⟨e.symm (Quotient.mk equiv v), by simp [B]⟩,
     fun i u hu v hv ↦ by
       rcases Quotient.exact ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) with rfl | hhalf
       · rfl
       · exact if huv : u = v then congrArg R.vWeight huv else hequiv_props.1 u v huv hhalf,
     fun i u hu v hv huv ↦
       (Quotient.exact ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)).resolve_left huv,
     fun i j hij u hu v hv ↦ by
       have hne_q : Quotient.mk equiv u ≠ Quotient.mk equiv v := by
         rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]; exact e.injective.ne hij
       exact (hA1 u v (fun h ↦ hne_q (congrArg _ h))).resolve_left fun h ↦
         hne_q (Quotient.sound (Or.inr h))⟩
  have ha_pos : 1 ≤ a := by
    obtain ⟨v⟩ := R.nonempty_of_weightedGraph; obtain ⟨i, _⟩ := hB.2.2.1 v; exact Fin.pos i
  exact ⟨a, B, hB, ha_pos, hcard_ge,
    card_add_parts_eq_sub_one hs hst hfree hext hA1 hvpos hcard_ge hB ha_pos⟩

/-- Combined properties `(A1)` and `(A2)` for every minimum-order extremal $\mathcal{K}_t$-free
weighted graph ($3 \le s$, $s + 2 \le t$). -/
theorem IsMinOrderExtremal.exists_hasBlockPartition {b s t : ℕ} {R : WeightedGraph (Fin b)}
    (hmin : IsMinOrderExtremal R s t) (hs : 3 ≤ s) (hst : s + 2 ≤ t) :
    ∃ (a : ℕ) (B : Fin a → Finset (Fin b)),
      R.HasBlockPartition a B ∧ 1 ≤ a ∧ s ≤ b ∧ a + b = t - 1 := by
  simpa using exists_hasBlockPartition_of_satisfiesA1 hs hst hmin.1 hmin.2.1
    (hmin.satisfiesA1 (by omega) hst)

end Section32

end RamseyTuran

end Papers.arxiv_2403_12919
