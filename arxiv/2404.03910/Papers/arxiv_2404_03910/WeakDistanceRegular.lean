module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giusy Monzillo, Safet Penić, "On
   combinatorial structure and algebraic characterizations of distance-regular digraphs",
   arXiv:2404.03910, https://arxiv.org/abs/2404.03910. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2404_03910.Defs
public import Papers.arxiv_2404_03910.Preliminaries

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Weakly Distance-Regular Digraphs, Damerell's Condition, and Distance-Matrix Algebras

Formalization of Subsections 2.3–2.4 and Section 3 of Monzillo and Penić
(`arXiv:2404.03910v1`), proved under standard Lean axioms:

1. **Digraphs generating commutative association schemes** (Proposition 2.9): strong connectivity
   and positive-degree regularity, distance constancy on association-scheme classes, and membership
   of `distMatrix G i` in the Bose–Mesner algebra.
2. **Weakly distance-regular digraphs and Damerell's condition** (Propositions 2.11–2.12):
   equivalence of the four Comellas–Fiol–Gimbert–Mitjana characterizations
   (`weaklyDistanceRegularCFG_tfae`, `basisAdjAlgebraDistMatrixFam`,
   `isWeaklyDistanceRegularCFG_iff_exists_real_poly`), and normality vs Damerell's condition
   (`isStarNormal_iff_damerell_of_weaklyDistanceRegularCFG`).
3. **Algebraic properties of distance-$i$ matrices** (Section 3, Propositions 3.1, 3.3, 3.5, Lemma
   3.2, Corollary 3.4): normality and `finrank` of `adjAlgebra G`
   (`isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_aeval`); diameter-2 real-polynomial
   representation (`exists_real_poly_distMatrix_two_of_diam_two`); vanishing/nonvanishing,
   polynomial degree, and commutativity under `A_i A ∈ distSpan G`
   (`mul_adjMatrix_coeff_eq_zero_of_gt`, `mul_adjMatrix_coeff_ne_zero_of_eq_succ`,
   `exists_real_poly_distMatrixFam_of_mul_adjMatrix`, `distMatrixFam_comm_of_mul_adjMatrix`);
   intersection-number closure and degree bounds (`intersection_numbers_of_mul_adjMatrix_mem`); and
   spectral-diameter equality plus transpose closure when `Aᵀ ∈ {A_0, …, A_D}`
   (`numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem`).

## Source correspondence

`directed-distance-regular-graphs_v41.tex`:
- Prop. 2.9 (`\label{Ha}`, ll. 900–924): `generates_boseMesner_isStronglyConnected`,
  `dist_eq_of_boseMesner_basis_apply_eq_one`, `distMatrix_mem_boseMesner_of_generates`.
- Prop. 2.11 (`\label{zi}`, ll. 962–971): `basisAdjAlgebraDistMatrixFam`,
  `weaklyDistanceRegularCFG_tfae`, `isWeaklyDistanceRegularCFG_iff_exists_real_poly`,
  `isWeaklyDistanceRegularCFG_iff_adjAlgebra_eq_distSpan`, `isWeaklyDistanceRegularCFG_iff_basis`.
- Prop. 2.12 (`\label{zj}`, ll. 977–981): `isStarNormal_iff_damerell_of_weaklyDistanceRegularCFG`,
  `isStarNormal_iff_damerell_of_isWeaklyDistanceRegularCFG`.
- Prop. 3.1 (`\label{eJ}`, ll. 1099–1146):
  `isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_mem_adjAlgebra`,
  `isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_aeval`.
- Lemma 3.2 (`\label{eK}`, ll. 1155–1163): `exists_real_poly_distMatrix_two_of_regular`,
  `exists_real_poly_distMatrix_two_of_diam_two`.
- Prop. 3.3 (`\label{Cg}`, ll. 1171–1235): `mul_adjMatrix_coeff_eq_card`,
  `mul_adjMatrix_coeff_eq_zero_of_gt`, `mul_adjMatrix_coeff_ne_zero_of_eq_succ`,
  `exists_real_poly_distMatrixFam_of_mul_adjMatrix`, `exists_poly_distMatrixFam_of_mul_adjMatrix`,
  `distMatrixFam_comm_of_mul_adjMatrix`.
- Cor. 3.4 (`\label{eF}`, ll. 1245–1279): `adjAlgebra_eq_distSpan_of_mul_adjMatrix_mem`,
  `intersection_numbers_of_mul_adjMatrix_mem`.
- Prop. 3.5 (`\label{eL}`, ll. 1287–1318):
  `numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem`,
  `numDistinctEigenvalues_eq_diam_add_one_of_transpose_mem_and_mul`,
  `transpose_distMatrixFam_mem_range_of_transpose_mem_and_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2404_03910

private lemma sum_smul_apply_of_apply_eq_one_gen {X I : Type*} [Fintype I]
    {B : I → Matrix X X ℂ} (hzo : ∀ i, AssociationScheme.IsZeroOneMatrix (B i))
    (hsum : ∑ i, B i = AssociationScheme.allOnes X ℂ)
    (c : I → ℂ) {k : I} {x y : X} (hk : B k x y = 1) :
    (∑ m, c m • B m) x y = c k := by
  classical
  rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [hk]
  · intro m _ hmk
    simp [AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes hzo hsum hk hmk]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))

private lemma sum_smul_distMatrixFam_apply {X : Type*} {G : Digraph X}
    (hsum : ∑ h : Fin (G.diam + 1), distMatrixFam G h = AssociationScheme.allOnes X ℂ)
    (c : Fin (G.diam + 1) → ℂ) (k : Fin (G.diam + 1)) {x y : X} (hxy : G.dist x y = k.1) :
    (∑ h : Fin (G.diam + 1), c h • distMatrixFam G h) x y = c k :=
  sum_smul_apply_of_apply_eq_one_gen
    (fun h ↦ by rw [distMatrixFam_apply]; exact isZeroOneMatrix_distMatrix G h.1)
    hsum c (by rw [distMatrixFam_apply, distMatrix_apply_of_dist_eq hxy])

private lemma sum_fin_eq_sum_range_of_gt_eq_zero {M : Type*} [AddCommMonoid M]
    {D m : ℕ} (hm : m < D) (f : Fin D → M) (g : ℕ → M) (hfg : ∀ i : Fin D, f i = g i.1)
    (hf : ∀ i : Fin D, m < i.1 → f i = 0) :
    (∑ i : Fin D, f i) = ∑ k ∈ Finset.range (m + 1), g k := by
  rw [Finset.sum_congr rfl fun i _ ↦ hfg i, Fin.sum_univ_eq_sum_range g,
    ← Finset.sum_subset (Finset.range_mono hm)]
  intro k hk hnot
  have hle : m + 1 ≤ k := Nat.le_of_not_lt (by simpa using hnot)
  have hkD : k < D := Finset.mem_range.mp hk
  rw [← hfg ⟨k, hkD⟩]
  exact hf ⟨k, hkD⟩ hle

private lemma real_poly_step {X : Type*} [Fintype X] [DecidableEq X]
    {A : Matrix X X ℂ} {k : ℕ} {base : ℝ[X]} (hbase : base.degree = (k : WithBot ℕ))
    (M : ℕ → Matrix X X ℂ) (a : ℕ → ℝ) (q : ℕ → ℝ[X])
    (hq_deg : ∀ r < k, (q r).degree = (r : WithBot ℕ))
    (hq_ae : ∀ r < k, M r = Polynomial.aeval A ((q r).map (algebraMap ℝ ℂ)))
    {c : ℝ} (hc : c ≠ 0)
    (hrel : Polynomial.aeval A (base.map (algebraMap ℝ ℂ)) =
      (∑ r ∈ Finset.range k, (a r : ℂ) • M r) + (c : ℂ) • M k) :
    ∃ p : ℝ[X], p.degree = (k : WithBot ℕ) ∧
      M k = Polynomial.aeval A (p.map (algebraMap ℝ ℂ)) := by
  let S : ℝ[X] := ∑ r ∈ Finset.range k, Polynomial.C (a r) * q r
  have hS_deg : S.degree < (k : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun r hr ↦ ?_
    have hrk := Finset.mem_range.mp hr
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    calc _ ≤ 0 + (r : WithBot ℕ) := add_le_add Polynomial.degree_C_le (hq_deg r hrk).le
      _ = (r : WithBot ℕ) := zero_add _
      _ < (k : WithBot ℕ) := WithBot.coe_lt_coe.mpr hrk
  have hS_ae : Polynomial.aeval A (S.map (algebraMap ℝ ℂ)) =
      ∑ r ∈ Finset.range k, (a r : ℂ) • M r := by
    simp only [S, Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      ← hq_ae r (Finset.mem_range.mp hr)]
    rfl
  refine ⟨Polynomial.C c⁻¹ * (base - S), ?_, ?_⟩
  · rw [Polynomial.degree_C_mul (inv_ne_zero hc),
      Polynomial.degree_sub_eq_left_of_degree_lt (hbase ▸ hS_deg), hbase]
  · have hdiff : Polynomial.aeval A (base.map (algebraMap ℝ ℂ)) -
        Polynomial.aeval A (S.map (algebraMap ℝ ℂ)) = (c : ℂ) • M k := by
      rw [hS_ae, hrel, add_sub_cancel_left]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, map_mul,
      Polynomial.aeval_C, map_sub, hdiff, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, show algebraMap ℝ ℂ c⁻¹ = ((c : ℂ))⁻¹ by push_cast; rfl,
      inv_mul_cancel₀ (by exact_mod_cast hc), one_smul]

private lemma tfae_four {P₁ P₂ P₃ P₄ : Prop}
    (h12 : P₁ → P₂) (h23 : P₂ → P₃) (h34 : P₃ → P₄) (h41 : P₄ → P₁) :
    [P₁, P₂, P₃, P₄].TFAE := by
  have h13 := h23 ∘ h12; have h14 := h34 ∘ h13; have h24 := h34 ∘ h23
  have h21 := h41 ∘ h24; have h31 := h41 ∘ h34; have h32 := h12 ∘ h31
  have h42 := h12 ∘ h41; have h43 := h23 ∘ h42
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) <;>
    first | exact Iff.rfl | exact ⟨h12, h21⟩ | exact ⟨h13, h31⟩ | exact ⟨h14, h41⟩ |
      exact ⟨h21, h12⟩ | exact ⟨h23, h32⟩ | exact ⟨h24, h42⟩ | exact ⟨h31, h13⟩ |
      exact ⟨h32, h23⟩ | exact ⟨h34, h43⟩ | exact ⟨h41, h14⟩ | exact ⟨h42, h24⟩ |
      exact ⟨h43, h34⟩

/-! ### Part 1: Digraphs Generating a Commutative Association Scheme -/

section GeneratesAssociationScheme

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- If the adjacency algebra of a digraph `G` on a nontrivial finite vertex set equals the
Bose–Mesner subalgebra of a commutative `d`-class association scheme, then `G` is strongly
connected and regular of some positive degree `k > 0`. -/
theorem generates_boseMesner_isStronglyConnected [Nontrivial X] {G : Digraph X} {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hB : IsCommAssociationScheme 0 B)
    (hgen : adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra) :
    G.IsStronglyConnected ∧ ∃ k : ℕ, 0 < k ∧ G.IsRegularOfDegree k := by
  obtain ⟨p, hp⟩ := mem_adjAlgebra_iff.mp
    (by rw [hgen]; exact hB.isAssociationScheme.allOnes_mem_boseMesnerSubmodule)
  exact (hoffman_mcandrew_iff G).mp ⟨p, hp.symm⟩

private lemma isStronglyConnected_of_generates_boseMesner {G : Digraph X} {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hB : IsCommAssociationScheme 0 B)
    (hgen : adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra) :
    G.IsStronglyConnected := by
  have _ : Nonempty X := hB.isAssociationScheme.nonempty_vertex
  rcases subsingleton_or_nontrivial X with _ | _
  · intro u v; obtain rfl : u = v := Subsingleton.elim u v; exact Relation.ReflTransGen.refl
  · exact (generates_boseMesner_isStronglyConnected hB hgen).1

/-- When `G` generates a commutative association scheme `(B_0, …, B_d)`, any two pairs `(z, y)`
and `(u, v)` with `B i z y = 1` and `B i u v = 1` have equal directed distance `G.dist z y =
G.dist u v`. -/
theorem dist_eq_of_boseMesner_basis_apply_eq_one {G : Digraph X} {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hB : IsCommAssociationScheme 0 B)
    (hgen : adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra)
    {i : Fin (d + 1)} {z y u v : X} (hzy : B i z y = 1) (huv : B i u v = 1) :
    G.dist z y = G.dist u v := by
  have hconn := isStronglyConnected_of_generates_boseMesner hB hgen
  have hA := hB.isAssociationScheme
  have hpow_eq : ∀ m : ℕ, ((G.adjMatrix ℂ) ^ m) z y = ((G.adjMatrix ℂ) ^ m) u v := fun m ↦ by
    obtain ⟨c, hc⟩ := hA.mem_boseMesnerSubalgebra_iff.mp
      (by rw [← hgen]; exact Subalgebra.pow_mem _ (adjMatrix_mem_adjAlgebra G) m)
    rw [hc, sum_smul_apply_of_apply_eq_one_gen hA.isZeroOneMatrix hA.sum_eq_allOnes c hzy,
      sum_smul_apply_of_apply_eq_one_gen hA.isZeroOneMatrix hA.sum_eq_allOnes c huv]
  have hle : ∀ a b a' b' : X,
      (∀ m : ℕ, ((G.adjMatrix ℂ) ^ m) a b = ((G.adjMatrix ℂ) ^ m) a' b') →
      G.dist a b ≤ G.dist a' b' := fun a b a' b' hpow ↦ by
    obtain ⟨p, _, hp⟩ := hconn.exists_isPath_length_eq_dist a' b'
    have hne : ((G.adjMatrix ℂ) ^ G.dist a' b') a' b' ≠ 0 :=
      (G.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk ℂ (G.dist a' b') a' b').mpr ⟨p, hp⟩
    rw [← hpow (G.dist a' b')] at hne
    obtain ⟨q, hq⟩ :=
      (G.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk ℂ (G.dist a' b') a b).mp hne
    exact hq ▸ hconn.dist_le_length q
  exact le_antisymm (hle z y u v hpow_eq) (hle u v z y fun m ↦ (hpow_eq m).symm)

/-- When `G` generates a commutative association scheme `(B_0, …, B_d)`, every distance-$i$ matrix
`distMatrix G i` belongs to the Bose–Mesner submodule of the scheme. -/
theorem distMatrix_mem_boseMesner_of_generates {G : Digraph X} {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hB : IsCommAssociationScheme 0 B)
    (hgen : adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra) (i : ℕ) :
    distMatrix G i ∈ hB.isAssociationScheme.boseMesnerSubmodule := by
  classical
  have hA := hB.isAssociationScheme
  let S : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun j ↦ ∃ x y : X, G.dist x y = i ∧ B j x y = 1
  have hEq : distMatrix G i = ∑ j ∈ S, B j := by
    ext u v
    obtain ⟨j₀, hj₀, _⟩ := hA.existsUnique_apply_eq_one u v
    have hzero : ∀ j : Fin (d + 1), j ≠ j₀ → B j u v = 0 := fun j hj ↦
      AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes
        hA.isZeroOneMatrix hA.sum_eq_allOnes hj₀ hj
    rw [Matrix.sum_apply]
    by_cases hdist : G.dist u v = i
    · have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, u, v, hdist, hj₀⟩
      rw [distMatrix_apply_of_dist_eq hdist, Finset.sum_eq_single j₀]
      · exact hj₀.symm
      · exact fun j _ hne ↦ hzero j hne
      · exact fun hnot ↦ absurd hj₀S hnot
    · have hj₀_not : j₀ ∉ S := fun hj₀S ↦ by
        obtain ⟨x, y, hxy, hBxy⟩ := (Finset.mem_filter.mp hj₀S).2
        exact hdist ((dist_eq_of_boseMesner_basis_apply_eq_one hB hgen hj₀ hBxy).trans hxy)
      rw [distMatrix_apply_of_dist_ne hdist, eq_comm]
      exact Finset.sum_eq_zero fun j hj ↦ hzero j fun heq ↦ hj₀_not (heq ▸ hj)
  rw [hEq]; exact Submodule.sum_mem _ fun j _ ↦ hA.apply_mem_boseMesnerSubmodule j

/-- Indexed distance-matrix corollary of `distMatrix_mem_boseMesner_of_generates`. -/
theorem distMatrixFam_mem_boseMesner_of_generates {G : Digraph X} {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hB : IsCommAssociationScheme 0 B)
    (hgen : adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra) (i : Fin (G.diam + 1)) :
    distMatrixFam G i ∈ hB.isAssociationScheme.boseMesnerSubmodule :=
  distMatrix_mem_boseMesner_of_generates hB hgen i.1

end GeneratesAssociationScheme

/-! ### Part 2: Weakly Distance-Regular Digraphs and Damerell's Condition -/

section WeaklyDistanceRegularCFG

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- In a finite nonempty strongly connected digraph, `(adjAlgebra G).toSubmodule = distSpan G` if
and only if `(distMatrixFam G)` forms a `ℂ`-basis of `adjAlgebra G`. -/
theorem basisAdjAlgebraDistMatrixFam [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) :
    (adjAlgebra G).toSubmodule = distSpan G ↔
      ∃ b : Module.Basis (Fin (G.diam + 1)) ℂ (adjAlgebra G),
        ∀ i : Fin (G.diam + 1), (b i : Matrix X X ℂ) = distMatrixFam G i := by
  refine ⟨fun heq ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · have hmem_adj : ∀ i : Fin (G.diam + 1), distMatrixFam G i ∈ adjAlgebra G := fun i ↦ by
      rw [← Subalgebra.mem_toSubmodule, heq]; exact distMatrixFam_mem_distSpan G i
    let v : Fin (G.diam + 1) → adjAlgebra G := fun i ↦ ⟨distMatrixFam G i, hmem_adj i⟩
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : ∑ i : Fin (G.diam + 1), c i • distMatrixFam G i = 0 := by
        simpa [v] using congr_arg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp (linearIndependent_distMatrixFam hconn) c hc'
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      rintro ⟨M, hM⟩ -
      have hM_sub : M ∈ (adjAlgebra G).toSubmodule := hM
      obtain ⟨c, hc⟩ := mem_distSpan_iff.mp (heq ▸ hM_sub)
      have hval : (⟨M, hM⟩ : adjAlgebra G) = ∑ i : Fin (G.diam + 1), c i • v i :=
        Subtype.ext (by simpa [v] using hc)
      rw [hval]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let b : Module.Basis (Fin (G.diam + 1)) ℂ (adjAlgebra G) := Module.Basis.mk hli hsp
    exact ⟨b, fun i ↦ by rw [Module.Basis.coe_mk]⟩
  · refine le_antisymm ?_ ?_
    · intro M hM
      have hcoe : ((∑ i : Fin (G.diam + 1), b.repr ⟨M, hM⟩ i • b i : adjAlgebra G) :
          Matrix X X ℂ) = ∑ i : Fin (G.diam + 1), b.repr ⟨M, hM⟩ i • (b i : Matrix X X ℂ) := by
        simp [-Module.Basis.sum_repr]
      simp_rw [hb] at hcoe
      rw [b.sum_repr ⟨M, hM⟩] at hcoe
      exact mem_distSpan_iff.mpr ⟨fun i ↦ b.repr ⟨M, hM⟩ i, hcoe⟩
    · rw [distSpan_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [← hb i]; exact (b i).2

private lemma exists_real_poly_distMatrix_of_weaklyDistanceRegularCFG [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hw : IsWeaklyDistanceRegularCFG G) :
    ∃ p : Fin (G.diam + 1) → ℝ[X], ∀ i : Fin (G.diam + 1),
      (p i).degree = (i.1 : WithBot ℕ) ∧
      distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) ((p i).map (algebraMap ℝ ℂ)) := by
  obtain ⟨w, hw⟩ := hw
  let A := G.adjMatrix ℂ
  have hpow : ∀ ℓ : Fin (G.diam + 1),
      A ^ ℓ.1 = ∑ h : Fin (G.diam + 1), (w ℓ h : ℂ) • distMatrixFam G h := fun ℓ ↦ by
    ext x y
    rw [adjMatrix_pow_apply_eq_walk_card]
    let h₀ : Fin (G.diam + 1) := ⟨G.dist x y, Nat.lt_succ_of_le (hconn.dist_le_diam x y)⟩
    rw [hw ℓ h₀ x y rfl, sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) _ h₀ rfl]
  have hw_zero : ∀ ℓ h : Fin (G.diam + 1), ℓ.1 < h.1 → w ℓ h = 0 := fun ℓ h hlt ↦ by
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
    rw [← hw ℓ h x y hxy]
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hdist : h.1 ≤ ℓ.1 :=
      hxy ▸ ((Digraph.mem_finsetWalkLength_iff).mp hp) ▸ hconn.dist_le_length p
    omega
  have hw_diag : ∀ ℓ : Fin (G.diam + 1), 0 < w ℓ ℓ := fun ℓ ↦ by
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ ℓ.2)
    obtain ⟨p, _, hp⟩ := hconn.exists_isPath_length_eq_dist x y
    rw [← hw ℓ ℓ x y hxy]
    exact Finset.card_pos.mpr ⟨p, (Digraph.mem_finsetWalkLength_iff).mpr (hp.trans hxy)⟩
  have hbuild : ∀ m : ℕ, m < G.diam + 1 →
      ∃ p : ℝ[X], p.degree = (m : WithBot ℕ) ∧
        distMatrix G m = Polynomial.aeval A (p.map (algebraMap ℝ ℂ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases eq_or_ne m 0 with rfl | hm0
      · refine ⟨1, Polynomial.degree_one, ?_⟩
        rw [distMatrix_zero hconn, Polynomial.map_one, map_one]
      · choose q₀ hq_deg hq_ae using fun k (hk : k < m) ↦ ih k hk (by omega)
        let q : ℕ → ℝ[X] := fun k ↦ if hk : k < m then q₀ k hk else 0
        let ℓ : Fin (G.diam + 1) := ⟨m, hm⟩
        let a : ℕ → ℝ := fun k ↦ if hk : k < G.diam + 1 then (w ℓ ⟨k, hk⟩ : ℝ) else 0
        have ha_eq : ∀ k (hkD : k < G.diam + 1), (a k : ℂ) = (w ℓ ⟨k, hkD⟩ : ℂ) :=
          fun k hkD ↦ by dsimp [a]; rw [dite_eq_left hkD]; rfl
        have hsum_split :
            A ^ m = (∑ k ∈ Finset.range m, (a k : ℂ) • distMatrix G k) +
              (w ℓ ℓ : ℂ) • distMatrix G m := by
          have hpm := hpow ℓ
          rw [sum_fin_eq_sum_range_of_gt_eq_zero hm _ (fun k ↦ (a k : ℂ) • distMatrix G k)
            (fun k ↦ by dsimp [a]; split_ifs <;> [rfl; exact absurd k.2 (by assumption)])
            (fun k hk ↦ by rw [hw_zero ℓ k (by dsimp [ℓ]; omega), Nat.cast_zero, zero_smul]),
            Finset.sum_range_succ, ha_eq m hm] at hpm
          exact hpm
        exact real_poly_step (Polynomial.degree_X_pow m) (distMatrix G) a q
          (fun k hk ↦ by dsimp [q]; rw [dite_eq_left hk]; exact hq_deg k hk)
          (fun k hk ↦ by dsimp [q]; rw [dite_eq_left hk]; exact hq_ae k hk)
          (Nat.cast_ne_zero.mpr (hw_diag ℓ).ne') (by simpa using hsum_split)
  choose p hp_deg hp_ae using fun i : Fin (G.diam + 1) ↦ hbuild i.1 i.2
  exact ⟨p, fun i ↦ ⟨hp_deg i, hp_ae i⟩⟩

private lemma adjAlgebra_eq_distSpan_of_degree_eq_polys [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p : Fin (G.diam + 1) → ℂ[X]}
    (hp_deg : ∀ i : Fin (G.diam + 1), (p i).degree = (i.1 : WithBot ℕ))
    (hp_ae : ∀ i : Fin (G.diam + 1), distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) (p i)) :
    (adjAlgebra G).toSubmodule = distSpan G := by
  let A := G.adjMatrix ℂ
  have hle : distSpan G ≤ (adjAlgebra G).toSubmodule := by
    rw [distSpan_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact mem_adjAlgebra_iff.mpr ⟨p i, (hp_ae i).symm⟩
  rcases subsingleton_or_nontrivial X with hsub | _
  · have hA0 : A = 0 := by
      ext u v; obtain rfl : u = v := Subsingleton.elim u v
      exact G.adjMatrix_apply_of_not_adj (hloop u)
    refine le_antisymm ?_ hle; intro M hM; obtain ⟨q, rfl⟩ := mem_adjAlgebra_iff.mp hM
    have hq_eq : Polynomial.aeval A q = q.coeff 0 • distMatrixFam G 0 := by
      rw [hA0, Polynomial.aeval_eq_sum_range, Finset.sum_eq_single 0]
      · rw [pow_zero, distMatrixFam_apply, show (0 : Fin (G.diam + 1)).1 = 0 by simp,
          distMatrix_zero hconn]
      · exact fun m _ hm0 ↦ by rw [zero_pow hm0, smul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
    rw [hq_eq]; exact Submodule.smul_mem _ _ (distMatrixFam_mem_distSpan G 0)
  · let iTop : Fin (G.diam + 1) := ⟨G.diam, Nat.lt_succ_self G.diam⟩
    let P : ℂ[X] := ∑ i : Fin (G.diam + 1), p i
    have hP_ae : AssociationScheme.allOnes X ℂ = Polynomial.aeval A P := by
      rw [← sum_distMatrixFam hconn, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hp_ae i
    have hP_deg : P.natDegree = G.diam := by
      let S_rest : ℂ[X] := ∑ i ∈ Finset.univ.erase iTop, p i
      have hrest_lt : S_rest.degree < (p iTop).degree := by
        rw [hp_deg iTop]; refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe G.diam)).mpr fun i hi ↦ ?_; rw [hp_deg i]
        have hval_ne : i.1 ≠ G.diam := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
        exact Nat.cast_lt.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hval_ne)
      have hP_eq : P = p iTop + S_rest := by
        dsimp [P, S_rest]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iTop)]
      exact Polynomial.natDegree_eq_of_degree_eq_some
        (by rw [hP_eq, Polynomial.degree_add_eq_left_of_degree_lt hrest_lt, hp_deg iTop])
    obtain ⟨_, k, _, hreg⟩ := (hoffman_mcandrew_iff G).mp ⟨P, hP_ae⟩
    obtain ⟨hμ_fac, hs_ne, _, hmin⟩ := hoffman_mcandrew_min_poly hconn hreg
    let s := minpoly ℂ A /ₘ (Polynomial.X - Polynomial.C (k : ℂ))
    have hs0 : s ≠ 0 := fun h0 ↦
      hs_ne (by change Polynomial.eval (k : ℂ) s = 0; rw [h0, Polynomial.eval_zero])
    have hh_eq_s : (hoffmanPoly G k).natDegree = s.natDegree := by
      have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      rw [hoffmanPoly_def, Polynomial.natDegree_C_mul (div_ne_zero hcard_ne hs_ne)]
    have hμ_nat : (minpoly ℂ A).natDegree ≤ G.diam + 1 := by
      have hh_le : (hoffmanPoly G k).natDegree ≤ G.diam := hP_deg ▸ (hmin P hP_ae).1
      rw [hμ_fac, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hs0,
        Polynomial.natDegree_X_sub_C, ← hh_eq_s]; omega
    let pows : Fin (G.diam + 1) → Matrix X X ℂ := fun i ↦ A ^ i.1
    have hadj_le : (adjAlgebra G).toSubmodule ≤ Submodule.span ℂ (Set.range pows) := by
      intro M hM; obtain ⟨q, rfl⟩ := mem_adjAlgebra_iff.mp hM; let r : ℂ[X] := q %ₘ minpoly ℂ A
      have hmon : (minpoly ℂ A).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral A)
      have hae_r : Polynomial.aeval A q = Polynomial.aeval A r := by
        have hq : q = r + minpoly ℂ A * (q /ₘ minpoly ℂ A) := by
          linear_combination -(Polynomial.modByMonic_eq_sub_mul_div q (minpoly ℂ A))
        conv_lhs => rw [hq, map_add, map_mul, minpoly.aeval ℂ A, zero_mul, add_zero]
      rw [hae_r]; rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0]
      · have hr_deg : r.degree < ((minpoly ℂ A).natDegree : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree hmon.ne_zero]
          exact Polynomial.degree_modByMonic_lt q hmon
        have hr_nat : r.natDegree < G.diam + 1 :=
          lt_of_lt_of_le ((Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hr_deg) hμ_nat
        rw [Polynomial.aeval_eq_sum_range]
        exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hr_nat⟩, rfl⟩)
    have hfin_adj : Module.finrank ℂ (adjAlgebra G).toSubmodule ≤ G.diam + 1 :=
      calc Module.finrank ℂ (adjAlgebra G).toSubmodule
          ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range pows)) := Submodule.finrank_mono hadj_le
        _ ≤ (Set.range pows).toFinset.card := finrank_span_le_card (Set.range pows)
        _ ≤ Fintype.card (Fin (G.diam + 1)) := by
            rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = G.diam + 1 := Fintype.card_fin _
    rw [← finrank_distSpan hconn] at hfin_adj
    exact (Submodule.eq_of_le_of_finrank_le hle hfin_adj).symm

/-- **Comellas–Fiol–Gimbert–Mitjana characterizations**: on a finite nonempty loopless strongly
connected digraph `G`, the four conditions—weak distance-regularity, each `distMatrixFam G i`
being a polynomial of exact degree `i` in `G.adjMatrix ℂ`, equality `(adjAlgebra G).toSubmodule =
distSpan G`, and constancy of `|outSphere G i u ∩ inSphere G j v|` in terms of `G.dist u v`—are
mutually equivalent. -/
theorem weaklyDistanceRegularCFG_tfae [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    [ IsWeaklyDistanceRegularCFG G,
      ∃ p : Fin (G.diam + 1) → ℂ[X], ∀ i : Fin (G.diam + 1),
        (p i).degree = (i.1 : WithBot ℕ) ∧
        distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) (p i),
      (adjAlgebra G).toSubmodule = distSpan G,
      ∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ (i j h : Fin (G.diam + 1)) (u v : X), G.dist u v = h.1 →
          Nat.card ↥(outSphere G i.1 u ∩ inSphere G j.1 v) = pInt h i j ].TFAE := by
  refine tfae_four ?_ ?_ ?_ ?_
  · intro hw; obtain ⟨p, hp⟩ := exists_real_poly_distMatrix_of_weaklyDistanceRegularCFG hconn hw
    refine ⟨fun i ↦ (p i).map (algebraMap ℝ ℂ), fun i ↦ ?_⟩
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact hp i
  · rintro ⟨p, hp⟩
    exact adjAlgebra_eq_distSpan_of_degree_eq_polys hloop hconn
      (fun i ↦ (hp i).1) (fun i ↦ (hp i).2)
  · intro heq
    have hmem_adj : ∀ i : Fin (G.diam + 1), distMatrixFam G i ∈ adjAlgebra G := fun i ↦ by
      rw [← Subalgebra.mem_toSubmodule, heq]; exact distMatrixFam_mem_distSpan G i
    have hmul_mem : ∀ i j : Fin (G.diam + 1),
        distMatrixFam G i * distMatrixFam G j ∈ distSpan G := fun i j ↦ by
      rw [← heq]; exact (adjAlgebra G).mul_mem (hmem_adj i) (hmem_adj j)
    choose c hc using fun i j ↦ mem_distSpan_iff.mp (hmul_mem i j)
    choose x₀ y₀ hxy₀ using fun h : Fin (G.diam + 1) ↦
      exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
    refine ⟨fun h i j ↦ Nat.card ↥(outSphere G i.1 (x₀ h) ∩ inSphere G j.1 (y₀ h)),
      fun i j h u v huv ↦ Nat.cast_injective (R := ℂ) ?_⟩
    rw [← mul_distMatrix_apply_eq_card, ← mul_distMatrix_apply_eq_card]
    change (distMatrixFam G i * distMatrixFam G j) u v =
      (distMatrixFam G i * distMatrixFam G j) (x₀ h) (y₀ h)
    rw [hc i j, sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) (c i j) h huv,
      sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) (c i j) h (hxy₀ h)]
  · rintro ⟨pInt, hpInt⟩
    have hmul_span : ∀ i j : Fin (G.diam + 1),
        distMatrixFam G i * distMatrixFam G j ∈ distSpan G := fun i j ↦ by
      refine mem_distSpan_iff.mpr ⟨fun h ↦ (pInt h i j : ℂ), ?_⟩; ext u v
      let h₀ : Fin (G.diam + 1) := ⟨G.dist u v, Nat.lt_succ_of_le (hconn.dist_le_diam u v)⟩
      change (distMatrix G i.1 * distMatrix G j.1) u v = _
      rw [mul_distMatrix_apply_eq_card, hpInt i j h₀ u v rfl,
        sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) (fun h ↦ (pInt h i j : ℂ)) h₀ rfl]
    have hmul_closed : ∀ M N : Matrix X X ℂ, M ∈ distSpan G → N ∈ distSpan G →
        M * N ∈ distSpan G := fun M N hM hN ↦ by
      obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM; obtain ⟨d, rfl⟩ := mem_distSpan_iff.mp hN
      rw [Finset.sum_mul]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hmul_span i j))
    have hA_mem : G.adjMatrix ℂ ∈ distSpan G := by
      rcases subsingleton_or_nontrivial X with _ | _
      · have hA0 : G.adjMatrix ℂ = 0 := by
          ext u v; obtain rfl : u = v := Subsingleton.elim u v
          exact G.adjMatrix_apply_of_not_adj (hloop u)
        rw [hA0]; exact (distSpan G).zero_mem
      · rw [← distMatrix_one hloop hconn]; exact distMatrix_mem_distSpan (one_le_diam hconn)
    have hpow_mem : ∀ m : ℕ, (G.adjMatrix ℂ) ^ m ∈ distSpan G := fun m ↦ by
      induction m with
      | zero =>
        rw [pow_zero, ← distMatrix_zero hconn]; exact distMatrix_mem_distSpan (Nat.zero_le _)
      | succ m ih => rw [pow_succ]; exact hmul_closed _ _ ih hA_mem
    choose x₀ y₀ hxy₀ using fun h : Fin (G.diam + 1) ↦
      exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
    refine ⟨fun ℓ h ↦ #(G.finsetWalkLength ℓ.1 (x₀ h) (y₀ h)),
      fun ℓ h x y hxy ↦ Nat.cast_injective (R := ℂ) ?_⟩
    obtain ⟨c, hc⟩ := mem_distSpan_iff.mp (hpow_mem ℓ.1)
    rw [← adjMatrix_pow_apply_eq_walk_card, ← adjMatrix_pow_apply_eq_walk_card, hc,
      sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) c h hxy,
      sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) c h (hxy₀ h)]

/-- Real-polynomial equivalence for weak distance-regularity. -/
theorem isWeaklyDistanceRegularCFG_iff_exists_real_poly [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsWeaklyDistanceRegularCFG G ↔
      ∃ p : Fin (G.diam + 1) → ℝ[X], ∀ i : Fin (G.diam + 1),
        (p i).degree = (i.1 : WithBot ℕ) ∧
        distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) ((p i).map (algebraMap ℝ ℂ)) := by
  refine ⟨exists_real_poly_distMatrix_of_weaklyDistanceRegularCFG hconn, fun ⟨p, hp⟩ ↦ ?_⟩
  have ht := (weaklyDistanceRegularCFG_tfae hloop hconn).out 2 1
  refine ht.mp ⟨fun i ↦ (p i).map (algebraMap ℝ ℂ), fun i ↦ ?_⟩
  rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  exact hp i

/-- Equivalence between `IsWeaklyDistanceRegularCFG G` and `(adjAlgebra G).toSubmodule =
distSpan G`. -/
theorem isWeaklyDistanceRegularCFG_iff_adjAlgebra_eq_distSpan [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsWeaklyDistanceRegularCFG G ↔ (adjAlgebra G).toSubmodule = distSpan G :=
  (weaklyDistanceRegularCFG_tfae hloop hconn).out 1 3

/-- Equivalence between `IsWeaklyDistanceRegularCFG G` and `(distMatrixFam G)` forming a basis of
`adjAlgebra G`. -/
theorem isWeaklyDistanceRegularCFG_iff_basis [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsWeaklyDistanceRegularCFG G ↔
      ∃ b : Module.Basis (Fin (G.diam + 1)) ℂ (adjAlgebra G),
        ∀ i : Fin (G.diam + 1), (b i : Matrix X X ℂ) = distMatrixFam G i :=
  (isWeaklyDistanceRegularCFG_iff_adjAlgebra_eq_distSpan hloop hconn).trans
    (basisAdjAlgebraDistMatrixFam hconn)

/-- On a loopless strongly connected digraph satisfying `(adjAlgebra G).toSubmodule = distSpan G`,
the adjacency matrix `G.adjMatrix ℂ` is normal if and only if `G` is distance-regular in the sense
of Damerell. -/
theorem isStarNormal_iff_damerell_of_weaklyDistanceRegularCFG {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (hw : (adjAlgebra G).toSubmodule = distSpan G) :
    IsStarNormal (G.adjMatrix ℂ) ↔ IsDamerellDistanceRegular G := by
  rcases isEmpty_or_nonempty X with hE | _
  · refine ⟨fun _ ↦ ⟨fun _ _ ↦ 0, fun _ _ x ↦ hE.elim x⟩, fun _ ↦ ⟨?_⟩⟩; ext x; exact hE.elim x
  · have hA_tr : (G.adjMatrix ℂ)ᴴ = (G.adjMatrix ℂ)ᵀ := by
      rw [Digraph.adjMatrix_conjTranspose, Digraph.adjMatrix_transpose]
    have hcard_eq : ∀ (j : Fin (G.diam + 1)) (x y : X),
        (distMatrixFam G j * (G.adjMatrix ℂ)ᵀ) x y =
          (Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) : ℂ) := fun j x y ↦ by
      change (distMatrix G j.1 * (G.adjMatrix ℂ)ᵀ) x y = _
      rw [← distMatrix_one hloop hconn, distMatrix_mul_transpose_apply_eq_card,
        outSphere_one hloop hconn y, Set.inter_comm]
    refine ⟨fun hnorm ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · obtain ⟨p, hp⟩ := (isStarNormal_iff_conjTranspose_eq_aeval (G.adjMatrix ℂ)).mp hnorm
      have hAtr_mem : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G :=
        hA_tr ▸ mem_adjAlgebra_iff.mpr ⟨p, hp.symm⟩
      have hmul_span : ∀ j : Fin (G.diam + 1),
          distMatrixFam G j * (G.adjMatrix ℂ)ᵀ ∈ distSpan G := fun j ↦ by
        have hmem_j : distMatrixFam G j ∈ adjAlgebra G := by
          rw [← Subalgebra.mem_toSubmodule, hw]; exact distMatrixFam_mem_distSpan G j
        rw [← hw]; exact (adjAlgebra G).mul_mem hmem_j hAtr_mem
      choose c hc using fun j ↦ mem_distSpan_iff.mp (hmul_span j)
      choose x₀ y₀ hxy₀ using fun i : Fin (G.diam + 1) ↦
        exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ i.2)
      refine ⟨fun i j ↦ Nat.card ↥(G.outNeighborSet (y₀ i) ∩ outSphere G j.1 (x₀ i)),
        fun i j x y hy ↦ Nat.cast_injective (R := ℂ) ?_⟩
      rw [← hcard_eq j x y, ← hcard_eq j (x₀ i) (y₀ i), hc j,
        sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) (c j) i (mem_outSphere_iff.mp hy),
        sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) (c j) i (hxy₀ i)]
    · have hAtr_span : (G.adjMatrix ℂ)ᵀ ∈ distSpan G := by
        refine mem_distSpan_iff.mpr ⟨fun i ↦ (b i 0 : ℂ), ?_⟩; ext x y
        let i₀ : Fin (G.diam + 1) := ⟨G.dist x y, Nat.lt_succ_of_le (hconn.dist_le_diam x y)⟩
        have hmul0 : (distMatrixFam G 0 * (G.adjMatrix ℂ)ᵀ) x y = (G.adjMatrix ℂ)ᵀ x y := by
          change (distMatrix G 0 * (G.adjMatrix ℂ)ᵀ) x y = _
          rw [distMatrix_zero hconn, Matrix.one_mul]
        rw [← hmul0, hcard_eq 0 x y, hb i₀ 0 x y (mem_outSphere_iff.mpr rfl),
          sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) (fun i ↦ (b i 0 : ℂ)) i₀ rfl]
      rw [← hw] at hAtr_span; obtain ⟨p, hp⟩ := mem_adjAlgebra_iff.mp hAtr_span
      exact (isStarNormal_iff_conjTranspose_eq_aeval (G.adjMatrix ℂ)).mpr ⟨p, hA_tr.trans hp.symm⟩

omit [DecidableEq X] in
/-- Damerell normality equivalence stated directly under `IsWeaklyDistanceRegularCFG G`. -/
theorem isStarNormal_iff_damerell_of_isWeaklyDistanceRegularCFG [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) (hw : IsWeaklyDistanceRegularCFG G) :
    IsStarNormal (G.adjMatrix ℂ) ↔ IsDamerellDistanceRegular G := by
  classical
  exact isStarNormal_iff_damerell_of_weaklyDistanceRegularCFG hloop hconn
    ((isWeaklyDistanceRegularCFG_iff_adjAlgebra_eq_distSpan hloop hconn).mp hw)

end WeaklyDistanceRegularCFG

/-! ### Part 3: Algebraic Properties of Distance-$i$ Matrices -/

section AlgebraicPropertiesOfDistanceMatrices

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- If `(G.adjMatrix ℂ)ᵀ` belongs to `{A_0, …, A_D}` and every `distMatrixFam G i` belongs to
`adjAlgebra G`, then `G.adjMatrix ℂ` is normal, `adjAlgebra G` has complex dimension equal to the
number of distinct eigenvalues `d + 1`, and `adjAlgebra G` is spanned by `{I, A, …, A^d}`. -/
theorem isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_mem_adjAlgebra {G : Digraph X}
    (htr : (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G))
    (hmem : ∀ i : Fin (G.diam + 1), distMatrixFam G i ∈ adjAlgebra G) :
    IsStarNormal (G.adjMatrix ℂ) ∧
      Module.finrank ℂ (adjAlgebra G) = numDistinctEigenvalues (G.adjMatrix ℂ) ∧
      (adjAlgebra G).toSubmodule =
        Submodule.span ℂ
          ((fun h : ℕ ↦ (G.adjMatrix ℂ) ^ h) ''
            Set.Iic (numDistinctEigenvalues (G.adjMatrix ℂ) - 1)) := by
  let A := G.adjMatrix ℂ
  have hnorm : IsStarNormal A := by
    obtain ⟨i, hi⟩ := htr
    have hAh_mem : Aᴴ ∈ adjAlgebra G := by
      have hA_tr : Aᴴ = Aᵀ := by
        simp [A, Digraph.adjMatrix_conjTranspose, Digraph.adjMatrix_transpose]
      rw [hA_tr, ← hi]; exact hmem i
    obtain ⟨p, hp⟩ := mem_adjAlgebra_iff.mp hAh_mem
    exact (isStarNormal_iff_conjTranspose_eq_aeval A).mpr ⟨p, hp.symm⟩
  have hfin : Module.finrank ℂ (adjAlgebra G) = numDistinctEigenvalues A := by
    rw [adjAlgebra_def, finrank_adjoin_normal A, numDistinctEigenvalues_def, specFinset_def]
  refine ⟨hnorm, hfin, ?_⟩
  rcases isEmpty_or_nonempty X with hE | _
  · refine le_antisymm (fun M _ ↦ ?_) (Submodule.span_le.mpr ?_)
    · have hM0 : M = 0 := Matrix.ext fun x ↦ hE.elim x
      rw [hM0]; exact Submodule.zero_mem _
    · rintro _ ⟨h, _, rfl⟩; exact Subalgebra.pow_mem _ (adjMatrix_mem_adjAlgebra G) h
  · let d : ℕ := numDistinctEigenvalues A - 1
    have hpos : 0 < numDistinctEigenvalues A := Finset.card_pos.mpr (specFinset_nonempty A)
    have hd : A.charpoly.roots.toFinset.card = d + 1 := by
      rw [← specFinset_def, ← numDistinctEigenvalues_def]; omega
    let b := basisAdjoinNormalPow A d hd
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro M hM
      let M' : Algebra.adjoin ℂ ({A} : Set (Matrix X X ℂ)) :=
        ⟨M, by simpa [adjAlgebra_def] using hM⟩
      have hcoe : ((∑ i : Fin (d + 1), b.repr M' i • b i :
          Algebra.adjoin ℂ ({A} : Set (Matrix X X ℂ))) : Matrix X X ℂ) =
          ∑ i : Fin (d + 1), b.repr M' i • A ^ (i : ℕ) := by simp [b, -Module.Basis.sum_repr]
      rw [b.sum_repr M'] at hcoe; change M = _ at hcoe; rw [hcoe]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i.1, Nat.lt_succ_iff.mp i.2, rfl⟩)
    · rintro _ ⟨h, _, rfl⟩; exact Subalgebra.pow_mem _ (adjMatrix_mem_adjAlgebra G) h

/-- Real-polynomial hypothesis version of
`isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_mem_adjAlgebra`. -/
theorem isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_aeval {G : Digraph X}
    (htr : (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G))
    (hpoly : ∀ i : Fin (G.diam + 1), ∃ p : ℝ[X],
      distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) (p.map (algebraMap ℝ ℂ))) :
    IsStarNormal (G.adjMatrix ℂ) ∧
      Module.finrank ℂ (adjAlgebra G) = numDistinctEigenvalues (G.adjMatrix ℂ) ∧
      (adjAlgebra G).toSubmodule =
        Submodule.span ℂ
          ((fun h : ℕ ↦ (G.adjMatrix ℂ) ^ h) ''
            Set.Iic (numDistinctEigenvalues (G.adjMatrix ℂ) - 1)) :=
  isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_mem_adjAlgebra htr fun i ↦
    let ⟨p, hp⟩ := hpoly i; mem_adjAlgebra_iff.mpr ⟨p.map (algebraMap ℝ ℂ), hp.symm⟩

omit [Fintype X] [DecidableEq X] in
private lemma nontrivial_of_diam_eq_two {G : Digraph X} (hdiam : G.diam = 2) : Nontrivial X := by
  by_contra hnot; have hsub : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnot
  have he : G.ediam = 0 := by
    rw [Digraph.ediam_def]; refine le_antisymm (iSup_le fun u ↦ iSup_le fun v ↦ ?_) bot_le
    obtain rfl : u = v := Subsingleton.elim u v; simp
  have h0 : G.diam = 0 := by simp [Digraph.diam_def, he]
  omega

private lemma map_starRingEnd_aeval_adjMatrix (G : Digraph X) (q : ℂ[X]) :
    (Polynomial.aeval (G.adjMatrix ℂ) q).map (starRingEnd ℂ) =
      Polynomial.aeval (G.adjMatrix ℂ) (q.map (starRingEnd ℂ)) := by
  have hA : (G.adjMatrix ℂ).map (starRingEnd ℂ) = G.adjMatrix ℂ := by
    classical
    ext x y; simp only [Matrix.map_apply, Digraph.adjMatrix_apply]; split_ifs <;> simp
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  have hdeg : (q.map (starRingEnd ℂ)).natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg))]
  · ext x y
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, Polynomial.coeff_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
    have hpow : ((G.adjMatrix ℂ) ^ m).map (starRingEnd ℂ) = (G.adjMatrix ℂ) ^ m := by
      have hm := congr_arg (fun M : Matrix X X ℂ ↦ M ^ m) hA
      change ((starRingEnd ℂ).mapMatrix (G.adjMatrix ℂ)) ^ m = (G.adjMatrix ℂ) ^ m at hm
      rw [← map_pow] at hm; exact hm
    exact congr_fun (congr_fun hpow x) y
  · intro m hm hnot
    have hgt : (q.map (starRingEnd ℂ)).natDegree < m := by
      have := Finset.mem_range.mp hm
      have : ¬ m < (q.map (starRingEnd ℂ)).natDegree + 1 := by simpa using hnot
      omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma exists_real_poly_of_map_starRingEnd_eq (q : ℂ[X])
    (hq : q.map (starRingEnd ℂ) = q) :
    ∃ r : ℝ[X], r.map (algebraMap ℝ ℂ) = q := by
  refine ⟨∑ m ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff m).re * Polynomial.X ^ m, ?_⟩
  ext k; rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  have hcoeff : ∀ m : ℕ, (q.coeff m).im = 0 := fun m ↦ by
    have hcm := congr_arg (fun p : ℂ[X] ↦ p.coeff m) hq
    rw [Polynomial.coeff_map] at hcm; exact Complex.conj_eq_iff_im.mp hcm
  by_cases hk : k < q.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        Complex.coe_algebraMap]
      exact Complex.ext rfl (hcoeff k).symm
    · exact fun m _ hmk ↦ by simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hmk.symm]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot
  · have hk_gt : q.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt,
      map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmk : m ≠ k := fun heq ↦ hk (heq ▸ Finset.mem_range.mp hm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hmk.symm]

/-- For a loopless strongly connected `k`-regular digraph `G` of diameter `2`, `distMatrix G 2`
equals `p(G.adjMatrix ℂ)` for some real polynomial `p ∈ ℝ[X]`. -/
theorem exists_real_poly_distMatrix_two_of_regular {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) (hdiam : G.diam = 2)
    (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) :
    ∃ p : ℝ[X], distMatrix G 2 = Polynomial.aeval (G.adjMatrix ℂ) (p.map (algebraMap ℝ ℂ)) := by
  have _ : Nontrivial X := nontrivial_of_diam_eq_two hdiam
  obtain ⟨k, hk⟩ := hreg; obtain ⟨_, _, hJ_ae, hmin⟩ := hoffman_mcandrew_min_poly hconn hk
  let h : ℂ[X] := hoffmanPoly G k
  have hJ_conj : AssociationScheme.allOnes X ℂ =
      Polynomial.aeval (G.adjMatrix ℂ) (h.map (starRingEnd ℂ)) := by
    have hJ_map : (AssociationScheme.allOnes X ℂ).map (starRingEnd ℂ) =
        AssociationScheme.allOnes X ℂ := by ext x y; simp
    rw [← map_starRingEnd_aeval_adjMatrix, ← hJ_ae, hJ_map]
  obtain ⟨r, hr⟩ := exists_real_poly_of_map_starRingEnd_eq h
    ((hmin (h.map (starRingEnd ℂ)) hJ_conj).2 Polynomial.natDegree_map_le)
  have hsum2 : distMatrix G 0 + distMatrix G 1 + distMatrix G 2 =
      AssociationScheme.allOnes X ℂ := by
    have hs := sum_distMatrixFam hconn; simp_rw [distMatrixFam_apply] at hs
    rw [Fin.sum_univ_eq_sum_range (distMatrix G), hdiam] at hs
    simpa [Finset.sum_range_succ, add_assoc] using hs
  have hA2 : distMatrix G 2 = AssociationScheme.allOnes X ℂ - G.adjMatrix ℂ - 1 := by
    rw [← hsum2, distMatrix_zero hconn, distMatrix_one hloop hconn]; abel
  refine ⟨r - Polynomial.X - 1, ?_⟩
  rw [hA2, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    map_sub, map_sub, hr, ← hJ_ae, Polynomial.aeval_X, map_one]

/-- For a loopless strongly connected digraph `G` of diameter `2` satisfying
`(G.adjMatrix ℂ)ᵀ = distMatrix G 2` and `A *ᵥ 1 = A_2 *ᵥ 1 = k • 1`, `distMatrix G 2` is a real
polynomial in `G.adjMatrix ℂ`. -/
theorem exists_real_poly_distMatrix_two_of_diam_two {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) (hdiam : G.diam = 2)
    (htr : (G.adjMatrix ℂ)ᵀ = distMatrix G 2) {k : ℕ}
    (hA : G.adjMatrix ℂ *ᵥ (fun _ ↦ (1 : ℂ)) = (k : ℂ) • (fun _ ↦ (1 : ℂ)))
    (hA2 : distMatrix G 2 *ᵥ (fun _ ↦ (1 : ℂ)) = (k : ℂ) • (fun _ ↦ (1 : ℂ))) :
    ∃ p : ℝ[X], distMatrix G 2 = Polynomial.aeval (G.adjMatrix ℂ) (p.map (algebraMap ℝ ℂ)) := by
  have hreg : G.IsRegularOfDegree k := fun v ↦ by
    have hout : (G.outDegree v : ℂ) = (k : ℂ) := by
      simpa [Matrix.mulVec, dotProduct, G.sum_adjMatrix_row ℂ v] using congr_fun hA v
    have hin : (G.inDegree v : ℂ) = (k : ℂ) := by
      have hv := congr_fun hA2 v; rw [← htr] at hv
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, G.sum_adjMatrix_col ℂ v] using hv
    exact ⟨Nat.cast_injective hout, Nat.cast_injective hin⟩
  exact exists_real_poly_distMatrix_two_of_regular hloop hconn hdiam ⟨k, hreg⟩

omit [DecidableEq X] in
/-- When `distMatrixFam G i * G.adjMatrix ℂ = ∑ h, p1 i h • distMatrixFam G h`, each scalar
`p1 i h` equals `Nat.card ↥(outSphere G i.1 x ∩ inSphere G 1 y)` whenever `G.dist x y = h.1`. -/
theorem mul_adjMatrix_coeff_eq_card {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hp1 : ∀ i : Fin (G.diam + 1),
      distMatrixFam G i * G.adjMatrix ℂ = ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h)
    {i h : Fin (G.diam + 1)} {x y : X} (hxy : G.dist x y = h.1) :
    p1 i h = (Nat.card ↥(outSphere G i.1 x ∩ inSphere G 1 y) : ℂ) := by
  classical
  have hmul := congr_fun (congr_fun (hp1 i) x) y
  rw [sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) (p1 i) h hxy] at hmul
  rw [← hmul, distMatrixFam_apply, ← distMatrix_one hloop hconn, mul_distMatrix_apply_eq_card]

omit [DecidableEq X] in
/-- When `distMatrixFam G i * G.adjMatrix ℂ = ∑ h, p1 i h • distMatrixFam G h`, `p1 i j = 0`
whenever `i.1 + 1 < j.1`. -/
theorem mul_adjMatrix_coeff_eq_zero_of_gt [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hp1 : ∀ i : Fin (G.diam + 1),
      distMatrixFam G i * G.adjMatrix ℂ = ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h)
    {i j : Fin (G.diam + 1)} (hij : i.1 + 1 < j.1) :
    p1 i j = 0 := by
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ j.2)
  rw [mul_adjMatrix_coeff_eq_card hloop hconn hp1 hxy]
  have hempty : outSphere G i.1 x ∩ inSphere G 1 y = ∅ := by
    ext z; simp only [Set.mem_inter_iff, mem_outSphere_iff, mem_inSphere_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hxz hzy; have htri := hconn.dist_triangle x z y; omega
  simp [hempty]

omit [DecidableEq X] in
/-- When `distMatrixFam G i * G.adjMatrix ℂ = ∑ h, p1 i h • distMatrixFam G h`, `p1 i j ≠ 0`
whenever `j.1 = i.1 + 1`. -/
theorem mul_adjMatrix_coeff_ne_zero_of_eq_succ [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hp1 : ∀ i : Fin (G.diam + 1),
      distMatrixFam G i * G.adjMatrix ℂ = ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h)
    {i j : Fin (G.diam + 1)} (hij : j.1 = i.1 + 1) :
    p1 i j ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ j.2)
  rw [mul_adjMatrix_coeff_eq_card hloop hconn hp1 hxy, ne_eq, Nat.cast_eq_zero, ← ne_eq,
    ← Nat.pos_iff_ne_zero]
  obtain ⟨p, _, hp⟩ := hconn.exists_isPath_length_eq_dist x y
  have hplen : p.length = i.1 + 1 := hp.trans (hxy.trans hij)
  cases p with
  | nil => cases hplen
  | @cons z _ q e =>
    have hle : G.dist x z ≤ i.1 := (Nat.succ.inj hplen) ▸ hconn.dist_le_length q
    have htri := (hconn.dist_triangle x z y).trans
      (Nat.add_le_add_left (hconn.dist_le_of_adj e.down) (G.dist x z))
    have hxz : G.dist x z = i.1 := by omega
    have hzy : G.dist z y = 1 := hconn.dist_eq_one_iff.mpr ⟨e.down, hloop.ne_of_adj e.down⟩
    exact @Nat.card_pos _ ⟨⟨z, hxz, hzy⟩⟩ _

/-- If every `distMatrixFam G i * G.adjMatrix ℂ` lies in `distSpan G`, then each `distMatrixFam G i`
equals `p(G.adjMatrix ℂ)` for a real polynomial `p ∈ ℝ[X]` of exact degree `i.1`. -/
theorem exists_real_poly_distMatrixFam_of_mul_adjMatrix [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hp1 : ∀ i : Fin (G.diam + 1),
      distMatrixFam G i * G.adjMatrix ℂ = ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h) :
    ∀ i : Fin (G.diam + 1), ∃ p : ℝ[X],
      p.natDegree ≤ i.1 ∧ p.degree = (i.1 : WithBot ℕ) ∧
      distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) (p.map (algebraMap ℝ ℂ)) := by
  let A := G.adjMatrix ℂ
  choose x₀ y₀ hxy₀ using fun h : Fin (G.diam + 1) ↦
    exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
  let n : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ := fun i h ↦
    Nat.card ↥(outSphere G i.1 (x₀ h) ∩ inSphere G 1 (y₀ h))
  have hp1_nat : ∀ i h : Fin (G.diam + 1), p1 i h = (n i h : ℂ) := fun i h ↦
    mul_adjMatrix_coeff_eq_card hloop hconn hp1 (hxy₀ h)
  have hbuild : ∀ k : ℕ, k < G.diam + 1 →
      ∃ q : ℝ[X], q.degree = (k : WithBot ℕ) ∧
        distMatrix G k = Polynomial.aeval A (q.map (algebraMap ℝ ℂ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases eq_or_ne k 0 with rfl | hk0
      · refine ⟨1, Polynomial.degree_one, ?_⟩
        rw [distMatrix_zero hconn, Polynomial.map_one, map_one]
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        obtain ⟨q_prev, hq_prev_deg, hq_prev_ae⟩ := ih k' (Nat.lt_succ_self k') (by omega)
        let ik : Fin (G.diam + 1) := ⟨k', by omega⟩
        let jk : Fin (G.diam + 1) := ⟨k' + 1, hk⟩
        have hnk_ne : (n ik jk : ℝ) ≠ 0 := fun h0 ↦
          mul_adjMatrix_coeff_ne_zero_of_eq_succ hloop hconn hp1 rfl
            (by rw [hp1_nat ik jk]; exact_mod_cast h0)
        choose qr hqr_deg hqr_ae using fun r (hr : r < k' + 1) ↦ ih r hr (by omega)
        let q : ℕ → ℝ[X] := fun r ↦ if hr : r < k' + 1 then qr r hr else 0
        let a : ℕ → ℝ := fun r ↦ if hr : r < G.diam + 1 then (n ik ⟨r, hr⟩ : ℝ) else 0
        have hprod_deg : (q_prev * Polynomial.X).degree = ((k' + 1 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_mul, hq_prev_deg, Polynomial.degree_X]; rfl
        have ha_eq : ∀ r (hrD : r < G.diam + 1), (a r : ℂ) = (n ik ⟨r, hrD⟩ : ℂ) :=
          fun r hrD ↦ by dsimp [a]; rw [dite_eq_left hrD]; rfl
        have hsplit : distMatrix G k' * A =
            (∑ r ∈ Finset.range (k' + 1), (a r : ℂ) • distMatrix G r) +
              (n ik jk : ℂ) • distMatrix G (k' + 1) := by
          have hmul_k := hp1 ik
          rw [distMatrixFam_apply, sum_fin_eq_sum_range_of_gt_eq_zero hk _
            (fun r ↦ (a r : ℂ) • distMatrix G r)
            (fun r ↦ by
              dsimp [a]; split_ifs <;> [rw [hp1_nat ik r]; exact absurd r.2 (by assumption)]; rfl)
            (fun r hr ↦ by rw [mul_adjMatrix_coeff_eq_zero_of_gt hloop hconn hp1
              (i := ik) (j := r) (by dsimp [ik]; omega), zero_smul]),
            Finset.sum_range_succ, ha_eq (k' + 1) hk] at hmul_k
          exact hmul_k
        have hrel : Polynomial.aeval A ((q_prev * Polynomial.X).map (algebraMap ℝ ℂ)) =
            (∑ r ∈ Finset.range (k' + 1), (a r : ℂ) • distMatrix G r) +
              (n ik jk : ℂ) • distMatrix G (k' + 1) := by
          rw [Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X,
            ← hq_prev_ae, hsplit]
        exact real_poly_step hprod_deg (distMatrix G) a q
          (fun r hr ↦ by dsimp [q]; rw [dite_eq_left hr]; exact hqr_deg r hr)
          (fun r hr ↦ by dsimp [q]; rw [dite_eq_left hr]; exact hqr_ae r hr)
          hnk_ne hrel
  choose p hp_deg hp_ae using fun i : Fin (G.diam + 1) ↦ hbuild i.1 i.2
  exact fun i ↦ ⟨p i, (Polynomial.natDegree_eq_of_degree_eq_some (hp_deg i)).le, hp_deg i, hp_ae i⟩

/-- `ℂ[X]`-valued variant of `exists_real_poly_distMatrixFam_of_mul_adjMatrix`. -/
theorem exists_poly_distMatrixFam_of_mul_adjMatrix [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hp1 : ∀ i : Fin (G.diam + 1),
      distMatrixFam G i * G.adjMatrix ℂ = ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h) :
    ∀ i : Fin (G.diam + 1), ∃ p : ℂ[X],
      p.natDegree ≤ i.1 ∧ p.degree = (i.1 : WithBot ℕ) ∧
      distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) p := fun i ↦ by
  obtain ⟨p, _, hdeg, hae⟩ := exists_real_poly_distMatrixFam_of_mul_adjMatrix hloop hconn hp1 i
  refine ⟨p.map (algebraMap ℝ ℂ), ?_, ?_, hae⟩
  · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.natDegree_eq_of_degree_eq_some hdeg]
  · rwa [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]

omit [DecidableEq X] in
/-- If every `distMatrixFam G i * G.adjMatrix ℂ` lies in `distSpan G`, then the distance matrices
pairwise commute. -/
theorem distMatrixFam_comm_of_mul_adjMatrix [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hp1 : ∀ i : Fin (G.diam + 1),
      distMatrixFam G i * G.adjMatrix ℂ = ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h)
    (i j : Fin (G.diam + 1)) :
    distMatrixFam G i * distMatrixFam G j = distMatrixFam G j * distMatrixFam G i := by
  classical
  obtain ⟨pi, _, _, hpi⟩ := exists_poly_distMatrixFam_of_mul_adjMatrix hloop hconn hp1 i
  obtain ⟨pj, _, _, hpj⟩ := exists_poly_distMatrixFam_of_mul_adjMatrix hloop hconn hp1 j
  rw [hpi, hpj, ← map_mul, mul_comm pi pj, map_mul]

/-- If `distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G` for every `0 ≤ i ≤ G.diam`, then
`(adjAlgebra G).toSubmodule = distSpan G`. -/
theorem adjAlgebra_eq_distSpan_of_mul_adjMatrix_mem [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (hmul : ∀ i : Fin (G.diam + 1), distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G) :
    (adjAlgebra G).toSubmodule = distSpan G := by
  choose p1 hp1 using fun i ↦ mem_distSpan_iff.mp (hmul i)
  choose p _ _ hpae using exists_poly_distMatrixFam_of_mul_adjMatrix hloop hconn hp1
  have hle_right : distSpan G ≤ (adjAlgebra G).toSubmodule := by
    rw [distSpan_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact mem_adjAlgebra_iff.mpr ⟨p i, (hpae i).symm⟩
  have hmul_A : ∀ M ∈ distSpan G, M * G.adjMatrix ℂ ∈ distSpan G := fun M hM ↦ by
    obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM
    rw [Finset.sum_mul]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ (hmul i)
  have hpow_mem : ∀ m : ℕ, (G.adjMatrix ℂ) ^ m ∈ distSpan G := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, ← distMatrix_zero hconn]; exact distMatrix_mem_distSpan (Nat.zero_le _)
    | succ m ih => rw [pow_succ]; exact hmul_A _ ih
  refine le_antisymm (fun M hM ↦ ?_) hle_right
  obtain ⟨q, rfl⟩ := mem_adjAlgebra_iff.mp hM
  rw [Polynomial.aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hpow_mem m)

private lemma eq_sum_range_of_degree_le {D : ℕ} {P : Fin (D + 1) → ℂ[X]}
    (hP : ∀ h : Fin (D + 1), (P h).degree = (h.1 : WithBot ℕ)) :
    ∀ (m : ℕ), m ≤ D → ∀ (r : ℂ[X]), r.degree ≤ (m : WithBot ℕ) →
      ∃ c : ℕ → ℂ, (r.degree = (m : WithBot ℕ) → c m ≠ 0) ∧
        r = ∑ k ∈ Finset.range (m + 1),
          if hk : k < D + 1 then Polynomial.C (c k) * P ⟨k, hk⟩ else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ r hr
    let i0 : Fin (D + 1) := ⟨0, Nat.zero_lt_succ D⟩
    have hP0_nat : (P i0).natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some (hP i0)
    have hP0_ne : P i0 ≠ 0 := fun h0 ↦ by
      have hd := hP i0; rw [h0, Polynomial.degree_zero] at hd; exact WithBot.bot_ne_coe hd
    set a0 : ℂ := (P i0).coeff 0
    have ha0_ne : a0 ≠ 0 := by
      dsimp [a0]; rw [← hP0_nat]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0_ne
    have hP0_eq : P i0 = Polynomial.C a0 := Polynomial.eq_C_of_natDegree_eq_zero hP0_nat
    have hr_eq : r = Polynomial.C (r.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (by simpa using hr)
    refine ⟨fun _ ↦ r.coeff 0 / a0, fun hr_deg ↦ ?_, ?_⟩
    · have hr_ne : r ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.degree_zero] at hr_deg; exact WithBot.bot_ne_coe hr_deg
      exact div_ne_zero (fun h0 ↦ hr_ne (by rw [hr_eq, h0, map_zero])) ha0_ne
    · rw [Finset.range_one, Finset.sum_singleton, dite_eq_left (Nat.zero_lt_succ D)]
      change r = Polynomial.C (r.coeff 0 / a0) * P i0
      rw [hP0_eq, ← map_mul, div_mul_cancel₀ _ ha0_ne, ← hr_eq]
  | succ m ih =>
    intro hm r hr
    have hm1_lt : m + 1 < D + 1 := Nat.succ_lt_succ hm
    let im1 : Fin (D + 1) := ⟨m + 1, hm1_lt⟩
    have hPm_nat : (P im1).natDegree = m + 1 := Polynomial.natDegree_eq_of_degree_eq_some (hP im1)
    have hPm_ne : P im1 ≠ 0 := fun h0 ↦ by
      have hd := hP im1; rw [h0, Polynomial.degree_zero] at hd; exact WithBot.bot_ne_coe hd
    have hPm_lc : (P im1).coeff (m + 1) ≠ 0 := by
      rw [← hPm_nat]; exact Polynomial.leadingCoeff_ne_zero.mpr hPm_ne
    let α : ℂ := r.coeff (m + 1) / (P im1).coeff (m + 1)
    let r' : ℂ[X] := r - Polynomial.C α * P im1
    have hr'_deg : r'.degree ≤ (m : WithBot ℕ) := by
      rw [Polynomial.degree_le_iff_coeff_zero]; intro k hk
      have hk_ge : m + 1 ≤ k := WithBot.coe_lt_coe.mp hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk_ge with rfl | hk_gt
      · simp [α, div_mul_cancel₀ _ hPm_lc]
      · have hrk := (Polynomial.degree_le_iff_coeff_zero _ _).mp hr k (WithBot.coe_lt_coe.mpr hk_gt)
        have hPk : (P im1).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPm_nat]; exact hk_gt)
        simp [hrk, hPk]
    obtain ⟨c₀, _, hc₀_sum⟩ := ih (Nat.le_of_succ_le hm) r' hr'_deg
    let c : ℕ → ℂ := fun k ↦ if k = m + 1 then α else c₀ k
    refine ⟨c, fun hr_deg ↦ ?_, ?_⟩
    · have hr_ne : r ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.degree_zero] at hr_deg; exact WithBot.bot_ne_coe hr_deg
      have hrc_ne : r.coeff (m + 1) ≠ 0 := by
        rw [← Polynomial.natDegree_eq_of_degree_eq_some hr_deg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne
      simpa [c, α] using div_ne_zero hrc_ne hPm_lc
    · rw [Finset.sum_range_succ, dite_eq_left hm1_lt, show c (m + 1) = α by simp [c]]
      have hlow : (∑ k ∈ Finset.range (m + 1),
          if hk : k < D + 1 then Polynomial.C (c k) * P ⟨k, hk⟩ else 0) = r' := by
        rw [hc₀_sum]; exact Finset.sum_congr rfl fun k hk ↦ by simp [c, (Finset.mem_range.mp hk).ne]
      rw [hlow]; simp [r', im1]

omit [DecidableEq X] in
/-- **Intersection-number closure and degree bounds**: if `distMatrixFam G i * G.adjMatrix ℂ ∈
distSpan G` for every `0 ≤ i ≤ G.diam`, then `distSpan G` is closed under matrix multiplication,
with intersection numbers `pInt i j h` vanishing for `i + j < h` and nonzero for `h = i + j`. -/
theorem intersection_numbers_of_mul_adjMatrix_mem [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (hmul : ∀ i : Fin (G.diam + 1), distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G) :
    ∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
      (∀ i j : Fin (G.diam + 1),
        distMatrixFam G i * distMatrixFam G j =
          ∑ h : Fin (G.diam + 1), pInt i j h • distMatrixFam G h) ∧
      (∀ i j h : Fin (G.diam + 1), i.1 + j.1 < h.1 → pInt i j h = 0) ∧
      (∀ i j h : Fin (G.diam + 1), h.1 = i.1 + j.1 → pInt i j h ≠ 0) := by
  classical
  have heq := adjAlgebra_eq_distSpan_of_mul_adjMatrix_mem hloop hconn hmul
  have hmem_adj : ∀ i : Fin (G.diam + 1), distMatrixFam G i ∈ adjAlgebra G := fun i ↦ by
    rw [← Subalgebra.mem_toSubmodule, heq]; exact distMatrixFam_mem_distSpan G i
  have hmul_span : ∀ i j : Fin (G.diam + 1),
      distMatrixFam G i * distMatrixFam G j ∈ distSpan G := fun i j ↦ by
    rw [← heq]; exact (adjAlgebra G).mul_mem (hmem_adj i) (hmem_adj j)
  choose pInt hpInt using fun i j ↦ mem_distSpan_iff.mp (hmul_span i j)
  choose p1 hp1 using fun i ↦ mem_distSpan_iff.mp (hmul i)
  choose P _ hP_deg hP_ae using exists_poly_distMatrixFam_of_mul_adjMatrix hloop hconn hp1
  have hkey : ∀ (i j : Fin (G.diam + 1)) (hij : i.1 + j.1 ≤ G.diam),
      (∀ h : Fin (G.diam + 1), i.1 + j.1 < h.1 → pInt i j h = 0) ∧
      (∀ h : Fin (G.diam + 1), h.1 = i.1 + j.1 → pInt i j h ≠ 0) := by
    intro i j hij
    have hprod_deg : (P i * P j).degree = ((i.1 + j.1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, hP_deg i, hP_deg j]; rfl
    obtain ⟨c, hc_ne, hc_sum⟩ :=
      eq_sum_range_of_degree_le hP_deg (i.1 + j.1) hij (P i * P j) hprod_deg.le
    have hc_ae : distMatrixFam G i * distMatrixFam G j =
        ∑ k : Fin (G.diam + 1), (if k.1 ≤ i.1 + j.1 then c k.1 else 0) • distMatrixFam G k := by
      let f : Fin (G.diam + 1) → Matrix X X ℂ :=
        fun k ↦ (if k.1 ≤ i.1 + j.1 then c k.1 else 0) • distMatrixFam G k
      let g : ℕ → Matrix X X ℂ := fun k ↦ (if k ≤ i.1 + j.1 then c k else 0) • distMatrix G k
      change _ = ∑ k : Fin (G.diam + 1), f k
      rw [sum_fin_eq_sum_range_of_gt_eq_zero (Nat.lt_succ_of_le hij) f g
        (fun k ↦ rfl) (fun k hk ↦ by simp [f, not_le.mpr hk]),
        hP_ae i, hP_ae j, ← map_mul, hc_sum, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k < i.1 + j.1 + 1 := Finset.mem_range.mp hk
      have hkD : k < G.diam + 1 := lt_of_lt_of_le hk1 (Nat.succ_le_of_lt (Nat.lt_succ_of_le hij))
      have h1 : (if k ≤ i.1 + j.1 then c k else 0) = c k := by split_ifs <;> [rfl; omega]
      dsimp [g]
      rw [dite_eq_left hkD, h1, map_mul, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, ← hP_ae ⟨k, hkD⟩]
      rfl
    have hcoeff : ∀ k : Fin (G.diam + 1),
        pInt i j k = if k.1 ≤ i.1 + j.1 then c k.1 else 0 := fun k ↦ by
      have hdiff : ∑ r : Fin (G.diam + 1),
          (pInt i j r - if r.1 ≤ i.1 + j.1 then c r.1 else 0) • distMatrixFam G r = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr ((hpInt i j).symm.trans hc_ae)
      exact sub_eq_zero.mp
        (Fintype.linearIndependent_iff.mp (linearIndependent_distMatrixFam hconn) _ hdiff k)
    refine ⟨fun h hgt ↦ ?_, fun h heq_sum ↦ ?_⟩
    · rw [hcoeff h]; split_ifs <;> [omega; rfl]
    · rw [hcoeff h]; split_ifs <;> [exact heq_sum ▸ hc_ne hprod_deg; omega]
  refine ⟨pInt, hpInt, fun i j h hgt ↦ ?_, fun i j h heq_sum ↦ ?_⟩
  · by_cases hij : i.1 + j.1 ≤ G.diam
    · exact (hkey i j hij).1 h hgt
    · have hle : h.1 ≤ G.diam := Nat.le_of_lt_succ h.2; omega
  · have hle : h.1 ≤ G.diam := Nat.le_of_lt_succ h.2
    exact (hkey i j (by omega)).2 h heq_sum

/-- If `(G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G)` and `distMatrixFam G i * G.adjMatrix ℂ ∈
distSpan G` for every `0 ≤ i ≤ G.diam`, then `G.adjMatrix ℂ` has `G.diam + 1` distinct eigenvalues
and the set of distance matrices `{A_0, …, A_D}` is closed under transpose. -/
theorem numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (htr : (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G))
    (hmul : ∀ i : Fin (G.diam + 1), distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G) :
    numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
      ∀ i : Fin (G.diam + 1), (distMatrixFam G i)ᵀ ∈ Set.range (distMatrixFam G) := by
  let A := G.adjMatrix ℂ
  choose p1 hp1 using fun i ↦ mem_distSpan_iff.mp (hmul i)
  have hreal_poly := exists_real_poly_distMatrixFam_of_mul_adjMatrix hloop hconn hp1
  have hadj_eq := adjAlgebra_eq_distSpan_of_mul_adjMatrix_mem hloop hconn hmul
  have hprop31 := isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_aeval htr
    fun i ↦ let ⟨p, _, _, hae⟩ := hreal_poly i; ⟨p, hae⟩
  have hnum : numDistinctEigenvalues A = G.diam + 1 :=
    hprop31.2.1.symm.trans (by
      change Module.finrank ℂ (adjAlgebra G).toSubmodule = G.diam + 1
      rw [hadj_eq, finrank_distSpan hconn])
  refine ⟨hnum, fun i ↦ ?_⟩
  have htr_mem_span : ∀ m : Fin (G.diam + 1), (distMatrixFam G m)ᵀ ∈ distSpan G := fun m ↦ by
    rw [← hadj_eq]
    obtain ⟨p, _, _, hp_ae⟩ := hreal_poly m
    let q : ℂ[X] := p.map (algebraMap ℝ ℂ)
    have htr_ae : (Polynomial.aeval A q)ᵀ = Polynomial.aeval Aᵀ q := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.transpose_smul, Matrix.transpose_pow]
    have hAtr_adj : Aᵀ ∈ adjAlgebra G := by
      obtain ⟨h₀, hh₀⟩ := htr
      have hEq : Aᵀ = distMatrixFam G h₀ := hh₀.symm
      rw [hEq, ← Subalgebra.mem_toSubmodule, hadj_eq]; exact distMatrixFam_mem_distSpan G h₀
    rw [hp_ae, htr_ae, Polynomial.aeval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun r _ ↦ Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hAtr_adj r) _
  choose c hc using fun m ↦ mem_distSpan_iff.mp (htr_mem_span m)
  choose x₀ y₀ hxy₀ using fun k : Fin (G.diam + 1) ↦
    exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ k.2)
  have hc_zo : ∀ m k : Fin (G.diam + 1), c m k = 0 ∨ c m k = 1 := fun m k ↦ by
    have hentry := congr_fun (congr_fun (hc m) (x₀ k)) (y₀ k)
    rw [sum_smul_distMatrixFam_apply (sum_distMatrixFam hconn) (c m) k (hxy₀ k)] at hentry
    exact hentry ▸ (isZeroOneMatrix_distMatrix G m.1).transpose (x₀ k) (y₀ k)
  let S : Fin (G.diam + 1) → Finset (Fin (G.diam + 1)) := fun m ↦
    Finset.univ.filter fun k ↦ c m k = 1
  have htr_sum : ∀ m : Fin (G.diam + 1), (distMatrixFam G m)ᵀ = ∑ k ∈ S m, distMatrixFam G k := by
    intro m; rw [hc m]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (G.diam + 1)))
      (fun k ↦ c m k = 1) (fun k ↦ c m k • distMatrixFam G k)
    have h1 : ∑ k ∈ S m, c m k • distMatrixFam G k = ∑ k ∈ S m, distMatrixFam G k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, one_smul]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ c m k = 1), c m k • distMatrixFam G k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [(hc_zo m k).resolve_right (Finset.mem_filter.mp hk).2, zero_smul]
    rw [← hsplit, h1, h0, add_zero]
  have hS_pos : ∀ m : Fin (G.diam + 1), 1 ≤ (S m).card := fun m ↦ by
    refine Finset.card_pos.mpr ?_; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hm0 : (distMatrixFam G m)ᵀ = 0 := by rw [htr_sum m, hemp, Finset.sum_empty]
    exact distMatrixFam_ne_zero hconn m
      (by rw [← Matrix.transpose_transpose (distMatrixFam G m), hm0, Matrix.transpose_zero])
  have hJ_swap : ∑ k : Fin (G.diam + 1),
      ((Finset.univ.filter fun m : Fin (G.diam + 1) ↦ k ∈ S m).card : ℂ) •
        distMatrixFam G k = ∑ k : Fin (G.diam + 1), (1 : ℂ) • distMatrixFam G k := by
    have hinner : ∀ k : Fin (G.diam + 1),
        ((Finset.univ.filter fun m : Fin (G.diam + 1) ↦ k ∈ S m).card : ℂ) •
          distMatrixFam G k =
        ∑ m : Fin (G.diam + 1), if k ∈ S m then distMatrixFam G k else 0 := fun k ↦ by
      ext x y; rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
      simp only [Matrix.ite_apply, Matrix.zero_apply, distMatrixFam_apply, distMatrix_apply]
      split_ifs
      · rw [mul_one, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      · rw [mul_zero, eq_comm]; exact Finset.sum_eq_zero fun m _ ↦ by split_ifs <;> simp
    simp_rw [hinner]; rw [Finset.sum_comm]
    calc ∑ m : Fin (G.diam + 1), ∑ k : Fin (G.diam + 1), (if k ∈ S m then distMatrixFam G k else 0)
        = ∑ m : Fin (G.diam + 1), ∑ k ∈ S m, distMatrixFam G k := Finset.sum_congr rfl fun m _ ↦ by
            rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
      _ = ∑ m : Fin (G.diam + 1), (distMatrixFam G m)ᵀ :=
            Finset.sum_congr rfl fun m _ ↦ (htr_sum m).symm
      _ = AssociationScheme.allOnes X ℂ := by
            rw [← Matrix.transpose_sum, sum_distMatrixFam hconn,
              AssociationScheme.transpose_allOnes]
      _ = ∑ k : Fin (G.diam + 1), (1 : ℂ) • distMatrixFam G k := by
            rw [← sum_distMatrixFam hconn]; simp only [one_smul]
  have hcnt_one : ∀ k : Fin (G.diam + 1),
      (Finset.univ.filter fun m : Fin (G.diam + 1) ↦ k ∈ S m).card = 1 := fun k ↦ by
    have hdiff : ∑ r : Fin (G.diam + 1),
        (((Finset.univ.filter fun m : Fin (G.diam + 1) ↦ r ∈ S m).card : ℂ) - 1) •
          distMatrixFam G r = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hJ_swap
    have hk0 := Fintype.linearIndependent_iff.mp (linearIndependent_distMatrixFam hconn) _ hdiff k
    exact Nat.cast_injective (by simpa using sub_eq_zero.mp hk0 :
      ((Finset.univ.filter fun m : Fin (G.diam + 1) ↦ k ∈ S m).card : ℂ) = ((1 : ℕ) : ℂ))
  have hsum_cards : ∑ m : Fin (G.diam + 1), (S m).card = G.diam + 1 := by
    have h1 : ∀ m : Fin (G.diam + 1),
        (S m).card = ∑ k : Fin (G.diam + 1), if k ∈ S m then 1 else 0 :=
      fun m ↦ by simp [Finset.sum_ite_mem]
    have h2 : ∀ k : Fin (G.diam + 1),
        (Finset.univ.filter fun m : Fin (G.diam + 1) ↦ k ∈ S m).card =
          ∑ m : Fin (G.diam + 1), if k ∈ S m then 1 else 0 := fun k ↦ Finset.card_filter _ _
    simp_rw [h1]; rw [Finset.sum_comm]
    simp_rw [← h2, hcnt_one, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  have hcard_one : (S i).card = 1 := by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun m _ ↦ hS_pos m)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hS_pos i) (Ne.symm hne)⟩
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hlt; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard_one
  exact ⟨k, by rw [htr_sum i, hk, Finset.sum_singleton]⟩

/-- Spectral-diameter equality extracted from
`numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem`. -/
theorem numDistinctEigenvalues_eq_diam_add_one_of_transpose_mem_and_mul [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (htr : (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G))
    (hmul : ∀ i : Fin (G.diam + 1), distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G) :
    numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 :=
  (numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem hloop hconn htr hmul).1

omit [DecidableEq X] in
/-- Transpose closure of `{A_0, …, A_D}` extracted from
`numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem`. -/
theorem transpose_distMatrixFam_mem_range_of_transpose_mem_and_mul [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (htr : (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G))
    (hmul : ∀ i : Fin (G.diam + 1), distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G)
    (i : Fin (G.diam + 1)) : (distMatrixFam G i)ᵀ ∈ Set.range (distMatrixFam G) := by
  classical
  exact (numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem hloop hconn htr hmul).2 i

end AlgebraicPropertiesOfDistanceMatrices

end Papers.arxiv_2404_03910
