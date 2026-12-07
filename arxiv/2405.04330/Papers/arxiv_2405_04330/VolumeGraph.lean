module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixVolume

import Mathlib.Data.Nat.Choose.Basic

/-!
# Volume Submatrix Graph, Local/Near-Local Max Volume, and Pivot Metric (`arXiv:2405.04330`)

Formalizes Sections 2 and 7 of Anil Damle, Silke Glas, Alex Townsend, and Annan Yu,
*"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- The volume submatrix graph (`volumeSubmatrixGraph`, `§2.1`), its exact vertex count
  `choose m p * choose n q`, and its exact degree `(p(m - p) + 1)(q(n - q) + 1) - 1`.
- Near-local and local maximum volume submatrix predicates (`IsNearLocalMaxVolSubmatrix`,
  `IsLocalMaxVolSubmatrix`, `dfn:maxvolgeneral`, `eq:NearLocalMaxVol`).
- The pivot volume assessment metric `pivotVolumeMetric` (`eq:metric`, `§7`).
- The `4 × 4` block-diagonal local max-volume witness (`simpleMat`, `simpleMat_localMaxVol_witness`,
  `example.simplemat`) demonstrating two distinct local max-volume `2 × 2` submatrices of volumes
  `7` and `8`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. Volume Submatrix Graph and Exact Degree (`§2.1`) -/

section VolumeSubmatrixGraph

/-- A `p × q` submatrix index node `(I, J)` of `M_{m × n}(ℝ)` represented as a pair of `p`- and
`q`-element index subsets of `Fin m` and `Fin n` (`§2.1`). -/
abbrev SubmatrixNode (m n p q : ℕ) : Type :=
  { I : Finset (Fin m) // I.card = p } × { J : Finset (Fin n) // J.card = q }

/-- Ordered submatrix `A[I, J] ∈ ℝ^{p × q}` corresponding to `u : SubmatrixNode m n p q`. -/
@[expose]
def submatrixOf {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : SubmatrixNode m n p q) :
    Matrix (Fin p) (Fin q) ℝ :=
  A.submatrix (u.1.1.orderEmbOfFin u.1.2) (u.2.1.orderEmbOfFin u.2.2)

theorem submatrixOf_def {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) :
    submatrixOf A u = A.submatrix (u.1.1.orderEmbOfFin u.1.2) (u.2.1.orderEmbOfFin u.2.2) :=
  rfl

/-- Canonical `SubmatrixNode m n p q` determined by injective row and column maps
`f : Fin p ↪ Fin m` and `g : Fin q ↪ Fin n`. -/
@[expose]
def nodeOfEmb {m n p q : ℕ} (f : Fin p ↪ Fin m) (g : Fin q ↪ Fin n) :
    SubmatrixNode m n p q :=
  (⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
    Fintype.card_fin]⟩,
   ⟨Finset.univ.image g, by rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ,
    Fintype.card_fin]⟩)

@[simp, grind =]
theorem nodeOfEmb_fst_val {m n p q : ℕ} (f : Fin p ↪ Fin m) (g : Fin q ↪ Fin n) :
    (nodeOfEmb f g).1.1 = Finset.univ.image f :=
  rfl

@[simp, grind =]
theorem nodeOfEmb_snd_val {m n p q : ℕ} (f : Fin p ↪ Fin m) (g : Fin q ↪ Fin n) :
    (nodeOfEmb f g).2.1 = Finset.univ.image g :=
  rfl

theorem matrixVolume_submatrixOf_nodeOfEmb {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin p ↪ Fin m) (g : Fin q ↪ Fin n) :
    Matrix.matrixVolume (submatrixOf A (nodeOfEmb f g)) =
      Matrix.matrixVolume (A.submatrix f g) := by
  let u := nodeOfEmb f g
  have h1 : Set.range (u.1.1.orderEmbOfFin u.1.2) = Set.range f := by
    rw [Finset.range_orderEmbOfFin]
    ext x; simp [u, nodeOfEmb]
  have h2 : Set.range (u.2.1.orderEmbOfFin u.2.2) = Set.range g := by
    rw [Finset.range_orderEmbOfFin]
    ext x; simp [u, nodeOfEmb]
  let ef : Fin p ≃ Set.range f := Equiv.ofInjective f f.injective
  let e1 : Fin p ≃ Set.range (u.1.1.orderEmbOfFin u.1.2) :=
    Equiv.ofInjective _ (u.1.1.orderEmbOfFin u.1.2).injective
  let es1 : Set.range (u.1.1.orderEmbOfFin u.1.2) ≃ Set.range f :=
    ⟨fun x ↦ ⟨x.1, h1 ▸ x.2⟩, fun x ↦ ⟨x.1, h1.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ₁ : Fin p ≃ Fin p := e1.trans (es1.trans ef.symm)
  let eg : Fin q ≃ Set.range g := Equiv.ofInjective g g.injective
  let e2 : Fin q ≃ Set.range (u.2.1.orderEmbOfFin u.2.2) :=
    Equiv.ofInjective _ (u.2.1.orderEmbOfFin u.2.2).injective
  let es2 : Set.range (u.2.1.orderEmbOfFin u.2.2) ≃ Set.range g :=
    ⟨fun x ↦ ⟨x.1, h2 ▸ x.2⟩, fun x ↦ ⟨x.1, h2.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ₂ : Fin q ≃ Fin q := e2.trans (es2.trans eg.symm)
  have heq : submatrixOf A u = (A.submatrix f g).submatrix σ₁ σ₂ := by
    ext i j
    rw [submatrixOf_def, Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
    have hi : f (σ₁ i) = u.1.1.orderEmbOfFin u.1.2 i := by
      change (ef (ef.symm (es1 (e1 i)))).1 = _
      rw [ef.apply_symm_apply]; rfl
    have hj : g (σ₂ j) = u.2.1.orderEmbOfFin u.2.2 j := by
      change (eg (eg.symm (es2 (e2 j)))).1 = _
      rw [eg.apply_symm_apply]; rfl
    rw [hi, hj]
  rw [heq, Matrix.matrixVolume_submatrix_equiv]

/-- The **volume submatrix graph** (`§2.1`): vertices are all `p × q` submatrices of an
`m × n` matrix, with edges joining distinct submatrices that differ in at most one row and at
most one column (`(v.1.1 \ u.1.1).card ≤ 1` and `(v.2.1 \ u.2.1).card ≤ 1`). -/
@[expose]
def volumeSubmatrixGraph (m n p q : ℕ) : SimpleGraph (SubmatrixNode m n p q) where
  Adj u v := u ≠ v ∧ (v.1.1 \ u.1.1).card ≤ 1 ∧ (v.2.1 \ u.2.1).card ≤ 1
  symm := ⟨fun {u v} h ↦ by
    rcases h with ⟨hne, hr, hc⟩
    refine ⟨hne.symm, ?_, ?_⟩
    · have hcard : u.1.1.card = v.1.1.card := u.1.2.trans v.1.2.symm
      have hdiff : (u.1.1 \ v.1.1).card = (v.1.1 \ u.1.1).card := by
        have hu := Finset.card_sdiff_add_card_inter u.1.1 v.1.1
        have hv := Finset.card_sdiff_add_card_inter v.1.1 u.1.1
        rw [Finset.inter_comm] at hu
        omega
      rwa [hdiff]
    · have hcard : u.2.1.card = v.2.1.card := u.2.2.trans v.2.2.symm
      have hdiff : (u.2.1 \ v.2.1).card = (v.2.1 \ u.2.1).card := by
        have hu := Finset.card_sdiff_add_card_inter u.2.1 v.2.1
        have hv := Finset.card_sdiff_add_card_inter v.2.1 u.2.1
        rw [Finset.inter_comm] at hu
        omega
      rwa [hdiff]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem volumeSubmatrixGraph_adj (m n p q : ℕ) (u v : SubmatrixNode m n p q) :
    (volumeSubmatrixGraph m n p q).Adj u v ↔
      u ≠ v ∧ (v.1.1 \ u.1.1).card ≤ 1 ∧ (v.2.1 \ u.2.1).card ≤ 1 :=
  Iff.rfl

instance instDecidableRelVolumeSubmatrixGraphAdj (m n p q : ℕ) :
    DecidableRel (volumeSubmatrixGraph m n p q).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (v.1.1 \ u.1.1).card ≤ 1 ∧ (v.2.1 \ u.2.1).card ≤ 1)
    (volumeSubmatrixGraph_adj m n p q u v).symm

/-- Exact node count `choose m p * choose n q` of the `p × q` volume submatrix graph (`§2.1`). -/
theorem volumeSubmatrixGraph_card (m n p q : ℕ) :
    Fintype.card (SubmatrixNode m n p q) = m.choose p * n.choose q := by
  have hpow : ∀ (a b : ℕ), Fintype.card { s : Finset (Fin a) // s.card = b } = a.choose b :=
    fun a b ↦ by
      have heq : Fintype.card { s : Finset (Fin a) // s.card = b } =
          ((Finset.univ : Finset (Fin a)).powersetCard b).card := by
        rw [← Fintype.card_coe ((Finset.univ : Finset (Fin a)).powersetCard b)]
        exact Fintype.card_congr
          (Equiv.subtypeEquivRight fun s ↦ by simp [Finset.mem_powersetCard])
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_prod, hpow m p, hpow n q]

private lemma card_sdiff_le_one_set_card {m p : ℕ} (I : { A : Finset (Fin m) // A.card = p }) :
    (Finset.univ.filter fun I' : { A : Finset (Fin m) // A.card = p } ↦
      (I'.1 \ I.1).card ≤ 1).card = p * (m - p) + 1 := by
  let S := Finset.univ.filter fun I' : { A : Finset (Fin m) // A.card = p } ↦
    (I'.1 \ I.1).card ≤ 1
  have hsplit : S = insert I (S.erase I) := (Finset.insert_erase (by simp [S])).symm
  have hnot : I ∉ S.erase I := Finset.notMem_erase I S
  change S.card = p * (m - p) + 1
  rw [hsplit, Finset.card_insert_of_notMem hnot]
  congr 1
  let P : Finset (Fin m × Fin m) := I.1 ×ˢ (Finset.univ \ I.1)
  have hP : P.card = p * (m - p) := by
    rw [Finset.card_product, I.2, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, I.2]
  rw [← hP]
  symm
  refine Finset.card_bij (fun (x : Fin m × Fin m) hx ↦
      ⟨insert x.2 (I.1.erase x.1), by
        have hxI : x.1 ∈ I.1 := (Finset.mem_product.mp hx).1
        have hxC : x.2 ∈ Finset.univ \ I.1 := (Finset.mem_product.mp hx).2
        have hnot_mem : x.2 ∉ I.1.erase x.1 :=
          fun h ↦ (Finset.mem_sdiff.mp hxC).2 (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_of_mem hxI]
        have hp : 1 ≤ I.1.card := Finset.card_pos.mpr ⟨x.1, hxI⟩
        rw [I.2] at hp ⊢; omega⟩) ?_ ?_ ?_
  · intro x hx
    have hxC : x.2 ∈ Finset.univ \ I.1 := (Finset.mem_product.mp hx).2
    have hxC' : x.2 ∉ I.1 := (Finset.mem_sdiff.mp hxC).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · intro heq
      have hmem : x.2 ∈ I.1 := by
        have h1 : x.2 ∈ insert x.2 (I.1.erase x.1) := Finset.mem_insert_self _ _
        have hval : insert x.2 (I.1.erase x.1) = I.1 := congrArg Subtype.val heq
        rwa [hval] at h1
      exact hxC' hmem
    · have hsub : insert x.2 (I.1.erase x.1) \ I.1 ⊆ {x.2} := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact Finset.mem_singleton_self _
        · exact False.elim (hz2 (Finset.mem_of_mem_erase hz1'))
      exact (Finset.card_le_card hsub).trans (by simp)
  · intro x hx y hy hxy
    have hxC : x.2 ∉ I.1 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hx).2).2
    have hyI : y.1 ∈ I.1 := (Finset.mem_product.mp hy).1
    have hval : insert x.2 (I.1.erase x.1) = insert y.2 (I.1.erase y.1) :=
      congrArg Subtype.val hxy
    have hx2 : x.2 = y.2 := by
      have hm : x.2 ∈ insert y.2 (I.1.erase y.1) := by
        rw [← hval]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact False.elim (hxC (Finset.mem_of_mem_erase h))
    have hx1 : x.1 = y.1 := by
      by_contra hne
      have hm : y.1 ∈ insert x.2 (I.1.erase x.1) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hyI⟩)
      rw [hval] at hm
      rcases Finset.mem_insert.mp hm with hyx2 | hm'
      · rw [hx2, ← hyx2] at hxC; exact False.elim (hxC hyI)
      · exact (Finset.mem_erase.mp hm').1 rfl
    exact Prod.ext hx1 hx2
  · intro I' hI'
    rcases Finset.mem_erase.mp hI' with ⟨hne, hI'S⟩
    have hcard : (I'.1 \ I.1).card ≤ 1 := (Finset.mem_filter.mp hI'S).2
    have hne_sdiff : (I'.1 \ I.1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : I'.1 ⊆ I.1 := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I'.2, I.2])))
    rcases hne_sdiff with ⟨r', hr'⟩
    have hsingleton : I'.1 \ I.1 = {r'} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hr', fun z hz ↦ ?_⟩
      by_contra hzne
      have h2 : 2 ≤ (I'.1 \ I.1).card := Finset.one_lt_card.mpr ⟨z, hz, r', hr', hzne⟩
      omega
    have hcard_eq : (I.1 \ I'.1).card = (I'.1 \ I.1).card := by
      have hu := Finset.card_sdiff_add_card_inter I.1 I'.1
      have hv := Finset.card_sdiff_add_card_inter I'.1 I.1
      rw [Finset.inter_comm, I.2] at hu
      rw [I'.2] at hv
      omega
    have h1 : (I.1 \ I'.1).card = 1 := by rw [hcard_eq, hsingleton, Finset.card_singleton]
    rcases Finset.card_eq_one.mp h1 with ⟨r, hr_eq⟩
    have hr : r ∈ I.1 \ I'.1 := hr_eq ▸ Finset.mem_singleton_self r
    refine ⟨(r, r'), Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hr).1,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hr').2⟩⟩, ?_⟩
    apply Subtype.ext
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hzr, hzI⟩)
      · exact (Finset.mem_sdiff.mp hr').1
      · by_contra hzI'
        have hzmem : z ∈ I.1 \ I'.1 := Finset.mem_sdiff.mpr ⟨hzI, hzI'⟩
        rw [hr_eq, Finset.mem_singleton] at hzmem
        exact hzr hzmem
    · intro hzI'
      by_cases hzI : z ∈ I.1
      · right
        refine ⟨fun hzr ↦ ?_, hzI⟩
        have hrnot : r ∉ I'.1 := (Finset.mem_sdiff.mp hr).2
        exact hrnot (hzr ▸ hzI')
      · left
        have hzmem : z ∈ I'.1 \ I.1 := Finset.mem_sdiff.mpr ⟨hzI', hzI⟩
        rw [hsingleton, Finset.mem_singleton] at hzmem
        exact hzmem

/-- Every vertex of `volumeSubmatrixGraph m n p q` has exact degree
`(p * (m - p) + 1) * (q * (n - q) + 1) - 1` (`§2.1`). -/
theorem volumeSubmatrixGraph_degree (m n p q : ℕ) (u : SubmatrixNode m n p q) :
    (volumeSubmatrixGraph m n p q).degree u = (p * (m - p) + 1) * (q * (n - q) + 1) - 1 := by
  rw [SimpleGraph.degree]
  let S₁ := Finset.univ.filter fun I' : { A : Finset (Fin m) // A.card = p } ↦
    (I'.1 \ u.1.1).card ≤ 1
  let S₂ := Finset.univ.filter fun J' : { B : Finset (Fin n) // B.card = q } ↦
    (J'.1 \ u.2.1).card ≤ 1
  have hset : (volumeSubmatrixGraph m n p q).neighborFinset u = (S₁ ×ˢ S₂).erase u := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, volumeSubmatrixGraph_adj, Finset.mem_erase,
      Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hr, hc⟩ ↦ ⟨hne.symm, hr, hc⟩, fun ⟨hne, hr, hc⟩ ↦ ⟨hne.symm, hr, hc⟩⟩
  have hmem : u ∈ S₁ ×ˢ S₂ := by simp [S₁, S₂]
  rw [hset, Finset.card_erase_of_mem hmem, Finset.card_product,
    card_sdiff_le_one_set_card u.1, card_sdiff_le_one_set_card u.2]

end VolumeSubmatrixGraph

/-! ### 2. Local / Near-Local Max Volume and Pivot Metric (`dfn:maxvolgeneral`, `eq:metric`) -/

section MaxVolAndMetric

/-- A `p × q` submatrix `u : SubmatrixNode m n p q` of `A` is a **near-local maximum volume
submatrix** with parameter `γ` (`eq:NearLocalMaxVol`) if `0 < vol(A[u])` and
`vol(A[u]) ≥ (1 / γ) * vol(A[v])` (equivalently `vol(A[v]) ≤ γ * vol(A[u])`) for every `p × q`
submatrix `v` differing from `u` in at most one row and at most one column. -/
@[expose]
def IsNearLocalMaxVolSubmatrix {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) (γ : ℝ) : Prop :=
  0 < Matrix.matrixVolume (submatrixOf A u) ∧
    ∀ v : SubmatrixNode m n p q,
      (v.1.1 \ u.1.1).card ≤ 1 → (v.2.1 \ u.2.1).card ≤ 1 →
        Matrix.matrixVolume (submatrixOf A v) ≤ γ * Matrix.matrixVolume (submatrixOf A u)

theorem isNearLocalMaxVolSubmatrix_def {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) (γ : ℝ) :
    IsNearLocalMaxVolSubmatrix A u γ ↔
      0 < Matrix.matrixVolume (submatrixOf A u) ∧
        ∀ v : SubmatrixNode m n p q,
          (v.1.1 \ u.1.1).card ≤ 1 → (v.2.1 \ u.2.1).card ≤ 1 →
            Matrix.matrixVolume (submatrixOf A v) ≤ γ * Matrix.matrixVolume (submatrixOf A u) :=
  Iff.rfl

theorem IsNearLocalMaxVolSubmatrix.one_le {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {u : SubmatrixNode m n p q} {γ : ℝ} (h : IsNearLocalMaxVolSubmatrix A u γ) : 1 ≤ γ := by
  have hself := h.2 u (by simp) (by simp)
  exact (le_mul_iff_one_le_left h.1).mp hself

theorem isNearLocalMaxVolSubmatrix_iff_adj {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {u : SubmatrixNode m n p q} {γ : ℝ} (hγ : 1 ≤ γ) :
    IsNearLocalMaxVolSubmatrix A u γ ↔
      0 < Matrix.matrixVolume (submatrixOf A u) ∧
        ∀ v : SubmatrixNode m n p q, (volumeSubmatrixGraph m n p q).Adj u v →
          Matrix.matrixVolume (submatrixOf A v) ≤ γ * Matrix.matrixVolume (submatrixOf A u) := by
  refine ⟨fun h ↦ ⟨h.1, fun v hadj ↦ ?_⟩, fun ⟨hpos, hadj⟩ ↦ ⟨hpos, ?_⟩⟩
  · rw [volumeSubmatrixGraph_adj] at hadj
    exact h.2 v hadj.2.1 hadj.2.2
  · intro v hr hc
    by_cases huv : u = v
    · subst huv; exact le_mul_of_one_le_left hpos.le hγ
    · exact hadj v ((volumeSubmatrixGraph_adj m n p q u v).mpr ⟨huv, hr, hc⟩)

/-- A `p × q` submatrix `u` of `A` is a **local maximum volume submatrix** (`dfn:maxvolgeneral`)
if `0 < vol(A[u])` and `vol(A[v]) ≤ vol(A[u])` for every `p × q` submatrix `v` differing from
`u` in at most one row and at most one column (i.e., `γ = 1`). -/
@[expose]
def IsLocalMaxVolSubmatrix {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) : Prop :=
  IsNearLocalMaxVolSubmatrix A u 1

theorem isLocalMaxVolSubmatrix_def {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) :
    IsLocalMaxVolSubmatrix A u ↔ IsNearLocalMaxVolSubmatrix A u 1 :=
  Iff.rfl

theorem isLocalMaxVolSubmatrix_iff {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) :
    IsLocalMaxVolSubmatrix A u ↔
      0 < Matrix.matrixVolume (submatrixOf A u) ∧
        ∀ v : SubmatrixNode m n p q,
          (v.1.1 \ u.1.1).card ≤ 1 → (v.2.1 \ u.2.1).card ≤ 1 →
            Matrix.matrixVolume (submatrixOf A v) ≤ Matrix.matrixVolume (submatrixOf A u) := by
  simp [IsLocalMaxVolSubmatrix, IsNearLocalMaxVolSubmatrix]

/-- The **pivot volume assessment metric** `μ_B = max(1, max_{B̂ ∈ S_B} vol(B̂) / vol(B))`
(`eq:metric`, §7). (Meaningful when `0 < vol(submatrixOf A u)`; at singular submatrices Lean's
division by zero yields `1`.) -/
@[expose]
noncomputable def pivotVolumeMetric {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) : ℝ :=
  Finset.fold max 1
    (fun v : SubmatrixNode m n p q ↦
      Matrix.matrixVolume (submatrixOf A v) / Matrix.matrixVolume (submatrixOf A u))
    ((volumeSubmatrixGraph m n p q).neighborFinset u)

theorem pivotVolumeMetric_def {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) :
    pivotVolumeMetric A u =
      Finset.fold max 1
        (fun v : SubmatrixNode m n p q ↦
          Matrix.matrixVolume (submatrixOf A v) / Matrix.matrixVolume (submatrixOf A u))
        ((volumeSubmatrixGraph m n p q).neighborFinset u) :=
  rfl

theorem one_le_pivotVolumeMetric {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) : 1 ≤ pivotVolumeMetric A u := by
  rw [pivotVolumeMetric]
  exact ((Finset.fold_max_le (pivotVolumeMetric A u)).mp le_rfl).1

theorem isNearLocalMaxVolSubmatrix_pivotVolumeMetric {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {u : SubmatrixNode m n p q}
    (hpos : 0 < Matrix.matrixVolume (submatrixOf A u)) :
    IsNearLocalMaxVolSubmatrix A u (pivotVolumeMetric A u) := by
  rw [isNearLocalMaxVolSubmatrix_iff_adj (one_le_pivotVolumeMetric A u)]
  refine ⟨hpos, fun v hadj ↦ ?_⟩
  have hmem : v ∈ (volumeSubmatrixGraph m n p q).neighborFinset u :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
  have hle : Matrix.matrixVolume (submatrixOf A v) / Matrix.matrixVolume (submatrixOf A u) ≤
      pivotVolumeMetric A u := by
    have hfold := ((Finset.fold_max_le (pivotVolumeMetric A u)).mp le_rfl).2
    exact hfold v hmem
  exact (div_le_iff₀ hpos).mp hle

theorem pivotVolumeMetric_eq_one_iff {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {u : SubmatrixNode m n p q} (hpos : 0 < Matrix.matrixVolume (submatrixOf A u)) :
    pivotVolumeMetric A u = 1 ↔ IsLocalMaxVolSubmatrix A u := by
  constructor
  · intro heq
    have h := isNearLocalMaxVolSubmatrix_pivotVolumeMetric hpos
    rwa [heq, ← isLocalMaxVolSubmatrix_def] at h
  · intro hloc
    refine le_antisymm ?_ (one_le_pivotVolumeMetric A u)
    rw [pivotVolumeMetric, Finset.fold_max_le 1]
    refine ⟨le_rfl, fun v hv ↦ ?_⟩
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    rw [volumeSubmatrixGraph_adj] at hadj
    rw [div_le_one hpos]
    exact (isLocalMaxVolSubmatrix_iff A u).mp hloc |>.2 v hadj.2.1 hadj.2.2

theorem le_pivotVolumeMetric_of_adj {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {u v : SubmatrixNode m n p q} (hadj : (volumeSubmatrixGraph m n p q).Adj u v) :
    Matrix.matrixVolume (submatrixOf A v) / Matrix.matrixVolume (submatrixOf A u) ≤
      pivotVolumeMetric A u :=
  ((Finset.fold_max_le (pivotVolumeMetric A u)).mp le_rfl).2 v
    ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)

end MaxVolAndMetric

/-! ### 3. Local vs. Global Maximum Volume Witness (`example.simplemat`) -/

section SimpleMatWitness

/-- Witness matrix for `example.simplemat`: `diag([[1, 3], [3, 1]], [[√3, 2], [2, -√3]])`. -/
@[expose]
noncomputable def simpleMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 3
    | 1, 0 => 3
    | 1, 1 => 1
    | 2, 2 => Real.sqrt 3
    | 2, 3 => 2
    | 3, 2 => 2
    | 3, 3 => -Real.sqrt 3
    | _, _ => 0

private lemma simpleMat_zero_topRight {i j : Fin 4} (hi : i.1 < 2) (hj : 2 ≤ j.1) :
    simpleMat i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [simpleMat]

private lemma simpleMat_zero_botLeft {i j : Fin 4} (hi : 2 ≤ i.1) (hj : j.1 < 2) :
    simpleMat i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [simpleMat]

private lemma abs_simpleMat_topLeft_le {i j : Fin 4} (hi : i.1 < 2) (hj : j.1 < 2) :
    |simpleMat i j| ≤ 3 := by
  fin_cases i <;> fin_cases j <;> simp [simpleMat] at *

private lemma abs_simpleMat_botRight_le {i j : Fin 4} (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) :
    |simpleMat i j| ≤ 2 := by
  have hle2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hi (by decide)
    | exact absurd hj (by decide)
    | (dsimp [simpleMat]; norm_num; done)
    | (change |Real.sqrt 3| ≤ 2; rw [abs_of_nonneg hnn]; exact hle2)
    | (change |-Real.sqrt 3| ≤ 2; rw [abs_neg, abs_of_nonneg hnn]; exact hle2)

private lemma simpleMat_22 : simpleMat 2 2 = Real.sqrt 3 := by rfl
private lemma simpleMat_23 : simpleMat 2 3 = 2 := by rfl
private lemma simpleMat_32 : simpleMat 3 2 = 2 := by rfl
private lemma simpleMat_33 : simpleMat 3 3 = -Real.sqrt 3 := by rfl

private lemma simpleMat_det_bound_of_ordered {r0 r1 c0 c1 : Fin 4}
    (hr : r0 < r1) (hc : c0 < c1) (hne_top : ¬ (r1.1 < 2 ∧ c1.1 < 2)) :
    |simpleMat r0 c0 * simpleMat r1 c1 - simpleMat r0 c1 * simpleMat r1 c0| ≤ 7 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases hr1 : r1.1 < 2
  · have hc1 : 2 ≤ c1.1 := by omega
    have h01 : r0.1 < 2 := Nat.lt_trans hr hr1
    rw [simpleMat_zero_topRight h01 hc1, simpleMat_zero_topRight hr1 hc1]
    norm_num
  · push Not at hr1
    by_cases hr0 : 2 ≤ r0.1
    · by_cases hc0 : c0.1 < 2
      · rw [simpleMat_zero_botLeft hr0 hc0, simpleMat_zero_botLeft (Nat.le_trans hr0 hr.le) hc0]
        norm_num
      · push Not at hc0
        have hr0eq : r0 = 2 := Fin.ext (by omega)
        have hr1eq : r1 = 3 := Fin.ext (by omega)
        have hc0eq : c0 = 2 := Fin.ext (by omega)
        have hc1eq : c1 = 3 := Fin.ext (by omega)
        subst hr0eq hr1eq hc0eq hc1eq
        rw [simpleMat_22, simpleMat_33, simpleMat_23, simpleMat_32]
        have heq : Real.sqrt 3 * -Real.sqrt 3 - 2 * 2 = -7 := by nlinarith [hsq3]
        rw [heq]; norm_num
    · push Not at hr0
      by_cases hc1 : c1.1 < 2
      · have hc0 : c0.1 < 2 := Nat.lt_trans hc hc1
        rw [simpleMat_zero_botLeft hr1 hc0, simpleMat_zero_botLeft hr1 hc1]
        norm_num
      · push Not at hc1
        by_cases hc0 : 2 ≤ c0.1
        · rw [simpleMat_zero_topRight hr0 hc0, simpleMat_zero_topRight hr0 (Nat.le_trans hc0 hc.le)]
          norm_num
        · push Not at hc0
          rw [simpleMat_zero_topRight hr0 hc1, simpleMat_zero_botLeft hr1 hc0,
            mul_zero, sub_zero, abs_mul]
          have hA := abs_simpleMat_topLeft_le hr0 hc0
          have hB := abs_simpleMat_botRight_le hr1 hc1
          exact (mul_le_mul hA hB (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma simpleMat_two_by_two_det_bound_all (v : SubmatrixNode 4 4 2 2) :
    Matrix.matrixVolume (submatrixOf simpleMat v) ≤ 8 := by
  rw [Matrix.matrixVolume_eq_abs_det, submatrixOf_def, Matrix.det_fin_two]
  set r0 := (v.1.1.orderEmbOfFin v.1.2) 0
  set r1 := (v.1.1.orderEmbOfFin v.1.2) 1
  set c0 := (v.2.1.orderEmbOfFin v.2.2) 0
  set c1 := (v.2.1.orderEmbOfFin v.2.2) 1
  have hrlt : r0 < r1 := (v.1.1.orderEmbOfFin v.1.2).strictMono (by decide : (0 : Fin 2) < 1)
  have hclt : c0 < c1 := (v.2.1.orderEmbOfFin v.2.2).strictMono (by decide : (0 : Fin 2) < 1)
  by_cases htop : r1.1 < 2 ∧ c1.1 < 2
  · have hr0 : r0 = 0 := Fin.ext (by omega)
    have hr1 : r1 = 1 := Fin.ext (by omega)
    have hc0 : c0 = 0 := Fin.ext (by omega)
    have hc1 : c1 = 1 := Fin.ext (by omega)
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.submatrix_apply]
    change |simpleMat r0 c0 * simpleMat r1 c1 - simpleMat r0 c1 * simpleMat r1 c0| ≤ 8
    rw [hr0, hr1, hc0, hc1]
    norm_num [simpleMat]
  · simp only [Matrix.submatrix_apply]
    exact (simpleMat_det_bound_of_ordered hrlt hclt htop).trans (by norm_num)

/-- **Local vs. global maximum volume witness (`example.simplemat`)**: on `simpleMat`, the
36-node `2 × 2` volume graph is `24`-regular, and both `{0, 1} × {0, 1}` (volume `8`) and
`{2, 3} × {2, 3}` (volume `7`) are local maximum volume submatrices, illustrating that local
maximum volume submatrices need not be global maximum volume (`7 < 8`). -/
theorem simpleMat_localMaxVol_witness :
    let u₁ : SubmatrixNode 4 4 2 2 :=
      (⟨{0, 1}, by decide⟩, ⟨{0, 1}, by decide⟩)
    let u₂ : SubmatrixNode 4 4 2 2 :=
      (⟨{2, 3}, by decide⟩, ⟨{2, 3}, by decide⟩)
    Fintype.card (SubmatrixNode 4 4 2 2) = 36 ∧
      (volumeSubmatrixGraph 4 4 2 2).degree u₁ = 24 ∧
      Matrix.matrixVolume (submatrixOf simpleMat u₁) = 8 ∧
      Matrix.matrixVolume (submatrixOf simpleMat u₂) = 7 ∧
      IsLocalMaxVolSubmatrix simpleMat u₁ ∧
      IsLocalMaxVolSubmatrix simpleMat u₂ := by
  intro u₁ u₂
  have hcard : Fintype.card (SubmatrixNode 4 4 2 2) = 36 := by
    rw [volumeSubmatrixGraph_card]; decide
  have hdeg : (volumeSubmatrixGraph 4 4 2 2).degree u₁ = 24 :=
    volumeSubmatrixGraph_degree 4 4 2 2 u₁
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu1_emb : u₁.1.1.orderEmbOfFin u₁.1.2 0 = 0 ∧ u₁.1.1.orderEmbOfFin u₁.1.2 1 = 1 := by
    have h0 : u₁.1.1.orderEmbOfFin u₁.1.2 0 < u₁.1.1.orderEmbOfFin u₁.1.2 1 :=
      (u₁.1.1.orderEmbOfFin u₁.1.2).strictMono (by decide : (0 : Fin 2) < 1)
    have hm0 : u₁.1.1.orderEmbOfFin u₁.1.2 0 ∈ u₁.1.1 := Finset.orderEmbOfFin_mem _ _ _
    have hm1 : u₁.1.1.orderEmbOfFin u₁.1.2 1 ∈ u₁.1.1 := Finset.orderEmbOfFin_mem _ _ _
    simp only [u₁, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    rcases hm0 with h0_eq | h0_eq <;> rcases hm1 with h1_eq | h1_eq
    all_goals first
      | exact ⟨h0_eq, h1_eq⟩
      | (rw [h0_eq, h1_eq] at h0; exact absurd h0 (by decide))
  have hu2_emb : u₂.1.1.orderEmbOfFin u₂.1.2 0 = 2 ∧ u₂.1.1.orderEmbOfFin u₂.1.2 1 = 3 := by
    have h0 : u₂.1.1.orderEmbOfFin u₂.1.2 0 < u₂.1.1.orderEmbOfFin u₂.1.2 1 :=
      (u₂.1.1.orderEmbOfFin u₂.1.2).strictMono (by decide : (0 : Fin 2) < 1)
    have hm0 : u₂.1.1.orderEmbOfFin u₂.1.2 0 ∈ u₂.1.1 := Finset.orderEmbOfFin_mem _ _ _
    have hm1 : u₂.1.1.orderEmbOfFin u₂.1.2 1 ∈ u₂.1.1 := Finset.orderEmbOfFin_mem _ _ _
    simp only [u₂, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    rcases hm0 with h0_eq | h0_eq <;> rcases hm1 with h1_eq | h1_eq
    all_goals first
      | exact ⟨h0_eq, h1_eq⟩
      | (rw [h0_eq, h1_eq] at h0; exact absurd h0 (by decide))
  have hu1_col : u₁.2.1.orderEmbOfFin u₁.2.2 0 = 0 ∧ u₁.2.1.orderEmbOfFin u₁.2.2 1 = 1 := hu1_emb
  have hu2_col : u₂.2.1.orderEmbOfFin u₂.2.2 0 = 2 ∧ u₂.2.1.orderEmbOfFin u₂.2.2 1 = 3 := hu2_emb
  have hvol1 : Matrix.matrixVolume (submatrixOf simpleMat u₁) = 8 := by
    rw [Matrix.matrixVolume_eq_abs_det, submatrixOf_def, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, hu1_emb.1, hu1_emb.2, hu1_col.1, hu1_col.2]
    norm_num [simpleMat]
  have hvol2 : Matrix.matrixVolume (submatrixOf simpleMat u₂) = 7 := by
    rw [Matrix.matrixVolume_eq_abs_det, submatrixOf_def, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, hu2_emb.1, hu2_emb.2, hu2_col.1, hu2_col.2]
    rw [simpleMat_22, simpleMat_33, simpleMat_23, simpleMat_32]
    have hex : Real.sqrt 3 * -Real.sqrt 3 - 2 * 2 = -7 := by nlinarith [hsq3]
    rw [hex]; norm_num
  have hloc1 : IsLocalMaxVolSubmatrix simpleMat u₁ := by
    rw [isLocalMaxVolSubmatrix_iff, hvol1]
    exact ⟨by norm_num, fun v _ _ ↦ simpleMat_two_by_two_det_bound_all v⟩
  have hloc2 : IsLocalMaxVolSubmatrix simpleMat u₂ := by
    rw [isLocalMaxVolSubmatrix_iff, hvol2]
    refine ⟨by norm_num, fun v hr _ ↦ ?_⟩
    rw [Matrix.matrixVolume_eq_abs_det, submatrixOf_def, Matrix.det_fin_two]
    set r0 := (v.1.1.orderEmbOfFin v.1.2) 0
    set r1 := (v.1.1.orderEmbOfFin v.1.2) 1
    set c0 := (v.2.1.orderEmbOfFin v.2.2) 0
    set c1 := (v.2.1.orderEmbOfFin v.2.2) 1
    have hrlt : r0 < r1 := (v.1.1.orderEmbOfFin v.1.2).strictMono (by decide : (0 : Fin 2) < 1)
    have hclt : c0 < c1 := (v.2.1.orderEmbOfFin v.2.2).strictMono (by decide : (0 : Fin 2) < 1)
    have hrmem : r0 ∈ v.1.1 ∧ r1 ∈ v.1.1 :=
      ⟨Finset.orderEmbOfFin_mem _ _ _, Finset.orderEmbOfFin_mem _ _ _⟩
    have hne_top : ¬ (r1.1 < 2 ∧ c1.1 < 2) := by
      rintro ⟨h1, _⟩
      have hdisj : {r0, r1} ⊆ v.1.1 \ u₂.1.1 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hrmem.1, by
            simp only [u₂, Finset.mem_insert, Finset.mem_singleton]; omega⟩
        · exact Finset.mem_sdiff.mpr ⟨hrmem.2, by
            simp only [u₂, Finset.mem_insert, Finset.mem_singleton]; omega⟩
      have h2 : 2 ≤ (v.1.1 \ u₂.1.1).card :=
        (Finset.card_pair (ne_of_lt hrlt)).symm.trans_le (Finset.card_le_card hdisj)
      omega
    simp only [Matrix.submatrix_apply]
    exact simpleMat_det_bound_of_ordered hrlt hclt hne_top
  exact ⟨hcard, hdeg, hvol1, hvol2, hloc1, hloc2⟩

end SimpleMatWitness

end Papers.arxiv_2405_04330
