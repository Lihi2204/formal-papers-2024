module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ellison, "Lower bounds and
   integrality gaps in simplicial decomposition", arXiv:2404.01279,
   https://arxiv.org/abs/2404.01279v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01279.RationalAdditivity

/-!
# Additivity of Integral Decomposition Volume $V_\mathbb{Z}$ under Disjoint Union

Formalization of the simplicial vertex-pushforward machinery and disjoint-union additivity results
from Section 7 of Matthew Ellison, *Lower bounds and integrality gaps in simplicial decomposition*
(`arXiv:2404.01279v1`):

1. **Simplicial vertex-map pushforwards**: `mapVertexCell` and `mapVertexChain` for arbitrary
   (not necessarily injective) vertex maps `r : V → W`, proving the chain-map identity
   `∂(r_* α) = r_* (∂α)` (collapsing degenerate simplices whose vertices collide under `r`) and
   non-expansiveness `|r_* α|_1 ≤ |α|_1`.
2. **Disjoint union (`main.tex` Theorem `thm:Z disjoint union` and Corollaries 1–2)**:
   `volZ_disjointUnion` (`V_ℤ(K ⊔ K') = V_ℤ(K) + V_ℤ(K')`),
   `exists_optimal_disjointUnion_split`, and `optimal_disjointUnion_simplex_dichotomy`.

## Main declarations

- `SimplexCell.imageCell`, `vertexEmbSign`, `mapVertexCell`, `mapVertexChain`,
  `simplexBoundary_mapVertexChain`, `l1Norm_mapVertexChain_le`.
- `volZ_disjointUnion`, `exists_optimal_disjointUnion_split`,
  `optimal_disjointUnion_simplex_dichotomy`.

## Source correspondence

- Section 7 (`main.tex`, lines 301–349):
  `volZ_disjointUnion` (Theorem 3), `exists_optimal_disjointUnion_split` (Corollary 1), and
  `optimal_disjointUnion_simplex_dichotomy` (Corollary 2).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Finsupp

namespace Papers.arxiv_2404_01279

/-! ### Simplicial pushforwards along arbitrary vertex maps -/

section VertexMap

/-- Image `n`-cell of `c : SimplexCell V n` under a vertex map `r : V → W` that is injective on
`c.1.1` (equivalently `(c.1.1.image r).card = n + 1`). -/
def SimplexCell.imageCell {V W : Type*} [DecidableEq W] {n : ℕ} (r : V → W) (c : SimplexCell V n)
    (h : (c.1.1.image r).card = n + 1) : SimplexCell W n :=
  ⟨⟨c.1.1.image r, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by omega))⟩, h⟩

@[simp]
theorem SimplexCell.imageCell_val {V W : Type*} [DecidableEq W] {n : ℕ} (r : V → W)
    (c : SimplexCell V n) (h : (c.1.1.image r).card = n + 1) :
    (c.imageCell r h).1.1 = c.1.1.image r := rfl

/-- Orientation sign `±1` induced by `r : V → W` on a cell `c`. -/
noncomputable def vertexEmbSign {V W : Type*} [LinearOrder V] [LinearOrder W] {n : ℕ}
    (r : V → W) (c : SimplexCell V n) : ℤ :=
  Equiv.Perm.sign (Tuple.sort (r ∘ c.1.1.orderEmbOfFin c.2))

theorem vertexEmbSign_def {V W : Type*} [LinearOrder V] [LinearOrder W] {n : ℕ}
    (r : V → W) (c : SimplexCell V n) :
    vertexEmbSign r c = Equiv.Perm.sign (Tuple.sort (r ∘ c.1.1.orderEmbOfFin c.2)) := rfl

theorem vertexEmbSign_eq_one_or_neg_one {V W : Type*} [LinearOrder V] [LinearOrder W] {n : ℕ}
    (r : V → W) (c : SimplexCell V n) :
    vertexEmbSign r c = 1 ∨ vertexEmbSign r c = -1 := by
  dsimp [vertexEmbSign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort (r ∘ c.1.1.orderEmbOfFin c.2))) with
    h | h <;> simp [h]

/-- Pushforward of a single `n`-cell along `r : V → W` (collapsing degenerate cells to `0`). -/
noncomputable def mapVertexCell {V W : Type*} [LinearOrder V] [LinearOrder W]
    (r : V → W) (R : Type*) [Ring R] {n : ℕ} (c : SimplexCell V n) : VertexChain W R n := by
  classical
  exact if h : (c.1.1.image r).card = n + 1 then
    (vertexEmbSign r c : R) • single (c.imageCell r h) 1
  else 0

/-- Linear simplicial pushforward `C_n(V; R) →ₗ[R] C_n(W; R)` along any vertex map `r : V → W`. -/
noncomputable def mapVertexChain {V W : Type*} [LinearOrder V] [LinearOrder W]
    (r : V → W) (R : Type*) [Ring R] (n : ℕ) :
    VertexChain V R n →ₗ[R] VertexChain W R n :=
  Finsupp.linearCombination R (mapVertexCell r R)

@[simp]
theorem mapVertexChain_single {V W : Type*} [LinearOrder V] [LinearOrder W]
    (r : V → W) (R : Type*) [Ring R] {n : ℕ} (c : SimplexCell V n) (a : R) :
    mapVertexChain r R n (single c a) = a • mapVertexCell r R c := by
  rw [mapVertexChain, Finsupp.linearCombination_single]

theorem mapVertexCell_of_injOn {V W : Type*} [LinearOrder V] [LinearOrder W]
    (r : V → W) (R : Type*) [Ring R] {n : ℕ} (c : SimplexCell V n)
    (h : (c.1.1.image r).card = n + 1) :
    mapVertexCell r R c = (vertexEmbSign r c : R) • single (c.imageCell r h) 1 := by
  classical
  dsimp [mapVertexCell]
  split_ifs
  rfl

theorem mapVertexCell_of_not_injOn {V W : Type*} [LinearOrder V] [LinearOrder W]
    (r : V → W) (R : Type*) [Ring R] {n : ℕ} (c : SimplexCell V n)
    (h : (c.1.1.image r).card ≠ n + 1) :
    mapVertexCell r R c = 0 := by
  classical
  dsimp [mapVertexCell]
  split_ifs with h'
  · exact absurd h' h
  · rfl

theorem mapVertexChain_eq_pushChain {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪ W) (R : Type*) [Ring R] (n : ℕ) (α : VertexChain V R n) :
    mapVertexChain f R n α = pushChain f R n α := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single c a =>
    have hcard : (c.1.1.image f).card = n + 1 := by
      rw [Finset.card_image_of_injective _ f.injective, c.2]
    have hcell : SimplexCell.imageCell f c hcard = SimplexCell.mapEmb f c := by
      ext1; ext1; simp [Finset.map_eq_image]
    rw [mapVertexChain_single, mapVertexCell_of_injOn f R c hcard, hcell, pushChain_single,
      smul_smul, vertexEmbSign, embSign_def]

theorem l1Norm_mapVertexCell_le {V W : Type*} [LinearOrder V] [LinearOrder W]
    (r : V → W) {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (c : SimplexCell V n) :
    l1Norm (mapVertexCell r R c) ≤ 1 := by
  by_cases h : (c.1.1.image r).card = n + 1
  · rw [mapVertexCell_of_injOn r R c h, smul_single, smul_eq_mul, mul_one, l1Norm_single]
    rcases vertexEmbSign_eq_one_or_neg_one r c with hs | hs <;> simp [hs]
  · rw [mapVertexCell_of_not_injOn r R c h, l1Norm_zero]
    exact zero_le_one

private lemma l1Norm_smul_le {V : Type*} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (a : R) (β : VertexChain V R n) :
    l1Norm (a • β) ≤ |a| * l1Norm β := by
  classical
  have h1 : l1Norm (a • β) = ∑ c ∈ β.support, |(a • β) c| :=
    Finsupp.sum_of_support_subset (a • β) Finsupp.support_smul (fun _ x ↦ |x|)
      (fun _ _ ↦ abs_zero)
  rw [h1, l1Norm_def, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact (abs_mul _ _).le

theorem l1Norm_mapVertexChain_le {V W : Type*} [LinearOrder V] [LinearOrder W]
    (r : V → W) {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (α : VertexChain V R n) :
    l1Norm (mapVertexChain r R n α) ≤ l1Norm α := by
  classical
  change l1Norm (mapVertexChain r R n α) ≤ ∑ c ∈ α.support, |α c|
  conv_lhs => rw [← Finsupp.sum_single α, Finsupp.sum, map_sum]
  have hsubadd : ∀ s : Finset (SimplexCell V n),
      l1Norm (∑ c ∈ s, mapVertexChain r R n (single c (α c))) ≤
        ∑ c ∈ s, l1Norm (mapVertexChain r R n (single c (α c))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (l1Norm_add_le _ _).trans (add_le_add_right ih _)
  refine (hsubadd α.support).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [mapVertexChain_single]
  calc l1Norm (α c • mapVertexCell r R c)
      ≤ |α c| * l1Norm (mapVertexCell r R c) := l1Norm_smul_le _ _
    _ ≤ |α c| * 1 := mul_le_mul_of_nonneg_left (l1Norm_mapVertexCell_le r c) (abs_nonneg _)
    _ = |α c| := mul_one _

private lemma perm_sign_succAbove_eq' {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (τ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 2))
    (h : ∀ i : Fin (n + 1), σ ((σ.symm j).succAbove i) = j.succAbove (τ i)) :
    (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (σ.symm j : ℕ) =
      (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℤ) := by
  classical
  let k : Fin (n + 2) := σ.symm j
  let e_k : Fin (n + 1) ≃ Set.range (Fin.succAboveEmb k) :=
    Equiv.ofInjective (Fin.succAboveEmb k) (Fin.succAboveEmb k).injective
  let ext_k : Equiv.Perm (Fin (n + 2)) := τ.extendDomain e_k
  let ψ : Equiv.Perm (Fin (n + 2)) :=
    { toFun := fun x ↦
        if hx : x = k then j else j.succAbove (Classical.choose (Fin.exists_succAbove_eq hx))
      invFun := fun y ↦
        if hy : y = j then k else k.succAbove (Classical.choose (Fin.exists_succAbove_eq hy))
      left_inv := fun x ↦ by
        by_cases hx : x = k
        · simp [hx]
        · set i := Classical.choose (Fin.exists_succAbove_eq hx)
          have hi : k.succAbove i = x := Classical.choose_spec (Fin.exists_succAbove_eq hx)
          have hne : j.succAbove i ≠ j := Fin.succAbove_ne j i
          have hid : Classical.choose (Fin.exists_succAbove_eq hne) = i :=
            Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
          dsimp
          split_ifs
          rw [hid, hi]
      right_inv := fun y ↦ by
        by_cases hy : y = j
        · simp [hy]
        · set i := Classical.choose (Fin.exists_succAbove_eq hy)
          have hi : j.succAbove i = y := Classical.choose_spec (Fin.exists_succAbove_eq hy)
          have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
          have hid : Classical.choose (Fin.exists_succAbove_eq hne) = i :=
            Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
          dsimp
          split_ifs
          rw [hid, hi] }
  have hσ_eq : σ = ψ * ext_k := by
    ext x
    by_cases hxk : x = k
    · rw [hxk]
      have hext : ext_k k = k :=
        Equiv.Perm.extendDomain_apply_not_subtype τ e_k (by
          rintro ⟨i, hi⟩
          exact Fin.succAbove_ne k i hi)
      rw [Equiv.Perm.coe_mul, Function.comp_apply, hext]
      have hψ_k : ψ k = j := by
        dsimp [ψ]
        split_ifs with hif
        · rfl
        · exact absurd rfl hif
      rw [hψ_k, show k = σ.symm j from rfl, Equiv.apply_symm_apply]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxk
      have hext : ext_k (k.succAbove i) = k.succAbove (τ i) :=
        Equiv.Perm.extendDomain_apply_image τ e_k i
      have hne' : k.succAbove (τ i) ≠ k := Fin.succAbove_ne k (τ i)
      have hid : Classical.choose (Fin.exists_succAbove_eq hne') = τ i :=
        Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne'))
      have hψ_val : ψ (k.succAbove (τ i)) = j.succAbove (τ i) := by
        dsimp [ψ]
        split_ifs with hif
        · exact absurd hif hne'
        · rw [hid]
      rw [Equiv.Perm.coe_mul, Function.comp_apply, hext, hψ_val, show k = σ.symm j from rfl, h i]
  have hψ_eq : ψ = (Fin.cycleRange j)⁻¹ * Fin.cycleRange k := by
    ext x
    by_cases hxk : x = k
    · rw [hxk]
      have hinv : (Fin.cycleRange j)⁻¹ 0 = j := by
        rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_self]
      have hψ_k : ψ k = j := by
        dsimp [ψ]
        split_ifs with hif
        · rfl
        · exact absurd rfl hif
      rw [hψ_k, Equiv.Perm.coe_mul, Function.comp_apply, Fin.cycleRange_self, hinv]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxk
      have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
      have hid : Classical.choose (Fin.exists_succAbove_eq hne) = i :=
        Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
      have hinv : (Fin.cycleRange j)⁻¹ i.succ = j.succAbove i :=
        Equiv.Perm.inv_eq_iff_eq.mpr (Fin.cycleRange_succAbove j i).symm
      simp only [ψ, Equiv.coe_fn_mk, dite_eq_right_iff.mpr (fun h0 ↦ False.elim (hne h0)),
        hid, Equiv.Perm.coe_mul, Function.comp_apply, Fin.cycleRange_succAbove, hinv]
  have hsign_cycle :
      ∀ m : Fin (n + 2), (Equiv.Perm.sign (Fin.cycleRange m) : ℤ) = (-1 : ℤ) ^ (m : ℕ) := by
    intro m
    rw [Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hsign_ψ : (Equiv.Perm.sign ψ : ℤ) = (-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k : ℕ) := by
    rw [hψ_eq, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul,
      hsign_cycle j, hsign_cycle k]
  have hk_symm : (ψ * ext_k).symm j = k := by rw [← hσ_eq]
  rw [hσ_eq, map_mul, Units.val_mul, hsign_ψ, Equiv.Perm.sign_extendDomain, hk_symm]
  have hpow2 : (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc ((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k : ℕ) * (Equiv.Perm.sign τ : ℤ)) * (-1 : ℤ) ^ (k : ℕ)
      = (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℤ) *
          ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k : ℕ)) := by ring
    _ = (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℤ) := by rw [hpow2, mul_one]

private lemma sort_comp_perm {n : ℕ} {W : Type*} [LinearOrder W]
    {g : Fin (n + 1) → W} (hg : Function.Injective g) (ψ : Equiv.Perm (Fin (n + 1))) :
    Tuple.sort (g ∘ ψ) = ψ⁻¹ * Tuple.sort g := by
  have hmono : Monotone ((g ∘ ψ) ∘ (ψ⁻¹ * Tuple.sort g)) := by
    have heq : (g ∘ ψ) ∘ (ψ⁻¹ * Tuple.sort g) = g ∘ Tuple.sort g := by
      ext i; simp
    rw [heq]
    exact Tuple.monotone_sort g
  have hinj : Function.Injective (g ∘ ψ) := hg.comp ψ.injective
  have huniq : ∀ τ : Equiv.Perm (Fin (n + 1)), Monotone ((g ∘ ψ) ∘ τ) → τ = Tuple.sort (g ∘ ψ) := by
    intro τ hτ
    have hstrict1 : StrictMono ((g ∘ ψ) ∘ τ) := hτ.strictMono_of_injective (hinj.comp τ.injective)
    have hstrict2 : StrictMono ((g ∘ ψ) ∘ Tuple.sort (g ∘ ψ)) :=
      (Tuple.monotone_sort (g ∘ ψ)).strictMono_of_injective
        (hinj.comp (Tuple.sort (g ∘ ψ)).injective)
    ext i
    have hval : ((g ∘ ψ) ∘ τ) i = ((g ∘ ψ) ∘ Tuple.sort (g ∘ ψ)) i := by
      have hord : OrderEmbedding.ofStrictMono ((g ∘ ψ) ∘ τ) hstrict1 =
          OrderEmbedding.ofStrictMono ((g ∘ ψ) ∘ Tuple.sort (g ∘ ψ)) hstrict2 := by
        refine (Finset.orderEmbOfFin_unique' (s := Finset.univ.image (g ∘ ψ))
          (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
          (fun k ↦ Finset.mem_image.mpr ⟨τ k, Finset.mem_univ _, rfl⟩)).trans
          (Finset.orderEmbOfFin_unique' _
            (fun k ↦ Finset.mem_image.mpr ⟨Tuple.sort (g ∘ ψ) k, Finset.mem_univ _, rfl⟩)).symm
      exact congrFun (congrArg DFunLike.coe hord) i
    exact congrArg Fin.val (hinj hval)
  exact (huniq (ψ⁻¹ * Tuple.sort g) hmono).symm

/-- `mapVertexChain` is a chain map: `∂(r_* α) = r_* (∂α)` for every vertex map `r : V → W`. -/
theorem simplexBoundary_mapVertexChain {V W : Type*} [LinearOrder V] [LinearOrder W]
    (r : V → W) (R : Type*) [Ring R] (n : ℕ) (α : VertexChain V R (n + 1)) :
    simplexBoundary W R n (mapVertexChain r R (n + 1) α) =
      mapVertexChain r R n (simplexBoundary V R n α) := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single c a =>
    revert c
    intro (c : SimplexCell V (n + 1))
    have hsingle : single c a = a • single c (1 : R) := by simp
    rw [hsingle, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [mapVertexChain_single, one_smul, simplexBoundary_single, map_sum]
    have hcard_le : (c.1.1.image r).card ≤ n + 2 :=
      calc (c.1.1.image r).card ≤ c.1.1.card := Finset.card_image_le
        _ = n + 2 := c.2
    by_cases hcard2 : (c.1.1.image r).card = n + 2
    · -- Case 1: `r` is injective on `c.1.1`.
      have hinj_on : Set.InjOn r (c.1.1 : Set V) :=
        Finset.card_image_iff.mp (hcard2.trans c.2.symm)
      rw [mapVertexCell_of_injOn r R c hcard2, map_smul, simplexBoundary_single, Finset.smul_sum]
      let g : Fin (n + 2) → W := r ∘ c.1.1.orderEmbOfFin c.2
      have hg_inj : Function.Injective g := by
        intro i j hij
        exact (c.1.1.orderEmbOfFin c.2).injective
          (hinj_on (Finset.orderEmbOfFin_mem c.1.1 c.2 i)
            (Finset.orderEmbOfFin_mem c.1.1 c.2 j) hij)
      let σ : Equiv.Perm (Fin (n + 2)) := Tuple.sort g
      have hstrict : StrictMono (g ∘ σ) :=
        (Tuple.monotone_sort g).strictMono_of_injective (hg_inj.comp σ.injective)
      have hmem_emb : ∀ i : Fin (n + 2), (g ∘ σ) i ∈ (SimplexCell.imageCell r c hcard2).1.1 := by
        intro i
        simp only [g, Function.comp_apply, SimplexCell.imageCell_val, Finset.mem_image]
        exact ⟨c.1.1.orderEmbOfFin c.2 (σ i), Finset.orderEmbOfFin_mem c.1.1 c.2 _, rfl⟩
      have hord_eq : OrderEmbedding.ofStrictMono (g ∘ σ) hstrict =
          (SimplexCell.imageCell r c hcard2).1.1.orderEmbOfFin
            (SimplexCell.imageCell r c hcard2).2 :=
        Finset.orderEmbOfFin_unique' (SimplexCell.imageCell r c hcard2).2 hmem_emb
      have hv_eq : ∀ i : Fin (n + 2),
          (SimplexCell.imageCell r c hcard2).vertexEmbedding i = g (σ i) := by
        intro i
        have h1 : OrderEmbedding.ofStrictMono (SimplexCell.imageCell r c hcard2).vertexEmbedding
            (SimplexCell.imageCell r c hcard2).strictMono_vertexEmbedding =
            (SimplexCell.imageCell r c hcard2).1.1.orderEmbOfFin
              (SimplexCell.imageCell r c hcard2).2 :=
          Finset.orderEmbOfFin_unique' (SimplexCell.imageCell r c hcard2).2
            (fun k ↦ (SimplexCell.imageCell r c hcard2).vertexEmbedding_mem k)
        exact congrFun (congrArg DFunLike.coe (h1.trans hord_eq.symm)) i
      have hc_ord : ∀ j : Fin (n + 2), c.vertexEmbedding j = c.1.1.orderEmbOfFin c.2 j := by
        intro j
        have h1 : OrderEmbedding.ofStrictMono c.vertexEmbedding c.strictMono_vertexEmbedding =
            c.1.1.orderEmbOfFin c.2 :=
          Finset.orderEmbOfFin_unique' c.2 (fun k ↦ c.vertexEmbedding_mem k)
        exact congrFun (congrArg DFunLike.coe h1) j
      symm
      refine Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_
      symm
      have hcard_j : ((c.face j).1.1.image r).card = n + 1 := by
        have hsub : ((c.face j).1.1 : Set V) ⊆ (c.1.1 : Set V) := by
          intro x hx
          rw [Finset.mem_coe, AbstractSimplicialComplex.RealizationCell.face_val] at hx
          exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase hx)
        rw [Finset.card_image_iff.mpr (hinj_on.mono hsub), (c.face j).2]
      have hface : (SimplexCell.imageCell r c hcard2).face (σ.symm j) =
          SimplexCell.imageCell r (c.face j) hcard_j := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        simp only [AbstractSimplicialComplex.RealizationCell.face_val, SimplexCell.imageCell_val,
          hv_eq (σ.symm j), Equiv.apply_symm_apply, g, Function.comp_apply, ← hc_ord j]
        ext w
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hwne, x, hxc, rfl⟩
          exact ⟨x, ⟨fun hxeq ↦ hwne (congrArg r hxeq), hxc⟩, rfl⟩
        · rintro ⟨x, ⟨hxne, hxc⟩, rfl⟩
          exact ⟨fun hr_eq ↦ hxne (hinj_on hxc (c.vertexEmbedding_mem j) hr_eq), x, hxc, rfl⟩
      let g_j : Fin (n + 1) → W := r ∘ (c.face j).1.1.orderEmbOfFin (c.face j).2
      have hface_emb : (c.face j).1.1.orderEmbOfFin (c.face j).2 =
          OrderEmbedding.ofStrictMono (c.1.1.orderEmbOfFin c.2 ∘ Fin.succAbove j)
            ((c.1.1.orderEmbOfFin c.2).strictMono.comp (Fin.strictMono_succAbove j)) := by
        refine (Finset.orderEmbOfFin_unique' (c.face j).2 fun i ↦ ?_).symm
        simp only [AbstractSimplicialComplex.RealizationCell.face_val,
          OrderEmbedding.coe_ofStrictMono, Function.comp_apply, hc_ord j, Finset.mem_erase]
        exact ⟨(c.1.1.orderEmbOfFin c.2).injective.ne (Fin.succAbove_ne j i),
          Finset.orderEmbOfFin_mem c.1.1 c.2 _⟩
      have hgj_eq : ∀ i : Fin (n + 1), g_j i = g (j.succAbove i) := by
        intro i
        dsimp [g_j, g]
        rw [hface_emb]
        rfl
      let τ : Equiv.Perm (Fin (n + 1)) := Tuple.sort g_j
      have hgj_inj : Function.Injective g_j := by
        intro a b hab
        rw [hgj_eq, hgj_eq] at hab
        exact (Fin.succAbove_right_injective).eq_iff.mp (hg_inj hab)
      have hstrict_j : StrictMono (g_j ∘ τ) :=
        (Tuple.monotone_sort g_j).strictMono_of_injective (hgj_inj.comp τ.injective)
      have hstrict_k : StrictMono (fun i : Fin (n + 1) ↦ g (σ ((σ.symm j).succAbove i))) :=
        hstrict.comp (Fin.strictMono_succAbove (σ.symm j))
      have hmem_j : ∀ i : Fin (n + 1),
          (g_j ∘ τ) i ∈ (SimplexCell.imageCell r (c.face j) hcard_j).1.1 := by
        intro i
        simp only [g_j, Function.comp_apply, SimplexCell.imageCell_val, Finset.mem_image]
        exact ⟨(c.face j).1.1.orderEmbOfFin (c.face j).2 (τ i),
          Finset.orderEmbOfFin_mem (c.face j).1.1 (c.face j).2 _, rfl⟩
      have hmem_k : ∀ i : Fin (n + 1),
          g (σ ((σ.symm j).succAbove i)) ∈ (SimplexCell.imageCell r (c.face j) hcard_j).1.1 := by
        intro i
        rw [← hface, AbstractSimplicialComplex.RealizationCell.face_val, ← hv_eq]
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ Fin.succAbove_ne (σ.symm j) i
            ((SimplexCell.imageCell r c hcard2).strictMono_vertexEmbedding.injective h),
           (SimplexCell.imageCell r c hcard2).vertexEmbedding_mem _⟩
      have hord_jk : OrderEmbedding.ofStrictMono
          (fun i ↦ g (σ ((σ.symm j).succAbove i))) hstrict_k =
          OrderEmbedding.ofStrictMono (g_j ∘ τ) hstrict_j :=
        (Finset.orderEmbOfFin_unique' (SimplexCell.imageCell r (c.face j) hcard_j).2 hmem_k).trans
          (Finset.orderEmbOfFin_unique' (SimplexCell.imageCell r (c.face j) hcard_j).2 hmem_j).symm
      have hperm_rel : ∀ i : Fin (n + 1), σ ((σ.symm j).succAbove i) = j.succAbove (τ i) := by
        intro i
        have hval := congrFun (congrArg DFunLike.coe hord_jk) i
        dsimp at hval
        rw [hgj_eq (τ i)] at hval
        exact hg_inj hval
      have hsign_int := perm_sign_succAbove_eq' σ τ j hperm_rel
      have hsign_R : ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ (σ.symm j : ℕ) =
          (-1 : R) ^ (j : ℕ) * ((Equiv.Perm.sign τ : ℤ) : R) := by
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
          congrArg (Int.cast : ℤ → R) hsign_int
      rw [hface, smul_smul, map_smul, mapVertexChain_single, one_smul,
        mapVertexCell_of_injOn r R (c.face j) hcard_j, smul_smul, vertexEmbSign, vertexEmbSign,
        hsign_R]
    · by_cases hcard1 : (c.1.1.image r).card = n + 1
      · -- Case 2: exact single collision `(c.1.1.image r).card = n + 1`.
        rw [mapVertexCell_of_not_injOn r R c (by omega), map_zero]
        have hnot_inj : ¬ Set.InjOn r (c.1.1 : Set V) := by
          intro hinj
          have := Finset.card_image_iff.mpr hinj
          omega
        dsimp [Set.InjOn] at hnot_inj
        push Not at hnot_inj
        obtain ⟨x₁, hx₁c, x₂, hx₂c, hr_eq, hx_ne⟩ := hnot_inj
        obtain ⟨k₁, -, hk₁⟩ := Finset.mem_image.mp (c.image_vertexEmbedding.symm ▸ hx₁c)
        obtain ⟨k₂, -, hk₂⟩ := Finset.mem_image.mp (c.image_vertexEmbedding.symm ▸ hx₂c)
        have hk_ne : k₁ ≠ k₂ := fun h ↦ hx_ne (hk₁.symm.trans (congrArg _ h |>.trans hk₂))
        have hex_ordered : ∃ j₁ j₂ : Fin (n + 2), j₁ < j₂ ∧
            r (c.vertexEmbedding j₁) = r (c.vertexEmbedding j₂) := by
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · exact ⟨k₁, k₂, hlt, by rw [hk₁, hk₂, hr_eq]⟩
          · exact ⟨k₂, k₁, hgt, by rw [hk₁, hk₂, hr_eq]⟩
        obtain ⟨j₁, j₂, hj12, hr_j12⟩ := hex_ordered
        have hj12_val : (j₁ : ℕ) < (j₂ : ℕ) := hj12
        have himg_j1 : (c.face j₁).1.1.image r = c.1.1.image r := by
          ext w
          simp only [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_image,
            Finset.mem_erase]
          constructor
          · rintro ⟨x, ⟨_, hxc⟩, rfl⟩; exact ⟨x, hxc, rfl⟩
          · rintro ⟨x, hxc, rfl⟩
            by_cases hxeq : x = c.vertexEmbedding j₁
            · subst hxeq
              exact ⟨c.vertexEmbedding j₂,
                ⟨c.vertexEmbedding.injective.ne hj12.ne', c.vertexEmbedding_mem j₂⟩, hr_j12.symm⟩
            · exact ⟨x, ⟨hxeq, hxc⟩, rfl⟩
        have himg_j2 : (c.face j₂).1.1.image r = c.1.1.image r := by
          ext w
          simp only [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_image,
            Finset.mem_erase]
          constructor
          · rintro ⟨x, ⟨_, hxc⟩, rfl⟩; exact ⟨x, hxc, rfl⟩
          · rintro ⟨x, hxc, rfl⟩
            by_cases hxeq : x = c.vertexEmbedding j₂
            · subst hxeq
              exact ⟨c.vertexEmbedding j₁,
                ⟨c.vertexEmbedding.injective.ne hj12.ne, c.vertexEmbedding_mem j₁⟩, hr_j12⟩
            · exact ⟨x, ⟨hxeq, hxc⟩, rfl⟩
        have hcard_j1 : ((c.face j₁).1.1.image r).card = n + 1 := by rw [himg_j1, hcard1]
        have hcard_j2 : ((c.face j₂).1.1.image r).card = n + 1 := by rw [himg_j2, hcard1]
        have hzero_other : ∀ j : Fin (n + 2), j ≠ j₁ → j ≠ j₂ →
            (-1 : R) ^ (j : ℕ) • mapVertexChain r R n (single (c.face j) (1 : R)) = 0 := by
          intro j hj1 hj2
          rw [mapVertexChain_single, one_smul, mapVertexCell_of_not_injOn, smul_zero]
          intro hcard_j
          have hinj_j : Set.InjOn r ((c.face j).1.1 : Set V) :=
            Finset.card_image_iff.mp (hcard_j.trans (c.face j).2.symm)
          have hmem1 : c.vertexEmbedding j₁ ∈ (c.face j).1.1 := by
            rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
            exact ⟨c.vertexEmbedding.injective.ne hj1.symm, c.vertexEmbedding_mem j₁⟩
          have hmem2 : c.vertexEmbedding j₂ ∈ (c.face j).1.1 := by
            rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
            exact ⟨c.vertexEmbedding.injective.ne hj2.symm, c.vertexEmbedding_mem j₂⟩
          exact hj12.ne (c.vertexEmbedding.injective (hinj_j hmem1 hmem2 hr_j12))
        have hsum_two :
            ∑ j : Fin (n + 2),
                (-1 : R) ^ (j : ℕ) • mapVertexChain r R n (single (c.face j) (1 : R)) =
              (-1 : R) ^ (j₁ : ℕ) • mapVertexChain r R n (single (c.face j₁) (1 : R)) +
                (-1 : R) ^ (j₂ : ℕ) • mapVertexChain r R n (single (c.face j₂) (1 : R)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj12.ne', Finset.mem_univ j₂⟩),
            ← add_assoc]
          have hrest0 : ∑ j ∈ (Finset.univ.erase j₁).erase j₂,
              (-1 : R) ^ (j : ℕ) • mapVertexChain r R n (single (c.face j) (1 : R)) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj2 := (Finset.mem_erase.mp hj).1
            have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            exact hzero_other j hj1 hj2
          rw [hrest0, add_zero]
        simp_rw [map_smul]
        rw [hsum_two, mapVertexChain_single, one_smul, mapVertexChain_single, one_smul,
          mapVertexCell_of_injOn r R (c.face j₁) hcard_j1,
          mapVertexCell_of_injOn r R (c.face j₂) hcard_j2]
        have hcell_eq : SimplexCell.imageCell r (c.face j₁) hcard_j1 =
            SimplexCell.imageCell r (c.face j₂) hcard_j2 := by
          ext1; ext1; exact himg_j1.trans himg_j2.symm
        -- Relate the two face vertex orderings via the cycle moving `i₁` to `i₂`
        let i₁ : Fin (n + 1) := ⟨j₁.1, by have := j₂.2; omega⟩
        let i₂ : Fin (n + 1) := ⟨j₂.1 - 1, by have := j₂.2; omega⟩
        let ψ : Equiv.Perm (Fin (n + 1)) := (Fin.cycleRange i₁)⁻¹ * Fin.cycleRange i₂
        have hc_ord : ∀ j : Fin (n + 2), c.vertexEmbedding j = c.1.1.orderEmbOfFin c.2 j := by
          intro j
          have h1 : OrderEmbedding.ofStrictMono c.vertexEmbedding c.strictMono_vertexEmbedding =
              c.1.1.orderEmbOfFin c.2 :=
            Finset.orderEmbOfFin_unique' c.2 (fun k ↦ c.vertexEmbedding_mem k)
          exact congrFun (congrArg DFunLike.coe h1) j
        have hface_emb : ∀ (j : Fin (n + 2)) (i : Fin (n + 1)),
            (c.face j).1.1.orderEmbOfFin (c.face j).2 i =
              c.vertexEmbedding (j.succAbove i) := by
          intro j i
          have h1 : (c.face j).1.1.orderEmbOfFin (c.face j).2 =
              OrderEmbedding.ofStrictMono (c.1.1.orderEmbOfFin c.2 ∘ Fin.succAbove j)
                ((c.1.1.orderEmbOfFin c.2).strictMono.comp (Fin.strictMono_succAbove j)) := by
            refine (Finset.orderEmbOfFin_unique' (c.face j).2 fun k ↦ ?_).symm
            simp only [AbstractSimplicialComplex.RealizationCell.face_val,
              OrderEmbedding.coe_ofStrictMono, Function.comp_apply, hc_ord j, Finset.mem_erase]
            exact ⟨(c.1.1.orderEmbOfFin c.2).injective.ne (Fin.succAbove_ne j k),
              Finset.orderEmbOfFin_mem c.1.1 c.2 _⟩
          have hv := congrFun (congrArg DFunLike.coe h1) i
          simp only [OrderEmbedding.coe_ofStrictMono, Function.comp_apply] at hv
          rw [hv, hc_ord]
        have hg_rel : (r ∘ (c.face j₁).1.1.orderEmbOfFin (c.face j₁).2) =
            (r ∘ (c.face j₂).1.1.orderEmbOfFin (c.face j₂).2) ∘ ψ := by
          ext i
          simp only [Function.comp_apply, hface_emb]
          have hψ_cases :
              (i = i₂ ∧ ψ i = i₁) ∨
              (i ≠ i₂ ∧
                (j₁.succAbove i = j₂.succAbove (ψ i))) := by
            by_cases hi2 : i = i₂
            · subst hi2
              left
              refine ⟨rfl, ?_⟩
              simp [ψ]
            · right
              refine ⟨hi2, ?_⟩
              obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi2
              have hψm : ψ (i₂.succAbove m) = i₁.succAbove m := by
                simp only [ψ, Equiv.Perm.coe_mul, Function.comp_apply, Fin.cycleRange_succAbove]
                rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_succAbove]
              rw [hψm]
              by_cases hm1 : (m : ℕ) < (j₁ : ℕ)
              · rw [Fin.succAbove_of_castSucc_lt i₂ m
                    (by change (m : ℕ) < (i₂ : ℕ); dsimp [i₂]; omega),
                  Fin.succAbove_of_castSucc_lt i₁ m
                    (by change (m : ℕ) < (i₁ : ℕ); dsimp [i₁]; omega),
                  Fin.succAbove_of_castSucc_lt j₁ m.castSucc (by change (m : ℕ) < (j₁ : ℕ); omega),
                  Fin.succAbove_of_castSucc_lt j₂ m.castSucc (by change (m : ℕ) < (j₂ : ℕ); omega)]
              · by_cases hm2 : (m : ℕ) < (j₂ : ℕ) - 1
                · rw [Fin.succAbove_of_castSucc_lt i₂ m
                      (by change (m : ℕ) < (i₂ : ℕ); dsimp [i₂]; omega),
                    Fin.succAbove_of_le_castSucc i₁ m
                      (by change (i₁ : ℕ) ≤ (m : ℕ); dsimp [i₁]; omega),
                    Fin.succAbove_of_le_castSucc j₁ m.castSucc
                      (by change (j₁ : ℕ) ≤ (m : ℕ); omega),
                    Fin.succAbove_of_castSucc_lt j₂ m.succ
                      (by change (m : ℕ) + 1 < (j₂ : ℕ); omega)]
                  ext; simp
                · rw [Fin.succAbove_of_le_castSucc i₂ m
                      (by change (i₂ : ℕ) ≤ (m : ℕ); dsimp [i₂]; omega),
                    Fin.succAbove_of_le_castSucc i₁ m
                      (by change (i₁ : ℕ) ≤ (m : ℕ); dsimp [i₁]; omega),
                    Fin.succAbove_of_le_castSucc j₁ m.succ
                      (by change (j₁ : ℕ) ≤ (m : ℕ) + 1; omega),
                    Fin.succAbove_of_le_castSucc j₂ m.succ
                      (by change (j₂ : ℕ) ≤ (m : ℕ) + 1; omega)]
          rcases hψ_cases with ⟨rfl, hψ⟩ | ⟨_, hidx⟩
          · rw [hψ]
            have h1 : j₁.succAbove i₂ = j₂ := by
              rw [Fin.succAbove_of_le_castSucc j₁ i₂
                (by change (j₁ : ℕ) ≤ (i₂ : ℕ); dsimp [i₂]; omega)]
              ext; simp [i₂]; omega
            have h2 : j₂.succAbove i₁ = j₁ := by
              rw [Fin.succAbove_of_castSucc_lt j₂ i₁
                (by change (i₁ : ℕ) < (j₂ : ℕ); dsimp [i₁]; omega)]
              ext; simp [i₁]
            rw [h1, h2, hr_j12]
          · rw [hidx]
        have hinj_g2 : Function.Injective (r ∘ (c.face j₂).1.1.orderEmbOfFin (c.face j₂).2) := by
          have hinj2 : Set.InjOn r ((c.face j₂).1.1 : Set V) :=
            Finset.card_image_iff.mp (hcard_j2.trans (c.face j₂).2.symm)
          intro a b hab
          exact (c.face j₂).1.1.orderEmbOfFin (c.face j₂).2 |>.injective
            (hinj2 (Finset.orderEmbOfFin_mem _ _ a) (Finset.orderEmbOfFin_mem _ _ b) hab)
        have hsort_rel : Tuple.sort (r ∘ (c.face j₁).1.1.orderEmbOfFin (c.face j₁).2) =
            ψ⁻¹ * Tuple.sort (r ∘ (c.face j₂).1.1.orderEmbOfFin (c.face j₂).2) := by
          rw [hg_rel]
          exact sort_comp_perm hinj_g2 ψ
        have hsign_cycle :
            ∀ m : Fin (n + 1), (Equiv.Perm.sign (Fin.cycleRange m) : ℤ) = (-1 : ℤ) ^ (m : ℕ) := by
          intro m
          rw [Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        have hsign_rel : vertexEmbSign r (c.face j₁) =
            (-1 : ℤ) ^ (i₁ : ℕ) * (-1 : ℤ) ^ (i₂ : ℕ) * vertexEmbSign r (c.face j₂) := by
          dsimp [vertexEmbSign]
          rw [hsort_rel, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul]
          have hψ_sign : (Equiv.Perm.sign ψ : ℤ) = (-1 : ℤ) ^ (i₁ : ℕ) * (-1 : ℤ) ^ (i₂ : ℕ) := by
            rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul,
              hsign_cycle i₁, hsign_cycle i₂]
          rw [hψ_sign]
        have hsign_R : (vertexEmbSign r (c.face j₁) : R) =
            (-1 : R) ^ (i₁ : ℕ) * (-1 : R) ^ (i₂ : ℕ) * (vertexEmbSign r (c.face j₂) : R) := by
          simpa using congrArg (Int.cast : ℤ → R) hsign_rel
        rw [hcell_eq, smul_smul, smul_smul, ← add_smul, hsign_R]
        suffices hcoeff0 :
            (-1 : R) ^ (j₁ : ℕ) * ((-1 : R) ^ (i₁ : ℕ) * (-1 : R) ^ (i₂ : ℕ) *
              (vertexEmbSign r (c.face j₂) : R)) +
            (-1 : R) ^ (j₂ : ℕ) * (vertexEmbSign r (c.face j₂) : R) = 0 by
          rw [hcoeff0, zero_smul]
        have hi_eq : (j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ)) + 1 = 2 * (j₁ : ℕ) + (j₂ : ℕ) := by
          dsimp [i₁, i₂]; omega
        have hpow_parity :
            (-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ))) + (-1 : R) ^ (j₂ : ℕ) = 0 := by
          have hneg : (-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ))) * (-1 : R) =
              (-1 : R) ^ (j₂ : ℕ) := by
            calc (-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ))) * (-1 : R)
                = (-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ)) + 1) := (pow_succ _ _).symm
              _ = (-1 : R) ^ (2 * (j₁ : ℕ) + (j₂ : ℕ)) := by rw [hi_eq]
              _ = ((-1 : R) ^ 2) ^ (j₁ : ℕ) * (-1 : R) ^ (j₂ : ℕ) := by rw [pow_add, pow_mul]
              _ = (-1 : R) ^ (j₂ : ℕ) := by norm_num
          calc (-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ))) + (-1 : R) ^ (j₂ : ℕ)
              = (-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ))) * 1 +
                  (-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ))) * (-1 : R) := by
                rw [mul_one, hneg]
            _ = (-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ))) * (1 + (-1 : R)) :=
                (mul_add _ _ _).symm
            _ = 0 := by rw [add_neg_cancel, mul_zero]
        calc (-1 : R) ^ (j₁ : ℕ) * ((-1 : R) ^ (i₁ : ℕ) * (-1 : R) ^ (i₂ : ℕ) *
                (vertexEmbSign r (c.face j₂) : R)) +
              (-1 : R) ^ (j₂ : ℕ) * (vertexEmbSign r (c.face j₂) : R)
            = ((-1 : R) ^ ((j₁ : ℕ) + ((i₁ : ℕ) + (i₂ : ℕ))) + (-1 : R) ^ (j₂ : ℕ)) *
                (vertexEmbSign r (c.face j₂) : R) := by
              rw [← mul_assoc, ← mul_assoc, ← add_mul, ← pow_add, ← pow_add, add_assoc]
          _ = 0 := by rw [hpow_parity, zero_mul]
      · -- Case 3: `(c.1.1.image r).card ≤ n`.
        have hlt_n : (c.1.1.image r).card ≤ n := by omega
        rw [mapVertexCell_of_not_injOn r R c (by omega), map_zero, Finset.sum_eq_zero]
        intro j _
        rw [map_smul, mapVertexChain_single, one_smul, mapVertexCell_of_not_injOn, smul_zero]
        have hsub_img : (c.face j).1.1.image r ⊆ c.1.1.image r :=
          Finset.image_subset_image (by
            rw [AbstractSimplicialComplex.RealizationCell.face_val]
            exact Finset.erase_subset _ _)
        have hle := Finset.card_le_card hsub_img
        omega

end VertexMap

/-! ### Integral additivity for disjoint union (Theorem 3 and Corollaries 1–2) -/

section IntegralDisjointUnion

/-- Combined $\ell^1$-contraction bound `|r₁_* α|_1 + |r₂_* α|_1 ≤ |α|_1` whenever every cell is
collapsed by at least one of `r₁, r₂`. -/
theorem l1Norm_mapVertexChain_add_le
    {V W₁ W₂ : Type*} [LinearOrder V] [LinearOrder W₁] [LinearOrder W₂]
    (r₁ : V → W₁) (r₂ : V → W₂) {n : ℕ} (α : VertexChain V ℤ n)
    (hcell : ∀ c : SimplexCell V n,
      l1Norm (mapVertexCell r₁ ℤ c) + l1Norm (mapVertexCell r₂ ℤ c) ≤ 1) :
    l1Norm (mapVertexChain r₁ ℤ n α) + l1Norm (mapVertexChain r₂ ℤ n α) ≤ l1Norm α := by
  classical
  change l1Norm (mapVertexChain r₁ ℤ n α) + l1Norm (mapVertexChain r₂ ℤ n α) ≤
    ∑ c ∈ α.support, |α c|
  conv_lhs => rw [← Finsupp.sum_single α, Finsupp.sum, map_sum, map_sum]
  have hsub1 : ∀ s : Finset (SimplexCell V n),
      l1Norm (∑ c ∈ s, mapVertexChain r₁ ℤ n (single c (α c))) ≤
        ∑ c ∈ s, l1Norm (mapVertexChain r₁ ℤ n (single c (α c))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (l1Norm_add_le _ _).trans (add_le_add_right ih _)
  have hsub2 : ∀ s : Finset (SimplexCell V n),
      l1Norm (∑ c ∈ s, mapVertexChain r₂ ℤ n (single c (α c))) ≤
        ∑ c ∈ s, l1Norm (mapVertexChain r₂ ℤ n (single c (α c))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (l1Norm_add_le _ _).trans (add_le_add_right ih _)
  calc l1Norm (∑ c ∈ α.support, mapVertexChain r₁ ℤ n (single c (α c))) +
        l1Norm (∑ c ∈ α.support, mapVertexChain r₂ ℤ n (single c (α c)))
      ≤ (∑ c ∈ α.support, l1Norm (mapVertexChain r₁ ℤ n (single c (α c)))) +
        (∑ c ∈ α.support, l1Norm (mapVertexChain r₂ ℤ n (single c (α c)))) :=
        add_le_add (hsub1 _) (hsub2 _)
    _ = ∑ c ∈ α.support,
        (l1Norm (mapVertexChain r₁ ℤ n (single c (α c))) +
          l1Norm (mapVertexChain r₂ ℤ n (single c (α c)))) :=
        (Finset.sum_add_distrib).symm
    _ ≤ ∑ c ∈ α.support, |α c| := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [mapVertexChain_single, mapVertexChain_single]
        calc l1Norm (α c • mapVertexCell r₁ ℤ c) + l1Norm (α c • mapVertexCell r₂ ℤ c)
            ≤ |α c| * l1Norm (mapVertexCell r₁ ℤ c) +
                |α c| * l1Norm (mapVertexCell r₂ ℤ c) :=
              add_le_add (l1Norm_smul_le _ _) (l1Norm_smul_le _ _)
          _ = |α c| * (l1Norm (mapVertexCell r₁ ℤ c) + l1Norm (mapVertexCell r₂ ℤ c)) :=
              (mul_add _ _ _).symm
          _ ≤ |α c| * 1 := mul_le_mul_of_nonneg_left (hcell c) (abs_nonneg _)
          _ = |α c| := mul_one _

private lemma disjointUnion_cell_proj_bound
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (r₁ : V ⊕ₗ V' → V) (r₂ : V ⊕ₗ V' → V') (v₀ : V) (v'₀ : V')
    (hr₁_inr : ∀ v' : V', r₁ (toLex (Sum.inr v')) = v₀)
    (hr₂_inl : ∀ v : V, r₂ (toLex (Sum.inl v)) = v'₀)
    (T : SimplexCell (V ⊕ₗ V') (n + 2)) :
    l1Norm (mapVertexCell r₁ ℤ T) + l1Norm (mapVertexCell r₂ ℤ T) ≤ 1 := by
  classical
  by_cases h1 : (T.1.1.image r₁).card = n + 3
  · have hinj1 : Set.InjOn r₁ (T.1.1 : Set (V ⊕ₗ V')) :=
      Finset.card_image_iff.mp (h1.trans T.2.symm)
    have hnot2 : (T.1.1.image r₂).card ≠ n + 3 := by
      intro h2
      have hinj2 : Set.InjOn r₂ (T.1.1 : Set (V ⊕ₗ V')) :=
        Finset.card_image_iff.mp (h2.trans T.2.symm)
      let s₁ := T.1.1.filter (fun w ↦ (ofLex w).isLeft)
      let s₂ := T.1.1.filter (fun w ↦ (ofLex w).isRight)
      have hs1_le : s₁.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        refine hinj2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ?_
        rcases ha_lex : ofLex a with va | va' <;> rcases hb_lex : ofLex b with vb | vb' <;>
          simp [s₁, ha_lex, hb_lex] at ha hb
        rw [← toLex_ofLex a, ← toLex_ofLex b, ha_lex, hb_lex, hr₂_inl, hr₂_inl]
      have hs2_le : s₂.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        refine hinj1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ?_
        rcases ha_lex : ofLex a with va | va' <;> rcases hb_lex : ofLex b with vb | vb' <;>
          simp [s₂, ha_lex, hb_lex] at ha hb
        rw [← toLex_ofLex a, ← toLex_ofLex b, ha_lex, hb_lex, hr₁_inr, hr₁_inr]
      have hunion : s₁ ∪ s₂ = T.1.1 := by
        ext w; rcases hw : ofLex w with v | v' <;> simp [s₁, s₂, hw]
      have htot : T.1.1.card ≤ s₁.card + s₂.card := by
        rw [← hunion]; exact Finset.card_union_le s₁ s₂
      have hcardT : T.1.1.card = n + 3 := T.2
      omega
    rw [mapVertexCell_of_not_injOn r₂ ℤ T hnot2, l1Norm_zero, add_zero]
    exact l1Norm_mapVertexCell_le r₁ T
  · rw [mapVertexCell_of_not_injOn r₁ ℤ T h1, l1Norm_zero, zero_add]
    exact l1Norm_mapVertexCell_le r₂ T

private lemma mapVertexChain_lexInl_id
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (r₁ : V ⊕ₗ V' → V) (hr₁ : ∀ v : V, r₁ (toLex (Sum.inl v)) = v)
    (κ : VertexChain V ℤ (n + 1)) :
    mapVertexChain r₁ ℤ (n + 1)
      (mapVertexChain (lexInl V V').toEmbedding ℤ (n + 1) κ) = κ := by
  classical
  induction κ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | single c a =>
    revert c
    intro (c : SimplexCell V (n + 1))
    let c' := SimplexCell.mapEmb (lexInl V V').toEmbedding c
    rw [mapVertexChain_eq_pushChain, pushChain_orderEmbedding_single, mapVertexChain_single]
    have hcard : (c'.1.1.image r₁).card = n + 2 := by
      have himg : c'.1.1.image r₁ = c.1.1 := by
        ext x; simp [c', SimplexCell.mapEmb_val, Finset.mem_map, hr₁]
      rw [himg, c.2]
    rw [mapVertexCell_of_injOn r₁ ℤ c' hcard]
    have hcell : SimplexCell.imageCell r₁ c' hcard = c := by
      ext1; ext1; ext x; simp [c', SimplexCell.mapEmb_val, Finset.mem_map, hr₁]
    have hsign1 : vertexEmbSign r₁ c' = 1 := by
      rw [vertexEmbSign]
      have hmono : Monotone (r₁ ∘ c'.1.1.orderEmbOfFin c'.2) := by
        intro i j hij
        have hlt := (c'.1.1.orderEmbOfFin c'.2).monotone hij
        have hmem_i := Finset.orderEmbOfFin_mem c'.1.1 c'.2 i
        have hmem_j := Finset.orderEmbOfFin_mem c'.1.1 c'.2 j
        simp only [c', SimplexCell.mapEmb_val, Finset.mem_map,
          RelEmbedding.coe_toEmbedding, lexInl_apply] at hmem_i hmem_j
        obtain ⟨x, _, hxi⟩ := hmem_i
        obtain ⟨y, _, hyj⟩ := hmem_j
        have hxi' : c'.1.1.orderEmbOfFin c'.2 i = toLex (Sum.inl x) := hxi.symm
        have hyj' : c'.1.1.orderEmbOfFin c'.2 j = toLex (Sum.inl y) := hyj.symm
        change r₁ (c'.1.1.orderEmbOfFin c'.2 i) ≤ r₁ (c'.1.1.orderEmbOfFin c'.2 j)
        rw [hxi', hyj'] at hlt ⊢
        simpa [hr₁] using (lexInl V V').le_iff_le.mp hlt
      rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.Perm.sign_refl, Units.val_one]
    rw [hcell, hsign1, Int.cast_one, one_smul, smul_single, smul_eq_mul, mul_one]

private lemma mapVertexChain_lexInr_id
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (r₂ : V ⊕ₗ V' → V') (hr₂ : ∀ v' : V', r₂ (toLex (Sum.inr v')) = v')
    (κ' : VertexChain V' ℤ (n + 1)) :
    mapVertexChain r₂ ℤ (n + 1)
      (mapVertexChain (lexInr V V').toEmbedding ℤ (n + 1) κ') = κ' := by
  classical
  induction κ' using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | single c a =>
    revert c
    intro (c : SimplexCell V' (n + 1))
    let c' := SimplexCell.mapEmb (lexInr V V').toEmbedding c
    rw [mapVertexChain_eq_pushChain, pushChain_orderEmbedding_single, mapVertexChain_single]
    have hcard : (c'.1.1.image r₂).card = n + 2 := by
      have himg : c'.1.1.image r₂ = c.1.1 := by
        ext x; simp [c', SimplexCell.mapEmb_val, Finset.mem_map, hr₂]
      rw [himg, c.2]
    rw [mapVertexCell_of_injOn r₂ ℤ c' hcard]
    have hcell : SimplexCell.imageCell r₂ c' hcard = c := by
      ext1; ext1; ext x; simp [c', SimplexCell.mapEmb_val, Finset.mem_map, hr₂]
    have hsign1 : vertexEmbSign r₂ c' = 1 := by
      rw [vertexEmbSign]
      have hmono : Monotone (r₂ ∘ c'.1.1.orderEmbOfFin c'.2) := by
        intro i j hij
        have hlt := (c'.1.1.orderEmbOfFin c'.2).monotone hij
        have hmem_i := Finset.orderEmbOfFin_mem c'.1.1 c'.2 i
        have hmem_j := Finset.orderEmbOfFin_mem c'.1.1 c'.2 j
        simp only [c', SimplexCell.mapEmb_val, Finset.mem_map,
          RelEmbedding.coe_toEmbedding, lexInr_apply] at hmem_i hmem_j
        obtain ⟨x, _, hxi⟩ := hmem_i
        obtain ⟨y, _, hyj⟩ := hmem_j
        have hxi' : c'.1.1.orderEmbOfFin c'.2 i = toLex (Sum.inr x) := hxi.symm
        have hyj' : c'.1.1.orderEmbOfFin c'.2 j = toLex (Sum.inr y) := hyj.symm
        change r₂ (c'.1.1.orderEmbOfFin c'.2 i) ≤ r₂ (c'.1.1.orderEmbOfFin c'.2 j)
        rw [hxi', hyj'] at hlt ⊢
        simpa [hr₂] using (lexInr V V').le_iff_le.mp hlt
      rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.Perm.sign_refl, Units.val_one]
    rw [hcell, hsign1, Int.cast_one, one_smul, smul_single, smul_eq_mul, mul_one]

private lemma mapVertexChain_lexInr_const_zero
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (r₁ : V ⊕ₗ V' → V) (v₀ : V) (hr₁ : ∀ v' : V', r₁ (toLex (Sum.inr v')) = v₀)
    (κ' : VertexChain V' ℤ (n + 1)) :
    mapVertexChain r₁ ℤ (n + 1)
      (mapVertexChain (lexInr V V').toEmbedding ℤ (n + 1) κ') = 0 := by
  classical
  induction κ' using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy, add_zero]
  | single c a =>
    revert c
    intro (c : SimplexCell V' (n + 1))
    rw [mapVertexChain_eq_pushChain, pushChain_orderEmbedding_single,
      mapVertexChain_single, mapVertexCell_of_not_injOn, smul_zero]
    have hsub :
        (SimplexCell.mapEmb (lexInr V V').toEmbedding c).1.1.image r₁ ⊆ ({v₀} : Finset V) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      simp only [SimplexCell.mapEmb_val, Finset.mem_map,
        RelEmbedding.coe_toEmbedding, lexInr_apply] at hw
      obtain ⟨y, _, rfl⟩ := hw
      simp [hr₁]
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega

private lemma mapVertexChain_lexInl_const_zero
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {n : ℕ}
    (r₂ : V ⊕ₗ V' → V') (v'₀ : V') (hr₂ : ∀ v : V, r₂ (toLex (Sum.inl v)) = v'₀)
    (κ : VertexChain V ℤ (n + 1)) :
    mapVertexChain r₂ ℤ (n + 1)
      (mapVertexChain (lexInl V V').toEmbedding ℤ (n + 1) κ) = 0 := by
  classical
  induction κ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy, add_zero]
  | single c a =>
    revert c
    intro (c : SimplexCell V (n + 1))
    rw [mapVertexChain_eq_pushChain, pushChain_orderEmbedding_single,
      mapVertexChain_single, mapVertexCell_of_not_injOn, smul_zero]
    have hsub :
        (SimplexCell.mapEmb (lexInl V V').toEmbedding c).1.1.image r₂ ⊆ ({v'₀} : Finset V') := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      simp only [SimplexCell.mapEmb_val, Finset.mem_map,
        RelEmbedding.coe_toEmbedding, lexInl_apply] at hw
      obtain ⟨y, _, rfl⟩ := hw
      simp [hr₂]
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega

/-- **Theorem 3 (`main.tex` Theorem `thm:Z disjoint union`)**: integral simplicial decomposition
volume is additive under disjoint union of admissible `d`-complexes:
`V_ℤ(K ⊔ K') = V_ℤ(K) + V_ℤ(K')`. -/
theorem volZ_disjointUnion
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d) :
    volZ (K.disjointUnion K').chain = volZ K.chain + volZ K'.chain := by
  classical
  let f₁ : V ↪ V ⊕ₗ V' := (lexInl V V').toEmbedding
  let f₂ : V' ↪ V ⊕ₗ V' := (lexInr V V').toEmbedding
  have hupper : volZ (K.disjointUnion K').chain ≤ volZ K.chain + volZ K'.chain := by
    obtain ⟨α₁, hα₁, hnorm₁⟩ := exists_isDecomp_volZ K.exists_isDecomp_Z_all
    obtain ⟨α₂, hα₂, hnorm₂⟩ := exists_isDecomp_volZ K'.exists_isDecomp_Z_all
    let β : VertexChain (V ⊕ₗ V') ℤ (d + 1) :=
      pushChain f₁ ℤ (d + 1) α₁ + pushChain f₂ ℤ (d + 1) α₂
    have hβ : IsDecomp ℤ (K.disjointUnion K').chain β := by
      rw [isDecomp_def, AdmissibleComplex.disjointUnion_chain]
      dsimp [β, f₁, f₂]
      rw [map_add, simplexBoundary_pushChain, simplexBoundary_pushChain, hα₁, hα₂]
    have hle := volZ_le_of_isDecomp hβ
    have hnormβ : l1Norm β ≤ (volZ K.chain : ℤ) + (volZ K'.chain : ℤ) := by
      calc l1Norm β
          ≤ l1Norm (pushChain f₁ ℤ (d + 1) α₁) + l1Norm (pushChain f₂ ℤ (d + 1) α₂) :=
            l1Norm_add_le _ _
        _ = l1Norm α₁ + l1Norm α₂ := by rw [l1Norm_pushChain, l1Norm_pushChain]
        _ = (volZ K.chain : ℤ) + (volZ K'.chain : ℤ) := by rw [hnorm₁, hnorm₂]
    omega
  have hlower : volZ K.chain + volZ K'.chain ≤ volZ (K.disjointUnion K').chain := by
    cases d with
    | zero => exact absurd K.one_le_dim (by omega)
    | succ n =>
      rcases isEmpty_or_nonempty V with hV | hV
      · have hk1 : K.chain = 0 := by
          ext c; exact False.elim (hV.false (c.vertexEmbedding 0))
        have h0_1 : volZ K.chain = 0 := by
          rw [hk1]
          have h := volZ_eq_of_isOptimal (V := V) (d := n + 1) (α := 0)
            (by rw [isDecomp_def, map_zero])
            (fun β _ ↦ by rw [l1Norm_zero]; exact l1Norm_nonneg β)
          rw [l1Norm_zero] at h
          exact Nat.cast_eq_zero.mp h
        rw [h0_1, zero_add]
        obtain ⟨α, hα, hnormα⟩ :=
          exists_isDecomp_volZ (K.disjointUnion K').exists_isDecomp_Z_all
        let r₂ : V ⊕ₗ V' → V' := fun w ↦
          match ofLex w with
          | Sum.inl v => False.elim (hV.false v)
          | Sum.inr v' => v'
        have hdecomp₂ : IsDecomp ℤ K'.chain (mapVertexChain r₂ ℤ (n + 2) α) := by
          rw [isDecomp_def, simplexBoundary_mapVertexChain, hα,
            AdmissibleComplex.disjointUnion_chain, map_add,
            ← mapVertexChain_eq_pushChain, ← mapVertexChain_eq_pushChain]
          have h1_0 : mapVertexChain r₂ ℤ (n + 1) (mapVertexChain f₁ ℤ (n + 1) K.chain) = 0 := by
            rw [hk1, map_zero, map_zero]
          rw [h1_0, zero_add]
          exact mapVertexChain_lexInr_id r₂ (fun _ ↦ rfl) K'.chain
        have hle2 := volZ_le_of_isDecomp hdecomp₂
        have hnorm2 := l1Norm_mapVertexChain_le r₂ α
        change (volZ K'.chain : ℤ) ≤ l1Norm (mapVertexChain r₂ ℤ (n + 1 + 1) α) at hle2
        change l1Norm (mapVertexChain r₂ ℤ (n + 1 + 1) α) ≤ l1Norm α at hnorm2
        omega
      · rcases isEmpty_or_nonempty V' with hV' | hV'
        · have hk2 : K'.chain = 0 := by
            ext c; exact False.elim (hV'.false (c.vertexEmbedding 0))
          have h0_2 : volZ K'.chain = 0 := by
            rw [hk2]
            have h := volZ_eq_of_isOptimal (V := V') (d := n + 1) (α := 0)
              (by rw [isDecomp_def, map_zero])
              (fun β _ ↦ by rw [l1Norm_zero]; exact l1Norm_nonneg β)
            rw [l1Norm_zero] at h
            exact Nat.cast_eq_zero.mp h
          rw [h0_2, add_zero]
          obtain ⟨α, hα, hnormα⟩ :=
            exists_isDecomp_volZ (K.disjointUnion K').exists_isDecomp_Z_all
          let r₁ : V ⊕ₗ V' → V := fun w ↦
            match ofLex w with
            | Sum.inl v => v
            | Sum.inr v' => False.elim (hV'.false v')
          have hdecomp₁ : IsDecomp ℤ K.chain (mapVertexChain r₁ ℤ (n + 2) α) := by
            rw [isDecomp_def, simplexBoundary_mapVertexChain, hα,
              AdmissibleComplex.disjointUnion_chain, map_add,
              ← mapVertexChain_eq_pushChain, ← mapVertexChain_eq_pushChain]
            have h2_0 : mapVertexChain r₁ ℤ (n + 1) (mapVertexChain f₂ ℤ (n + 1) K'.chain) = 0 := by
              rw [hk2, map_zero, map_zero]
            rw [h2_0, add_zero]
            exact mapVertexChain_lexInl_id (V' := V') r₁ (fun _ ↦ rfl) K.chain
          have hle1 := volZ_le_of_isDecomp hdecomp₁
          have hnorm1 := l1Norm_mapVertexChain_le r₁ α
          change (volZ K.chain : ℤ) ≤ l1Norm (mapVertexChain r₁ ℤ (n + 1 + 1) α) at hle1
          change l1Norm (mapVertexChain r₁ ℤ (n + 1 + 1) α) ≤ l1Norm α at hnorm1
          omega
        · obtain ⟨v₀⟩ := hV
          obtain ⟨v'₀⟩ := hV'
          let r₁ : V ⊕ₗ V' → V := fun w ↦
            match ofLex w with
            | Sum.inl v => v
            | Sum.inr _ => v₀
          let r₂ : V ⊕ₗ V' → V' := fun w ↦
            match ofLex w with
            | Sum.inl _ => v'₀
            | Sum.inr v' => v'
          obtain ⟨α, hα, hnormα⟩ :=
            exists_isDecomp_volZ (K.disjointUnion K').exists_isDecomp_Z_all
          have hdecomp₁ : IsDecomp ℤ K.chain (mapVertexChain r₁ ℤ (n + 2) α) := by
            rw [isDecomp_def, simplexBoundary_mapVertexChain, hα,
              AdmissibleComplex.disjointUnion_chain, map_add,
              ← mapVertexChain_eq_pushChain, ← mapVertexChain_eq_pushChain,
              mapVertexChain_lexInl_id r₁ (fun _ ↦ rfl),
              mapVertexChain_lexInr_const_zero r₁ v₀ (fun _ ↦ rfl), add_zero]
          have hdecomp₂ : IsDecomp ℤ K'.chain (mapVertexChain r₂ ℤ (n + 2) α) := by
            rw [isDecomp_def, simplexBoundary_mapVertexChain, hα,
              AdmissibleComplex.disjointUnion_chain, map_add,
              ← mapVertexChain_eq_pushChain, ← mapVertexChain_eq_pushChain,
              mapVertexChain_lexInl_const_zero r₂ v'₀ (fun _ ↦ rfl),
              mapVertexChain_lexInr_id r₂ (fun _ ↦ rfl), zero_add]
          have hnorm_sum := l1Norm_mapVertexChain_add_le r₁ r₂ α
            (disjointUnion_cell_proj_bound r₁ r₂ v₀ v'₀ (fun _ ↦ rfl) (fun _ ↦ rfl))
          change l1Norm (mapVertexChain r₁ ℤ (n + 1 + 1) α) +
            l1Norm (mapVertexChain r₂ ℤ (n + 1 + 1) α) ≤ l1Norm α at hnorm_sum
          have hle1 := volZ_le_of_isDecomp hdecomp₁
          have hle2 := volZ_le_of_isDecomp hdecomp₂
          change (volZ K.chain : ℤ) ≤ l1Norm (mapVertexChain r₁ ℤ (n + 1 + 1) α) at hle1
          change (volZ K'.chain : ℤ) ≤ l1Norm (mapVertexChain r₂ ℤ (n + 1 + 1) α) at hle2
          omega
  exact le_antisymm hupper hlower

/-- **Corollary 1 (`main.tex` Section 7, lines 330–335)**: there exists an optimal integral
decomposition `α'` of `K ⊔ K'` such that every simplex in `α'.support` lies either entirely on
the vertices of `K` or entirely on the vertices of `K'`. -/
theorem exists_optimal_disjointUnion_split
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d) :
    ∃ α' : VertexChain (V ⊕ₗ V') ℤ (d + 1),
      IsDecomp ℤ (K.disjointUnion K').chain α' ∧
      l1Norm α' = (volZ (K.disjointUnion K').chain : ℤ) ∧
      ∀ T ∈ α'.support,
        (∀ w ∈ T.1.1, w ∈ Set.range (lexInl V V')) ∨
        (∀ w ∈ T.1.1, w ∈ Set.range (lexInr V V')) := by
  classical
  let f₁ : V ↪ V ⊕ₗ V' := (lexInl V V').toEmbedding
  let f₂ : V' ↪ V ⊕ₗ V' := (lexInr V V').toEmbedding
  obtain ⟨α₁, hα₁, hnorm₁⟩ := exists_isDecomp_volZ K.exists_isDecomp_Z_all
  obtain ⟨α₂, hα₂, hnorm₂⟩ := exists_isDecomp_volZ K'.exists_isDecomp_Z_all
  let α' : VertexChain (V ⊕ₗ V') ℤ (d + 1) :=
    pushChain f₁ ℤ (d + 1) α₁ + pushChain f₂ ℤ (d + 1) α₂
  have hdecomp : IsDecomp ℤ (K.disjointUnion K').chain α' := by
    rw [isDecomp_def, AdmissibleComplex.disjointUnion_chain]
    dsimp [α', f₁, f₂]
    rw [map_add, simplexBoundary_pushChain, simplexBoundary_pushChain, hα₁, hα₂]
  have hnorm_le : l1Norm α' ≤ (volZ (K.disjointUnion K').chain : ℤ) := by
    rw [volZ_disjointUnion]
    calc l1Norm α'
        ≤ l1Norm (pushChain f₁ ℤ (d + 1) α₁) + l1Norm (pushChain f₂ ℤ (d + 1) α₂) :=
          l1Norm_add_le _ _
      _ = l1Norm α₁ + l1Norm α₂ := by rw [l1Norm_pushChain, l1Norm_pushChain]
      _ = (volZ K.chain : ℤ) + (volZ K'.chain : ℤ) := by rw [hnorm₁, hnorm₂]
      _ = ((volZ K.chain + volZ K'.chain : ℕ) : ℤ) := by push_cast; rfl
  have hnorm_ge : (volZ (K.disjointUnion K').chain : ℤ) ≤ l1Norm α' := volZ_le_of_isDecomp hdecomp
  refine ⟨α', hdecomp, le_antisymm hnorm_le hnorm_ge, fun T hT ↦ ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hT
  by_cases h1 : pushChain f₁ ℤ (d + 1) α₁ T ≠ 0
  · left
    by_cases hex : ∃ c₁ : SimplexCell V (d + 1), c₁.mapEmb f₁ = T
    · obtain ⟨c₁, rfl⟩ := hex
      intro w hw
      rw [SimplexCell.mapEmb_val, Finset.mem_map] at hw
      obtain ⟨v, _, rfl⟩ := hw
      exact ⟨v, rfl⟩
    · push Not at hex
      exact False.elim (h1 (pushChain_apply_of_not_mem_range f₁ ℤ α₁ T hex))
  · push Not at h1
    rw [h1, zero_add] at hT
    right
    by_cases hex : ∃ c₂ : SimplexCell V' (d + 1), c₂.mapEmb f₂ = T
    · obtain ⟨c₂, rfl⟩ := hex
      intro w hw
      rw [SimplexCell.mapEmb_val, Finset.mem_map] at hw
      obtain ⟨v', _, rfl⟩ := hw
      exact ⟨v', rfl⟩
    · push Not at hex
      exact False.elim (hT (pushChain_apply_of_not_mem_range f₂ ℤ α₂ T hex))

/-- **Corollary 2 (`main.tex` Section 7, lines 337–349)**: for any optimal integral decomposition
`α` of `K ⊔ K'`, every simplex `T` with non-zero coefficient in `α` lies either entirely in `K`,
entirely in `K'`, in `K` except for one vertex in `K'`, or in `K'` except for one vertex in `K`. -/
theorem optimal_disjointUnion_simplex_dichotomy
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {α : VertexChain (V ⊕ₗ V') ℤ (d + 1)}
    (hdecomp : IsDecomp ℤ (K.disjointUnion K').chain α)
    (hopt : l1Norm α = (volZ (K.disjointUnion K').chain : ℤ))
    {T : SimplexCell (V ⊕ₗ V') (d + 1)} (hT : T ∈ α.support) :
    (T.1.1.filter (fun w ↦ (ofLex w).isRight)).card ≤ 1 ∨
      (T.1.1.filter (fun w ↦ (ofLex w).isLeft)).card ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨hR_gt, hL_gt⟩ := hboth
  let sL := T.1.1.filter (fun w ↦ (ofLex w).isLeft)
  let sR := T.1.1.filter (fun w ↦ (ofLex w).isRight)
  obtain ⟨vL₁, hvL₁, vL₂, hvL₂, hvL_ne⟩ := Finset.one_lt_card.mp hL_gt
  obtain ⟨vR₁, hvR₁, vR₂, hvR₂, hvR_ne⟩ := Finset.one_lt_card.mp hR_gt
  have hv₀ : Nonempty V := by
    rcases h : ofLex vL₁ with v | _
    · exact ⟨v⟩
    · simp [h] at hvL₁
  have hv'₀ : Nonempty V' := by
    rcases h : ofLex vR₁ with _ | v'
    · simp [h] at hvR₁
    · exact ⟨v'⟩
  obtain ⟨v₀⟩ := hv₀
  obtain ⟨v'₀⟩ := hv'₀
  let r₁ : V ⊕ₗ V' → V := fun w ↦ match ofLex w with | Sum.inl v => v | Sum.inr _ => v₀
  let r₂ : V ⊕ₗ V' → V' := fun w ↦ match ofLex w with | Sum.inl _ => v'₀ | Sum.inr v' => v'
  -- Under both `r₁` and `r₂`, `T` collapses to `0`, so `|r₁ α|_1 + |r₂ α|_1 < |α|_1`.
  have hT_r1 : mapVertexCell r₁ ℤ T = 0 := by
    rw [mapVertexCell_of_not_injOn]
    intro hcard
    have hinj := Finset.card_image_iff.mp (hcard.trans T.2.symm)
    have hr1_eq : r₁ vR₁ = r₁ vR₂ := by
      rcases h1 : ofLex vR₁ with v | v' <;> rcases h2 : ofLex vR₂ with w | w' <;>
        simp [r₁, h1, h2] at hvR₁ hvR₂ ⊢
    exact hvR_ne (hinj (Finset.mem_filter.mp hvR₁).1 (Finset.mem_filter.mp hvR₂).1 hr1_eq)
  have hT_r2 : mapVertexCell r₂ ℤ T = 0 := by
    rw [mapVertexCell_of_not_injOn]
    intro hcard
    have hinj := Finset.card_image_iff.mp (hcard.trans T.2.symm)
    have hr2_eq : r₂ vL₁ = r₂ vL₂ := by
      rcases h1 : ofLex vL₁ with v | v' <;> rcases h2 : ofLex vL₂ with w | w' <;>
        simp [r₂, h1, h2] at hvL₁ hvL₂ ⊢
    exact hvL_ne (hinj (Finset.mem_filter.mp hvL₁).1 (Finset.mem_filter.mp hvL₂).1 hr2_eq)
  have hdecomp₁ : IsDecomp ℤ K.chain (mapVertexChain r₁ ℤ (n + 2) α) := by
    rw [isDecomp_def, simplexBoundary_mapVertexChain, hdecomp,
      AdmissibleComplex.disjointUnion_chain, map_add,
      ← mapVertexChain_eq_pushChain, ← mapVertexChain_eq_pushChain,
      mapVertexChain_lexInl_id r₁ (fun _ ↦ rfl),
      mapVertexChain_lexInr_const_zero r₁ v₀ (fun _ ↦ rfl), add_zero]
  have hdecomp₂ : IsDecomp ℤ K'.chain (mapVertexChain r₂ ℤ (n + 2) α) := by
    rw [isDecomp_def, simplexBoundary_mapVertexChain, hdecomp,
      AdmissibleComplex.disjointUnion_chain, map_add,
      ← mapVertexChain_eq_pushChain, ← mapVertexChain_eq_pushChain,
      mapVertexChain_lexInl_const_zero r₂ v'₀ (fun _ ↦ rfl),
      mapVertexChain_lexInr_id r₂ (fun _ ↦ rfl), zero_add]
  have hstrict :
      l1Norm (mapVertexChain r₁ ℤ (n + 2) α) + l1Norm (mapVertexChain r₂ ℤ (n + 2) α) <
        l1Norm α := by
    have hα_split : α = single T (α T) + (α - single T (α T)) := by abel
    have hnorm_split : l1Norm α = |α T| + l1Norm (α - single T (α T)) := by
      have hdisj : Disjoint (single T (α T)).support (α - single T (α T)).support := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply] at hc2
        have hceq : c = T := Finsupp.support_single_subset hc1 |> Finset.mem_singleton.mp
        subst hceq
        simp at hc2
      have h1 : l1Norm ((single T (α T)) + (α - single T (α T))) =
          l1Norm (single T (α T)) + l1Norm (α - single T (α T)) := by
        rw [l1Norm_def, Finsupp.sum_add_index_of_disjoint hdisj, ← l1Norm_def, ← l1Norm_def]
      rw [← hα_split] at h1
      rw [h1, l1Norm_single]
    have hr1_eq : mapVertexChain r₁ ℤ (n + 2) α =
        mapVertexChain r₁ ℤ (n + 2) (α - single T (α T)) := by
      conv_lhs => rw [hα_split]
      rw [map_add, mapVertexChain_single, hT_r1, smul_zero, zero_add]
    have hr2_eq : mapVertexChain r₂ ℤ (n + 2) α =
        mapVertexChain r₂ ℤ (n + 2) (α - single T (α T)) := by
      conv_lhs => rw [hα_split]
      rw [map_add, mapVertexChain_single, hT_r2, smul_zero, zero_add]
    have hrest_le := l1Norm_mapVertexChain_add_le r₁ r₂ (α - single T (α T))
      (disjointUnion_cell_proj_bound r₁ r₂ v₀ v'₀ (fun _ ↦ rfl) (fun _ ↦ rfl))
    have hαT_pos : 0 < |α T| := abs_pos.mpr (Finsupp.mem_support_iff.mp hT)
    calc l1Norm (mapVertexChain r₁ ℤ (n + 2) α) + l1Norm (mapVertexChain r₂ ℤ (n + 2) α)
        = l1Norm (mapVertexChain r₁ ℤ (n + 2) (α - single T (α T))) +
            l1Norm (mapVertexChain r₂ ℤ (n + 2) (α - single T (α T))) := by rw [hr1_eq, hr2_eq]
      _ ≤ l1Norm (α - single T (α T)) := hrest_le
      _ < |α T| + l1Norm (α - single T (α T)) := lt_add_of_pos_left _ hαT_pos
      _ = l1Norm α := hnorm_split.symm
  have hsum_le : ((volZ K.chain + volZ K'.chain : ℕ) : ℤ) ≤
      l1Norm (mapVertexChain r₁ ℤ (n + 2) α) + l1Norm (mapVertexChain r₂ ℤ (n + 2) α) := by
    rw [Nat.cast_add]
    exact add_le_add (volZ_le_of_isDecomp hdecomp₁) (volZ_le_of_isDecomp hdecomp₂)
  exact (hsum_le.trans_lt hstrict).ne' (by rw [hopt, volZ_disjointUnion])

end IntegralDisjointUnion

end Papers.arxiv_2404_01279
