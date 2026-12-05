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

public import Papers.arxiv_2404_01279.LinearProgrammingDuality
public import Mathlib.Order.Sum.Order
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Additivity of Rational Decomposition Volume $V_\mathbb{Q}$ under Disjoint Union

Formalization of the simplicial pushforward and flux-gluing machinery and Theorem 1 from
Section 6 of Matthew Ellison, *Lower bounds and integrality gaps in simplicial decomposition*
(`arXiv:2404.01279v1`):

1. **Simplicial pushforwards along vertex embeddings**: `SimplexCell.mapEmb`, orientation signs
   `embSign`, the chain map `pushChain`, its commutation with `simplexBoundary`, and preservation
   of `l1Norm`.
2. **Flux gluing (`gluedFlux`)**: gluing two centered, box-bounded valid flux functions along
   covering vertex embeddings (`gluedFlux_isValidFlux`).
3. **Disjoint union (`main.tex` Theorem `thm: disjoint union`)**: `AdmissibleComplex.disjointUnion`
   and `volQ_disjointUnion`, proving `V_ℚ(K ⊔ K') = V_ℚ(K) + V_ℚ(K')` using centered optimal
   flux functions (Lemma 3) and the flux lower bound (Lemma 1).

## Main declarations

- `SimplexCell.mapEmb`, `embSign`, `pushChain`, `simplexBoundary_pushChain`, `l1Norm_pushChain`.
- `gluedFlux`, `gluedFlux_isValidFlux`.
- `AdmissibleComplex.disjointUnion`, `volQ_disjointUnion`.

## Source correspondence

- Section 6 (`main.tex`, lines 240–260):
  `AdmissibleComplex.disjointUnion` and `volQ_disjointUnion` (Theorem 1).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Finsupp

namespace Papers.arxiv_2404_01279

/-! ### Simplicial pushforwards along injective vertex maps -/

section Pushforward

/-- Push forward an unoriented `n`-cell along an injective map of vertices. -/
def SimplexCell.mapEmb {V W : Type*} {n : ℕ} (f : V ↪ W) (c : SimplexCell V n) :
    SimplexCell W n :=
  ⟨⟨(c.1.1 : Finset V).map f, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.map_nonempty.mpr (Finset.card_pos.mp (by have := c.2; omega)))⟩, by
    rw [Finset.card_map, c.2]⟩

theorem SimplexCell.mapEmb_injective {V W : Type*} {n : ℕ} (f : V ↪ W) :
    Function.Injective (SimplexCell.mapEmb (n := n) f) := by
  intro a b h
  ext1
  ext1
  exact Finset.map_injective f (congrArg (fun x : SimplexCell W n ↦ (x.1.1 : Finset W)) h)

@[simp]
theorem SimplexCell.mapEmb_val {V W : Type*} {n : ℕ} (f : V ↪ W) (c : SimplexCell V n) :
    ((SimplexCell.mapEmb f c).1.1 : Finset W) = (c.1.1 : Finset V).map f := rfl

/-- The orientation sign `±1` induced by an injective vertex map `f : V ↪ W` on a cell `c`. -/
noncomputable def embSign {V W : Type*} [LinearOrder V] [LinearOrder W] {n : ℕ}
    (f : V ↪ W) (c : SimplexCell V n) : ℤ :=
  Equiv.Perm.sign (Tuple.sort (f ∘ c.1.1.orderEmbOfFin c.2))

theorem embSign_def {V W : Type*} [LinearOrder V] [LinearOrder W] {n : ℕ}
    (f : V ↪ W) (c : SimplexCell V n) :
    embSign f c = Equiv.Perm.sign (Tuple.sort (f ∘ c.1.1.orderEmbOfFin c.2)) := rfl

theorem embSign_eq_one_or_neg_one {V W : Type*} [LinearOrder V] [LinearOrder W] {n : ℕ}
    (f : V ↪ W) (c : SimplexCell V n) :
    embSign f c = 1 ∨ embSign f c = -1 := by
  dsimp [embSign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort (f ∘ c.1.1.orderEmbOfFin c.2))) with
    h | h <;> simp [h]

theorem embSign_orderEmbedding {V W : Type*} [LinearOrder V] [LinearOrder W] {n : ℕ}
    (f : V ↪o W) (c : SimplexCell V n) :
    embSign f.toEmbedding c = 1 := by
  have hmono : Monotone (f.toEmbedding ∘ c.1.1.orderEmbOfFin c.2) :=
    fun _ _ hij ↦ f.monotone ((c.1.1.orderEmbOfFin c.2).monotone hij)
  have hsort : Tuple.sort (f.toEmbedding ∘ c.1.1.orderEmbOfFin c.2) = 1 :=
    Tuple.sort_eq_refl_iff_monotone.mpr hmono
  dsimp [embSign]
  rw [show (⇑f.toEmbedding : V → W) = (⇑f : V → W) from rfl] at hsort
  rw [hsort, map_one, Units.val_one]

/-- Signed chain pushforward along an injective vertex map `f : V ↪ W`. -/
noncomputable def pushChain {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪ W) (R : Type*) [Ring R] (n : ℕ) :
    VertexChain V R n →ₗ[R] VertexChain W R n :=
  Finsupp.linearCombination R fun c : SimplexCell V n ↦
    (embSign f c : R) • single (SimplexCell.mapEmb f c) 1

@[simp]
theorem pushChain_single {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪ W) (R : Type*) [Ring R] {n : ℕ} (c : SimplexCell V n) (a : R) :
    pushChain f R n (single c a) = (a * (embSign f c : R)) • single (SimplexCell.mapEmb f c) 1 := by
  rw [pushChain, Finsupp.linearCombination_single, smul_smul]

theorem pushChain_orderEmbedding_single {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪o W) (R : Type*) [Ring R] {n : ℕ} (c : SimplexCell V n) (a : R) :
    pushChain f.toEmbedding R n (single c a) = single (SimplexCell.mapEmb f.toEmbedding c) a := by
  rw [pushChain_single, embSign_orderEmbedding, Int.cast_one, mul_one, smul_single, smul_eq_mul,
    mul_one]

theorem pushChain_apply_mapEmb {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪ W) (R : Type*) [Ring R] {n : ℕ} (α : VertexChain V R n) (c : SimplexCell V n) :
    pushChain f R n α (SimplexCell.mapEmb f c) = α c * (embSign f c : R) := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, add_mul]
  | single c' a =>
    rw [pushChain_single, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases hcc : c' = c
    · subst hcc; simp
    · have hne : SimplexCell.mapEmb f c' ≠ SimplexCell.mapEmb f c :=
        (SimplexCell.mapEmb_injective f).ne hcc
      simp [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcc h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]

theorem pushChain_apply_of_not_mem_range {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪ W) (R : Type*) [Ring R] {n : ℕ} (α : VertexChain V R n) (τ : SimplexCell W n)
    (hτ : ∀ c : SimplexCell V n, SimplexCell.mapEmb f c ≠ τ) :
    pushChain f R n α τ = 0 := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single c a =>
    rw [pushChain_single, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hτ c h)), mul_zero]

theorem pushChain_mapChain {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪ W) {R S : Type*} [Ring R] [Ring S] (g : R →+* S) {n : ℕ}
    (α : VertexChain V R n) :
    mapChain W g (pushChain f R n α) = pushChain f S n (mapChain V g α) := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have hxy : mapChain V g (x + y) = mapChain V g x + mapChain V g y := by
      ext c; simp [mapChain_apply]
    have hxy' : mapChain W g (pushChain f R n x + pushChain f R n y) =
        mapChain W g (pushChain f R n x) + mapChain W g (pushChain f R n y) := by
      ext c; simp [mapChain_apply]
    rw [map_add, hxy', hx, hy, hxy, map_add]
  | single c a =>
    rw [mapChain_single, pushChain_single, pushChain_single, smul_single, smul_single,
      mapChain_single]
    simp

theorem l1Norm_pushChain {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪ W) {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (α : VertexChain V R n) :
    l1Norm (pushChain f R n α) = l1Norm α := by
  classical
  have hsupp : (pushChain f R n α).support ⊆ α.support.image (SimplexCell.mapEmb f) := by
    intro τ hτ
    rw [Finsupp.mem_support_iff] at hτ
    by_cases hex : ∃ c : SimplexCell V n, SimplexCell.mapEmb f c = τ
    · obtain ⟨c, rfl⟩ := hex
      rw [pushChain_apply_mapEmb] at hτ
      refine Finset.mem_image.mpr ⟨c, Finsupp.mem_support_iff.mpr ?_, rfl⟩
      intro hc0
      simp [hc0] at hτ
    · push Not at hex
      exact False.elim (hτ (pushChain_apply_of_not_mem_range f R α τ hex))
  rw [l1Norm_def, Finsupp.sum_of_support_subset _ hsupp (fun _ x ↦ |x|) (fun _ _ ↦ abs_zero),
    Finset.sum_image (fun a _ b _ h ↦ SimplexCell.mapEmb_injective f h), l1Norm_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [pushChain_apply_mapEmb, abs_mul]
  rcases embSign_eq_one_or_neg_one f c with hs | hs <;> simp [hs]

private lemma perm_sign_succAbove_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (τ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 2))
    (h : ∀ i : Fin (n + 1), σ ((σ.symm j).succAbove i) = j.succAbove (τ i)) :
    (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (σ.symm j : ℕ) =
      (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℤ) := by
  let k : Fin (n + 2) := σ.symm j
  let e_k : Fin (n + 1) ≃ { x : Fin (n + 2) // x ≠ k } :=
    { toFun := fun i ↦ ⟨k.succAbove i, Fin.succAbove_ne k i⟩
      invFun := fun x ↦ Classical.choose (Fin.exists_succAbove_eq x.2)
      left_inv := fun i ↦
        Fin.succAbove_right_injective
          (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne k i)))
      right_inv := fun x ↦
        Subtype.ext (Classical.choose_spec (Fin.exists_succAbove_eq x.2)) }
  let e_j : Fin (n + 1) ≃ { y : Fin (n + 2) // y ≠ j } :=
    { toFun := fun i ↦ ⟨j.succAbove i, Fin.succAbove_ne j i⟩
      invFun := fun y ↦ Classical.choose (Fin.exists_succAbove_eq y.2)
      left_inv := fun i ↦
        Fin.succAbove_right_injective
          (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne j i)))
      right_inv := fun y ↦
        Subtype.ext (Classical.choose_spec (Fin.exists_succAbove_eq y.2)) }
  let ext_k : Equiv.Perm (Fin (n + 2)) := τ.extendDomain e_k
  let ψ : Equiv.Perm (Fin (n + 2)) :=
    { toFun := fun x ↦ if hx : x = k then j else (e_j (e_k.symm ⟨x, hx⟩)).1
      invFun := fun y ↦ if hy : y = j then k else (e_k (e_j.symm ⟨y, hy⟩)).1
      left_inv := fun x ↦ by
        dsimp only
        split_ifs with hx h1 h2
        · exact hx.symm
        · exact False.elim (h1 rfl)
        · exact False.elim ((e_j (e_k.symm ⟨x, hx⟩)).2 h2)
        · simp
      right_inv := fun y ↦ by
        dsimp only
        split_ifs with hy h1 h2
        · exact hy.symm
        · exact False.elim (h1 rfl)
        · exact False.elim ((e_k (e_j.symm ⟨y, hy⟩)).2 h2)
        · simp }
  have hσ_eq : σ = ψ * ext_k := by
    ext x
    by_cases hxk : x = k
    · subst hxk
      have hext : ext_k (σ.symm j) = σ.symm j :=
        Equiv.Perm.extendDomain_apply_not_subtype τ e_k (fun ha ↦ ha rfl)
      simp [k, ψ, hext]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxk
      have hext : ext_k (k.succAbove i) = k.succAbove (τ i) :=
        Equiv.Perm.extendDomain_apply_image τ e_k i
      have hne' : k.succAbove (τ i) ≠ k := Fin.succAbove_ne k (τ i)
      have hek_symm : e_k.symm ⟨k.succAbove (τ i), hne'⟩ = τ i := by
        apply e_k.injective
        simp [e_k]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hext, ψ, Equiv.coe_fn_mk,
        dite_eq_right_iff.mpr (fun h0 ↦ False.elim (hne' h0)), hek_symm, e_j]
      exact congrArg Fin.val (h i)
  have hψ_eq : ψ = (Fin.cycleRange j)⁻¹ * Fin.cycleRange k := by
    ext x
    by_cases hxk : x = k
    · subst hxk
      have hinv0 : (Fin.cycleRange j)⁻¹ 0 = j :=
        Equiv.Perm.inv_eq_iff_eq.mpr (Fin.cycleRange_self j).symm
      simp only [ψ, Equiv.coe_fn_mk, dite_true, Equiv.Perm.coe_mul, Function.comp_apply,
        Fin.cycleRange_self, hinv0]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxk
      have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
      have hek_symm : e_k.symm ⟨k.succAbove i, hne⟩ = i := by
        apply e_k.injective
        simp [e_k]
      have hinv_succ : (Fin.cycleRange j)⁻¹ i.succ = j.succAbove i :=
        Equiv.Perm.inv_eq_iff_eq.mpr (Fin.cycleRange_succAbove j i).symm
      simp only [ψ, Equiv.coe_fn_mk, dite_eq_right_iff.mpr (fun h0 ↦ False.elim (hne h0)),
        hek_symm, e_j, Equiv.Perm.coe_mul, Function.comp_apply, Fin.cycleRange_succAbove,
        hinv_succ]
  have hsign_cycle :
      ∀ m : Fin (n + 2), (Equiv.Perm.sign (Fin.cycleRange m) : ℤ) = (-1 : ℤ) ^ (m : ℕ) := by
    intro m
    rw [Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hsign_ψ : (Equiv.Perm.sign ψ : ℤ) = (-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k : ℕ) := by
    rw [hψ_eq, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul,
      hsign_cycle j, hsign_cycle k]
  rw [hσ_eq, map_mul, Units.val_mul, hsign_ψ, Equiv.Perm.sign_extendDomain]
  have hpow2 : (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hk_val : ((ψ * ext_k).symm j : ℕ) = (k : ℕ) := by rw [← hσ_eq]
  rw [hk_val]
  calc ((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k : ℕ) * (Equiv.Perm.sign τ : ℤ)) * (-1 : ℤ) ^ (k : ℕ)
      = (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℤ) *
          ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k : ℕ)) := by ring
    _ = (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℤ) := by rw [hpow2, mul_one]

/-- `pushChain` is a chain map: `∂(f_* α) = f_* (∂α)` for every injective vertex map `f`. -/
theorem simplexBoundary_pushChain {V W : Type*} [LinearOrder V] [LinearOrder W]
    (f : V ↪ W) (R : Type*) [Ring R] (n : ℕ) (α : VertexChain V R (n + 1)) :
    simplexBoundary W R n (pushChain f R (n + 1) α) =
      pushChain f R n (simplexBoundary V R n α) := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single c a =>
    have hsingle : single c a = a • single c (1 : R) := by simp
    rw [hsingle, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [pushChain_single, one_mul, map_smul, simplexBoundary_single, Finset.smul_sum,
      simplexBoundary_single, map_sum]
    let g : Fin (n + 2) → W := f ∘ c.1.1.orderEmbOfFin c.2
    have hg_inj : Function.Injective g := f.injective.comp (c.1.1.orderEmbOfFin c.2).injective
    let σ : Equiv.Perm (Fin (n + 2)) := Tuple.sort g
    have hstrict : StrictMono (g ∘ σ) :=
      (Tuple.monotone_sort g).strictMono_of_injective (hg_inj.comp σ.injective)
    have hmem_emb : ∀ i : Fin (n + 2), (g ∘ σ) i ∈ (SimplexCell.mapEmb f c).1.1 := by
      intro i
      simp only [g, Function.comp_apply, SimplexCell.mapEmb_val, Finset.mem_map]
      exact ⟨c.1.1.orderEmbOfFin c.2 (σ i), Finset.orderEmbOfFin_mem c.1.1 c.2 _, rfl⟩
    have hord_eq : OrderEmbedding.ofStrictMono (g ∘ σ) hstrict =
        (SimplexCell.mapEmb f c).1.1.orderEmbOfFin (SimplexCell.mapEmb f c).2 :=
      Finset.orderEmbOfFin_unique' (SimplexCell.mapEmb f c).2 hmem_emb
    have hv_eq : ∀ i : Fin (n + 2), (SimplexCell.mapEmb f c).vertexEmbedding i = g (σ i) := by
      intro i
      have h1 : OrderEmbedding.ofStrictMono (SimplexCell.mapEmb f c).vertexEmbedding
          (SimplexCell.mapEmb f c).strictMono_vertexEmbedding =
          (SimplexCell.mapEmb f c).1.1.orderEmbOfFin (SimplexCell.mapEmb f c).2 :=
        Finset.orderEmbOfFin_unique' (SimplexCell.mapEmb f c).2
          (fun k ↦ (SimplexCell.mapEmb f c).vertexEmbedding_mem k)
      exact congrFun (congrArg DFunLike.coe (h1.trans hord_eq.symm)) i
    have hc_ord : ∀ j : Fin (n + 2), c.vertexEmbedding j = c.1.1.orderEmbOfFin c.2 j := by
      intro j
      have h1 : OrderEmbedding.ofStrictMono c.vertexEmbedding c.strictMono_vertexEmbedding =
          c.1.1.orderEmbOfFin c.2 :=
        Finset.orderEmbOfFin_unique' c.2 (fun k ↦ c.vertexEmbedding_mem k)
      exact congrFun (congrArg DFunLike.coe h1) j
    refine (Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_).symm
    have hface : (SimplexCell.mapEmb f c).face (σ.symm j) = SimplexCell.mapEmb f (c.face j) := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      simp only [AbstractSimplicialComplex.RealizationCell.face_val, SimplexCell.mapEmb_val,
        hv_eq (σ.symm j), Equiv.apply_symm_apply, g, Function.comp_apply, ← hc_ord j]
      ext w
      simp only [Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hwne, x, hxc, rfl⟩
        exact ⟨x, ⟨fun hxeq ↦ hwne (congrArg f hxeq), hxc⟩, rfl⟩
      · rintro ⟨x, ⟨hxne, hxc⟩, rfl⟩
        exact ⟨f.injective.ne hxne, x, hxc, rfl⟩
    let g_j : Fin (n + 1) → W := f ∘ (c.face j).1.1.orderEmbOfFin (c.face j).2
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
    have hgj_inj : Function.Injective g_j :=
      f.injective.comp ((c.face j).1.1.orderEmbOfFin (c.face j).2).injective
    have hstrict_j : StrictMono (g_j ∘ τ) :=
      (Tuple.monotone_sort g_j).strictMono_of_injective (hgj_inj.comp τ.injective)
    have hstrict_k : StrictMono (fun i : Fin (n + 1) ↦ g (σ ((σ.symm j).succAbove i))) :=
      hstrict.comp (Fin.strictMono_succAbove (σ.symm j))
    have hmem_j : ∀ i : Fin (n + 1), (g_j ∘ τ) i ∈ (SimplexCell.mapEmb f (c.face j)).1.1 := by
      intro i
      simp only [g_j, Function.comp_apply, SimplexCell.mapEmb_val, Finset.mem_map]
      exact ⟨(c.face j).1.1.orderEmbOfFin (c.face j).2 (τ i),
        Finset.orderEmbOfFin_mem (c.face j).1.1 (c.face j).2 _, rfl⟩
    have hmem_k : ∀ i : Fin (n + 1),
        g (σ ((σ.symm j).succAbove i)) ∈ (SimplexCell.mapEmb f (c.face j)).1.1 := by
      intro i
      have hm : (SimplexCell.mapEmb f c).vertexEmbedding ((σ.symm j).succAbove i) ∈
          ((SimplexCell.mapEmb f c).face (σ.symm j)).1.1 := by
        rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
        exact ⟨(SimplexCell.mapEmb f c).vertexEmbedding.injective.ne
          (Fin.succAbove_ne (σ.symm j) i), (SimplexCell.mapEmb f c).vertexEmbedding_mem _⟩
      rw [hv_eq ((σ.symm j).succAbove i), hface] at hm
      exact hm
    have hord_jk : OrderEmbedding.ofStrictMono (fun i ↦ g (σ ((σ.symm j).succAbove i))) hstrict_k =
        OrderEmbedding.ofStrictMono (g_j ∘ τ) hstrict_j :=
      (Finset.orderEmbOfFin_unique' (SimplexCell.mapEmb f (c.face j)).2 hmem_k).trans
        (Finset.orderEmbOfFin_unique' (SimplexCell.mapEmb f (c.face j)).2 hmem_j).symm
    have hperm_rel : ∀ i : Fin (n + 1), σ ((σ.symm j).succAbove i) = j.succAbove (τ i) := by
      intro i
      have hval := congrFun (congrArg DFunLike.coe hord_jk) i
      dsimp at hval
      rw [hgj_eq (τ i)] at hval
      exact hg_inj hval
    have hsign_int := perm_sign_succAbove_eq σ τ j hperm_rel
    have hsign_R : ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ (σ.symm j : ℕ) =
        (-1 : R) ^ (j : ℕ) * ((Equiv.Perm.sign τ : ℤ) : R) := by
      have hcast := congrArg (Int.cast : ℤ → R) hsign_int
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hcast
    rw [map_smul, pushChain_single, one_mul, hface, smul_smul, smul_smul]
    dsimp [embSign]
    rw [hsign_R]

end Pushforward

/-! ### Glued flux functions along two covering vertex embeddings -/

section GluedFlux

/-- Glued flux function on `W` induced by two injective vertex embeddings `f₁ : V ↪ W` and
`f₂ : V' ↪ W` whose fluxes `ϕ₁` and `ϕ₂` vanish on any shared simplex in
`range f₁ ∩ range f₂`. -/
noncomputable def gluedFlux {V V' W : Type*} [LinearOrder V] [LinearOrder V'] [LinearOrder W]
    {n : ℕ} (f₁ : V ↪ W) (f₂ : V' ↪ W)
    (ϕ₁ : OrientedSimplex V (n + 1) → ℚ) (ϕ₂ : OrientedSimplex V' (n + 1) → ℚ)
    (T : OrientedSimplex W (n + 1)) : ℚ := by
  classical
  exact if h1 : ∃ c₁ : SimplexCell V (n + 1), SimplexCell.mapEmb f₁ c₁ = T.1 then
    (embSign f₁ (Classical.choose h1) : ℚ) * ϕ₁ (Classical.choose h1, T.2)
  else if h2 : ∃ c₂ : SimplexCell V' (n + 1), SimplexCell.mapEmb f₂ c₂ = T.1 then
    (embSign f₂ (Classical.choose h2) : ℚ) * ϕ₂ (Classical.choose h2, T.2)
  else 0

private lemma gluedFlux_rev {V V' W : Type*} [LinearOrder V] [LinearOrder V'] [LinearOrder W]
    {n : ℕ} (f₁ : V ↪ W) (f₂ : V' ↪ W)
    {ϕ₁ : OrientedSimplex V (n + 1) → ℚ} {ϕ₂ : OrientedSimplex V' (n + 1) → ℚ}
    (hanti₁ : ∀ T, ϕ₁ T.rev = -ϕ₁ T) (hanti₂ : ∀ T, ϕ₂ T.rev = -ϕ₂ T)
    (T : OrientedSimplex W (n + 1)) :
    gluedFlux f₁ f₂ ϕ₁ ϕ₂ T.rev = -gluedFlux f₁ f₂ ϕ₁ ϕ₂ T := by
  classical
  rcases T with ⟨c, b⟩
  rw [OrientedSimplex.rev_def]
  dsimp [gluedFlux]
  split_ifs with h1 h2
  · have hrev : (Classical.choose h1, !b) =
        OrientedSimplex.rev ((Classical.choose h1, b) : OrientedSimplex V (n + 1)) := rfl
    rw [hrev, hanti₁, mul_neg]
  · have hrev : (Classical.choose h2, !b) =
        OrientedSimplex.rev ((Classical.choose h2, b) : OrientedSimplex V' (n + 1)) := rfl
    rw [hrev, hanti₂, mul_neg]
  · simp

private lemma gluedFlux_apply_mapEmb_left
    {V V' W : Type*} [LinearOrder V] [LinearOrder V'] [LinearOrder W]
    {n : ℕ} (f₁ : V ↪ W) (f₂ : V' ↪ W)
    (ϕ₁ : OrientedSimplex V (n + 1) → ℚ) (ϕ₂ : OrientedSimplex V' (n + 1) → ℚ)
    (c₁ : SimplexCell V (n + 1)) (b : Bool) :
    gluedFlux f₁ f₂ ϕ₁ ϕ₂ (SimplexCell.mapEmb f₁ c₁, b) = (embSign f₁ c₁ : ℚ) * ϕ₁ (c₁, b) := by
  classical
  dsimp [gluedFlux]
  split_ifs with h1 h2
  · rw [SimplexCell.mapEmb_injective f₁ (Classical.choose_spec h1)]
  · exact False.elim (h1 ⟨c₁, rfl⟩)
  · exact False.elim (h1 ⟨c₁, rfl⟩)

private lemma gluedFlux_apply_mapEmb_right
    {V V' W : Type*} [LinearOrder V] [LinearOrder V'] [LinearOrder W]
    {n : ℕ} (f₁ : V ↪ W) (f₂ : V' ↪ W)
    {ϕ₁ : OrientedSimplex V (n + 1) → ℚ} {ϕ₂ : OrientedSimplex V' (n + 1) → ℚ}
    (hvanish : ∀ (c₁ : SimplexCell V (n + 1)) (c₂ : SimplexCell V' (n + 1)) (b : Bool),
      SimplexCell.mapEmb f₁ c₁ = SimplexCell.mapEmb f₂ c₂ → ϕ₁ (c₁, b) = 0 ∧ ϕ₂ (c₂, b) = 0)
    (c₂ : SimplexCell V' (n + 1)) (b : Bool) :
    gluedFlux f₁ f₂ ϕ₁ ϕ₂ (SimplexCell.mapEmb f₂ c₂, b) = (embSign f₂ c₂ : ℚ) * ϕ₂ (c₂, b) := by
  classical
  dsimp [gluedFlux]
  split_ifs with h1 h2
  · obtain ⟨h0₁, h0₂⟩ := hvanish (Classical.choose h1) c₂ b (Classical.choose_spec h1)
    rw [h0₁, h0₂, mul_zero, mul_zero]
  · have hch : Classical.choose h2 = c₂ :=
      SimplexCell.mapEmb_injective f₂ (Classical.choose_spec h2)
    rw [hch]
  · exact False.elim (h2 ⟨c₂, rfl⟩)

/-- Pairing `gluedFlux` with a chain pushed forward along `f₁` recovers `fluxPairing ϕ₁`. -/
theorem fluxPairing_gluedFlux_pushChain_left
    {V V' W : Type*} [LinearOrder V] [LinearOrder V'] [LinearOrder W]
    {n : ℕ} (f₁ : V ↪ W) (f₂ : V' ↪ W)
    (ϕ₁ : OrientedSimplex V (n + 1) → ℚ) (ϕ₂ : OrientedSimplex V' (n + 1) → ℚ)
    (z₁ : VertexChain V ℚ (n + 1)) :
    fluxPairing (gluedFlux f₁ f₂ ϕ₁ ϕ₂) (pushChain f₁ ℚ (n + 1) z₁) = fluxPairing ϕ₁ z₁ := by
  classical
  induction z₁ using Finsupp.induction_linear with
  | zero => simp [fluxPairing_zero]
  | add x y hx hy => simp [map_add, fluxPairing_add, hx, hy]
  | single c₁ a =>
    rw [pushChain_single, smul_single, smul_eq_mul, mul_one, fluxPairing_single,
      fluxPairing_single, gluedFlux_apply_mapEmb_left]
    have hsq : ((embSign f₁ c₁ : ℚ)) * ((embSign f₁ c₁ : ℚ)) = 1 := by
      rcases embSign_eq_one_or_neg_one f₁ c₁ with hs | hs <;> simp [hs]
    calc a * (embSign f₁ c₁ : ℚ) * ((embSign f₁ c₁ : ℚ) * ϕ₁ (c₁, true))
        = a * (((embSign f₁ c₁ : ℚ)) * ((embSign f₁ c₁ : ℚ))) * ϕ₁ (c₁, true) := by ring
      _ = a * ϕ₁ (c₁, true) := by rw [hsq, mul_one]

/-- Pairing `gluedFlux` with a chain pushed forward along `f₂` recovers `fluxPairing ϕ₂` when
`ϕ₁` and `ϕ₂` vanish on common simplices. -/
theorem fluxPairing_gluedFlux_pushChain_right
    {V V' W : Type*} [LinearOrder V] [LinearOrder V'] [LinearOrder W]
    {n : ℕ} (f₁ : V ↪ W) (f₂ : V' ↪ W)
    {ϕ₁ : OrientedSimplex V (n + 1) → ℚ} {ϕ₂ : OrientedSimplex V' (n + 1) → ℚ}
    (hvanish : ∀ (c₁ : SimplexCell V (n + 1)) (c₂ : SimplexCell V' (n + 1)) (b : Bool),
      SimplexCell.mapEmb f₁ c₁ = SimplexCell.mapEmb f₂ c₂ → ϕ₁ (c₁, b) = 0 ∧ ϕ₂ (c₂, b) = 0)
    (z₂ : VertexChain V' ℚ (n + 1)) :
    fluxPairing (gluedFlux f₁ f₂ ϕ₁ ϕ₂) (pushChain f₂ ℚ (n + 1) z₂) = fluxPairing ϕ₂ z₂ := by
  classical
  induction z₂ using Finsupp.induction_linear with
  | zero => simp [fluxPairing_zero]
  | add x y hx hy => simp [map_add, fluxPairing_add, hx, hy]
  | single c₂ a =>
    rw [pushChain_single, smul_single, smul_eq_mul, mul_one, fluxPairing_single,
      fluxPairing_single, gluedFlux_apply_mapEmb_right f₁ f₂ hvanish]
    have hsq : ((embSign f₂ c₂ : ℚ)) * ((embSign f₂ c₂ : ℚ)) = 1 := by
      rcases embSign_eq_one_or_neg_one f₂ c₂ with hs | hs <;> simp [hs]
    calc a * (embSign f₂ c₂ : ℚ) * ((embSign f₂ c₂ : ℚ) * ϕ₂ (c₂, true))
        = a * (((embSign f₂ c₂ : ℚ)) * ((embSign f₂ c₂ : ℚ))) * ϕ₂ (c₂, true) := by ring
      _ = a * ϕ₂ (c₂, true) := by rw [hsq, mul_one]

private lemma cell_eq_mapEmb_of_subset_range
    {V W : Type*} {n : ℕ} (f : V ↪ W) (c : SimplexCell W n)
    (hsub : ∀ w ∈ (c.1.1 : Finset W), w ∈ Set.range f) :
    ∃ c₀ : SimplexCell V n, SimplexCell.mapEmb f c₀ = c := by
  classical
  let s₀ : Finset V := (c.1.1 : Finset W).preimage f f.injective.injOn
  have hs₀_map : s₀.map f = (c.1.1 : Finset W) := by
    ext w
    simp only [s₀, Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hw
      obtain ⟨x, rfl⟩ := hsub w hw
      exact ⟨x, hw, rfl⟩
  have hs₀_card : s₀.card = n + 1 := by
    have := c.2
    rw [← hs₀_map, Finset.card_map] at this
    exact this
  refine ⟨⟨⟨s₀, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by omega))⟩, hs₀_card⟩, ?_⟩
  ext1; ext1; rw [SimplexCell.mapEmb_val]; exact hs₀_map

/-- Gluing two centered, box-bounded valid fluxes along covering embeddings `f₁, f₂` produces a
valid flux on `W`. -/
theorem gluedFlux_isValidFlux
    {V V' W : Type*} [LinearOrder V] [LinearOrder V'] [LinearOrder W]
    {n : ℕ} (f₁ : V ↪ W) (f₂ : V' ↪ W)
    (hcover : ∀ w : W, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {ϕ₁ : OrientedSimplex V (n + 1) → ℚ} {ϕ₂ : OrientedSimplex V' (n + 1) → ℚ}
    (hvalid₁ : IsValidFlux ϕ₁) (hvalid₂ : IsValidFlux ϕ₂)
    (hbox₁ : ∀ T : OrientedSimplex V (n + 1), ϕ₁ T ∈ Set.Icc (-1 : ℚ) 1)
    (hbox₂ : ∀ T : OrientedSimplex V' (n + 1), ϕ₂ T ∈ Set.Icc (-1 : ℚ) 1)
    (hvanish : ∀ (c₁ : SimplexCell V (n + 1)) (c₂ : SimplexCell V' (n + 1)) (b : Bool),
      SimplexCell.mapEmb f₁ c₁ = SimplexCell.mapEmb f₂ c₂ → ϕ₁ (c₁, b) = 0 ∧ ϕ₂ (c₂, b) = 0)
    (hcenter : ∀ (c₁ : SimplexCell V (n + 1)) (c₂ : SimplexCell V' (n + 1)) (b₁ b₂ : Bool),
      ((SimplexCell.mapEmb f₁ c₁).1.1 ∩ (SimplexCell.mapEmb f₂ c₂).1.1 : Finset W).card = n + 1 →
      ϕ₁ (c₁, b₁) = 0 ∨ ϕ₂ (c₂, b₂) = 0) :
    IsValidFlux (gluedFlux f₁ f₂ ϕ₁ ϕ₂) := by
  classical
  refine ⟨gluedFlux_rev f₁ f₂ hvalid₁.1 hvalid₂.1, fun T ↦ ?_⟩
  let sT : Finset W := (T.1.1 : Finset W)
  let sA : Finset W := sT.filter (fun w ↦ w ∉ Set.range f₂)
  let sB : Finset W := sT.filter (fun w ↦ w ∉ Set.range f₁)
  by_cases hB0 : sB.card = 0
  · have hsub1 : ∀ w ∈ sT, w ∈ Set.range f₁ := by
      intro w hw
      by_contra hnot
      have hwB : w ∈ sB := Finset.mem_filter.mpr ⟨hw, hnot⟩
      exact Finset.card_ne_zero.mpr ⟨w, hwB⟩ hB0
    obtain ⟨c₁, hc₁⟩ := cell_eq_mapEmb_of_subset_range f₁ T.1 hsub1
    let b₁ : Bool := decide (embSign f₁ c₁ = 1) == T.2
    have hT1_chain : T.toChain ℚ = pushChain f₁ ℚ (n + 2) (OrientedSimplex.toChain ℚ (c₁, b₁)) := by
      rw [OrientedSimplex.toChain_def, ← hc₁]
      dsimp [b₁]
      rcases embSign_eq_one_or_neg_one f₁ c₁ with hs | hs <;> cases T.2 <;>
        simp [hs, OrientedSimplex.toChain_def, pushChain_single]
    rw [outwardFlux_def, hT1_chain, simplexBoundary_pushChain,
      fluxPairing_gluedFlux_pushChain_left]
    exact hvalid₁.2 (c₁, b₁)
  · by_cases hA0 : sA.card = 0
    · have hsub2 : ∀ w ∈ sT, w ∈ Set.range f₂ := by
        intro w hw
        by_contra hnot
        have hwA : w ∈ sA := Finset.mem_filter.mpr ⟨hw, hnot⟩
        exact Finset.card_ne_zero.mpr ⟨w, hwA⟩ hA0
      obtain ⟨c₂, hc₂⟩ := cell_eq_mapEmb_of_subset_range f₂ T.1 hsub2
      let b₂ : Bool := decide (embSign f₂ c₂ = 1) == T.2
      have hT2_chain : T.toChain ℚ =
          pushChain f₂ ℚ (n + 2) (OrientedSimplex.toChain ℚ (c₂, b₂)) := by
        rw [OrientedSimplex.toChain_def, ← hc₂]
        dsimp [b₂]
        rcases embSign_eq_one_or_neg_one f₂ c₂ with hs | hs <;> cases T.2 <;>
          simp [hs, OrientedSimplex.toChain_def, pushChain_single]
      rw [outwardFlux_def, hT2_chain, simplexBoundary_pushChain,
        fluxPairing_gluedFlux_pushChain_right f₁ f₂ hvanish]
      exact hvalid₂.2 (c₂, b₂)
    · have hA_pos : 1 ≤ sA.card := Nat.pos_of_ne_zero hA0
      have hB_pos : 1 ≤ sB.card := Nat.pos_of_ne_zero hB0
      have hzero_of_both : ∀ σ : SimplexCell W (n + 1),
          (∃ a ∈ (σ.1.1 : Finset W), a ∉ Set.range f₂) →
          (∃ b ∈ (σ.1.1 : Finset W), b ∉ Set.range f₁) →
          gluedFlux f₁ f₂ ϕ₁ ϕ₂ (σ, true) = 0 := by
        intro σ ⟨a, haσ, ha2⟩ ⟨b, hbσ, hb1⟩
        have hnot1 : ¬ ∃ c₁ : SimplexCell V (n + 1), SimplexCell.mapEmb f₁ c₁ = σ := by
          rintro ⟨c₁, hc₁⟩
          have hb_img : b ∈ (c₁.1.1 : Finset V).map f₁ := by
            rw [← SimplexCell.mapEmb_val, hc₁]
            exact hbσ
          obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hb_img
          exact hb1 ⟨x, rfl⟩
        have hnot2 : ¬ ∃ c₂ : SimplexCell V' (n + 1), SimplexCell.mapEmb f₂ c₂ = σ := by
          rintro ⟨c₂, hc₂⟩
          have ha_img : a ∈ (c₂.1.1 : Finset V').map f₂ := by
            rw [← SimplexCell.mapEmb_val, hc₂]
            exact haσ
          obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp ha_img
          exact ha2 ⟨x, rfl⟩
        dsimp [gluedFlux]
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          dite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
      have hbound_any : ∀ σ : SimplexCell W (n + 1),
          |gluedFlux f₁ f₂ ϕ₁ ϕ₂ (σ, true)| ≤ 1 := by
        intro σ
        dsimp [gluedFlux]
        split_ifs with h1 h2
        · rw [abs_mul]
          rcases embSign_eq_one_or_neg_one f₁ (Classical.choose h1) with hs | hs
          · simp [hs, abs_le.mpr (hbox₁ (Classical.choose h1, true))]
          · simp [hs, abs_le.mpr (hbox₁ (Classical.choose h1, true))]
        · rw [abs_mul]
          rcases embSign_eq_one_or_neg_one f₂ (Classical.choose h2) with hs | hs
          · simp [hs, abs_le.mpr (hbox₂ (Classical.choose h2, true))]
          · simp [hs, abs_le.mpr (hbox₂ (Classical.choose h2, true))]
        · simp
      rw [outwardFlux_def, OrientedSimplex.toChain_def]
      have hsum : fluxPairing (gluedFlux f₁ f₂ ϕ₁ ϕ₂)
          (simplexBoundary W ℚ (n + 1) (single T.1 1)) =
          ∑ j : Fin (n + 3),
            (-1 : ℚ) ^ (j : ℕ) * gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true) := by
        rw [simplexBoundary_single]
        have hlin : ∀ s : Finset (Fin (n + 3)),
            fluxPairing (gluedFlux f₁ f₂ ϕ₁ ϕ₂)
              (∑ j ∈ s, (-1 : ℚ) ^ (j : ℕ) • single (T.1.face j) (1 : ℚ)) =
            ∑ j ∈ s, (-1 : ℚ) ^ (j : ℕ) * gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [fluxPairing_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, fluxPairing_add, ih, Finset.sum_insert ha,
              fluxPairing_smul, fluxPairing_single, one_mul]
        exact hlin Finset.univ
      have hterm_le : ∀ j : Fin (n + 3),
          (if T.2 then (1 : ℚ) else -1) *
            ((-1 : ℚ) ^ (j : ℕ) * gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true)) ≤
          |gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true)| := by
        intro j
        calc (if T.2 then (1 : ℚ) else -1) *
              ((-1 : ℚ) ^ (j : ℕ) * gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true))
            ≤ |(if T.2 then (1 : ℚ) else -1) *
                ((-1 : ℚ) ^ (j : ℕ) * gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true))| :=
              le_abs_self _
          _ = |gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true)| := by
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              cases T.2 <;> simp
      have hex_A_in_face : 2 ≤ sA.card → ∀ j : Fin (n + 3),
          ∃ a ∈ (T.1.face j).1.1, a ∉ Set.range f₂ := by
        intro hA2 j
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < sA.card)
        by_cases h1 : a₁ = T.1.vertexEmbedding j
        · refine ⟨a₂, ?_, (Finset.mem_filter.mp ha₂).2⟩
          rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
          exact ⟨fun heq ↦ hne (h1.trans heq.symm), (Finset.mem_filter.mp ha₂).1⟩
        · refine ⟨a₁, ?_, (Finset.mem_filter.mp ha₁).2⟩
          rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
          exact ⟨h1, (Finset.mem_filter.mp ha₁).1⟩
      have hex_B_in_face : 2 ≤ sB.card → ∀ j : Fin (n + 3),
          ∃ b ∈ (T.1.face j).1.1, b ∉ Set.range f₁ := by
        intro hB2 j
        obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < sB.card)
        by_cases h1 : b₁ = T.1.vertexEmbedding j
        · refine ⟨b₂, ?_, (Finset.mem_filter.mp hb₂).2⟩
          rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
          exact ⟨fun heq ↦ hne (h1.trans heq.symm), (Finset.mem_filter.mp hb₂).1⟩
        · refine ⟨b₁, ?_, (Finset.mem_filter.mp hb₁).2⟩
          rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
          exact ⟨h1, (Finset.mem_filter.mp hb₁).1⟩
      by_cases hB1 : sB.card = 1
      · obtain ⟨wB, hwB⟩ := Finset.card_eq_one.mp hB1
        have hwB_sB : wB ∈ sB := hwB ▸ Finset.mem_singleton_self wB
        have hwB_info := Finset.mem_filter.mp hwB_sB
        have hwB_mem : wB ∈ (T.1.1 : Finset W) := hwB_info.1
        have hwB_img := hwB_mem
        rw [← T.1.image_vertexEmbedding, Finset.mem_image] at hwB_img
        obtain ⟨jB, -, hjB⟩ := hwB_img
        by_cases hA1 : sA.card = 1
        · obtain ⟨wA', hwA'⟩ := Finset.card_eq_one.mp hA1
          have hwA'_sA : wA' ∈ sA := hwA' ▸ Finset.mem_singleton_self wA'
          have hwA'_info := Finset.mem_filter.mp hwA'_sA
          have hwA'_mem : wA' ∈ (T.1.1 : Finset W) := hwA'_info.1
          have hwA'_ne_wB : wA' ≠ wB := by
            intro heq
            subst heq
            exact hwB_info.2 ((hcover wA').resolve_right hwA'_info.2)
          have hwA'_img := hwA'_mem
          rw [← T.1.image_vertexEmbedding, Finset.mem_image] at hwA'_img
          obtain ⟨jA, -, hjA⟩ := hwA'_img
          have hzero_both_ne : ∀ j : Fin (n + 3), j ≠ jB → j ≠ jA →
              gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true) = 0 := by
            intro j hjneB hjneA
            refine hzero_of_both (T.1.face j) ?_ ?_
            · refine ⟨wA', ?_, hwA'_info.2⟩
              rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
              refine ⟨?_, hwA'_mem⟩
              intro heq
              exact hjneA (T.1.vertexEmbedding.injective (heq.symm.trans hjA.symm))
            · refine ⟨wB, ?_, hwB_info.2⟩
              rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
              refine ⟨?_, hwB_mem⟩
              intro heq
              exact hjneB (T.1.vertexEmbedding.injective (heq.symm.trans hjB.symm))
          have hsub_jB : ∀ w ∈ (T.1.face jB).1.1, w ∈ Set.range f₁ := by
            intro w hw
            by_contra hnot
            rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase] at hw
            have hwsB : w ∈ sB := Finset.mem_filter.mpr ⟨hw.2, hnot⟩
            rw [hwB, Finset.mem_singleton] at hwsB
            exact hw.1 (hwsB.trans hjB.symm)
          have hsub_jA : ∀ w ∈ (T.1.face jA).1.1, w ∈ Set.range f₂ := by
            intro w hw
            by_contra hnot
            rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase] at hw
            have hwsA : w ∈ sA := Finset.mem_filter.mpr ⟨hw.2, hnot⟩
            rw [hwA', Finset.mem_singleton] at hwsA
            exact hw.1 (hwsA.trans hjA.symm)
          obtain ⟨c₁, hc₁⟩ := cell_eq_mapEmb_of_subset_range f₁ (T.1.face jB) hsub_jB
          obtain ⟨c₂, hc₂⟩ := cell_eq_mapEmb_of_subset_range f₂ (T.1.face jA) hsub_jA
          have hinter_card :
              ((SimplexCell.mapEmb f₁ c₁).1.1 ∩ (SimplexCell.mapEmb f₂ c₂).1.1 : Finset W).card =
                n + 1 := by
            rw [hc₁, hc₂]
            have hinter_eq :
                (T.1.face jB).1.1 ∩ (T.1.face jA).1.1 =
                  ((T.1.1 : Finset W).erase wB).erase wA' := by
              ext w
              simp only [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_inter,
                Finset.mem_erase, hjB, hjA]
              tauto
            rw [hinter_eq, Finset.card_erase_of_mem, Finset.card_erase_of_mem hwB_mem, T.1.2]
            · omega
            · exact Finset.mem_erase.mpr ⟨hwA'_ne_wB, hwA'_mem⟩
          rcases hcenter c₁ c₂ true true hinter_card with h0₁ | h0₂
          · have hface_jB_zero : gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face jB, true) = 0 := by
              rw [← hc₁, gluedFlux_apply_mapEmb_left, h0₁, mul_zero]
            have hzero_not_jA : ∀ j : Fin (n + 3), j ≠ jA →
                gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true) = 0 := by
              intro j hjne
              by_cases hjB_eq : j = jB
              · subst hjB_eq; exact hface_jB_zero
              · exact hzero_both_ne j hjB_eq hjne
            rw [map_smul, fluxPairing_smul, hsum, Finset.mul_sum,
              Finset.sum_eq_single jA (fun j _ hj ↦ by rw [hzero_not_jA j hj, mul_zero, mul_zero])
                (fun h ↦ False.elim (h (Finset.mem_univ jA)))]
            exact (hterm_le jA).trans (hbound_any (T.1.face jA))
          · have hface_jA_zero : gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face jA, true) = 0 := by
              rw [← hc₂, gluedFlux_apply_mapEmb_right f₁ f₂ hvanish, h0₂, mul_zero]
            have hzero_not_jB : ∀ j : Fin (n + 3), j ≠ jB →
                gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true) = 0 := by
              intro j hjne
              by_cases hjA_eq : j = jA
              · subst hjA_eq; exact hface_jA_zero
              · exact hzero_both_ne j hjne hjA_eq
            rw [map_smul, fluxPairing_smul, hsum, Finset.mul_sum,
              Finset.sum_eq_single jB (fun j _ hj ↦ by rw [hzero_not_jB j hj, mul_zero, mul_zero])
                (fun h ↦ False.elim (h (Finset.mem_univ jB)))]
            exact (hterm_le jB).trans (hbound_any (T.1.face jB))
        · have hA2 : 2 ≤ sA.card := by omega
          have hzero_other : ∀ j : Fin (n + 3), j ≠ jB →
              gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true) = 0 := by
            intro j hjne
            refine hzero_of_both (T.1.face j) (hex_A_in_face hA2 j) ⟨wB, ?_, hwB_info.2⟩
            rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
            refine ⟨?_, hwB_mem⟩
            intro heq
            exact hjne (T.1.vertexEmbedding.injective (heq.symm.trans hjB.symm))
          rw [map_smul, fluxPairing_smul, hsum, Finset.mul_sum,
            Finset.sum_eq_single jB (fun j _ hj ↦ by rw [hzero_other j hj, mul_zero, mul_zero])
              (fun h ↦ False.elim (h (Finset.mem_univ jB)))]
          exact (hterm_le jB).trans (hbound_any (T.1.face jB))
      · have hB2 : 2 ≤ sB.card := by omega
        by_cases hA1 : sA.card = 1
        · obtain ⟨wA, hwA⟩ := Finset.card_eq_one.mp hA1
          have hwA_sA : wA ∈ sA := hwA ▸ Finset.mem_singleton_self wA
          have hwA_info := Finset.mem_filter.mp hwA_sA
          have hwA_mem : wA ∈ (T.1.1 : Finset W) := hwA_info.1
          have hwA_img := hwA_mem
          rw [← T.1.image_vertexEmbedding, Finset.mem_image] at hwA_img
          obtain ⟨jA, -, hjA⟩ := hwA_img
          have hzero_other : ∀ j : Fin (n + 3), j ≠ jA →
              gluedFlux f₁ f₂ ϕ₁ ϕ₂ (T.1.face j, true) = 0 := by
            intro j hjne
            refine hzero_of_both (T.1.face j) ⟨wA, ?_, hwA_info.2⟩ (hex_B_in_face hB2 j)
            rw [AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase]
            refine ⟨?_, hwA_mem⟩
            intro heq
            exact hjne (T.1.vertexEmbedding.injective (heq.symm.trans hjA.symm))
          rw [map_smul, fluxPairing_smul, hsum, Finset.mul_sum,
            Finset.sum_eq_single jA (fun j _ hj ↦ by rw [hzero_other j hj, mul_zero, mul_zero])
              (fun h ↦ False.elim (h (Finset.mem_univ jA)))]
          exact (hterm_le jA).trans (hbound_any (T.1.face jA))
        · have hA2 : 2 ≤ sA.card := by omega
          rw [map_smul, fluxPairing_smul, hsum, Finset.mul_sum, Finset.sum_eq_zero]
          · norm_num
          · intro j _
            rw [hzero_of_both (T.1.face j) (hex_A_in_face hA2 j) (hex_B_in_face hB2 j),
              mul_zero, mul_zero]

end GluedFlux

/-! ### Disjoint union and Theorem 1 (`V_ℚ(K ⊔ K') = V_ℚ(K) + V_ℚ(K')`) -/

section DisjointUnion

/-- Canonical order-preserving vertex embedding `V ↪o V ⊕ₗ V'`. -/
def lexInl (V V' : Type*) [LinearOrder V] [LinearOrder V'] : V ↪o V ⊕ₗ V' :=
  OrderEmbedding.ofStrictMono (fun v ↦ toLex (Sum.inl v)) fun _ _ h ↦ by simpa using h

/-- Canonical order-preserving vertex embedding `V' ↪o V ⊕ₗ V'`. -/
def lexInr (V V' : Type*) [LinearOrder V] [LinearOrder V'] : V' ↪o V ⊕ₗ V' :=
  OrderEmbedding.ofStrictMono (fun v' ↦ toLex (Sum.inr v')) fun _ _ h ↦ by simpa using h

@[simp]
theorem lexInl_apply {V V' : Type*} [LinearOrder V] [LinearOrder V'] (v : V) :
    lexInl V V' v = toLex (Sum.inl v) := rfl

@[simp]
theorem lexInr_apply {V V' : Type*} [LinearOrder V] [LinearOrder V'] (v' : V') :
    lexInr V V' v' = toLex (Sum.inr v') := rfl

/-- The disjoint union of two admissible `d`-complexes on vertex type `V ⊕ₗ V'`. -/
noncomputable def AdmissibleComplex.disjointUnion
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d) :
    AdmissibleComplex (V ⊕ₗ V') d where
  one_le_dim := K.one_le_dim
  complex :=
    { faces := { s | (∃ s₁ ∈ K.complex, s = s₁.map (lexInl V V').toEmbedding) ∨
        (∃ s₂ ∈ K'.complex, s = s₂.map (lexInr V V').toEmbedding) }
      isRelLowerSet_faces := by
        rintro s (⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩)
        · refine ⟨Finset.Nonempty.map (f := (lexInl V V').toEmbedding)
            (K.complex.isRelLowerSet_faces hs₁).1, ?_⟩
          intro t hts ht
          obtain ⟨t₁, ht₁s₁, rfl⟩ := Finset.subset_map_iff.mp hts
          exact Or.inl ⟨t₁, (K.complex.isRelLowerSet_faces hs₁).2 ht₁s₁
            (Finset.map_nonempty.mp ht), rfl⟩
        · refine ⟨Finset.Nonempty.map (f := (lexInr V V').toEmbedding)
            (K'.complex.isRelLowerSet_faces hs₂).1, ?_⟩
          intro t hts ht
          obtain ⟨t₂, ht₂s₂, rfl⟩ := Finset.subset_map_iff.mp hts
          exact Or.inr ⟨t₂, (K'.complex.isRelLowerSet_faces hs₂).2 ht₂s₂
            (Finset.map_nonempty.mp ht), rfl⟩
      singleton_mem := by
        intro w
        cases hw : ofLex w with
        | inl v =>
          have hw' : w = toLex (Sum.inl v) := ofLex.injective hw
          refine Or.inl ⟨{v}, K.complex.singleton_mem v, ?_⟩
          ext x; simp [hw']
        | inr v' =>
          have hw' : w = toLex (Sum.inr v') := ofLex.injective hw
          refine Or.inr ⟨{v'}, K'.complex.singleton_mem v', ?_⟩
          ext x; simp [hw'] }
  isPure := by
    rw [PreAbstractSimplicialComplex.isPure_iff]
    rintro s (⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩)
    · obtain ⟨τ₁, hτ₁, hs₁τ₁, hcard⟩ :=
        PreAbstractSimplicialComplex.isPure_iff.mp K.isPure s₁ hs₁
      exact ⟨τ₁.map (lexInl V V').toEmbedding, Or.inl ⟨τ₁, hτ₁, rfl⟩,
        Finset.map_subset_map.mpr hs₁τ₁, by rw [Finset.card_map, hcard]⟩
    · obtain ⟨τ₂, hτ₂, hs₂τ₂, hcard⟩ :=
        PreAbstractSimplicialComplex.isPure_iff.mp K'.isPure s₂ hs₂
      exact ⟨τ₂.map (lexInr V V').toEmbedding, Or.inr ⟨τ₂, hτ₂, rfl⟩,
        Finset.map_subset_map.mpr hs₂τ₂, by rw [Finset.card_map, hcard]⟩
  chain := pushChain (lexInl V V').toEmbedding ℤ d K.chain +
    pushChain (lexInr V V').toEmbedding ℤ d K'.chain
  coeff_facet := by
    rintro c (⟨s₁, hs₁, hmap⟩ | ⟨s₂, hs₂, hmap⟩)
    · let c₁ : SimplexCell V d := ⟨⟨s₁, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (K.complex.isRelLowerSet_faces hs₁).1⟩, by
        have := c.2; rw [hmap, Finset.card_map] at this; exact this⟩
      have hc1 : c₁.mapEmb (lexInl V V').toEmbedding = c := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        rw [SimplexCell.mapEmb_val]
        exact hmap.symm
      have hdisj : ∀ c₂ : SimplexCell V' d,
          c₂.mapEmb (lexInr V V').toEmbedding ≠ c := by
        intro c₂ h
        have hmem : toLex (Sum.inr (c₂.vertexEmbedding 0)) ∈ c.1.1 := by
          rw [← h, SimplexCell.mapEmb_val, Finset.mem_map]
          exact ⟨c₂.vertexEmbedding 0, c₂.vertexEmbedding_mem 0, rfl⟩
        rw [hmap, Finset.mem_map] at hmem
        obtain ⟨x, -, hx⟩ := hmem
        change toLex (Sum.inl x) = toLex (Sum.inr _) at hx
        cases toLex.injective hx
      rw [Finsupp.add_apply, pushChain_apply_of_not_mem_range _ _ _ _ hdisj, add_zero, ← hc1,
        pushChain_apply_mapEmb, embSign_orderEmbedding, Int.cast_one, mul_one]
      exact K.coeff_facet c₁ hs₁
    · let c₂ : SimplexCell V' d := ⟨⟨s₂, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (K'.complex.isRelLowerSet_faces hs₂).1⟩, by
        have := c.2; rw [hmap, Finset.card_map] at this; exact this⟩
      have hc2 : c₂.mapEmb (lexInr V V').toEmbedding = c := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        rw [SimplexCell.mapEmb_val]
        exact hmap.symm
      have hdisj : ∀ c₁ : SimplexCell V d,
          c₁.mapEmb (lexInl V V').toEmbedding ≠ c := by
        intro c₁ h
        have hmem : toLex (Sum.inl (c₁.vertexEmbedding 0)) ∈ c.1.1 := by
          rw [← h, SimplexCell.mapEmb_val, Finset.mem_map]
          exact ⟨c₁.vertexEmbedding 0, c₁.vertexEmbedding_mem 0, rfl⟩
        rw [hmap, Finset.mem_map] at hmem
        obtain ⟨y, -, hy⟩ := hmem
        change toLex (Sum.inr y) = toLex (Sum.inl _) at hy
        cases toLex.injective hy
      rw [Finsupp.add_apply, pushChain_apply_of_not_mem_range _ _ _ _ hdisj, zero_add, ← hc2,
        pushChain_apply_mapEmb, embSign_orderEmbedding, Int.cast_one, mul_one]
      exact K'.coeff_facet c₂ hs₂
  coeff_outside := by
    intro c hc
    have h1 : pushChain (lexInl V V').toEmbedding ℤ d K.chain c = 0 := by
      by_cases hex : ∃ c₁ : SimplexCell V d,
          c₁.mapEmb (lexInl V V').toEmbedding = c
      · obtain ⟨c₁, h1c⟩ := hex
        rw [← h1c, pushChain_apply_mapEmb]
        have h1c_val : c.1.1 = c₁.1.1.map (lexInl V V').toEmbedding := by
          rw [← SimplexCell.mapEmb_val]
          exact congrArg (fun x : SimplexCell (V ⊕ₗ V') d ↦ x.1.1) h1c.symm
        have hnot1 : c₁.1.1 ∉ K.complex := fun hmem ↦
          hc (Or.inl ⟨c₁.1.1, hmem, h1c_val⟩)
        rw [K.coeff_outside c₁ hnot1, zero_mul]
      · push Not at hex
        exact pushChain_apply_of_not_mem_range _ _ _ _ hex
    have h2 : pushChain (lexInr V V').toEmbedding ℤ d K'.chain c = 0 := by
      by_cases hex : ∃ c₂ : SimplexCell V' d,
          c₂.mapEmb (lexInr V V').toEmbedding = c
      · obtain ⟨c₂, h2c⟩ := hex
        rw [← h2c, pushChain_apply_mapEmb]
        have h2c_val : c.1.1 = c₂.1.1.map (lexInr V V').toEmbedding := by
          rw [← SimplexCell.mapEmb_val]
          exact congrArg (fun x : SimplexCell (V ⊕ₗ V') d ↦ x.1.1) h2c.symm
        have hnot2 : c₂.1.1 ∉ K'.complex := fun hmem ↦
          hc (Or.inr ⟨c₂.1.1, hmem, h2c_val⟩)
        rw [K'.coeff_outside c₂ hnot2, zero_mul]
      · push Not at hex
        exact pushChain_apply_of_not_mem_range _ _ _ _ hex
    rw [Finsupp.add_apply, h1, h2, add_zero]
  boundaryless := by
    cases d with
    | zero => exact absurd K.one_le_dim (by omega)
    | succ n =>
      rw [isBoundaryless_succ_iff, map_add, simplexBoundary_pushChain, simplexBoundary_pushChain]
      have hk1 : simplexBoundary V ℤ n K.chain = 0 := K.simplexBoundary_chain
      have hk2 : simplexBoundary V' ℤ n K'.chain = 0 := K'.simplexBoundary_chain
      rw [hk1, hk2, map_zero, map_zero, add_zero]

@[simp]
theorem AdmissibleComplex.disjointUnion_chain
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d) :
    (K.disjointUnion K').chain =
      pushChain (lexInl V V').toEmbedding ℤ d K.chain +
        pushChain (lexInr V V').toEmbedding ℤ d K'.chain := rfl

/-- `mapChain V g` distributes over chain addition. -/
theorem mapChain_add_chain {V : Type*} {R S : Type*} [Ring R] [Ring S] (g : R →+* S)
    {n : ℕ} (x y : VertexChain V R n) :
    mapChain V g (x + y) = mapChain V g x + mapChain V g y := by
  ext c
  simp [mapChain_apply]

/-- The rational decomposition volume of the zero chain is `0`. -/
theorem volQ_zero_chain (V : Type*) [LinearOrder V] (d : ℕ) :
    volQ (0 : VertexChain V ℚ d) = 0 := by
  refine @volQ_eq_of_isOptimal V _ d (0 : VertexChain V ℚ d) 0 ⟨?_, fun β _ ↦ ?_⟩
  · rw [isDecomp_iff, map_zero]
  · rw [l1Norm_zero]
    exact l1Norm_nonneg β

/-- Existence of a box-bounded `[-1, 1]` optimal rational flux for any admissible
`(n + 1)`-complex. -/
theorem exists_optimal_flux_boxed_rat
    {V : Type*} [Finite V] [LinearOrder V] {n : ℕ} (K : AdmissibleComplex V (n + 1)) :
    ∃ ϕ : OrientedSimplex V (n + 1) → ℚ,
      IsValidFlux ϕ ∧
      fluxPairing ϕ (mapChain V (Int.castRingHom ℚ) K.chain) =
        volQ (mapChain V (Int.castRingHom ℚ) K.chain) ∧
      (∀ T : OrientedSimplex V (n + 1), ϕ T ∈ Set.Icc (-1 : ℚ) 1) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨fun _ ↦ 0, ⟨fun _ ↦ by simp, fun T ↦ ?_⟩,
      ?_, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
    · exact False.elim (hV.false (T.1.vertexEmbedding 0))
    · have hk : K.chain = 0 := by
        ext c; exact False.elim (hV.false (c.vertexEmbedding 0))
      rw [hk, mapChain_zero, fluxPairing_zero, volQ_zero_chain]
  · obtain ⟨w⟩ := hV
    obtain ⟨ϕ, hvalid, hopt, hbox, _⟩ := exists_optimal_flux_centered_rat K w
    exact ⟨ϕ, hvalid, hopt, hbox⟩

/-- **Theorem 1 (`main.tex` Theorem `thm: disjoint union`)**: rational simplicial decomposition
volume is additive under disjoint union of admissible `d`-complexes:
`V_ℚ(K ⊔ K') = V_ℚ(K) + V_ℚ(K')`. -/
theorem volQ_disjointUnion
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d) :
    volQ (mapChain (V ⊕ₗ V') (Int.castRingHom ℚ) (K.disjointUnion K').chain) =
      volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
        volQ (mapChain V' (Int.castRingHom ℚ) K'.chain) := by
  let f₁ : V ↪ V ⊕ₗ V' := (lexInl V V').toEmbedding
  let f₂ : V' ↪ V ⊕ₗ V' := (lexInr V V').toEmbedding
  have hcenter : ∀ {n : ℕ} (ϕ₁ : OrientedSimplex V (n + 1) → ℚ)
      (ϕ₂ : OrientedSimplex V' (n + 1) → ℚ)
      (c₁ : SimplexCell V (n + 1)) (c₂ : SimplexCell V' (n + 1)) (b₁ b₂ : Bool),
      ((SimplexCell.mapEmb f₁ c₁).1.1 ∩ (SimplexCell.mapEmb f₂ c₂).1.1 : Finset (V ⊕ₗ V')).card =
        n + 1 →
      ϕ₁ (c₁, b₁) = 0 ∨ ϕ₂ (c₂, b₂) = 0 := by
    intro n _ _ c₁ c₂ _ _ hcard
    have hpos : 0 < ((SimplexCell.mapEmb f₁ c₁).1.1 ∩
        (SimplexCell.mapEmb f₂ c₂).1.1 : Finset (V ⊕ₗ V')).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter] at hw
    have hw1 := hw.1
    have hw2 := hw.2
    rw [SimplexCell.mapEmb_val, Finset.mem_map] at hw1 hw2
    obtain ⟨x, _, hx⟩ := hw1
    obtain ⟨y, _, hy⟩ := hw2
    have hxy : toLex (Sum.inl x) = (toLex (Sum.inr y) : V ⊕ₗ V') := hx.trans hy.symm
    cases toLex.injective hxy
  classical
  have hchain_eq : mapChain (V ⊕ₗ V') (Int.castRingHom ℚ) (K.disjointUnion K').chain =
      pushChain f₁ ℚ d (mapChain V (Int.castRingHom ℚ) K.chain) +
        pushChain f₂ ℚ d (mapChain V' (Int.castRingHom ℚ) K'.chain) := by
    rw [AdmissibleComplex.disjointUnion_chain, mapChain_add_chain, pushChain_mapChain,
      pushChain_mapChain]
  have hupper :
      volQ (mapChain (V ⊕ₗ V') (Int.castRingHom ℚ) (K.disjointUnion K').chain) ≤
        volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
          volQ (mapChain V' (Int.castRingHom ℚ) K'.chain) := by
    obtain ⟨α₁, hopt₁, hvol₁⟩ := K.exists_isOptimalQDecomp
    obtain ⟨α₂, hopt₂, hvol₂⟩ := K'.exists_isOptimalQDecomp
    obtain ⟨β, hoptβ, _⟩ := (K.disjointUnion K').exists_isOptimalQDecomp
    rw [hvol₁, hvol₂]
    have hdecomp : IsDecomp ℚ
        (mapChain (V ⊕ₗ V') (Int.castRingHom ℚ) (K.disjointUnion K').chain)
        (pushChain f₁ ℚ (d + 1) α₁ + pushChain f₂ ℚ (d + 1) α₂) := by
      rw [isDecomp_iff, hchain_eq, map_add, simplexBoundary_pushChain, simplexBoundary_pushChain,
        hopt₁.1, hopt₂.1]
    calc volQ (mapChain (V ⊕ₗ V') (Int.castRingHom ℚ) (K.disjointUnion K').chain)
        ≤ l1Norm (pushChain f₁ ℚ (d + 1) α₁ + pushChain f₂ ℚ (d + 1) α₂) :=
          volQ_le_of_isOptimal_exists ⟨β, hoptβ⟩ hdecomp
      _ ≤ l1Norm (pushChain f₁ ℚ (d + 1) α₁) + l1Norm (pushChain f₂ ℚ (d + 1) α₂) :=
          l1Norm_add_le _ _
      _ = l1Norm α₁ + l1Norm α₂ := by rw [l1Norm_pushChain, l1Norm_pushChain]
  have hlower :
      volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
        volQ (mapChain V' (Int.castRingHom ℚ) K'.chain) ≤
      volQ (mapChain (V ⊕ₗ V') (Int.castRingHom ℚ) (K.disjointUnion K').chain) := by
    cases d with
    | zero => exact absurd K.one_le_dim (by omega)
    | succ n =>
      obtain ⟨ϕ₁, hvalid₁, hopt₁, hbox₁⟩ := exists_optimal_flux_boxed_rat K
      obtain ⟨ϕ₂, hvalid₂, hopt₂, hbox₂⟩ := exists_optimal_flux_boxed_rat K'
      have hvanish : ∀ (c₁ : SimplexCell V (n + 1)) (c₂ : SimplexCell V' (n + 1)) (b : Bool),
          c₁.mapEmb f₁ = c₂.mapEmb f₂ →
          ϕ₁ (c₁, b) = 0 ∧ ϕ₂ (c₂, b) = 0 := by
        intro c₁ c₂ _ h
        have hmem : toLex (Sum.inl (c₁.vertexEmbedding 0)) ∈ (c₂.mapEmb f₂).1.1 := by
          rw [← h, SimplexCell.mapEmb_val, Finset.mem_map]
          exact ⟨c₁.vertexEmbedding 0, c₁.vertexEmbedding_mem 0, rfl⟩
        rw [SimplexCell.mapEmb_val, Finset.mem_map] at hmem
        obtain ⟨y, -, hy⟩ := hmem
        change toLex (Sum.inr y) = toLex (Sum.inl _) at hy
        cases toLex.injective hy
      have hcover : ∀ w : V ⊕ₗ V', w ∈ Set.range f₁ ∨ w ∈ Set.range f₂ := by
        intro w
        cases hw : ofLex w with
        | inl v => exact Or.inl ⟨v, (ofLex.injective hw).symm⟩
        | inr v' => exact Or.inr ⟨v', (ofLex.injective hw).symm⟩
      let ϕStar := gluedFlux f₁ f₂ ϕ₁ ϕ₂
      have hvalidStar : IsValidFlux ϕStar :=
        gluedFlux_isValidFlux _ _ hcover hvalid₁ hvalid₂ hbox₁ hbox₂ hvanish (hcenter ϕ₁ ϕ₂)
      have hpair : fluxPairing ϕStar
          (mapChain (V ⊕ₗ V') (Int.castRingHom ℚ) (K.disjointUnion K').chain) =
          volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
            volQ (mapChain V' (Int.castRingHom ℚ) K'.chain) := by
        rw [hchain_eq, fluxPairing_add, fluxPairing_gluedFlux_pushChain_left,
          fluxPairing_gluedFlux_pushChain_right _ _ hvanish, hopt₁, hopt₂]
      rw [← hpair]
      obtain ⟨α₁₂, hopt₁₂, _⟩ := (K.disjointUnion K').exists_isOptimalQDecomp
      exact flux_lb_lemma_rat ⟨α₁₂, hopt₁₂.1⟩ hvalidStar
  exact le_antisymm hupper hlower

end DisjointUnion

end Papers.arxiv_2404_01279

