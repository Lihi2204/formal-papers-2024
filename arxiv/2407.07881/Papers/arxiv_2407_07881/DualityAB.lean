module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   deletion order and Coxeter groups", arXiv:2407.07881, https://arxiv.org/abs/2407.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.041. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07881.ArtinianOrders
public import Papers.arxiv_2407_07881.SuccessorAlgorithm
public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.Combinatorics.SignedPermutation.Coxeter

import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Coxeter.Bruhat
import TauCeti.GroupTheory.Coxeter.LongestElement

/-!
# Duality Property, Cayley Embedding, and Theorem 7.1 (`A_n` and `B_n`)

Formalization of the first half of Section 7 ("Duality for Coxeter Groups") of Nicolaides and
Rowley, *The deletion order and Coxeter groups* (`arXiv:2407.07881`, `main.tex:700-837`).

## Main declarations

* `Papers.arxiv_2407_07881.algoLabel_eq_artinianRank_add_one`:
  `L(w) = L₀(w) + 1` linking Algorithm 5.1 with the Artinian rank (`main.tex:665`).
* `Papers.arxiv_2407_07881.coxeterCayleyEmbedding`:
  the Cayley embedding `φ : W →* Equiv.Perm (Fin |W|)` satisfying `(L(u))φ(w) = L(u * w⁻¹)`.
* `Papers.arxiv_2407_07881.HasDualityProperty`:
  the duality predicate `∀ w : W, L(w) + L(ω₀ * w) = |W| + 1` (`main.tex:703`).
* `Papers.arxiv_2407_07881.duality_step1_rank`,
  `Papers.arxiv_2407_07881.duality_step2_cosetRep`,
  `Papers.arxiv_2407_07881.duality_step3_decomp`,
  `Papers.arxiv_2407_07881.duality_step4_cosetSwap`,
  `Papers.arxiv_2407_07881.duality_step5_longest_mul`,
  `Papers.arxiv_2407_07881.hasDualityProperty_of_cosetChain`:
  all five numbered steps `(\ref{duality}.1)`–`(\ref{duality}.5)` and the general inductive
  coset-chain duality criterion.
* `Papers.arxiv_2407_07881.hasDualityProperty_typeA`,
  `Papers.arxiv_2407_07881.hasDualityProperty_typeB`:
  **Theorem 7.1**: the duality property holds for every finite Coxeter group
  of type `A_n` (`CoxeterMatrix.A n`) and type `B_n` (`(CoxeterMatrix.B n).reindex Fin.revPerm`
  with the paper's `s₁ =⁴ s₂ — s₃ — ⋯ — s_n` total ordering, and equivalently `CoxeterMatrix.B n`
  with the reversed generator order `OrderDual (Fin n)`).
-/

public section

namespace Papers.arxiv_2407_07881

open CoxeterSystem

/-! ### Link `L(w) = L₀(w) + 1`, Cayley embedding, and the duality property -/

section DualityDef

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

/-- Algorithm 5.1's `1`-based label equals `1` plus the zero-based Artinian rank `L₀(w)`. -/
theorem algoLabel_eq_artinianRank_add_one [Fintype W] (w : W) :
    algoLabel cs w = artinianRank cs w + 1 := by
  classical
  rw [algoLabel_eq_rank cs w, artinianRank_def,
    ← Set.ncard_coe_finset (Finset.univ.filter fun u : W ↦ coxDeletionLT cs u w)]
  congr 2
  ext u
  simp

/-- The **duality property** (`main.tex:703`): for every `w : W`, `L(w) + L(ω₀ * w) = |W| + 1`,
where `ω₀ = cs.longestElement`. -/
def HasDualityProperty [Fintype W] : Prop :=
  ∀ w : W, algoLabel cs w + algoLabel cs (cs.longestElement * w) = Fintype.card W + 1

theorem hasDualityProperty_def [Fintype W] :
    HasDualityProperty cs =
      (∀ w : W, algoLabel cs w + algoLabel cs (cs.longestElement * w) = Fintype.card W + 1) := by
  rw [HasDualityProperty]

theorem hasDualityProperty_iff_artinianRank [Fintype W] :
    HasDualityProperty cs ↔
      ∀ w : W, artinianRank cs w + artinianRank cs (cs.longestElement * w) =
        Fintype.card W - 1 := by
  rw [hasDualityProperty_def]
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  refine forall_congr' fun w ↦ ?_
  rw [algoLabel_eq_artinianRank_add_one, algoLabel_eq_artinianRank_add_one]
  omega

/-- Every subsingleton (trivial) Coxeter system trivially satisfies the duality property. -/
theorem hasDualityProperty_of_subsingleton [Fintype W] [Subsingleton W] :
    HasDualityProperty cs := by
  rw [hasDualityProperty_iff_artinianRank]
  intro w
  have hw : w = 1 := Subsingleton.elim w 1
  have hlong : cs.longestElement * w = 1 := Subsingleton.elim _ 1
  have hcard : Fintype.card W = 1 := Fintype.card_eq_one_iff.mpr ⟨1, fun u ↦ Subsingleton.elim u 1⟩
  rw [hlong, hw, artinianRank_one, hcard]

/-- The **Cayley embedding** `φ : W →* Equiv.Perm (Fin |W|)` induced by `<_Δ^W` (`main.tex:703`),
satisfying `(L(u)) φ(w) = L(u * w⁻¹)`. -/
noncomputable def coxeterCayleyEmbedding [Fintype W] : W →* Equiv.Perm (Fin (Fintype.card W)) where
  toFun w := (algoLabelEquiv cs).symm.trans ((Equiv.mulRight w⁻¹).trans (algoLabelEquiv cs))
  map_one' := by ext i; simp
  map_mul' w₁ w₂ := by
    ext i
    simp [mul_assoc]

theorem coxeterCayleyEmbedding_apply [Fintype W] (w : W) (i : Fin (Fintype.card W)) :
    coxeterCayleyEmbedding cs w i =
      algoLabelEquiv cs ((algoLabelEquiv cs).symm i * w⁻¹) := by
  rw [coxeterCayleyEmbedding]
  simp

theorem algoLabelEquiv_coxeterCayleyEmbedding [Fintype W] (w u : W) :
    coxeterCayleyEmbedding cs w (algoLabelEquiv cs u) = algoLabelEquiv cs (u * w⁻¹) := by
  rw [coxeterCayleyEmbedding_apply, Equiv.symm_apply_apply]

theorem algoLabel_coxeterCayleyEmbedding [Fintype W] (w u : W) :
    algoLabel cs ((algoLabelEquiv cs).symm (coxeterCayleyEmbedding cs w (algoLabelEquiv cs u))) =
      algoLabel cs (u * w⁻¹) := by
  rw [algoLabelEquiv_coxeterCayleyEmbedding, algoLabel_eq_algoLabelEquiv_add_one,
    algoLabel_eq_algoLabelEquiv_add_one, Equiv.symm_apply_apply]

theorem coxeterCayleyEmbedding_injective [Fintype W] :
    Function.Injective (coxeterCayleyEmbedding cs) := by
  intro w₁ w₂ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (Fintype.card W)) ↦ σ (algoLabelEquiv cs 1)) h
  rw [algoLabelEquiv_coxeterCayleyEmbedding, algoLabelEquiv_coxeterCayleyEmbedding] at h0
  have hinv : (w₁⁻¹ : W) = w₂⁻¹ := by simpa using (algoLabelEquiv cs).injective h0
  exact inv_injective hinv

end DualityDef

/-! ### Transport along order-preserving Coxeter-system isomorphisms and parabolic restriction -/

section IsoTransport

/-- Canonical group isomorphism induced by an isomorphism of Coxeter matrices. -/
def coxeterSystemIso {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    (eB : B ≃ B') (he : ∀ i j, M i j = M' (eB i) (eB j)) : W ≃* W' :=
  let he' : ∀ i j, M' i j = M (eB.symm i) (eB.symm j) := fun i j ↦ by
    have h := (he (eB.symm i) (eB.symm j)).symm
    rwa [eB.apply_symm_apply, eB.apply_symm_apply] at h
  { toFun := cs.parabolicHom cs' he
    invFun := cs'.parabolicHom cs he'
    left_inv := fun w ↦ by
      refine cs.simple_induction_right
        (p := fun x ↦ cs'.parabolicHom cs he' (cs.parabolicHom cs' he x) = x) w
        (by simp) fun u i ih ↦ ?_
      rw [map_mul, map_mul, cs.parabolicHom_simple he, cs'.parabolicHom_simple he',
        eB.symm_apply_apply, ih]
    right_inv := fun w ↦ by
      refine cs'.simple_induction_right
        (p := fun x ↦ cs.parabolicHom cs' he (cs'.parabolicHom cs he' x) = x) w
        (by simp) fun u i ih ↦ ?_
      rw [map_mul, map_mul, cs'.parabolicHom_simple he', cs.parabolicHom_simple he,
        eB.apply_symm_apply, ih]
    map_mul' := map_mul (cs.parabolicHom cs' he) }

theorem coxeterSystemIso_simple {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    (eB : B ≃ B') (he : ∀ i j, M i j = M' (eB i) (eB j)) (i : B) :
    coxeterSystemIso cs cs' eB he (cs.simple i) = cs'.simple (eB i) := by
  rw [coxeterSystemIso]
  exact cs.parabolicHom_simple he i

private lemma deletionLE_map_orderEmbedding {B B' : Type*} [LinearOrder B] [LinearOrder B']
    [Fintype B] [Fintype B'] (eB : B ↪o B') (u v : List B) :
    deletionLE (u.map eB) (v.map eB) ↔ deletionLE u v := by
  rw [deletionLE_iff_lt_or_eq, deletionLE_iff_lt_or_eq, deletionLT_map_iff eB u v,
    (List.map_injective_iff.mpr eB.injective).eq_iff]

theorem deletionNormalForm_map_orderIso {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    [Fintype B] [LinearOrder B] [Fintype B'] [LinearOrder B']
    (eB : B ≃o B') (eW : W ≃* W') (he : ∀ i : B, eW (cs.simple i) = cs'.simple (eB i))
    (w : W) :
    deletionNormalForm cs' (eW w) = (deletionNormalForm cs w).map eB := by
  have hprod : ∀ ω : List B, cs'.wordProd (ω.map eB) = eW (cs.wordProd ω) := fun ω ↦ by
    induction ω with
    | nil => simp
    | cons a ω ih => simp [cs.wordProd_cons, cs'.wordProd_cons, he a, ih]
  have hlen : ∀ u : W, cs'.length (eW u) = cs.length u := by
    intro u
    refine le_antisymm ?_ ?_
    · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
      calc cs'.length (eW (cs.wordProd ω)) = cs'.length (cs'.wordProd (ω.map eB)) := by
            rw [hprod]
        _ ≤ (ω.map eB).length := cs'.length_wordProd_le _
        _ = cs.length (cs.wordProd ω) := by simp [hω.eq]
    · obtain ⟨τ, hτ, hτ_eq⟩ := cs'.exists_isReduced (eW u)
      let ω : List B := τ.map eB.symm
      have hω_map : ω.map eB = τ := by
        simp only [ω, List.map_map, Function.comp_def, OrderIso.apply_symm_apply, List.map_id']
      have hωu : cs.wordProd ω = u := eW.injective (by rw [← hprod, hω_map, hτ_eq])
      calc cs.length u = cs.length (cs.wordProd ω) := by rw [hωu]
        _ ≤ ω.length := cs.length_wordProd_le ω
        _ = τ.length := by simp [ω]
        _ = cs'.length (eW u) := by rw [hτ_eq, hτ.eq]
  have hred_iff : ∀ ω : List B, cs'.IsReduced (ω.map eB) ↔ cs.IsReduced ω := fun ω ↦ by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.IsReduced, hprod, hlen, List.length_map]
  symm
  rw [eq_deletionNormalForm_iff]
  refine ⟨(hred_iff _).mpr (isReduced_deletionNormalForm cs w),
    by rw [hprod, wordProd_deletionNormalForm], fun τ hτ hτprod ↦ ?_⟩
  let σ : List B := τ.map eB.symm
  have hσ_map : σ.map eB = τ := by
    simp only [σ, List.map_map, Function.comp_def, OrderIso.apply_symm_apply, List.map_id']
  have hσ_red : cs.IsReduced σ := (hred_iff σ).mp (hσ_map.symm ▸ hτ)
  have hσ_prod : cs.wordProd σ = w := eW.injective (by rw [← hprod, hσ_map, hτprod])
  have hle := deletionLE_deletionNormalForm_of_isReduced cs hσ_red hσ_prod
  rw [← hσ_map]
  exact (deletionLE_map_orderEmbedding eB.toOrderEmbedding _ _).mpr hle

theorem coxDeletionLT_map_orderIso_iff {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    [Fintype B] [LinearOrder B] [Fintype B'] [LinearOrder B']
    (eB : B ≃o B') (eW : W ≃* W') (he : ∀ i : B, eW (cs.simple i) = cs'.simple (eB i))
    (u v : W) :
    coxDeletionLT cs' (eW u) (eW v) ↔ coxDeletionLT cs u v := by
  rw [coxDeletionLT_iff, coxDeletionLT_iff, deletionNormalForm_map_orderIso cs cs' eB eW he,
    deletionNormalForm_map_orderIso cs cs' eB eW he]
  exact deletionLT_map_iff eB.toOrderEmbedding _ _

theorem artinianRank_map_orderIso {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    [Fintype B] [LinearOrder B] [Fintype B'] [LinearOrder B']
    (eB : B ≃o B') (eW : W ≃* W') (he : ∀ i : B, eW (cs.simple i) = cs'.simple (eB i))
    (w : W) :
    artinianRank cs' (eW w) = artinianRank cs w := by
  let eqv : ↥{u : W | coxDeletionLT cs u w} ≃ ↥{u' : W' | coxDeletionLT cs' u' (eW w)} :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨eW u, (coxDeletionLT_map_orderIso_iff cs cs' eB eW he u w).mpr hu⟩
      invFun := fun ⟨u', hu'⟩ ↦ ⟨eW.symm u', by
        have := (coxDeletionLT_map_orderIso_iff cs cs' eB eW he (eW.symm u') w).mp (by simpa)
        exact this⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (eW.symm_apply_apply u)
      right_inv := fun ⟨u', _⟩ ↦ Subtype.ext (eW.apply_symm_apply u') }
  rw [artinianRank_def, artinianRank_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_congr eqv]

theorem longestElement_map_orderIso {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    [Finite W] [Finite W']
    (eB : B ≃ B') (eW : W ≃* W') (he : ∀ i : B, eW (cs.simple i) = cs'.simple (eB i)) :
    eW cs.longestElement = cs'.longestElement := by
  have hprod : ∀ ω : List B, cs'.wordProd (ω.map eB) = eW (cs.wordProd ω) := fun ω ↦ by
    induction ω with
    | nil => simp
    | cons a ω ih => simp [cs.wordProd_cons, cs'.wordProd_cons, he a, ih]
  have hlen : ∀ u : W, cs'.length (eW u) = cs.length u := by
    intro u
    refine le_antisymm ?_ ?_
    · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
      calc cs'.length (eW (cs.wordProd ω)) = cs'.length (cs'.wordProd (ω.map eB)) := by
            rw [hprod]
        _ ≤ (ω.map eB).length := cs'.length_wordProd_le _
        _ = cs.length (cs.wordProd ω) := by simp [hω.eq]
    · obtain ⟨τ, hτ, hτ_eq⟩ := cs'.exists_isReduced (eW u)
      let ω : List B := τ.map eB.symm
      have hω_map : ω.map eB = τ := by simp [ω]
      have hωu : cs.wordProd ω = u := eW.injective (by rw [← hprod, hω_map, hτ_eq])
      calc cs.length u = cs.length (cs.wordProd ω) := by rw [hωu]
        _ ≤ ω.length := cs.length_wordProd_le ω
        _ = τ.length := by simp [ω]
        _ = cs'.length (eW u) := by rw [hτ_eq, hτ.eq]
  refine cs'.eq_longestElement_of_isLongest ?_
  rw [cs'.isLongest_iff]
  intro u'
  obtain ⟨u, rfl⟩ := eW.surjective u'
  rw [← map_mul, hlen, hlen, hlen]
  exact cs.length_mul_longestElement_add_length u

theorem hasDualityProperty_of_coxeterOrderIso {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    [Fintype B] [LinearOrder B] [Fintype B'] [LinearOrder B'] [Fintype W] [Fintype W']
    (eB : B ≃o B') (eW : W ≃* W') (he : ∀ i : B, eW (cs.simple i) = cs'.simple (eB i)) :
    HasDualityProperty cs ↔ HasDualityProperty cs' := by
  rw [hasDualityProperty_iff_artinianRank, hasDualityProperty_iff_artinianRank]
  have hcard : Fintype.card W' = Fintype.card W := Fintype.card_congr eW.symm.toEquiv
  have hlong := longestElement_map_orderIso cs cs' eB.toEquiv eW he
  constructor
  · intro h w'
    obtain ⟨w, rfl⟩ := eW.surjective w'
    rw [← hlong, ← map_mul, artinianRank_map_orderIso cs cs' eB eW he,
      artinianRank_map_orderIso cs cs' eB eW he, hcard]
    exact h w
  · intro h w
    have hw := h (eW w)
    rw [← hlong, ← map_mul, artinianRank_map_orderIso cs cs' eB eW he,
      artinianRank_map_orderIso cs cs' eB eW he, hcard] at hw
    exact hw

private lemma mem_parabolic_lt_max_of_coxDeletionLT {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Fintype B] [LinearOrder B] [Nonempty B]
    {x y : W}
    (hx : x ∈ cs.parabolic {i : B | i < Finset.univ.max' Finset.univ_nonempty})
    (hyx : coxDeletionLT cs y x) :
    y ∈ cs.parabolic {i : B | i < Finset.univ.max' Finset.univ_nonempty} := by
  let m : B := Finset.univ.max' Finset.univ_nonempty
  have hdx : coxDeltaPart cs m x = 1 := by
    simpa using coxDeltaPart_minimalCosetRep_mul_parabolic cs (cs.isMinimalCosetRep_one _) hx
  have hdich := coxDeletionLT_iff_deltaPart_tauStep cs y x
  dsimp only at hdich
  rw [hdich, hdx] at hyx
  rcases hyx with hbad | ⟨hdy, _⟩
  · exact absurd hbad (not_coxDeletionLT_one_right cs _)
  · have hy_eq : coxTauStep cs m y = y := by
      have hmul := coxDeltaPart_mul_coxTauStep_max cs y
      dsimp only at hmul
      rwa [hdy, one_mul] at hmul
    rw [← hy_eq]
    exact coxTauStep_mem_parabolic_max cs y

/-- For `J = {j : B | j < max}`, restricting the deletion order to `cs.parabolicSystem J`
preserves `deletionNormalForm`, `<_Δ^W`, and `algoLabel` (`main.tex:768-769`). -/
theorem algoLabel_parabolicSystem_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Fintype B] [LinearOrder B] [Nonempty B] [Fintype W]
    [Fintype {j : B | j < Finset.univ.max' Finset.univ_nonempty}]
    [Fintype (cs.parabolic {j : B | j < Finset.univ.max' Finset.univ_nonempty})]
    (y : cs.parabolic {j : B | j < Finset.univ.max' Finset.univ_nonempty}) :
    algoLabel (cs.parabolicSystem {j : B | j < Finset.univ.max' Finset.univ_nonempty}) y =
      algoLabel cs y.1 := by
  let J : Set B := {j : B | j < Finset.univ.max' Finset.univ_nonempty}
  let csJ := cs.parabolicSystem J
  let f : J ↪o B := OrderEmbedding.subtype (· ∈ J)
  have hnf_map : ∀ z : cs.parabolic J,
      (deletionNormalForm csJ z).map Subtype.val = deletionNormalForm cs z.1 := by
    intro z
    rw [eq_deletionNormalForm_iff]
    refine ⟨(cs.parabolicSystem_isReduced_iff J _).mp (isReduced_deletionNormalForm csJ z),
      by rw [← cs.parabolicSystem_wordProd J, wordProd_deletionNormalForm], fun τ hτ hτp ↦ ?_⟩
    have hmem : ∀ i ∈ τ, i ∈ J := fun i hi ↦
      cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isReduced τ hτ
        (hτp.symm ▸ z.2) i hi)
    have hex : ∃ σ : List J, σ.map Subtype.val = τ := by
      clear hτ hτp
      induction τ with
      | nil => exact ⟨[], rfl⟩
      | cons a l ih_l =>
        obtain ⟨σ', hσ'⟩ := ih_l fun i hi ↦ hmem i (List.mem_cons_of_mem a hi)
        exact ⟨⟨a, hmem a List.mem_cons_self⟩ :: σ', by simp [hσ']⟩
    obtain ⟨σ, hσ_map⟩ := hex
    have hσ_red : csJ.IsReduced σ := by
      rw [cs.parabolicSystem_isReduced_iff J, hσ_map]
      exact hτ
    have hσ_prod : csJ.wordProd σ = z := Subtype.ext (by
      rw [cs.parabolicSystem_wordProd J, hσ_map, hτp])
    have hle := deletionLE_deletionNormalForm_of_isReduced csJ hσ_red hσ_prod
    rw [← hσ_map]
    exact (deletionLE_map_orderEmbedding f _ _).mpr hle
  have hlt_iff : ∀ z₁ z₂ : cs.parabolic J,
      coxDeletionLT csJ z₁ z₂ ↔ coxDeletionLT cs z₁.1 z₂.1 := by
    intro z₁ z₂
    rw [coxDeletionLT_iff, coxDeletionLT_iff, ← hnf_map z₁, ← hnf_map z₂]
    exact (deletionLT_map_iff f _ _).symm
  let eqv : ↥{u : cs.parabolic J | coxDeletionLT csJ u y} ≃
      ↥{v : W | coxDeletionLT cs v y.1} :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u.1, (hlt_iff u y).mp hu⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨⟨v, mem_parabolic_lt_max_of_coxDeletionLT cs y.2 hv⟩, (hlt_iff _ _).mpr hv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [algoLabel_eq_artinianRank_add_one, algoLabel_eq_artinianRank_add_one,
    artinianRank_def, artinianRank_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr eqv]

end IsoTransport

/-! ### General inductive steps `(\ref{duality}.1)`–`(\ref{duality}.5)` -/

section GeneralDualitySteps

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

/-- **`(\ref{duality}.1)`** (`main.tex:776-785`): for any minimal coset representative `c` of
`W_{< max}` and `x ∈ W_{< max}`, `L(c * x) + 1 = L(c) + L(x)`. -/
theorem duality_step1_rank [Nonempty B] [Fintype W] {c x : W}
    (hc : cs.IsMinimalCosetRep {i : B | i < Finset.univ.max' Finset.univ_nonempty} c)
    (hx : x ∈ cs.parabolic {i : B | i < Finset.univ.max' Finset.univ_nonempty}) :
    algoLabel cs (c * x) + 1 = algoLabel cs c + algoLabel cs x := by
  simp only [algoLabel_eq_artinianRank_add_one]
  rw [artinianRank_eq_artinianRank_coxDeltaPart_add_coxTauStep cs (isArtinian_of_finite cs) (c * x),
    coxDeltaPart_minimalCosetRep_mul_parabolic cs hc hx,
    coxTauStep_minimalCosetRep_mul_parabolic cs hc hx]
  omega

/-- Index-based form of **`(\ref{duality}.2)`**: if `c : Fin k → W` enumerates all minimal coset
representatives of `W_{< max}` in strictly `<_Δ^W`-increasing order, then
`L(c i) = i * |W_{< max}| + 1`. -/
theorem duality_step2_cosetRep_of_strictMono [Nonempty B] [Fintype W] {k : ℕ} (c : Fin k → W)
    (hc_rep : ∀ i : Fin k,
      cs.IsMinimalCosetRep {j : B | j < Finset.univ.max' Finset.univ_nonempty} (c i))
    (hc_surj : ∀ u : W,
      cs.IsMinimalCosetRep {j : B | j < Finset.univ.max' Finset.univ_nonempty} u →
        ∃ i : Fin k, c i = u)
    (hc_lt : ∀ ⦃i j : Fin k⦄, i < j → coxDeletionLT cs (c i) (c j)) (i : Fin k) :
    algoLabel cs (c i) =
      i.val * Nat.card (cs.parabolic {j : B | j < Finset.univ.max' Finset.univ_nonempty}) + 1 := by
  classical
  let m : B := Finset.univ.max' Finset.univ_nonempty
  let J : Set B := {j : B | j < m}
  let C := {u : W // cs.IsMinimalCosetRep J u}
  have hc_lt_iff : ∀ a b : Fin k, coxDeletionLT cs (c a) (c b) ↔ a < b := by
    intro a b
    constructor
    · intro h
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
      · exact coxDeletionLT_irrefl cs _ h
      · exact coxDeletionLT_asymm cs (hc_lt hba) h
    · exact fun h ↦ hc_lt h
  have hc_inj : Function.Injective c := fun a b hab ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ne_of_coxDeletionLT cs (hc_lt h) hab
    · exact (ne_of_coxDeletionLT cs (hc_lt h)).symm hab
  let e : ↥{u : C | coxDeletionLT cs u.1 (c i)} ≃ ↥(Finset.Iio i) :=
    { toFun := fun ⟨u, hu⟩ ↦
        have hmem : (hc_surj u.1 u.2).choose < i :=
          (hc_lt_iff _ i).mp (by rwa [(hc_surj u.1 u.2).choose_spec])
        ⟨(hc_surj u.1 u.2).choose, Finset.mem_Iio.mpr hmem⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨⟨c j, hc_rep j⟩, hc_lt (Finset.mem_Iio.mp hj)⟩
      left_inv := fun ⟨⟨u, hu⟩, _⟩ ↦ Subtype.ext (Subtype.ext (hc_surj u hu).choose_spec)
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (hc_inj (hc_surj (c j) (hc_rep j)).choose_spec) }
  have hncard : ({u : C | coxDeletionLT cs u.1 (c i)}).ncard = i.val := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fin.card_Iio]
  rw [algoLabel_eq_artinianRank_add_one, artinianRank_of_isMinimalCosetRep_max cs (hc_rep i),
    hncard]

/-- **`(\ref{duality}.2)`** (`main.tex:787-793`): when the `<_Δ^W`-ordered minimal coset
representatives `c : Fin k → W` have `cs.length (c i) = i`, `L(c i) = ℓ(c i) * |W_{< max}| + 1`.
-/
theorem duality_step2_cosetRep [Nonempty B] [Fintype W] {k : ℕ} (c : Fin k → W)
    (hc_rep : ∀ i : Fin k,
      cs.IsMinimalCosetRep {j : B | j < Finset.univ.max' Finset.univ_nonempty} (c i))
    (hc_surj : ∀ u : W,
      cs.IsMinimalCosetRep {j : B | j < Finset.univ.max' Finset.univ_nonempty} u →
        ∃ i : Fin k, c i = u)
    (hc_lt : ∀ ⦃i j : Fin k⦄, i < j → coxDeletionLT cs (c i) (c j))
    (hc_len : ∀ i : Fin k, cs.length (c i) = i.val) (i : Fin k) :
    algoLabel cs (c i) =
      cs.length (c i) *
        Nat.card (cs.parabolic {j : B | j < Finset.univ.max' Finset.univ_nonempty}) + 1 := by
  rw [hc_len i]
  exact duality_step2_cosetRep_of_strictMono cs c hc_rep hc_surj hc_lt i

/-- **`(\ref{duality}.3)`** (`main.tex:797-798`): combining `(duality.1)` and `(duality.2)`,
for `w = c i * x` with `x ∈ W_{< max}`, `L(c i * x) = ℓ(c i) * |W_{< max}| + L(x)`. -/
theorem duality_step3_decomp [Nonempty B] [Fintype W] {k : ℕ} (c : Fin k → W)
    (hc_rep : ∀ i : Fin k,
      cs.IsMinimalCosetRep {j : B | j < Finset.univ.max' Finset.univ_nonempty} (c i))
    (hc_surj : ∀ u : W,
      cs.IsMinimalCosetRep {j : B | j < Finset.univ.max' Finset.univ_nonempty} u →
        ∃ i : Fin k, c i = u)
    (hc_lt : ∀ ⦃i j : Fin k⦄, i < j → coxDeletionLT cs (c i) (c j))
    (hc_len : ∀ i : Fin k, cs.length (c i) = i.val) (i : Fin k) {x : W}
    (hx : x ∈ cs.parabolic {j : B | j < Finset.univ.max' Finset.univ_nonempty}) :
    algoLabel cs (c i * x) =
      cs.length (c i) *
        Nat.card (cs.parabolic {j : B | j < Finset.univ.max' Finset.univ_nonempty}) +
        algoLabel cs x := by
  have h1 := duality_step1_rank cs (hc_rep i) hx
  have h2 := duality_step2_cosetRep cs c hc_rep hc_surj hc_lt hc_len i
  omega

omit [Fintype B] [LinearOrder B] in
/-- **`(\ref{duality}.4)`** (`main.tex:801-803`, general finite Coxeter systems): left
multiplication by `ω₀ = cs.longestElement` sends minimal coset representatives `c₁` of `W_J` to
minimal coset representatives `c₂ = ω₀ * c₁ * ω₀^J`, swaps `c₁ * W_J` and `c₂ * W_J`, and
satisfies `ℓ(c₁) + ℓ(c₂) + ℓ(ω₀^J) = ℓ(ω₀)`. -/
theorem duality_step4_cosetSwap [Finite W] (J : Set B) {c₁ : W}
    (hc₁ : cs.IsMinimalCosetRep J c₁) :
    let ω₀ := cs.longestElement
    let csJ := cs.parabolicSystem J
    let ωJ : W := csJ.longestElement
    let c₂ := ω₀ * c₁ * ωJ
    cs.IsMinimalCosetRep J c₂ ∧
      ω₀ * c₁ = c₂ * ωJ ∧
      ω₀ * c₂ = c₁ * ωJ ∧
      cs.length c₁ + cs.length c₂ + csJ.length csJ.longestElement = cs.length ω₀ ∧
      (∀ x ∈ cs.parabolic J, ∃ y ∈ cs.parabolic J, ω₀ * (c₁ * x) = c₂ * y) := by
  intro ω₀ csJ ωJ c₂
  have hlen_c₂ : cs.length c₂ + cs.length c₁ + cs.length ωJ = cs.length ω₀ := by
    have h1 := cs.length_longestElement_mul_add_length (c₁ * ωJ)
    have h2 := cs.length_mul_of_isMinimalCosetRep hc₁ csJ.longestElement.2
    dsimp only [ω₀, ωJ, c₂] at *
    rw [mul_assoc cs.longestElement c₁ (csJ.longestElement : W)]
    omega
  have hmin : cs.IsMinimalCosetRep J c₂ := by
    rw [cs.isMinimalCosetRep_iff]
    intro i hi hdesc
    have hdesJ : csJ.IsRightDescent csJ.longestElement ⟨i, hi⟩ :=
      csJ.isLongest_longestElement.isRightDescent ⟨i, hi⟩
    have hp : (csJ.longestElement * csJ.simple ⟨i, hi⟩ : cs.parabolic J).1 =
        ωJ * cs.simple i := by
      rw [Subgroup.coe_mul, cs.parabolicSystem_simple]
    have hlt_J : cs.length (ωJ * cs.simple i) < cs.length ωJ := by
      have hdesc' := csJ.isRightDescent_iff.mp hdesJ
      rw [cs.parabolicSystem_length J csJ.longestElement,
        cs.parabolicSystem_length J (csJ.longestElement * csJ.simple ⟨i, hi⟩), hp] at hdesc'
      dsimp only [ωJ] at hdesc' ⊢
      omega
    have hmem : ωJ * cs.simple i ∈ cs.parabolic J :=
      Subgroup.mul_mem _ csJ.longestElement.2 (cs.simple_mem_parabolic hi)
    have h1 := cs.length_longestElement_mul_add_length (c₁ * (ωJ * cs.simple i))
    have h2 := cs.length_mul_of_isMinimalCosetRep hc₁ hmem
    have hmul : cs.longestElement * (c₁ * (ωJ * cs.simple i)) = c₂ * cs.simple i := by
      simp only [c₂, ω₀, mul_assoc]
    rw [hmul] at h1
    have hdesc' := cs.isRightDescent_iff.mp hdesc
    dsimp only [ω₀] at hlen_c₂
    omega
  have hωJ_sq : ωJ * ωJ = 1 := by
    have h : (csJ.longestElement * csJ.longestElement : cs.parabolic J).1 = 1 := by
      rw [csJ.longestElement_mul_self, Subgroup.coe_one]
    rwa [Subgroup.coe_mul] at h
  have hω₀_sq : ω₀ * ω₀ = 1 := cs.longestElement_mul_self
  have hswap₁ : ω₀ * c₁ = c₂ * ωJ := by
    simp only [c₂, mul_assoc, hωJ_sq, mul_one]
  have hswap₂ : ω₀ * c₂ = c₁ * ωJ := by
    calc ω₀ * c₂ = (ω₀ * ω₀) * (c₁ * ωJ) := by simp only [c₂, mul_assoc]
      _ = c₁ * ωJ := by rw [hω₀_sq, one_mul]
  have hlen : cs.length c₁ + cs.length c₂ + csJ.length csJ.longestElement = cs.length ω₀ := by
    rw [cs.parabolicSystem_length J csJ.longestElement]
    dsimp only [ωJ] at hlen_c₂
    omega
  refine ⟨hmin, hswap₁, hswap₂, hlen, fun x hx ↦ ⟨ωJ * x,
    Subgroup.mul_mem _ csJ.longestElement.2 hx, ?_⟩⟩
  calc ω₀ * (c₁ * x) = (ω₀ * c₁) * x := by rw [mul_assoc]
    _ = (c₂ * ωJ) * x := by rw [hswap₁]
    _ = c₂ * (ωJ * x) := by rw [mul_assoc]

omit [Fintype B] [LinearOrder B] in
/-- Chain-level specialization of **`(\ref{duality}.4)`**: when `c : Fin k → W` enumerates all
minimal coset representatives of `W_J` with `cs.length (c i) = i`, left multiplication by
`ω₀` matches `c i * W_J` with `c (Fin.rev i) * W_J`, and `ℓ(c i) + ℓ(c (Fin.rev i)) = k - 1`.
-/
theorem duality_step4_cosetChain [Finite W] (J : Set B) {k : ℕ} (c : Fin k → W)
    (hc_rep : ∀ i : Fin k, cs.IsMinimalCosetRep J (c i))
    (hc_surj : ∀ u : W, cs.IsMinimalCosetRep J u → ∃ i : Fin k, c i = u)
    (hc_len : ∀ i : Fin k, cs.length (c i) = i.val) (i : Fin k) :
    let ω₀ := cs.longestElement
    let csJ := cs.parabolicSystem J
    let ωJ : W := csJ.longestElement
    ω₀ * c i * ωJ = c (Fin.rev i) ∧
      cs.length (c i) + cs.length (c (Fin.rev i)) = k - 1 := by
  intro ω₀ csJ ωJ
  have hk_pos : 0 < k := by
    obtain ⟨i₀, _⟩ := hc_surj 1 (cs.isMinimalCosetRep_one J)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  let i₀ : Fin k := ⟨0, hk_pos⟩
  let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
  obtain ⟨h0_min, -, -, h0_len, -⟩ := duality_step4_cosetSwap cs J (hc_rep i₀)
  obtain ⟨j₀, hj₀⟩ := hc_surj (ω₀ * c i₀ * ωJ) h0_min
  obtain ⟨-, -, -, hlast_len, -⟩ := duality_step4_cosetSwap cs J (hc_rep iLast)
  have hlen_diff : cs.length ω₀ = (k - 1) + csJ.length csJ.longestElement := by
    have h0_eq : cs.length (c i₀) = 0 := hc_len i₀
    have hj0_eq : cs.length (ω₀ * c i₀ * ωJ) = j₀.val := by rw [← hj₀, hc_len j₀]
    have hj0_le : j₀.val ≤ k - 1 := Nat.le_pred_of_lt j₀.isLt
    have hlast_eq : cs.length (c iLast) = k - 1 := hc_len iLast
    dsimp only [ω₀, csJ, ωJ] at h0_len hlast_len hj0_eq ⊢
    omega
  obtain ⟨hi_min, -, -, hi_len, -⟩ := duality_step4_cosetSwap cs J (hc_rep i)
  obtain ⟨j, hj⟩ := hc_surj (ω₀ * c i * ωJ) hi_min
  have hj_val : j.val = (Fin.rev i).val := by
    have hcj : cs.length (ω₀ * c i * ωJ) = j.val := by rw [← hj, hc_len j]
    have hci : cs.length (c i) = i.val := hc_len i
    dsimp only [ω₀, csJ, ωJ] at hi_len hcj hlen_diff ⊢
    rw [Fin.val_rev]
    omega
  have hj_eq : j = Fin.rev i := Fin.ext hj_val
  rw [hj_eq] at hj
  refine ⟨hj.symm, ?_⟩
  rw [hc_len i, hc_len (Fin.rev i), Fin.val_rev]
  omega

omit [Fintype B] [LinearOrder B] in
/-- **`(\ref{duality}.5)`** (`main.tex:805-807`): if `w * cs.wordProd p = ω₀`, then
`ω₀ * w = cs.wordProd p.reverse`. -/
theorem duality_step5_longest_mul [Finite W] {w : W} {p : List B}
    (hw : w * cs.wordProd p = cs.longestElement) :
    cs.longestElement * w = cs.wordProd p.reverse := by
  have hmul : w⁻¹ * cs.longestElement = cs.wordProd p := by
    calc w⁻¹ * cs.longestElement = w⁻¹ * (w * cs.wordProd p) := by rw [hw]
      _ = cs.wordProd p := inv_mul_cancel_left w _
  calc cs.longestElement * w = (w⁻¹ * cs.longestElement)⁻¹ := by
        simp [mul_inv_rev, cs.inv_longestElement]
    _ = (cs.wordProd p)⁻¹ := by rw [hmul]
    _ = cs.wordProd p.reverse := (cs.wordProd_reverse p).symm

/-- **General inductive coset-chain duality criterion** (`main.tex:768-835`): if `W_{< max}`
satisfies the duality property and its minimal coset representatives admit a `<_Δ^W`-increasing
enumeration `c : Fin k → W` with `cs.length (c i) = i`, then `cs` satisfies the duality
property. -/
theorem hasDualityProperty_of_cosetChain [Nonempty B] [Fintype W] {k : ℕ}
    [Fintype {j : B | j < Finset.univ.max' Finset.univ_nonempty}]
    [Fintype (cs.parabolic {j : B | j < Finset.univ.max' Finset.univ_nonempty})]
    (c : Fin k → W)
    (hc_rep : ∀ i : Fin k,
      cs.IsMinimalCosetRep {j : B | j < Finset.univ.max' Finset.univ_nonempty} (c i))
    (hc_surj : ∀ u : W,
      cs.IsMinimalCosetRep {j : B | j < Finset.univ.max' Finset.univ_nonempty} u →
        ∃ i : Fin k, c i = u)
    (hc_lt : ∀ ⦃i j : Fin k⦄, i < j → coxDeletionLT cs (c i) (c j))
    (hc_len : ∀ i : Fin k, cs.length (c i) = i.val)
    (ih : HasDualityProperty
      (cs.parabolicSystem {j : B | j < Finset.univ.max' Finset.univ_nonempty})) :
    HasDualityProperty cs := by
  let m : B := Finset.univ.max' Finset.univ_nonempty
  let J : Set B := {j : B | j < m}
  let csJ := cs.parabolicSystem J
  have hc_inj : Function.Injective c := fun a b hab ↦
    Fin.ext (by rw [← hc_len a, ← hc_len b, hab])
  let eC : Fin k ≃ {u : W // cs.IsMinimalCosetRep J u} :=
    Equiv.ofBijective (fun i ↦ ⟨c i, hc_rep i⟩)
      ⟨fun a b hab ↦ hc_inj (congrArg Subtype.val hab),
       fun ⟨u, hu⟩ ↦ let ⟨i, hi⟩ := hc_surj u hu; ⟨i, Subtype.ext hi⟩⟩
  have hcardW : Fintype.card W = k * Fintype.card (cs.parabolic J) := by
    have heqv := eC.prodCongr (Equiv.refl (cs.parabolic J)) |>.trans
      (cs.minimalCosetRepProdParabolicEquiv J)
    simpa [Fintype.card_prod] using Fintype.card_congr heqv.symm
  rw [hasDualityProperty_def]
  intro w
  obtain ⟨⟨u, x⟩, ⟨hu_min, hx_mem, rfl⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul J w
  dsimp only at hu_min hx_mem
  obtain ⟨i, rfl⟩ := hc_surj u hu_min
  let y : cs.parabolic J := ⟨x, hx_mem⟩
  have hswap := (duality_step4_cosetChain cs J c hc_rep hc_surj hc_len i).1
  have hmul_w : cs.longestElement * (c i * x) =
      c (Fin.rev i) * (csJ.longestElement * y : cs.parabolic J).1 := by
    calc cs.longestElement * (c i * x) = (cs.longestElement * c i) * x := by rw [mul_assoc]
      _ = ((cs.longestElement * c i * (csJ.longestElement : W)) *
            (csJ.longestElement : W)) * x := by
          have hsq : (csJ.longestElement * csJ.longestElement : cs.parabolic J).1 = 1 := by
            rw [csJ.longestElement_mul_self, Subgroup.coe_one]
          rw [Subgroup.coe_mul] at hsq
          rw [mul_assoc (cs.longestElement * c i), hsq, mul_one]
      _ = c (Fin.rev i) * (csJ.longestElement * y : cs.parabolic J).1 := by
          rw [hswap, mul_assoc, Subgroup.coe_mul]
  have hL1 := duality_step3_decomp cs c hc_rep hc_surj hc_lt hc_len i hx_mem
  have hL2 := duality_step3_decomp cs c hc_rep hc_surj hc_lt hc_len (Fin.rev i)
    (csJ.longestElement * y).2
  have hX := (hasDualityProperty_def csJ).mp ih y
  rw [algoLabel_parabolicSystem_eq cs y,
    algoLabel_parabolicSystem_eq cs (csJ.longestElement * y)] at hX
  rw [hmul_w, hL1, hL2, hc_len i, hc_len (Fin.rev i), Fin.val_rev, Nat.card_eq_fintype_card,
    hcardW]
  have hi_lt : i.val < k := i.isLt
  have hrev_eq : k - (i.val + 1) = k - 1 - i.val := by omega
  dsimp only [y, J] at hX ⊢
  rw [hrev_eq]
  calc i.val * Fintype.card (cs.parabolic J) + algoLabel cs x +
        ((k - 1 - i.val) * Fintype.card (cs.parabolic J) +
          algoLabel cs (csJ.longestElement * y).1)
      = (i.val + (k - 1 - i.val)) * Fintype.card (cs.parabolic J) +
          (algoLabel cs x + algoLabel cs (csJ.longestElement * y).1) := by ring
    _ = (k - 1) * Fintype.card (cs.parabolic J) + (Fintype.card (cs.parabolic J) + 1) := by
        rw [show i.val + (k - 1 - i.val) = k - 1 by omega, hX]
    _ = k * Fintype.card (cs.parabolic J) + 1 := by
        have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt)
        calc (k - 1) * Fintype.card (cs.parabolic J) + (Fintype.card (cs.parabolic J) + 1)
            = ((k - 1) + 1) * Fintype.card (cs.parabolic J) + 1 := by ring
          _ = k * Fintype.card (cs.parabolic J) + 1 := by rw [Nat.sub_add_cancel hk_pos]

end GeneralDualitySteps

/-! ### Theorem 7.1, Part I: Coxeter groups of type `A_n` -/

section TypeADuality

private def wordA (k : ℕ) : ℕ → List (Fin (k + 1))
  | 0 => []
  | r + 1 => if _ : r ≤ k then ⟨k - r, by omega⟩ :: wordA k r else 0 :: wordA k r

private lemma length_wordA (k r : ℕ) : (wordA k r).length = r := by
  induction r with
  | zero => simp [wordA]
  | succ r ih =>
    rw [wordA]
    split_ifs <;> simp [ih]

private lemma wordA_sublist_succ (k r : ℕ) : (wordA k r).Sublist (wordA k (r + 1)) := by
  rw [wordA]
  split_ifs <;> exact List.sublist_cons_self _ _

private lemma wordA_sublist_of_le {k r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (wordA k r₁).Sublist (wordA k r₂) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step _ ih => exact ih.trans (wordA_sublist_succ k _)

private lemma permCoxeterSystem_wordA_apply (k : ℕ) :
    ∀ (r : ℕ), r ≤ k + 1 → ∀ x : Fin (k + 2),
      ((TauCeti.permCoxeterSystem (k + 2)).wordProd (wordA k r) x).val =
        if x.val < k + 1 - r then x.val
        else if x.val < k + 1 then x.val + 1
        else k + 1 - r := by
  intro r hr
  induction r with
  | zero =>
    intro x
    simp only [wordA, CoxeterSystem.wordProd_nil, Equiv.Perm.one_apply, Nat.sub_zero]
    split_ifs <;> omega
  | succ r ih =>
    intro x
    have hr' : r ≤ k := by omega
    have hword : wordA k (r + 1) = ⟨k - r, by omega⟩ :: wordA k r := by
      simp [wordA, hr']
    rw [hword, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple,
      Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_transposition_apply]
    have ihx := ih (by omega) x
    rw [ihx]
    dsimp only
    split_ifs <;> omega

private lemma length_permCoxeterSystem_wordA (k r : ℕ) (hr : r ≤ k + 1) :
    (TauCeti.permCoxeterSystem (k + 2)).length
      ((TauCeti.permCoxeterSystem (k + 2)).wordProd (wordA k r)) = r := by
  let σ := (TauCeti.permCoxeterSystem (k + 2)).wordProd (wordA k r)
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun a : Fin (k + 2) ↦
    k + 1 - r ≤ a.val ∧ a.val < k + 1
  have himg : S.image (fun a : Fin (k + 2) ↦ (a, Fin.last (k + 1))) =
      Finset.univ.filter fun p : Fin (k + 2) × Fin (k + 2) ↦
        p.1 < p.2 ∧ σ p.2 < σ p.1 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      S]
    constructor
    · rintro ⟨a', ⟨ha1, ha2⟩, rfl, rfl⟩
      refine ⟨Fin.lt_def.mpr ha2, ?_⟩
      change (σ (Fin.last (k + 1))).val < (σ a').val
      rw [permCoxeterSystem_wordA_apply k r hr, permCoxeterSystem_wordA_apply k r hr]
      simp only [Fin.val_last, lt_self_iff_false, ite_false]
      split_ifs <;> omega
    · rintro ⟨hab, hinv⟩
      change (σ b).val < (σ a).val at hinv
      rw [permCoxeterSystem_wordA_apply k r hr, permCoxeterSystem_wordA_apply k r hr] at hinv
      have hb_eq : b = Fin.last (k + 1) := by
        ext
        dsimp only [Fin.val_last]
        split_ifs at hinv <;> omega
      subst hb_eq
      refine ⟨a, ⟨?_, hab⟩, rfl, rfl⟩
      split_ifs at hinv <;> omega
  rw [← himg, Finset.card_image_of_injective _ fun a b h ↦ by simpa using congrArg Prod.fst h]
  let eS : ↥S ≃ Fin r :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a.val - (k + 1 - r), by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        omega⟩
      invFun := fun j ↦ ⟨⟨k + 1 - r + j.val, by omega⟩, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        ext; dsimp only; omega
      right_inv := fun j ↦ by
        ext; dsimp only; omega }
  rw [← Fintype.card_coe, Fintype.card_congr eS, Fintype.card_fin]

private lemma isReduced_permCoxeterSystem_wordA (k r : ℕ) (hr : r ≤ k + 1) :
    (TauCeti.permCoxeterSystem (k + 2)).IsReduced (wordA k r) := by
  rw [CoxeterSystem.IsReduced, length_permCoxeterSystem_wordA k r hr, length_wordA]

private lemma isMinimalCosetRep_permCoxeterSystem_wordA (k r : ℕ) (hr : r ≤ k + 1) :
    (TauCeti.permCoxeterSystem (k + 2)).IsMinimalCosetRep
      {j : Fin (k + 1) | j < Finset.univ.max' Finset.univ_nonempty}
      ((TauCeti.permCoxeterSystem (k + 2)).wordProd (wordA k r)) := by
  rw [(TauCeti.permCoxeterSystem (k + 2)).isMinimalCosetRep_iff]
  intro j hj hdesc
  rw [TauCeti.isRightDescent_permCoxeterSystem_iff] at hdesc
  have hm : (Finset.univ : Finset (Fin (k + 1))).max' Finset.univ_nonempty = Fin.last k :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
  have hj_lt : j.val < k := by
    have hlt : j < Fin.last k := by rwa [← hm]
    exact Fin.lt_def.mp hlt
  change ((TauCeti.permCoxeterSystem (k + 2)).wordProd (wordA k r)
      (TauCeti.BraidGroup.strandSucc j)).val <
    ((TauCeti.permCoxeterSystem (k + 2)).wordProd (wordA k r)
      (TauCeti.BraidGroup.strand j)).val at hdesc
  rw [permCoxeterSystem_wordA_apply k r hr, permCoxeterSystem_wordA_apply k r hr,
    TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc] at hdesc
  split_ifs at hdesc <;> omega

private lemma coxeterMatrix_A_castSucc (k : ℕ) (i j : Fin k) :
    CoxeterMatrix.A k i j = CoxeterMatrix.A (k + 1) i.castSucc j.castSucc := by
  simp [CoxeterMatrix.A, Fin.ext_iff]

/-- **Theorem 7.1 (`\label{duality}`, type `A_n`)** on the canonical symmetric group Coxeter
system `TauCeti.permCoxeterSystem n`. -/
theorem hasDualityProperty_permCoxeterSystem (n : ℕ) :
    HasDualityProperty (TauCeti.permCoxeterSystem n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · exact hasDualityProperty_of_subsingleton _
    · have : Subsingleton (Equiv.Perm (Fin 1)) := inferInstance
      exact hasDualityProperty_of_subsingleton _
    · let cs : CoxeterSystem (CoxeterMatrix.A (k + 1)) (Equiv.Perm (Fin (k + 2))) :=
        TauCeti.permCoxeterSystem (k + 2)
      let m : Fin (k + 1) := Finset.univ.max' Finset.univ_nonempty
      have hm : m = Fin.last k :=
        (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
      let J : Set (Fin (k + 1)) := {j : Fin (k + 1) | j < m}
      let c : Fin (k + 2) → Equiv.Perm (Fin (k + 2)) := fun i ↦ cs.wordProd (wordA k i.val)
      have hc_rep : ∀ i : Fin (k + 2), cs.IsMinimalCosetRep J (c i) := fun i ↦
        isMinimalCosetRep_permCoxeterSystem_wordA k i.val (Nat.lt_succ_iff.mp i.isLt)
      have hc_len : ∀ i : Fin (k + 2), cs.length (c i) = i.val := fun i ↦
        length_permCoxeterSystem_wordA k i.val (Nat.lt_succ_iff.mp i.isLt)
      have hc_lt : ∀ ⦃i j : Fin (k + 2)⦄, i < j → coxDeletionLT cs (c i) (c j) := by
        intro i j hij
        refine coxDeletionLT_of_bruhatLT_ne cs ?_ ?_
        · exact cs.bruhatLE_wordProd_of_sublist
            (isReduced_permCoxeterSystem_wordA k j.val (Nat.lt_succ_iff.mp j.isLt))
            (wordA_sublist_of_le hij.le)
        · intro heq
          have hlen := congrArg cs.length heq
          rw [hc_len i, hc_len j] at hlen
          exact hij.ne (Fin.ext hlen)
      let eB : Fin k ≃o J :=
        { toFun := fun i ↦ ⟨i.castSucc, by
            dsimp only [J]
            rw [hm, Set.mem_ofPred_eq]
            exact Fin.castSucc_lt_last i⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨j.val, by
            dsimp only [J] at hj
            rw [hm, Set.mem_ofPred_eq, Fin.lt_def, Fin.val_last] at hj
            exact hj⟩
          left_inv := fun i ↦ by ext; rfl
          right_inv := fun ⟨j, hj⟩ ↦ by ext; rfl
          map_rel_iff' := by intro a b; rfl }
      let csSub : CoxeterSystem (CoxeterMatrix.A k) (Equiv.Perm (Fin (k + 1))) :=
        TauCeti.permCoxeterSystem (k + 1)
      let csJ := cs.parabolicSystem J
      have hset : Set.range (Fin.castSucc : Fin k → Fin (k + 1)) = J := by
        ext x
        simp only [Set.mem_range, J, hm, Set.mem_ofPred_eq, Fin.lt_def, Fin.val_last]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
      let φ : Equiv.Perm (Fin (k + 1)) →* cs.parabolic J :=
        MonoidHom.codRestrict (csSub.parabolicHom cs fun i j ↦ coxeterMatrix_A_castSucc k i j)
          (cs.parabolic J) fun w ↦ by
          have hrange := csSub.range_parabolicHom (cs' := cs)
            (fun i j ↦ coxeterMatrix_A_castSucc k i j)
          rw [← hset, ← hrange]
          exact Set.mem_range_self w
      have hφ_inj : Function.Injective φ := fun a b hab ↦
        (csSub.parabolicHom_injective (cs' := cs) (fun i j ↦ coxeterMatrix_A_castSucc k i j))
          (congrArg Subtype.val hab)
      have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
        rw [← hset, ← csSub.range_parabolicHom (cs' := cs)
          (fun i j ↦ coxeterMatrix_A_castSucc k i j)] at hy
        obtain ⟨a, ha⟩ := hy
        exact ⟨a, Subtype.ext ha⟩
      let eW : Equiv.Perm (Fin (k + 1)) ≃* cs.parabolic J :=
        MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
      have he : ∀ i : Fin k, eW (csSub.simple i) = csJ.simple (eB i) := fun i ↦ by
        apply Subtype.ext
        change csSub.parabolicHom cs (fun a b ↦ coxeterMatrix_A_castSucc k a b)
            (csSub.simple i) = (csJ.simple (eB i) : Equiv.Perm (Fin (k + 2)))
        rw [csSub.parabolicHom_simple (cs' := cs) (fun a b ↦ coxeterMatrix_A_castSucc k a b),
          cs.parabolicSystem_simple]
        rfl
      let _ : Fintype J := Fintype.ofFinite J
      let _ : Fintype (cs.parabolic J) := Fintype.ofFinite (cs.parabolic J)
      let _ : Fintype {u : Equiv.Perm (Fin (k + 2)) // cs.IsMinimalCosetRep J u} :=
        Fintype.ofFinite _
      have hcardJ : Fintype.card (cs.parabolic J) = Nat.factorial (k + 1) := by
        rw [← Fintype.card_congr eW.toEquiv, Fintype.card_perm, Fintype.card_fin]
      have hcardC : Fintype.card {u : Equiv.Perm (Fin (k + 2)) // cs.IsMinimalCosetRep J u} =
          k + 2 := by
        have hprod := Fintype.card_congr (cs.minimalCosetRepProdParabolicEquiv J)
        rw [Fintype.card_prod, hcardJ, Fintype.card_perm, Fintype.card_fin,
          Nat.factorial_succ] at hprod
        exact Nat.mul_right_cancel (Nat.factorial_pos (k + 1)) hprod
      have hc_inj : Function.Injective (fun i : Fin (k + 2) ↦
          (⟨c i, hc_rep i⟩ : {u // cs.IsMinimalCosetRep J u})) := fun a b hab ↦ by
        have hlen := congrArg (fun x : {u // cs.IsMinimalCosetRep J u} ↦ cs.length x.1) hab
        dsimp only at hlen
        rw [hc_len a, hc_len b] at hlen
        exact Fin.ext hlen
      have hc_bij := (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hc_inj, by rw [Fintype.card_fin, hcardC]⟩
      have hc_surj : ∀ u : Equiv.Perm (Fin (k + 2)), cs.IsMinimalCosetRep J u →
          ∃ i : Fin (k + 2), c i = u := fun u hu ↦ by
        obtain ⟨i, hi⟩ := hc_bij.2 ⟨u, hu⟩
        exact ⟨i, congrArg Subtype.val hi⟩
      have ih_J : HasDualityProperty csJ :=
        (hasDualityProperty_of_coxeterOrderIso csSub csJ eB eW he).mp
          (ih (k + 1) (by omega))
      exact hasDualityProperty_of_cosetChain cs c hc_rep hc_surj hc_lt hc_len ih_J

/-- **Theorem 7.1 (`\label{duality}`, type `A_n`)**: every finite Coxeter system of type `A_n`
satisfies the duality property `L(w) + L(ω₀ * w) = |W| + 1`. -/
theorem hasDualityProperty_typeA (n : ℕ) {W : Type*} [Group W] [Fintype W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) : HasDualityProperty cs := by
  let cs0 := TauCeti.permCoxeterSystem (n + 1)
  let eW := coxeterSystemIso cs0 cs (Equiv.refl (Fin n)) (fun _ _ ↦ rfl)
  have he : ∀ i : Fin n, eW (cs0.simple i) = cs.simple ((OrderIso.refl (Fin n)) i) :=
    fun i ↦ coxeterSystemIso_simple cs0 cs (Equiv.refl (Fin n)) (fun _ _ ↦ rfl) i
  exact (hasDualityProperty_of_coxeterOrderIso cs0 cs (OrderIso.refl (Fin n)) eW he).mp
    (hasDualityProperty_permCoxeterSystem (n + 1))

end TypeADuality

/-! ### Theorem 7.1, Part II: Coxeter groups of type `B_n` -/

section TypeBDuality

private def wordB (k : ℕ) : ℕ → List (Fin (k + 1))
  | 0 => []
  | r + 1 =>
    if _ : r ≤ k then ⟨k - r, by omega⟩ :: wordB k r
    else if _ : r ≤ 2 * k then ⟨r - k, by omega⟩ :: wordB k r
    else 0 :: wordB k r

private lemma length_wordB (k r : ℕ) : (wordB k r).length = r := by
  induction r with
  | zero => simp [wordB]
  | succ r ih =>
    rw [wordB]
    split_ifs <;> simp [ih]

private lemma wordB_sublist_succ (k r : ℕ) : (wordB k r).Sublist (wordB k (r + 1)) := by
  rw [wordB]
  split_ifs <;> exact List.sublist_cons_self _ _

private lemma wordB_sublist_of_le {k r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (wordB k r₁).Sublist (wordB k r₂) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step _ ih => exact ih.trans (wordB_sublist_succ k _)

private lemma signedVal_flipGen_zero_mul {m : ℕ} (w : SignedPerm (m + 1)) (x : Fin (m + 1)) :
    (SignedPerm.flipGen 0 * w).signedVal x =
      if w.signedVal x = 1 then -1 else if w.signedVal x = -1 then 1 else w.signedVal x := by
  rw [SignedPerm.signedVal_mul, SignedPerm.signedVal_flipGen, SignedPerm.signedVal_def w x]
  rcases Nat.eq_zero_or_pos (w.perm x).val with hp | hp
  · have hp0 : w.perm x = 0 := Fin.ext hp
    simp only [hp0, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add]
    by_cases hs : w.sign x = true <;> simp [hs]
  · have hp0 : w.perm x ≠ 0 := fun h ↦ by simp [h] at hp
    simp only [hp0, ↓reduceIte]
    by_cases hs : w.sign x = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
    · split_ifs <;> omega
    · split_ifs <;> omega

private lemma signedVal_swapGen_mul {m : ℕ} (j : Fin m) (w : SignedPerm (m + 1))
    (x : Fin (m + 1)) :
    (SignedPerm.swapGen (n := m + 1) j * w).signedVal x =
      if w.signedVal x = (j.val : ℤ) + 1 then (j.val : ℤ) + 2
      else if w.signedVal x = -((j.val : ℤ) + 1) then -((j.val : ℤ) + 2)
      else if w.signedVal x = (j.val : ℤ) + 2 then (j.val : ℤ) + 1
      else if w.signedVal x = -((j.val : ℤ) + 2) then -((j.val : ℤ) + 1)
      else w.signedVal x := by
  rw [SignedPerm.signedVal_mul, SignedPerm.signedVal_def (SignedPerm.swapGen (n := m + 1) j),
    SignedPerm.swapGen_sign]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [SignedPerm.val_swapGen_perm, SignedPerm.signedVal_def w x]
  by_cases hs : w.sign x = true <;>
    simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] <;>
    split_ifs <;> omega

private lemma signedPermRev_wordB_signedVal (k : ℕ) :
    ∀ (r : ℕ), r ≤ 2 * k + 1 → ∀ x : Fin (k + 1),
      ((SignedPerm.coxeterSystemRev (k + 1)).wordProd (wordB k r)).signedVal x =
        if r ≤ k then
          if x.val < k - r then (x.val : ℤ) + 1
          else if x.val < k then (x.val : ℤ) + 2
          else ((k - r : ℕ) : ℤ) + 1
        else
          let t := r - (k + 1)
          if x.val < t then (x.val : ℤ) + 1
          else if x.val < k then (x.val : ℤ) + 2
          else -((t : ℤ) + 1) := by
  intro r hr
  induction r with
  | zero =>
    intro x
    simp only [wordB, CoxeterSystem.wordProd_nil, SignedPerm.signedVal_one, Nat.zero_le,
      ↓reduceIte, Nat.sub_zero]
    split_ifs <;> omega
  | succ r ih =>
    intro x
    have ihx := ih (by omega) x
    by_cases h1 : r ≤ k
    · have hword : wordB k (r + 1) = ⟨k - r, by omega⟩ :: wordB k r := by
        simp [wordB, h1]
      rw [hword, CoxeterSystem.wordProd_cons, SignedPerm.coxeterSystemRev_simple,
        SignedPerm.coxeterSimpleRev_def]
      by_cases hkr : k - r = 0
      · have hzero : (⟨k - r, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp [hkr]
        rw [hzero, Fin.cases_zero, signedVal_flipGen_zero_mul, ihx]
        simp only [h1, ↓reduceIte, show ¬ r + 1 ≤ k by omega, hkr, Nat.not_lt_zero]
        split_ifs <;> omega
      · let j : Fin k := ⟨k - r - 1, by omega⟩
        have hsucc : (⟨k - r, by omega⟩ : Fin (k + 1)) = j.succ := by
          ext; dsimp only [j, Fin.val_succ]; omega
        rw [hsucc, Fin.cases_succ, signedVal_swapGen_mul, ihx]
        simp only [h1, ↓reduceIte, show r + 1 ≤ k by omega]
        dsimp only [j]
        split_ifs <;> omega
    · have h2 : r ≤ 2 * k := by omega
      have hword : wordB k (r + 1) = ⟨r - k, by omega⟩ :: wordB k r := by
        simp [wordB, h1, h2]
      let j : Fin k := ⟨r - k - 1, by omega⟩
      have hsucc : (⟨r - k, by omega⟩ : Fin (k + 1)) = j.succ := by
        ext; dsimp only [j, Fin.val_succ]; omega
      rw [hword, CoxeterSystem.wordProd_cons, SignedPerm.coxeterSystemRev_simple,
        SignedPerm.coxeterSimpleRev_def, hsucc, Fin.cases_succ, signedVal_swapGen_mul, ihx]
      simp only [h1, ↓reduceIte, show ¬ r + 1 ≤ k by omega]
      dsimp only [j]
      split_ifs <;> omega

private lemma invCount_signedPermRev_wordB (k r : ℕ) (hr : r ≤ 2 * k + 1) :
    ((SignedPerm.coxeterSystemRev (k + 1)).wordProd (wordB k r)).invCount = r := by
  let w := (SignedPerm.coxeterSystemRev (k + 1)).wordProd (wordB k r)
  rw [SignedPerm.invCount_eq_card_inversions_add_sum_natAbs]
  by_cases h1 : r ≤ k
  · have hno_neg : Finset.univ.filter w.IsNegative = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ ha
      rw [w.isNegative_iff_signedVal_lt_zero, signedPermRev_wordB_signedVal k r hr a] at ha
      simp only [h1, ↓reduceIte] at ha
      split_ifs at ha <;> omega
    let S : Finset (Fin (k + 1)) := Finset.univ.filter fun a : Fin (k + 1) ↦
      k - r ≤ a.val ∧ a.val < k
    have himg : S.image (fun a : Fin (k + 1) ↦ (a, Fin.last k)) =
        Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦
          p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1 := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        S]
      constructor
      · rintro ⟨a', ⟨ha1, ha2⟩, rfl, rfl⟩
        refine ⟨Fin.lt_def.mpr ha2, ?_⟩
        rw [signedPermRev_wordB_signedVal k r hr, signedPermRev_wordB_signedVal k r hr]
        simp only [h1, ↓reduceIte, Fin.val_last]
        split_ifs <;> omega
      · rintro ⟨hab, hinv⟩
        rw [signedPermRev_wordB_signedVal k r hr, signedPermRev_wordB_signedVal k r hr] at hinv
        simp only [h1, ↓reduceIte] at hinv
        have hb_eq : b = Fin.last k := by
          ext; dsimp only [Fin.val_last]
          split_ifs at hinv <;> omega
        subst hb_eq
        refine ⟨a, ⟨?_, hab⟩, rfl, rfl⟩
        split_ifs at hinv <;> omega
    rw [hno_neg, Finset.sum_empty, add_zero, ← himg,
      Finset.card_image_of_injective _ fun a b h ↦ by simpa using congrArg Prod.fst h]
    let eS : ↥S ≃ Fin r :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a.val - (k - r), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha; omega⟩
        invFun := fun j ↦ ⟨⟨k - r + j.val, by omega⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          ext; dsimp only; omega
        right_inv := fun j ↦ by ext; dsimp only; omega }
    rw [← Fintype.card_coe, Fintype.card_congr eS, Fintype.card_fin]
  · have hneg : Finset.univ.filter w.IsNegative = {Fin.last k} := by
      ext a
      dsimp only [w]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        SignedPerm.isNegative_iff_signedVal_lt_zero, signedPermRev_wordB_signedVal k r hr a]
      simp only [h1, ↓reduceIte]
      constructor
      · intro ha
        ext; dsimp only [Fin.val_last]
        split_ifs at ha <;> omega
      · rintro rfl
        simp only [Fin.val_last]
        split_ifs <;> omega
    have hinv_set : (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1) =
        (Finset.univ.filter fun a : Fin (k + 1) ↦ a.val < k).image
          (fun a ↦ (a, Fin.last k)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hinv⟩
        rw [signedPermRev_wordB_signedVal k r hr, signedPermRev_wordB_signedVal k r hr] at hinv
        simp only [h1, ↓reduceIte] at hinv
        have hb_eq : b = Fin.last k := by
          ext; dsimp only [Fin.val_last]
          split_ifs at hinv <;> omega
        subst hb_eq
        exact ⟨a, hab, rfl, rfl⟩
      · rintro ⟨a', ha', rfl, rfl⟩
        refine ⟨Fin.lt_def.mpr ha', ?_⟩
        rw [signedPermRev_wordB_signedVal k r hr, signedPermRev_wordB_signedVal k r hr]
        simp only [h1, ↓reduceIte, Fin.val_last]
        split_ifs <;> omega
    have hcard1 : ((Finset.univ.filter fun a : Fin (k + 1) ↦ a.val < k).image
        (fun a ↦ (a, Fin.last k))).card = k := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by simpa using congrArg Prod.fst h]
      have hfilt : (Finset.univ.filter fun a : Fin (k + 1) ↦ a.val < k) =
          Finset.univ.image (Fin.castSucc : Fin k → Fin (k + 1)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ha ↦ ⟨⟨a.val, ha⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hfilt, Finset.card_image_of_injective _ (@Fin.castSucc_injective k),
        Finset.card_univ, Fintype.card_fin]
    have hnat : (w.signedVal (Fin.last k)).natAbs = r - k := by
      rw [signedPermRev_wordB_signedVal k r hr]
      simp only [h1, ↓reduceIte, Fin.val_last]
      split_ifs <;> omega
    rw [hneg, hinv_set, hcard1, Finset.sum_singleton, hnat]
    omega

private lemma isReduced_signedPermRev_wordB (k r : ℕ) (hr : r ≤ 2 * k + 1) :
    (SignedPerm.coxeterSystemRev (k + 1)).IsReduced (wordB k r) := by
  rw [CoxeterSystem.IsReduced, SignedPerm.coxeterSystemRev_length_eq_invCount,
    invCount_signedPermRev_wordB k r hr, length_wordB]

private lemma isMinimalCosetRep_signedPermRev_wordB (k r : ℕ) (hr : r ≤ 2 * k + 1) :
    (SignedPerm.coxeterSystemRev (k + 1)).IsMinimalCosetRep
      {j : Fin (k + 1) | j < Finset.univ.max' Finset.univ_nonempty}
      ((SignedPerm.coxeterSystemRev (k + 1)).wordProd (wordB k r)) := by
  rw [(SignedPerm.coxeterSystemRev (k + 1)).isMinimalCosetRep_iff]
  intro j hj hdesc
  have hm : (Finset.univ : Finset (Fin (k + 1))).max' Finset.univ_nonempty = Fin.last k :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
  have hj_lt : j.val < k := by
    have hlt : j < Fin.last k := by rwa [← hm]
    exact Fin.lt_def.mp hlt
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rw [SignedPerm.isRightDescent_coxeterSystemRev_zero_iff,
      SignedPerm.isNegative_iff_signedVal_lt_zero,
      signedPermRev_wordB_signedVal k r hr 0] at hdesc
    simp only [Fin.val_zero] at hdesc hj_lt
    split_ifs at hdesc <;> omega
  · rw [SignedPerm.isRightDescent_coxeterSystemRev_succ_iff,
      signedPermRev_wordB_signedVal k r hr j'.succ,
      signedPermRev_wordB_signedVal k r hr j'.castSucc] at hdesc
    simp only [Fin.val_succ, Fin.val_castSucc] at hdesc hj_lt
    split_ifs at hdesc <;> omega

private lemma coxeterMatrix_B_rev_castSucc (k : ℕ) (i j : Fin k) :
    ((CoxeterMatrix.B k).reindex Fin.revPerm) i j =
      ((CoxeterMatrix.B (k + 1)).reindex Fin.revPerm) i.castSucc j.castSucc := by
  simp only [CoxeterMatrix.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    CoxeterMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_rev, Fin.val_castSucc]
  split_ifs <;> omega

/-- **Theorem 7.1 (`\label{duality}`, type `B_n`)** on the canonical signed permutation Coxeter
system `SignedPerm.coxeterSystemRev n`. -/
theorem hasDualityProperty_signedPermRev (n : ℕ) :
    HasDualityProperty (SignedPerm.coxeterSystemRev n) := by
  induction n with
  | zero =>
    have : Subsingleton (SignedPerm 0) :=
      ⟨fun a b ↦ SignedPerm.eq_of_forall_signedVal fun i ↦ Fin.elim0 i⟩
    exact hasDualityProperty_of_subsingleton _
  | succ k ih =>
    let cs := SignedPerm.coxeterSystemRev (k + 1)
    let m : Fin (k + 1) := Finset.univ.max' Finset.univ_nonempty
    have hm : m = Fin.last k :=
      (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
    let J : Set (Fin (k + 1)) := {j : Fin (k + 1) | j < m}
    let c : Fin (2 * k + 2) → SignedPerm (k + 1) := fun i ↦ cs.wordProd (wordB k i.val)
    have hc_rep : ∀ i : Fin (2 * k + 2), cs.IsMinimalCosetRep J (c i) := fun i ↦
      isMinimalCosetRep_signedPermRev_wordB k i.val (Nat.lt_succ_iff.mp i.isLt)
    have hc_len : ∀ i : Fin (2 * k + 2), cs.length (c i) = i.val := fun i ↦ by
      rw [SignedPerm.coxeterSystemRev_length_eq_invCount]
      exact invCount_signedPermRev_wordB k i.val (Nat.lt_succ_iff.mp i.isLt)
    have hc_lt : ∀ ⦃i j : Fin (2 * k + 2)⦄, i < j → coxDeletionLT cs (c i) (c j) := by
      intro i j hij
      refine coxDeletionLT_of_bruhatLT_ne cs ?_ ?_
      · exact cs.bruhatLE_wordProd_of_sublist
          (isReduced_signedPermRev_wordB k j.val (Nat.lt_succ_iff.mp j.isLt))
          (wordB_sublist_of_le hij.le)
      · intro heq
        have hlen := congrArg cs.length heq
        rw [hc_len i, hc_len j] at hlen
        exact hij.ne (Fin.ext hlen)
    let eB : Fin k ≃o J :=
      { toFun := fun i ↦ ⟨i.castSucc, by
          dsimp only [J]
          rw [hm, Set.mem_ofPred_eq]
          exact Fin.castSucc_lt_last i⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨j.val, by
          dsimp only [J] at hj
          rw [hm, Set.mem_ofPred_eq, Fin.lt_def, Fin.val_last] at hj
          exact hj⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun ⟨j, hj⟩ ↦ by ext; rfl
        map_rel_iff' := by intro a b; rfl }
    let csSub := SignedPerm.coxeterSystemRev k
    let csJ := cs.parabolicSystem J
    have hset : Set.range (Fin.castSucc : Fin k → Fin (k + 1)) = J := by
      ext x
      simp only [Set.mem_range, J, hm, Set.mem_ofPred_eq, Fin.lt_def, Fin.val_last]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
    let φ : SignedPerm k →* cs.parabolic J :=
      MonoidHom.codRestrict (csSub.parabolicHom cs fun i j ↦ coxeterMatrix_B_rev_castSucc k i j)
        (cs.parabolic J) fun w ↦ by
        have hrange := csSub.range_parabolicHom (cs' := cs)
          (fun i j ↦ coxeterMatrix_B_rev_castSucc k i j)
        rw [← hset, ← hrange]
        exact Set.mem_range_self w
    have hφ_inj : Function.Injective φ := fun a b hab ↦
      (csSub.parabolicHom_injective (cs' := cs) (fun i j ↦ coxeterMatrix_B_rev_castSucc k i j))
        (congrArg Subtype.val hab)
    have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
      rw [← hset, ← csSub.range_parabolicHom (cs' := cs)
        (fun i j ↦ coxeterMatrix_B_rev_castSucc k i j)] at hy
      obtain ⟨a, ha⟩ := hy
      exact ⟨a, Subtype.ext ha⟩
    let eW : SignedPerm k ≃* cs.parabolic J :=
      MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    have he : ∀ i : Fin k, eW (csSub.simple i) = csJ.simple (eB i) := fun i ↦ by
      apply Subtype.ext
      change csSub.parabolicHom cs (fun a b ↦ coxeterMatrix_B_rev_castSucc k a b)
          (csSub.simple i) = (csJ.simple (eB i) : SignedPerm (k + 1))
      rw [csSub.parabolicHom_simple (cs' := cs) (fun a b ↦ coxeterMatrix_B_rev_castSucc k a b),
        cs.parabolicSystem_simple]
      rfl
    let _ : Fintype J := Fintype.ofFinite J
    let _ : Fintype (cs.parabolic J) := Fintype.ofFinite (cs.parabolic J)
    let _ : Fintype {u : SignedPerm (k + 1) // cs.IsMinimalCosetRep J u} := Fintype.ofFinite _
    have hcardJ : Fintype.card (cs.parabolic J) = 2 ^ k * k.factorial := by
      rw [← Fintype.card_congr eW.toEquiv, SignedPerm.card_eq]
    have hcardC : Fintype.card {u : SignedPerm (k + 1) // cs.IsMinimalCosetRep J u} =
        2 * k + 2 := by
      have hprod := Fintype.card_congr (cs.minimalCosetRepProdParabolicEquiv J)
      rw [Fintype.card_prod, hcardJ, SignedPerm.card_eq, pow_succ', Nat.factorial_succ] at hprod
      have hpos : 0 < 2 ^ k * k.factorial := Nat.mul_pos (by positivity) (Nat.factorial_pos k)
      have hprod' : Fintype.card {u : SignedPerm (k + 1) // cs.IsMinimalCosetRep J u} *
          (2 ^ k * k.factorial) = (2 * k + 2) * (2 ^ k * k.factorial) := by
        calc _ = 2 * 2 ^ k * ((k + 1) * k.factorial) := hprod
          _ = (2 * (k + 1)) * (2 ^ k * k.factorial) := by ring
          _ = (2 * k + 2) * (2 ^ k * k.factorial) := by ring
      exact Nat.mul_right_cancel hpos hprod'
    have hc_inj : Function.Injective (fun i : Fin (2 * k + 2) ↦
        (⟨c i, hc_rep i⟩ : {u // cs.IsMinimalCosetRep J u})) := fun a b hab ↦ by
      have hlen := congrArg (fun x : {u // cs.IsMinimalCosetRep J u} ↦ cs.length x.1) hab
      dsimp only at hlen
      rw [hc_len a, hc_len b] at hlen
      exact Fin.ext hlen
    have hc_bij := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hc_inj, by rw [Fintype.card_fin, hcardC]⟩
    have hc_surj : ∀ u : SignedPerm (k + 1), cs.IsMinimalCosetRep J u →
        ∃ i : Fin (2 * k + 2), c i = u := fun u hu ↦ by
      obtain ⟨i, hi⟩ := hc_bij.2 ⟨u, hu⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    have ih_J : HasDualityProperty csJ :=
      (hasDualityProperty_of_coxeterOrderIso csSub csJ eB eW he).mp ih
    exact hasDualityProperty_of_cosetChain cs c hc_rep hc_surj hc_lt hc_len ih_J

/-- **Theorem 7.1 (`\label{duality}`, type `B_n`)**: every finite Coxeter system of type `B_n`
with the paper's `s₁ =⁴ s₂ — s₃ — ⋯ — s_n` ordering (`(CoxeterMatrix.B n).reindex Fin.revPerm`)
satisfies the duality property `L(w) + L(ω₀ * w) = |W| + 1`. -/
theorem hasDualityProperty_typeB (n : ℕ) {W : Type*} [Group W] [Fintype W]
    (cs : CoxeterSystem ((CoxeterMatrix.B n).reindex Fin.revPerm) W) :
    HasDualityProperty cs := by
  let cs0 := SignedPerm.coxeterSystemRev n
  let eW := coxeterSystemIso cs0 cs (Equiv.refl (Fin n)) (fun _ _ ↦ rfl)
  have he : ∀ i : Fin n, eW (cs0.simple i) = cs.simple ((OrderIso.refl (Fin n)) i) :=
    fun i ↦ coxeterSystemIso_simple cs0 cs (Equiv.refl (Fin n)) (fun _ _ ↦ rfl) i
  exact (hasDualityProperty_of_coxeterOrderIso cs0 cs (OrderIso.refl (Fin n)) eW he).mp
    (hasDualityProperty_signedPermRev n)

/-- Equivalent form of Theorem 7.1 (`type B_n`) on Mathlib's `CoxeterMatrix.B n` with
`OrderDual (Fin n)` ordering (so the double-bond node `n - 1` is least). -/
theorem hasDualityProperty_typeB_orderDual (n : ℕ) {W : Type*} [Group W] [Fintype W]
    (cs : CoxeterSystem (CoxeterMatrix.B n) W) :
    @HasDualityProperty (Fin n)ᵒᵈ W _ (CoxeterMatrix.B n) cs _ _ _ := by
  let eB : Fin n ≃o (Fin n)ᵒᵈ :=
    { toFun := fun i ↦ OrderDual.toDual i.rev
      invFun := fun i ↦ (OrderDual.ofDual i).rev
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp
      map_rel_iff' := by
        intro a b
        change (OrderDual.toDual a.rev ≤ OrderDual.toDual b.rev) ↔ a ≤ b
        rw [OrderDual.toDual_le_toDual]
        exact Fin.rev_le_rev }
  let csRev : CoxeterSystem ((CoxeterMatrix.B n).reindex Fin.revPerm) W :=
    cs.reindex Fin.revPerm
  let eW : W ≃* W := MulEquiv.refl W
  have he : ∀ i : Fin n, eW (csRev.simple i) = cs.simple (eB i) := fun i ↦ by
    change cs.simple (Fin.revPerm.symm i) = cs.simple (OrderDual.toDual i.rev)
    rfl
  exact (@hasDualityProperty_of_coxeterOrderIso (Fin n) (Fin n)ᵒᵈ W W _ _ _ _
    csRev cs _ _ _ _ _ _ eB eW he).mp (hasDualityProperty_typeB n csRev)

end TypeBDuality

end Papers.arxiv_2407_07881
