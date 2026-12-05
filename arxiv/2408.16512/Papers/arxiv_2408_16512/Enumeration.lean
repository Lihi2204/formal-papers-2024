module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Brinkmann, "Generating Maps on
   Oriented Surfaces Using the Homomorphism Principle", arXiv:2408.16512,
   https://arxiv.org/abs/2408.16512, DOI: https://doi.org/10.1007/s00454-025-00734-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarCycles
public import Papers.arxiv_2408_16512.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarWhitney

/-!
# Enumeration Bounds, Regular Specializations, and Parity Obstructions for Oriented Maps

This module formalizes the enumerative formulas, regular-graph specializations, planar uniqueness
consequences, surface triangulation edge identities, and Euler-characteristic parity obstructions
for combinatorial maps on oriented surfaces (`arXiv:2408.16512`): vertex-fiber decomposition into
single-cycle permutations, labeled and mirror-unoriented embedding counts, $4$-regular map counts
and realized-genus bounds, $3$-connected genus-$0$ uniqueness, general orientable edge-genus and
torus triangulation identities, and one-face parity congruences for cubic and quartic maps, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16512.IsSingleCyclePerm`,
  `Papers.arxiv_2408_16512.natCard_isSingleCyclePerm`,
  `Papers.arxiv_2408_16512.rotationSchemeFiberEquiv`,
  `Papers.arxiv_2408_16512.degree_pos_of_connected`,
  `Papers.arxiv_2408_16512.natCard_rotationScheme`: single-cycle permutations on vertex dart
  fibers and exact count of labeled rotation systems.
* `Papers.arxiv_2408_16512.RotationScheme.rev_eq_self_iff_forall_degree_le_two`,
  `Papers.arxiv_2408_16512.RotationScheme.rev_ne_self_iff_exists_three_le_degree`,
  `Papers.arxiv_2408_16512.three_le_maxDegree_iff`,
  `Papers.arxiv_2408_16512.two_mul_natCard_unorientedRotationScheme`,
  `Papers.arxiv_2408_16512.two_mul_natCard_unorientedRotationScheme_of_maxDegree`,
  `Papers.arxiv_2408_16512.natCard_unorientedRotationScheme_eq_div`,
  `Papers.arxiv_2408_16512.ratCast_natCard_unorientedRotationScheme`,
  `Papers.arxiv_2408_16512.ratCast_natCard_unorientedRotationScheme_of_maxDegree`: mirror
  fixed-point characterization, `SimpleGraph.maxDegree` bridge, and exact count of
  mirror-unoriented embeddings.
* `Papers.arxiv_2408_16512.five_le_card_of_isRegularOfDegree_four`,
  `Papers.arxiv_2408_16512.natCard_unorientedRotationScheme_of_four_regular`,
  `Papers.arxiv_2408_16512.natCard_mapIsoClass_of_four_regular_subsingleton_aut`,
  `Papers.arxiv_2408_16512.RotationScheme.faceCount_pos_of_connected`,
  `Papers.arxiv_2408_16512.RotationScheme.two_mul_genus_le_of_four_regular`,
  `Papers.arxiv_2408_16512.ncard_range_genus_le_of_four_regular`,
  `Papers.arxiv_2408_16512.ratCast_ncard_range_genus_le_of_four_regular`,
  `Papers.arxiv_2408_16512.subsingleton_planar_mapIsoClass_of_threeConnected`,
  `Papers.arxiv_2408_16512.ncard_planar_mapIsoClass_le_one_of_threeConnected`,
  `Papers.arxiv_2408_16512.ncard_planar_unorientedRotationScheme_le_one_of_threeConnected`:
  $4$-regular counts, realized-genus bounds, and $3$-connected genus-$0$ map uniqueness.
* `Papers.arxiv_2408_16512.RotationScheme.three_le_faceLen_of_connected`,
  `Papers.arxiv_2408_16512.RotationScheme.three_mul_faceCount_le_two_mul_card_edgeSet`,
  `Papers.arxiv_2408_16512.RotationScheme.card_edgeSet_le_three_mul_card_sub_six_add_six_genus`,
  `Papers.arxiv_2408_16512.IsPlanarMap.card_edgeSet_le_three_mul_card_sub_six`,
  `Papers.arxiv_2408_16512.RotationScheme.card_edgeSet_eq_three_mul_card_of_torus_triangulation`:
  orientable edge-genus bounds and torus triangulation edge counts.
* `Papers.arxiv_2408_16512.RotationScheme.even_eulerChar_of_connected`,
  `Papers.arxiv_2408_16512.RotationScheme.even_faceCount_iff`,
  `Papers.arxiv_2408_16512.RotationScheme.even_faceCount_iff_even_faceCount`,
  `Papers.arxiv_2408_16512.RotationScheme.faceCount_ne_one_of_cubic_eight`,
  `Papers.arxiv_2408_16512.card_mod_four_eq_two_of_cubic_faceCount_one`,
  `Papers.arxiv_2408_16512.odd_card_of_quartic_faceCount_one`: Euler-characteristic parity and
  one-face map obstructions.

## Source correspondence

* Section 1 (Introduction: $\frac{1}{2} \prod_{i=1}^n (\deg(i)-1)!$ unoriented embeddings when
  maximum degree is at least $3$; $3 \cdot 6^{n-1}$ non-isomorphic maps on a $4$-regular graph with
  trivial symmetry in at most $(n+3)/2$ genera; at most one in genus $0$ when $3$-connected):
  `natCard_rotationScheme`, `three_le_maxDegree_iff`,
  `two_mul_natCard_unorientedRotationScheme`,
  `two_mul_natCard_unorientedRotationScheme_of_maxDegree`,
  `natCard_unorientedRotationScheme_eq_div`, `ratCast_natCard_unorientedRotationScheme`,
  `ratCast_natCard_unorientedRotationScheme_of_maxDegree`,
  `natCard_unorientedRotationScheme_of_four_regular`,
  `natCard_mapIsoClass_of_four_regular_subsingleton_aut`,
  `ncard_range_genus_le_of_four_regular`, `ratCast_ncard_range_genus_le_of_four_regular`,
  `ncard_planar_mapIsoClass_le_one_of_threeConnected`,
  `ncard_planar_unorientedRotationScheme_le_one_of_threeConnected`.
* Section 4 (Results and `\label{tab:1face}`: even Euler characteristic of orientable maps, fixed
  parity of $|F|$ for given $|V|$ and $|E|$, nonexistence of $8$-vertex cubic orientable maps with
  one face, and vertex-count congruences for cubic and quartic $1$-face maps):
  `RotationScheme.even_eulerChar_of_connected`, `RotationScheme.even_faceCount_iff`,
  `RotationScheme.even_faceCount_iff_even_faceCount`,
  `RotationScheme.faceCount_ne_one_of_cubic_eight`,
  `card_mod_four_eq_two_of_cubic_faceCount_one`, `odd_card_of_quartic_faceCount_one`.
* Section 7 (Conclusions: edge count $|E| = 3|V|$ for triangulations of the torus):
  `RotationScheme.three_le_faceLen_of_connected`,
  `RotationScheme.card_edgeSet_le_three_mul_card_sub_six_add_six_genus`,
  `RotationScheme.card_edgeSet_eq_three_mul_card_of_torus_triangulation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_16512

open SimpleGraph
open scoped Iso

/-! ### 1. Transitive Cyclic Permutations and Vertex-Fiber Decomposition -/

section SingleCycleAndFiber

/-- A permutation `σ` of `α` is a *single-cycle* (transitive) permutation if every two elements of
`α` lie in the same cycle of `σ`. -/
def IsSingleCyclePerm {α : Type*} (σ : Equiv.Perm α) : Prop :=
  ∀ x y : α, σ.SameCycle x y

lemma isSingleCyclePerm_def {α : Type*} (σ : Equiv.Perm α) :
    IsSingleCyclePerm σ ↔ ∀ x y : α, σ.SameCycle x y := Iff.rfl

@[simp, grind =] lemma isSingleCyclePerm_permCongr {α β : Type*} (e : α ≃ β)
    {σ : Equiv.Perm α} : IsSingleCyclePerm (e.permCongr σ) ↔ IsSingleCyclePerm σ := by
  constructor
  · intro h x y
    obtain ⟨k, hk⟩ := h (e x) (e y)
    refine ⟨k, ?_⟩
    have hpow : (e.permCongr σ) ^ k = e.permCongr (σ ^ k) :=
      (map_zpow (Equiv.permCongrHom e) σ k).symm
    rw [hpow, Equiv.permCongr_apply, e.symm_apply_apply] at hk
    exact e.injective hk
  · intro h x y
    obtain ⟨k, hk⟩ := h (e.symm x) (e.symm y)
    refine ⟨k, ?_⟩
    have hpow : (e.permCongr σ) ^ k = e.permCongr (σ ^ k) :=
      (map_zpow (Equiv.permCongrHom e) σ k).symm
    rw [hpow, Equiv.permCongr_apply, hk, e.apply_symm_apply]

@[simp, grind =] lemma isSingleCyclePerm_inv {α : Type*} {σ : Equiv.Perm α} :
    IsSingleCyclePerm σ⁻¹ ↔ IsSingleCyclePerm σ :=
  ⟨fun h x y ↦ Equiv.Perm.sameCycle_inv.mp (h x y),
    fun h x y ↦ Equiv.Perm.sameCycle_inv.mpr (h x y)⟩

/-- If a positive iterate `L < n + 1` of a single-cycle permutation on `Fin (n + 1)` fixes `0`,
we obtain a contradiction with surjectivity onto `Fin (n + 1)`. -/
private lemma false_of_pow_zero_eq_zero_lt {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : IsSingleCyclePerm σ) {L : ℕ} (hL0 : 0 < L) (hLt : L < n + 1)
    (hfix : (σ ^ L) 0 = 0) : False := by
  have hmul : ∀ q : ℕ, (σ ^ (q * L)) 0 = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix, ih]
  have hmod : ∀ m : ℕ, (σ ^ m) 0 = (σ ^ (m % L)) 0 := by
    intro m
    have hdiv : m % L + (m / L) * L = m := by
      rw [mul_comm, add_comm, Nat.div_add_mod]
    have hm : (σ ^ m) 0 = (σ ^ (m % L + (m / L) * L)) 0 := by rw [hdiv]
    rw [hm, pow_add, Equiv.Perm.mul_apply, hmul]
  let f : Fin L → Fin (n + 1) := fun k ↦ (σ ^ (k : ℕ)) 0
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨m, hm⟩ := (hσ 0 y).exists_nat_pow_eq
    exact ⟨⟨m % L, Nat.mod_lt m hL0⟩, (hmod m).symm.trans hm⟩
  have hle : Fintype.card (Fin (n + 1)) ≤ Fintype.card (Fin L) :=
    Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fin] at hle
  omega

/-- Equivalence between permutations of `Fin (n + 1)` fixing `0` and permutations of `Fin n`. -/
private def permFixZeroEquiv (n : ℕ) :
    {τ : Equiv.Perm (Fin (n + 1)) // τ 0 = 0} ≃ Equiv.Perm (Fin n) where
  toFun := fun ⟨τ, hτ⟩ ↦
    { toFun := fun i ↦
        (τ i.succ).pred fun h ↦ Fin.succ_ne_zero i (τ.injective (h.trans hτ.symm))
      invFun := fun i ↦
        (τ.symm i.succ).pred fun h ↦
          Fin.succ_ne_zero i (τ.symm.injective (h.trans (τ.symm_apply_eq.mpr hτ.symm).symm))
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp }
  invFun π :=
    ⟨{ toFun := Fin.cases 0 fun i ↦ (π i).succ
       invFun := Fin.cases 0 fun i ↦ (π.symm i).succ
       left_inv := fun x ↦ Fin.cases rfl (fun i ↦ by simp) x
       right_inv := fun x ↦ Fin.cases rfl (fun i ↦ by simp) x },
     rfl⟩
  left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦
    Fin.cases hτ.symm (fun i ↦ by simp) x
  right_inv π := Equiv.ext fun i ↦ by simp

/-- The number of single-cycle (transitive) permutations of `Fin n` is `(n - 1)!` (with `(0 - 1)! =
0! = 1` for the unique empty permutation when `n = 0`). -/
theorem natCard_isSingleCyclePerm (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // IsSingleCyclePerm σ} = (n - 1).factorial := by
  cases n with
  | zero =>
    have huniq : Unique {σ : Equiv.Perm (Fin 0) // IsSingleCyclePerm σ} :=
      { default := ⟨1, fun x ↦ Fin.elim0 x⟩
        uniq := fun ⟨σ, _⟩ ↦ Subtype.ext (Subsingleton.elim σ 1) }
    rw [Nat.card_unique]
    rfl
  | succ n =>
    let c : Equiv.Perm (Fin (n + 1)) := Equiv.addRight (1 : Fin (n + 1))
    have hc_add_val : ∀ x : Fin (n + 1), (c x).val = (x.val + 1) % (n + 1) := by
      intro x
      change (x + 1).val = (x.val + 1) % (n + 1)
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    have hc_pow : ∀ k : ℕ, k < n + 1 → ((c ^ k) 0).val = k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [pow_succ', Equiv.Perm.mul_apply, hc_add_val, ih (Nat.lt_of_succ_lt hk),
          Nat.mod_eq_of_lt hk]
    have hc_sc : IsSingleCyclePerm c := by
      intro x y
      have hx : c.SameCycle 0 x :=
        ⟨(x.val : ℤ), by rw [zpow_natCast]; exact Fin.ext (hc_pow x.val x.isLt)⟩
      have hy : c.SameCycle 0 y :=
        ⟨(y.val : ℤ), by rw [zpow_natCast]; exact Fin.ext (hc_pow y.val y.isLt)⟩
      exact hx.symm.trans hy
    let Φ : {τ : Equiv.Perm (Fin (n + 1)) // τ 0 = 0} →
        {σ : Equiv.Perm (Fin (n + 1)) // IsSingleCyclePerm σ} :=
      fun ⟨τ, _⟩ ↦ ⟨τ.permCongr c, (isSingleCyclePerm_permCongr τ).mpr hc_sc⟩
    have hΦ_pow : ∀ (τ : {τ : Equiv.Perm (Fin (n + 1)) // τ 0 = 0}) (x : Fin (n + 1)),
        (((Φ τ).1 ^ x.val) 0) = τ.1 x := by
      rintro ⟨τ, hτ0⟩ x
      have hpow : (τ.permCongr c) ^ x.val = τ.permCongr (c ^ x.val) :=
        (map_pow (Equiv.permCongrHom τ) c x.val).symm
      have hsymm0 : τ.symm 0 = 0 := τ.symm_apply_eq.mpr hτ0.symm
      have hcx : (c ^ x.val) 0 = x := Fin.ext (hc_pow x.val x.isLt)
      change ((τ.permCongr c) ^ x.val) 0 = τ x
      rw [hpow, Equiv.permCongr_apply, hsymm0, hcx]
    have hbij : Function.Bijective Φ := by
      refine ⟨?_, ?_⟩
      · intro τ₁ τ₂ hEq
        apply Subtype.ext; apply Equiv.ext; intro x
        rw [← hΦ_pow τ₁ x, ← hΦ_pow τ₂ x, hEq]
      · rintro ⟨σ, hσ⟩
        let g : Fin (n + 1) → Fin (n + 1) := fun x ↦ (σ ^ x.val) 0
        have hinj : Function.Injective g := by
          intro x y hxy
          wlog hle : x.val ≤ y.val generalizing x y
          · exact (this hxy.symm (by omega)).symm
          by_contra hne
          have hlt : x.val < y.val := Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
          have hfix : (σ ^ (y.val - x.val)) 0 = 0 := by
            apply (σ ^ x.val).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
            exact hxy.symm
          exact false_of_pow_zero_eq_zero_lt hσ (by omega) (by omega) hfix
        have hbij_g : Function.Bijective g := Finite.injective_iff_bijective.mp hinj
        let τ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective g hbij_g
        have hτ0 : τ 0 = 0 := by simp [τ, g]
        have hper : (σ ^ (n + 1)) 0 = 0 := by
          obtain ⟨k, hk⟩ := hbij_g.2 ((σ ^ (n + 1)) 0)
          dsimp only [g] at hk
          by_cases hk0 : k.val = 0
          · rw [← hk, hk0]; simp
          · exfalso
            have hfix : (σ ^ (n + 1 - k.val)) 0 = 0 := by
              apply (σ ^ k.val).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le k.isLt.le, hk]
            exact false_of_pow_zero_eq_zero_lt hσ (by omega) (by omega) hfix
        refine ⟨⟨τ, hτ0⟩, Subtype.ext <| Equiv.ext fun z ↦ ?_⟩
        rw [Equiv.permCongr_apply]
        obtain ⟨x, rfl⟩ : ∃ x, τ x = z := hbij_g.2 z
        rw [τ.symm_apply_apply]
        change (σ ^ (c x).val) 0 = σ ((σ ^ x.val) 0)
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hc_add_val]
        by_cases hlast : x.val + 1 < n + 1
        · rw [Nat.mod_eq_of_lt hlast]
        · have hx : x.val + 1 = n + 1 := by omega
          rw [hx, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, hper]
    have hcard1 := Nat.card_congr (Equiv.ofBijective Φ hbij).symm
    have hcard2 := Nat.card_congr (permFixZeroEquiv n)
    rw [hcard1, hcard2, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl

section FiberDecomp

variable {V : Type*}

private lemma perm_zpow_subtype_val {α : Type*} {p : α → Prop}
    (r : Equiv.Perm α) (σ : Equiv.Perm {x : α // p x})
    (hfwd : ∀ y : {x : α // p x}, (σ y).1 = r y.1)
    (k : ℤ) (x : {x : α // p x}) : ((σ ^ k) x).1 = (r ^ k) x.1 := by
  have hbwd : ∀ y : {x : α // p x}, (σ⁻¹ y).1 = r⁻¹ y.1 := fun y ↦
    r.injective <| by
      rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, r.apply_symm_apply, ← hfwd, σ.apply_symm_apply]
  have hnat : ∀ (r' : Equiv.Perm α) (σ' : Equiv.Perm {x : α // p x}),
      (∀ y, (σ' y).1 = r' y.1) → ∀ (n : ℕ) (y : {x : α // p x}), ((σ' ^ n) y).1 = (r' ^ n) y.1 := by
    intro r' σ' h n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro y; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        h, ih y]
  cases k with
  | ofNat n => exact hnat r σ hfwd n x
  | negSucc n => simpa only [zpow_negSucc, inv_pow] using hnat r⁻¹ σ⁻¹ hbwd (n + 1) x

private lemma rotOfFibers_left_inv {G : SimpleGraph V}
    (f : ∀ v : V, {σ : Equiv.Perm {d : G.Dart // d.fst = v} // IsSingleCyclePerm σ})
    (d : G.Dart) :
    ((f ((f d.fst).1 ⟨d, rfl⟩).1.fst).1.symm ⟨((f d.fst).1 ⟨d, rfl⟩).1, rfl⟩).1 = d := by
  have haux : ∀ (v : V) (x : {e : G.Dart // e.fst = v}),
      ((f x.1.fst).1.symm ⟨x.1, rfl⟩).1 = ((f v).1.symm x).1 := by
    rintro v ⟨e, rfl⟩; rfl
  rw [haux d.fst ((f d.fst).1 ⟨d, rfl⟩), Equiv.symm_apply_apply]

private lemma rotOfFibers_right_inv {G : SimpleGraph V}
    (f : ∀ v : V, {σ : Equiv.Perm {d : G.Dart // d.fst = v} // IsSingleCyclePerm σ})
    (d : G.Dart) :
    ((f ((f d.fst).1.symm ⟨d, rfl⟩).1.fst).1 ⟨((f d.fst).1.symm ⟨d, rfl⟩).1, rfl⟩).1 = d := by
  have haux : ∀ (v : V) (x : {e : G.Dart // e.fst = v}),
      ((f x.1.fst).1 ⟨x.1, rfl⟩).1 = ((f v).1 x).1 := by
    rintro v ⟨e, rfl⟩; rfl
  rw [haux d.fst ((f d.fst).1.symm ⟨d, rfl⟩), Equiv.apply_symm_apply]

private lemma rotOfFibers_apply_eq {G : SimpleGraph V}
    (f : ∀ v : V, {σ : Equiv.Perm {d : G.Dart // d.fst = v} // IsSingleCyclePerm σ})
    (v : V) (y : {d : G.Dart // d.fst = v}) :
    ((f v).1 y).1 = ((f y.1.fst).1 ⟨y.1, rfl⟩).1 := by
  rcases y with ⟨_, rfl⟩; rfl

/-- Canonical equivalence decomposing a rotation system on `G` into an independent choice of
single-cycle permutation on the outgoing darts at each vertex `v : V`. -/
def rotationSchemeFiberEquiv (G : SimpleGraph V) :
    G.RotationScheme ≃
      ∀ v : V, {σ : Equiv.Perm {d : G.Dart // d.fst = v} // IsSingleCyclePerm σ} where
  toFun R v :=
    ⟨{ toFun := fun x ↦ ⟨R.rot x.1, (R.fst_rot x.1).trans x.2⟩
       invFun := fun x ↦ ⟨R.rot.symm x.1, (R.fst_rot_symm x.1).trans x.2⟩
       left_inv := fun x ↦ Subtype.ext (R.rot.symm_apply_apply x.1)
       right_inv := fun x ↦ Subtype.ext (R.rot.apply_symm_apply x.1) },
     fun x y ↦ by
       obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq (x.2.trans y.2.symm)
       exact ⟨k, Subtype.ext ((perm_zpow_subtype_val R.rot _ (fun _ ↦ rfl) k x).trans hk)⟩⟩
  invFun f :=
    { rot :=
        { toFun := fun d ↦ ((f d.fst).1 ⟨d, rfl⟩).1
          invFun := fun d ↦ ((f d.fst).1.symm ⟨d, rfl⟩).1
          left_inv := fun d ↦ by exact rotOfFibers_left_inv f d
          right_inv := fun d ↦ by exact rotOfFibers_right_inv f d }
      fst_rot := fun d ↦ ((f d.fst).1 ⟨d, rfl⟩).2
      sameCycle_of_fst_eq := fun {d₁ d₂} h ↦ by
        obtain ⟨k, hk⟩ := (f d₁.fst).2 ⟨d₁, rfl⟩ ⟨d₂, h.symm⟩
        have hz := perm_zpow_subtype_val
          ({ toFun := fun d : G.Dart ↦ ((f d.fst).1 ⟨d, rfl⟩).1
             invFun := fun d ↦ ((f d.fst).1.symm ⟨d, rfl⟩).1
             left_inv := rotOfFibers_left_inv f
             right_inv := rotOfFibers_right_inv f })
          (f d₁.fst).1 (rotOfFibers_apply_eq f d₁.fst) k ⟨d₁, rfl⟩
        exact ⟨k, hz.symm.trans (congrArg Subtype.val hk)⟩ }
  left_inv R := SimpleGraph.RotationScheme.ext <| Equiv.ext fun _ ↦ rfl
  right_inv f := funext fun v ↦ Subtype.ext <| Equiv.ext fun ⟨_, hd⟩ ↦ Subtype.ext <| by
    subst hd; rfl

lemma rotationSchemeFiberEquiv_def (G : SimpleGraph V) (R : G.RotationScheme) (v : V) :
    (rotationSchemeFiberEquiv G R v).1 =
      { toFun := fun x ↦ ⟨R.rot x.1, (R.fst_rot x.1).trans x.2⟩
        invFun := fun x ↦ ⟨R.rot.symm x.1, (R.fst_rot_symm x.1).trans x.2⟩
        left_inv := fun x ↦ Subtype.ext (R.rot.symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext (R.rot.apply_symm_apply x.1) } := rfl

@[simp, grind =] lemma rotationSchemeFiberEquiv_apply_val (G : SimpleGraph V)
    (R : G.RotationScheme) (v : V) (x : {d : G.Dart // d.fst = v}) :
    ((rotationSchemeFiberEquiv G R v).1 x).1 = R.rot x.1 := rfl

@[simp, grind =] lemma rotationSchemeFiberEquiv_apply_symm_val (G : SimpleGraph V)
    (R : G.RotationScheme) (v : V) (x : {d : G.Dart // d.fst = v}) :
    ((rotationSchemeFiberEquiv G R v).1.symm x).1 = R.rot.symm x.1 := rfl

@[simp, grind =] lemma rotationSchemeFiberEquiv_symm_rot_apply (G : SimpleGraph V)
    (f : ∀ v : V, {σ : Equiv.Perm {d : G.Dart // d.fst = v} // IsSingleCyclePerm σ})
    (d : G.Dart) :
    ((rotationSchemeFiberEquiv G).symm f).rot d = ((f d.fst).1 ⟨d, rfl⟩).1 := rfl

/-- On a finite vertex type, the type of rotation systems on `G` is finite. -/
scoped instance instFiniteRotationScheme [Finite V] {G : SimpleGraph V} :
    Finite G.RotationScheme := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  exact Finite.of_equiv _ (rotationSchemeFiberEquiv G).symm

/-- On a finite vertex type, the type of mirror-unoriented rotation systems on `G` is finite. -/
theorem finite_unorientedRotationScheme [Finite V] (G : SimpleGraph V) :
    Finite (UnorientedRotationScheme G) := inferInstance

/-- On a finite vertex type, the type of map-isomorphism classes on `G` is finite. -/
theorem finite_mapIsoClass [Finite V] (G : SimpleGraph V) : Finite (MapIsoClass G) :=
  inferInstance

/-- Equivalence between outgoing darts at `v` and neighbors of `v` in `G`. -/
private def dartFstFiberEquiv (G : SimpleGraph V) (v : V) :
    {d : G.Dart // d.fst = v} ≃ G.neighborSet v where
  toFun := fun ⟨d, hd⟩ ↦ ⟨d.snd, by rw [mem_neighborSet, ← hd]; exact d.adj⟩
  invFun w := ⟨⟨(v, w.1), w.2⟩, rfl⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hd⟩ ↦ by subst hd; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Every vertex of a connected graph on at least two vertices has degree at least `1`. -/
theorem degree_pos_of_connected [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (v : V) : 1 ≤ G.degree v := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ =>
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hadj⟩

/-- The total number of labeled rotation systems on a finite graph `G` is
`∏ v : V, (G.degree v - 1)!`. -/
theorem natCard_rotationScheme [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card G.RotationScheme = ∏ v : V, (G.degree v - 1).factorial := by
  rw [Nat.card_congr (rotationSchemeFiberEquiv G), Nat.card_pi]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hcard : Fintype.card (G.neighborSet v) = G.degree v := G.card_neighborSet_eq_degree v
  let e : {d : G.Dart // d.fst = v} ≃ Fin (G.degree v) :=
    (dartFstFiberEquiv G v).trans (Fintype.equivFinOfCardEq hcard)
  let ePerm : {σ : Equiv.Perm {d : G.Dart // d.fst = v} // IsSingleCyclePerm σ} ≃
      {σ : Equiv.Perm (Fin (G.degree v)) // IsSingleCyclePerm σ} :=
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨e.permCongr σ, (isSingleCyclePerm_permCongr e).mpr hσ⟩
      invFun := fun ⟨τ, hτ⟩ ↦ ⟨e.symm.permCongr τ, (isSingleCyclePerm_permCongr e.symm).mpr hτ⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        simp [Equiv.permCongr_apply]
      right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        simp [Equiv.permCongr_apply] }
  rw [Nat.card_congr ePerm, natCard_isSingleCyclePerm]

end FiberDecomp

end SingleCycleAndFiber

/-! ### 2. Mirror-Reversal Fixed Points and Unoriented Embedding Count -/

section MirrorFixedPoints

variable {V : Type*}

private lemma natCard_bool : Nat.card Bool = 2 :=
  Nat.card_eq_fintype_card.trans Fintype.card_bool

/-- Global reversal fixes a rotation system `R` (`R.rev = R`) if and only if every vertex of `G`
has degree at most `2`. -/
theorem RotationScheme.rev_eq_self_iff_forall_degree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (R : G.RotationScheme) :
    R.rev = R ↔ ∀ v : V, G.degree v ≤ 2 := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  constructor
  · intro hrev v
    let _ : Fintype {d : G.Dart // d.fst = v} := Fintype.ofFinite _
    have hinv : ∀ d : G.Dart, R.rot (R.rot d) = d := by
      intro d
      have hd : R.rev.rot (R.rot d) = R.rot (R.rot d) := by rw [hrev]
      rw [SimpleGraph.RotationScheme.rev_rot, Equiv.Perm.inv_def, R.rot.symm_apply_apply] at hd
      exact hd.symm
    by_contra hlt
    have hdeg3 : 3 ≤ G.degree v := by omega
    have hcardF : Fintype.card {d : G.Dart // d.fst = v} = G.degree v := by
      rw [Fintype.card_congr (dartFstFiberEquiv G v), G.card_neighborSet_eq_degree]
    have hpos : 0 < Fintype.card {d : G.Dart // d.fst = v} := by omega
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
    let x₁ : {d : G.Dart // d.fst = v} := ⟨R.rot x₀.1, (R.fst_rot x₀.1).trans x₀.2⟩
    have hScard : ({x₀, x₁} : Finset {d : G.Dart // d.fst = v}).card ≤ 2 := Finset.card_le_two
    have hlt_univ : ({x₀, x₁} : Finset {d : G.Dart // d.fst = v}).card <
        (Finset.univ : Finset {d : G.Dart // d.fst = v}).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨y, _, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    obtain ⟨n, hn⟩ := (R.sameCycle_of_fst_eq (x₀.2.trans y.2.symm)).exists_nat_pow_eq
    have htwo : ∀ m : ℕ, (R.rot ^ m) x₀.1 = x₀.1 ∨ (R.rot ^ m) x₀.1 = R.rot x₀.1 := by
      intro m
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl (hinv x₀.1)
    rcases htwo n with h | h
    · exact hyS (Finset.mem_insert.mpr (Or.inl (Subtype.ext (hn.symm.trans h))))
    · exact hyS (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (Subtype.ext (hn.symm.trans h)))))
  · intro hdeg
    apply SimpleGraph.RotationScheme.ext; apply Equiv.ext; intro d
    rw [SimpleGraph.RotationScheme.rev_rot, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    symm
    let v := d.fst
    let _ : Fintype {e : G.Dart // e.fst = v} := Fintype.ofFinite _
    have hcardF : Fintype.card {e : G.Dart // e.fst = v} = G.degree v := by
      rw [Fintype.card_congr (dartFstFiberEquiv G v), G.card_neighborSet_eq_degree]
    have hle2 : Fintype.card {e : G.Dart // e.fst = v} ≤ 2 := hcardF.trans_le (hdeg v)
    let x₀ : {e : G.Dart // e.fst = v} := ⟨d, rfl⟩
    let x₁ : {e : G.Dart // e.fst = v} := ⟨R.rot d, R.fst_rot d⟩
    let x₂ : {e : G.Dart // e.fst = v} := ⟨R.rot (R.rot d), (R.fst_rot _).trans (R.fst_rot d)⟩
    by_cases h01 : R.rot d = d
    · rw [h01, h01]
    · by_contra h20
      have hx01 : x₀ ≠ x₁ := fun h ↦ h01 (congrArg Subtype.val h).symm
      have hx12 : x₁ ≠ x₂ := fun h ↦ h01 (R.rot.injective (congrArg Subtype.val h).symm)
      have hx02 : x₀ ≠ x₂ := fun h ↦ h20 (congrArg Subtype.val h).symm
      have hTcard : ({x₀, x₁, x₂} : Finset {e : G.Dart // e.fst = v}).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr hx12
        · simp [hx01, hx02]
      have hle : ({x₀, x₁, x₂} : Finset {e : G.Dart // e.fst = v}).card ≤
          Fintype.card {e : G.Dart // e.fst = v} := Finset.card_le_univ _
      omega

/-- Global reversal moves a rotation system (`R.rev ≠ R`) if and only if at least one vertex of `G`
has degree at least `3`. -/
theorem RotationScheme.rev_ne_self_iff_exists_three_le_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (R : G.RotationScheme) :
    R.rev ≠ R ↔ ∃ v : V, 3 ≤ G.degree v := by
  rw [ne_eq, RotationScheme.rev_eq_self_iff_forall_degree_le_two R]
  push Not
  exact exists_congr fun _ ↦ Nat.lt_iff_add_one_le

/-- A finite graph has maximum degree at least `3` (`3 ≤ G.maxDegree`) if and only if at least one
vertex of `G` has degree at least `3`. -/
theorem three_le_maxDegree_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    3 ≤ G.maxDegree ↔ ∃ v : V, 3 ≤ G.degree v := by
  constructor
  · intro hmax
    by_cases hne : Nonempty V
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      exact ⟨v, hv ▸ hmax⟩
    · have _ : IsEmpty V := not_nonempty_iff.mp hne
      rw [G.maxDegree_of_subsingleton] at hmax
      omega
  · rintro ⟨v, hv⟩
    exact hv.trans (G.degree_le_maxDegree v)

/-- On a finite graph with at least one vertex of degree at least `3`, every mirror-equivalence
class has size `2`, so twice the number of unoriented rotation systems equals
`∏ v : V, (G.degree v - 1)!`. -/
theorem two_mul_natCard_unorientedRotationScheme [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∃ v : V, 3 ≤ G.degree v) :
    2 * Nat.card (UnorientedRotationScheme G) = ∏ v : V, (G.degree v - 1).factorial := by
  classical
  have hne : ∀ R : G.RotationScheme, R.rev ≠ R :=
    fun R ↦ (RotationScheme.rev_ne_self_iff_exists_three_le_degree R).mpr hdeg
  let Φ : Bool × UnorientedRotationScheme G → G.RotationScheme :=
    fun ⟨b, u⟩ ↦ cond b (Quotient.out u).rev (Quotient.out u)
  have hmk : ∀ p : Bool × UnorientedRotationScheme G,
      Quotient.mk (mirrorSetoid G) (Φ p) = p.2 := by
    rintro ⟨(_ | _), u⟩
    · exact Quotient.out_eq u
    · have hrel : (mirrorSetoid G).r (Quotient.out u).rev (Quotient.out u) := Or.inr rfl
      exact (Quotient.sound hrel).trans (Quotient.out_eq u)
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ hEq
      have hu : u₁ = u₂ :=
        (hmk (b₁, u₁)).symm.trans ((congrArg (Quotient.mk (mirrorSetoid G)) hEq).trans
          (hmk (b₂, u₂)))
      subst hu
      cases b₁ <;> cases b₂
      · rfl
      · exact (hne (Quotient.out u₁) hEq.symm).elim
      · exact (hne (Quotient.out u₁) hEq).elim
      · rfl
    · intro R
      let u : UnorientedRotationScheme G := Quotient.mk (mirrorSetoid G) R
      rcases Quotient.exact (Quotient.out_eq u) with hEq | hRev
      · exact ⟨(false, u), hEq⟩
      · exact ⟨(true, u), (congrArg SimpleGraph.RotationScheme.rev hRev).trans R.rev_rev⟩
  rw [← natCard_rotationScheme G, ← Nat.card_congr (Equiv.ofBijective Φ hbij),
    Nat.card_prod, natCard_bool]

/-- On a finite graph with maximum degree at least `3` (`3 ≤ G.maxDegree`), twice the number of
mirror-unoriented rotation systems equals `∏ v : V, (G.degree v - 1)!`. -/
theorem two_mul_natCard_unorientedRotationScheme_of_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmax : 3 ≤ G.maxDegree) :
    2 * Nat.card (UnorientedRotationScheme G) = ∏ v : V, (G.degree v - 1).factorial :=
  two_mul_natCard_unorientedRotationScheme (three_le_maxDegree_iff.mp hmax)

/-- On a finite graph with at least one vertex of degree at least `3`, the number of
mirror-unoriented rotation systems equals `(∏ v : V, (G.degree v - 1)!) / 2`. -/
theorem natCard_unorientedRotationScheme_eq_div [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∃ v : V, 3 ≤ G.degree v) :
    Nat.card (UnorientedRotationScheme G) = (∏ v : V, (G.degree v - 1).factorial) / 2 := by
  have h := two_mul_natCard_unorientedRotationScheme hdeg; omega

/-- Exact rational count `(1 / 2) * ∏ v : V, (G.degree v - 1)!` of mirror-unoriented rotation
systems on a finite graph with at least one vertex of degree at least `3`. -/
theorem ratCast_natCard_unorientedRotationScheme [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∃ v : V, 3 ≤ G.degree v) :
    (Nat.card (UnorientedRotationScheme G) : ℚ) =
      (1 / 2 : ℚ) * ∏ v : V, ((G.degree v - 1).factorial : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_natCard_unorientedRotationScheme hdeg)
  push_cast at h; linarith

/-- Exact rational count `(1 / 2) * ∏ v : V, (G.degree v - 1)!` of mirror-unoriented rotation
systems on a finite graph with maximum degree at least `3` (`3 ≤ G.maxDegree`). -/
theorem ratCast_natCard_unorientedRotationScheme_of_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmax : 3 ≤ G.maxDegree) :
    (Nat.card (UnorientedRotationScheme G) : ℚ) =
      (1 / 2 : ℚ) * ∏ v : V, ((G.degree v - 1).factorial : ℚ) :=
  ratCast_natCard_unorientedRotationScheme (three_le_maxDegree_iff.mp hmax)

end MirrorFixedPoints

/-! ### 3. Connected `4`-Regular Specialization and Whitney Genus-`0` Uniqueness -/

section FourRegularAndWhitney

variable {V : Type*}

/-- Every nonempty `4`-regular simple graph has at least `5` vertices. -/
theorem five_le_card_of_isRegularOfDegree_four [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) :
    5 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hlt := G.degree_lt_card_verts v
  have hdeg := hreg v
  omega

/-- Every nonempty `4`-regular simple graph admits exactly `3 * 6 ^ (|V| - 1)` mirror-unoriented
rotation systems. -/
theorem natCard_unorientedRotationScheme_of_four_regular [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) :
    Nat.card (UnorientedRotationScheme G) = 3 * 6 ^ (Fintype.card V - 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg : ∃ v : V, 3 ≤ G.degree v := ⟨v₀, by rw [hreg v₀]; decide⟩
  have h2 := two_mul_natCard_unorientedRotationScheme hdeg
  have hprod : (∏ v : V, (G.degree v - 1).factorial) = 6 ^ Fintype.card V := by
    have hfac : ∀ v : V, (G.degree v - 1).factorial = 6 := fun v ↦ by rw [hreg v]; rfl
    simp [hfac]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : 6 ^ Fintype.card V = 2 * (3 * 6 ^ (Fintype.card V - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    ring
  omega

/-- On a nonempty `4`-regular simple graph with trivial automorphism group, the number of
non-isomorphic combinatorial maps equals `3 * 6 ^ (|V| - 1)`. -/
theorem natCard_mapIsoClass_of_four_regular_subsingleton_aut [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Subsingleton (G ≃g G)]
    (hreg : G.IsRegularOfDegree 4) :
    Nat.card (MapIsoClass G) = 3 * 6 ^ (Fintype.card V - 1) := by
  rw [← Nat.card_congr (unorientedEquivMapIsoClassOfSubsingletonAut G),
    natCard_unorientedRotationScheme_of_four_regular hreg]

/-- Every rotation system on a finite connected graph has at least one face. -/
theorem RotationScheme.faceCount_pos_of_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (R : G.RotationScheme) : 1 ≤ R.faceCount := by
  by_cases hnt : Nontrivial V
  · obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨u, huv⟩ := exists_ne v₀
    obtain ⟨p⟩ := hconn v₀ u
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj _ =>
      let d₀ : G.Dart := ⟨(v₀, w), hadj⟩
      have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
      have hfinF : Finite (RotationScheme.Face R) := by
        rw [RotationScheme.Face_def R]; exact Quotient.finite _
      rw [← RotationScheme.card_face_eq_faceCount hconn R]
      exact Nat.card_pos_iff.mpr ⟨⟨RotationScheme.faceOf R d₀⟩, hfinF⟩
  · obtain ⟨v₀⟩ := hconn.nonempty
    have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have huniq : Unique V := ⟨⟨v₀⟩, fun v ↦ Subsingleton.elim v v₀⟩
    have hcardV : Nat.card V = 1 := Nat.card_unique
    have hbot : G = ⊥ := by
      ext x y
      simp only [bot_adj, iff_false]
      intro hadj
      exact G.ne_of_adj hadj (Subsingleton.elim x y)
    have hempE : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ x y => exact G.ne_of_adj he (Subsingleton.elim x y)⟩
    have hcardE : Nat.card G.edgeSet = 0 := Nat.card_of_isEmpty
    have hP : IsPlanarMap R :=
      (isoOfEq hbot).isPlanarMap_mapRotationScheme.mp (isPlanarMap_bot _)
    have hg0 : RotationScheme.genus R = 0 := (RotationScheme.genus_eq_zero_iff R).mpr hP
    have hEP := RotationScheme.eulerPoincare_connected hconn R
    omega

/-- Handshaking identity `2 * Nat.card G.edgeSet = d * Fintype.card V` for `d`-regular graphs. -/
private lemma two_mul_natCard_edgeSet_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * Nat.card G.edgeSet = d * Fintype.card V := by
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card, ← G.sum_degrees_eq_twice_card_edges]
  simp [hreg.degree_eq, mul_comm]

/-- On a connected `4`-regular finite graph, every rotation system satisfies
`2 * RotationScheme.genus R ≤ |V| + 1`. -/
theorem RotationScheme.two_mul_genus_le_of_four_regular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4)
    (R : G.RotationScheme) : 2 * RotationScheme.genus R ≤ Fintype.card V + 1 := by
  have h2E := two_mul_natCard_edgeSet_of_isRegularOfDegree hreg
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hF : 1 ≤ R.faceCount := RotationScheme.faceCount_pos_of_connected hconn R
  have hEP := RotationScheme.eulerPoincare_connected hconn R
  omega

/-- The set of orientable genera realized by rotation systems on a connected `4`-regular graph has
cardinality at most `(|V| + 3) / 2`. -/
theorem ncard_range_genus_le_of_four_regular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) :
    (Set.range (RotationScheme.genus (G := G))).ncard ≤ (Fintype.card V + 3) / 2 := by
  have hsub :
      Set.range (RotationScheme.genus (G := G)) ⊆ Set.Iic ((Fintype.card V + 1) / 2) := by
    rintro _ ⟨R, rfl⟩
    have h2 := RotationScheme.two_mul_genus_le_of_four_regular hconn hreg R
    exact Set.mem_Iic.mpr (by omega)
  have hle := Set.ncard_le_ncard hsub (Set.finite_Iic _)
  have hIic : (Set.Iic ((Fintype.card V + 1) / 2)).ncard = (Fintype.card V + 1) / 2 + 1 := by
    rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
  omega

/-- Exact rational upper bound `(|V| + 3) / 2` on the number of distinct orientable genera realized
by rotation systems on a connected `4`-regular graph. -/
theorem ratCast_ncard_range_genus_le_of_four_regular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) :
    ((Set.range (RotationScheme.genus (G := G))).ncard : ℚ) ≤
      ((Fintype.card V : ℚ) + 3) / 2 := by
  have hnat : 2 * (Set.range (RotationScheme.genus (G := G))).ncard ≤ Fintype.card V + 3 := by
    have h := ncard_range_genus_le_of_four_regular hconn hreg
    omega
  have hcast : (2 * (Set.range (RotationScheme.genus (G := G))).ncard : ℚ) ≤
      (Fintype.card V : ℚ) + 3 := by
    exact_mod_cast hnat
  linarith

private lemma ncard_le_one_of_subsingleton {α : Type*} {S : Set α} [Subsingleton S] :
    S.ncard ≤ 1 := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hS : S = {x} := by
      ext y
      exact ⟨fun hy ↦ congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : S) ⟨x, hx⟩),
        fun hy ↦ hy.symm ▸ hx⟩
    rw [hS, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    omega

/-- On a finite `3`-connected graph, there is at most one genus-`0` map-isomorphism class. -/
theorem subsingleton_planar_mapIsoClass_of_threeConnected [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) : Subsingleton {c : MapIsoClass G // c.genus = 0} := by
  refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ Subtype.ext ?_⟩
  refine Quotient.inductionOn₂ c₁ c₂ (fun R₁ R₂ h₁ h₂ ↦ ?_) hc₁ hc₂
  have hP₁ : IsPlanarMap R₁ := (RotationScheme.genus_eq_zero_iff R₁).mp h₁
  have hP₂ : IsPlanarMap R₂ := (RotationScheme.genus_eq_zero_iff R₂).mp h₂
  rcases hP₁.eq_or_eq_rev_of_threeConnected h3 hP₂ with rfl | rfl
  · rfl
  · exact Quotient.sound (RotationScheme.IsMapIso.rev_self R₁)

/-- On a finite `3`-connected graph, the set of genus-`0` map-isomorphism classes has cardinality
at most `1`. -/
theorem ncard_planar_mapIsoClass_le_one_of_threeConnected [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) : {c : MapIsoClass G | c.genus = 0}.ncard ≤ 1 := by
  have _ : Subsingleton {c : MapIsoClass G // c.genus = 0} :=
    subsingleton_planar_mapIsoClass_of_threeConnected h3
  exact ncard_le_one_of_subsingleton

/-- On a finite `3`-connected graph, the set of genus-`0` mirror-unoriented rotation systems has
cardinality at most `1`. -/
theorem ncard_planar_unorientedRotationScheme_le_one_of_threeConnected [Finite V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) :
    {u : UnorientedRotationScheme G | u.genus = 0}.ncard ≤ 1 := by
  have _ : Subsingleton {u : UnorientedRotationScheme G // u.genus = 0} := by
    refine ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ Subtype.ext ?_⟩
    refine Quotient.inductionOn₂ u₁ u₂ (fun R₁ R₂ h₁ h₂ ↦ ?_) hu₁ hu₂
    have hP₁ : IsPlanarMap R₁ := (RotationScheme.genus_eq_zero_iff R₁).mp h₁
    have hP₂ : IsPlanarMap R₂ := (RotationScheme.genus_eq_zero_iff R₂).mp h₂
    rcases hP₂.eq_or_eq_rev_of_threeConnected h3 hP₁ with rfl | rfl
    · rfl
    · exact Quotient.sound (Or.inr rfl)
  exact ncard_le_one_of_subsingleton

end FourRegularAndWhitney

/-! ### 4. General Orientable Edge-Genus Bound and Torus Triangulations -/

section EdgeGenusBounds

variable {V : Type*}

/-- On a finite connected simple graph with at least `3` vertices, every facial walk of any
rotation system has length at least `3`. -/
theorem RotationScheme.three_le_faceLen_of_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hV : 3 ≤ Nat.card V) (R : G.RotationScheme) (d : G.Dart) :
    3 ≤ R.faceLen d := by
  have hf : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  have h2 : 2 ≤ R.faceLen d := R.two_le_faceLen hf
  by_contra hlt
  have heq2 : R.faceLen d = 2 := by omega
  have hrot_symm : R.rot d.symm = d.symm := by
    by_contra hne
    have := R.three_le_faceLen_of_rot_ne hf hne
    omega
  have hlen_symm : R.faceLen d.symm = 2 := by
    have hfp : R.facePerm d = d.symm := by rw [R.facePerm_apply, hrot_symm]
    rw [← hfp, R.faceLen_facePerm, heq2]
  have hrot_d : R.rot d = d := by
    by_contra hne
    have hne' : R.rot d.symm.symm ≠ d.symm.symm := by simpa using hne
    have := R.three_le_faceLen_of_rot_ne (R.hasFiniteFace_of_finite d.symm) hne'
    omega
  have hadj_fst : ∀ w : V, G.Adj d.fst w → w = d.snd := by
    intro w hadj
    have hsc := R.sameCycle_of_fst_eq (d₁ := d) (d₂ := ⟨(d.fst, w), hadj⟩) rfl
    have hEq := hsc.eq_of_left hrot_d
    exact (congrArg (fun x : G.Dart ↦ x.snd) hEq).symm
  have hadj_snd : ∀ w : V, G.Adj d.snd w → w = d.fst := by
    intro w hadj
    have hsc := R.sameCycle_of_fst_eq (d₁ := d.symm) (d₂ := ⟨(d.snd, w), hadj⟩) rfl
    have hEq := hsc.eq_of_left hrot_symm
    exact (congrArg (fun x : G.Dart ↦ x.snd) hEq).symm
  have hwalk_mem : ∀ {u v : V} (p : G.Walk u v),
      (u = d.fst ∨ u = d.snd) → (v = d.fst ∨ v = d.snd) := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons x y z hxy rest ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (hadj_fst y hxy))
      · exact ih (Or.inl (hadj_snd y hxy))
  let pairFn : Bool → V := fun b ↦ cond b d.snd d.fst
  have hsurj : Function.Surjective pairFn := by
    intro v
    obtain ⟨p⟩ := hconn d.fst v
    rcases hwalk_mem p (Or.inl rfl) with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hcard_le : Nat.card V ≤ Nat.card Bool := Nat.card_le_card_of_surjective pairFn hsurj
  rw [natCard_bool] at hcard_le
  omega

/-- Number of darts of a finite simple graph equals twice the number of edges. -/
private lemma natCard_dart_eq_two_mul_card_edgeSet [Finite V] (G : SimpleGraph V) :
    Nat.card G.Dart = 2 * Nat.card G.edgeSet := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite G.edgeSet := Set.toFinite _
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let eSigma : G.Dart ≃ Σ e : G.edgeSet, {d : G.Dart // d.edge = e.1} :=
    { toFun := fun d ↦ ⟨⟨d.edge, d.edge_mem⟩, ⟨d, rfl⟩⟩
      invFun := fun s ↦ s.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨s, hs⟩, ⟨d, h⟩⟩ ↦ by
        dsimp only at h
        subst h
        rfl }
  have hfiber : ∀ e : G.edgeSet, Nat.card {d : G.Dart // d.edge = e.1} = 2 := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      let d₀ : G.Dart := ⟨(u, v), hs⟩
      let f : Bool → {d : G.Dart // d.edge = d₀.edge} :=
        fun b ↦ cond b ⟨d₀.symm, d₀.edge_symm⟩ ⟨d₀, rfl⟩
      have hbij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · rintro (_ | _) (_ | _) h
          · rfl
          · exact (d₀.symm_ne (congrArg Subtype.val h).symm).elim
          · exact (d₀.symm_ne (congrArg Subtype.val h)).elim
          · rfl
        · rintro ⟨d, hd⟩
          rcases (dart_edge_eq_iff d d₀).mp hd with rfl | rfl
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩
      exact (Nat.card_congr (Equiv.ofBijective f hbij).symm).trans natCard_bool
  rw [Nat.card_congr eSigma, Nat.card_sigma, Finset.sum_congr rfl (fun e _ ↦ hfiber e),
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

private lemma faceOf_surjective {G : SimpleGraph V} (R : G.RotationScheme) :
    Function.Surjective (RotationScheme.faceOf R) := by
  intro f
  obtain ⟨d, hd⟩ := Quotient.exists_rep (cast (RotationScheme.Face_def R) f)
  exact ⟨d, by rw [RotationScheme.faceOf_def]; exact (eq_cast_iff_heq.mp hd).eq⟩

/-- Facial length descended to the quotient type `RotationScheme.Face R`. -/
private noncomputable def faceOrbitLen {G : SimpleGraph V} (R : G.RotationScheme)
    (f : RotationScheme.Face R) : ℕ :=
  Quotient.liftOn (s := Equiv.Perm.SameCycle.setoid R.facePerm)
    (RotationScheme.Face_def R ▸ f) R.faceLen fun _ _ h ↦ R.faceLen_of_sameCycle h

/-- Exact sum of facial orbit lengths across `RotationScheme.Face R` equals
`2 * Nat.card G.edgeSet`. -/
private lemma sum_faceOrbitLen_eq_two_mul_card_edgeSet [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) :
    ∃ (inst : Fintype (RotationScheme.Face R)),
      (@Finset.univ (RotationScheme.Face R) inst).sum (faceOrbitLen R) =
        2 * Nat.card G.edgeSet := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfinF : Finite (RotationScheme.Face R) := by
    rw [RotationScheme.Face_def R]; exact Quotient.finite _
  let inst : Fintype (RotationScheme.Face R) := Fintype.ofFinite (RotationScheme.Face R)
  refine ⟨inst, ?_⟩
  let eSigma :
      G.Dart ≃ Σ f : RotationScheme.Face R, {d : G.Dart // RotationScheme.faceOf R d = f} :=
    { toFun := fun d ↦ ⟨RotationScheme.faceOf R d, ⟨d, rfl⟩⟩
      invFun := fun s ↦ s.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl }
  have hfiber : ∀ f : RotationScheme.Face R,
      Nat.card {d : G.Dart // RotationScheme.faceOf R d = f} = faceOrbitLen R f := by
    intro f
    obtain ⟨d₀, rfl⟩ := faceOf_surjective R f
    have hval : faceOrbitLen R (RotationScheme.faceOf R d₀) = R.faceLen d₀ := rfl
    rw [hval]
    have hf₀ : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
    let ι : Fin (R.faceLen d₀) →
        {d : G.Dart // RotationScheme.faceOf R d = RotationScheme.faceOf R d₀} :=
      fun k ↦ ⟨(R.facePerm ^ (k : ℕ)) d₀,
        RotationScheme.faceOf_eq_iff.mpr
          (Equiv.Perm.SameCycle.symm ⟨(k : ℕ), zpow_natCast R.facePerm k ▸ rfl⟩)⟩
    have hbij : Function.Bijective ι := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        exact Fin.ext (R.pow_facePerm_inj_of_lt_faceLen hf₀ i.isLt j.isLt
          (congrArg Subtype.val hij))
      · rintro ⟨d, hd⟩
        obtain ⟨m, hm⟩ := (RotationScheme.faceOf_eq_iff.mp hd.symm).exists_nat_pow_eq
        refine ⟨⟨m % R.faceLen d₀, Nat.mod_lt m (R.faceLen_pos hf₀)⟩, Subtype.ext ?_⟩
        exact (R.pow_facePerm_mod_faceLen hf₀ m).trans hm
    rw [← Nat.card_congr (Equiv.ofBijective ι hbij), Nat.card_fin]
  have hsum :
      (@Finset.univ (RotationScheme.Face R) inst).sum
        (fun f ↦ Nat.card {d : G.Dart // RotationScheme.faceOf R d = f}) =
      Nat.card G.Dart := by
    rw [Nat.card_congr eSigma, @Nat.card_sigma (RotationScheme.Face R) _ inst]
  rw [← Finset.sum_congr rfl (fun f _ ↦ hfiber f), hsum, natCard_dart_eq_two_mul_card_edgeSet]

/-- On a finite connected simple graph with at least `3` vertices, every rotation system satisfies
`3 * R.faceCount ≤ 2 * Nat.card G.edgeSet`. -/
theorem RotationScheme.three_mul_faceCount_le_two_mul_card_edgeSet [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hV : 3 ≤ Nat.card V) (R : G.RotationScheme) :
    3 * R.faceCount ≤ 2 * Nat.card G.edgeSet := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨inst, hsum⟩ := sum_faceOrbitLen_eq_two_mul_card_edgeSet R
  let _ : Fintype (RotationScheme.Face R) := inst
  have hge3 : ∀ f : RotationScheme.Face R, 3 ≤ faceOrbitLen R f := by
    intro f
    obtain ⟨d, rfl⟩ := faceOf_surjective R f
    exact RotationScheme.three_le_faceLen_of_connected hconn hV R d
  have hle : (@Finset.univ (RotationScheme.Face R) inst).sum (fun _ ↦ 3) ≤
      (@Finset.univ (RotationScheme.Face R) inst).sum (faceOrbitLen R) :=
    Finset.sum_le_sum fun f _ ↦ hge3 f
  rw [hsum, Finset.sum_const, Finset.card_univ,
    ← @Nat.card_eq_fintype_card (RotationScheme.Face R) inst,
    RotationScheme.card_face_eq_faceCount hconn R, smul_eq_mul, mul_comm] at hle
  exact hle

/-- General orientable edge-genus bound: for any rotation system `R` on a finite connected simple
graph with `3 ≤ Nat.card V`,
`Nat.card G.edgeSet ≤ 3 * Nat.card V - 6 + 6 * RotationScheme.genus R`. -/
theorem RotationScheme.card_edgeSet_le_three_mul_card_sub_six_add_six_genus [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hV : 3 ≤ Nat.card V) (R : G.RotationScheme) :
    Nat.card G.edgeSet ≤ 3 * Nat.card V - 6 + 6 * RotationScheme.genus R := by
  have hEP := RotationScheme.eulerPoincare_connected hconn R
  have h3F := RotationScheme.three_mul_faceCount_le_two_mul_card_edgeSet hconn hV R
  omega

/-- Planar edge bound: any finite connected simple graph on at least `3` vertices admitting a
genus-`0` planar map has at most `3 * Nat.card V - 6` edges. -/
theorem IsPlanarMap.card_edgeSet_le_three_mul_card_sub_six [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hV : 3 ≤ Nat.card V) {R : G.RotationScheme} (hP : IsPlanarMap R) :
    Nat.card G.edgeSet ≤ 3 * Nat.card V - 6 := by
  have hg0 : RotationScheme.genus R = 0 := (RotationScheme.genus_eq_zero_iff R).mpr hP
  have h := RotationScheme.card_edgeSet_le_three_mul_card_sub_six_add_six_genus hconn hV R
  omega

/-- Every orientable genus-`1` triangulation (where every facial walk has length `3`) on a finite
connected simple graph satisfies `Nat.card G.edgeSet = 3 * Nat.card V`. -/
theorem RotationScheme.card_edgeSet_eq_three_mul_card_of_torus_triangulation [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {R : G.RotationScheme}
    (hg : RotationScheme.genus R = 1) (htri : ∀ d : G.Dart, R.faceLen d = 3) :
    Nat.card G.edgeSet = 3 * Nat.card V := by
  have hnt : Nontrivial V := by
    by_contra hnot
    have _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
    have hbot : G = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]
      exact fun h ↦ G.ne_of_adj h (Subsingleton.elim x y)
    have hP : SimpleGraph.IsPlanarMap R :=
      (isoOfEq hbot).isPlanarMap_mapRotationScheme.mp (isPlanarMap_bot _)
    have hg0 : RotationScheme.genus R = 0 := (RotationScheme.genus_eq_zero_iff R).mpr hP
    omega
  obtain ⟨inst, hsum⟩ := sum_faceOrbitLen_eq_two_mul_card_edgeSet R
  let _ : Fintype (RotationScheme.Face R) := inst
  have heq3 : ∀ f : RotationScheme.Face R, faceOrbitLen R f = 3 := by
    intro f
    obtain ⟨d, rfl⟩ := faceOf_surjective R f
    exact htri d
  have h3F : 3 * R.faceCount = 2 * Nat.card G.edgeSet := by
    rw [← hsum, Finset.sum_congr rfl (fun f _ ↦ heq3 f), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, RotationScheme.card_face_eq_faceCount hconn R, smul_eq_mul,
      mul_comm]
  have hEP := RotationScheme.eulerPoincare_connected hconn R
  omega

end EdgeGenusBounds

/-! ### 5. Euler Characteristic Parity and One-Face Map Obstructions -/

section EulerParityAndOneFace

variable {V : Type*}

/-- For any rotation system on a finite connected graph, the Euler characteristic is even. -/
theorem RotationScheme.even_eulerChar_of_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (R : G.RotationScheme) : Even R.eulerChar := by
  have h := RotationScheme.two_mul_genus_connected hconn R
  exact ⟨1 - (RotationScheme.genus R : ℤ), by omega⟩

/-- On a finite connected graph, the face count of a rotation system is even if and only if
`|V| - |E|` is even. -/
theorem RotationScheme.even_faceCount_iff [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (R : G.RotationScheme) :
    Even (R.faceCount : ℤ) ↔ Even ((Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ)) := by
  have hEP := RotationScheme.eulerPoincare_connected hconn R
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨1 - (RotationScheme.genus R : ℤ) - k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨1 - (RotationScheme.genus R : ℤ) - k, by omega⟩

/-- Any two rotation systems on the same finite connected graph have face counts of the same
parity. -/
theorem RotationScheme.even_faceCount_iff_even_faceCount [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (R₁ R₂ : G.RotationScheme) :
    Even R₁.faceCount ↔ Even R₂.faceCount := by
  rw [← Int.even_natCast, ← Int.even_natCast, RotationScheme.even_faceCount_iff hconn R₁,
    RotationScheme.even_faceCount_iff hconn R₂]

/-- Any connected `3`-regular finite graph admitting a rotation system with `1` face has vertex
count congruent to `2` modulo `4`. -/
theorem card_mod_four_eq_two_of_cubic_faceCount_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hf : R.faceCount = 1) :
    Fintype.card V % 4 = 2 := by
  have h2E := two_mul_natCard_edgeSet_of_isRegularOfDegree hreg
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hEP := RotationScheme.eulerPoincare_connected hconn R
  omega

/-- No connected `3`-regular graph on `8` vertices admits an orientable combinatorial map with
only `1` face. -/
theorem RotationScheme.faceCount_ne_one_of_cubic_eight [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hV : Fintype.card V = 8) (R : G.RotationScheme) :
    R.faceCount ≠ 1 := by
  intro hf
  have hmod := card_mod_four_eq_two_of_cubic_faceCount_one hconn hreg hf
  omega

/-- Any connected `4`-regular finite graph admitting a rotation system with `1` face has an odd
number of vertices. -/
theorem odd_card_of_quartic_faceCount_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4)
    {R : G.RotationScheme} (hf : R.faceCount = 1) :
    Odd (Fintype.card V) := by
  have h2E := two_mul_natCard_edgeSet_of_isRegularOfDegree hreg
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hEP := RotationScheme.eulerPoincare_connected hconn R
  exact ⟨RotationScheme.genus R - 1, by omega⟩

end EulerParityAndOneFace

end Papers.arxiv_2408_16512
