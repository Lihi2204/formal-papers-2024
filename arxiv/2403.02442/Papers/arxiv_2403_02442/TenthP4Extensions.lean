module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Papers.arxiv_2403_02442.GroupPresentations
public import Papers.arxiv_2403_02442.WittPolynomials

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02442.ArtinSchreierScaffold
import Papers.arxiv_2403_02442.DegreeP3Extensions
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Galois Extensions of Degree $p^4$ with the Tenth Non-Abelian Group $H$

This module formalizes the Artin–Schreier classification of degree-$p^4$ Galois extensions in prime
characteristic $p$ whose Galois group is isomorphic to the tenth non-abelian group $H$ of order
$p^4$ (`TenthP4Group p`, and equivalently `TenthP4GroupFourGen p`). Because no division by $2$
appears in the level-$2$ Witt polynomials $C_2$ and $D_2$ or in the defining relations of $H$, every
statement holds for arbitrary primes $p$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02442.TenthP4Group.natCard_zpowers_σ₄`,
  `Papers.arxiv_2403_02442.TenthP4Group.orderOf_σ₂`,
  `Papers.arxiv_2403_02442.TenthP4Group.natCard_zpowers_σ₂`,
  `Papers.arxiv_2403_02442.TenthP4Group.normal_closure_σ₄_σ₂`,
  `Papers.arxiv_2403_02442.TenthP4Group.natCard_closure_σ₄_σ₂`: orders, normality, and
  cardinalities of the canonical subgroups $\langle \sigma_4 \rangle$, $\langle \sigma_2 \rangle$,
  and $\langle \sigma_4, \sigma_2 \rangle$ in `TenthP4Group p`.
* `Papers.arxiv_2403_02442.theorem_3_3_forward_of_generators`,
  `Papers.arxiv_2403_02442.theorem_3_3_forward`: Artin–Schreier generator construction for Galois
  extensions of degree $p^4$ with Galois group `TenthP4Group p`.
* `Papers.arxiv_2403_02442.theorem_3_3_converse_with_generators`,
  `Papers.arxiv_2403_02442.theorem_3_3_converse`: Galoisness and explicit Galois-group
  isomorphism from a degree-$p^4$ Artin–Schreier tower defined by $D_1$ and $D_2$.
* `Papers.arxiv_2403_02442.theorem_3_3_iff`,
  `Papers.arxiv_2403_02442.theorem_3_3_fourGen_iff`: two-way characterizations of degree-$p^4$
  Galois extensions with Galois group `TenthP4Group p` and `TenthP4GroupFourGen p`.

## Source correspondence

* `GaloisResearchPaper.tex`:
  * Section 3, Theorem 3.3, subgroup lattice of $H = \langle \sigma_1, \sigma_2 \rangle$, lines
    357–358: `TenthP4Group.natCard_zpowers_σ₄`, `TenthP4Group.orderOf_σ₂`,
    `TenthP4Group.natCard_zpowers_σ₂`, `TenthP4Group.normal_closure_σ₄_σ₂`,
    `TenthP4Group.natCard_closure_σ₄_σ₂`.
  * Section 3, Theorem 3.3, forward direction, lines 346–378:
    `theorem_3_3_forward_of_generators`, `theorem_3_3_forward`.
  * Section 1, Theorem 1.1 (lines 65–71) and Section 3, Theorem 3.3, converse direction and
    equivalence, lines 353–354, 379–383: `theorem_3_3_converse_with_generators`,
    `theorem_3_3_converse`, `theorem_3_3_iff`, `theorem_3_3_fourGen_iff`.

## Formalization Notes

None.
-/

public section

open Polynomial IntermediateField

namespace Papers.arxiv_2403_02442

/-! ### 1. Subgroup Structure of `TenthP4Group p` -/

namespace TenthP4Group

/-- For prime $p$, the central cyclic subgroup $\langle \sigma_4 \rangle$ in `TenthP4Group p` has
cardinality $p$. -/
theorem natCard_zpowers_σ₄ (p : ℕ) [Fact p.Prime] :
    Nat.card (Subgroup.zpowers (σ₄ p)) = p := by
  rw [Nat.card_zpowers, orderOf_σ₄]

/-- For prime $p$, the generator $\sigma_2$ has order $p$ in `TenthP4Group p`. -/
@[simp] theorem orderOf_σ₂ (p : ℕ) [Fact p.Prime] : orderOf (σ₂ p) = p := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  refine orderOf_eq_prime (σ₂_pow_p p) fun h1 ↦ ?_
  have heq : normalFormMap p (0, 1) = normalFormMap p (0, 0) := by
    simp [normalFormMap_def, h1]
  exact one_ne_zero (congrArg Prod.snd (normalFormMap_injective p heq))

/-- For prime $p$, the cyclic subgroup $\langle \sigma_2 \rangle$ in `TenthP4Group p` has
cardinality $p$. -/
theorem natCard_zpowers_σ₂ (p : ℕ) [Fact p.Prime] :
    Nat.card (Subgroup.zpowers (σ₂ p)) = p := by
  rw [Nat.card_zpowers, orderOf_σ₂]

/-- Character `TenthP4Group p →* Multiplicative (ZMod (p ^ 2))` sending $\sigma_1 \mapsto 1$ and
$\sigma_2 \mapsto 0$. -/
private def proj₁ModP2Hom (p : ℕ) :
    TenthP4Group p →* Multiplicative (ZMod (p ^ 2)) :=
  liftHom (.ofAdd 1) 1
    (by
      have hp3 : ((p ^ 3 : ℕ) : ZMod (p ^ 2)) = 0 := by
        calc ((p ^ 3 : ℕ) : ZMod (p ^ 2))
            = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * p := by push_cast; ring
          _ = 0 * p := by rw [ZMod.natCast_self]
          _ = 0 := zero_mul _
      rw [← ofAdd_nsmul, nsmul_one, hp3, ofAdd_zero])
    (one_pow p)
    (by
      rw [one_mul, mul_one, ← ofAdd_nsmul, nsmul_one, Nat.cast_add, Nat.cast_one,
        ZMod.natCast_self, add_zero])

private lemma proj₁ModP2Hom_normalFormMap (p : ℕ) (e : ZMod (p ^ 3) × ZMod p) :
    proj₁ModP2Hom p (normalFormMap p e) = .ofAdd (e.1.val : ZMod (p ^ 2)) := by
  rw [normalFormMap_def, map_mul, map_pow, map_pow]
  simp only [proj₁ModP2Hom, liftHom_σ₁, liftHom_σ₂, one_pow, mul_one,
    ← ofAdd_nsmul, nsmul_one]

private lemma closure_σ₄_σ₂_eq_ker (p : ℕ) [Fact p.Prime] :
    Subgroup.closure {σ₄ p, σ₂ p} = (proj₁ModP2Hom p).ker := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, σ₄_def, map_pow, proj₁ModP2Hom, liftHom_σ₁,
        ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
    · rw [Set.mem_singleton_iff.mp hg]
      simp [proj₁ModP2Hom]
  · intro g hg
    obtain ⟨e, rfl⟩ := normalFormMap_surjective p g
    rw [MonoidHom.mem_ker, proj₁ModP2Hom_normalFormMap] at hg
    have h0 : (e.1.val : ZMod (p ^ 2)) = 0 := Multiplicative.ofAdd.injective hg
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff e.1.val (p ^ 2)).mp h0
    rw [normalFormMap_def, hk, pow_mul, ← σ₄_def]
    exact Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _)
      (Subgroup.pow_mem _
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)

/-- For prime $p$, the subgroup $\langle \sigma_4, \sigma_2 \rangle$ is normal in
`TenthP4Group p`. -/
@[instance] theorem normal_closure_σ₄_σ₂ (p : ℕ) [Fact p.Prime] :
    (Subgroup.closure {σ₄ p, σ₂ p}).Normal := by
  rw [closure_σ₄_σ₂_eq_ker]
  exact (proj₁ModP2Hom p).normal_ker

/-- For prime $p$, the subgroup $\langle \sigma_4, \sigma_2 \rangle$ in `TenthP4Group p` has
cardinality $p^2$. -/
@[simp] theorem natCard_closure_σ₄_σ₂ (p : ℕ) [Fact p.Prime] :
    Nat.card (Subgroup.closure {σ₄ p, σ₂ p}) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  rw [closure_σ₄_σ₂_eq_ker]
  have hsurj : Function.Surjective (proj₁ModP2Hom p) := fun c ↦
    ⟨(σ₁ p) ^ (Multiplicative.toAdd c).val, by
      rw [map_pow, proj₁ModP2Hom, liftHom_σ₁, ← ofAdd_nsmul, nsmul_one,
        ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
  have hidx : (proj₁ModP2Hom p).ker.index = p ^ 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hmul := (proj₁ModP2Hom p).ker.card_mul_index
  rw [hidx, natCard] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp2_pos (hmul.trans (by ring))

end TenthP4Group

/-! ### 2. Transporting `TenthP4Group` Subgroups Along an Isomorphism -/

section IsoSubgroupHelpers

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private lemma map_closure_pair_tenth (e : TenthP4Group p ≃* G) (u v : TenthP4Group p) :
    (Subgroup.closure {u, v}).map e.toMonoidHom = Subgroup.closure {e u, e v} := by
  rw [MonoidHom.map_closure, Set.image_pair]
  rfl

omit [Fact p.Prime] in
private lemma normal_zpowers_symm_σ₄ (φ : G ≃* TenthP4Group p) :
    (Subgroup.zpowers (φ.symm (.σ₄ p))).Normal := by
  have heq : Subgroup.zpowers (φ.symm (.σ₄ p)) =
      (Subgroup.zpowers (.σ₄ p)).map φ.symm.toMonoidHom :=
    (MonoidHom.map_zpowers φ.symm.toMonoidHom (.σ₄ p)).symm
  rw [heq]
  exact Subgroup.Normal.map (TenthP4Group.instNormalZPowersσ₄ p)
    φ.symm.toMonoidHom φ.symm.surjective

private lemma natCard_zpowers_symm_σ₄ (φ : G ≃* TenthP4Group p) :
    Nat.card (Subgroup.zpowers (φ.symm (.σ₄ p))) = p := by
  have heq : Subgroup.zpowers (φ.symm (.σ₄ p)) =
      (Subgroup.zpowers (.σ₄ p)).map φ.symm.toMonoidHom :=
    (MonoidHom.map_zpowers φ.symm.toMonoidHom (.σ₄ p)).symm
  rw [heq]
  exact (Nat.card_congr (φ.symm.subgroupMap _).symm.toEquiv).trans
    (TenthP4Group.natCard_zpowers_σ₄ p)

private lemma natCard_zpowers_symm_σ₂_tenth (φ : G ≃* TenthP4Group p) :
    Nat.card (Subgroup.zpowers (φ.symm (.σ₂ p))) = p := by
  have heq : Subgroup.zpowers (φ.symm (.σ₂ p)) =
      (Subgroup.zpowers (.σ₂ p)).map φ.symm.toMonoidHom :=
    (MonoidHom.map_zpowers φ.symm.toMonoidHom (.σ₂ p)).symm
  rw [heq]
  exact (Nat.card_congr (φ.symm.subgroupMap _).symm.toEquiv).trans
    (TenthP4Group.natCard_zpowers_σ₂ p)

private lemma normal_closure_symm_σ₄_σ₂ (φ : G ≃* TenthP4Group p) :
    (Subgroup.closure {φ.symm (.σ₄ p), φ.symm (.σ₂ p)}).Normal := by
  rw [← map_closure_pair_tenth φ.symm]
  exact Subgroup.Normal.map (TenthP4Group.normal_closure_σ₄_σ₂ p)
    φ.symm.toMonoidHom φ.symm.surjective

private lemma natCard_closure_symm_σ₄_σ₂ (φ : G ≃* TenthP4Group p) :
    Nat.card (Subgroup.closure {φ.symm (.σ₄ p), φ.symm (.σ₂ p)}) = p ^ 2 := by
  rw [← map_closure_pair_tenth φ.symm]
  exact (Nat.card_congr (φ.symm.subgroupMap _).symm.toEquiv).trans
    (TenthP4Group.natCard_closure_σ₄_σ₂ p)

omit [Fact p.Prime] in
private lemma closure_symm_σ₁_σ₂ (φ : G ≃* TenthP4Group p) :
    Subgroup.closure {φ.symm (.σ₁ p), φ.symm (.σ₂ p)} = ⊤ := by
  rw [← map_closure_pair_tenth φ.symm, TenthP4Group.closure_σ₁_σ₂,
    Subgroup.map_top_of_surjective _ φ.symm.surjective]

omit [Fact p.Prime] in
private lemma closure_insert_σ₁_closure_σ₄_σ₂ (φ : G ≃* TenthP4Group p) :
    Subgroup.closure
      (insert (φ.symm (.σ₁ p))
        (Subgroup.closure ({φ.symm (.σ₄ p), φ.symm (.σ₂ p)} : Set G) : Set G)) = ⊤ := by
  rw [eq_top_iff, ← closure_symm_σ₁_σ₂ φ, Subgroup.closure_le]
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hg]
    exact Subgroup.subset_closure
      (Set.mem_insert_of_mem _
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private lemma intermediateField_eq_of_toSubmodule_eq_tenth {K₀ L : Type*} [Field K₀] [Field L]
    [Algebra K₀ L] {E F : IntermediateField K₀ L} (h : E.toSubmodule = F.toSubmodule) :
    E = F := by
  ext x
  exact SetLike.ext_iff.mp h x

end IsoSubgroupHelpers

/-! ### 3. Forward Direction of the Degree-$p^4$ Classification for $H$ -/

/-- Given a degree-$p^4$ Galois extension $K_4 / K_0$ in prime characteristic $p$ with Galois group
isomorphism $\varphi : \mathrm{Gal}(K_4 / K_0) \simeq_* H$ and base generators $x_1, x_2, x_3 \in
K_4$ adapted to the fixed fields of $\langle \sigma_4, \sigma_2 \rangle$ and $\langle \sigma_4
\rangle$, there exist $x_4 \in K_4$ and $\beta_4 \in K_0$ generating $K_4$ over $K_0$ and
satisfying the canonical shift and Artin–Schreier equations for $H$. -/
theorem theorem_3_3_forward_of_generators {K₀ K₄ : Type*} [Field K₀] [Field K₄]
    [Algebra K₀ K₄] {p : ℕ} [Fact p.Prime] [CharP K₀ p] [IsGalois K₀ K₄]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4)
    (φ : Gal(K₄/K₀) ≃* TenthP4Group p) {x₁ x₂ x₃ : K₄} {β₂ : K₀}
    (hJ₂ : K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯ = IntermediateField.fixedField
      (Subgroup.closure {φ.symm (.σ₄ p), φ.symm (.σ₂ p)}))
    (hK₃ : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ = IntermediateField.fixedField
      (Subgroup.zpowers (φ.symm (.σ₄ p))))
    (hσ₁x₁ : (φ.symm (.σ₁ p)) x₁ - x₁ = 1)
    (hσ₂x₂ : (φ.symm (.σ₂ p)) x₂ - x₂ = 1)
    (hσ₁x₂ : (φ.symm (.σ₁ p)) x₂ - x₂ = 0)
    (hσ₁x₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      (φ.symm (.σ₁ p)) x₃ - x₃ = wittC₁Eval p x₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    ∃ (x₄ : K₄) (β₄ : K₀),
      IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
      (φ.symm (.σ₄ p)) x₄ - x₄ = 1 ∧
      (φ.symm (.σ₂ p)) x₄ - x₄ = 0 ∧
      (φ.symm (.σ₁ p)) x₄ - x₄ = x₂ + wittC₂Eval p x₁ x₃ ∧
      x₄ ^ p - x₄ =
        algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄ := by
  have hp : p.Prime := Fact.out
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  let _ : FiniteDimensional K₀ K₄ := Module.finite_of_finrank_pos (hdeg ▸ pow_pos hp.pos 4)
  let g₁ : Gal(K₄/K₀) := φ.symm (.σ₁ p)
  let g₂ : Gal(K₄/K₀) := φ.symm (.σ₂ p)
  let g₄ : Gal(K₄/K₀) := φ.symm (.σ₄ p)
  have hg₁_p2 : g₁ ^ (p ^ 2) = g₄ := by
    dsimp [g₁, g₄]; rw [← map_pow, ← TenthP4Group.σ₄_def]
  have hg₄₁ : g₄ * g₁ = g₁ * g₄ := by
    dsimp [g₁, g₄]; rw [← map_mul, ← map_mul, TenthP4Group.σ₄_mul_σ₁]
  have hg₄₂ : g₄ * g₂ = g₂ * g₄ := by
    dsimp [g₂, g₄]; rw [← map_mul, ← map_mul, TenthP4Group.σ₄_mul_σ₂]
  have hg₂₁ : g₂ * g₁ = g₁ * g₂ * g₄ := by
    dsimp [g₁, g₂, g₄]
    rw [← map_mul, ← map_mul, ← map_mul, TenthP4Group.σ₂_mul_σ₁_eq_mul_σ₄,
      mul_assoc, TenthP4Group.σ₄_mul_σ₂, ← mul_assoc]
  let H₄₂ : Subgroup Gal(K₄/K₀) := Subgroup.closure {g₄, g₂}
  have hH₄₂_norm : H₄₂.Normal := normal_closure_symm_σ₄_σ₂ φ
  have hH₄₂_card : Nat.card H₄₂ = p ^ 2 := natCard_closure_symm_σ₄_σ₂ φ
  -- Step 1: Construct initial `x₄₀` from `Subgroup.zpowers g₂ ≤ H₄₂` with generator `g₄`.
  have hz₂_le : Subgroup.zpowers g₂ ≤ H₄₂ :=
    Subgroup.zpowers_le.mpr
      (Subgroup.subset_closure (Set.mem_insert_of_mem g₄ (Set.mem_singleton g₂)))
  have hz₂_comm : ∀ m ∈ H₄₂, m * g₂ = g₂ * m := by
    intro m hm
    induction hm using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hg₄₂
      · rw [Set.mem_singleton_iff.mp hx]
    | one => simp
    | mul u v _ _ ihu ihv => rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
    | inv u _ ihu =>
      calc u⁻¹ * g₂ = u⁻¹ * (g₂ * u) * u⁻¹ := by simp [mul_assoc]
        _ = u⁻¹ * (u * g₂) * u⁻¹ := by rw [ihu]
        _ = g₂ * u⁻¹ := by simp
  have hz₂_norm : ∀ n ∈ Subgroup.zpowers g₂, ∀ m ∈ H₄₂, m * n * m⁻¹ ∈ Subgroup.zpowers g₂ := by
    intro n hn m hm
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hc : m * g₂ ^ k = g₂ ^ k * m := (Commute.zpow_right (hz₂_comm m hm) k).eq
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    exact Subgroup.zpow_mem_zpowers g₂ k
  have hH₄₂_gen : H₄₂ = Subgroup.closure (insert g₄ (Subgroup.zpowers g₂ : Set Gal(K₄/K₀))) := by
    rw [Set.insert_eq, Subgroup.closure_union, Subgroup.zpowers_eq_closure, Subgroup.closure_eq,
      ← Subgroup.closure_union, Set.singleton_union]
  have hH₄₂_card_mul : Nat.card H₄₂ = p * Nat.card (Subgroup.zpowers g₂) := by
    rw [hH₄₂_card, natCard_zpowers_symm_σ₂_tenth φ, sq]
  obtain ⟨x₄₀, hx₄₀_fix₂_mem, -, hg₄x₄₀, -, -⟩ :=
    exists_fixedField_artinSchreier_gen hz₂_le hz₂_norm
      (Subgroup.subset_closure (Set.mem_insert g₄ _)) hH₄₂_gen hH₄₂_card_mul
  have hg₂x₄₀ : g₂ x₄₀ = x₄₀ := (mem_fixedField_zpowers_iff g₂ x₄₀).mp hx₄₀_fix₂_mem
  -- Step 2: Check `K₃ ⊔ K₀⟮x₄₀⟯ = ⊤`.
  let K₃ : IntermediateField K₀ K₄ := K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯
  have hx₄₀_not_K₃ : x₄₀ ∉ K₃ := by
    dsimp [K₃]; rw [hK₃]
    refine notMem_fixedField_of_mem_of_aut_ne (Subgroup.mem_zpowers g₄) fun heq ↦ ?_
    rw [heq, sub_self] at hg₄x₄₀
    exact zero_ne_one hg₄x₄₀
  have hx₄₀_wp_K₃ : x₄₀ ^ p - x₄₀ ∈ K₃ := by
    dsimp [K₃]; rw [hK₃, mem_fixedField_zpowers_iff]
    have hdiff := aut_sub_pow_sub_self p g₄ x₄₀
    rw [hg₄x₄₀, one_pow, sub_self, sub_eq_zero] at hdiff
    exact hdiff
  have hdeg_K₃ : Module.finrank K₀ K₃ = p ^ 3 := by
    have hmul := Module.finrank_mul_finrank K₀ K₃ K₄
    have hcard_K₃ : Module.finrank K₃ K₄ = p := by
      have heq : Module.finrank ↥(IntermediateField.fixedField (Subgroup.zpowers g₄)) K₄ =
          Nat.card (Subgroup.zpowers g₄) := IntermediateField.finrank_fixedField_eq_card _
      rw [← hK₃] at heq
      exact heq.trans (natCard_zpowers_symm_σ₄ φ)
    rw [hcard_K₃, hdeg] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans (by ring))
  have htop_x₄₀ : K₃ ⊔ K₀⟮x₄₀⟯ = ⊤ := by
    have hfin : Module.finrank K₀ (K₃ ⊔ K₀⟮x₄₀⟯).toSubmodule = Module.finrank K₀ K₄ := by
      change Module.finrank K₀ ↥(K₃ ⊔ K₀⟮x₄₀⟯) = Module.finrank K₀ K₄
      rw [finrank_sup_adjoin_eq_mul_of_notMem K₃ hx₄₀_wp_K₃ hx₄₀_not_K₃, hdeg_K₃, hdeg]
      ring
    exact intermediateField_eq_of_toSubmodule_eq_tenth (Submodule.eq_top_of_finrank_eq hfin)
  -- Step 3: Adjust `x₄₀` by `j₂ ∈ J₂` using cyclic additive Hilbert 90 on `J₂ / K₀`.
  let A : K₄ := g₁ x₄₀ - x₄₀
  have hg₄A : g₄ A = A :=
    aut_sub_comm_of_comm hg₄₁ (by rw [hg₄x₄₀, map_one])
  have hg₂A : g₂ A - A = 1 :=
    aut_sub_aut_sub_of_mul_eq hg₂₁ (eq_add_of_sub_eq' hg₄x₄₀) (map_one g₁) (map_one g₂)
      (by rw [hg₂x₄₀, sub_self, map_zero])
  have hx₁_H₄₂ : x₁ ∈ IntermediateField.fixedField H₄₂ :=
    hJ₂ ▸ (le_sup_left : K₀⟮x₁⟯ ≤ K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯) (IntermediateField.mem_adjoin_simple_self K₀ x₁)
  have hx₃_H₄₂ : x₃ ∈ IntermediateField.fixedField H₄₂ :=
    hJ₂ ▸ (le_sup_right : K₀⟮x₃⟯ ≤ K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯)
      (IntermediateField.mem_adjoin_simple_self K₀ x₃)
  have hx₁_fix : g₄ x₁ = x₁ ∧ g₂ x₁ = x₁ := by
    have hall := (mem_fixedField_closure_iff {g₄, g₂} x₁).mp hx₁_H₄₂
    exact ⟨hall g₄ (Set.mem_insert g₄ _),
      hall g₂ (Set.mem_insert_of_mem g₄ (Set.mem_singleton g₂))⟩
  have hx₃_fix : g₄ x₃ = x₃ ∧ g₂ x₃ = x₃ := by
    have hall := (mem_fixedField_closure_iff {g₄, g₂} x₃).mp hx₃_H₄₂
    exact ⟨hall g₄ (Set.mem_insert g₄ _),
      hall g₂ (Set.mem_insert_of_mem g₄ (Set.mem_singleton g₂))⟩
  have hg₄x₂ : g₄ x₂ = x₂ := by
    have hx₂_K₃ : x₂ ∈ IntermediateField.fixedField (Subgroup.zpowers g₄) :=
      hK₃ ▸ (le_sup_left : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ≤ K₃)
        ((le_sup_right : K₀⟮x₂⟯ ≤ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯) (IntermediateField.mem_adjoin_simple_self K₀ x₂))
    exact (mem_fixedField_zpowers_iff g₄ x₂).mp hx₂_K₃
  let u : K₄ := A - x₂ - wittC₂Eval p x₁ x₃
  have hu_H₄₂ : u ∈ IntermediateField.fixedField H₄₂ := by
    rw [mem_fixedField_closure_iff]
    intro τ hτ
    rcases Set.mem_insert_iff.mp hτ with rfl | hτ
    · have hw : g₄ (wittC₂Eval p x₁ x₃) = wittC₂Eval p x₁ x₃ := by
        change g₄.toRingHom (wittC₂Eval p x₁ x₃) = _
        rw [map_wittC₂Eval p g₄.toRingHom]
        change wittC₂Eval p (g₄ x₁) (g₄ x₃) = _
        rw [hx₁_fix.1, hx₃_fix.1]
      simp only [u, map_sub, hg₄A, hg₄x₂, hw]
    · rw [Set.mem_singleton_iff.mp hτ]
      have hw : g₂ (wittC₂Eval p x₁ x₃) = wittC₂Eval p x₁ x₃ := by
        change g₂.toRingHom (wittC₂Eval p x₁ x₃) = _
        rw [map_wittC₂Eval p g₂.toRingHom]
        change wittC₂Eval p (g₂ x₁) (g₂ x₃) = _
        rw [hx₁_fix.2, hx₃_fix.2]
      have hg₂x₂_eq : g₂ x₂ = x₂ + 1 := eq_add_of_sub_eq' hσ₂x₂
      simp only [u, map_sub, eq_add_of_sub_eq' hg₂A, hg₂x₂_eq, hw]
      ring
  have htop_gen : (⊤ : Subgroup Gal(K₄/K₀)) =
      Subgroup.closure (insert g₁ (H₄₂ : Set Gal(K₄/K₀))) :=
    (closure_insert_σ₁_closure_σ₄_σ₂ φ).symm
  have hquot_card : Nat.card (⊤ : Subgroup Gal(K₄/K₀)) / Nat.card H₄₂ = p ^ 2 := by
    rw [Subgroup.card_top, Nat.card_congr φ.toEquiv, TenthP4Group.natCard, hH₄₂_card]
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    rw [show p ^ 4 = p ^ 2 * p ^ 2 by ring, Nat.mul_div_cancel _ hp2_pos]
  have hsum_u : ∑ j ∈ Finset.range (Nat.card (⊤ : Subgroup Gal(K₄/K₀)) / Nat.card H₄₂),
      (g₁ ^ j) u = 0 := by
    rw [hquot_card]
    have hsumA : ∑ j ∈ Finset.range (p ^ 2), (g₁ ^ j) A = 1 := by
      dsimp [A]
      rw [sum_range_pow_aut_sub, hg₁_p2, hg₄x₄₀]
    have hg₁x₂ : g₁ x₂ = x₂ := sub_eq_zero.mp hσ₁x₂
    have hsum_x₂ : ∑ j ∈ Finset.range (p ^ 2), (g₁ ^ j) x₂ = 0 := by
      have hpow (j : ℕ) : (g₁ ^ j) x₂ = x₂ := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hg₁x₂]
      have hp2_zero : ((p ^ 2 : ℕ) : K₄) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero K₄ p, zero_pow (by decide)]
      rw [Finset.sum_congr rfl fun j _ ↦ hpow j, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hp2_zero, zero_mul]
    have hsum_C₂ : ∑ j ∈ Finset.range (p ^ 2), (g₁ ^ j) (wittC₂Eval p x₁ x₃) = 1 :=
      sum_pow_aut_wittC₂Eval_eq_one g₁ hσ₁x₁ hσ₁x₃
    have hexp : ∑ j ∈ Finset.range (p ^ 2), (g₁ ^ j) u =
        (∑ j ∈ Finset.range (p ^ 2), (g₁ ^ j) A) -
          (∑ j ∈ Finset.range (p ^ 2), (g₁ ^ j) x₂) -
          (∑ j ∈ Finset.range (p ^ 2), (g₁ ^ j) (wittC₂Eval p x₁ x₃)) := by
      simp only [u, map_sub, Finset.sum_sub_distrib]
    rw [hexp, hsumA, hsum_x₂, hsum_C₂]
    ring
  obtain ⟨j₂, hj₂_H₄₂, hg₁j₂⟩ := exists_mem_fixedField_aut_sub_eq
    (le_top : H₄₂ ≤ ⊤) (fun n hn m _ ↦ hH₄₂_norm.conj_mem n hn m)
    (Subgroup.mem_top g₁) htop_gen hu_H₄₂ hsum_u
  have hj₂_fix : g₄ j₂ = j₂ ∧ g₂ j₂ = j₂ := by
    have hall := (mem_fixedField_closure_iff {g₄, g₂} j₂).mp hj₂_H₄₂
    exact ⟨hall g₄ (Set.mem_insert g₄ _),
      hall g₂ (Set.mem_insert_of_mem g₄ (Set.mem_singleton g₂))⟩
  let x₄ : K₄ := x₄₀ - j₂
  have hj₂_K₃ : j₂ ∈ K₃ := by
    have hle : K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯ ≤ K₃ :=
      sup_le ((le_sup_left : K₀⟮x₁⟯ ≤ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯).trans le_sup_left) le_sup_right
    exact hle (hJ₂.symm ▸ hj₂_H₄₂)
  have htop_x₄ : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ := by
    rw [← sup_adjoin_four_eq_adjoin,
      show K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯ = K₃ ⊔ K₀⟮x₄₀ - j₂⟯ from rfl,
      sup_adjoin_simple_sub_of_mem x₄₀ hj₂_K₃, htop_x₄₀]
  have hg₄x₄ : g₄ x₄ - x₄ = 1 := by
    dsimp [x₄]
    rw [map_sub, hj₂_fix.1]
    linear_combination hg₄x₄₀
  have hg₂x₄ : g₂ x₄ - x₄ = 0 := by
    dsimp [x₄]
    rw [map_sub, hg₂x₄₀, hj₂_fix.2, sub_self]
  have hg₁x₄ : g₁ x₄ - x₄ = x₂ + wittC₂Eval p x₁ x₃ := by
    have hcalc : g₁ x₄ - x₄ = A - (g₁ j₂ - j₂) := by dsimp [x₄, A]; rw [map_sub]; ring
    rw [hcalc, hg₁j₂]
    dsimp [u]
    ring
  -- Step 4: Show `(x₄ ^ p - x₄) - target ∈ ⊥` by invariance under `g₁` and `g₂`.
  let target : K₄ := algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃
  have hbot_mem : (x₄ ^ p - x₄) - target ∈ (⊥ : IntermediateField K₀ K₄) := by
    rw [← IsGalois.fixedField_top,
      mem_fixedField_of_eq_closure_iff (closure_symm_σ₁_σ₂ φ).symm]
    intro τ hτ
    rcases Set.mem_insert_iff.mp hτ with rfl | hτ
    · -- Invariance under `g₁`
      have hg₁D₂ : g₁ (wittD₂Eval p x₁ x₃) - wittD₂Eval p x₁ x₃ =
          (wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃ :=
        (wp_wittC₂Eval_eq_sub_wittD₂Eval g₁ hσ₁x₁ hσ₁x₃).symm
      have hB : g₁ (x₄ ^ p - x₄) - (x₄ ^ p - x₄) =
          algebraMap K₀ K₄ β₂ + ((wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃) := by
        rw [aut_sub_pow_sub_self p g₁ x₄, hg₁x₄, add_pow_char]
        have hlin :
            x₂ ^ p + (wittC₂Eval p x₁ x₃) ^ p - (x₂ + wittC₂Eval p x₁ x₃) =
              (x₂ ^ p - x₂) + ((wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃) := by ring
        rw [hlin, hwp₂]
      have hT : g₁ target - target =
          algebraMap K₀ K₄ β₂ + ((wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃) := by
        dsimp [target]
        rw [map_add, map_mul, g₁.commutes β₂, eq_add_of_sub_eq' hσ₁x₁, eq_add_of_sub_eq' hg₁D₂]
        ring
      rw [map_sub]
      linear_combination hB - hT
    · -- Invariance under `g₂`
      rw [Set.mem_singleton_iff.mp hτ]
      have hB : g₂ (x₄ ^ p - x₄) = x₄ ^ p - x₄ := by
        have h := aut_sub_pow_sub_self p g₂ x₄
        rw [hg₂x₄, zero_pow hp.ne_zero, sub_self, sub_eq_zero] at h
        exact h
      have hT : g₂ target = target := by
        dsimp [target]
        have hw : g₂ (wittD₂Eval p x₁ x₃) = wittD₂Eval p x₁ x₃ := by
          change g₂.toRingHom (wittD₂Eval p x₁ x₃) = _
          rw [map_wittD₂Eval p g₂.toRingHom]
          change wittD₂Eval p (g₂ x₁) (g₂ x₃) = _
          rw [hx₁_fix.2, hx₃_fix.2]
        rw [map_add, map_mul, g₂.commutes β₂, hx₁_fix.2, hw]
      rw [map_sub, hB, hT]
  obtain ⟨β₄, hβ₄⟩ := IntermediateField.mem_bot.mp hbot_mem
  refine ⟨x₄, β₄, htop_x₄, hg₄x₄, hg₂x₄, hg₁x₄, ?_⟩
  dsimp [target] at hβ₄
  linear_combination -hβ₄

/-- Forward direction of the degree-$p^4$ Artin–Schreier classification for $H$: every Galois
extension $K_4 / K_0$ of degree $p^4$ in prime characteristic $p$ with Galois group isomorphism
$\varphi : \mathrm{Gal}(K_4 / K_0) \simeq_* H$ admits generators $x_1, x_2, x_3, x_4 \in K_4$ and
constants $\beta_1, \beta_2, \beta_3, \beta_4 \in K_0$ realizing the fixed-field lattice, the
canonical generator shifts, $K_4 = K_0(x_1, x_2, x_3, x_4)$, and the four Artin–Schreier equations
defined by $D_1$ and $D_2$. -/
theorem theorem_3_3_forward {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] [CharP K₀ p] [IsGalois K₀ K₄]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4) (φ : Gal(K₄/K₀) ≃* TenthP4Group p) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    ∃ (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
      K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯ = IntermediateField.fixedField
        (Subgroup.closure {φ.symm (.σ₄ p), φ.symm (.σ₂ p)}) ∧
      K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ = IntermediateField.fixedField
        (Subgroup.zpowers (φ.symm (.σ₄ p))) ∧
      IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
      (φ.symm (.σ₁ p)) x₁ - x₁ = 1 ∧
      (φ.symm (.σ₂ p)) x₁ = x₁ ∧
      (φ.symm (.σ₃ p)) x₁ = x₁ ∧
      (φ.symm (.σ₄ p)) x₁ = x₁ ∧
      (φ.symm (.σ₁ p)) x₂ - x₂ = 0 ∧
      (φ.symm (.σ₂ p)) x₂ - x₂ = 1 ∧
      (φ.symm (.σ₃ p)) x₂ = x₂ ∧
      (φ.symm (.σ₄ p)) x₂ = x₂ ∧
      (φ.symm (.σ₁ p)) x₃ - x₃ = wittC₁Eval p x₁ ∧
      (φ.symm (.σ₂ p)) x₃ - x₃ = 0 ∧
      (φ.symm (.σ₃ p)) x₃ - x₃ = 1 ∧
      (φ.symm (.σ₄ p)) x₃ = x₃ ∧
      (φ.symm (.σ₁ p)) x₄ - x₄ = x₂ + wittC₂Eval p x₁ x₃ ∧
      (φ.symm (.σ₂ p)) x₄ - x₄ = 0 ∧
      (φ.symm (.σ₄ p)) x₄ - x₄ = 1 ∧
      x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧ x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
      x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
      x₄ ^ p - x₄ = algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄ := by
  have hp : p.Prime := Fact.out
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  let _ : FiniteDimensional K₀ K₄ := Module.finite_of_finrank_pos (hdeg ▸ pow_pos hp.pos 4)
  let g₁ : Gal(K₄/K₀) := φ.symm (.σ₁ p)
  let g₂ : Gal(K₄/K₀) := φ.symm (.σ₂ p)
  let g₃ : Gal(K₄/K₀) := φ.symm (.σ₃ p)
  let g₄ : Gal(K₄/K₀) := φ.symm (.σ₄ p)
  -- Step 1: Descend to `K₃ := fixedField (zpowers g₄)` and identify `Gal(K₃/K₀)` with
  -- `DegreeP3Group p 0 1`.
  let N₄ : Subgroup Gal(K₄/K₀) := Subgroup.zpowers g₄
  let _ : N₄.Normal := normal_zpowers_symm_σ₄ φ
  let K₃ : IntermediateField K₀ K₄ := IntermediateField.fixedField N₄
  let _ : CharP K₃ p := charP_of_injective_algebraMap (algebraMap K₀ K₃).injective p
  have hdeg_K₃ : Module.finrank K₀ K₃ = p ^ 3 := by
    have hmul := Module.finrank_mul_finrank K₀ K₃ K₄
    rw [IntermediateField.finrank_fixedField_eq_card N₄, natCard_zpowers_symm_σ₄ φ, hdeg] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans (by ring))
  let M₄ : Subgroup (TenthP4Group p) := Subgroup.zpowers (.σ₄ p)
  let qFwd : (Gal(K₄/K₀) ⧸ N₄) →* (TenthP4Group p ⧸ M₄) :=
    QuotientGroup.lift N₄ ((QuotientGroup.mk' M₄).comp φ.toMonoidHom) (by
      intro σ hσ
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_zpow,
        φ.apply_symm_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.zpow_mem_zpowers _ m)
  let qBwd : (TenthP4Group p ⧸ M₄) →* (Gal(K₄/K₀) ⧸ N₄) :=
    QuotientGroup.lift M₄ ((QuotientGroup.mk' N₄).comp φ.symm.toMonoidHom) (by
      intro h hh
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_zpow,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.zpow_mem_zpowers _ m)
  let qCongr : (Gal(K₄/K₀) ⧸ N₄) ≃* (TenthP4Group p ⧸ M₄) :=
    MonoidHom.toMulEquiv qFwd qBwd
      (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun σ ↦ by
        change QuotientGroup.mk (φ.symm (φ σ)) = QuotientGroup.mk σ
        rw [φ.symm_apply_apply]))
      (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun h ↦ by
        change QuotientGroup.mk (φ (φ.symm h)) = QuotientGroup.mk h
        rw [φ.apply_symm_apply]))
  let φ₃ : Gal(K₃/K₀) ≃* DegreeP3Group p 0 1 :=
    ((IsGalois.normalAutEquivQuotient N₄).symm.trans qCongr).trans
      (TenthP4Group.quotientZPowersσ₄MulEquiv p)
  have hφ₃_symm (u : TenthP4Group p) (v : DegreeP3Group p 0 1)
      (huv : TenthP4Group.quotientZPowersσ₄MulEquiv p (QuotientGroup.mk u) = v) (z : K₃) :
      K₃.val (φ₃.symm v z) = (φ.symm u) (K₃.val z) := by
    have hsymm : (TenthP4Group.quotientZPowersσ₄MulEquiv p).symm v = QuotientGroup.mk u := by
      rw [← huv, MulEquiv.symm_apply_apply]
    have heq : φ₃.symm v = AlgEquiv.restrictNormalHom K₃ (φ.symm u) := by
      dsimp [φ₃]
      rw [hsymm]
      rfl
    rw [heq]
    exact AlgEquiv.restrictNormal_commutes (φ.symm u) K₃ z
  have hφ₃_σ₁ (z : K₃) : K₃.val (φ₃.symm (.σ₁ p 0 1) z) = g₁ (K₃.val z) :=
    hφ₃_symm (.σ₁ p) (.σ₁ p 0 1) (TenthP4Group.quotientZPowersσ₄MulEquiv_mk_σ₁ p) z
  have hφ₃_σ₂ (z : K₃) : K₃.val (φ₃.symm (.σ₂ p 0 1) z) = g₂ (K₃.val z) :=
    hφ₃_symm (.σ₂ p) (.σ₂ p 0 1) (TenthP4Group.quotientZPowersσ₄MulEquiv_mk_σ₂ p) z
  have hφ₃_σ₃ (z : K₃) : K₃.val (φ₃.symm (.σ₃ p 0 1) z) = g₃ (K₃.val z) :=
    hφ₃_symm (.σ₃ p) (.σ₃ p 0 1) (TenthP4Group.quotientZPowersσ₄MulEquiv_mk_σ₃ p) z
  -- Step 2: Apply the degree-`p ^ 3` classification (`a₀ = 0`, `a₁ = 1`) to `K₃ / K₀`.
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨x₁', x₂', x₃', β₁, β₂, β₃, -, -, htop₃, hσ₁x₁', hg₂x₁', hg₃x₁', hσ₁x₂', hσ₂x₂',
      hg₃x₂', hg₃x₃', hg₂x₃', hg₁x₃', hwp₁', hwp₂', hwp₃'⟩ :=
    proposition_2_2_forward hdeg_K₃ φ₃
  let x₁ : K₄ := K₃.val x₁'
  let x₂ : K₄ := K₃.val x₂'
  let x₃ : K₄ := K₃.val x₃'
  have hg₄x₁ : g₄ x₁ = x₁ := (mem_fixedField_zpowers_iff g₄ x₁).mp x₁'.2
  have hg₄x₂ : g₄ x₂ = x₂ := (mem_fixedField_zpowers_iff g₄ x₂).mp x₂'.2
  have hg₄x₃ : g₄ x₃ = x₃ := (mem_fixedField_zpowers_iff g₄ x₃).mp x₃'.2
  have hσ₁x₁ : g₁ x₁ - x₁ = 1 := by
    have h := congrArg K₃.val hσ₁x₁'
    rwa [map_sub, map_one, hφ₃_σ₁] at h
  have hg₂x₁ : g₂ x₁ = x₁ := by
    have h := congrArg K₃.val hg₂x₁'
    rwa [hφ₃_σ₂] at h
  have hg₃x₁ : g₃ x₁ = x₁ := by
    have h := congrArg K₃.val hg₃x₁'
    rwa [hφ₃_σ₃] at h
  have hσ₁x₂ : g₁ x₂ - x₂ = 0 := by
    have h := congrArg K₃.val hσ₁x₂'
    rwa [map_sub, map_zero, hφ₃_σ₁] at h
  have hσ₂x₂ : g₂ x₂ - x₂ = 1 := by
    have h := congrArg K₃.val hσ₂x₂'
    rwa [map_sub, map_one, hφ₃_σ₂] at h
  have hg₃x₂ : g₃ x₂ = x₂ := by
    have h := congrArg K₃.val hg₃x₂'
    rwa [hφ₃_σ₃] at h
  have hg₃x₃ : g₃ x₃ - x₃ = 1 := by
    have h := congrArg K₃.val hg₃x₃'
    rwa [map_sub, map_one, hφ₃_σ₃] at h
  have hg₂x₃ : g₂ x₃ - x₃ = 0 := by
    have h := congrArg K₃.val hg₂x₃'
    rwa [map_sub, map_zero, hφ₃_σ₂] at h
  have hσ₁x₃ : g₁ x₃ - x₃ = wittC₁Eval p x₁ := by
    have h := congrArg K₃.val hg₁x₃'
    have hz0 : K₃.val (ZMod.cast (0 : ZMod p) : K₃) = 0 := by
      change K₃.val.toRingHom (ZMod.cast (0 : ZMod p) : K₃) = 0
      rw [RingHom.map_zmodCast, ZMod.cast_zero]
    have hz1 : K₃.val (ZMod.cast (1 : ZMod p) : K₃) = 1 := by
      change K₃.val.toRingHom (ZMod.cast (1 : ZMod p) : K₃) = 1
      rw [RingHom.map_zmodCast, ZMod.cast_one (h := dvd_rfl)]
    have hwc1 : K₃.val (wittC₁Eval p x₁') = wittC₁Eval p x₁ :=
      map_wittC₁Eval p K₃.val.toRingHom x₁'
    rw [map_sub, map_add, map_mul, map_mul, hφ₃_σ₁, hz0, hz1, hwc1, zero_mul, one_mul,
      zero_add] at h
    exact h
  have hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ := by
    have h := congrArg K₃.val hwp₁'
    rwa [map_sub, map_pow, K₃.val.commutes] at h
  have hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ := by
    have h := congrArg K₃.val hwp₂'
    rwa [map_sub, map_pow, K₃.val.commutes] at h
  have hwp₃ : x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ := by
    have h := congrArg K₃.val hwp₃'
    have hz0 : K₃.val (ZMod.cast (0 : ZMod p) : K₃) = 0 := by
      change K₃.val.toRingHom (ZMod.cast (0 : ZMod p) : K₃) = 0
      rw [RingHom.map_zmodCast, ZMod.cast_zero]
    have hz1 : K₃.val (ZMod.cast (1 : ZMod p) : K₃) = 1 := by
      change K₃.val.toRingHom (ZMod.cast (1 : ZMod p) : K₃) = 1
      rw [RingHom.map_zmodCast, ZMod.cast_one (h := dvd_rfl)]
    have hwd1 : K₃.val (wittD₁Eval p x₁') = wittD₁Eval p x₁ :=
      map_wittD₁Eval p K₃.val.toRingHom x₁'
    rw [map_sub, map_pow, map_add, map_add, map_mul, map_mul, map_mul,
      hz0, hz1, hwd1, K₃.val.commutes β₃, zero_mul, zero_mul, one_mul, zero_add] at h
    exact h
  -- Step 3: Identify `K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ = K₃` and `K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯ = fixedField {g₄, g₂}`.
  have hK₃ : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ = K₃ := by
    rw [sup_adjoin_three_eq_adjoin]
    have hmap := congrArg (IntermediateField.map K₃.val) htop₃
    have himg : K₃.val '' ({x₁', x₂', x₃'} : Set K₃) = ({x₁, x₂, x₃} : Set K₄) := by
      simp [Set.image_insert_eq, x₁, x₂, x₃]
    rw [IntermediateField.adjoin_map, himg] at hmap
    refine hmap.trans ?_
    ext z
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and, coe_val]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  have hJ₂ : K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯ = IntermediateField.fixedField (Subgroup.closure {g₄, g₂}) := by
    have hg₂x₃_eq : g₂ x₃ = x₃ := sub_eq_zero.mp hg₂x₃
    have hx₁_mem : x₁ ∈ IntermediateField.fixedField (Subgroup.closure {g₄, g₂}) := by
      rw [mem_fixedField_closure_iff]
      intro τ hτ
      rcases Set.mem_insert_iff.mp hτ with rfl | hτ
      · exact hg₄x₁
      · rw [Set.mem_singleton_iff.mp hτ]; exact hg₂x₁
    have hx₃_mem : x₃ ∈ IntermediateField.fixedField (Subgroup.closure {g₄, g₂}) := by
      rw [mem_fixedField_closure_iff]
      intro τ hτ
      rcases Set.mem_insert_iff.mp hτ with rfl | hτ
      · exact hg₄x₃
      · rw [Set.mem_singleton_iff.mp hτ]; exact hg₂x₃_eq
    have hle : K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯ ≤ IntermediateField.fixedField (Subgroup.closure {g₄, g₂}) :=
      sup_le (IntermediateField.adjoin_simple_le_iff.mpr hx₁_mem)
        (IntermediateField.adjoin_simple_le_iff.mpr hx₃_mem)
    have hx₁_wp_bot : x₁ ^ p - x₁ ∈ (⊥ : IntermediateField K₀ K₄) :=
      hwp₁ ▸ (⊥ : IntermediateField K₀ K₄).algebraMap_mem β₁
    have hx₁_not_bot : x₁ ∉ (⊥ : IntermediateField K₀ K₄) := fun hmem ↦ by
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
      rw [← hc, g₁.commutes, sub_self] at hσ₁x₁
      exact zero_ne_one hσ₁x₁
    have hdeg_K₁ : Module.finrank K₀ ↥K₀⟮x₁⟯ = p := by
      have h := finrank_sup_adjoin_eq_mul_of_notMem (⊥ : IntermediateField K₀ K₄)
        hx₁_wp_bot hx₁_not_bot
      rwa [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at h
    let x₁_K₁ : K₀⟮x₁⟯ := ⟨x₁, IntermediateField.mem_adjoin_simple_self K₀ x₁⟩
    let u₃_K₁ : K₀⟮x₁⟯ := wittD₁Eval p x₁_K₁ + algebraMap K₀ K₀⟮x₁⟯ β₃
    have hx₃_wp_K₁ : x₃ ^ p - x₃ ∈ K₀⟮x₁⟯ := by
      have hu : (u₃_K₁ : K₄) = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ := by
        change K₀⟮x₁⟯.val.toRingHom u₃_K₁ = _
        simp only [u₃_K₁, map_add, map_wittD₁Eval p K₀⟮x₁⟯.val.toRingHom]
        rfl
      rw [hwp₃, ← hu]
      exact u₃_K₁.2
    have hx₃_not_K₁ : x₃ ∉ K₀⟮x₁⟯ := fun hmem ↦ by
      have hle_fix₃ : K₀⟮x₁⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers g₃) :=
        IntermediateField.adjoin_simple_le_iff.mpr ((mem_fixedField_zpowers_iff g₃ x₁).mpr hg₃x₁)
      have hfix : g₃ x₃ = x₃ := (mem_fixedField_zpowers_iff g₃ x₃).mp (hle_fix₃ hmem)
      rw [hfix, sub_self] at hg₃x₃
      exact zero_ne_one hg₃x₃
    have hdeg_J₂ : Module.finrank K₀ (K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯).toSubmodule = p ^ 2 := by
      change Module.finrank K₀ ↥(K₀⟮x₁⟯ ⊔ K₀⟮x₃⟯) = p ^ 2
      rw [finrank_sup_adjoin_eq_mul_of_notMem K₀⟮x₁⟯ hx₃_wp_K₁ hx₃_not_K₁, hdeg_K₁, sq]
    have hdeg_fix : Module.finrank K₀
        (IntermediateField.fixedField (Subgroup.closure {g₄, g₂})).toSubmodule = p ^ 2 := by
      change Module.finrank K₀ ↥(IntermediateField.fixedField (Subgroup.closure {g₄, g₂})) = p ^ 2
      have hmul := Module.finrank_mul_finrank K₀
        ↥(IntermediateField.fixedField (Subgroup.closure {g₄, g₂})) K₄
      rw [IntermediateField.finrank_fixedField_eq_card, natCard_closure_symm_σ₄_σ₂ φ, hdeg] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (hmul.trans (by ring))
    exact intermediateField_eq_of_toSubmodule_eq_tenth
      (Submodule.eq_of_le_of_finrank_eq hle (hdeg_J₂.trans hdeg_fix.symm))
  -- Step 4: Construct `x₄` and `β₄` via `theorem_3_3_forward_of_generators`.
  obtain ⟨x₄, β₄, htop₄, hg₄x₄, hg₂x₄, hg₁x₄, hwp₄⟩ :=
    theorem_3_3_forward_of_generators hdeg φ hJ₂ hK₃ hσ₁x₁ hσ₂x₂ hσ₁x₂ hσ₁x₃ hwp₂
  exact ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, hJ₂, hK₃, htop₄,
    hσ₁x₁, hg₂x₁, hg₃x₁, hg₄x₁, hσ₁x₂, hσ₂x₂, hg₃x₂, hg₄x₂,
    hσ₁x₃, hg₂x₃, hg₃x₃, hg₄x₃, hg₁x₄, hg₂x₄, hg₄x₄, hwp₁, hwp₂, hwp₃, hwp₄⟩

/-! ### 4. Converse Direction of the Degree-$p^4$ Classification for $H$ -/

/-- Generator-explicit converse of the degree-$p^4$ Artin–Schreier classification for $H$: if
$K_4 = K_0(x_1, x_2, x_3, x_4)$ has degree $p^4$ over $K_0$ in prime characteristic $p$ and
$x_1, x_2, x_3, x_4$ satisfy the four Artin–Schreier equations defined by $D_1$ and $D_2$ with
constants $\beta_1, \beta_2, \beta_3, \beta_4 \in K_0$, then $K_4 / K_0$ is Galois and admits an
isomorphism $\varphi : \mathrm{Gal}(K_4 / K_0) \simeq_* H$ whose inverse sends
$\sigma_1, \sigma_2, \sigma_3, \sigma_4$ to automorphisms with the prescribed actions on
$x_1, x_2, x_3, x_4$. -/
theorem theorem_3_3_converse_with_generators {K₀ K₄ : Type*} [Field K₀] [Field K₄]
    [Algebra K₀ K₄] {p : ℕ} [Fact p.Prime] [CharP K₀ p]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4)
    {x₁ x₂ x₃ x₄ : K₄} {β₁ β₂ β₃ β₄ : K₀}
    (htop : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂)
    (hwp₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃)
    (hwp₄ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₄ ^ p - x₄ =
        algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    IsGalois K₀ K₄ ∧
      ∃ φ : Gal(K₄/K₀) ≃* TenthP4Group p,
        (φ.symm (.σ₁ p)) x₁ = x₁ + 1 ∧
        (φ.symm (.σ₁ p)) x₂ = x₂ ∧
        (φ.symm (.σ₁ p)) x₃ = x₃ + wittC₁Eval p x₁ ∧
        (φ.symm (.σ₁ p)) x₄ = x₄ + x₂ + wittC₂Eval p x₁ x₃ ∧
        (φ.symm (.σ₂ p)) x₁ = x₁ ∧
        (φ.symm (.σ₂ p)) x₂ = x₂ + 1 ∧
        (φ.symm (.σ₂ p)) x₃ = x₃ ∧
        (φ.symm (.σ₂ p)) x₄ = x₄ ∧
        (φ.symm (.σ₃ p)) x₁ = x₁ ∧
        (φ.symm (.σ₃ p)) x₂ = x₂ ∧
        (φ.symm (.σ₃ p)) x₃ = x₃ + 1 ∧
        (φ.symm (.σ₄ p)) x₁ = x₁ ∧
        (φ.symm (.σ₄ p)) x₂ = x₂ ∧
        (φ.symm (.σ₄ p)) x₃ = x₃ ∧
        (φ.symm (.σ₄ p)) x₄ = x₄ + 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3_pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have : NeZero (p ^ 3) := ⟨hp3_pos.ne'⟩
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  let K₁ : IntermediateField K₀ K₄ := K₀⟮x₁⟯
  let K₂ : IntermediateField K₀ K₄ := K₁ ⊔ K₀⟮x₂⟯
  let K₃ : IntermediateField K₀ K₄ := K₂ ⊔ K₀⟮x₃⟯
  let J₂ : IntermediateField K₀ K₄ := K₁ ⊔ K₀⟮x₃⟯
  let _ : CharP K₁ p := charP_of_injective_algebraMap (algebraMap K₀ K₁).injective p
  let _ : CharP K₂ p := charP_of_injective_algebraMap (algebraMap K₀ K₂).injective p
  let _ : CharP K₃ p := charP_of_injective_algebraMap (algebraMap K₀ K₃).injective p
  let _ : CharP J₂ p := charP_of_injective_algebraMap (algebraMap K₀ J₂).injective p
  have htop_sup : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯ = ⊤ :=
    (sup_adjoin_four_eq_adjoin x₁ x₂ x₃ x₄).trans htop
  have hx₁_wp_bot : x₁ ^ p - x₁ ∈ (⊥ : IntermediateField K₀ K₄) :=
    hwp₁ ▸ (⊥ : IntermediateField K₀ K₄).algebraMap_mem β₁
  have hx₂_wp_K₁ : x₂ ^ p - x₂ ∈ K₁ := hwp₂ ▸ K₁.algebraMap_mem β₂
  let x₁_K₁ : K₁ := ⟨x₁, IntermediateField.mem_adjoin_simple_self K₀ x₁⟩
  let u₃_K₁ : K₁ := wittD₁Eval p x₁_K₁ + algebraMap K₀ K₁ β₃
  have hu₃_K₁_val : (u₃_K₁ : K₄) = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ := by
    change K₁.val.toRingHom u₃_K₁ = _
    simp only [u₃_K₁, map_add, map_wittD₁Eval p K₁.val.toRingHom]
    rfl
  have hx₃_wp_K₁ : x₃ ^ p - x₃ ∈ K₁ := by
    rw [hwp₃, ← hu₃_K₁_val]
    exact u₃_K₁.2
  have hx₃_wp_K₂ : x₃ ^ p - x₃ ∈ K₂ := (le_sup_left : K₁ ≤ K₂) hx₃_wp_K₁
  let x₁_J₂ : J₂ := ⟨x₁, (le_sup_left : K₁ ≤ J₂) (IntermediateField.mem_adjoin_simple_self K₀ x₁)⟩
  let x₃_J₂ : J₂ :=
    ⟨x₃, (le_sup_right : K₀⟮x₃⟯ ≤ J₂) (IntermediateField.mem_adjoin_simple_self K₀ x₃)⟩
  let u₄_J₂ : J₂ := algebraMap K₀ J₂ β₂ * x₁_J₂ + wittD₂Eval p x₁_J₂ x₃_J₂ + algebraMap K₀ J₂ β₄
  have hu₄_J₂_val : (u₄_J₂ : K₄) =
      algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄ := by
    change J₂.val.toRingHom u₄_J₂ = _
    simp only [u₄_J₂, map_add, map_mul, map_wittD₂Eval p J₂.val.toRingHom]
    rfl
  have hx₄_wp_J₂ : x₄ ^ p - x₄ ∈ J₂ := by
    rw [hwp₄, ← hu₄_J₂_val]
    exact u₄_J₂.2
  have hJ₂_le_K₃ : J₂ ≤ K₃ :=
    sup_le ((le_sup_left : K₁ ≤ K₂).trans le_sup_left) le_sup_right
  have hx₄_wp_K₃ : x₄ ^ p - x₄ ∈ K₃ := hJ₂_le_K₃ hx₄_wp_J₂
  obtain ⟨hfd, hx₁_not_bot, hx₂_not_K₁, hx₃_not_K₂, hx₄_not_K₃, hd₁, -, -⟩ :=
    artinSchreierTower4_finrank_and_notMem hx₁_wp_bot hx₂_wp_K₁ hx₃_wp_K₂ hx₄_wp_K₃ htop_sup hdeg
  -- Construct `g₂` fixing `F₁₃₄ := J₂ ⊔ K₀⟮x₄⟯` and sending `x₂ ↦ x₂ + 1`.
  let F₁₃₄ : IntermediateField K₀ K₄ := J₂ ⊔ K₀⟮x₄⟯
  have hF₁₃₄_sup_top : F₁₃₄ ⊔ K₀⟮x₂⟯ = ⊤ := by
    have hac : F₁₃₄ ⊔ K₀⟮x₂⟯ = K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯ := by
      dsimp [F₁₃₄, J₂, K₁]; ac_rfl
    exact hac.trans htop_sup
  have hx₂_wp_F₁₃₄ : x₂ ^ p - x₂ ∈ F₁₃₄ :=
    ((le_sup_left : K₁ ≤ J₂).trans le_sup_left) hx₂_wp_K₁
  have hx₂_not_F₁₃₄ : x₂ ∉ F₁₃₄ := fun hx₂_mem ↦ by
    have hF₁₃₄_eq_top : F₁₃₄ = ⊤ := by
      have hle : K₀⟮x₂⟯ ≤ F₁₃₄ := IntermediateField.adjoin_simple_le_iff.mpr hx₂_mem
      rwa [sup_of_le_left hle] at hF₁₃₄_sup_top
    have hdeg_J₂_le : Module.finrank K₀ ↥J₂ ≤ p ^ 2 := by
      calc Module.finrank K₀ ↥J₂ ≤ Module.finrank K₀ ↥K₁ * p :=
            finrank_sup_adjoin_le_mul K₁ hx₃_wp_K₁
        _ = p ^ 2 := by rw [hd₁, sq]
    have hdeg_F_le : Module.finrank K₀ ↥F₁₃₄ ≤ p ^ 3 := by
      calc Module.finrank K₀ ↥F₁₃₄ ≤ Module.finrank K₀ ↥J₂ * p :=
            finrank_sup_adjoin_le_mul J₂ hx₄_wp_J₂
        _ ≤ p ^ 2 * p := Nat.mul_le_mul_right p hdeg_J₂_le
        _ = p ^ 3 := by ring
    rw [hF₁₃₄_eq_top, IntermediateField.finrank_top', hdeg] at hdeg_F_le
    have hlt : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  obtain ⟨-, g₂, hg₂_F₁₃₄, hg₂x₂⟩ :=
    exists_aut_fixing_of_sup_adjoin_eq_top F₁₃₄ hx₂_wp_F₁₃₄ hx₂_not_F₁₃₄ hF₁₃₄_sup_top
  have hg₂x₁ : g₂ x₁ = x₁ :=
    hg₂_F₁₃₄ x₁ (((le_sup_left : K₁ ≤ J₂).trans le_sup_left)
      (IntermediateField.mem_adjoin_simple_self K₀ x₁))
  have hg₂x₃ : g₂ x₃ = x₃ :=
    hg₂_F₁₃₄ x₃ (((le_sup_right : K₀⟮x₃⟯ ≤ J₂).trans le_sup_left)
      (IntermediateField.mem_adjoin_simple_self K₀ x₃))
  have hg₂x₄ : g₂ x₄ = x₄ :=
    hg₂_F₁₃₄ x₄ ((le_sup_right : K₀⟮x₄⟯ ≤ F₁₃₄) (IntermediateField.mem_adjoin_simple_self K₀ x₄))
  -- Construct `g₁` in 4 steps (`K₀ → K₁ → K₂ → K₃ → K₄`) via `liftAutArtinSchreier`.
  -- Step `K₀ → K₁`
  have hx₁_K₁_wp : x₁_K₁ ^ p - x₁_K₁ = algebraMap K₀ K₁ β₁ :=
    K₁.val.injective (by simpa using hwp₁)
  have hx₁_K₁_not_bot : x₁_K₁ ∉ (⊥ : IntermediateField K₀ K₁) := fun hmem ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    exact hx₁_not_bot (IntermediateField.mem_bot.mpr ⟨c, congrArg K₁.val hc⟩)
  have hx₁_K₁_top : (K₀⟮x₁_K₁⟯ : IntermediateField K₀ K₁) = ⊤ :=
    IntermediateField.adjoin_adjoinSimple_gen_eq_top (F := K₀) x₁
  have hy₁_K₁_wp : (x₁_K₁ + 1) ^ p - (x₁_K₁ + 1) =
      algebraMap K₀ K₁ ((1 : Gal(K₀/K₀)) β₁) := by
    rw [add_pow_char, one_pow, add_sub_add_right_eq_sub, AlgEquiv.one_apply, hx₁_K₁_wp]
  let τ₁ : Gal(K₁/K₀) :=
    liftAutArtinSchreier hx₁_K₁_wp hx₁_K₁_not_bot hx₁_K₁_top (1 : Gal(K₀/K₀)) hy₁_K₁_wp
  have hτ₁_x₁ : τ₁ x₁_K₁ = x₁_K₁ + 1 :=
    liftAutArtinSchreier_gen hx₁_K₁_wp hx₁_K₁_not_bot hx₁_K₁_top (1 : Gal(K₀/K₀)) hy₁_K₁_wp
  -- Step `K₁ → K₂`
  let _ : Algebra K₁ K₂ := (IntermediateField.inclusion (le_sup_left : K₁ ≤ K₂)).toAlgebra
  have : IsScalarTower K₀ K₁ K₂ := IsScalarTower.of_algebraMap_eq' rfl
  let x₂_K₂ : K₂ :=
    ⟨x₂, (le_sup_right : K₀⟮x₂⟯ ≤ K₂) (IntermediateField.mem_adjoin_simple_self K₀ x₂)⟩
  let u₂_K₁ : K₁ := algebraMap K₀ K₁ β₂
  have hx₂_K₂_wp : x₂_K₂ ^ p - x₂_K₂ = algebraMap K₁ K₂ u₂_K₁ :=
    K₂.val.injective (by change x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂; exact hwp₂)
  have hx₂_K₂_not_bot : x₂_K₂ ∉ (⊥ : IntermediateField K₁ K₂) := fun hmem ↦ by
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hmem
    have hx₂_eq : x₂ = e.1 := (congrArg K₂.val he).symm
    exact hx₂_not_K₁ (hx₂_eq ▸ e.2)
  have hx₂_K₂_top : (K₁⟮x₂_K₂⟯ : IntermediateField K₁ K₂) = ⊤ :=
    adjoin_simple_sup_eq_top K₁ x₂
  have hy₂_K₂_wp : x₂_K₂ ^ p - x₂_K₂ = algebraMap K₁ K₂ (τ₁ u₂_K₁) := by
    rw [show τ₁ u₂_K₁ = u₂_K₁ from τ₁.commutes β₂, hx₂_K₂_wp]
  let τ₂ : Gal(K₂/K₀) :=
    liftAutArtinSchreier hx₂_K₂_wp hx₂_K₂_not_bot hx₂_K₂_top τ₁ hy₂_K₂_wp
  have hτ₂_x₂ : τ₂ x₂_K₂ = x₂_K₂ :=
    liftAutArtinSchreier_gen hx₂_K₂_wp hx₂_K₂_not_bot hx₂_K₂_top τ₁ hy₂_K₂_wp
  have hτ₂_alg : ∀ e : K₁, τ₂ (algebraMap K₁ K₂ e) = algebraMap K₁ K₂ (τ₁ e) :=
    liftAutArtinSchreier_algebraMap hx₂_K₂_wp hx₂_K₂_not_bot hx₂_K₂_top τ₁ hy₂_K₂_wp
  -- Step `K₂ → K₃`
  let _ : Algebra K₂ K₃ := (IntermediateField.inclusion (le_sup_left : K₂ ≤ K₃)).toAlgebra
  have : IsScalarTower K₀ K₂ K₃ := IsScalarTower.of_algebraMap_eq' rfl
  let x₃_K₃ : K₃ :=
    ⟨x₃, (le_sup_right : K₀⟮x₃⟯ ≤ K₃) (IntermediateField.mem_adjoin_simple_self K₀ x₃)⟩
  let x₁_K₃ : K₃ := algebraMap K₂ K₃ (algebraMap K₁ K₂ x₁_K₁)
  let x₂_K₃ : K₃ := algebraMap K₂ K₃ x₂_K₂
  let u₃_K₂ : K₂ := algebraMap K₁ K₂ u₃_K₁
  have hx₃_K₃_wp : x₃_K₃ ^ p - x₃_K₃ = algebraMap K₂ K₃ u₃_K₂ :=
    K₃.val.injective (by change x₃ ^ p - x₃ = (u₃_K₁ : K₄); rw [hu₃_K₁_val, hwp₃])
  have hx₃_K₃_not_bot : x₃_K₃ ∉ (⊥ : IntermediateField K₂ K₃) := fun hmem ↦ by
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hmem
    have hx₃_eq : x₃ = e.1 := (congrArg K₃.val he).symm
    exact hx₃_not_K₂ (hx₃_eq ▸ e.2)
  have hx₃_K₃_top : (K₂⟮x₃_K₃⟯ : IntermediateField K₂ K₃) = ⊤ :=
    adjoin_simple_sup_eq_top K₂ x₃
  let y₃_K₃ : K₃ := x₃_K₃ + wittC₁Eval p x₁_K₃
  have hτ₂_u₃_val : K₃.val.toRingHom (algebraMap K₂ K₃ (τ₂ u₃_K₂)) =
      wittD₁Eval p (x₁ + 1) + algebraMap K₀ K₄ β₃ := by
    rw [hτ₂_alg u₃_K₁]
    change K₁.val.toRingHom (τ₁.toRingHom u₃_K₁) = _
    simp only [u₃_K₁, map_add, map_wittD₁Eval p τ₁.toRingHom, map_wittD₁Eval p K₁.val.toRingHom]
    have hβ₃ : K₁.val.toRingHom (τ₁.toRingHom (algebraMap K₀ K₁ β₃)) = algebraMap K₀ K₄ β₃ := by
      change K₁.val (τ₁ (algebraMap K₀ K₁ β₃)) = _
      rw [τ₁.commutes β₃]; rfl
    have hx₁_val : K₁.val.toRingHom (τ₁.toRingHom x₁_K₁) = x₁ + 1 := by
      change K₁.val (τ₁ x₁_K₁) = x₁ + 1
      rw [hτ₁_x₁]; rfl
    rw [hβ₃, hx₁_val]
  have hy₃_K₃_wp : y₃_K₃ ^ p - y₃_K₃ = algebraMap K₂ K₃ (τ₂ u₃_K₂) := by
    apply K₃.val.toRingHom.injective
    rw [map_sub, map_pow, hτ₂_u₃_val]
    have hy₃_val : K₃.val.toRingHom y₃_K₃ = x₃ + wittC₁Eval p x₁ := by
      simp only [y₃_K₃, map_add, map_wittC₁Eval p K₃.val.toRingHom]
      rfl
    rw [hy₃_val, add_pow_char]
    have hexp :
        x₃ ^ p + (wittC₁Eval p x₁) ^ p - (x₃ + wittC₁Eval p x₁) =
          (x₃ ^ p - x₃) + ((wittC₁Eval p x₁) ^ p - wittC₁Eval p x₁) := by ring
    rw [hexp, hwp₃, wp_wittC₁Eval p x₁]
    ring
  let τ₃ : Gal(K₃/K₀) :=
    liftAutArtinSchreier hx₃_K₃_wp hx₃_K₃_not_bot hx₃_K₃_top τ₂ hy₃_K₃_wp
  have hτ₃_x₃ : τ₃ x₃_K₃ = y₃_K₃ :=
    liftAutArtinSchreier_gen hx₃_K₃_wp hx₃_K₃_not_bot hx₃_K₃_top τ₂ hy₃_K₃_wp
  have hτ₃_alg : ∀ e : K₂, τ₃ (algebraMap K₂ K₃ e) = algebraMap K₂ K₃ (τ₂ e) :=
    liftAutArtinSchreier_algebraMap hx₃_K₃_wp hx₃_K₃_not_bot hx₃_K₃_top τ₂ hy₃_K₃_wp
  have hτ₃_x₁_val : (τ₃ x₁_K₃ : K₄) = x₁ + 1 := by
    dsimp [x₁_K₃]
    rw [hτ₃_alg, hτ₂_alg, hτ₁_x₁]
    rfl
  have hτ₃_x₂_val : (τ₃ x₂_K₃ : K₄) = x₂ := by
    dsimp [x₂_K₃]
    rw [hτ₃_alg, hτ₂_x₂]
    rfl
  have hτ₃_x₃_val : (τ₃ x₃_K₃ : K₄) = x₃ + wittC₁Eval p x₁ := by
    rw [hτ₃_x₃]
    change K₃.val.toRingHom y₃_K₃ = _
    simp only [y₃_K₃, map_add, map_wittC₁Eval p K₃.val.toRingHom]
    rfl
  -- Step `K₃ → K₄`
  let u₄_K₃ : K₃ :=
    algebraMap K₀ K₃ β₂ * x₁_K₃ + wittD₂Eval p x₁_K₃ x₃_K₃ + algebraMap K₀ K₃ β₄
  have hu₄_K₃_val : (u₄_K₃ : K₄) =
      algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄ := by
    change K₃.val.toRingHom u₄_K₃ = _
    simp only [u₄_K₃, map_add, map_mul, map_wittD₂Eval p K₃.val.toRingHom]
    rfl
  have hx₄_K₄_wp : x₄ ^ p - x₄ = algebraMap K₃ K₄ u₄_K₃ := by
    rw [hwp₄, ← hu₄_K₃_val]; rfl
  have hx₄_K₄_not_bot : x₄ ∉ (⊥ : IntermediateField K₃ K₄) := fun hmem ↦ by
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hmem
    exact hx₄_not_K₃ ((show x₄ = e.1 from he.symm) ▸ e.2)
  have hx₄_K₄_top : (K₃⟮x₄⟯ : IntermediateField K₃ K₄) = ⊤ :=
    adjoin_top_of_sup_adjoin_eq_top K₃ htop_sup
  let y₄ : K₄ := x₄ + x₂ + wittC₂Eval p x₁ x₃
  have hτ₃_u₄_val : algebraMap K₃ K₄ (τ₃ u₄_K₃) =
      algebraMap K₀ K₄ β₂ * (x₁ + 1) + wittD₂Eval p (x₁ + 1) (x₃ + wittC₁Eval p x₁) +
        algebraMap K₀ K₄ β₄ := by
    change K₃.val.toRingHom (τ₃.toRingHom u₄_K₃) = _
    simp only [u₄_K₃, map_add, map_mul, map_wittD₂Eval p τ₃.toRingHom,
      map_wittD₂Eval p K₃.val.toRingHom]
    have hβ₂ : K₃.val.toRingHom (τ₃.toRingHom (algebraMap K₀ K₃ β₂)) = algebraMap K₀ K₄ β₂ := by
      change K₃.val (τ₃ (algebraMap K₀ K₃ β₂)) = _
      rw [τ₃.commutes β₂]; rfl
    have hβ₄ : K₃.val.toRingHom (τ₃.toRingHom (algebraMap K₀ K₃ β₄)) = algebraMap K₀ K₄ β₄ := by
      change K₃.val (τ₃ (algebraMap K₀ K₃ β₄)) = _
      rw [τ₃.commutes β₄]; rfl
    rw [hβ₂, hβ₄]
    change algebraMap K₀ K₄ β₂ * (τ₃ x₁_K₃ : K₄) +
        wittD₂Eval p (τ₃ x₁_K₃ : K₄) (τ₃ x₃_K₃ : K₄) + algebraMap K₀ K₄ β₄ = _
    rw [hτ₃_x₁_val, hτ₃_x₃_val]
  have hy₄_wp : y₄ ^ p - y₄ = algebraMap K₃ K₄ (τ₃ u₄_K₃) := by
    rw [hτ₃_u₄_val]
    have hexp : y₄ ^ p - y₄ =
        (x₄ ^ p - x₄) + (x₂ ^ p - x₂) +
          ((wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃) := by
      dsimp [y₄]
      rw [add_pow_char, add_pow_char]
      ring
    rw [hexp, hwp₄, hwp₂, wp_wittC₂Eval p x₁ x₃]
    ring
  let g₁ : Gal(K₄/K₀) :=
    liftAutArtinSchreier hx₄_K₄_wp hx₄_K₄_not_bot hx₄_K₄_top τ₃ hy₄_wp
  have hg₁_alg : ∀ e : K₃, g₁ (algebraMap K₃ K₄ e) = algebraMap K₃ K₄ (τ₃ e) :=
    liftAutArtinSchreier_algebraMap hx₄_K₄_wp hx₄_K₄_not_bot hx₄_K₄_top τ₃ hy₄_wp
  have hg₁x₁ : g₁ x₁ = x₁ + 1 := (hg₁_alg x₁_K₃).trans hτ₃_x₁_val
  have hg₁x₂ : g₁ x₂ = x₂ := (hg₁_alg x₂_K₃).trans hτ₃_x₂_val
  have hg₁x₃ : g₁ x₃ = x₃ + wittC₁Eval p x₁ := (hg₁_alg x₃_K₃).trans hτ₃_x₃_val
  have hg₁x₄ : g₁ x₄ = x₄ + x₂ + wittC₂Eval p x₁ x₃ :=
    liftAutArtinSchreier_gen hx₄_K₄_wp hx₄_K₄_not_bot hx₄_K₄_top τ₃ hy₄_wp
  -- Compute actions of `g₃ := g₁ ^ p` and `g₄ := g₁ ^ (p ^ 2)`.
  let g₃ : Gal(K₄/K₀) := g₁ ^ p
  let g₄ : Gal(K₄/K₀) := g₁ ^ (p ^ 2)
  have hg₁x₁_sub : g₁ x₁ - x₁ = 1 := sub_eq_iff_eq_add'.mpr hg₁x₁
  have hg₂x₂_sub : g₂ x₂ - x₂ = 1 := sub_eq_iff_eq_add'.mpr hg₂x₂
  have hg₁x₃_sub : g₁ x₃ - x₃ = wittC₁Eval p x₁ := sub_eq_iff_eq_add'.mpr hg₁x₃
  have hg₁x₄_sub : g₁ x₄ - x₄ = x₂ + wittC₂Eval p x₁ x₃ := by rw [hg₁x₄]; ring
  have hg₁_pow_fix₂ (k : ℕ) : (g₁ ^ k) x₂ = x₂ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hg₁x₂]
  have hg₃x₁ : g₃ x₁ = x₁ := by
    dsimp [g₃]
    rw [aut_pow_apply_of_sub_eq_one hg₁x₁_sub p, CharP.cast_eq_zero K₄ p, add_zero]
  have hg₃x₂ : g₃ x₂ = x₂ := hg₁_pow_fix₂ p
  have hg₃x₃ : g₃ x₃ = x₃ + 1 := by
    dsimp [g₃]
    rw [aut_pow_apply_eq_add_sum_range hg₁x₃_sub p, sum_pow_aut_wittC₁Eval_eq_one g₁ hg₁x₁_sub]
  have hg₃x₃_sub : g₃ x₃ - x₃ = 1 := sub_eq_iff_eq_add'.mpr hg₃x₃
  have hg₄_eq_g₃_p : g₄ = g₃ ^ p := by
    dsimp [g₄, g₃]; rw [sq, pow_mul]
  have hg₃_pow_fix₁₂ (k : ℕ) : (g₃ ^ k) x₁ = x₁ ∧ (g₃ ^ k) x₂ = x₂ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih.1, ih.2, hg₃x₁, hg₃x₂]
      exact ⟨rfl, rfl⟩
  have hg₄x₁ : g₄ x₁ = x₁ := hg₄_eq_g₃_p ▸ (hg₃_pow_fix₁₂ p).1
  have hg₄x₂ : g₄ x₂ = x₂ := hg₄_eq_g₃_p ▸ (hg₃_pow_fix₁₂ p).2
  have hg₄x₃ : g₄ x₃ = x₃ := by
    rw [hg₄_eq_g₃_p, aut_pow_apply_of_sub_eq_one hg₃x₃_sub p, CharP.cast_eq_zero K₄ p, add_zero]
  have hg₄x₄ : g₄ x₄ = x₄ + 1 := by
    dsimp [g₄]
    rw [aut_pow_apply_eq_add_sum_range hg₁x₄_sub (p ^ 2)]
    have hsum : ∑ j ∈ Finset.range (p ^ 2), (g₁ ^ j) (x₂ + wittC₂Eval p x₁ x₃) = 1 := by
      have hterm (j : ℕ) :
          (g₁ ^ j) (x₂ + wittC₂Eval p x₁ x₃) = x₂ + (g₁ ^ j) (wittC₂Eval p x₁ x₃) := by
        rw [map_add, hg₁_pow_fix₂ j]
      have hp2_zero : ((p ^ 2 : ℕ) : K₄) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero K₄ p, zero_pow (by decide)]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, hp2_zero, zero_mul, zero_add,
        sum_pow_aut_wittC₂Eval_eq_one g₁ hg₁x₁_sub hg₁x₃_sub]
    rw [hsum]
  have hg₄x₄_sub : g₄ x₄ - x₄ = 1 := sub_eq_iff_eq_add'.mpr hg₄x₄
  have hg₄_pow_fix₁₂₃ (k : ℕ) :
      (g₄ ^ k) x₁ = x₁ ∧ (g₄ ^ k) x₂ = x₂ ∧ (g₄ ^ k) x₃ = x₃ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        ih.1, ih.2.1, ih.2.2, hg₄x₁, hg₄x₂, hg₄x₃]
      exact ⟨rfl, rfl, rfl⟩
  have hg₂_pow_fix₁₃₄ (k : ℕ) :
      (g₂ ^ k) x₁ = x₁ ∧ (g₂ ^ k) x₃ = x₃ ∧ (g₂ ^ k) x₄ = x₄ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        ih.1, ih.2.1, ih.2.2, hg₂x₁, hg₂x₃, hg₂x₄]
      exact ⟨rfl, rfl, rfl⟩
  -- Verify the 3 defining relations of `TenthP4Group p`.
  have hrel₁ : g₁ ^ (p ^ 3) = 1 := by
    have hp3_eq : g₁ ^ (p ^ 3) = g₄ ^ p := by
      dsimp [g₄]; rw [← pow_mul, show p ^ 2 * p = p ^ 3 by ring]
    rw [hp3_eq]
    refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · exact (hg₄_pow_fix₁₂₃ p).1
    · exact (hg₄_pow_fix₁₂₃ p).2.1
    · exact (hg₄_pow_fix₁₂₃ p).2.2
    · rw [aut_pow_apply_of_sub_eq_one hg₄x₄_sub p, CharP.cast_eq_zero K₄ p, add_zero,
        AlgEquiv.one_apply]
  have hrel₂ : g₂ ^ p = 1 := by
    refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · exact (hg₂_pow_fix₁₃₄ p).1
    · rw [aut_pow_apply_of_sub_eq_one hg₂x₂_sub p, CharP.cast_eq_zero K₄ p, add_zero,
        AlgEquiv.one_apply]
    · exact (hg₂_pow_fix₁₃₄ p).2.1
    · exact (hg₂_pow_fix₁₃₄ p).2.2
  have hrel₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂ := by
    have hpow : g₁ ^ (1 + p ^ 2) = g₁ * g₄ := by rw [pow_add, pow_one]
    rw [hpow]
    refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · simp [AlgEquiv.mul_apply, hg₁x₁, hg₂x₁, hg₄x₁]
    · simp [AlgEquiv.mul_apply, hg₁x₂, hg₂x₂, hg₄x₂]
    · have hw : g₂ (wittC₁Eval p x₁) = wittC₁Eval p x₁ := by
        change g₂.toRingHom (wittC₁Eval p x₁) = _
        rw [map_wittC₁Eval p g₂.toRingHom]
        change wittC₁Eval p (g₂ x₁) = _
        rw [hg₂x₁]
      simp [AlgEquiv.mul_apply, hg₁x₃, hg₂x₃, hg₄x₃, hw]
    · have hw : g₂ (wittC₂Eval p x₁ x₃) = wittC₂Eval p x₁ x₃ := by
        change g₂.toRingHom (wittC₂Eval p x₁ x₃) = _
        rw [map_wittC₂Eval p g₂.toRingHom]
        change wittC₂Eval p (g₂ x₁) (g₂ x₃) = _
        rw [hg₂x₁, hg₂x₃]
      simp only [AlgEquiv.mul_apply, hg₁x₄, hg₂x₄, hg₂x₂, hg₄x₄, map_add, map_one, hw]
      ring
  -- Build `f : TenthP4Group p →* Gal(K₄/K₀)` and show it is bijective.
  let f : TenthP4Group p →* Gal(K₄/K₀) := TenthP4Group.liftHom g₁ g₂ hrel₁ hrel₂ hrel₂₁
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro γ hγ
    obtain ⟨⟨e₁, e₂⟩, rfl⟩ := TenthP4Group.normalFormMap_surjective p γ
    rw [MonoidHom.mem_ker, TenthP4Group.normalFormMap_def, map_mul, map_pow, map_pow,
      TenthP4Group.liftHom_σ₁, TenthP4Group.liftHom_σ₂] at hγ
    have he₂ : e₂ = 0 := by
      have hx := AlgEquiv.congr_fun hγ x₂
      simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply,
        aut_zmod_pow_apply_of_sub_eq_one hg₂x₂_sub e₂, map_add, hg₁_pow_fix₂ e₁.val] at hx
      have hc : (g₁ ^ e₁.val) (ZMod.cast e₂ : K₄) = (ZMod.cast e₂ : K₄) :=
        RingHom.map_zmodCast (g₁ ^ e₁.val).toRingHom e₂
      rw [hc] at hx
      have h0 : (ZMod.cast e₂ : K₄) = (ZMod.cast (0 : ZMod p) : K₄) := by
        rw [ZMod.cast_zero]; linear_combination hx
      exact ZMod.castHom_injective K₄ h0
    subst he₂
    rw [ZMod.val_zero, pow_zero, mul_one] at hγ
    have hp_e₁ : p ∣ e₁.val := by
      have hx := AlgEquiv.congr_fun hγ x₁
      rw [AlgEquiv.one_apply, aut_pow_apply_of_sub_eq_one hg₁x₁_sub e₁.val] at hx
      exact (CharP.cast_eq_zero_iff K₄ p e₁.val).mp (by linear_combination hx)
    obtain ⟨q₁, hq₁⟩ := hp_e₁
    have hγ₁ : g₃ ^ q₁ = 1 := by
      dsimp [g₃]; rwa [← pow_mul, ← hq₁]
    have hp_q₁ : p ∣ q₁ := by
      have hx := AlgEquiv.congr_fun hγ₁ x₃
      rw [AlgEquiv.one_apply, aut_pow_apply_of_sub_eq_one hg₃x₃_sub q₁] at hx
      exact (CharP.cast_eq_zero_iff K₄ p q₁).mp (by linear_combination hx)
    obtain ⟨q₂, hq₂⟩ := hp_q₁
    have hγ₂ : g₄ ^ q₂ = 1 := by
      dsimp [g₄]
      rwa [← pow_mul, show p ^ 2 * q₂ = e₁.val by rw [hq₁, hq₂]; ring]
    have hp_q₂ : p ∣ q₂ := by
      have hx := AlgEquiv.congr_fun hγ₂ x₄
      rw [AlgEquiv.one_apply, aut_pow_apply_of_sub_eq_one hg₄x₄_sub q₂] at hx
      exact (CharP.cast_eq_zero_iff K₄ p q₂).mp (by linear_combination hx)
    obtain ⟨q₃, hq₃⟩ := hp_q₂
    have hdvd_p3 : p ^ 3 ∣ e₁.val := ⟨q₃, by rw [hq₁, hq₂, hq₃]; ring⟩
    have he₁ : e₁ = 0 := by
      rw [← ZMod.natCast_zmod_val e₁]
      exact (ZMod.natCast_eq_zero_iff e₁.val (p ^ 3)).mpr hdvd_p3
    subst he₁
    exact TenthP4Group.normalFormMap_zero p
  have hdvd : Nat.card Gal(K₄/K₀) ∣ p ^ 4 := hdeg ▸ card_aut_dvd_finrank
  have hcard_le : Nat.card Gal(K₄/K₀) ≤ p ^ 4 :=
    Nat.le_of_dvd (pow_pos hp.pos 4) hdvd
  have hfin_aut : Finite Gal(K₄/K₀) :=
    Nat.finite_of_card_ne_zero fun h0 ↦ by
      rw [h0] at hdvd
      exact (pow_pos hp.pos 4).ne' (zero_dvd_iff.mp hdvd)
  have hcard_ge : p ^ 4 ≤ Nat.card Gal(K₄/K₀) := by
    rw [← TenthP4Group.natCard p]
    exact Nat.card_le_card_of_injective f hf_inj
  have hcard_aut : Nat.card Gal(K₄/K₀) = p ^ 4 := le_antisymm hcard_le hcard_ge
  have hgal : IsGalois K₀ K₄ :=
    IsGalois.of_card_aut_eq_finrank K₀ K₄ (hcard_aut.trans hdeg.symm)
  let _ := Fintype.ofFinite (TenthP4Group p)
  let _ := Fintype.ofFinite Gal(K₄/K₀)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          TenthP4Group.natCard, hcard_aut]⟩
  let φ : Gal(K₄/K₀) ≃* TenthP4Group p := (MulEquiv.ofBijective f hf_bij).symm
  have hφ₁ : φ.symm (.σ₁ p) = g₁ :=
    TenthP4Group.liftHom_σ₁ g₁ g₂ hrel₁ hrel₂ hrel₂₁
  have hφ₂ : φ.symm (.σ₂ p) = g₂ :=
    TenthP4Group.liftHom_σ₂ g₁ g₂ hrel₁ hrel₂ hrel₂₁
  have hφ₃ : φ.symm (.σ₃ p) = g₃ := by
    rw [TenthP4Group.σ₃_def, map_pow, hφ₁]
  have hφ₄ : φ.symm (.σ₄ p) = g₄ := by
    rw [TenthP4Group.σ₄_def, map_pow, hφ₁]
  refine ⟨hgal, φ, ?_⟩
  rw [hφ₁, hφ₂, hφ₃, hφ₄]
  exact ⟨hg₁x₁, hg₁x₂, hg₁x₃, hg₁x₄, hg₂x₁, hg₂x₂, hg₂x₃, hg₂x₄,
    hg₃x₁, hg₃x₂, hg₃x₃, hg₄x₁, hg₄x₂, hg₄x₃, hg₄x₄⟩

/-- Converse direction of the degree-$p^4$ Artin–Schreier classification for $H$: if
$K_4 = K_0(x_1, x_2, x_3, x_4)$ has degree $p^4$ over $K_0$ in prime characteristic $p$ and
$x_1, x_2, x_3, x_4$ satisfy the four Artin–Schreier equations defined by $D_1$ and $D_2$, then
$K_4 / K_0$ is Galois with $\mathrm{Gal}(K_4 / K_0) \simeq_* H$. -/
theorem theorem_3_3_converse {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] [CharP K₀ p] (hdeg : Module.finrank K₀ K₄ = p ^ 4)
    {x₁ x₂ x₃ x₄ : K₄} {β₁ β₂ β₃ β₄ : K₀}
    (htop : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂)
    (hwp₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃)
    (hwp₄ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₄ ^ p - x₄ =
        algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄) :
    IsGalois K₀ K₄ ∧ Nonempty (Gal(K₄/K₀) ≃* TenthP4Group p) := by
  obtain ⟨hgal, φ, -⟩ :=
    theorem_3_3_converse_with_generators hdeg htop hwp₁ hwp₂ hwp₃ hwp₄
  exact ⟨hgal, ⟨φ⟩⟩

/-! ### 5. Two-Way Equivalences for `TenthP4Group` and `TenthP4GroupFourGen` -/

/-- Two-way Artin–Schreier characterization of degree-$p^4$ Galois extensions in prime
characteristic $p$ with Galois group `TenthP4Group p`. -/
theorem theorem_3_3_iff {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] [CharP K₀ p] (hdeg : Module.finrank K₀ K₄ = p ^ 4) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    (IsGalois K₀ K₄ ∧ Nonempty (Gal(K₄/K₀) ≃* TenthP4Group p)) ↔
      ∃ (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
        IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
        x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧ x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
        x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
        x₄ ^ p - x₄ = algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄ := by
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  refine ⟨?_, ?_⟩
  · rintro ⟨hgal, ⟨φ⟩⟩
    obtain ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄,
        -, -, htop, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hwp₁, hwp₂, hwp₃, hwp₄⟩ :=
      theorem_3_3_forward hdeg φ
    exact ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩
  · rintro ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩
    exact theorem_3_3_converse hdeg htop hwp₁ hwp₂ hwp₃ hwp₄

/-- Two-way Artin–Schreier characterization of degree-$p^4$ Galois extensions in prime
characteristic $p$ with four-generator Galois group `TenthP4GroupFourGen p`. -/
theorem theorem_3_3_fourGen_iff {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] [CharP K₀ p] (hdeg : Module.finrank K₀ K₄ = p ^ 4) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    (IsGalois K₀ K₄ ∧ Nonempty (Gal(K₄/K₀) ≃* TenthP4GroupFourGen p)) ↔
      ∃ (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
        IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
        x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧ x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
        x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
        x₄ ^ p - x₄ = algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄ := by
  have hequiv : Nonempty (Gal(K₄/K₀) ≃* TenthP4GroupFourGen p) ↔
      Nonempty (Gal(K₄/K₀) ≃* TenthP4Group p) :=
    ⟨fun ⟨φ⟩ ↦ ⟨φ.trans (tenthP4GroupEquivFourGen p).symm⟩,
     fun ⟨ψ⟩ ↦ ⟨ψ.trans (tenthP4GroupEquivFourGen p)⟩⟩
  rw [and_congr_right_iff.mpr fun _ ↦ hequiv]
  exact theorem_3_3_iff hdeg

end Papers.arxiv_2403_02442
