module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05046.ClassGrowth
public import Papers.arxiv_2401_05046.QuotientGrowth

import Mathlib.GroupTheory.SemidirectProduct

/-!
# Examples of Twisted Conjugacy and Class Growth (Section 6)

Formalization of Section 6 (`\label{sec:examples}`, Lemma 6.1, Theorem 6.2, and Example 6.3
on $\mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$) of Dekimpe and Lathouwers,
*The twisted conjugacy growth of virtually abelian groups* (`arXiv:2401.05046`), in Lean with
standard axioms.

## Main declarations

- `isTwistedConj_rightMulMap_iff_of_quotientAbelian_id`:
  Lemma 6.1, strengthening Lemma 3.5 when $G/N$ is abelian and
  $\overline{\varphi} = \mathrm{Id}_{G/N}$
  ($i^a(x) \sim_\varphi i^b(y) \iff a = b$ and $x$ lies in the union over $c \in A$).
- `twistedConjClassGrowth_of_quotientAbelian_id`: Theorem 6.2, proving
  $\beta_{[g_0]_\varphi \subset G}^S(r) =
    \Theta(r^{\mathrm{rank}(\mathrm{Id}_N - \tau_{g_0} \circ \varphi|_N)})$
  when $G/N$ is abelian and $\overline{\varphi} = \mathrm{Id}_{G/N}$.
- `DihedralZ2`, `dihedralZ2Normal`, `dihedralZ2Flip`:
  explicit construction of $G := \mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$ with action
  $- \mathrm{Id}_{\mathbb{Z}^2}$, its normal subgroup $N \cong \mathbb{Z}^2$, and finite
  generating set.
- `example63_negId_growth`, `example63_id_growth`, `example63_refl_growth`: exact growth rates
  for all three morphisms of Example 6.3 on $\mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$.

## Source correspondence

- `main.tex` (Section 6, lines 666–720):
  - `\label{lem:examples virt ab finite union}`:
    `isTwistedConj_rightMulMap_iff_of_quotientAbelian_id`.
  - `\label{thm:examples twisted conjugacy class growth}`:
    `twistedConjClassGrowth_of_quotientAbelian_id`.
  - Concrete Example 6.3 (lines 694–720):
    `DihedralZ2`, `example63_negId_growth`, `example63_id_growth`, `example63_refl_growth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05046

/-! ### Strengthened Lemma and Theorem for Abelian Quotients with $\overline{\varphi} = \mathrm{Id}$
-/

section AbelianQuotientId

/-- Strengthened finite-union twisted conjugacy characterization on cosets: if `G / N` is abelian
(`IsMulCommutative (G ⧸ N)`) and `φ` induces the identity on `G / N`
(`∀ g : G, QuotientGroup.mk' N (φ g) = QuotientGroup.mk' N g`), then for any coset-representative
set `A` with pairwise distinct cosets, `a, b ∈ A`, and `x, y : N`, we have
`i^a(x) ~_φ i^b(y)` if and only if `a = b` and `x` lies in the finite union over `c ∈ A` of
`τ_c(y) ⋅ (τ_a(φ^a(c)))⁻¹ ⋅ Im(Id_N - τ_a ∘ φ|_N)`. -/
theorem isTwistedConj_rightMulMap_iff_of_quotientAbelian_id {G : Type*} [Group G]
    (N : Subgroup G) [hN : N.Normal] [IsMulCommutative N] [hQ : IsMulCommutative (G ⧸ N)]
    (φ : G →* G) (hφ : N.map φ ≤ N)
    (hφ_id : ∀ g : G, QuotientGroup.mk' N (φ g) = QuotientGroup.mk' N g)
    {A : Finset G} (hA_cover : ∀ g : G, ∃ c ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N c)
    (hA_inj : ∀ a ∈ A, ∀ b ∈ A, QuotientGroup.mk' N a = QuotientGroup.mk' N b → a = b)
    {a b : G} (haA : a ∈ A) (hbA : b ∈ A) (x y : N) :
    MonoidHom.IsTwistedConj φ (rightMulMap N a x) (rightMulMap N b y) ↔
      a = b ∧ ∃ (c : G) (_ : c ∈ A) (hc : phiTwisted φ a c ∈ N), ∃ z : N,
        x = MulAut.conjNormal c y *
          (MulAut.conjNormal a ⟨phiTwisted φ a c, hc⟩)⁻¹ *
          (z * (twistedEndo N φ hφ a z)⁻¹) := by
  classical
  have h_eSet_eq : ∀ u : G, eSet N φ A u = A := fun u ↦ by
    ext c
    rw [mem_eSet_iff]
    refine ⟨fun h ↦ h.1, fun hcA ↦ ⟨hcA, ?_⟩⟩
    have h1 : QuotientGroup.mk' N (c * u * (φ c)⁻¹) =
        QuotientGroup.mk' N c * QuotientGroup.mk' N u * (QuotientGroup.mk' N (φ c))⁻¹ := by
      rw [map_mul, map_mul, map_inv]
    rw [h1, hφ_id c, mul_comm' (QuotientGroup.mk' N c) (QuotientGroup.mk' N u),
      mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h_symm : MonoidHom.IsTwistedConj φ (rightMulMap N b y) (rightMulMap N a x) := h.symm
    obtain ⟨g, hg⟩ := h_symm
    have hq_ab : QuotientGroup.mk' N a = QuotientGroup.mk' N b := by
      have hg' : QuotientGroup.mk' N (g * (rightMulMap N b y : G) * (φ g)⁻¹) =
          QuotientGroup.mk' N (rightMulMap N a x) := by
        simpa only [MonoidHom.twistedConj_def] using congrArg (QuotientGroup.mk' N) hg
      have hy1 : QuotientGroup.mk' N (y : G) = 1 :=
        (QuotientGroup.eq_one_iff (y : G)).mpr y.2
      have hx1 : QuotientGroup.mk' N (x : G) = 1 :=
        (QuotientGroup.eq_one_iff (x : G)).mpr x.2
      rw [map_mul, map_mul, map_inv, rightMulMap_apply, rightMulMap_apply, map_mul, map_mul] at hg'
      change QuotientGroup.mk' N g * (QuotientGroup.mk' N (y : G) * QuotientGroup.mk' N b) *
          (QuotientGroup.mk' N (φ g))⁻¹ =
        QuotientGroup.mk' N (x : G) * QuotientGroup.mk' N a at hg'
      rw [hy1, hx1, one_mul, one_mul, hφ_id g,
        mul_comm' (QuotientGroup.mk' N g) (QuotientGroup.mk' N b),
        mul_assoc, mul_inv_cancel, mul_one] at hg'
      exact hg'.symm
    have hab : a = b := hA_inj a haA b hbA hq_ab
    subst hab
    obtain ⟨c, hcE, hcphi, z, hz⟩ :=
      (isTwistedConj_rightMulMap_iff N φ hφ hA_cover a x y).mp h
    rw [h_eSet_eq a] at hcE
    exact ⟨rfl, c, hcE, hcphi, z, hz⟩
  · rintro ⟨rfl, c, hcA, hcphi, z, hz⟩
    refine (isTwistedConj_rightMulMap_iff N φ hφ hA_cover a x y).mpr ⟨c, ?_, hcphi, z, hz⟩
    rw [h_eSet_eq a]
    exact hcA

/-- Twisted conjugacy class growth for abelian quotients with trivial induced action: if `G` is
generated by `S : Finset G`, `N ⊴ G` is finite-index torsion-free abelian with `G / N` abelian, and
`φ : G →* G` satisfies `N.map φ ≤ N` and induces the identity on `G / N`, then for every `g₀ : G`,
`β_{[g₀]_φ ⊂ G}^S(r) = Θ(r ^ rank(Id_N - τ_{g₀} ∘ φ|_N))`. -/
theorem twistedConjClassGrowth_of_quotientAbelian_id {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (N : Subgroup G) [hN : N.Normal] [N.FiniteIndex]
    [IsMulCommutative N] [hQ : IsMulCommutative (G ⧸ N)] [IsMulTorsionFree N]
    (φ : G →* G) (hφ : N.map φ ≤ N)
    (hφ_id : ∀ g : G, QuotientGroup.mk' N (φ g) = QuotientGroup.mk' N g) (g₀ : G) :
    BigTheta (twistedConjClassGrowthFn φ g₀ S)
      (fun r ↦ r ^ langEndRank N φ hφ g₀) := by
  have hmax : maxClassLangEndRank N φ hφ g₀ = langEndRank N φ hφ g₀ := by
    let S_ranks : Set ℕ :=
      {k : ℕ | ∃ g : G, MonoidHom.IsTwistedConj φ g₀ g ∧ k = langEndRank N φ hφ g}
    have h_eq : ∀ g : G, MonoidHom.IsTwistedConj φ g₀ g →
        langEndRank N φ hφ g = langEndRank N φ hφ g₀ := by
      intro g ⟨u, hu⟩
      have hq : QuotientGroup.mk' N g = QuotientGroup.mk' N g₀ := by
        have h1 : QuotientGroup.mk' N (u * g₀ * (φ u)⁻¹) = QuotientGroup.mk' N g := by
          simpa only [MonoidHom.twistedConj_def] using congrArg (QuotientGroup.mk' N) hu
        rw [← h1, map_mul, map_mul, map_inv, hφ_id u,
          mul_comm' (QuotientGroup.mk' N u) (QuotientGroup.mk' N g₀), mul_assoc,
          mul_inv_cancel, mul_one]
      exact langEndRank_eq_of_mk'_eq N φ hφ hq
    have h_sub : S_ranks = {langEndRank N φ hφ g₀} := by
      ext k
      simp only [S_ranks, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨g, hg, rfl⟩
        exact h_eq g hg
      · rintro rfl
        exact ⟨g₀, MonoidHom.IsTwistedConj.refl φ g₀, rfl⟩
    rw [maxClassLangEndRank_def]
    change sSup S_ranks = langEndRank N φ hφ g₀
    rw [h_sub, csSup_singleton]
  rw [← hmax]
  exact twistedConjClassGrowth_virtuallyAbelian hS N φ hφ g₀

end AbelianQuotientId

/-! ### Concrete Example: $G = \mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$ (Example 6.3) -/

section ConcreteExample63

/-- The inversion automorphism on `Fin 2 → Multiplicative ℤ`. -/
def invMulAut : MulAut (Fin 2 → Multiplicative ℤ) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

/-- The reflection automorphism `(x₀, x₁) ↦ (-x₀, x₁)` on `Fin 2 → Multiplicative ℤ`. -/
def reflMulAut : MulAut (Fin 2 → Multiplicative ℤ) where
  toFun x i := if i = 0 then (x i)⁻¹ else x i
  invFun x i := if i = 0 then (x i)⁻¹ else x i
  left_inv x := by
    refine funext fun i ↦ ?_
    dsimp only
    split_ifs <;> simp
  right_inv x := by
    refine funext fun i ↦ ?_
    dsimp only
    split_ifs <;> simp
  map_mul' x y := by
    refine funext fun i ↦ ?_
    change (if i = 0 then ((x * y) i)⁻¹ else (x * y) i) =
      (if i = 0 then (x i)⁻¹ else x i) * (if i = 0 then (y i)⁻¹ else y i)
    split_ifs
    · exact mul_inv (x i) (y i)
    · rfl

@[simp] private theorem reflMulAut_apply (v : Fin 2 → Multiplicative ℤ) (i : Fin 2) :
    reflMulAut v i = if i = 0 then (v i)⁻¹ else v i := rfl

/-- The group homomorphism `Multiplicative (ZMod 2) →* MulAut (Fin 2 → Multiplicative ℤ)`
sending the nontrivial element `t = Multiplicative.ofAdd (1 : ZMod 2)` to inversion `invMulAut`. -/
def dihedralZ2Action : Multiplicative (ZMod 2) →* MulAut (Fin 2 → Multiplicative ℤ) where
  toFun t := if Multiplicative.toAdd t = 0 then 1 else invMulAut
  map_one' := by
    have h0 : Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 := rfl
    exact ite_eq_left h0
  map_mul' s t := by
    have hz : ∀ u : Multiplicative (ZMod 2),
        Multiplicative.toAdd u = 0 ∨ Multiplicative.toAdd u = 1 := fun u ↦ by
      have h := ZMod.val_lt (Multiplicative.toAdd u)
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h0 | h1
      · left
        have hv : (Multiplicative.toAdd u).val = 0 := Nat.lt_one_iff.mp h0
        exact ZMod.val_injective 2 hv
      · right
        have hval1 : (1 : ZMod 2).val = 1 := rfl
        exact ZMod.val_injective 2 (h1.trans hval1.symm)
    rcases hz s with hs0 | hs1 <;> rcases hz t with ht0 | ht1
    · have hst : Multiplicative.toAdd (s * t) = 0 := by simp [hs0, ht0]
      simp only [hs0, ht0, hst, ite_true, mul_one]
    · have hst : Multiplicative.toAdd (s * t) = 1 := by simp [hs0, ht1]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hs0, ht1, hst, ite_true, h10, ite_false, one_mul]
    · have hst : Multiplicative.toAdd (s * t) = 1 := by simp [hs1, ht0]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hs1, ht0, hst, ite_true, h10, ite_false, mul_one]
    · have hst : Multiplicative.toAdd (s * t) = 0 := by
        change Multiplicative.toAdd s + Multiplicative.toAdd t = 0
        rw [hs1, ht1]; decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hs1, ht1, hst, ite_true, h10, ite_false]
      ext x i
      simp [invMulAut]

/-- The semidirect product group $G = \mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$, where the
nontrivial element $t \in \mathbb{Z}/2\mathbb{Z}$ acts by $-\mathrm{Id}_{\mathbb{Z}^2}$. -/
abbrev DihedralZ2 := SemidirectProduct (Fin 2 → Multiplicative ℤ) (Multiplicative (ZMod 2))
  dihedralZ2Action

/-- The nontrivial involution $t \in \mathbb{Z}/2\mathbb{Z}$ embedded into `DihedralZ2`. -/
def dihedralZ2Flip : DihedralZ2 :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))

/-- The normal translation subgroup $\mathbb{Z}^2 \trianglelefteq G$ inside `DihedralZ2`. -/
def dihedralZ2Normal : Subgroup DihedralZ2 :=
  SemidirectProduct.inl.range

/-- `g ∈ dihedralZ2Normal` if and only if `g.right = 1`. -/
theorem mem_dihedralZ2Normal_iff (g : DihedralZ2) : g ∈ dihedralZ2Normal ↔ g.right = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩; rfl
  · intro hr
    refine ⟨g.left, ?_⟩
    exact SemidirectProduct.ext rfl hr.symm

/-- Decidable membership in `dihedralZ2Normal`. -/
instance dihedralZ2Normal_decidablePred : DecidablePred (· ∈ dihedralZ2Normal) :=
  fun g ↦ decidable_of_iff (g.right = 1) (mem_dihedralZ2Normal_iff g).symm

/-- `dihedralZ2Normal` is normal in `DihedralZ2`. -/
instance dihedralZ2Normal_normal : dihedralZ2Normal.Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hx
  refine ⟨dihedralZ2Action g.right v, ?_⟩
  have h1 :
      g * SemidirectProduct.inl v = SemidirectProduct.inl (dihedralZ2Action g.right v) * g := by
    apply SemidirectProduct.ext
    · change g.left * dihedralZ2Action g.right v =
        dihedralZ2Action g.right v * dihedralZ2Action 1 g.left
      rw [map_one, MulAut.one_apply]
      exact mul_comm g.left (dihedralZ2Action g.right v)
    · change g.right * 1 = 1 * g.right
      rw [mul_one, one_mul]
  calc SemidirectProduct.inl (dihedralZ2Action g.right v)
      = (SemidirectProduct.inl (dihedralZ2Action g.right v) * g) * g⁻¹ :=
          (mul_inv_cancel_right _ _).symm
    _ = g * SemidirectProduct.inl v * g⁻¹ := by rw [← h1]

/-- `dihedralZ2Normal` has finite index (`≤ 2`) in `DihedralZ2`. -/
instance dihedralZ2Normal_finiteIndex : dihedralZ2Normal.FiniteIndex := by
  have hsurj : Function.Surjective (fun s : Multiplicative (ZMod 2) ↦
      (QuotientGroup.mk (SemidirectProduct.inr s) : DihedralZ2 ⧸ dihedralZ2Normal)) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨g.right, ?_⟩
    rw [QuotientGroup.eq]
    refine ⟨(dihedralZ2Action g.right⁻¹) g.left, ?_⟩
    apply SemidirectProduct.ext
    · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
        SemidirectProduct.left_inr]
    · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr]
  have : Finite (DihedralZ2 ⧸ dihedralZ2Normal) := Finite.of_surjective _ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- `dihedralZ2Normal` is commutative. -/
instance dihedralZ2Normal_comm : IsMulCommutative dihedralZ2Normal := by
  refine ⟨⟨fun ⟨_, ⟨u, rfl⟩⟩ ⟨_, ⟨v, rfl⟩⟩ ↦ Subtype.ext ?_⟩⟩
  simp only [Subgroup.coe_mul, ← map_mul]
  exact congrArg SemidirectProduct.inl (mul_comm u v)

/-- `dihedralZ2Normal` is torsion-free. -/
instance dihedralZ2Normal_torsionFree : IsMulTorsionFree dihedralZ2Normal := by
  have : IsMulTorsionFree (Fin 2 → Multiplicative ℤ) := inferInstance
  let e : (Fin 2 → Multiplicative ℤ) ≃* dihedralZ2Normal :=
    MulEquiv.ofBijective (SemidirectProduct.inl.codRestrict dihedralZ2Normal fun v ↦ ⟨v, rfl⟩)
      ⟨fun u v h ↦ SemidirectProduct.inl_injective (congrArg Subtype.val h),
        fun ⟨_, ⟨v, rfl⟩⟩ ↦ ⟨v, rfl⟩⟩
  exact e.symm.injective.isMulTorsionFree e.symm.toMonoidHom

/-- The quotient `DihedralZ2 ⧸ dihedralZ2Normal` is commutative (isomorphic to `ZMod 2`). -/
instance dihedralZ2Quotient_comm : IsMulCommutative (DihedralZ2 ⧸ dihedralZ2Normal) := by
  have hsurj : Function.Surjective (fun s : Multiplicative (ZMod 2) ↦
      (QuotientGroup.mk (SemidirectProduct.inr s) : DihedralZ2 ⧸ dihedralZ2Normal)) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨g.right, ?_⟩
    rw [QuotientGroup.eq]
    refine ⟨(dihedralZ2Action g.right⁻¹) g.left, ?_⟩
    apply SemidirectProduct.ext
    · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
        SemidirectProduct.left_inr]
    · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr]
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨s, rfl⟩ := hsurj a
  obtain ⟨t, rfl⟩ := hsurj b
  simp only [← QuotientGroup.mk_mul, ← map_mul]
  rw [mul_comm s t]

/-- Standard generating finset `S` of `DihedralZ2` consisting of the two basis vectors of
$\mathbb{Z}^2$ and the flip $t \in \mathbb{Z}/2\mathbb{Z}$. -/
def dihedralZ2Gen : Finset DihedralZ2 :=
  (Group.freeAbelianStdGenFinset 2).image SemidirectProduct.inl ∪ {dihedralZ2Flip}

/-- `dihedralZ2Gen` generates `DihedralZ2`. -/
theorem closure_dihedralZ2Gen_eq_top : Subgroup.closure (dihedralZ2Gen : Set DihedralZ2) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨v, s⟩ _
  have hv_mem : SemidirectProduct.inl v ∈ Subgroup.closure (dihedralZ2Gen : Set DihedralZ2) := by
    have hv : v ∈ Subgroup.closure ((Group.freeAbelianStdGenFinset 2 :
        Set (Fin 2 → Multiplicative ℤ))) := by
      rw [Group.closure_freeAbelianStdGenFinset_eq_top 2]
      exact Subgroup.mem_top v
    have h_map : (Group.freeAbelianStdGenFinset 2 : Set (Fin 2 → Multiplicative ℤ)) ⊆
        Subgroup.comap SemidirectProduct.inl
          (Subgroup.closure (dihedralZ2Gen : Set DihedralZ2)) := by
      intro w hw
      refine Subgroup.subset_closure ?_
      simp only [dihedralZ2Gen, Finset.coe_union, Finset.coe_image, Finset.coe_singleton,
        Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
      exact Or.inl ⟨w, hw, rfl⟩
    exact (Subgroup.closure_le _).mpr h_map hv
  have hs_mem : SemidirectProduct.inr s ∈ Subgroup.closure (dihedralZ2Gen : Set DihedralZ2) := by
    have hs : Multiplicative.toAdd s = 0 ∨ Multiplicative.toAdd s = 1 := by
      have h := ZMod.val_lt (Multiplicative.toAdd s)
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h0 | h1
      · left
        exact ZMod.val_injective 2 (Nat.lt_one_iff.mp h0)
      · right
        have hval1 : (1 : ZMod 2).val = 1 := rfl
        exact ZMod.val_injective 2 (h1.trans hval1.symm)
    rcases hs with h0 | h1
    · have hs1 : s = 1 := Multiplicative.toAdd.injective h0
      rw [hs1, map_one]
      exact Subgroup.one_mem _
    · have hs_eq : s = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
      rw [hs_eq]
      refine Subgroup.subset_closure ?_
      simp only [dihedralZ2Gen, Finset.coe_union, Finset.coe_singleton, Set.mem_union,
        Set.mem_singleton_iff, dihedralZ2Flip]
      exact Or.inr trivial
  have hprod : (⟨v, s⟩ : DihedralZ2) = SemidirectProduct.inl v * SemidirectProduct.inr s :=
    SemidirectProduct.mk_eq_inl_mul_inr s v
  rw [hprod]
  exact Subgroup.mul_mem _ hv_mem hs_mem

/-- General helper building a group endomorphism of `DihedralZ2` from an endomorphism
`α : (Fin 2 → Multiplicative ℤ) →* (Fin 2 → Multiplicative ℤ)` (which automatically commutes
with `dihedralZ2Action` since inversion commutes with every group homomorphism) fixing
`dihedralZ2Flip` (`φ(t) = t`). -/
def dihedralZ2Endo (α : (Fin 2 → Multiplicative ℤ) →* (Fin 2 → Multiplicative ℤ)) :
    DihedralZ2 →* DihedralZ2 :=
  SemidirectProduct.lift
    (SemidirectProduct.inl.comp α)
    SemidirectProduct.inr
    (fun s ↦ MonoidHom.ext fun v ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      change SemidirectProduct.inl (α (dihedralZ2Action s v)) =
        SemidirectProduct.inr s * SemidirectProduct.inl (α v) * (SemidirectProduct.inr s)⁻¹
      have hconj : (SemidirectProduct.inr s * SemidirectProduct.inl (α v) *
          (SemidirectProduct.inr s)⁻¹ : DihedralZ2) =
          SemidirectProduct.inl (dihedralZ2Action s (α v)) := by
        rw [← map_inv (f := (SemidirectProduct.inr :
            Multiplicative (ZMod 2) →* DihedralZ2))]
        exact (SemidirectProduct.inl_aut (φ := dihedralZ2Action) s (α v)).symm
      rw [hconj]
      congr 1
      by_cases hs : Multiplicative.toAdd s = 0
      · change α ((if Multiplicative.toAdd s = 0 then (1 : MulAut _) else invMulAut) v) =
          (if Multiplicative.toAdd s = 0 then (1 : MulAut _) else invMulAut) (α v)
        rw [ite_eq_left hs]
        rfl
      · change α ((if Multiplicative.toAdd s = 0 then (1 : MulAut _) else invMulAut) v) =
          (if Multiplicative.toAdd s = 0 then (1 : MulAut _) else invMulAut) (α v)
        rw [ite_eq_right hs]
        exact map_inv α v)

/-- Evaluation of `dihedralZ2Endo α` on `inl v`. -/
@[simp] theorem dihedralZ2Endo_inl
    (α : (Fin 2 → Multiplicative ℤ) →* (Fin 2 → Multiplicative ℤ))
    (v : Fin 2 → Multiplicative ℤ) :
    dihedralZ2Endo α (SemidirectProduct.inl v) = SemidirectProduct.inl (α v) :=
  SemidirectProduct.lift_inl _ _ _ v

/-- Evaluation of `dihedralZ2Endo α` on `inr s`. -/
@[simp] theorem dihedralZ2Endo_inr
    (α : (Fin 2 → Multiplicative ℤ) →* (Fin 2 → Multiplicative ℤ))
    (s : Multiplicative (ZMod 2)) :
    dihedralZ2Endo α (SemidirectProduct.inr s) = SemidirectProduct.inr s :=
  SemidirectProduct.lift_inr _ _ _ s

/-- `dihedralZ2Endo α` preserves `dihedralZ2Normal`. -/
theorem dihedralZ2Endo_map_le (α : (Fin 2 → Multiplicative ℤ) →* (Fin 2 → Multiplicative ℤ)) :
    dihedralZ2Normal.map (dihedralZ2Endo α) ≤ dihedralZ2Normal := by
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨α v, (dihedralZ2Endo_inl α v).symm⟩

/-- `dihedralZ2Endo α` induces the identity on `DihedralZ2 ⧸ dihedralZ2Normal`. -/
theorem dihedralZ2Endo_quotient_id
    (α : (Fin 2 → Multiplicative ℤ) →* (Fin 2 → Multiplicative ℤ)) :
    ∀ g : DihedralZ2, QuotientGroup.mk' dihedralZ2Normal (dihedralZ2Endo α g) =
      QuotientGroup.mk' dihedralZ2Normal g := fun ⟨v, s⟩ ↦ by
  have hprod : (⟨v, s⟩ : DihedralZ2) = SemidirectProduct.inl v * SemidirectProduct.inr s :=
    SemidirectProduct.mk_eq_inl_mul_inr s v
  rw [hprod, map_mul, map_mul, dihedralZ2Endo_inl, dihedralZ2Endo_inr]
  change QuotientGroup.mk (SemidirectProduct.inl (α v) * SemidirectProduct.inr s) =
    QuotientGroup.mk (SemidirectProduct.inl v * SemidirectProduct.inr s)
  rw [QuotientGroup.eq]
  refine ⟨(dihedralZ2Action s⁻¹) ((α v)⁻¹ * v), ?_⟩
  have h_eq : ((SemidirectProduct.inl (α v) * SemidirectProduct.inr s : DihedralZ2))⁻¹ *
      (SemidirectProduct.inl v * SemidirectProduct.inr s) =
      SemidirectProduct.inr s⁻¹ * (SemidirectProduct.inl ((α v)⁻¹ * v)) *
        SemidirectProduct.inr s := by
    rw [mul_inv_rev, map_mul, map_inv (f := (SemidirectProduct.inl :
        (Fin 2 → Multiplicative ℤ) →* DihedralZ2)),
      map_inv (f := (SemidirectProduct.inr :
        Multiplicative (ZMod 2) →* DihedralZ2))]
    group
  rw [h_eq]
  have hinl := SemidirectProduct.inl_aut (φ := dihedralZ2Action) s⁻¹ ((α v)⁻¹ * v)
  simpa only [inv_inv] using hinl

private lemma abelianRank_dihedralZ2Normal : abelianRank dihedralZ2Normal = 2 := by
  let _ : IsMulCommutative dihedralZ2Normal := dihedralZ2Normal_comm
  let e : (Fin 2 → Multiplicative ℤ) ≃* dihedralZ2Normal :=
    MulEquiv.ofBijective (SemidirectProduct.inl.codRestrict dihedralZ2Normal fun v ↦ ⟨v, rfl⟩)
      ⟨fun u v h ↦ SemidirectProduct.inl_injective (congrArg Subtype.val h),
        fun ⟨_, ⟨v, rfl⟩⟩ ↦ ⟨v, rfl⟩⟩
  have h_eq : abelianRank dihedralZ2Normal =
      Module.finrank ℤ (Additive (Fin 2 → Multiplicative ℤ)) :=
    (abelianRank_congr_mulEquiv e).symm.trans (abelianRank_eq_finrank _)
  rw [h_eq]
  let e2 : Additive (Fin 2 → Multiplicative ℤ) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun x i ↦ (Additive.toMul x i).toAdd
      invFun := fun v ↦ Additive.ofMul fun i ↦ Multiplicative.ofAdd (v i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (LinearEquiv.finrank_eq e2.toIntLinearEquiv).trans (Module.finrank_fin_fun ℤ)

/-- Helper computing `langEndRank` for `dihedralZ2Endo α` on `g ∈ dihedralZ2Normal` and
`g ∈ dihedralZ2Flip * dihedralZ2Normal`. -/
private lemma langEndRank_dihedralZ2Endo_cases
    (α : (Fin 2 → Multiplicative ℤ) →* (Fin 2 → Multiplicative ℤ))
    (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hα : ∀ (v : Fin 2 → Multiplicative ℤ) (i : Fin 2),
      (α v i).toAdd = M.mulVec (fun j ↦ (v j).toAdd) i)
    (g : DihedralZ2) :
    langEndRank dihedralZ2Normal (dihedralZ2Endo α) (dihedralZ2Endo_map_le α) g =
      if g ∈ dihedralZ2Normal then (1 - M).rank else (1 + M).rank := by
  classical
  let _ : IsMulCommutative dihedralZ2Normal := dihedralZ2Normal_comm
  let _ : CommGroup dihedralZ2Normal :=
    { (inferInstance : Group dihedralZ2Normal) with mul_comm := mul_comm' }
  let e0 : (Fin 2 → Multiplicative ℤ) ≃* dihedralZ2Normal :=
    MulEquiv.ofBijective (SemidirectProduct.inl.codRestrict dihedralZ2Normal fun v ↦ ⟨v, rfl⟩)
      ⟨fun u v h ↦ SemidirectProduct.inl_injective (congrArg Subtype.val h),
        fun ⟨_, ⟨v, rfl⟩⟩ ↦ ⟨v, rfl⟩⟩
  let eN : dihedralZ2Normal ≃* (Fin 2 → Multiplicative ℤ) := e0.symm
  have he0_symm : ∀ v : Fin 2 → Multiplicative ℤ,
      eN ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩ = v := fun v ↦
    e0.symm_apply_eq.mpr rfl
  have hg_mem : g ∈ dihedralZ2Normal ↔ Multiplicative.toAdd g.right = 0 := by
    rw [mem_dihedralZ2Normal_iff]
    refine ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Multiplicative.toAdd.injective h⟩
  let ψ := twistedEndo dihedralZ2Normal (dihedralZ2Endo α) (dihedralZ2Endo_map_le α) g
  let Lψ : dihedralZ2Normal →* dihedralZ2Normal := MonoidHom.commLangHom ψ
  have hrank_ψ : langEndRank dihedralZ2Normal (dihedralZ2Endo α) (dihedralZ2Endo_map_le α) g =
      endRank Lψ := rfl
  let A : Matrix (Fin 2) (Fin 2) ℤ := if g ∈ dihedralZ2Normal then 1 - M else 1 + M
  have hconj : eN.toMonoidHom.comp Lψ = (matrixMulHom A).comp eN.toMonoidHom := by
    ext ⟨_, ⟨v, rfl⟩⟩ i
    apply Multiplicative.toAdd.injective
    have h_conj_apply : ∀ u : Fin 2 → Multiplicative ℤ,
        g * SemidirectProduct.inl u * g⁻¹ = SemidirectProduct.inl (dihedralZ2Action g.right u) := by
      intro u
      have h_g : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
        (SemidirectProduct.inl_left_mul_inr_right g).symm
      have h_in : (SemidirectProduct.inr g.right * SemidirectProduct.inl u *
          (SemidirectProduct.inr g.right)⁻¹ : DihedralZ2) =
          SemidirectProduct.inl (dihedralZ2Action g.right u) := by
        rw [← map_inv (f := (SemidirectProduct.inr :
            Multiplicative (ZMod 2) →* DihedralZ2))]
        exact (SemidirectProduct.inl_aut (φ := dihedralZ2Action) g.right u).symm
      calc g * SemidirectProduct.inl u * g⁻¹
          = SemidirectProduct.inl g.left *
              (SemidirectProduct.inr g.right * SemidirectProduct.inl u *
                (SemidirectProduct.inr g.right)⁻¹) * (SemidirectProduct.inl g.left)⁻¹ := by
            conv_lhs => rw [h_g]
            group
        _ = SemidirectProduct.inl g.left * SemidirectProduct.inl (dihedralZ2Action g.right u) *
              (SemidirectProduct.inl g.left)⁻¹ := by rw [h_in]
        _ = SemidirectProduct.inl (dihedralZ2Action g.right u) := by
            rw [← map_inv, ← map_mul, ← map_mul]
            congr 1
            rw [mul_comm g.left _, mul_inv_cancel_right]
    have h_lψ_val : ((Lψ ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩ : dihedralZ2Normal) : DihedralZ2) =
        SemidirectProduct.inl (v * (dihedralZ2Action g.right (α v))⁻¹) := by
      have hmem : Lψ ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩ =
          ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩ *
            (ψ ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩)⁻¹ := by
        simp [Lψ, MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, div_eq_mul_inv]
      have hψ_val : ((ψ ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩ : dihedralZ2Normal) : DihedralZ2) =
          SemidirectProduct.inl (dihedralZ2Action g.right (α v)) := by
        change g * dihedralZ2Endo α (SemidirectProduct.inl v) * g⁻¹ = _
        rw [dihedralZ2Endo_inl, h_conj_apply (α v)]
      have hc := congrArg Subtype.val hmem
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hψ_val, ← map_inv, ← map_mul] at hc
      exact hc
    have heN_L : eN (Lψ ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩) =
        v * (dihedralZ2Action g.right (α v))⁻¹ := by
      have heq : Lψ ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩ =
          ⟨SemidirectProduct.inl (v * (dihedralZ2Action g.right (α v))⁻¹),
            ⟨v * (dihedralZ2Action g.right (α v))⁻¹, rfl⟩⟩ :=
        Subtype.ext h_lψ_val
      rw [heq, he0_symm]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [heN_L, he0_symm v, matrixMulHom_apply, toAdd_ofAdd]
    change ((v * (dihedralZ2Action g.right (α v))⁻¹) i).toAdd =
      A.mulVec (fun j ↦ (v j).toAdd) i
    rw [Pi.mul_apply, Pi.inv_apply, toAdd_mul, toAdd_inv]
    by_cases hg : g ∈ dihedralZ2Normal
    · have hs0 : Multiplicative.toAdd g.right = 0 := hg_mem.mp hg
      have hact : dihedralZ2Action g.right (α v) = α v := by
        change (if Multiplicative.toAdd g.right = 0 then 1 else invMulAut) (α v) = α v
        rw [ite_eq_left hs0]
        rfl
      have hA : A = 1 - M := ite_eq_left hg
      rw [hact, hα v i, hA, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp [sub_eq_add_neg]
    · have hs0 : Multiplicative.toAdd g.right ≠ 0 := fun h ↦ hg (hg_mem.mpr h)
      have hact : dihedralZ2Action g.right (α v) = (α v)⁻¹ := by
        change (if Multiplicative.toAdd g.right = 0 then 1 else invMulAut) (α v) = (α v)⁻¹
        rw [ite_eq_right hs0]
        rfl
      have hA : A = 1 + M := ite_eq_right hg
      rw [hact, Pi.inv_apply, toAdd_inv, neg_neg, hα v i, hA, Matrix.add_mulVec,
        Matrix.one_mulVec]
      rfl
  rw [hrank_ψ, endRank_conj_mulEquiv eN hconj, endRank_matrixMulHom]
  dsimp only [A]
  split_ifs <;> rfl

/-- For $\varphi_1 = \mathrm{dihedralZ2Endo}\,\mathrm{invMulAut}$ on
$G = \mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$
($\varphi_1|_{\mathbb{Z}^2} = -\mathrm{Id}_{\mathbb{Z}^2}$, $\varphi_1(t) = t$):
- $\beta_{[g_0]_{\varphi_1} \subset G}^S(r) = \Theta(r^2)$ when $g_0 \in \mathbb{Z}^2$,
- $\beta_{[g_0]_{\varphi_1} \subset G}^S(r) = \Theta(1)$ when $g_0 \in t \mathbb{Z}^2$,
- $f_R^S(r) = \Theta(r^2)$ and $f_Q(r) = \Theta(r^2)$. -/
theorem example63_negId_growth (S : Finset DihedralZ2)
    (hS : Subgroup.closure (S : Set DihedralZ2) = ⊤) :
    let φ₁ := dihedralZ2Endo invMulAut
    (∀ g₀ : DihedralZ2,
      BigTheta (twistedConjClassGrowthFn φ₁ g₀ S)
        (fun r ↦ r ^ (if g₀ ∈ dihedralZ2Normal then 2 else 0))) ∧
      BigTheta (twistedConjGrowthFn φ₁ S) (fun r ↦ r ^ 2) ∧
      BigTheta (quotientTwistedConjGrowthFn dihedralZ2Normal φ₁ (dihedralZ2Endo_map_le _))
        (fun r ↦ r ^ 2) := by
  intro φ₁
  let M₁ : Matrix (Fin 2) (Fin 2) ℤ := -1
  have hα₁ : ∀ (v : Fin 2 → Multiplicative ℤ) (i : Fin 2),
      (invMulAut v i).toAdd = M₁.mulVec (fun j ↦ (v j).toAdd) i := fun v i ↦ by
    change (v⁻¹ i).toAdd = (-1 : Matrix (Fin 2) (Fin 2) ℤ).mulVec (fun j ↦ (v j).toAdd) i
    rw [Pi.inv_apply, toAdd_inv, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  have hrank₁ : ∀ g : DihedralZ2,
      langEndRank dihedralZ2Normal φ₁ (dihedralZ2Endo_map_le _) g =
        if g ∈ dihedralZ2Normal then 2 else 0 := fun g ↦ by
    rw [langEndRank_dihedralZ2Endo_cases invMulAut M₁ hα₁ g]
    by_cases hg : g ∈ dihedralZ2Normal
    · rw [ite_eq_left hg, ite_eq_left hg]
      have h2 :
          (1 - M₁ : Matrix (Fin 2) (Fin 2) ℤ) = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        dsimp only [M₁]; ext i j; simp; ring
      rw [h2]
      have hinj :
          Function.Injective (((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin) := by
        intro u v huv
        ext i
        have hi := congrFun huv i
        simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul] at hi
        exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hi
      rw [Matrix.rank, ← (LinearEquiv.ofInjective _ hinj).finrank_eq,
        Module.finrank_fin_fun]
    · rw [ite_eq_right hg, ite_eq_right hg]
      have h0 : (1 + M₁ : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by dsimp only [M₁]; abel
      rw [h0, Matrix.rank_zero]
  have hmin : minLangEndRank dihedralZ2Normal φ₁ (dihedralZ2Endo_map_le _) = 0 := by
    apply le_antisymm
    · calc minLangEndRank dihedralZ2Normal φ₁ (dihedralZ2Endo_map_le _)
          ≤ langEndRank dihedralZ2Normal φ₁ (dihedralZ2Endo_map_le _) dihedralZ2Flip :=
              minLangEndRank_le _ _ _ _
        _ = 0 := by
            rw [hrank₁ dihedralZ2Flip]
            have hnot : dihedralZ2Flip ∉ dihedralZ2Normal := by
              rintro ⟨v, hv⟩
              have h := congrArg SemidirectProduct.right hv
              simp only [SemidirectProduct.right_inl, dihedralZ2Flip,
                SemidirectProduct.right_inr] at h
              have h10 : (1 : ZMod 2) ≠ 0 := by decide
              exact h10 (congrArg Multiplicative.toAdd h).symm
            exact ite_eq_right hnot
    · exact Nat.zero_le _
  have hG_fg : Group.FG DihedralZ2 := Group.fg_iff.mpr ⟨(S : Set DihedralZ2), hS, S.finite_toSet⟩
  refine ⟨fun g₀ ↦ ?_, ?_, ?_⟩
  · rw [← hrank₁ g₀]
    exact twistedConjClassGrowth_of_quotientAbelian_id hS dihedralZ2Normal φ₁
      (dihedralZ2Endo_map_le _) (dihedralZ2Endo_quotient_id _) g₀
  · have h := twistedConjGrowthFn_virtuallyAbelian_bigTheta dihedralZ2Normal φ₁
      (dihedralZ2Endo_map_le _) hS
    rwa [abelianRank_dihedralZ2Normal, hmin] at h
  · have h := quotientTwistedConjGrowthFn_bigTheta dihedralZ2Normal φ₁ (dihedralZ2Endo_map_le _)
    rwa [abelianRank_dihedralZ2Normal, hmin] at h

/-- For $\varphi_2 = \mathrm{Id}_G$ on $G = \mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$:
- $\beta_{[g_0]_{\varphi_2} \subset G}^S(r) = \Theta(1)$ when $g_0 \in \mathbb{Z}^2$,
- $\beta_{[g_0]_{\varphi_2} \subset G}^S(r) = \Theta(r^2)$ when $g_0 \in t \mathbb{Z}^2$,
- $f_R^S(r) = \Theta(r^2)$ and $f_Q(r) = \Theta(r^2)$. -/
theorem example63_id_growth (S : Finset DihedralZ2)
    (hS : Subgroup.closure (S : Set DihedralZ2) = ⊤) :
    let φ₂ : DihedralZ2 →* DihedralZ2 := MonoidHom.id DihedralZ2
    (∀ g₀ : DihedralZ2,
      BigTheta (twistedConjClassGrowthFn φ₂ g₀ S)
        (fun r ↦ r ^ (if g₀ ∈ dihedralZ2Normal then 0 else 2))) ∧
      BigTheta (twistedConjGrowthFn φ₂ S) (fun r ↦ r ^ 2) ∧
      BigTheta (quotientTwistedConjGrowthFn dihedralZ2Normal φ₂
        (by rw [Subgroup.map_id])) (fun r ↦ r ^ 2) := by
  intro φ₂
  have hφ₂_eq : φ₂ = dihedralZ2Endo (MonoidHom.id _) := by
    apply MonoidHom.ext
    intro g
    have h_g : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
      (SemidirectProduct.inl_left_mul_inr_right g).symm
    conv_rhs => rw [h_g, map_mul, dihedralZ2Endo_inl, dihedralZ2Endo_inr]
    change g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right
    exact h_g
  let M₂ : Matrix (Fin 2) (Fin 2) ℤ := 1
  have hα₂ : ∀ (v : Fin 2 → Multiplicative ℤ) (i : Fin 2),
      ((MonoidHom.id _) v i).toAdd = M₂.mulVec (fun j ↦ (v j).toAdd) i := fun v i ↦ by
    dsimp only [M₂]; rw [Matrix.one_mulVec]; rfl
  have hrank₂ : ∀ g : DihedralZ2,
      langEndRank dihedralZ2Normal (dihedralZ2Endo (MonoidHom.id _))
        (dihedralZ2Endo_map_le _) g =
        if g ∈ dihedralZ2Normal then 0 else 2 := fun g ↦ by
    rw [langEndRank_dihedralZ2Endo_cases (MonoidHom.id _) M₂ hα₂ g]
    by_cases hg : g ∈ dihedralZ2Normal
    · rw [ite_eq_left hg, ite_eq_left hg]
      have h0 : (1 - M₂ : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by dsimp only [M₂]; abel
      rw [h0, Matrix.rank_zero]
    · rw [ite_eq_right hg, ite_eq_right hg]
      have h2 :
          (1 + M₂ : Matrix (Fin 2) (Fin 2) ℤ) = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        dsimp only [M₂]; ext i j; simp; ring
      rw [h2]
      have hinj :
          Function.Injective (((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin) := by
        intro u v huv
        ext i
        have hi := congrFun huv i
        simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul] at hi
        exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hi
      rw [Matrix.rank, ← (LinearEquiv.ofInjective _ hinj).finrank_eq, Module.finrank_fin_fun]
  have hmin : minLangEndRank dihedralZ2Normal (dihedralZ2Endo (MonoidHom.id _))
      (dihedralZ2Endo_map_le _) = 0 := by
    apply le_antisymm
    · calc minLangEndRank dihedralZ2Normal (dihedralZ2Endo (MonoidHom.id _))
            (dihedralZ2Endo_map_le _)
          ≤ langEndRank dihedralZ2Normal (dihedralZ2Endo (MonoidHom.id _))
              (dihedralZ2Endo_map_le _) 1 :=
              minLangEndRank_le _ _ _ _
        _ = 0 := by rw [hrank₂ 1, ite_eq_left dihedralZ2Normal.one_mem]
    · exact Nat.zero_le _
  have hG_fg : Group.FG DihedralZ2 := Group.fg_iff.mpr ⟨(S : Set DihedralZ2), hS, S.finite_toSet⟩
  have h_res := (fun g₀ ↦ twistedConjClassGrowth_of_quotientAbelian_id hS dihedralZ2Normal
      (dihedralZ2Endo (MonoidHom.id _)) (dihedralZ2Endo_map_le _) (dihedralZ2Endo_quotient_id _) g₀)
  have h_R := twistedConjGrowthFn_virtuallyAbelian_bigTheta dihedralZ2Normal
    (dihedralZ2Endo (MonoidHom.id _)) (dihedralZ2Endo_map_le _) hS
  have h_Q := quotientTwistedConjGrowthFn_bigTheta dihedralZ2Normal
    (dihedralZ2Endo (MonoidHom.id _)) (dihedralZ2Endo_map_le _)
  rw [abelianRank_dihedralZ2Normal, hmin] at h_R h_Q
  refine ⟨fun g₀ ↦ ?_, ?_, ?_⟩
  · have hg := h_res g₀
    rw [hrank₂ g₀] at hg
    simpa only [← hφ₂_eq] using hg
  · simpa only [← hφ₂_eq] using h_R
  · have hq_eq : quotientTwistedConjGrowthFn dihedralZ2Normal φ₂ (by rw [Subgroup.map_id]) =
        quotientTwistedConjGrowthFn dihedralZ2Normal (dihedralZ2Endo (MonoidHom.id _))
          (dihedralZ2Endo_map_le _) := by
      congr 1
    simpa only [hq_eq] using h_Q

/-- For $\varphi_3 = \mathrm{dihedralZ2Endo}\,\mathrm{reflMulAut}$ on
$G = \mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$
($\varphi_3|_{\mathbb{Z}^2} = \mathrm{diag}(-1, 1)$, $\varphi_3(t) = t$), every twisted conjugacy
class, the Reidemeister growth $f_R^S$, and the quotient growth $f_Q$ all satisfy
$\beta_{[g_0]_{\varphi_3} \subset G}^S(r) = \Theta(r)$, $f_R^S(r) = \Theta(r)$, and
$f_Q(r) = \Theta(r)$. -/
theorem example63_refl_growth (S : Finset DihedralZ2)
    (hS : Subgroup.closure (S : Set DihedralZ2) = ⊤) :
    let φ₃ := dihedralZ2Endo reflMulAut
    (∀ g₀ : DihedralZ2,
      BigTheta (twistedConjClassGrowthFn φ₃ g₀ S) (fun r ↦ r ^ 1)) ∧
      BigTheta (twistedConjGrowthFn φ₃ S) (fun r ↦ r ^ 1) ∧
      BigTheta (quotientTwistedConjGrowthFn dihedralZ2Normal φ₃ (dihedralZ2Endo_map_le _))
        (fun r ↦ r ^ 1) := by
  intro φ₃
  let M₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![(-1 : ℤ), 1]
  have hα₃ : ∀ (v : Fin 2 → Multiplicative ℤ) (i : Fin 2),
      (reflMulAut v i).toAdd = M₃.mulVec (fun j ↦ (v j).toAdd) i := fun v i ↦ by
    rw [reflMulAut_apply]
    fin_cases i
    · simp [M₃, Matrix.mulVec_diagonal]
    · simp [M₃, Matrix.mulVec_diagonal]
  have hrank₃ : ∀ g : DihedralZ2,
      langEndRank dihedralZ2Normal φ₃ (dihedralZ2Endo_map_le _) g = 1 := fun g ↦ by
    rw [langEndRank_dihedralZ2Endo_cases reflMulAut M₃ hα₃ g]
    have h_diag_rank : ∀ d₀ d₁ : ℤ, d₀ ≠ 0 → d₁ = 0 →
        (Matrix.diagonal ![d₀, d₁]).rank = 1 := by
      intro d₀ d₁ hd₀ hd₁
      let L : ℤ ≃ₗ[ℤ] LinearMap.range (Matrix.diagonal ![d₀, d₁]).mulVecLin :=
        { toFun := fun k ↦ ⟨![k * d₀, 0], ⟨![k, 0], by
            ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, hd₁, mul_comm]⟩⟩
          invFun := fun y ↦ (y.1 0) / d₀
          left_inv := fun k ↦ by simp [Int.mul_ediv_cancel k hd₀]
          right_inv := fun ⟨y, v, hv⟩ ↦ Subtype.ext (by
            ext i
            have hv0 := congrFun hv 0
            have hv1 := congrFun hv 1
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
              Matrix.cons_val_one, hd₁, zero_mul] at hv0 hv1
            fin_cases i
            · change (y 0 / d₀) * d₀ = y 0
              rw [← hv0, Int.mul_ediv_cancel_left _ hd₀, mul_comm]
            · exact hv1)
          map_add' := fun a b ↦ Subtype.ext (by ext i; fin_cases i <;> simp [add_mul])
          map_smul' := fun c a ↦ Subtype.ext (by ext i; fin_cases i <;> simp [mul_assoc]) }
      rw [Matrix.rank, ← L.finrank_eq, Module.finrank_self]
    by_cases hg : g ∈ dihedralZ2Normal
    · rw [ite_eq_left hg]
      have h1M : (1 - M₃ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.diagonal ![2, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M₃]
      rw [h1M]
      exact h_diag_rank 2 0 (by decide) rfl
    · rw [ite_eq_right hg]
      have h1M : (1 + M₃ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.diagonal ![0, 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M₃]
      rw [h1M]
      let swap : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
        { toFun := fun x ↦ ![x 1, x 0]
          invFun := fun x ↦ ![x 1, x 0]
          left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
          map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }
      have h_eq_ran : (Matrix.diagonal ![0, (2 : ℤ)]).rank =
          (Matrix.diagonal ![(2 : ℤ), 0]).rank := by
        have hcomp : swap.toLinearMap.comp (Matrix.diagonal ![0, (2 : ℤ)]).mulVecLin =
            (Matrix.diagonal ![(2 : ℤ), 0]).mulVecLin.comp swap.toLinearMap := by
          ext v i; fin_cases i <;> simp [swap, Matrix.mulVec_diagonal]
        rw [Matrix.rank, Matrix.rank, ← LinearEquiv.finrank_map_eq swap, ← LinearMap.range_comp,
          hcomp, LinearMap.range_comp_of_range_eq_top _ swap.range]
      rw [h_eq_ran]
      exact h_diag_rank 2 0 (by decide) rfl
  have hmin : minLangEndRank dihedralZ2Normal φ₃ (dihedralZ2Endo_map_le _) = 1 := by
    apply le_antisymm
    · calc minLangEndRank dihedralZ2Normal φ₃ (dihedralZ2Endo_map_le _)
          ≤ langEndRank dihedralZ2Normal φ₃ (dihedralZ2Endo_map_le _) 1 :=
              minLangEndRank_le _ _ _ _
        _ = 1 := hrank₃ 1
    · exact Nat.le_of_not_lt fun hlt ↦ by
        obtain ⟨g, hg⟩ := exists_langEndRank_eq_minLangEndRank dihedralZ2Normal φ₃
          (dihedralZ2Endo_map_le _)
        rw [hrank₃ g] at hg
        omega
  have hG_fg : Group.FG DihedralZ2 := Group.fg_iff.mpr ⟨(S : Set DihedralZ2), hS, S.finite_toSet⟩
  refine ⟨fun g₀ ↦ ?_, ?_, ?_⟩
  · rw [← hrank₃ g₀]
    exact twistedConjClassGrowth_of_quotientAbelian_id hS dihedralZ2Normal φ₃
      (dihedralZ2Endo_map_le _) (dihedralZ2Endo_quotient_id _) g₀
  · have h := twistedConjGrowthFn_virtuallyAbelian_bigTheta dihedralZ2Normal φ₃
      (dihedralZ2Endo_map_le _) hS
    rwa [abelianRank_dihedralZ2Normal, hmin] at h
  · have h := quotientTwistedConjGrowthFn_bigTheta dihedralZ2Normal φ₃ (dihedralZ2Endo_map_le _)
    rwa [abelianRank_dihedralZ2Normal, hmin] at h

end ConcreteExample63

end Papers.arxiv_2401_05046

end
