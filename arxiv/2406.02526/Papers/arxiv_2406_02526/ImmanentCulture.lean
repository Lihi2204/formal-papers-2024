module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2406_02526.CircleInvariants
public import Papers.arxiv_2406_02526.CulturedSets

import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The Immanent Culture on a Group and Tuple-Indicator Polynomial Vanishing

This module formalizes the immanent culture on an arbitrary group and the tuple-indicator
factorization and polynomial vanishing identities of S. S. Podkorytov, *Homotopy similarity of
maps. Maps of the circle* (`arXiv:2406.02526`), under standard Lean axioms.

First, for any group `G`, we show that the subsets of rational-valued functions `f : G → ℚ` of
algebraic group-ring degree `groupFuncDegree f ≤ s` form a filtered `ℚ`-subalgebra of `G → ℚ`
closed under pointwise multiplication across degrees (`groupFuncDegree_mul_le`), defining the
immanent culture `immanentCulture G : Culture G`. We also establish functoriality of
`immanentCulture` along group homomorphisms `φ : G →* H`
(`isCulturalMorphism_immanentCulture_of_monoidHom`) and group isomorphisms
(`isCulturalImmersion_immanentCulture_of_mulEquiv`).

Second, for finite families of `n`-tuples in `G`, we construct injective finite covers
`g : Fin m → G` (`exists_injective_cover_tuples`), define the integer equality-indicator vector
`tupleIndicatorInt g w : Fin (n * m) → ℤ`, prove the ordered product factorization
`tupleProd_eq_prod_indicator_zpow`, and prove that any rational multivariate polynomial `P` of
total degree at most `r` evaluates to zero against a weighted sum of tuple-indicator vectors
whenever all coordinate projections of cardinality at most `r` vanish
(`sum_zsmul_eval_tupleIndicatorInt_eq_zero`).

## Main declarations

* `Papers.arxiv_2406_02526.immanentCulture`,
  `Papers.arxiv_2406_02526.immanentCulture_submodule_def`,
  `Papers.arxiv_2406_02526.mem_immanentCulture_iff`,
  `Papers.arxiv_2406_02526.mem_immanentCulture_iff_liftGroupRing`: the immanent culture on a
  group `G` filtered by `groupFuncDegree f ≤ s`.
* `Papers.arxiv_2406_02526.groupFuncDegree_mul_le`,
  `Papers.arxiv_2406_02526.groupFuncDegree_comp_monoidHom_le`,
  `Papers.arxiv_2406_02526.isCulturalMorphism_immanentCulture_of_monoidHom`,
  `Papers.arxiv_2406_02526.isCulturalImmersion_immanentCulture_of_mulEquiv`: subadditivity of
  algebraic degree under pointwise multiplication and functoriality of `immanentCulture`.
* `Papers.arxiv_2406_02526.exists_injective_cover_tuples`,
  `Papers.arxiv_2406_02526.tupleIndicatorInt`,
  `Papers.arxiv_2406_02526.tupleProd_eq_prod_indicator_zpow`: finite injective cover of tuple
  entries, integer indicator coordinates, and ordered product factorization.
* `Papers.arxiv_2406_02526.sum_zsmul_eval_tupleIndicatorInt_eq_zero`: vanishing of weighted
  rational polynomial evaluations on tuple indicators under `≤ r`-coordinate projection vanishing.

## Source correspondence

* Source file: `sim-1.tex` (`arXiv:2406.02526`)
* §7 (lines 1307–1309, immanent culture on a group): `immanentCulture`,
  `immanentCulture_submodule_def`, `mem_immanentCulture_iff`,
  `isCulturalMorphism_immanentCulture_of_monoidHom`.
* §11 (lines 2184–2261, indicator factorization and equation `(summa)` in Lemma 11.1):
  `exists_injective_cover_tuples`, `tupleIndicatorInt`, `tupleProd_eq_prod_indicator_zpow`,
  `sum_zsmul_eval_tupleIndicatorInt_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_02526

/-! ### 1. The Immanent Culture on a Group (§7) -/

private lemma liftGroupRing_add_fn {G L : Type*} [AddCommGroup L] (f₁ f₂ : G → L)
    (x : MonoidAlgebra ℤ G) :
    liftGroupRing (f₁ + f₂) x = liftGroupRing f₁ x + liftGroupRing f₂ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_add_add_comm]
  | single g c => simp [liftGroupRing_single]

private lemma liftGroupRing_smul_fn {G : Type*} (q : ℚ) (f : G → ℚ) (x : MonoidAlgebra ℤ G) :
    liftGroupRing (q • f) x = q * liftGroupRing f x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | single g c => simp only [liftGroupRing_single, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; ring

private lemma liftGroupRing_const_one {G : Type*} [Group G] (x : MonoidAlgebra ℤ G) :
    liftGroupRing (1 : G → ℚ) x = (MonoidAlgebra.augmentation ℤ G x : ℚ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Int.cast_add]
  | single g c => simp [liftGroupRing_single, MonoidAlgebra.augmentation_single]

private lemma mem_span_one_sub_single_of_mem_augmentationIdeal {G : Type*} [Group G]
    {x : MonoidAlgebra ℤ G} (hx : x ∈ augmentationIdeal G) :
    x ∈ Submodule.span ℤ (Set.range fun g : G ↦ 1 - MonoidAlgebra.single g (1 : ℤ)) := by
  have hdiff : x - MonoidAlgebra.single 1 (MonoidAlgebra.augmentation ℤ G x) ∈
      Submodule.span ℤ (Set.range fun g : G ↦ 1 - MonoidAlgebra.single g (1 : ℤ)) := by
    clear hx
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simpa only [map_add, MonoidAlgebra.single_add, add_sub_add_comm] using add_mem hx hy
    | single g c =>
      rw [MonoidAlgebra.augmentation_single]
      have hsc (u : G) : c • MonoidAlgebra.single u (1 : ℤ) = MonoidAlgebra.single u c := by
        ext k; simp
      have hrewrite : MonoidAlgebra.single g c - MonoidAlgebra.single 1 c =
          (-c) • (1 - MonoidAlgebra.single g (1 : ℤ)) := by
        rw [neg_smul, smul_sub, MonoidAlgebra.one_def, hsc 1, hsc g, neg_sub]
      rw [hrewrite]; exact Submodule.smul_mem _ (-c) (Submodule.subset_span ⟨g, rfl⟩)
  rwa [mem_augmentationIdeal_iff.mp hx, MonoidAlgebra.single_zero, sub_zero] at hdiff

private def translateRight {G : Type*} [Mul G] (g : G) (f : G → ℚ) : G → ℚ := fun x ↦ f (x * g)
private def diffOp {G : Type*} [Mul G] (g : G) (f : G → ℚ) : G → ℚ := fun x ↦ f x - f (x * g)

private lemma liftGroupRing_translateRight {G : Type*} [Group G] (g : G) (f : G → ℚ)
    (u : MonoidAlgebra ℤ G) :
    liftGroupRing (translateRight g f) u =
      liftGroupRing f (u * MonoidAlgebra.single g (1 : ℤ)) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_mul, map_add]
  | single x c =>
    rw [MonoidAlgebra.single_mul_single, mul_one, liftGroupRing_single, liftGroupRing_single,
      translateRight]

private lemma liftGroupRing_diffOp {G : Type*} [Group G] (g : G) (f : G → ℚ)
    (u : MonoidAlgebra ℤ G) :
    liftGroupRing (diffOp g f) u =
      liftGroupRing f (u * (1 - MonoidAlgebra.single g (1 : ℤ))) := by
  have hsub : diffOp g f = f + (-1 : ℚ) • translateRight g f := by
    ext x; simp [diffOp, translateRight, sub_eq_add_neg]
  rw [hsub, liftGroupRing_add_fn, liftGroupRing_smul_fn, liftGroupRing_translateRight,
    mul_sub, mul_one, map_sub]
  ring

private lemma diffOp_mul {G : Type*} [Mul G] (g : G) (f₁ f₂ : G → ℚ) :
    diffOp g (f₁ * f₂) = diffOp g f₁ * f₂ + translateRight g f₁ * diffOp g f₂ := by
  ext x; simp only [diffOp, translateRight, Pi.mul_apply, Pi.add_apply]; ring

private lemma groupFuncDegree_add_le {G : Type*} [Group G] {s : ℕ} {f₁ f₂ : G → ℚ}
    (h₁ : groupFuncDegree f₁ ≤ (s : WithBot ℕ∞)) (h₂ : groupFuncDegree f₂ ≤ (s : WithBot ℕ∞)) :
    groupFuncDegree (f₁ + f₂) ≤ (s : WithBot ℕ∞) := by
  rw [groupFuncDegree_le_natCast_iff] at h₁ h₂ ⊢
  intro x hx; rw [liftGroupRing_add_fn, h₁ x hx, h₂ x hx, add_zero]

private lemma groupFuncDegree_smul_le {G : Type*} [Group G] {s : ℕ} (q : ℚ) {f : G → ℚ}
    (hf : groupFuncDegree f ≤ (s : WithBot ℕ∞)) :
    groupFuncDegree (q • f) ≤ (s : WithBot ℕ∞) := by
  rw [groupFuncDegree_le_natCast_iff] at hf ⊢
  intro x hx; rw [liftGroupRing_smul_fn, hf x hx, mul_zero]

private lemma mul_single_mem_augmentationIdeal_pow_succ {G : Type*} [Group G] {s : ℕ} (g : G)
    {u : MonoidAlgebra ℤ G} (hu : u ∈ augmentationIdeal G ^ (s + 1)) :
    u * MonoidAlgebra.single g (1 : ℤ) ∈ augmentationIdeal G ^ (s + 1) := by
  rw [Submodule.pow_succ] at hu ⊢
  refine Submodule.mul_induction_on hu (fun a ha b hb ↦ ?_)
    (fun x y hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
  rw [mul_assoc]; refine Submodule.mul_mem_mul ha ?_
  rw [mem_augmentationIdeal_iff] at hb ⊢; rw [map_mul, hb, zero_mul]

private lemma groupFuncDegree_translateRight_le {G : Type*} [Group G] {s : ℕ} (g : G)
    {f : G → ℚ} (hf : groupFuncDegree f ≤ (s : WithBot ℕ∞)) :
    groupFuncDegree (translateRight g f) ≤ (s : WithBot ℕ∞) := by
  rw [groupFuncDegree_le_natCast_iff] at hf ⊢
  intro u hu; rw [liftGroupRing_translateRight]
  exact hf _ (mul_single_mem_augmentationIdeal_pow_succ g hu)

private lemma groupFuncDegree_diffOp_le {G : Type*} [Group G] {s : ℕ} (g : G) {f : G → ℚ}
    (hf : groupFuncDegree f ≤ ((s + 1 : ℕ) : WithBot ℕ∞)) :
    groupFuncDegree (diffOp g f) ≤ (s : WithBot ℕ∞) := by
  rw [groupFuncDegree_le_natCast_iff] at hf ⊢
  intro u hu; rw [liftGroupRing_diffOp]
  exact hf _ (Submodule.pow_succ (augmentationIdeal G) ▸
    Submodule.mul_mem_mul hu (one_sub_single_mem_augmentationIdeal g))

private lemma groupFuncDegree_le_succ_of_forall_diffOp {G : Type*} [Group G] {m : ℕ}
    {f : G → ℚ} (h : ∀ g : G, groupFuncDegree (diffOp g f) ≤ (m : WithBot ℕ∞)) :
    groupFuncDegree f ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := by
  rw [groupFuncDegree_le_natCast_iff]; intro w hw; rw [Submodule.pow_succ] at hw
  refine Submodule.mul_induction_on hw (fun u hu v hv ↦ ?_)
    (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
  have hv_span := mem_span_one_sub_single_of_mem_augmentationIdeal hv
  have hker : ∀ z ∈ Submodule.span ℤ (Set.range fun g : G ↦ 1 - MonoidAlgebra.single g (1 : ℤ)),
      liftGroupRing f (u * z) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ hg =>
      rcases hg with ⟨g, rfl⟩
      rw [← liftGroupRing_diffOp]
      exact (groupFuncDegree_le_natCast_iff m).mp (h g) u hu
    | zero => simp
    | add v₁ v₂ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
    | smul c v₁ _ h₁ => rw [mul_smul_comm, map_zsmul, h₁, smul_zero]
  exact hker v hv_span

private lemma eq_const_of_groupFuncDegree_le_zero {G : Type*} [Group G] {f : G → ℚ}
    (hf : groupFuncDegree f ≤ ((0 : ℕ) : WithBot ℕ∞)) (g : G) : f g = f 1 := by
  have h0 := (groupFuncDegree_le_natCast_iff 0).mp hf (1 - MonoidAlgebra.single g (1 : ℤ))
    (by rw [Submodule.pow_one]; exact one_sub_single_mem_augmentationIdeal g)
  rw [map_sub, liftGroupRing_one, liftGroupRing_single_one, sub_eq_zero] at h0
  exact h0.symm

private lemma groupFuncDegree_mul_le_aux {G : Type*} [Group G] :
    ∀ (N : ℕ) {s t : ℕ}, s + t = N → ∀ {f h : G → ℚ},
      groupFuncDegree f ≤ (s : WithBot ℕ∞) → groupFuncDegree h ≤ (t : WithBot ℕ∞) →
      groupFuncDegree (f * h) ≤ (N : WithBot ℕ∞)
  | N, 0, t, hN, f, h, hf, hh => by
    rw [zero_add] at hN; subst hN
    have heq : f * h = f 1 • h := by ext x; simp [eq_const_of_groupFuncDegree_le_zero hf x]
    rw [heq]; exact groupFuncDegree_smul_le (f 1) hh
  | N, s + 1, 0, hN, f, h, hf, hh => by
    rw [add_zero] at hN; subst hN
    have heq : f * h = h 1 • f := by
      ext x; simp [eq_const_of_groupFuncDegree_le_zero hh x, mul_comm]
    rw [heq]; exact groupFuncDegree_smul_le (h 1) hf
  | 0, s + 1, t + 1, hN, _, _, _, _ => by omega
  | m + 1, s + 1, t + 1, hN, f, h, hf, hh => by
    refine groupFuncDegree_le_succ_of_forall_diffOp fun g ↦ ?_
    rw [diffOp_mul]
    exact groupFuncDegree_add_le
      (groupFuncDegree_mul_le_aux m (by omega) (groupFuncDegree_diffOp_le g hf) hh)
      (groupFuncDegree_mul_le_aux m (by omega) (groupFuncDegree_translateRight_le g hf)
        (groupFuncDegree_diffOp_le g hh))

/-- Pointwise multiplication of rational functions on a group `G` is subadditive with respect to
algebraic group-ring degree bounds: if `f` has degree at most `s` and `h` has degree at most `t`,
then `f * h` has degree at most `s + t`. -/
theorem groupFuncDegree_mul_le {G : Type*} [Group G] {s t : ℕ} {f h : G → ℚ}
    (hf : groupFuncDegree f ≤ (s : WithBot ℕ∞)) (hh : groupFuncDegree h ≤ (t : WithBot ℕ∞)) :
    groupFuncDegree (f * h) ≤ ((s + t : ℕ) : WithBot ℕ∞) :=
  groupFuncDegree_mul_le_aux (s + t) rfl hf hh

/-- The immanent culture on a group `G`, whose degree-`s` `ℚ`-submodule consists of all functions
`f : G → ℚ` of algebraic group-ring degree `groupFuncDegree f ≤ s`. -/
def immanentCulture (G : Type*) [Group G] : Culture G where
  submodule s :=
    { carrier := {f : G → ℚ | groupFuncDegree f ≤ (s : WithBot ℕ∞)}
      zero_mem' := by
        change groupFuncDegree (0 : G → ℚ) ≤ (s : WithBot ℕ∞)
        rw [(groupFuncDegree_eq_bot_iff (f := (0 : G → ℚ))).mpr fun _ ↦ rfl]
        exact bot_le
      add_mem' := fun h₁ h₂ ↦ groupFuncDegree_add_le h₁ h₂
      smul_mem' := fun q _ hf ↦ groupFuncDegree_smul_le q hf }
  mono s t hst f hf := by
    change groupFuncDegree f ≤ (t : WithBot ℕ∞)
    exact le_trans hf (Nat.cast_le.mpr hst)
  one_mem := by
    change groupFuncDegree (1 : G → ℚ) ≤ ((0 : ℕ) : WithBot ℕ∞)
    rw [groupFuncDegree_le_natCast_iff]; intro x hx
    rw [Submodule.pow_one, mem_augmentationIdeal_iff] at hx
    rw [liftGroupRing_const_one, hx, Int.cast_zero]
  mul_mem hf hg := groupFuncDegree_mul_le hf hg

/-- Definitional characterization of the degree-`s` submodule of `immanentCulture G`. -/
theorem immanentCulture_submodule_def (G : Type*) [Group G] (s : ℕ) :
    ((immanentCulture G).submodule s : Set (G → ℚ)) =
      {f : G → ℚ | groupFuncDegree f ≤ (s : WithBot ℕ∞)} := by
  rw [immanentCulture]; rfl

@[simp, grind =]
theorem mem_immanentCulture_iff {G : Type*} [Group G] {s : ℕ} {f : G → ℚ} :
    f ∈ (immanentCulture G).submodule s ↔ groupFuncDegree f ≤ (s : WithBot ℕ∞) := by
  rw [immanentCulture]; rfl

/-- Group-ring annihilation characterization of membership in
`(immanentCulture G).submodule s`. -/
theorem mem_immanentCulture_iff_liftGroupRing {G : Type*} [Group G] {s : ℕ} {f : G → ℚ} :
    f ∈ (immanentCulture G).submodule s ↔
      ∀ x ∈ augmentationIdeal G ^ (s + 1), liftGroupRing f x = 0 :=
  mem_immanentCulture_iff.trans (groupFuncDegree_le_natCast_iff s)

private lemma liftGroupRing_comp_monoidHom {G H L : Type*} [Group G] [Group H] [AddCommGroup L]
    (φ : G →* H) (f : H → L) (x : MonoidAlgebra ℤ G) :
    liftGroupRing (f ∘ φ) x = liftGroupRing f (MonoidAlgebra.mapDomainRingHom ℤ φ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single g c => simp [MonoidAlgebra.mapDomainRingHom]

private lemma mapDomainRingHom_mem_augmentationIdeal_pow {G H : Type*} [Group G] [Group H]
    (φ : G →* H) :
    ∀ (n : ℕ) {x : MonoidAlgebra ℤ G}, x ∈ augmentationIdeal G ^ n →
      MonoidAlgebra.mapDomainRingHom ℤ φ x ∈ augmentationIdeal H ^ n
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | m + 1, x, hx => by
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_)
      (fun u v hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    rw [map_mul]
    refine Submodule.mul_mem_mul (mapDomainRingHom_mem_augmentationIdeal_pow φ m ha) ?_
    rw [mem_augmentationIdeal_iff] at hb ⊢
    have haug := RingHom.congr_fun
      (MonoidAlgebra.augmentation_comp_mapDomainRingHom (R := ℤ) φ) b
    rw [RingHom.comp_apply] at haug; rw [haug, hb]

/-- Precomposing a function `f : H → L` with a group homomorphism `φ : G →* H` does not increase
its algebraic group-ring degree. -/
theorem groupFuncDegree_comp_monoidHom_le {G H L : Type*} [Group G] [Group H] [AddCommGroup L]
    (φ : G →* H) (f : H → L) :
    groupFuncDegree (f ∘ φ) ≤ groupFuncDegree f := by
  generalize hd : groupFuncDegree f = d
  cases d with
  | bot =>
    have hf0 := groupFuncDegree_eq_bot_iff.mp hd
    have hbot : groupFuncDegree (f ∘ φ) = ⊥ := groupFuncDegree_eq_bot_iff.mpr fun g ↦ hf0 (φ g)
    rw [hbot]
  | coe a =>
    cases a with
    | top =>
      cases groupFuncDegree (f ∘ φ) with
      | bot => exact bot_le
      | coe _ => exact WithBot.coe_le_coe.mpr le_top
    | coe s =>
      change groupFuncDegree f = (s : WithBot ℕ∞) at hd
      change groupFuncDegree (f ∘ φ) ≤ (s : WithBot ℕ∞)
      have hfs : groupFuncDegree f ≤ (s : WithBot ℕ∞) := hd.le
      rw [groupFuncDegree_le_natCast_iff] at hfs ⊢
      intro x hx; rw [liftGroupRing_comp_monoidHom]
      exact hfs _ (mapDomainRingHom_mem_augmentationIdeal_pow φ (s + 1) hx)

/-- Every group homomorphism `φ : G →* H` is a cultural morphism with respect to the immanent
cultures on `G` and `H`. -/
theorem isCulturalMorphism_immanentCulture_of_monoidHom {G H : Type*} [Group G] [Group H]
    (φ : G →* H) : IsCulturalMorphism (immanentCulture G) (immanentCulture H) φ := by
  rw [isCulturalMorphism_iff]; intro s u hu
  rw [mem_immanentCulture_iff] at hu ⊢
  exact (groupFuncDegree_comp_monoidHom_le φ u).trans hu

/-- Every group isomorphism `e : G ≃* H` is a cultural immersion with respect to the immanent
cultures on `G` and `H`. -/
theorem isCulturalImmersion_immanentCulture_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : IsCulturalImmersion (immanentCulture G) (immanentCulture H) e := by
  rw [isCulturalImmersion_iff]
  refine ⟨isCulturalMorphism_immanentCulture_of_monoidHom e.toMonoidHom, fun s v hv ↦ ?_⟩
  refine ⟨v ∘ e.symm, (isCulturalMorphism_iff _ _ _).mp
    (isCulturalMorphism_immanentCulture_of_monoidHom e.symm.toMonoidHom) s v hv, ?_⟩
  ext x; simp

/-! ### 2. Tuple-Indicator Factorization and Polynomial Vanishing (§11, Lemma 11.1) -/

/-- Any finite family of `n`-tuples `z : ι → Fin n → G` admits an injective map `g : Fin m → G`
whose image contains all entries `z i k`. -/
theorem exists_injective_cover_tuples {G ι : Type*} [_root_.Finite ι] {n : ℕ}
    (z : ι → Fin n → G) :
    ∃ (m : ℕ) (g : Fin m → G),
      Function.Injective g ∧ ∀ (i : ι) (k : Fin n), ∃ l : Fin m, z i k = g l := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset G := Finset.univ.image (fun p : ι × Fin n ↦ z p.1 p.2)
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun l ↦ (e l).1, Subtype.val_injective.comp e.injective, fun i k ↦ ?_⟩
  refine ⟨e.symm ⟨z i k, Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩⟩, ?_⟩
  simp

/-- The integer equality-indicator vector in `Fin (n * m) → ℤ` associated to `w : Fin n → G`
and reference tuple `g : Fin m → G`, equal to `1` at `finProdFinEquiv (k, l)` when `w k = g l`
and `0` otherwise. -/
noncomputable def tupleIndicatorInt {G : Type*} {n m : ℕ} (g : Fin m → G) (w : Fin n → G)
    (p : Fin (n * m)) : ℤ := by
  classical
  exact if w (finProdFinEquiv.symm p).1 = g (finProdFinEquiv.symm p).2 then 1 else 0

/-- Definitional unfolding of `tupleIndicatorInt`. -/
theorem tupleIndicatorInt_def {G : Type*} {n m : ℕ} (g : Fin m → G) (w : Fin n → G) :
    tupleIndicatorInt g w = fun p : Fin (n * m) ↦
      have _ := Classical.propDecidable
        (w (finProdFinEquiv.symm p).1 = g (finProdFinEquiv.symm p).2)
      if w (finProdFinEquiv.symm p).1 = g (finProdFinEquiv.symm p).2 then 1 else 0 := by
  ext p; rw [tupleIndicatorInt]

/-- Evaluation of `tupleIndicatorInt g w` at `p` when the corresponding coordinates match. -/
@[grind =]
theorem tupleIndicatorInt_of_eq {G : Type*} {n m : ℕ} (g : Fin m → G) (w : Fin n → G)
    (p : Fin (n * m)) (h : w (finProdFinEquiv.symm p).1 = g (finProdFinEquiv.symm p).2) :
    tupleIndicatorInt g w p = 1 := by
  classical
  rw [tupleIndicatorInt, ite_eq_left h]

/-- Evaluation of `tupleIndicatorInt g w` at `p` when the corresponding coordinates differ. -/
@[grind =]
theorem tupleIndicatorInt_of_ne {G : Type*} {n m : ℕ} (g : Fin m → G) (w : Fin n → G)
    (p : Fin (n * m)) (h : w (finProdFinEquiv.symm p).1 ≠ g (finProdFinEquiv.symm p).2) :
    tupleIndicatorInt g w p = 0 := by
  classical
  rw [tupleIndicatorInt, ite_eq_right h]

/-- Evaluation of `tupleIndicatorInt g w` at `finProdFinEquiv (k, l)` when `w k = g l`. -/
@[simp, grind =]
theorem tupleIndicatorInt_finProdFinEquiv_of_eq {G : Type*} {n m : ℕ} (g : Fin m → G)
    (w : Fin n → G) (k : Fin n) (l : Fin m) (h : w k = g l) :
    tupleIndicatorInt g w (finProdFinEquiv (k, l)) = 1 :=
  tupleIndicatorInt_of_eq g w (finProdFinEquiv (k, l)) (by simpa using h)

/-- Evaluation of `tupleIndicatorInt g w` at `finProdFinEquiv (k, l)` when `w k ≠ g l`. -/
@[simp, grind =]
theorem tupleIndicatorInt_finProdFinEquiv_of_ne {G : Type*} {n m : ℕ} (g : Fin m → G)
    (w : Fin n → G) (k : Fin n) (l : Fin m) (h : w k ≠ g l) :
    tupleIndicatorInt g w (finProdFinEquiv (k, l)) = 0 :=
  tupleIndicatorInt_of_ne g w (finProdFinEquiv (k, l)) (by simpa using h)

private lemma list_ofFn_prod_split {M : Type*} [Monoid M] :
    ∀ {N a b : ℕ} (h : a + b = N) (u : Fin N → M),
      (List.ofFn u).prod =
        (List.ofFn fun i : Fin a ↦ u ⟨i.1, by omega⟩).prod *
          (List.ofFn fun j : Fin b ↦ u ⟨a + j.1, by omega⟩).prod
  | N, 0, b, h, u => by
    have hb : b = N := by omega
    subst hb; simp only [List.ofFn_zero, List.prod_nil, one_mul]
    exact congrArg List.prod (List.ofFn_inj.mpr (funext fun j ↦
      congrArg u (Fin.ext (Nat.zero_add j.1).symm)))
  | 0, a + 1, b, h, _ => by omega
  | N + 1, a + 1, b, h, u => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_split (a := a) (b := b) (by omega),
      List.ofFn_succ, List.prod_cons, mul_assoc]
    have h₁ : (List.ofFn fun i : Fin a ↦ u (⟨i.1, by omega⟩ : Fin N).succ) =
        List.ofFn fun i : Fin a ↦ u ⟨i.succ.1, by omega⟩ :=
      List.ofFn_inj.mpr (funext fun _ ↦ rfl)
    have h₂ : (List.ofFn fun j : Fin b ↦ u (⟨a + j.1, by omega⟩ : Fin N).succ) =
        List.ofFn fun j : Fin b ↦ u ⟨a + 1 + j.1, by omega⟩ :=
      List.ofFn_inj.mpr (funext fun j ↦ congrArg u (Fin.ext (by dsimp; omega)))
    rw [h₁, h₂]; rfl

private lemma list_ofFn_finProdFinEquiv_prod {M : Type*} [Monoid M] :
    ∀ (n m : ℕ) (F : Fin n → Fin m → M),
      (List.ofFn fun p : Fin (n * m) ↦
        F (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2).prod =
      (List.ofFn fun k : Fin n ↦ (List.ofFn fun l : Fin m ↦ F k l).prod).prod
  | 0, _, _ => by simp
  | n + 1, m, F => by
    have hmul : m + n * m = (n + 1) * m := by ring
    rw [list_ofFn_prod_split hmul, List.ofFn_succ, List.prod_cons,
      ← list_ofFn_finProdFinEquiv_prod n m (fun k l ↦ F k.succ l)]
    congr 1
    · congr 1; apply List.ofFn_inj.mpr; ext l
      have hp : (⟨l.1, by omega⟩ : Fin ((n + 1) * m)) = finProdFinEquiv (0, l) :=
        Fin.ext (by simp [finProdFinEquiv])
      rw [hp, finProdFinEquiv.symm_apply_apply]
    · congr 1; apply List.ofFn_inj.mpr; ext q
      have hp : (⟨m + q.1, by omega⟩ : Fin ((n + 1) * m)) =
          finProdFinEquiv ((finProdFinEquiv.symm q).1.succ, (finProdFinEquiv.symm q).2) := by
        apply Fin.ext
        have hq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
        dsimp [finProdFinEquiv] at hq ⊢; linarith
      rw [hp, finProdFinEquiv.symm_apply_apply]

private lemma single_eq_prod_indicator_zpow {G : Type*} [Group G] [DecidableEq G] :
    ∀ {m : ℕ} {g : Fin m → G}, Function.Injective g → ∀ {x : G} (l₀ : Fin m), x = g l₀ →
      (List.ofFn fun l : Fin m ↦ g l ^ (if x = g l then (1 : ℤ) else 0)).prod = x
  | 0, _, _, _, l₀, _ => Fin.elim0 l₀
  | m + 1, g, hg, x, l₀, hx => by
    rw [List.ofFn_succ, List.prod_cons]; revert hx
    refine Fin.cases ?_ ?_ l₀
    · intro hx; subst hx; rw [ite_eq_left rfl, zpow_one]
      have htail : (List.ofFn fun i : Fin m ↦
          g i.succ ^ (if g 0 = g i.succ then (1 : ℤ) else 0)).prod = 1 := by
        apply List.prod_eq_one; intro y hy
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
        rw [ite_eq_right (fun h ↦ Fin.succ_ne_zero i (hg h).symm), zpow_zero]
      rw [htail, mul_one]
    · intro i₀ hx
      rw [ite_eq_right (fun h0 ↦ Fin.succ_ne_zero i₀ (hg (hx.symm.trans h0))), zpow_zero, one_mul]
      exact single_eq_prod_indicator_zpow (hg.comp (Fin.succ_injective m)) i₀ hx

/-- If `g : Fin m → G` is injective and every entry of `w : Fin n → G` lies in the image of `g`,
then `tupleProd w` factors as the ordered product over `p : Fin (n * m)` of
`g (finProdFinEquiv.symm p).2 ^ tupleIndicatorInt g w p`. -/
theorem tupleProd_eq_prod_indicator_zpow {G : Type*} [Group G] {n m : ℕ}
    {g : Fin m → G} (hg : Function.Injective g) {w : Fin n → G}
    (hw : ∀ k : Fin n, ∃ l : Fin m, w k = g l) :
    tupleProd w =
      (List.ofFn fun p : Fin (n * m) ↦
        g (finProdFinEquiv.symm p).2 ^ tupleIndicatorInt g w p).prod := by
  classical
  let F : Fin n → Fin m → G := fun k l ↦ g l ^ (if w k = g l then (1 : ℤ) else 0)
  have hfun : (fun p : Fin (n * m) ↦
      g (finProdFinEquiv.symm p).2 ^ tupleIndicatorInt g w p) =
      fun p : Fin (n * m) ↦ F (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
    ext p; dsimp only [F]
    by_cases h : w (finProdFinEquiv.symm p).1 = g (finProdFinEquiv.symm p).2
    · rw [tupleIndicatorInt_of_eq g w p h, ite_eq_left h]
    · rw [tupleIndicatorInt_of_ne g w p h, ite_eq_right h]
  rw [hfun, list_ofFn_finProdFinEquiv_prod n m F, tupleProd_def]
  congr 1; apply List.ofFn_inj.mpr; ext k
  obtain ⟨l₀, hl₀⟩ := hw k
  exact (single_eq_prod_indicator_zpow hg l₀ hl₀).symm

/-- If a weighted formal combination of `n`-tuples `∑ i : ι, u i • single (z i) 1` vanishes under
all coordinate projections `tupleProjEnsemble K` of cardinality `K.card ≤ r`, then every rational
multivariate polynomial `P` in `n * m` variables of total degree at most `r` has zero `u`-weighted
evaluation sum over the indicator vectors `tupleIndicatorInt g (z i)`. -/
theorem sum_zsmul_eval_tupleIndicatorInt_eq_zero {G : Type*} {ι : Type*} [Fintype ι]
    {n m r : ℕ} (u : ι → ℤ) (z : ι → Fin n → G) (g : Fin m → G)
    (hproj : ∀ K : Finset (Fin n), K.card ≤ r →
      tupleProjEnsemble K (∑ i : ι, u i • Finsupp.single (z i) 1) = 0)
    {P : MvPolynomial (Fin (n * m)) ℚ} (hP : P.totalDegree ≤ r) :
    (∑ i : ι, (u i : ℚ) * MvPolynomial.eval (intToRatVec (tupleIndicatorInt g (z i))) P) = 0 := by
  classical
  let x : ι → Fin (n * m) → ℚ := fun i ↦ intToRatVec (tupleIndicatorInt g (z i))
  change (∑ i : ι, (u i : ℚ) * MvPolynomial.eval (x i) P) = 0
  have hexpand (i : ι) :
      (u i : ℚ) * MvPolynomial.eval (x i) P =
        ∑ μ ∈ P.support, P.coeff μ * ((u i : ℚ) * ∏ p ∈ μ.support, x i p ^ μ p) := by
    conv_lhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod]; ring
  simp_rw [hexpand]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  rw [← Finset.mul_sum]
  suffices hinner : (∑ i : ι, (u i : ℚ) * ∏ p ∈ μ.support, x i p ^ μ p) = 0 by
    rw [hinner, mul_zero]
  let K : Finset (Fin n) := μ.support.image (fun p ↦ (finProdFinEquiv.symm p).1)
  have hK_card : K.card ≤ r := by
    calc
      K.card ≤ μ.support.card := Finset.card_image_le
      _ = ∑ _ ∈ μ.support, 1 := Finset.card_eq_sum_ones μ.support
      _ ≤ ∑ p ∈ μ.support, μ p := Finset.sum_le_sum fun p hp ↦
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
      _ = μ.sum (fun _ e ↦ e) := rfl
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
      _ ≤ r := hP
  let φ : (K → G) → ℚ := fun w ↦
    ∏ p ∈ μ.support.attach,
      (if w ⟨(finProdFinEquiv.symm p.1).1, Finset.mem_image_of_mem _ p.2⟩ =
          g (finProdFinEquiv.symm p.1).2
       then (1 : ℚ) else 0) ^ μ p.1
  have hφ_eval (i : ι) : φ (tupleProj K (z i)) = ∏ p ∈ μ.support, x i p ^ μ p := by
    dsimp only [φ, x]
    rw [← Finset.prod_attach μ.support (fun p ↦ intToRatVec (tupleIndicatorInt g (z i)) p ^ μ p)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    congr 1; rw [tupleProj_apply, intToRatVec_apply]
    by_cases heq : z i (finProdFinEquiv.symm p.1).1 = g (finProdFinEquiv.symm p.1).2
    · rw [ite_eq_left heq, tupleIndicatorInt_of_eq g (z i) p.1 heq, Int.cast_one]
    · rw [ite_eq_right heq, tupleIndicatorInt_of_ne g (z i) p.1 heq, Int.cast_zero]
  have hvan := congrArg (liftEnsemble φ) (hproj K hK_card)
  rw [map_zero, map_sum, map_sum] at hvan
  refine Eq.trans ?_ hvan
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, map_zsmul, tupleProjEnsemble_single, liftEnsemble_single_one, zsmul_eq_mul,
    hφ_eval i]

end Papers.arxiv_2406_02526
